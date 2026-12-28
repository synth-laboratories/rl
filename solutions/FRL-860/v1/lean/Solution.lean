import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
namespace FrontierRL.RefinedDelay
noncomputable section

/- Finite excursion fibers. Outcomes include all admissible orders of
   the complete returns, conditional on a prefix and a multiset. -/

theorem triggerInvariant {J I : Type} [Fintype J] (a : I → ℝ)
    (f : J → I → ℝ) (b : I → ℝ) (σ : Equiv.Perm J) :
    (∀ i, a i + ∑ j, f (σ j) i ≤ b i) ↔ (∀ i, a i + ∑ j, f j i ≤ b i) := by
  have h (i : I) : ∑ j, f (σ j) i = ∑ j, f j i := Equiv.sum_comp σ (fun j => f j i)
  simp_rw [h]

theorem pathWeightInvariant {J : Type} [Fintype J]
    (a : ℝ) (f : J → ℝ) (σ : Equiv.Perm J) :
    a * ∏ j, f (σ j) = a * ∏ j, f j := by
  rw [Equiv.prod_comp σ f]

theorem suffixMass {Ω J : Type} [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (f : Ω → J → ℝ) (q : Ω → ℝ) (N : ℝ) (s : Finset J)
    (sw : J → J → Equiv.Perm Ω)
    (law : ∀ i j ω, p (sw i j ω) = p ω)
    (per : ∀ i j ω, f (sw i j ω) j = f ω i)
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (hq : ∀ ω, q ω ≤ ∑ j ∈ s, f ω j)
    (hN : ∀ ω, ∑ j, f ω j ≤ N) :
    (Fintype.card J : ℝ) * ∑ ω, p ω * q ω ≤ s.card * N := by
  let g (i : J) := ∑ ω, p ω * f ω i
  have hx (i j : J) : g i = g j := by
    apply Fintype.sum_equiv (sw i j)
    intro ω
    rw [law, per]
  have hm : ∑ j, g j ≤ N := by
    unfold g
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ ω, p ω * N := Finset.sum_le_sum (fun ω _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hN ω) (hp ω))
      _ = N := by rw [← Finset.sum_mul, ht, one_mul]
  have hs (i : J) : (Fintype.card J : ℝ) * g i ≤ N := by
    have ha : (∑ _ : J, g i) = ∑ j, g j :=
      Finset.sum_congr rfl (fun j _ => hx i j)
    simpa using ha.le.trans hm
  have hj : ∑ ω, p ω * q ω ≤ ∑ j ∈ s, g j := by
    unfold g
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun ω _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hq ω) (hp ω))
  refine (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) _)).trans ?_
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := s) (fun j _ => hs j)

/- A continuous tail energy bound also when the supplied upper
   bound is not an integer. -/

def unpaid (d h : ℝ) := min 1 (d / h)

def tail (d h : ℝ) := if h ≤ d then 2*d - h else d^2 / h

theorem tailStep (d h : ℝ) (hd : 0 < d) (hh : 0 < h) :
    unpaid d h ^ 2 ≤ tail d (h-1) - tail d h := by
  unfold tail unpaid
  by_cases hsmall : h ≤ d
  · rw [if_pos (show h-1 ≤ d by linarith), if_pos hsmall,
      min_eq_left ((one_le_div hh).mpr hsmall)]
    linarith
  rw [if_neg hsmall, min_eq_right ((div_le_one hh).mpr (le_of_not_ge hsmall))]
  by_cases hcross : h - 1 ≤ d
  · rw [if_pos hcross]
    have ha : 0 ≤ (h-d)*(h+d-h*(h-d)) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_nonneg hh.le (show 0 ≤ 1-(h-d) by linarith)]
    field_simp
    nlinarith
  · rw [if_neg hcross]
    have hm : 0 < h - 1 := by linarith
    field_simp
    nlinarith [sq_nonneg d]

theorem tailNonneg (d h : ℝ) (hd : 0 < d) : 0 ≤ tail d h := by
  unfold tail
  split
  · linarith
  · exact div_nonneg (sq_nonneg d) (by linarith)

theorem tailEnvelope (d h : ℝ) (hh : 0 < h) : tail d h ≤ d^2/h := by
  unfold tail
  split
  · rw [le_div_iff₀ hh]
    nlinarith [sq_nonneg (d-h)]
  · exact le_rfl

theorem tailFinite (d H : ℝ) (m : ℕ) (hd : 0 < d) (hh : 0 ≤ H) :
    (∑ j ∈ Finset.range m, unpaid d (H+j+1) ^ 2) + tail d (H+m) ≤ tail d H := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc H]
    have hc := tailStep d (H+n+1) hd (by positivity)
    rw [add_sub_cancel_right] at hc
    linarith

theorem visitEnergy (d H : ℝ) (m : ℕ) (hd : 0 < d) (hh : 0 ≤ H)
    (s : Finset ℕ) (sub : s ⊆ Finset.range m) :
    (∑ j ∈ s, unpaid d (H+j+1))^2 ≤ (s.card : ℝ)*tail d H := by
  have ha : ∑ j ∈ s, unpaid d (H+j+1)^2 ≤ tail d H := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => sq_nonneg _)).trans ?_
    linarith [tailFinite d H m hd hh, tailNonneg d (H+m) hd]
  have hb := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => unpaid d (H+j+1))
  simp only [one_pow,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left ha (by positivity))

theorem boundedExposure (d : ℝ) (m : ℕ) (hd : 0 < d)
    (s : Finset ℕ) (sub : s ⊆ Finset.range m) :
    (∑ j ∈ s, unpaid d (j+1))^2 ≤ 2*d*s.card := by
  have h := visitEnergy d 0 m hd le_rfl s sub
  simp [tail,hd.le] at h
  linarith

theorem farEnergy (d H N : ℝ) (m : ℕ) (hd : 0 < d) (hh : 0 < H)
    (s : Finset ℕ) (sub : s ⊆ Finset.range m) (hs : s.card ≤ N) :
    (∑ j ∈ s, unpaid d (H+j+1))^2 ≤ d^2*N/H := by
  refine (visitEnergy d H m hd hh.le s sub).trans ?_
  rw [mul_comm (d^2),mul_div_assoc]
  exact mul_le_mul hs (tailEnvelope d H hh) (tailNonneg d H hd)
    ((Nat.cast_nonneg _).trans hs)

theorem nearFar (d H N a b q : ℝ) (hd : 0 < d) (hh : 0 < H) (hn : 0 < N)
    (ha : a^2 ≤ 2*d*q) (hb : b^2 ≤ d^2*N/H) :
    (a+b)^2/(2*d*N) ≤ 2*q/N + d/H := by
  rw [div_le_iff₀ (by positivity : 0 < 2*d*N)]
  have hre : (2*q/N + d/H)*(2*d*N) = 2*(2*d*q) + 2*(d^2*N/H) := by
    field_simp
  rw [hre]
  nlinarith [sq_nonneg (a-b)]

theorem chooseWindow (d b H : ℝ) (hd : 0 < d) (hb : 0 < b)
    (hh : 0 < H) (hu : H ≤ Real.sqrt (d*b)) (hl : Real.sqrt (d*b) ≤ 2*H) :
    2*H/b + d/H ≤ 4*Real.sqrt (d/b) := by
  have he : Real.sqrt (d/b)*b = Real.sqrt (d*b) := by
    rw [← Real.sqrt_sq hb.le, ← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_sq hb.le]
    congr 1
    field_simp
  have ha : 2*H/b ≤ 2*Real.sqrt (d/b) := by
    rw [div_le_iff₀ hb]
    linarith
  have hc : d/H ≤ 2*Real.sqrt (d/b) := by
    rw [div_le_iff₀ hh]
    have hr := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (d/b))
    rw [← he, ← mul_assoc, ← sq, Real.sq_sqrt (by positivity : 0 ≤ d/b),
      div_mul_cancel₀ _ hb.ne'] at hr
    linarith
  linarith

theorem windowFloor (x : ℝ) (hx : 1 ≤ x) :
    0 < (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ x ≤ 2*(⌊x⌋₊ : ℝ) := by
  have h : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have hg : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
  exact ⟨by linarith, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one x]⟩

def chord (x p : ℝ) := 1+(Real.exp x-1)*p

theorem exponentialChord (x z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    Real.exp (x*z) ≤ chord x z := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) hz
    (sub_nonneg.mpr hu) (show z+(1-z)=1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero] at h
  rw [mul_comm x]
  unfold chord
  linarith

theorem excursionExposure {Ω J : Type} [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (f : Ω → J → ℝ) (q a c : Ω → ℝ) (N d : ℝ) (s : Finset J)
    (sw : J → J → Equiv.Perm Ω)
    (law : ∀ i j ω, p (sw i j ω) = p ω)
    (per : ∀ i j ω, f (sw i j ω) j = f ω i)
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (hq : ∀ ω, q ω ≤ ∑ j ∈ s, f ω j)
    (hN : ∀ ω, ∑ j, f ω j ≤ N)
    (hd : 0 < d) (hn : 0 < N)
    (hb : 0 < (Fintype.card J : ℝ)) (hh : 0 < (s.card : ℝ))
    (hu : (s.card : ℝ) ≤ Real.sqrt (d*Fintype.card J))
    (hl : Real.sqrt (d*Fintype.card J) ≤ 2*s.card)
    (ha : ∀ ω, a ω ^ 2 ≤ 2*d*q ω)
    (hc : ∀ ω, c ω ^ 2 ≤ d^2*N/s.card) :
    (∑ ω, p ω * ((a ω+c ω)^2/(2*d*N))) ≤
      4 * Real.sqrt (d / Fintype.card J) := by
  have hm := suffixMass p f q N s sw law per hp ht hq hN
  refine le_trans ?_ (chooseWindow _ _ _ hd hb hh hu hl)
  calc
    _ ≤ ∑ ω, p ω * (2*q ω/N + d/s.card) := Finset.sum_le_sum (fun ω _ =>
      mul_le_mul_of_nonneg_left (nearFar _ _ _ _ _ _ hd hh hn (ha ω) (hc ω)) (hp ω))
    _ = 2*(∑ ω, p ω*q ω)/N + d/s.card := by
      simp_rw [mul_add, ← mul_div_assoc, show ∀ ω, p ω*(2*q ω)=2*(p ω*q ω) from
        fun ω => by ring]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.mul_sum, ← Finset.sum_mul, ht, one_mul]
    _ ≤ _ := by
      apply add_le_add_right
      rw [div_le_div_iff₀ hn hb]
      linarith

theorem mgfFactor {Ω : Type} [Fintype Ω] (p z : Ω → ℝ)
    (x r : ℝ) (hx : 0 ≤ x) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hz : ∀ ω, 0 ≤ z ω) (hu : ∀ ω, z ω ≤ 1) (hr : (∑ ω, p ω * z ω) ≤ r) :
    ∑ ω, p ω * Real.exp (x*z ω) ≤ chord x r := by
  have hm : 0 ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  calc
    _ ≤ ∑ ω, p ω * chord x (z ω) := Finset.sum_le_sum (fun ω _ =>
      mul_le_mul_of_nonneg_left (exponentialChord _ _ (hz ω) (hu ω)) (hp ω))
    _ = 1 + (Real.exp x - 1)*(∑ ω, p ω*z ω) := by
      unfold chord
      simp_rw [mul_add,mul_one, mul_left_comm (p _) (Real.exp x-1)]
      rw [Finset.sum_add_distrib,hs,← Finset.mul_sum]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hr hm) _

theorem chordBound (x r : ℝ) : chord x r ≤ Real.exp ((Real.exp x-1)*r) := by
  unfold chord
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem exposureSum {ι : Type} (s : Finset ι) (d : ℝ) (v f z : ι → ℝ)
    (hd : 0 < d) (hv : ∀ i, 0 ≤ v i) (hf : ∀ i, 0 ≤ f i) (hz : ∀ i, 0 ≤ z i)
    (he : ∀ i, f i ^ 2 = 2*d*v i*z i) :
    (∑ i ∈ s, f i)^2 ≤ (∑ i ∈ s, v i)*(2*d*∑ i ∈ s, z i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (v i))
    (fun i => Real.sqrt (2*d*z i))
  have ha (i : ι) : Real.sqrt (v i) * Real.sqrt (2*d*z i) = f i := by
    rw [← Real.sqrt_mul (hv i), show v i * (2*d*z i) = f i ^ 2 by rw [he];ring,
      Real.sqrt_sq (hf i)]
  have hb (i : ι) : Real.sqrt (2*d*z i)^2 = 2*d*z i :=
    Real.sq_sqrt (mul_nonneg (by positivity) (hz i))
  simp_rw [ha, fun i => Real.sq_sqrt (hv i), hb, ← Finset.mul_sum] at h
  exact h

theorem confidenceAbsorbs (L C : ℝ)
    (h : C ≤ (Real.sqrt (7/2) - Real.sqrt 2)^2 * L) :
    Real.sqrt (2*L) + Real.sqrt C ≤ Real.sqrt (7*L/2) := by
  have hh : 0 ≤ Real.sqrt (7/2)-Real.sqrt 2 :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))
  have hsq := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh] at hsq
  rw [show 7*L/2 = (7/2)*L by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 7/2)]
  linarith [Real.sqrt_nonneg L]

theorem optimisticScore (r e m c b p : ℝ) (h1 : r-e ≤ c) (h2 : e-m ≤ p)
    (h3 : c+p ≤ b) : r ≤ m+b := by
  linarith

theorem harmonicFailure :
    (1:ℝ) + 1/2 + 1/3 + 1/4 > 2 ∧
    (∀ j : ℝ, 1 ≤ j → (1 - 1/j) + 1/j = 1 ∧ 1+j*(1/j)=2) := by
  constructor
  · norm_num
  intro j hj
  have he : j ≠ 0 := by linarith
  constructor
  · ring
  · rw [mul_one_div_cancel he]; norm_num

/- Index comparisons for the two one-state constructions. A score at
   positive count is a credited average plus two bonuses. -/

def index (n pay d e v : ℝ) := pay/n + d*e/n + Real.sqrt (v/n)

theorem indexMass (n pay d e v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) :
    n*index n pay d e v = pay+d*e+Real.sqrt (n*v) := by
  have ha : n*Real.sqrt (v/n) = Real.sqrt (n*v) := by
    have hp : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
    rw [Real.sqrt_div hv, Real.sqrt_mul hn.le]
    field_simp
    rw [Real.sq_sqrt hn.le,mul_comm]
  unfold index
  rw [mul_add,mul_add,ha,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne']

theorem zeroScoreMonotone (n m e f v : ℝ) (hn : 0 < n) (hnm : n < m)
    (hv : 0 < v) (he : f*n ≤ e*m) :
    index m 0 1 f v < index n 0 1 e v := by
  have hm := hn.trans hnm
  simp only [index,zero_div,one_mul,zero_add]
  exact add_lt_add_of_le_of_lt ((div_le_div_iff₀ hm hn).mpr he)
    (Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left hv hn hnm))

theorem powerBonus (n e : ℝ) (hn : 0 < n) (he : 1 ≤ e) :
    (e+1)/(2*n) ≤ e/n := by
  rw [div_le_div_iff₀ (by positivity : 0 < 2*n) hn]
  nlinarith

theorem frozenIndex (n e v : ℝ) (hn : 0 < n) (he : 32*e ≤ n)
    (hv : 0 ≤ v) (hsmall : 16*v ≤ n) : index (2*n) 0 1 e v < 1/4 := by
  have ha : Real.sqrt (v/(2*n)) < 3/16 := by
    rw [Real.sqrt_lt (by positivity) (by norm_num), div_lt_iff₀ (by positivity)]
    linarith
  have hb : e/(2*n) ≤ 1/64 := by rw [div_le_iff₀ (by positivity)]; linarith
  unfold index
  rw [zero_div,one_mul]
  linarith

theorem incomingIndex (n x p e v : ℝ) (hn : 0 < n) (hx : n ≤ x)
    (hp : x/2 ≤ p) (he : 0 ≤ e) : 1/4 ≤ index (n+x) p 1 e v := by
  have hnx : 0 < n+x := by linarith
  have ha : 1/4 ≤ p/(n+x) := by rw [le_div_iff₀ hnx]; linarith
  unfold index
  exact ha.trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

theorem noRecovery (n x p e f v : ℝ) (hn : 0 < n) (hx : n ≤ x)
    (hp : x/2 ≤ p) (he : 32*e ≤ n) (hf : 0 ≤ f)
    (hv : 0 ≤ v) (hsmall : 16*v ≤ n) :
    index (2*n) 0 1 e v < index (n+x) p 1 f v := by
  exact (frozenIndex n e v hn he hv hsmall).trans_le (incomingIndex n x p f v hn hx hp hf)

theorem delayedRegret (n T : ℝ) (ht : 4*n ≤ T) :
    T/4 ≤ T - (2*n + (T-2*n)/2) := by
  linarith

/- Correctly supplied parameter with time-dependent splits. -/

def shift (a d h : ℝ) := min (1/2) ((d-a)/h)

theorem shiftValid (a d h : ℝ) (ha : 1/2 ≤ a) (had : a ≤ d) (hh : 0 < h) :
    0 ≤ shift a d h ∧ shift a d h ≤ a ∧ a+h*shift a d h ≤ d := by
  unfold shift
  refine ⟨le_min (by norm_num) (div_nonneg (by linarith) hh.le),
    (min_le_left _ _).trans ha, ?_⟩
  have hq := mul_le_mul_of_nonneg_left
    (min_le_right (1/2) ((d-a)/h)) hh.le
  rw [mul_div_cancel₀ _ hh.ne'] at hq
  linarith

theorem dyadicBlock {ι : Type} (s : Finset ι) (a d : ℝ) (h : ι → ℝ)
    (ha : a ≤ d) (hm : d-a ≤ s.card) (hs : 0 < (s.card : ℝ))
    (hh : ∀ i ∈ s, 0 < h i) (hu : ∀ i ∈ s, h i ≤ 2*s.card) :
    (d-a)/2 ≤ ∑ i ∈ s, shift a d (h i) := by
  have hf : (d-a)/2 = ∑ _ ∈ s, (d-a)/(2*s.card : ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul]
    field_simp
  rw [hf]
  refine Finset.sum_le_sum (fun i hi => le_min ?_ ?_)
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · exact div_le_div_of_nonneg_left (sub_nonneg.mpr ha) (hh i hi) (hu i hi)

theorem totalLoss (d a k : ℝ) (hd : 4 ≤ d) (ha : a ≤ 1) (hk : 16 ≤ k) :
    3*d < (3/2)*k*d ∧ (3/2)*k*d ≤ 4*k*((d-a)/2) ∧
    (k^2+8*k+3)*d < 4*k*((3/2)*k*d) := by
  have hp : 0 < d := by linarith
  have hl : 0 < k := by linarith
  constructor
  · nlinarith
  constructor
  · nlinarith [mul_nonneg hl.le (show 0 ≤ d-4*a by linarith)]
  · have hr : k^2+8*k+3 < 6*k^2 := by nlinarith [sq_nonneg (k-16)]
    linarith [mul_lt_mul_of_pos_right hr hp]

theorem doublingLower (m p b d f v w u : ℝ) (hm : 0 < m)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : v ≤ w) (hu : m*b ≤ u) :
    index m p d f v - b ≤ 2*(index (2*m) (p+u) d (f+1) w - b) := by
  have he := indexMass m p d f v hm hv
  have hf := indexMass (2*m) (p+u) d (f+1) w (by positivity) (hv.trans hw)
  have hg : Real.sqrt (m*v) ≤ Real.sqrt (2*m*w) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  apply le_of_mul_le_mul_left _ hm
  linarith

theorem doublingLoss (n p b a d e v w F : ℝ)
    (hn : 0 < n) (hv : 0 ≤ v) (hw : 0 ≤ w) (hl : 3*d < F)
    (hg : n*(a-b) ≤ d) (hs : Real.sqrt (2*n*w) ≤ d) :
    2*(index (2*n) (p+n*a-F) d (e+1) w - b) < index n p d e v - b := by
  have he := indexMass n p d e v hn hv
  have hf := indexMass (2*n) (p+n*a-F) d (e+1) w (by positivity) hw
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith [Real.sqrt_nonneg (n*v)]

theorem shiftGoesToOther (n m p q b a d e f v w F u : ℝ)
    (hn : 0 < n) (hm : 0 < m) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hw : v ≤ w) (hu : m*b ≤ u) (hl : 3*d < F)
    (hg : n*(a-b) ≤ d) (hs : Real.sqrt (2*n*w) ≤ d)
    (ht : index n p d e v ≤ index m q d f v) :
    index (2*n) (p+n*a-F) d (e+1) w < index (2*m) (q+u) d (f+1) w := by
  linarith [doublingLower m q b d f v w u hm hd hv hw hu,
    doublingLoss n p b a d e v w F hn hv (hv.trans hw) hl hg hs]

theorem creditDeficit (n a b f d v e : ℝ)
    (hn : 0 < n) (hv : 0 ≤ v) (hs : Real.sqrt (n*v) ≤ d)
    (hg : n*(a-b) ≤ d) (hl : (e+2)*d < f) :
    index n (n*a-f) d e v < b := by
  have h := indexMass n (n*a-f) d e v hn hv
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith

theorem telescopingCount (n v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hl : v ≤ n) :
    v/Real.sqrt n ≤ (1+Real.sqrt 2)*(Real.sqrt (n+v)-Real.sqrt n) := by
  have hs := Real.sqrt_le_sqrt (show n+v ≤ 2*n by linarith)
  rw [Real.sqrt_mul (by norm_num)] at hs
  have hx : Real.sqrt n ≤ Real.sqrt (n+v) := Real.sqrt_le_sqrt (by linarith)
  have he : v = (Real.sqrt (n+v)+Real.sqrt n)*(Real.sqrt (n+v)-Real.sqrt n) := by
    nlinarith [Real.sq_sqrt hn.le, Real.sq_sqrt (add_nonneg hn.le hv)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hn)]
  linarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx)]

theorem repairOptimism (r m y n h b : ℝ) (hn : 0 < n)
    (hr : r ≤ 1) (hm : n*r-m ≤ n*b) (hy : m-y ≤ h) :
    r ≤ min 1 (y/n+b+h/n) := by
  refine le_min hr ?_
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_add,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne']
  linarith

theorem pairedCredit (r m y n h b : ℝ) (hn : 0 < n)
    (hr : r ≤ 1) (hm : |n*r-m| ≤ n*b) (hy : |m-y| ≤ h) :
    r ≤ min 1 (y/n+b+h/n) ∧ min 1 (y/n+b+h/n) - r ≤ 2*b+2*h/n := by
  obtain ⟨ha,hb⟩ := abs_le.mp hm
  obtain ⟨hc,he⟩ := abs_le.mp hy
  refine ⟨repairOptimism r m y n h b hn hr hb he, ?_⟩
  refine (sub_le_sub (min_le_right _ _) (le_refl r)).trans ?_
  field_simp
  linarith

/- Normalize an optimistic statewise backup before summing its errors. -/
theorem normalizeGain (g o r : ℝ) (ho : o ≤ g) (h : o ≤ 1)
    (hr : 0 ≤ r) : o-r ≤ (g-r)/max 1 g := by
  rcases le_total g 1 with a|a
  · rw [max_eq_left a,div_one]
    linarith
  rw [max_eq_right a,le_div_iff₀ (by linarith : 0 < g)]
  nlinarith [mul_nonneg hr (sub_nonneg.mpr a)]

theorem spanScale (s g D : ℝ) (h : s ≤ D*g) (hD : 0 ≤ D) :
    s/max 1 g ≤ D := by
  exact (div_le_iff₀ (by positivity)).mpr
    (h.trans (mul_le_mul_of_nonneg_left (le_max_right 1 g) hD))

theorem optimisticBackup (g o r u b p e t : ℝ) (ho : o ≤ g)
    (h : o ≤ 1) (hr : 0 ≤ r) (hu : r ≤ u) (he : 0 ≤ e)
    (backup : g-e ≤ u + b) (row : b/max 1 g ≤ t + p) :
    o-r ≤ (g-r)/max 1 g ∧ (g-r)/max 1 g ≤ e+(u-r)+t+p := by
  have z : 0 < max (1:ℝ) g := by positivity
  have a : g-r ≤ (e+(u-r))*max 1 g+b := by
    have m := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) g)
      (show 0 ≤ e+(u-r) by linarith)
    linarith
  refine ⟨normalizeGain g o r ho h hr,?_⟩
  rw [div_le_iff₀ z] at row ⊢
  linarith

theorem forcedLoss (g b d r : ℝ)
    (hg : b+d ≤ g) (h : b+d ≤ 1) (hr : 0 ≤ r) (h' : r ≤ b) :
    d ≤ (g-r)/max 1 g := by
  linarith [normalizeGain g (b+d) r hg h hr]

theorem chargeCount (m n c b : ℝ) (h : b*(m-n) ≤ c*m)
    (mpos : 0 ≤ m) (bpos : 0 < b) (big : 2*c ≤ b) : m ≤ 2*n := by
  by_contra! hn
  nlinarith [mul_lt_mul_of_pos_left hn bpos,
    mul_le_mul_of_nonneg_right big mpos]

/- A true loop at x can be replaced by leakage to absorbing y. -/
theorem plausibleLeak (r : ℝ) (hr : 0 < r) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ |(1-p)-1|+|p-0| ≤ r := by
  let p := min (1:ℝ) (r/2)
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p,hp,min_le_left _ _,?_⟩
  rw [show 1-p-1 = -p by ring,sub_zero,abs_neg,abs_of_pos hp]
  linarith [show p ≤ r/2 from min_le_right _ _]

def lostMass (p : ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, (1-p)^t

theorem leakIdentity (p : ℝ) (n : ℕ) :
    p*lostMass p n = 1-(1-p)^n := by
  induction n with
  | zero => simp [lostMass]
  | succ n ih =>
    unfold lostMass at ih ⊢
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem leakBias (p g u : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (hu : u ≤ g) (n : ℕ) :
    0 ≤ g*n - (∑ t ∈ Finset.range n, (u*(1-p)^t+g*(1-(1-p)^t))) ∧
    g*n - (∑ t ∈ Finset.range n, (u*(1-p)^t+g*(1-(1-p)^t))) ≤ (g-u)/p := by
  have eq (t : ℕ) : u*(1-p)^t+g*(1-(1-p)^t) = g - (g-u)*(1-p)^t := by ring
  simp only [eq,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  rw [mul_comm (n:ℝ) g,sub_sub_cancel]
  change 0 ≤ (g-u)*lostMass p n ∧ (g-u)*lostMass p n ≤ (g-u)/p
  constructor
  · apply mul_nonneg (sub_nonneg.mpr hu)
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hp') _
  rw [le_div_iff₀ hp,mul_assoc,mul_comm (lostMass _ _) p,leakIdentity]
  exact mul_le_of_le_one_right (by linarith) (by
    linarith [pow_nonneg (sub_nonneg.mpr hp') n])

theorem startWindow :
    (16:ℝ) < (7/2)*Real.log 256 := by
  have e : Real.exp 5 = Real.exp 1 ^ (5:ℕ) := by
    have h := Real.exp_nat_mul 1 5
    rw [Nat.cast_ofNat,mul_one] at h
    exact h
  have c : (5:ℝ) < Real.log 256 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num),e]
    apply lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide))
    norm_num
  linarith

theorem smallBonus : (7/2)*Real.log 8448 < (32:ℝ) := by
  have e : Real.exp 9 = Real.exp 1 ^ (9:ℕ) := by
    have h := Real.exp_nat_mul 1 9
    rw [Nat.cast_ofNat,mul_one] at h
    exact h
  have c : Real.log 8448 < 64/7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num),show (64:ℝ)/7=9+1/7 by norm_num,
      Real.exp_add,e]
    have low := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (9:ℕ) ≠ 0)
    apply lt_of_lt_of_le _ (mul_le_mul low.le (Real.add_one_le_exp (1/7))
      (by norm_num) (by positivity))
    norm_num
  linarith

theorem intervalEmpty (u : ℝ) (h : u ≤ 1) :
    Real.sqrt (7*Real.log 8704/2) < |u-32| := by
  have c : Real.log 8704 < 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h' := Real.exp_nat_mul 1 10
    rw [Nat.cast_ofNat,mul_one] at h'
    rw [h']
    apply lt_trans _ (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide))
    norm_num
  rw [abs_of_neg (show u-32 < 0 by linarith)]
  have low := Real.log_nonneg (show (1:ℝ) ≤ 8704 by norm_num)
  have eq := Real.sq_sqrt (show 0 ≤ 7*Real.log 8704/2 by positivity)
  nlinarith [Real.sqrt_nonneg (7*Real.log 8704/2)]

end

-- Target comparisons and dependency checks.
example : ∀ {J I : Type} [Fintype J] (a : I → ℝ) (f : J → I → ℝ) (b : I → ℝ) (σ : Equiv.Perm J), (∀ i, a i + ∑ j, f (σ j) i ≤ b i) ↔ (∀ i, a i + ∑ j, f j i ≤ b i) := FrontierRL.RefinedDelay.triggerInvariant
#print axioms FrontierRL.RefinedDelay.triggerInvariant
example : ∀ {J : Type} [Fintype J] (a : ℝ) (f : J → ℝ) (σ : Equiv.Perm J), a * ∏ j, f (σ j) = a * ∏ j, f j := FrontierRL.RefinedDelay.pathWeightInvariant
#print axioms FrontierRL.RefinedDelay.pathWeightInvariant
example : ∀ {Ω J : Type} [Fintype Ω] [Fintype J] (p : Ω → ℝ) (f : Ω → J → ℝ) (q : Ω → ℝ) (N : ℝ) (s : Finset J) (sw : J → J → Equiv.Perm Ω) (_law : ∀ i j ω, p (sw i j ω) = p ω) (_per : ∀ i j ω, f (sw i j ω) j = f ω i) (_hp : ∀ ω, 0 ≤ p ω) (_ht : ∑ ω, p ω = 1) (_hq : ∀ ω, q ω ≤ ∑ j ∈ s, f ω j) (_hN : ∀ ω, ∑ j, f ω j ≤ N), (Fintype.card J : ℝ) * ∑ ω, p ω * q ω ≤ s.card * N := FrontierRL.RefinedDelay.suffixMass
#print axioms FrontierRL.RefinedDelay.suffixMass
example : ∀ (d h : ℝ) (_hd : 0 < d) (_hh : 0 < h), unpaid d h ^ 2 ≤ tail d (h-1) - tail d h := FrontierRL.RefinedDelay.tailStep
#print axioms FrontierRL.RefinedDelay.tailStep
example : ∀ (d h : ℝ) (_hd : 0 < d), 0 ≤ tail d h := FrontierRL.RefinedDelay.tailNonneg
#print axioms FrontierRL.RefinedDelay.tailNonneg
example : ∀ (d h : ℝ) (_hh : 0 < h), tail d h ≤ d^2/h := FrontierRL.RefinedDelay.tailEnvelope
#print axioms FrontierRL.RefinedDelay.tailEnvelope
example : ∀ (d H : ℝ) (m : ℕ) (_hd : 0 < d) (_hh : 0 ≤ H), (∑ j ∈ Finset.range m, unpaid d (H+j+1) ^ 2) + tail d (H+m) ≤ tail d H := FrontierRL.RefinedDelay.tailFinite
#print axioms FrontierRL.RefinedDelay.tailFinite
example : ∀ (d H : ℝ) (m : ℕ) (_hd : 0 < d) (_hh : 0 ≤ H) (s : Finset ℕ) (_sub : s ⊆ Finset.range m), (∑ j ∈ s, unpaid d (H+j+1))^2 ≤ (s.card : ℝ)*tail d H := FrontierRL.RefinedDelay.visitEnergy
#print axioms FrontierRL.RefinedDelay.visitEnergy
example : ∀ (d : ℝ) (m : ℕ) (_hd : 0 < d) (s : Finset ℕ) (_sub : s ⊆ Finset.range m), (∑ j ∈ s, unpaid d (j+1))^2 ≤ 2*d*s.card := FrontierRL.RefinedDelay.boundedExposure
#print axioms FrontierRL.RefinedDelay.boundedExposure
example : ∀ (d H N : ℝ) (m : ℕ) (_hd : 0 < d) (_hh : 0 < H) (s : Finset ℕ) (_sub : s ⊆ Finset.range m) (_hs : s.card ≤ N), (∑ j ∈ s, unpaid d (H+j+1))^2 ≤ d^2*N/H := FrontierRL.RefinedDelay.farEnergy
#print axioms FrontierRL.RefinedDelay.farEnergy
example : ∀ (d H N a b q : ℝ) (_hd : 0 < d) (_hh : 0 < H) (_hn : 0 < N) (_ha : a^2 ≤ 2*d*q) (_hb : b^2 ≤ d^2*N/H), (a+b)^2/(2*d*N) ≤ 2*q/N + d/H := FrontierRL.RefinedDelay.nearFar
#print axioms FrontierRL.RefinedDelay.nearFar
example : ∀ (d b H : ℝ) (_hd : 0 < d) (_hb : 0 < b) (_hh : 0 < H) (_hu : H ≤ Real.sqrt (d*b)) (_hl : Real.sqrt (d*b) ≤ 2*H), 2*H/b + d/H ≤ 4*Real.sqrt (d/b) := FrontierRL.RefinedDelay.chooseWindow
#print axioms FrontierRL.RefinedDelay.chooseWindow
example : ∀ (x : ℝ) (_hx : 1 ≤ x), 0 < (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ x ≤ 2*(⌊x⌋₊ : ℝ) := FrontierRL.RefinedDelay.windowFloor
#print axioms FrontierRL.RefinedDelay.windowFloor
example : ∀ (x z : ℝ) (_hz : 0 ≤ z) (_hu : z ≤ 1), Real.exp (x*z) ≤ chord x z := FrontierRL.RefinedDelay.exponentialChord
#print axioms FrontierRL.RefinedDelay.exponentialChord
example : ∀ {Ω J : Type} [Fintype Ω] [Fintype J] (p : Ω → ℝ) (f : Ω → J → ℝ) (q a c : Ω → ℝ) (N d : ℝ) (s : Finset J) (sw : J → J → Equiv.Perm Ω) (_law : ∀ i j ω, p (sw i j ω) = p ω) (_per : ∀ i j ω, f (sw i j ω) j = f ω i) (_hp : ∀ ω, 0 ≤ p ω) (_ht : ∑ ω, p ω = 1) (_hq : ∀ ω, q ω ≤ ∑ j ∈ s, f ω j) (_hN : ∀ ω, ∑ j, f ω j ≤ N) (_hd : 0 < d) (_hn : 0 < N) (_hb : 0 < (Fintype.card J : ℝ)) (_hh : 0 < (s.card : ℝ)) (_hu : (s.card : ℝ) ≤ Real.sqrt (d*Fintype.card J)) (_hl : Real.sqrt (d*Fintype.card J) ≤ 2*s.card) (_ha : ∀ ω, a ω ^ 2 ≤ 2*d*q ω) (_hc : ∀ ω, c ω ^ 2 ≤ d^2*N/s.card), (∑ ω, p ω * ((a ω+c ω)^2/(2*d*N))) ≤ 4 * Real.sqrt (d / Fintype.card J) := FrontierRL.RefinedDelay.excursionExposure
#print axioms FrontierRL.RefinedDelay.excursionExposure
example : ∀ {Ω : Type} [Fintype Ω] (p z : Ω → ℝ) (x r : ℝ) (_hx : 0 ≤ x) (_hp : ∀ ω, 0 ≤ p ω) (_hs : ∑ ω, p ω = 1) (_hz : ∀ ω, 0 ≤ z ω) (_hu : ∀ ω, z ω ≤ 1) (_hr : (∑ ω, p ω * z ω) ≤ r), ∑ ω, p ω * Real.exp (x*z ω) ≤ chord x r := FrontierRL.RefinedDelay.mgfFactor
#print axioms FrontierRL.RefinedDelay.mgfFactor
example : ∀ (x r : ℝ), chord x r ≤ Real.exp ((Real.exp x-1)*r) := FrontierRL.RefinedDelay.chordBound
#print axioms FrontierRL.RefinedDelay.chordBound
example : ∀ {ι : Type} (s : Finset ι) (d : ℝ) (v f z : ι → ℝ) (_hd : 0 < d) (_hv : ∀ i, 0 ≤ v i) (_hf : ∀ i, 0 ≤ f i) (_hz : ∀ i, 0 ≤ z i) (_he : ∀ i, f i ^ 2 = 2*d*v i*z i), (∑ i ∈ s, f i)^2 ≤ (∑ i ∈ s, v i)*(2*d*∑ i ∈ s, z i) := FrontierRL.RefinedDelay.exposureSum
#print axioms FrontierRL.RefinedDelay.exposureSum
example : ∀ (L C : ℝ) (_h : C ≤ (Real.sqrt (7/2) - Real.sqrt 2)^2 * L), Real.sqrt (2*L) + Real.sqrt C ≤ Real.sqrt (7*L/2) := FrontierRL.RefinedDelay.confidenceAbsorbs
#print axioms FrontierRL.RefinedDelay.confidenceAbsorbs
example : ∀ (r e m c b p : ℝ) (_h1 : r-e ≤ c) (_h2 : e-m ≤ p) (_h3 : c+p ≤ b), r ≤ m+b := FrontierRL.RefinedDelay.optimisticScore
#print axioms FrontierRL.RefinedDelay.optimisticScore
example : (1:ℝ) + 1/2 + 1/3 + 1/4 > 2 ∧ (∀ j : ℝ, 1 ≤ j → (1 - 1/j) + 1/j = 1 ∧ 1+j*(1/j)=2) := FrontierRL.RefinedDelay.harmonicFailure
#print axioms FrontierRL.RefinedDelay.harmonicFailure
example : ∀ (n pay d e v : ℝ) (_hn : 0 < n) (_hv : 0 ≤ v), n*index n pay d e v = pay+d*e+Real.sqrt (n*v) := FrontierRL.RefinedDelay.indexMass
#print axioms FrontierRL.RefinedDelay.indexMass
example : ∀ (n m e f v : ℝ) (_hn : 0 < n) (_hnm : n < m) (_hv : 0 < v) (_he : f*n ≤ e*m), index m 0 1 f v < index n 0 1 e v := FrontierRL.RefinedDelay.zeroScoreMonotone
#print axioms FrontierRL.RefinedDelay.zeroScoreMonotone
example : ∀ (n e : ℝ) (_hn : 0 < n) (_he : 1 ≤ e), (e+1)/(2*n) ≤ e/n := FrontierRL.RefinedDelay.powerBonus
#print axioms FrontierRL.RefinedDelay.powerBonus
example : ∀ (n e v : ℝ) (_hn : 0 < n) (_he : 32*e ≤ n) (_hv : 0 ≤ v) (_hsmall : 16*v ≤ n), index (2*n) 0 1 e v < 1/4 := FrontierRL.RefinedDelay.frozenIndex
#print axioms FrontierRL.RefinedDelay.frozenIndex
example : ∀ (n x p e v : ℝ) (_hn : 0 < n) (_hx : n ≤ x) (_hp : x/2 ≤ p) (_he : 0 ≤ e), 1/4 ≤ index (n+x) p 1 e v := FrontierRL.RefinedDelay.incomingIndex
#print axioms FrontierRL.RefinedDelay.incomingIndex
example : ∀ (n x p e f v : ℝ) (_hn : 0 < n) (_hx : n ≤ x) (_hp : x/2 ≤ p) (_he : 32*e ≤ n) (_hf : 0 ≤ f) (_hv : 0 ≤ v) (_hsmall : 16*v ≤ n), index (2*n) 0 1 e v < index (n+x) p 1 f v := FrontierRL.RefinedDelay.noRecovery
#print axioms FrontierRL.RefinedDelay.noRecovery
example : ∀ (n T : ℝ) (_ht : 4*n ≤ T), T/4 ≤ T - (2*n + (T-2*n)/2) := FrontierRL.RefinedDelay.delayedRegret
#print axioms FrontierRL.RefinedDelay.delayedRegret
example : ∀ (a d h : ℝ) (_ha : 1/2 ≤ a) (_had : a ≤ d) (_hh : 0 < h), 0 ≤ shift a d h ∧ shift a d h ≤ a ∧ a+h*shift a d h ≤ d := FrontierRL.RefinedDelay.shiftValid
#print axioms FrontierRL.RefinedDelay.shiftValid
example : ∀ {ι : Type} (s : Finset ι) (a d : ℝ) (h : ι → ℝ) (_ha : a ≤ d) (_hm : d-a ≤ s.card) (_hs : 0 < (s.card : ℝ)) (_hh : ∀ i ∈ s, 0 < h i) (_hu : ∀ i ∈ s, h i ≤ 2*s.card), (d-a)/2 ≤ ∑ i ∈ s, shift a d (h i) := FrontierRL.RefinedDelay.dyadicBlock
#print axioms FrontierRL.RefinedDelay.dyadicBlock
example : ∀ (d a k : ℝ) (_hd : 4 ≤ d) (_ha : a ≤ 1) (_hk : 16 ≤ k), 3*d < (3/2)*k*d ∧ (3/2)*k*d ≤ 4*k*((d-a)/2) ∧ (k^2+8*k+3)*d < 4*k*((3/2)*k*d) := FrontierRL.RefinedDelay.totalLoss
#print axioms FrontierRL.RefinedDelay.totalLoss
example : ∀ (m p b d f v w u : ℝ) (_hm : 0 < m) (_hd : 0 ≤ d) (_hv : 0 ≤ v) (_hw : v ≤ w) (_hu : m*b ≤ u), index m p d f v - b ≤ 2*(index (2*m) (p+u) d (f+1) w - b) := FrontierRL.RefinedDelay.doublingLower
#print axioms FrontierRL.RefinedDelay.doublingLower
example : ∀ (n p b a d e v w F : ℝ) (_hn : 0 < n) (_hv : 0 ≤ v) (_hw : 0 ≤ w) (_hl : 3*d < F) (_hg : n*(a-b) ≤ d) (_hs : Real.sqrt (2*n*w) ≤ d), 2*(index (2*n) (p+n*a-F) d (e+1) w - b) < index n p d e v - b := FrontierRL.RefinedDelay.doublingLoss
#print axioms FrontierRL.RefinedDelay.doublingLoss
example : ∀ (n m p q b a d e f v w F u : ℝ) (_hn : 0 < n) (_hm : 0 < m) (_hd : 0 ≤ d) (_hv : 0 ≤ v) (_hw : v ≤ w) (_hu : m*b ≤ u) (_hl : 3*d < F) (_hg : n*(a-b) ≤ d) (_hs : Real.sqrt (2*n*w) ≤ d) (_ht : index n p d e v ≤ index m q d f v), index (2*n) (p+n*a-F) d (e+1) w < index (2*m) (q+u) d (f+1) w := FrontierRL.RefinedDelay.shiftGoesToOther
#print axioms FrontierRL.RefinedDelay.shiftGoesToOther
example : ∀ (n a b f d v e : ℝ) (_hn : 0 < n) (_hv : 0 ≤ v) (_hs : Real.sqrt (n*v) ≤ d) (_hg : n*(a-b) ≤ d) (_hl : (e+2)*d < f), index n (n*a-f) d e v < b := FrontierRL.RefinedDelay.creditDeficit
#print axioms FrontierRL.RefinedDelay.creditDeficit
example : ∀ (n v : ℝ) (_hn : 0 < n) (_hv : 0 ≤ v) (_hl : v ≤ n), v/Real.sqrt n ≤ (1+Real.sqrt 2)*(Real.sqrt (n+v)-Real.sqrt n) := FrontierRL.RefinedDelay.telescopingCount
#print axioms FrontierRL.RefinedDelay.telescopingCount
example : ∀ (r m y n h b : ℝ) (_hn : 0 < n) (_hr : r ≤ 1) (_hm : n*r-m ≤ n*b) (_hy : m-y ≤ h), r ≤ min 1 (y/n+b+h/n) := FrontierRL.RefinedDelay.repairOptimism
#print axioms FrontierRL.RefinedDelay.repairOptimism
example : ∀ (r m y n h b : ℝ) (_hn : 0 < n) (_hr : r ≤ 1) (_hm : |n*r-m| ≤ n*b) (_hy : |m-y| ≤ h), r ≤ min 1 (y/n+b+h/n) ∧ min 1 (y/n+b+h/n) - r ≤ 2*b+2*h/n := FrontierRL.RefinedDelay.pairedCredit
#print axioms FrontierRL.RefinedDelay.pairedCredit
example : ∀ (g o r : ℝ) (_ho : o ≤ g) (_h : o ≤ 1) (_hr : 0 ≤ r), o-r ≤ (g-r)/max 1 g := FrontierRL.RefinedDelay.normalizeGain
#print axioms FrontierRL.RefinedDelay.normalizeGain
example : ∀ (s g D : ℝ) (_h : s ≤ D*g) (_hD : 0 ≤ D), s/max 1 g ≤ D := FrontierRL.RefinedDelay.spanScale
#print axioms FrontierRL.RefinedDelay.spanScale
example : ∀ (g o r u b p e t : ℝ) (_ho : o ≤ g) (_h : o ≤ 1) (_hr : 0 ≤ r) (_hu : r ≤ u) (_he : 0 ≤ e) (_backup : g-e ≤ u + b) (_row : b/max 1 g ≤ t + p), o-r ≤ (g-r)/max 1 g ∧ (g-r)/max 1 g ≤ e+(u-r)+t+p := FrontierRL.RefinedDelay.optimisticBackup
#print axioms FrontierRL.RefinedDelay.optimisticBackup
example : ∀ (g b d r : ℝ) (_hg : b+d ≤ g) (_h : b+d ≤ 1) (_hr : 0 ≤ r) (_h' : r ≤ b), d ≤ (g-r)/max 1 g := FrontierRL.RefinedDelay.forcedLoss
#print axioms FrontierRL.RefinedDelay.forcedLoss
example : ∀ (m n c b : ℝ) (_h : b*(m-n) ≤ c*m) (_mpos : 0 ≤ m) (_bpos : 0 < b) (_big : 2*c ≤ b), m ≤ 2*n := FrontierRL.RefinedDelay.chargeCount
#print axioms FrontierRL.RefinedDelay.chargeCount
example : ∀ (r : ℝ) (_hr : 0 < r), ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ |(1-p)-1|+|p-0| ≤ r := FrontierRL.RefinedDelay.plausibleLeak
#print axioms FrontierRL.RefinedDelay.plausibleLeak
example : ∀ (p : ℝ) (n : ℕ), p*lostMass p n = 1-(1-p)^n := FrontierRL.RefinedDelay.leakIdentity
#print axioms FrontierRL.RefinedDelay.leakIdentity
example : ∀ (p g u : ℝ) (_hp : 0 < p) (_hp' : p ≤ 1) (_hu : u ≤ g) (n : ℕ), 0 ≤ g*n - (∑ t ∈ Finset.range n, (u*(1-p)^t+g*(1-(1-p)^t))) ∧ g*n - (∑ t ∈ Finset.range n, (u*(1-p)^t+g*(1-(1-p)^t))) ≤ (g-u)/p := FrontierRL.RefinedDelay.leakBias
#print axioms FrontierRL.RefinedDelay.leakBias
example : (16:ℝ) < (7/2)*Real.log 256 := FrontierRL.RefinedDelay.startWindow
#print axioms FrontierRL.RefinedDelay.startWindow
example : (7/2)*Real.log 8448 < (32:ℝ) := FrontierRL.RefinedDelay.smallBonus
#print axioms FrontierRL.RefinedDelay.smallBonus
example : ∀ (u : ℝ) (_h : u ≤ 1), Real.sqrt (7*Real.log 8704/2) < |u-32| := FrontierRL.RefinedDelay.intervalEmpty
#print axioms FrontierRL.RefinedDelay.intervalEmpty

end FrontierRL.RefinedDelay

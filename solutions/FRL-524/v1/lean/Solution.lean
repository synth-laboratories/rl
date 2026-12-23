import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.Anchor524
open Real Filter MeasureTheory Set

noncomputable section

-- The anchor gives zero and enters the dead state. The other action stays live.
def go (q : ℝ) := exp q / (1 + exp q)
def missed (q : ℝ) := q / (1 + exp q)

def tail : ℕ → ℝ
  | 0 => 0
  | j+1 => go (1 + tail j) * (1 + tail j)

lemma update (j : ℕ) : tail (j+1) = 1 + tail j - missed (1 + tail j) := by
  rw [tail, go, missed]
  field_simp
  ring

lemma missed_le_half {q : ℝ} (h : 0 ≤ q) : missed q ≤ 1/2 := by
  have aux := pow_le_pow_left₀ (by linarith : 0 ≤ q/2 + 1) (add_one_le_exp (q/2)) 2
  rw [sq (exp _), ← exp_add, show q/2 + q/2 = q by ring] at aux
  rw [missed, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (q-2)]

lemma range_tail (j : ℕ) : (j : ℝ)/2 ≤ tail j ∧ tail j ≤ j := by
  induction j with
  | zero => norm_num [tail]
  | succ j ih =>
    rw [update]
    push_cast
    have hn : 0 ≤ 1 + tail j := by linarith [ih.1, Nat.cast_nonneg (α := ℝ) j]
    have hm : 0 ≤ missed (1 + tail j) := by unfold missed; positivity
    constructor
    · linarith [ih.1, missed_le_half hn]
    · linarith [ih.2]

lemma missed_le (j : ℕ) :
    missed (1 + tail j) ≤ ((j : ℝ)+1)*(2/3 : ℝ)^(j+1) := by
  obtain ⟨lo,hi⟩ := range_tail j
  have h : 3/2 ≤ exp (1/2) := by linarith [add_one_le_exp (1/2)]
  have he : (3/2 : ℝ)^(j+1) ≤ 1 + exp (1 + tail j) := by
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) h (j+1)
    rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one] at u
    exact le_trans u (le_trans (exp_le_exp.mpr (by linarith : ((j:ℝ)+1)*(1/2) ≤ 1+tail j))
      (le_add_of_nonneg_left zero_le_one))
  rw [missed, show (2/3:ℝ) = (3/2 : ℝ)⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) he

lemma tail_estimate (j : ℕ) :
    (j:ℝ) - 6 + (2*j+6 : ℝ)*(2/3:ℝ)^j ≤ tail j := by
  induction j with
  | zero => norm_num [tail]
  | succ j ih =>
    rw [update]
    have h := missed_le j
    rw [pow_succ] at h ⊢
    push_cast
    linarith

def H (m : ℕ) := m + 12
def n (m : ℕ) := ⌈exp m⌉₊
def common (m : ℕ) (b : ℝ) := go (b + tail (m+11)) ^ n m

lemma n_bounds (m : ℕ) : exp m ≤ (n m:ℝ) ∧ (n m:ℝ) ≤ 2 * exp m := by
  refine ⟨Nat.le_ceil _, ?_⟩
  unfold n
  linarith [Nat.ceil_lt_add_one (exp_pos (m:ℝ)).le, add_one_le_exp (m:ℝ),
    Nat.cast_nonneg (α := ℝ) m]

theorem common_mass (m : ℕ) {b : ℝ} (hb : 0 ≤ b) : 3/4 ≤ common m b := by
  let q := b + tail (m+11)
  have hq : (m:ℝ)+5 ≤ q := by
    have u := tail_estimate (m+11)
    have h : 0 ≤ (2*((m+11:ℕ):ℝ)+6)*(2/3:ℝ)^(m+11) := by positivity
    dsimp [q]
    push_cast at *
    linarith
  have h5 : 8 ≤ exp 5 := by
    rw [show (5:ℝ)= 2 + 3 by norm_num, exp_add]
    nlinarith [add_one_le_exp 2, add_one_le_exp 3]
  have he : 4 * (n m:ℝ) ≤ 1 + exp q := by
    have hx := exp_le_exp.mpr hq
    rw [exp_add] at hx
    nlinarith [(n_bounds m).2, exp_pos (m:ℝ)]
  have hg : 0 ≤ go q := by unfold go; positivity
  have hh : 1 + (n m:ℝ)*(go q - 1) ≤ common m b := by
    have hx := one_add_mul_le_pow (by linarith : -2 ≤ go q - 1) (n m)
    rw [show 1 + (go q - 1) = go q by ring] at hx
    exact hx
  have hm : go q - 1 = -(1/(1+exp q)) := by
    unfold go
    field_simp
    ring
  apply le_trans _ hh
  rw [hm, mul_neg, ← mul_div_assoc, mul_one]
  have h : (n m:ℝ) / (1 + exp q) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

-- An arbitrary randomized estimator induces one common conditional law on this event.
def good (b radius : ℝ) : Set ℝ := {x | |x-b| ≤ radius}
def riskFloor (μ : Measure ℝ) (m : ℕ) (b radius : ℝ) :=
  common m b * (1 - μ.real (good b radius))

theorem disjoint_test (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ)
    {r : ℝ} (hr : r < 1/2) :
    3/8 ≤ riskFloor μ m 0 r ∨ 3/8 ≤ riskFloor μ m 1 r := by
  have hd : Disjoint (good 0 r) (good 1 r) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change |x-0| ≤ r at hx
    change |x-1| ≤ r at hy
    linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]
  have hm : MeasurableSet (good 1 r) :=
    (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  have hu : μ.real (good 0 r ∪ good 1 r) ≤ 1 := measureReal_le_one
  rw [measureReal_union hd hm] at hu
  rcases le_or_gt (μ.real (good 0 r)) (1/2) with h|h
  · left
    unfold riskFloor
    nlinarith [common_mass m (le_refl (0:ℝ))]
  · right
    unfold riskFloor
    have hy : μ.real (good 1 r) ≤ 1/2 := by linarith
    nlinarith [common_mass m (zero_le_one : (0:ℝ) ≤ 1)]

-- d = H, γ = 1, |A| = 2, δ = 1/4, and the design is n copies of e₁.
def radius (C g : ℝ) (m : ℕ) : ℝ :=
  C * (√(H m:ℝ) + 4 * (H m:ℝ)^2 * g * √(Real.log (4 * (n m:ℝ) * H m))) /
    √((n m:ℝ)+1)

lemma log_est (m : ℕ) : √(Real.log (4 * (n m:ℝ) * H m)) ≤ 2 * (H m:ℝ) := by
  have hn := (n_bounds m).1
  have hp := lt_of_lt_of_le (exp_pos _) hn
  have hh : (H m:ℝ) = m + 12 := by simp [H]
  have hy : 0 < (H m:ℝ) := by rw [hh]; positivity
  have h0 := Real.log_le_log hp (n_bounds m).2
  rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h0
  have hu : (4 * (n m:ℝ) * H m).log ≤ 4 * (H m:ℝ)^2 := by
    rw [Real.log_mul (by positivity) hy.ne', Real.log_mul (by norm_num) hp.ne']
    nlinarith [Real.log_le_sub_one_of_pos hy, Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ)),
      Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)), Nat.cast_nonneg (α:=ℝ) m]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩

lemma necessary (m : ℕ) {C g : ℝ} (hC : 0 < C) (hg : 0 ≤ g)
    (h : 1/2 ≤ radius C g m) :
    exp ((m:ℝ)/2) ≤ 18 * C * (H m:ℝ)^3 * (1+g) := by
  have hh : 1 ≤ (H m:ℝ) := by simp [H]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs : √(H m:ℝ) ≤ (H m:ℝ) := (Real.sqrt_le_iff).mpr
    ⟨by linarith, by nlinarith⟩
  have hb : 4 * (H m:ℝ)^2 * g * √(Real.log (4 * (n m:ℝ) * H m)) ≤
      4 * (H m:ℝ)^2 * g * (2 * (H m:ℝ)) :=
    mul_le_mul_of_nonneg_left (log_est m) (by positivity)
  have he : exp ((m:ℝ)/2) ≤ √((n m:ℝ)+1) := by
    rw [Real.le_sqrt (exp_pos _).le (by positivity), sq, ← exp_add, add_halves]
    linarith [(n_bounds m).1]
  have hx : (H m:ℝ) ≤ (H m:ℝ)^3 := by
    nlinarith [mul_nonneg (show 0 ≤ (H m:ℝ)^2-1 by nlinarith) (show 0 ≤ (H m:ℝ) by linarith)]
  rw [radius, le_div_iff₀ (by positivity)] at h
  have hxg : 0 ≤ (H m:ℝ)^3 * g := by positivity
  have ht : √(H m:ℝ) + 4 * (H m:ℝ)^2 * g * √(Real.log (4 * (n m:ℝ) * H m)) ≤
      9 * (H m:ℝ)^3 * (1+g) := by linarith
  linarith [mul_le_mul_of_nonneg_left ht hC.le]


theorem test_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ)
    {C g : ℝ} (hC : 0 < C) (hg : 0 ≤ g)
    (h0 : riskFloor μ m 0 (radius C g m) ≤ 1/4)
    (h1 : riskFloor μ m 1 (radius C g m) ≤ 1/4) :
    exp ((m:ℝ)/2) ≤ 18 * C * (H m:ℝ)^3 * (1+g) := by
  apply necessary m hC hg
  by_contra! h
  rcases disjoint_test μ m h with h|h
  · linarith
  · linarith

-- Any fixed exponent below one half loses on this sequence, even with
-- arbitrary conditional estimator laws at different sample sizes.
theorem impossible {C c : ℝ} (hC : 0 < C) (hc : c < 1/2) (g : ℕ → ℝ)
    (hg : ∀ h, 0 < g h)
    (hb : ∀ᶠ h : ℕ in atTop, 1 + g h ≤ exp (c * h)) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ n m ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      3/8 ≤ riskFloor μ m 0 (radius C (g (H m)) m) ∨
      3/8 ≤ riskFloor μ m 1 (radius C (g (H m)) m) := by
  have hr : 1 < exp (1/2 - c) := Real.one_lt_exp_iff.mpr (by linarith)
  have hy := tendsto_pow_const_div_const_pow_of_one_lt 3 hr
  have hd : 0 < 1/(18*C*exp 6) := by positivity
  have hu := hy.eventually (gt_mem_nhds hd)
  have ht : Tendsto H atTop atTop := tendsto_atTop_mono
    (fun j => Nat.le_add_right j 12) tendsto_id
  filter_upwards [ht.eventually hb, ht.eventually hu, eventually_ge_atTop 1] with m hm hm' hp
  constructor
  · have hem := (add_one_le_exp (m:ℝ)).trans (n_bounds m).1
    have hp' : 1 ≤ (m:ℝ) := by exact_mod_cast hp
    exact_mod_cast (show (2:ℝ) ≤ n m by linarith)
  intro μ pμ
  apply disjoint_test
  by_contra! h
  have hg' := necessary m hC (hg _).le h
  have hx := hg'.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  change (H m:ℝ)^3 / exp (1/2-c) ^ H m < 1/(18*C*exp 6) at hm'
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← exp_nat_mul, one_mul] at hm'
  have hc' := mul_lt_mul_of_pos_right hm' (exp_pos (c * (H m:ℝ)))
  rw [← exp_add, show (H m:ℝ) * (1/2 - c) + c*(H m:ℝ) = (m:ℝ)/2 + 6 by
    simp only [H, Nat.cast_add, Nat.cast_ofNat]; ring, exp_add] at hc'
  have hz := mul_le_mul_of_nonneg_right hx (exp_pos 6).le
  linarith

end

example : ∀ (j : ℕ), (j:ℝ) - 6 + (2*j+6 : ℝ)*(2/3:ℝ)^j ≤ tail j := FrontierRL.Anchor524.tail_estimate
#print axioms FrontierRL.Anchor524.tail_estimate
example : ∀ (m : ℕ) {b : ℝ}, 0 ≤ b → 3/4 ≤ common m b := FrontierRL.Anchor524.common_mass
#print axioms FrontierRL.Anchor524.common_mass
example : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) {C g : ℝ}, 0 < C → 0 ≤ g → riskFloor μ m 0 (radius C g m) ≤ 1/4 → riskFloor μ m 1 (radius C g m) ≤ 1/4 → exp ((m:ℝ)/2) ≤ 18 * C * (H m:ℝ)^3 * (1+g) := FrontierRL.Anchor524.test_bound
#print axioms FrontierRL.Anchor524.test_bound
example : ∀ {C c : ℝ}, 0 < C → c < 1/2 → ∀ g : ℕ → ℝ, (∀ h, 0 < g h) → (∀ᶠ h : ℕ in atTop, 1 + g h ≤ exp (c * h)) → ∀ᶠ m : ℕ in atTop, 2 ≤ n m ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], 3/8 ≤ riskFloor μ m 0 (radius C (g (H m)) m) ∨ 3/8 ≤ riskFloor μ m 1 (radius C (g (H m)) m) := FrontierRL.Anchor524.impossible
#print axioms FrontierRL.Anchor524.impossible

end FrontierRL.Anchor524

namespace FrontierRL.Anchor524
open Real Filter MeasureTheory

noncomputable section

-- An observed trajectory records every action, including the fair coin flips after death.
-- Its states are determined by this action string and the common initial state.
def coin (p : ℝ) (a : Bool) : ℝ := if a then p else 1-p

lemma coin_ok {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a : Bool) : 0 ≤ coin p a := by
  cases a <;> simp [coin,hp,hp']

lemma go_range (q : ℝ) : 0 ≤ go q ∧ go q ≤ 1 := by
  unfold go
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

def branch (j : ℕ) (live : Bool) := if live then go (1 + tail j) else 1/2

lemma branch_ok (j : ℕ) (live a : Bool) : 0 ≤ coin (branch j live) a := by
  apply coin_ok <;> cases live <;> norm_num [branch, (go_range _).1, (go_range _).2]

def rest : (j : ℕ) → Bool → (Fin j → Bool) → ℝ
  | 0, _, _ => 1
  | j+1, live, w => coin (branch j live) (w 0) * rest j (live && w 0) (Fin.tail w)

lemma rest_pos (j : ℕ) (live : Bool) (w : Fin j → Bool) : 0 ≤ rest j live w := by
  induction j generalizing live with
  | zero => simp [rest]
  | succ j ih => rw [rest]; exact mul_nonneg (branch_ok _ _ _) (ih _ _)

theorem rest_normal (j : ℕ) (live : Bool) : ∑ w, rest j live w = 1 := by
  induction j generalizing live with
  | zero => simp [rest]
  | succ j ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Bool)).sum_comp (rest (j+1) live),
        Fintype.sum_prod_type, Fintype.sum_bool]
    have split (a : Bool) (w : Fin j → Bool) :
        rest (j+1) live (Fin.consEquiv (fun _ : Fin (j+1) => Bool) (a,w)) =
          coin (branch j live) a * rest j (live && a) w := by
      change rest (j+1) live (Fin.cons (α := fun _ => Bool) a w) = _
      rw [rest, Fin.cons_zero, Fin.tail_cons]
    simp only [split, ← Finset.mul_sum, ih, mul_one]
    simp [coin]

abbrev Path (m : ℕ) := Bool × (Fin (m+11) → Bool)
abbrev Batch (m : ℕ) := Fin (n m) → Path m

def pathWeight (m : ℕ) (p : ℝ) (x : Path m) : ℝ :=
  coin p x.1 * rest (m+11) x.1 x.2

def weight (m : ℕ) (p : ℝ) (x : Batch m) := ∏ i, pathWeight m p (x i)

theorem weight_normal (m : ℕ) (p : ℝ) : ∑ x, weight m p x = 1 := by
  have h0 : ∑ a, pathWeight m p a = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [pathWeight, ← Finset.mul_sum, rest_normal, mul_one]
    simp [coin]
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : Fin (n m) => Path m) (fun _ a => pathWeight m p a)]
  simp [h0]

lemma weight_pos (m : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (x : Batch m) :
    0 ≤ weight m p x := by
  exact Finset.prod_nonneg fun i _ => mul_nonneg (coin_ok hp hu _) (rest_pos _ _ _)

def through {m : ℕ} (x : Batch m) : Prop := ∀ i, (x i).1 = true

lemma coincide {m : ℕ} {x : Batch m} (hx : through x) (b : ℝ) :
    weight m (go (b + tail (m+11))) x = common m b * weight m 1 x := by
  simp only [weight, pathWeight, hx _, coin, if_true, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul, common]

lemma off_event {m : ℕ} {x : Batch m} (hx : ¬through x) : weight m 1 x = 0 := by
  unfold through at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pathWeight, coin,hi])

-- A Markov kernel on the observed batch allows all randomized real outputs.
def fail {m : ℕ} (μ : Batch m → Measure ℝ) (R : Batch m → ℝ) (b : ℝ) (x : Batch m) :=
  weight m (go (b + tail (m+11))) x * (1 - (μ x).real (good b (R x)))

def batchRisk {m : ℕ} (μ : Batch m → Measure ℝ) (R : Batch m → ℝ) (b : ℝ) :=
  ∑ x, fail μ R b x

lemma disjoint_laws (ν : Measure ℝ) [IsProbabilityMeasure ν] {r : ℝ} (hr : r < 1/2) :
    1 ≤ (1-ν.real (good 0 r)) + (1-ν.real (good 1 r)) := by
  have hd : Disjoint (good 0 r) (good 1 r) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change |x-0| ≤ r at hx
    change |x-1| ≤ r at hy
    linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]
  have hm : MeasurableSet (good 1 r) :=
    (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  have hu : ν.real (good 0 r ∪ good 1 r) ≤ 1 := measureReal_le_one
  rw [measureReal_union hd hm] at hu
  linarith

theorem full_test {m : ℕ} (μ : Batch m → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)]
    (R : Batch m → ℝ) (hr : ∀ x, through x → R x < 1/2) :
    3/8 ≤ batchRisk μ R 0 ∨ 3/8 ≤ batchRisk μ R 1 := by
  have point (x : Batch m) : (3/4) * weight m 1 x ≤ fail μ R 0 x + fail μ R 1 x := by
    have hpos : 0 ≤ weight m 1 x := weight_pos _ _ zero_le_one le_rfl _
    have prob (b : ℝ) : 0 ≤ 1 - (μ x).real (good b (R x)) := sub_nonneg.mpr measureReal_le_one
    by_cases hx : through x
    · have term (b : ℝ) (hb : 0 ≤ b) : 3/4 * weight m 1 x * (1 - (μ x).real (good b (R x))) ≤
          fail μ R b x := by
        rw [fail, coincide hx]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (common_mass _ hb) hpos) (prob b)
      apply le_trans _ (add_le_add (term 0 le_rfl) (term 1 zero_le_one))
      rw [← mul_add]
      exact le_mul_of_one_le_right (by positivity) (disjoint_laws (μ x) (hr x hx))
    · rw [off_event hx, mul_zero]
      have hf (b : ℝ) : 0 ≤ fail μ R b x :=
        mul_nonneg (weight_pos _ _ (go_range _).1 (go_range _).2 _) (prob b)
      exact add_nonneg (hf _) (hf _)
  have h : 3/4 ≤ batchRisk μ R 0 + batchRisk μ R 1 := by
    unfold batchRisk
    rw [← Finset.sum_add_distrib]
    have u := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
    rwa [← Finset.mul_sum, weight_normal, mul_one] at u
  by_contra! hb
  linarith

theorem batch_necessary {m : ℕ} {C g : ℝ} (hC : 0 < C) (hg : 0 ≤ g)
    (μ : Batch m → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] (R : Batch m → ℝ)
    (hr : ∀ x, through x → R x = radius C g m)
    (h0 : batchRisk μ R 0 ≤ 1/4) (h1 : batchRisk μ R 1 ≤ 1/4) :
    exp ((m:ℝ)/2) ≤ 18 * C * (H m:ℝ)^3 * (1+g) := by
  apply necessary m hC hg
  by_contra! h
  rcases full_test μ R (fun x hx => (hr x hx).trans_lt h) with h|h <;> linarith


-- Each exponent smaller than one half is eventually exceeded, for all integers h.
theorem exponent {C : ℝ} (hC : 0 < C) (g : ℕ → ℝ)
    (hb : ∀ m : ℕ, 1 ≤ m →
      exp ((m:ℝ)/2) ≤ 18 * C * (H m:ℝ)^3 * (1+g (H m))) {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ h : ℕ in atTop, c < log (g h) / h := by
  let d := max 0 c
  have hd : d < 1/2 := max_lt (by norm_num) hc
  have hr : 1 < exp (1/2 - d) := Real.one_lt_exp_iff.mpr (by linarith)
  have hy := tendsto_pow_const_div_const_pow_of_one_lt 3 hr
  have hp : 0 < 1/(36*C*exp 6) := by positivity
  filter_upwards [hy.eventually (gt_mem_nhds hp), eventually_ge_atTop 13] with h hu hge
  have hh : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have he : exp (d*h) < g h := by
    by_contra! hl
    have hg : 1 + g h ≤ 2 * exp (d*h) := by
      have hz : 0 ≤ d := le_max_left _ _
      linarith [one_le_exp_iff.mpr (mul_nonneg hz hh.le)]
    have k : H (h-12) = h := Nat.sub_add_cancel (by omega)
    have u := hb (h-12) (by omega)
    rw [k] at u
    have hx := u.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    change (h:ℝ)^3 / exp (1/2-d) ^ h < 1/(36*C*exp 6) at hu
    rw [div_lt_div_iff₀ (by positivity) (by positivity), ← exp_nat_mul, one_mul] at hu
    have hc' := mul_lt_mul_of_pos_right hu (exp_pos (d * (h:ℝ)))
    rw [← exp_add, show (h:ℝ) * (1/2 - d) + d*(h:ℝ) = ((h-12:ℕ):ℝ)/2 + 6 by
      rw [Nat.cast_sub (by omega : 12 ≤ h)]; push_cast; ring, exp_add] at hc'
    linarith [mul_le_mul_of_nonneg_right hx (exp_pos 6).le]
  apply (lt_div_iff₀ hh).mpr
  have ht := Real.log_lt_log (exp_pos _) he
  rw [Real.log_exp] at ht
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le) ht

-- The premise is the claimed coordinate guarantee restricted to these two worlds.
theorem uniform_obstruction {C : ℝ} (hC : 0 < C) (g : ℕ → ℝ) (hg : ∀ h, 0 < g h)
    (μ : ∀ m, Batch m → Measure ℝ) [∀ m x, IsProbabilityMeasure (μ m x)]
    (R : ∀ m, Batch m → ℝ)
    (hr : ∀ m x, through x → R m x = radius C (g (H m)) m)
    (h0 : ∀ m, 2 ≤ n m → batchRisk (μ m) (R m) 0 ≤ 1/4)
    (h1 : ∀ m, 2 ≤ n m → batchRisk (μ m) (R m) 1 ≤ 1/4) {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ h : ℕ in atTop, c < log (g h) / h := by
  apply exponent hC g _ hc
  intro m hm
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 2 ≤ n m := by
    exact_mod_cast (show (2:ℝ) ≤ (n m:ℝ) by linarith [add_one_le_exp (m:ℝ), (n_bounds m).1])
  exact batch_necessary hC (hg _).le (μ m) (R m) (hr m) (h0 m hn) (h1 m hn)


-- Conditional experiment at one fixed stage of the upper bound.
structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  pos : ∀ a, 0 < p a
  total : ∑ a, p a = 1

variable {A : Type} [Fintype A]

def square (u v : Law A) := ∑ a, (√(u.p a) - √(v.p a))^2
def dist (u v : Law A) := √(square u v)
def score (u : Law A) (z a : A) := log (u.p a) - log (u.p z)
def val (u : Law A) (z : A) := ∑ a, u.p a * score u z a

lemma dist_sq (u v : Law A) : dist u v ^ 2 = square u v :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma root_close (u v : Law A) (a : A) : |√(u.p a) - √(v.p a)| ≤ dist u v := by
  have h : (√(u.p a) - √(v.p a))^2 ≤ square u v :=
    Finset.single_le_sum (f := fun i => (√(u.p i) - √(v.p i))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ dist u v from Real.sqrt_nonneg _)).mp (by rw [sq_abs, dist_sq]; exact h)

lemma one_log {x y l D : ℝ} (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y)
    (hd : 0 ≤ D) (hd' : x-y ≤ D) : log x - log y ≤ D/l := by
  have hx' := hl.trans_le hx
  have hy' := hl.trans_le hy
  rw [← Real.log_div hx'.ne' hy'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans
  rw [show x/y-1 = (x-y)/y by field_simp]
  exact (div_le_div_of_nonneg_right hd' hy'.le).trans (div_le_div_of_nonneg_left hd hl hy)

lemma log_control (u v : Law A) {l : ℝ} (hl : 0 < l)
    (hu : ∀ a, l ≤ √(u.p a)) (hv : ∀ a, l ≤ √(v.p a)) (a : A) :
    |log (u.p a) - log (v.p a)| ≤ 2*dist u v / l := by
  obtain ⟨hm,hp⟩ := abs_le.mp (root_close u v a)
  have h := one_log hl (hu a) (hv a) (show 0 ≤ dist u v from Real.sqrt_nonneg _) hp
  have h' := one_log hl (hv a) (hu a) (show 0 ≤ dist u v from Real.sqrt_nonneg _) (by linarith)
  rw [Real.log_sqrt (u.pos a).le, Real.log_sqrt (v.pos a).le] at h h'
  rw [mul_div_assoc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem score_control (u v : Law A) {l : ℝ} (hl : 0 < l)
    (hu : ∀ a, l ≤ √(u.p a)) (hv : ∀ a, l ≤ √(v.p a)) (z a : A) :
    |score u z a - score v z a| ≤ 4*dist u v/l := by
  obtain ⟨ha,ha'⟩ := abs_le.mp (log_control u v hl hu hv a)
  obtain ⟨hz,hz'⟩ := abs_le.mp (log_control u v hl hu hv z)
  unfold score
  rw [mul_div_assoc] at ha ha' hz hz' ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem action_control (u v : Law A) :
    ∑ a, |u.p a - v.p a| ≤ 2 * dist u v := by
  let f (a : A) := |√(u.p a) - √(v.p a)|
  let g (a : A) := √(u.p a) + √(v.p a)
  have hg (a : A) : 0 ≤ g a := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hfg (a : A) : |u.p a - v.p a| = f a * g a := by
    unfold f
    rw [← abs_of_nonneg (hg a), ← abs_mul]
    unfold g
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (u.pos a).le, Real.sq_sqrt (v.pos a).le]
  have hgg : (∑ a, g a ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ a, 2*(u.p a + v.p a) := Finset.sum_le_sum (by
        intro a _
        unfold g
        nlinarith [Real.sq_sqrt (u.pos a).le, Real.sq_sqrt (v.pos a).le,
          sq_nonneg (√(u.p a) - √(v.p a))])
      _ = 4 := by rw [← Finset.mul_sum,Finset.sum_add_distrib,u.total,v.total]; norm_num
  have hff : ∑ a, f a ^ 2 = dist u v ^ 2 := by rw [dist_sq]; simp [f,square]
  simp only [hfg]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [hff] at h
  apply (sq_le_sq₀ (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hg a))
    (mul_nonneg (by norm_num) (show 0 ≤ dist u v from Real.sqrt_nonneg _))).mp
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hgg (sq_nonneg (dist u v))])

theorem val_control (u v : Law A) {l t : ℝ} (hl : 0 < l)
    (hu : ∀ a, l ≤ √(u.p a)) (hv : ∀ a, l ≤ √(v.p a)) (z : A)
    (h : ∀ a, |score u z a| ≤ t) :
    |val u z - val v z| ≤ 4*dist u v/l + 2*t*dist u v := by
  have h0 : 0 ≤ t := (abs_nonneg _).trans (h z)
  unfold val
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, (|u.p a - v.p a| * t + v.p a * (4*dist u v/l)) := by
      refine Finset.sum_le_sum ?_
      intro a _
      rw [show u.p a * score u z a - v.p a * score v z a =
          (u.p a - v.p a) * score u z a + v.p a * (score u z a - score v z a) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (v.pos a)]
      exact add_le_add (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (score_control u v hl hu hv z a) (v.pos a).le)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, v.total]
      linarith [mul_le_mul_of_nonneg_right (action_control u v) h0]

lemma affinity (u v : Law A) :
    ∑ a, √(u.p a) * √(v.p a) = 1 - square u v/2 := by
  have h : square u v = ∑ a, (u.p a + v.p a - 2*(√(u.p a)*√(v.p a))) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    nlinarith [Real.sq_sqrt (u.pos a).le, Real.sq_sqrt (v.pos a).le]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, u.total, v.total, ← Finset.mul_sum] at h
  linarith


variable {I : Type} [Fintype I] [DecidableEq I]

def sample (u : I → Law A) (x : I → A) := ∏ i, (u i).p (x i)
def discrepancy (u v : I → Law A) := ∑ i, square (u i) (v i)
def statistic (u v : I → Law A) (x : I → A) :=
  exp (discrepancy u v/2) * (√(sample v x) / √(sample u x))

omit [DecidableEq I] in
lemma sample_pos (u : I → Law A) (x : I → A) : 0 < sample u x :=
  Finset.prod_pos fun i _ => (u i).pos _

lemma sample_normal (u : I → Law A) : ∑ x, sample u x = 1 := by
  unfold sample
  rw [← Fintype.prod_sum (κ := fun _ : I => A) (fun i a => (u i).p a)]
  simp [Law.total]

omit [DecidableEq I] in
lemma likelihood_product (u v : I → Law A) (x : I → A) :
    sample u x * statistic u v x =
    exp (discrepancy u v/2) * ∏ i, (√((u i).p (x i)) * √((v i).p (x i))) := by
  have hu := Real.sqrt_pos.mpr (sample_pos u x)
  have hs (w : I → Law A) : ∏ i, √((w i).p (x i)) = √(sample w x) := by
    have hn : 0 ≤ ∏ i, √((w i).p (x i)) := Finset.prod_nonneg (fun _ _ => sqrt_nonneg _)
    have ht : (∏ i, √((w i).p (x i)))^2 = sample w x := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun i _ => Real.sq_sqrt ((w i).pos _).le)
    rw [← ht,Real.sqrt_sq hn]
  rw [Finset.prod_mul_distrib, hs, hs, statistic]
  field_simp
  rw [Real.sq_sqrt (sample_pos u x).le, mul_comm]

theorem likelihood_budget (u v : I → Law A) :
    ∑ x, sample u x * statistic u v x ≤ 1 := by
  simp_rw [likelihood_product]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (κ := fun _ : I => A)
    (fun i a => √((u i).p a) * √((v i).p a))]
  have hu : ∏ i, (∑ a, √((u i).p a) * √((v i).p a)) ≤
      ∏ i, exp (-(square (u i) (v i)/2)) := by
    apply Finset.prod_le_prod
    · exact fun i _ => Finset.sum_nonneg fun _ _ => by positivity
    intro i _
    rw [affinity]
    linarith [add_one_le_exp (-(square (u i) (v i)/2))]
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at hu
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hu
  apply (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans
  rw [← exp_add, discrepancy, div_eq_mul_inv, add_neg_cancel, exp_zero]

variable {J : Type} [Fintype J]

-- Union bound for any data-dependent choice among the net points.
theorem selected_tail [Nonempty J] (u : I → Law A) (v : J → I → Law A) (j : (I → A) → J)
    {d : ℝ} (hd : 0 < d) (B : Finset (I → A))
    (hb : ∀ x ∈ B, (Fintype.card J:ℝ) / d ≤ statistic u (v (j x)) x) :
    ∑ x ∈ B, sample u x ≤ d := by
  have hp : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have nn (x : I → A) (t : J) : 0 ≤ sample u x * statistic u (v t) x := by
    have hx := sample_pos u x
    unfold statistic
    positivity
  apply le_of_mul_le_mul_right _ (div_pos hp hd)
  rw [mul_comm d, div_mul_cancel₀ _ hd.ne', Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ B, ∑ t, sample u x * statistic u (v t) x := by
      refine Finset.sum_le_sum ?_
      intro x hx
      exact (mul_le_mul_of_nonneg_left (hb x hx) (sample_pos _ _).le).trans
        (Finset.single_le_sum (fun t _ => nn x t) (Finset.mem_univ (j x)))
    _ ≤ ∑ x, ∑ t, sample u x * statistic u (v t) x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ =>
        Finset.sum_nonneg fun t _ => nn x t)
    _ ≤ (Fintype.card J:ℝ) := by
      rw [Finset.sum_comm]
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun t _ => likelihood_budget u (v t)))


theorem likelihood_error [Nonempty J] (u : I → Law A) (v : J → I → Law A)
    (j : (I → A) → J) {d : ℝ} (hd : 0 < d) (a : ℝ)
    (hm : ∀ x t, sample (v t) x ≤ sample (v (j x)) x)
    (ha : ∃ t, ∀ x, log (sample u x) - log (sample (v t) x) ≤ a) :
    ∑ x ∈ Finset.univ.filter (fun x => 2*log ((Fintype.card J:ℝ)/d) + a ≤
      discrepancy u (v (j x))), sample u x ≤ d := by
  apply selected_tail u v j hd
  intro x hx
  have hk : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : 0 < statistic u (v (j x)) x := mul_pos (exp_pos _) (div_pos
    (sqrt_pos.mpr (sample_pos _ _)) (sqrt_pos.mpr (sample_pos _ _)))
  apply (Real.log_le_log_iff (div_pos hk hd) hs).mp
  rw [statistic, Real.log_mul (exp_pos _).ne' (div_pos (sqrt_pos.mpr (sample_pos _ _))
    (sqrt_pos.mpr (sample_pos _ _))).ne', Real.log_exp,
    Real.log_div (sqrt_pos.mpr (sample_pos _ _)).ne' (sqrt_pos.mpr (sample_pos _ _)).ne',
    Real.log_sqrt (sample_pos _ _).le, Real.log_sqrt (sample_pos _ _).le]
  obtain ⟨t,ht⟩ := ha
  linarith [(Finset.mem_filter.mp hx).2, ht x, Real.log_le_log (sample_pos _ _) (hm x t)]


-- Clipped scores yield the advertised square-root floor and exact log odds.
def denom (r : A → ℝ) := ∑ a, exp (r a)

lemma denom_pos [Nonempty A] (r : A → ℝ) : 0 < denom r :=
  Finset.sum_pos (fun a _ => exp_pos (r a)) Finset.univ_nonempty

def choice [Nonempty A] (r : A → ℝ) : Law A where
  p a := exp (r a) / denom r
  pos a := div_pos (exp_pos _) (denom_pos _)
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (denom_pos r).ne'

theorem odds [Nonempty A] (r : A → ℝ) (z : A) (hz : r z = 0) (a : A) :
    score (choice r) z a = r a := by
  simp [score,choice,Real.log_div (exp_pos _).ne' (denom_pos _).ne',hz]

theorem lower_floor [Nonempty A] (r : A → ℝ) {t : ℝ} (h : ∀ a, 0 ≤ r a ∧ r a ≤ t) (a : A) :
    1 / (√(Fintype.card A:ℝ) * exp (t/2)) ≤ √((choice r).p a) := by
  have hp : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : denom r ≤ (Fintype.card A:ℝ) * exp t := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => Real.exp_le_exp.mpr (h a).2))
  apply (Real.le_sqrt (by positivity) ((choice r).pos a).le).mpr
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hp.le, sq (exp _), ← exp_add, add_halves]
  exact (div_le_div_of_nonneg_left zero_le_one (denom_pos r) hd).trans
    (div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr (h a).1) (denom_pos r).le)

lemma log_step [Nonempty A] (r s : A → ℝ) {e : ℝ} (h : ∀ a, |r a-s a| ≤ e) (a : A) :
    log ((choice r).p a) - log ((choice s).p a) ≤ 2*e := by
  have hd : denom s ≤ exp e * denom r := by
    unfold denom
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith [(abs_le.mp (h i)).1]))
  have h' := Real.log_le_log (denom_pos s) hd
  rw [Real.log_mul (exp_pos _).ne' (denom_pos _).ne', Real.log_exp] at h'
  simp only [choice, Real.log_div (exp_pos _).ne' (denom_pos _).ne', Real.log_exp]
  linarith [(abs_le.mp (h a)).2]

omit [DecidableEq I] in
theorem net_slack [Nonempty A] (r s : I → A → ℝ) {e : ℝ} (h : ∀ i a, |r i a-s i a| ≤ e)
    (x : I → A) :
    log (sample (fun i => choice (r i)) x) - log (sample (fun i => choice (s i)) x) ≤
      (Fintype.card I:ℝ)*(2*e) := by
  have ht (w : I → Law A) : log (sample w x) = ∑ i, log ((w i).p (x i)) :=
    Real.log_prod Finset.univ (fun i => (w i).p (x i)) (fun i _ => ((w i).pos _).ne')
  rw [ht,ht,← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => log_step (r i) (s i) (h i) (x i))

end


example : ∀ (j : ℕ) (live : Bool), ∑ w, rest j live w = 1 := FrontierRL.Anchor524.rest_normal
#print axioms FrontierRL.Anchor524.rest_normal
example : ∀ (m : ℕ) (p : ℝ), ∑ x, weight m p x = 1 := FrontierRL.Anchor524.weight_normal
#print axioms FrontierRL.Anchor524.weight_normal
example : ∀ {m : ℕ} (μ : Batch m → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] (R : Batch m → ℝ), (∀ x, through x → R x < 1/2) → 3/8 ≤ batchRisk μ R 0 ∨ 3/8 ≤ batchRisk μ R 1 := FrontierRL.Anchor524.full_test
#print axioms FrontierRL.Anchor524.full_test
example : ∀ {C : ℝ}, 0 < C → ∀ g : ℕ → ℝ, (∀ h, 0 < g h) → ∀ (μ : ∀ m, Batch m → Measure ℝ) [∀ m x, IsProbabilityMeasure (μ m x)] (R : ∀ m, Batch m → ℝ), (∀ m x, through x → R m x = radius C (g (H m)) m) → (∀ m, 2 ≤ n m → batchRisk (μ m) (R m) 0 ≤ 1/4) → (∀ m, 2 ≤ n m → batchRisk (μ m) (R m) 1 ≤ 1/4) → ∀ {c : ℝ}, c < 1/2 → ∀ᶠ h : ℕ in atTop, c < log (g h) / h := FrontierRL.Anchor524.uniform_obstruction
#print axioms FrontierRL.Anchor524.uniform_obstruction
example : ∀ {A : Type} [Fintype A] (u v : Law A) {l : ℝ}, 0 < l → (∀ a, l ≤ √(u.p a)) → (∀ a, l ≤ √(v.p a)) → ∀ z a, |score u z a - score v z a| ≤ 4*dist u v/l := FrontierRL.Anchor524.score_control
#print axioms FrontierRL.Anchor524.score_control
example : ∀ {A : Type} [Fintype A] (u v : Law A), ∑ a, |u.p a - v.p a| ≤ 2 * dist u v := FrontierRL.Anchor524.action_control
#print axioms FrontierRL.Anchor524.action_control
example : ∀ {A : Type} [Fintype A] (u v : Law A) {l t : ℝ}, 0 < l → (∀ a, l ≤ √(u.p a)) → (∀ a, l ≤ √(v.p a)) → ∀ z, (∀ a, |score u z a| ≤ t) → |val u z - val v z| ≤ 4*dist u v/l + 2*t*dist u v := FrontierRL.Anchor524.val_control
#print axioms FrontierRL.Anchor524.val_control
example : ∀ {A : Type} [Fintype A] {I : Type} [Fintype I] [DecidableEq I] {J : Type} [Fintype J] [Nonempty J] (u : I → Law A) (v : J → I → Law A) (j : (I → A) → J) {d : ℝ}, 0 < d → ∀ a : ℝ, (∀ x t, sample (v t) x ≤ sample (v (j x)) x) → (∃ t, ∀ x, log (sample u x) - log (sample (v t) x) ≤ a) → ∑ x ∈ Finset.univ.filter (fun x => 2*log ((Fintype.card J:ℝ)/d) + a ≤ discrepancy u (v (j x))), sample u x ≤ d := FrontierRL.Anchor524.likelihood_error
#print axioms FrontierRL.Anchor524.likelihood_error
example : ∀ {A : Type} [Fintype A] [Nonempty A] (r : A → ℝ) (z : A), r z = 0 → ∀ a, score (choice r) z a = r a := FrontierRL.Anchor524.odds
#print axioms FrontierRL.Anchor524.odds
example : ∀ {A : Type} [Fintype A] [Nonempty A] (r : A → ℝ) {t : ℝ}, (∀ a, 0 ≤ r a ∧ r a ≤ t) → ∀ a, 1 / (√(Fintype.card A:ℝ) * exp (t/2)) ≤ √((choice r).p a) := FrontierRL.Anchor524.lower_floor
#print axioms FrontierRL.Anchor524.lower_floor
example : ∀ {A : Type} [Fintype A] {I : Type} [Fintype I] [Nonempty A] (r s : I → A → ℝ) {e : ℝ}, (∀ i a, |r i a-s i a| ≤ e) → ∀ x, log (sample (fun i => choice (r i)) x) - log (sample (fun i => choice (s i)) x) ≤ (Fintype.card I:ℝ)*(2*e) := FrontierRL.Anchor524.net_slack
#print axioms FrontierRL.Anchor524.net_slack

end FrontierRL.Anchor524

namespace FrontierRL.Anchor524
open Real

noncomputable section

-- The effective horizon also controls saturation for a discounted demonstrator.
def horizon (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 1 + γ * horizon γ j

def suffix (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => go (1 + γ * suffix γ j) * (1 + γ * suffix γ j)

lemma suffix_step (γ : ℝ) (j : ℕ) :
    suffix γ (j+1) = 1 + γ * suffix γ j - missed (1 + γ * suffix γ j) := by
  rw [suffix,go,missed]
  field_simp
  ring

lemma horizon_range {γ : ℝ} (hg : 0 ≤ γ) (j : ℕ) :
    0 ≤ horizon γ j ∧ horizon γ j/2 ≤ suffix γ j ∧ suffix γ j ≤ horizon γ j := by
  induction j with
  | zero => norm_num [horizon,suffix]
  | succ j ih =>
    obtain ⟨hp,hl,hu⟩ := ih
    have hn : 0 ≤ suffix γ j := by linarith
    have h : 0 ≤ 1 + γ * suffix γ j := by positivity
    rw [horizon, suffix_step]
    refine ⟨by positivity,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hl hg,missed_le_half h]
    have ht : 0 ≤ missed (1 + γ * suffix γ j) := by unfold missed; positivity
    linarith [mul_le_mul_of_nonneg_left hu hg]

def allowance (x : ℝ) := 4 * (1 - exp (-x/4))

lemma tangent (x y : ℝ) : (x-y+1) * exp y ≤ exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
  rwa [← exp_add,sub_add_cancel] at h

lemma concave_step {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 1) (x : ℝ) :
    γ * allowance x ≤ allowance (γ*x) := by
  have h := mul_le_mul_of_nonneg_left (tangent 0 (-(γ*x)/4)) (sub_nonneg.mpr hu)
  rw [exp_zero] at h
  have h' := mul_le_mul_of_nonneg_left (tangent (-x/4) (-(γ*x)/4)) hg
  unfold allowance
  linarith

lemma allowance_step (x : ℝ) :
    allowance x + exp (-(1+x)/4) ≤ allowance (1+x) := by
  unfold allowance
  linarith [tangent (-x/4) (-(1+x)/4)]

lemma loss_decay {q : ℝ} (hq : 0 ≤ q) : missed q ≤ exp (-q/2) := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ q/4+1) (add_one_le_exp (q/4)) 2
  rw [sq (exp _),← exp_add, show q/4+q/4 = q/2 by ring] at h
  have ht : q ≤ exp (q/2) := by nlinarith [sq_nonneg (q-4)]
  rw [missed,div_le_iff₀ (by positivity),mul_add,mul_one, ← exp_add,
    show -q/2+q=q/2 by ring]
  linarith [exp_pos (-q/2)]

theorem discounted_loss {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 1) (j : ℕ) :
    horizon γ j - suffix γ j ≤ allowance (horizon γ j) := by
  induction j with
  | zero => norm_num [horizon,suffix,allowance]
  | succ j ih =>
    obtain ⟨hp,hl,_⟩ := horizon_range hg j
    have h : (1 + γ * horizon γ j)/2 ≤ 1 + γ * suffix γ j := by
      linarith [mul_le_mul_of_nonneg_left hl hg]
    have hd := (loss_decay (show 0 ≤ 1 + γ * suffix γ j by
      linarith [mul_nonneg hg hp])).trans
      (exp_le_exp.mpr (show -(1 + γ * suffix γ j)/2 ≤ -(1 + γ * horizon γ j)/4 by linarith))
    rw [horizon,suffix_step]
    linarith [mul_le_mul_of_nonneg_left ih hg,concave_step hg hu (horizon γ j),
      allowance_step (γ * horizon γ j)]

theorem discounted_event {γ b : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 1) (hb : 0 ≤ b)
    (j : ℕ) (k : ℕ) (hk : (k:ℝ) ≤ 2 * exp (horizon γ (j+1) - 10)) :
    3/4 ≤ go (b + γ * suffix γ j) ^ k := by
  let q := b + γ * suffix γ j
  let y := horizon γ (j+1) - 10
  have h' : horizon γ j - suffix γ j ≤ 4 := by
    apply (discounted_loss hg hu j).trans
    unfold allowance
    linarith [exp_pos (-(horizon γ j)/4)]
  have hq : y+5 ≤ q := by
    dsimp only [y,q]
    rw [horizon]
    linarith [mul_le_mul_of_nonneg_left h' hg]
  have h5 : 8 ≤ exp 5 := by
    rw [show (5:ℝ)= 2 + 3 by norm_num, exp_add]
    nlinarith [add_one_le_exp 2, add_one_le_exp 3]
  have he : 4 * (k:ℝ) ≤ 1 + exp q := by
    have hx := exp_le_exp.mpr hq
    rw [exp_add] at hx
    change (k:ℝ) ≤ 2 * exp y at hk
    linarith [mul_le_mul_of_nonneg_left h5 (exp_pos y).le]
  have hx := one_add_mul_le_pow (show -2 ≤ go q - 1 by linarith [(go_range q).1]) k
  rw [show 1 + (go q - 1) = go q by ring] at hx
  apply le_trans _ hx
  rw [show go q - 1 = -(1/(1+exp q)) by unfold go; field_simp; ring,
    mul_neg, ← mul_div_assoc, mul_one]
  have h : (k:ℝ) / (1 + exp q) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end


example : ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ j, horizon γ j - suffix γ j ≤ allowance (horizon γ j) := FrontierRL.Anchor524.discounted_loss
#print axioms FrontierRL.Anchor524.discounted_loss
example : ∀ {γ b : ℝ}, 0 ≤ γ → γ ≤ 1 → 0 ≤ b → ∀ j k : ℕ, (k:ℝ) ≤ 2 * exp (horizon γ (j+1) - 10) → 3/4 ≤ go (b + γ * suffix γ j) ^ k := FrontierRL.Anchor524.discounted_event
#print axioms FrontierRL.Anchor524.discounted_event

end FrontierRL.Anchor524

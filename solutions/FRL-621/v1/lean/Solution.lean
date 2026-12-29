import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing frozen values

The main result takes actual layered records, one per visit. A target
is the conditional mean of reward plus the value at the old snapshot.
The observation used for training is reward plus the old value at the
realized successor. A decision uses the action with maximal upper quote.
The lower quote at that action need not be a maximal lower quote.
-/

namespace StaleValues
open Finset
noncomputable section

abbrev Row (d : ℕ) := Fin d → ℝ

structure Visit where
  reward : ℝ
  oldTop : ℝ
  oldBase : ℝ
  nowTop : ℝ
  nowBase : ℝ
  targetTop : ℝ
  targetBase : ℝ
  fitTop : ℝ
  fitBase : ℝ
  radius : ℝ
  upper : ℝ
  lower : ℝ

def width (v : Visit) := v.upper - v.lower
def old (v : Visit) := v.oldTop - v.oldBase
def fresh (v : Visit) := v.nowTop - v.nowBase
def flux (v : Visit) := v.upper - v.reward - v.nowTop
def cost (ρ : ℝ) (v : Visit) := old v - (1+ρ)*fresh v
def noise (v : Visit) := v.targetTop - v.reward - v.oldTop
def spread (v : Visit) := v.targetTop - v.targetBase - old v

structure Good (v : Visit) : Prop where
  rad : 0 ≤ v.radius
  top : |v.fitTop - v.targetTop| ≤ v.radius
  base : |v.fitBase - v.targetBase| ≤ v.radius
  upper : v.upper ≤ v.fitTop + v.radius
  lower : v.fitBase - v.radius ≤ v.lower
  interval : v.lower ≤ v.upper
  shrinkTop : v.nowTop ≤ v.oldTop
  shrinkBase : v.oldBase ≤ v.nowBase
  order : v.nowBase ≤ v.nowTop

def candidate_stmt : Prop :=
  ∀ {q a b u l c : ℝ}, |u-a| ≤ c → |l-b| ≤ c → b ≤ q → q ≤ a →
    l-c ≤ q ∧ q ≤ u+c ∧ (u+c)-(l-c) ≤ a-b+4*c

theorem candidate : candidate_stmt := by
  intro q a b u l c hu hl hb ha
  obtain ⟨u₁,u₂⟩ := abs_le.mp hu
  obtain ⟨l₁,l₂⟩ := abs_le.mp hl
  exact ⟨by linarith, by linarith, by linarith⟩

def intersection_stmt : Prop :=
  ∀ {a b u v q : ℝ}, a ≤ q → q ≤ b → u ≤ q → q ≤ v →
    max a u ≤ q ∧ q ≤ min b v ∧ min b v - max a u ≤ b-a

theorem intersection : intersection_stmt := by
  intro a b u v q ha hb hu hv
  exact ⟨max_le ha hu, le_min hb hv, sub_le_sub (min_le_left _ _) (le_max_left _ _)⟩

def greedy_stmt : Prop :=
  ∀ {a : ℕ} (q l u : Row a) (i j k : Fin a),
    (∀ z, l z ≤ q z) → (∀ z, q z ≤ u z) → (∀ z, u z ≤ u i) →
    (∀ z, l z ≤ l j) → (∀ z, q z ≤ q k) →
    q k - q i ≤ u i - l i ∧ l j ≤ q k ∧ q k ≤ u i ∧ u i - l j ≤ u i - l i

theorem greedy : greedy_stmt := by
  intro a q l u i j k hl hu hi hj hk
  have h := (hu k).trans (hi k)
  exact ⟨sub_le_sub h (hl i), (hl j).trans (hk j), h, sub_le_sub le_rfl (hj i)⟩

def charge_range_stmt : Prop :=
  ∀ {v : Visit} {ρ h : ℝ}, Good v → 0 ≤ ρ → old v ≤ h →
    -ρ*h ≤ cost ρ v ∧ cost ρ v ≤ h

theorem charge_range : charge_range_stmt := by
  intro v ρ h hv hp hh
  have hx : fresh v ≤ old v := sub_le_sub hv.shrinkTop hv.shrinkBase
  have hn : 0 ≤ fresh v := sub_nonneg.mpr hv.order
  unfold cost
  constructor <;> linarith [mul_le_mul_of_nonneg_left (hx.trans hh) hp, mul_nonneg hp hn]

def width_step_stmt : Prop :=
  ∀ {v : Visit} (ρ : ℝ), Good v →
    width v ≤ (1+ρ)*fresh v + (4*v.radius + cost ρ v + spread v)

theorem width_step : width_step_stmt := by
  intro v ρ hv
  have a := (abs_le.mp hv.top).2
  have b := (abs_le.mp hv.base).1
  unfold width cost spread
  linarith [hv.upper, hv.lower]

def value_step_stmt : Prop :=
  ∀ {v : Visit} (ρ : ℝ), Good v →
    flux v ≤ ρ*fresh v + (2*v.radius + cost ρ v + noise v)

theorem value_step : value_step_stmt := by
  intro v ρ hv
  have a := (abs_le.mp hv.top).2
  unfold flux cost noise old fresh
  linarith [hv.upper, hv.shrinkBase]

/- Each layer is a finite collection of visits. Sum the centered terms
before taking their maximum. A sum of per-visit maxima is unnecessary. -/

abbrev Layer (T : ℕ) := Fin T → Visit

def total {T} (v : Layer T) (f : Visit → ℝ) := ∑ t, f (v t)

def fee {T} (ρ : ℝ) (v : Layer T) :=
  4 * total v Visit.radius + total v (cost ρ) + max (total v spread) (total v noise)

def layer_step_stmt : Prop :=
  ∀ {T} {v : Layer T} (ρ : ℝ), (∀ i, Good (v i)) →
    total v width ≤ (1+ρ)*total v fresh + fee ρ v ∧
    total v flux ≤ ρ*total v fresh + fee ρ v

theorem layer_step : layer_step_stmt := by
  intro T v ρ hv
  have w := Finset.sum_le_sum (s := univ) fun i _ => width_step ρ (hv i)
  have f := Finset.sum_le_sum (s := univ) fun i _ => value_step ρ (hv i)
  have c : 0 ≤ total v Visit.radius := Finset.sum_nonneg fun i _ => (hv i).rad
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at w f
  have hs := le_max_left (total v spread) (total v noise)
  have hn := le_max_right (total v spread) (total v noise)
  unfold fee
  unfold total at c hs hn ⊢
  constructor <;> linarith

def balance_stmt : Prop :=
  ∀ {d s w F a ρ : ℝ}, 0 ≤ ρ → 1 ≤ a → w ≤ s →
    d ≤ ρ*w + F → ∀ u, u ≤ (1+ρ)*w + F →
    d + (a-1)*u ≤ a*F + (a*(1+ρ)-1)*s

theorem balance : balance_stmt := by
  intro d s w F a ρ hp ha hw hd u hu
  have aux := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha)
  have am : 0 ≤ a * (1+ρ)-1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hw am]

def weight (ρ : ℝ) (i : ℕ) := (1+ρ)^i

def weight_ge_stmt : Prop :=
  ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ i, 1 ≤ weight ρ i

theorem weight_ge : weight_ge_stmt := by
  intro ρ hr i
  unfold weight
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    nlinarith

def transport_stmt : Prop :=
  ∀ {H : ℕ} (s : Row (H+1)) (r : Row H),
    (∀ i : Fin H, s i.castSucc ≤ r i + s i.succ) →
    s 0 ≤ (∑ i, r i) + s (Fin.last H)

theorem transport : transport_stmt := by
  intro H s r he
  induction H with
  | zero => simp [Fin.last]
  | succ H ih =>
    have h := ih (fun i => s i.castSucc) (fun i => r i.castSucc)
      (fun i => he i.castSucc)
    rw [Fin.sum_univ_castSucc r, add_assoc (∑ i : Fin H, r i.castSucc)]
    exact h.trans (add_le_add le_rfl (he (Fin.last H)))

structure Chain {T H : ℕ} (v : Fin H → Layer T) (A W : Row (H+1)) : Prop where
  current : ∀ i : Fin H, A i.castSucc = total (v i) Visit.upper
  carry : ∀ i : Fin H, A i.succ = total (v i) Visit.nowTop
  currentWidth : ∀ i : Fin H, W i.castSucc = total (v i) width
  dominate : ∀ i : Fin H, total (v i) fresh ≤ W i.succ
  finish : A (Fin.last H) = 0
  lastWidth : W (Fin.last H) = 0

def potential {H : ℕ} (A W : Row (H+1)) (ρ : ℝ) : Row (H+1) :=
  fun i => A i + (weight ρ i.val - 1) * W i

def flux_formula_stmt : Prop :=
  ∀ {T} (v : Layer T),
    total v flux = total v Visit.upper - total v Visit.reward - total v Visit.nowTop

theorem flux_formula : flux_formula_stmt := by
  intro T v
  simp only [total, flux, Finset.sum_sub_distrib]

def layer_budget_stmt : Prop :=
  ∀ {T H : ℕ} {v : Fin H → Layer T} {A W : Row (H+1)} {ρ : ℝ},
    0 ≤ ρ → Chain v A W → (∀ i t, Good (v i t)) → ∀ i : Fin H,
    potential A W ρ i.castSucc ≤ (total (v i) Visit.reward + weight ρ i.val * fee ρ (v i)) +
      potential A W ρ i.succ

theorem layer_budget : layer_budget_stmt := by
  intro T H v A W ρ hp hc hv i
  have ⟨hu,hd⟩ := layer_step ρ (hv i)
  have he := balance hp (weight_ge hp i.val) (hc.dominate i) hd _ hu
  rw [flux_formula] at he
  unfold potential
  rw [hc.current i, hc.currentWidth i, hc.carry i]
  change total (v i) Visit.upper + (weight ρ i.val - 1)*total (v i) width ≤
    _ + (total (v i) Visit.nowTop + (weight ρ (i.val+1) - 1)*W i.succ)
  rw [show weight ρ (i.val+1) = weight ρ i.val * (1+ρ) by unfold weight; rw [pow_succ]]
  linarith

/- A pathwise regret bound on arbitrary finite arrays with simultaneous
coverage. No bound on the target replacement count is an input here.
The underlying event must control each of the two centered sums. -/

def target_budget_stmt : Prop :=
  ∀ {T H : ℕ} {v : Fin H → Layer T} {A W : Row (H+1)}
    {ρ optimum played slack : ℝ},
    0 ≤ ρ → Chain v A W → (∀ i t, Good (v i t)) → optimum ≤ A 0 →
    (∑ i, total (v i) Visit.reward) - played ≤ slack →
    optimum - played ≤ (∑ i : Fin H, weight ρ i.val * fee ρ (v i)) + slack

theorem target_budget : target_budget_stmt := by
  intro T H v A W ρ optimum played slack hp hc hv h0 he
  have ht := transport (potential A W ρ)
    (fun i => total (v i) Visit.reward + weight ρ i.val * fee ρ (v i))
    (layer_budget hp hc hv)
  have ha : potential A W ρ 0 = A 0 := by simp [potential, weight]
  have hb : potential A W ρ (Fin.last H) = 0 := by
    simp only [potential, hc.finish, hc.lastWidth, mul_zero, add_zero]
  rw [ha, hb, add_zero, Finset.sum_add_distrib] at ht
  linarith

def weight_upper_stmt : Prop :=
  ∀ (i : ℕ) {ρ : ℝ}, 0 ≤ ρ → i * ρ ≤ 1 → weight ρ i ≤ Real.exp 1

theorem weight_upper : weight_upper_stmt := by
  intro i ρ hp hi
  have ht : 1+ρ ≤ Real.exp ρ := by linarith [Real.add_one_le_exp ρ]
  have hm := pow_le_pow_left₀ (show 0 ≤ 1+ρ by linarith) ht i
  rw [← Real.exp_nat_mul] at hm
  exact hm.trans (Real.exp_le_exp.mpr hi)

def uniform_price_stmt : Prop :=
  ∀ {H : ℕ} {ρ B : ℝ} {p : Row H}, 0 ≤ ρ → (H:ℝ)*ρ ≤ 1 →
    0 ≤ B → (∀ i, p i ≤ B) →
    (∑ i : Fin H, weight ρ i.val * p i) ≤ Real.exp 1 * H * B

theorem uniform_price : uniform_price_stmt := by
  intro H ρ B p hp hh hb he
  calc
    _ ≤ ∑ _ : Fin H, Real.exp 1 * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ht : (i.val:ℝ) ≤ H := Nat.cast_le.mpr i.isLt.le
      have hw := weight_upper i.val hp ((mul_le_mul_of_nonneg_right ht hp).trans hh)
      exact (mul_le_mul_of_nonneg_left (he i) (zero_le_one.trans (weight_ge hp _))).trans
        (mul_le_mul_of_nonneg_right hw hb)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def bounded_prices_stmt : Prop :=
  ∀ {T H : ℕ} {v : Fin H → Layer T} {A W : Row (H+1)}
    {ρ optimum played slack B : ℝ},
    0 ≤ ρ → (H:ℝ)*ρ ≤ 1 → Chain v A W → (∀ i t, Good (v i t)) →
    optimum ≤ A 0 → (∑ i, total (v i) Visit.reward) - played ≤ slack →
    0 ≤ B → (∀ i, fee ρ (v i) ≤ B) →
    optimum - played ≤ Real.exp 1 * H * B + slack

theorem bounded_prices : bounded_prices_stmt := by
  intro T H v A W ρ optimum played slack B hp hh hc hv h0 he hb hf
  have ht := target_budget hp hc hv h0 he
  linarith [uniform_price hp hh hb hf]

def compress_stmt : Prop :=
  ∀ {T} (v : Layer T) (ρ : ℝ) {r c m : ℝ},
    total v Visit.radius ≤ r → total v (cost ρ) ≤ c →
    total v spread ≤ m → total v noise ≤ m → fee ρ v ≤ 4*r+c+m

theorem compress : compress_stmt := by
  intro T v ρ r c m hr hc hs hn
  unfold fee
  linarith [max_le hs hn]

/- A nonzero gap with strict shrinkage, a nonzero radius in the last
layer and a terminal width of zero. The realized return equals the
played value. Both fees and the chain can be checked independently. -/

def firstVisit : Visit := ⟨0,1,0,5/16,1/4,1,0,1,0,0,1,0⟩
def lastVisit : Visit := ⟨1/4,0,0,0,0,1/4,1/4,1/4,1/4,1/16,5/16,1/4⟩
def demo (i : Fin 2) (_ : Fin 1) := if i.val = 0 then firstVisit else lastVisit
def high (i : Fin 3) : ℝ := if i.val = 0 then 1 else if i.val = 1 then 5/16 else 0
def band (i : Fin 3) : ℝ := if i.val = 0 then 1 else if i.val = 1 then 1/16 else 0

def demo_chain_stmt : Prop := Chain demo high band ∧ (∀ i t, Good (demo i t))

theorem demo_chain : demo_chain_stmt := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num [high, total, demo, firstVisit, lastVisit]
    · intro i
      fin_cases i <;> norm_num [high, total, demo, firstVisit, lastVisit]
    · intro i
      fin_cases i <;> norm_num [band, total, width, demo, firstVisit, lastVisit]
    · intro i
      fin_cases i <;> norm_num [band, total, fresh, demo, firstVisit, lastVisit]
    · norm_num [high, Fin.last]
    · norm_num [band, Fin.last]
  · intro i t
    fin_cases i <;> constructor <;> norm_num [demo, firstVisit, lastVisit]

def demo_bound_stmt : Prop :=
  let price := ∑ i : Fin 2, weight (1/2) i.val * fee (1/2) (demo i)
  (0:ℝ) < 1 - 1/4 ∧ 1 - 1/4 ≤ price ∧ price = 41/32

theorem demo_bound : demo_bound_stmt := by
  have hc : Chain demo high band ∧ (∀ i t, Good (demo i t)) := demo_chain
  have he := target_budget (ρ := 1/2) (played := 1/4) (optimum := 1) (slack := 0)
    (by norm_num) hc.1 hc.2 (by norm_num [high])
    (by norm_num [Fin.sum_univ_two, total, demo, firstVisit, lastVisit])
  rw [add_zero] at he
  unfold demo_bound_stmt
  refine ⟨by norm_num, he, ?_⟩
  norm_num [Fin.sum_univ_two, weight, fee, total, spread, noise, cost, old, fresh,
    demo, firstVisit, lastVisit, max_def]

/- Replacements are decided by the data in one cell. The comparison
to the next snapshot in the last lemma is at the visited *inputs*.
In particular it does not require resampling any successor. -/

def overshoot_stmt : Prop :=
  ∀ {a c r r' h u : ℝ} {n : ℕ}, 0 ≤ a → r ≤ r' →
    c ≤ a*n+2*r → u ≤ h → c+u ≤ a*(n+1:ℝ)+2*r'+h

theorem overshoot : overshoot_stmt := by
  intro a c r r' h u n ha hr hc hu
  linarith

def epoch_width_stmt : Prop :=
  ∀ {n : ℕ} (v : Layer n) {a ρ R h : ℝ},
    total v (cost ρ) ≤ a*n+2*R+h → total v spread ≤ R →
    (∑ i, ((v i).targetTop - (v i).targetBase)) ≤
      (1+ρ)*total v fresh + a*n + 3*R + h

theorem epoch_width : epoch_width_stmt := by
  intro n v a ρ R h hc hs
  simp only [total, cost, spread, Finset.sum_sub_distrib, ← Finset.mul_sum] at hc hs ⊢
  linarith

def average_test_stmt : Prop :=
  ∀ {n : ℕ} {x : Row n} {a : ℝ}, a*n < ∑ i, x i → ∃ i, a < x i

theorem average_test : average_test_stmt := by
  intro n x a h
  by_contra hn
  have hall (i : Fin n) : x i ≤ a := le_of_not_gt (fun hx => hn ⟨i,hx⟩)
  have he := Finset.sum_le_sum (s := univ) (fun i _ => hall i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  linarith

def witness_stmt : Prop :=
  ∀ {n : ℕ} (v : Layer n) (f g q : Row n) {a ρ R : ℝ}, 0 ≤ ρ →
    a*n+2*R < total v (cost ρ) →
    (∑ i, (cost ρ (v i) - f i + (1+ρ)*g i)) ≤ 2*R →
    (∀ i, q i ≤ g i) → ∃ i, (1+ρ)*q i+a < f i

theorem witness : witness_stmt := by
  intro n v f g q a ρ R hp hc he hq
  unfold total at hc
  have ha : a*n < ∑ i, (f i - (1+ρ)*g i) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at he
    rw [Finset.sum_sub_distrib]
    linarith
  obtain ⟨i,hi⟩ := average_test ha
  exact ⟨i, by linarith [mul_le_mul_of_nonneg_left (hq i) (show 0 ≤ 1+ρ by linarith)]⟩

def difference_error_stmt : Prop :=
  ∀ {a b f g ε : ℝ}, |a-f| ≤ ε → |b-g| ≤ ε →
    |(a-b)-(f-g)| ≤ 2*ε

theorem difference_error : difference_error_stmt := by
  intro a b f g ε ha hb
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

def dec {n} (x : Row (n+1)) : Row n := fun i => x i.castSucc - x i.succ

def total_dec_stmt : Prop :=
  ∀ {n} (x : Row (n+1)), ∑ i, dec x i = x 0 - x (Fin.last n)

theorem total_dec : total_dec_stmt := by
  intro n x
  have hz : (∑ i : Fin n, x i.castSucc) + x (Fin.last n) =
      (∑ i : Fin n, x i.succ) + x 0 := by
    calc
      _ = ∑ i, x i := (Fin.sum_univ_castSucc x).symm
      _ = _ := by rw [Fin.sum_univ_succ, add_comm]
  rw [show dec x = fun i : Fin n => x i.castSucc - x i.succ from rfl,
    Finset.sum_sub_distrib]
  linarith

/- The width decrements can be evaluated at a common direction. If
one linear map approximates every bounded backup we can use one
error estimate after choosing the signs of all the residuals. -/

def signs {n} (σ : Row n) := ∀ i, σ i = 1 ∨ σ i = -1

def sign_choice_stmt : Prop :=
  ∀ {n} (r : Row n), ∃ σ : Row n, signs σ ∧ ∀ i, σ i * r i = |r i|

theorem sign_choice : sign_choice_stmt := by
  intro n r
  refine ⟨fun i => if 0 ≤ r i then 1 else -1, ?_, ?_⟩
  · intro i
    by_cases h : 0 ≤ r i <;> simp [h]
  · intro i
    by_cases h : 0 ≤ r i
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]

def signed_range_stmt : Prop :=
  ∀ {n} {x : Row (n+1)} {σ : Row n} {H : ℝ},
    (∀ i, 0 ≤ dec x i) → x 0 ≤ H → 0 ≤ x (Fin.last n) → signs σ →
    |∑ i, σ i * dec x i| ≤ H

theorem signed_range : signed_range_stmt := by
  intro n x σ H hx hu hl hs
  calc
    _ ≤ ∑ i, |σ i * dec x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, dec x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hs i with hi | hi <;> simp [hi, abs_of_nonneg (hx i)]
    _ ≤ H := by rw [total_dec]; linarith

def residual_price_stmt : Prop :=
  ∀ {n} {r : Row n} {b : ℝ},
    (∀ σ : Row n, signs σ → (∑ i, σ i * r i) ≤ b) → (∑ i, |r i|) ≤ b

theorem residual_price : residual_price_stmt := by
  intro n r b he
  obtain ⟨σ,hs,ht⟩ := sign_choice r
  calc
    _ = ∑ i, σ i * r i := Finset.sum_congr rfl fun i _ => (ht i).symm
    _ ≤ _ := he σ hs

def direction_sum_stmt : Prop :=
  ∀ {n} {x : Row (n+1)} {y : Row n} {e : ℝ},
    (∀ i, 0 ≤ dec x i) → 0 ≤ x (Fin.last n) →
    (∑ i, |y i - dec x i|) ≤ e → (∑ i, |y i|) ≤ x 0 + e

theorem direction_sum : direction_sum_stmt := by
  intro n x y e hx hl he
  calc
    _ ≤ ∑ i, (dec x i + |y i - dec x i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_le]
      constructor <;> linarith [hx i, le_abs_self (y i - dec x i), neg_le_abs (y i - dec x i)]
    _ ≤ _ := by rw [Finset.sum_add_distrib, total_dec]; linarith

def general_suffix_stmt : Prop :=
  ∀ {n} {x : Row (n+1)} {y : Row n} {ε : ℝ},
    (∀ i, 0 ≤ dec x i) → 0 ≤ x (Fin.last n) →
    (∀ i, |y i - dec x i| ≤ 2*ε) → (∑ i, |y i|) ≤ x 0 + 2*n*ε

theorem general_suffix : general_suffix_stmt := by
  intro n x y ε hx hl he
  apply direction_sum hx hl
  have h := Finset.sum_le_sum (s := univ) (fun i _ => he i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

def linear_suffix_stmt : Prop :=
  ∀ {n} {x : Row (n+1)} {y : Row n} {ε : ℝ},
    (∀ i, 0 ≤ dec x i) → 0 ≤ x (Fin.last n) →
    (∀ σ : Row n, signs σ →
      |(∑ i, σ i * y i) - (∑ i, σ i * dec x i)| ≤ 2*ε) →
    (∑ i, |y i|) ≤ x 0 + 2*ε

theorem linear_suffix : linear_suffix_stmt := by
  intro n x y ε hx hl he
  apply direction_sum hx hl
  apply residual_price
  intro σ hs
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact (abs_le.mp (he σ hs)).2

/- A witness forces a large projection of a newly added segment
compared with the support of all later segments together. -/

def direction_price_stmt : Prop :=
  ∀ {f g u h a r e ρ ε : ℝ}, 0 ≤ h → 0 ≤ ρ →
    (1+ρ)*g+a < f → |u-(f-g)| ≤ 2*ε →
    h ≤ r+g+e → 2*ε+ρ*(r+e) ≤ a → 0 < u ∧ ρ*h ≤ u

theorem direction_price : direction_price_stmt := by
  intro f g u h a r e ρ ε hh hp hw he hs ha
  have ht : ρ*h < u := by linarith [(abs_le.mp he).1, mul_le_mul_of_nonneg_left hs hp]
  exact ⟨lt_of_le_of_lt (mul_nonneg hp hh) ht,ht.le⟩

def general_test_stmt : Prop :=
  ∀ {m K r ρ ε : ℝ}, m ≤ K → 0 ≤ r → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ ε →
    2*ε + ρ*(r+2*m*ε) ≤ (2+2*ρ*K)*ε + r

theorem general_test : general_test_stmt := by
  intro m K r ρ ε hk hr hp hb he
  linarith [mul_le_mul_of_nonneg_right hb hr,
    mul_le_mul_of_nonneg_left hk (mul_nonneg hp he)]

def linear_test_stmt : Prop :=
  ∀ {r ρ ε : ℝ}, 0 ≤ r → ρ ≤ 1 → 0 ≤ ε →
    2*ε + ρ*(r+2*ε) ≤ 4*ε + r

theorem linear_test : linear_test_stmt := by
  intro r ρ ε hr hp he
  linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ r+2*ε by linarith)]

def box_support_stmt : Prop :=
  ∀ {n} {y σ : Row n} {r t : ℝ}, |t| ≤ r → (∀ i, |σ i| ≤ 1) →
    t + (∑ i, σ i * y i) ≤ r + ∑ i, |y i|

theorem box_support : box_support_stmt := by
  intro n y σ r t ht hs
  refine add_le_add (abs_le.mp ht).2 (Finset.sum_le_sum fun i _ => ?_)
  apply (le_abs_self _).trans
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs i) (abs_nonneg (y i))

def chord_stmt : Prop :=
  ∀ {p q u v h c ρ : ℝ}, 0 ≤ ρ → 0 ≤ v → 0 < u → ρ*h ≤ u →
    0 ≤ c → -h ≤ p → q ≤ h → c*u = (q-p)*v → (1+ρ)*c ≤ c+2*v

theorem chord : chord_stmt := by
  intro p q u v h c ρ hp hv hu hh hc ha hb he
  have hx : c*u ≤ 2*h*v := he.trans_le (mul_le_mul_of_nonneg_right (by linarith) hv)
  apply le_of_mul_le_mul_right _ hu
  linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_right hh hv]

def chord_sum_stmt : Prop :=
  ∀ {m} {x y μ : Row m} {ρ : ℝ}, (∀ i, 0 ≤ μ i) →
    (∀ i, (1+ρ)*x i ≤ y i) →
    (1+ρ)*(∑ i, μ i*x i) ≤ ∑ i, μ i*y i

theorem chord_sum : chord_sum_stmt := by
  intro m x y μ ρ hm he
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he i) (hm i)

/- From geometric volume growth to the number of completed epochs.
Volumes are divided by the volume of the starting ball. -/

def log_step_stmt : Prop :=
  ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u ≤ 2*Real.log (1+u)

theorem log_step : log_step_stmt := by
  intro u hu hb
  have hp : 0 < 1+u := by linarith
  have hi : 1 - (1+u)⁻¹ = u/(1+u) := by field_simp; ring
  have h := Real.one_sub_inv_le_log_of_pos hp
  rw [hi] at h
  have he : u/2 ≤ u/(1+u) :=
    div_le_div_of_nonneg_left hu hp (by linarith)
  linarith

def growth_count_stmt : Prop :=
  ∀ {m p : ℕ} {v : Row (m+1)} {a ρ : ℝ},
    0 ≤ ρ → ρ ≤ 1 → 0 < a → 1 ≤ v (Fin.last m) → v 0 ≤ a^p →
    (∀ i, 0 < v i) → (∀ i : Fin m, (1+ρ)*v i.succ ≤ v i.castSucc) →
    m*ρ ≤ 2*p*Real.log a

theorem growth_count : growth_count_stmt := by
  intro m p v a ρ hp hb ha hv hx hpos he
  let z : Row (m+1) := fun i => Real.log (v i)
  have h (i : Fin m) : ρ/2 ≤ dec z i := by
    have h1 : 0 < 1+ρ := by linarith
    have h2 := Real.log_le_log (mul_pos h1 (hpos _)) (he i)
    rw [Real.log_mul h1.ne' (hpos _).ne'] at h2
    unfold dec z
    linarith [log_step hp hb]
  have h3 := Finset.sum_le_sum (s := univ) (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, total_dec] at h3
  have h4 := Real.log_le_log (hpos _) hx
  rw [Real.log_pow] at h4
  unfold z at h3
  linarith [Real.log_nonneg hv]

def replacement_limit_stmt : Prop :=
  ∀ {m p : ℕ} {v : Row (m+1)} {H B T K : ℝ},
    1 ≤ H → 0 ≤ B → 0 ≤ T → 1 ≤ v (Fin.last m) →
    v 0 ≤ (1+2*B*T^2)^p → (∀ i, 0 < v i) →
    (∀ i : Fin m, (1+1/H)*v i.succ ≤ v i.castSucc) →
    2*p*H*Real.log (1+2*B*T^2) < K → (m:ℝ) < K

theorem replacement_limit : replacement_limit_stmt := by
  intro m p v H B T K hh hb ht hv hx hpos he hk
  have hp : 0 < H := by linarith
  have g := growth_count (by positivity : 0 ≤ 1/H) (div_le_one_of_le₀ hh hp.le)
    (by positivity : 0 < 1+2*B*T^2) hv hx hpos he
  rw [← mul_div_assoc, mul_one] at g
  linarith [(div_le_iff₀ hp).mp g]

def domain_cap_stmt : Prop :=
  ∀ {m T B : ℝ} {p : ℕ}, 0 < T → 0 ≤ B → 0 ≤ m → m ≤ T →
    ((1/T+2*B*m)/(1/T))^p ≤ (1+2*B*T^2)^p

theorem domain_cap : domain_cap_stmt := by
  intro m T B p ht hb hm he
  apply pow_le_pow_left₀ (by positivity)
  have hd : (1/T+2*B*m)/(1/T) = 1+2*B*m*T := by field_simp
  rw [hd]
  linarith [mul_le_mul_of_nonneg_left he (mul_nonneg hb ht.le)]

/- Finite least-squares estimates. A row of weights is expressed in
the original data coordinates. Its squared mass is bounded by the
query leverage. -/

def energy {n} (x : Row n) := ∑ i, (x i)^2
def pairing {n} (x y : Row n) := ∑ i, x i*y i

def energy_nonneg_stmt : Prop := ∀ {n} (x : Row n), 0 ≤ energy x

theorem energy_nonneg : energy_nonneg_stmt := by
  intro n x
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

def square_shift_stmt : Prop :=
  ∀ {n} (x y : Row n) (a : ℝ),
    0 ≤ energy y - 2*a*pairing x y + a^2 * energy x

theorem square_shift : square_shift_stmt := by
  intro n x y a
  calc
    (0:ℝ) ≤ ∑ i, (y i - a*x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = _ := by
      unfold energy pairing
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring

def inner_bound_stmt : Prop :=
  ∀ {n} (x y : Row n), pairing x y ^ 2 ≤ energy x * energy y

theorem inner_bound : inner_bound_stmt := by
  intro n x y
  rcases (energy_nonneg x).eq_or_lt with h | h
  · have hz (i) : x i = 0 := by
      have hh : x i ^ 2 ≤ energy x := Finset.single_le_sum
        (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
      nlinarith
    rw [← h, zero_mul]
    simp [pairing, hz]
  · have he := square_shift x y (pairing x y / energy x)
    field_simp at he
    nlinarith only [he]

def product_limit_stmt : Prop :=
  ∀ {n} {x y : Row n} {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    energy x ≤ a^2 → energy y ≤ b^2 → |pairing x y| ≤ a*b

theorem product_limit : product_limit_stmt := by
  intro n x y a b ha hb hx hy
  have h := (inner_bound x y).trans
    (mul_le_mul hx hy (energy_nonneg y) (sq_nonneg _))
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha hb]

def norm_sum_stmt : Prop :=
  ∀ {n} {x y : Row n} {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    energy x ≤ a^2 → energy y ≤ b^2 → energy (fun i => x i+y i) ≤ (a+b)^2

theorem norm_sum : norm_sum_stmt := by
  intro n x y a b ha hb hx hy
  have h : energy (fun i => x i+y i) = energy x + 2*pairing x y + energy y := by
    unfold energy pairing
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [(abs_le.mp (product_limit ha hb hx hy)).2]

def uniform_energy_stmt : Prop :=
  ∀ {n} {x : Row n} {ε : ℝ}, (∀ i, |x i| ≤ ε) → energy x ≤ n * ε^2

theorem uniform_energy : uniform_energy_stmt := by
  intro n x ε he
  have h (i : Fin n) : x i ^ 2 ≤ ε^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2
  have hu := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  exact hu

def ridge_error_stmt : Prop :=
  ∀ {n} {w e : Row n} {θ x ξ q l B ε : ℝ},
    0 ≤ l → 0 ≤ ε → energy w ≤ l^2 → (∀ i, |e i| ≤ ε) →
    |ξ| ≤ B*l → |x-θ| ≤ ε → q = θ + ξ + pairing w e →
    |q-x| ≤ (B + ε*Real.sqrt n)*l + ε

theorem ridge_error : ridge_error_stmt := by
  intro n w e θ x ξ q l B ε hl he hw herr hξ hx hq
  have hy : energy e ≤ (ε*Real.sqrt n)^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
    exact uniform_energy herr
  have h := product_limit hl (by positivity : 0 ≤ ε*Real.sqrt n) hw hy
  rw [abs_le] at h hξ hx ⊢
  constructor <;> linarith

/- The determinant lemma supplies the log sum bound. Here we show the
remaining charges, retaining the smaller linear-in-n approximation
term of (12). -/

def ones {n : ℕ} : Row n := fun _ => 1

def l1_budget_stmt : Prop :=
  ∀ {n} {x : Row n} {b : ℝ}, 0 ≤ b → energy x ≤ b^2 →
    (∑ i, x i) ≤ Real.sqrt n * b

theorem l1_budget : l1_budget_stmt := by
  intro n x b hb hx
  have hn : energy (ones (n := n)) ≤ (Real.sqrt n)^2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    simp [ones, energy]
  have h := product_limit (Real.sqrt_nonneg _) hb hn hx
  simpa only [ones, pairing, one_mul] using (abs_le.mp h).2

def log_energy_stmt : Prop :=
  ∀ {n} {x : Row n} {D : ℝ},
    (∀ i, x i^2 ≤ 1) → (∑ i, Real.log (1+x i^2)) ≤ D → energy x ≤ 2*D

theorem log_energy : log_energy_stmt := by
  intro n x D hx he
  have h := Finset.sum_le_sum (s := univ) fun i _ => log_step (sq_nonneg _) (hx i)
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left he (by norm_num))

def ell_sum_stmt : Prop :=
  ∀ {n} {x : Row n} {D : ℝ}, 0 ≤ D →
    (∀ i, x i^2 ≤ 1) → (∑ i, Real.log (1+x i^2)) ≤ D →
    (∑ i, x i) ≤ Real.sqrt n * Real.sqrt (2*D)

theorem ell_sum : ell_sum_stmt := by
  intro n x D hd hx he
  refine l1_budget (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (show 0 ≤ 2*D by positivity)]
  exact log_energy hx he

def ridge_sum_stmt : Prop :=
  ∀ {n} {x r : Row n} {D b ε : ℝ}, 0 ≤ D → 0 ≤ b → 0 ≤ ε →
    (∀ i, x i^2 ≤ 1) → (∑ i, Real.log (1+x i^2)) ≤ D →
    (∀ i, r i ≤ (b+ε*Real.sqrt n)*x i+ε) →
    (∑ i, r i) ≤ b*Real.sqrt n*Real.sqrt (2*D)+ε*n*(1+Real.sqrt (2*D))

theorem ridge_sum : ridge_sum_stmt := by
  intro n x r D b ε hd hb he hx hw hc
  have h := Finset.sum_le_sum (s := univ) fun i _ => hc i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have ht := mul_le_mul_of_nonneg_left (ell_sum hd hx hw)
    (show 0 ≤ b + ε*Real.sqrt n by positivity)
  have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  linarith [congrArg (fun t : ℝ => ε*t*Real.sqrt (2*D)) hn]

def counts_stmt : Prop :=
  ∀ {n} (k : Row n) {T : ℝ}, (∀ i, 1 ≤ k i) → (∑ i, k i) = T →
    (n:ℝ) ≤ (∑ i, Real.sqrt (k i)) ∧
    (∑ i, Real.sqrt (k i)) ≤ Real.sqrt n * Real.sqrt T

theorem counts : counts_stmt := by
  intro n k T hk ht
  have he (i) : 0 ≤ k i := zero_le_one.trans (hk i)
  have hs (i) : 1 ≤ Real.sqrt (k i) := by
    nlinarith [Real.sq_sqrt (he i), Real.sqrt_nonneg (k i), hk i]
  constructor
  · have hb := Finset.sum_le_sum (s := univ) fun i _ => hs i
    simpa using hb
  · apply l1_budget (Real.sqrt_nonneg _)
    rw [← ht, Real.sq_sqrt (Finset.sum_nonneg fun i _ => he i)]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => Real.sq_sqrt (he i))

def charge_all_stmt : Prop :=
  ∀ {n} {z k : Row n} {T a b c : ℝ},
    0 ≤ a → 0 ≤ b → (∀ i, 1 ≤ k i) → (∑ i, k i) = T →
    (∀ i, z i ≤ a*Real.sqrt (k i) + b + c*k i) →
    (∑ i, z i) ≤ (a+b)*(Real.sqrt n * Real.sqrt T) + c*T

theorem charge_all : charge_all_stmt := by
  intro n z k T a b c ha hb hk ht hz
  obtain ⟨hl,hu⟩ := counts k hk ht
  have h := Finset.sum_le_sum (s := univ) fun i _ => hz i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ht] at h
  linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left (hl.trans hu) hb]

/- Resolution and replication for an irregular compact set. At the
chosen dyadic scale u is r^ν, q is the corresponding value at half
the radius and R is the reciprocal scale to power d. -/

def dyadic_crossing_stmt : Prop :=
  ∀ {u q D T n m C : ℝ}, u = D*q → n ≤ T*u^2 →
    T*q^2 < m → m ≤ C*n → n ≤ T*u^2 ∧ T*u^2 ≤ D^2*C*n

theorem dyadic_crossing : dyadic_crossing_stmt := by
  intro u q D T n m C hu hn hq hm
  subst u
  exact ⟨hn, by linarith [mul_le_mul_of_nonneg_left (hq.le.trans hm) (sq_nonneg D)]⟩

def dyadic_error_stmt : Prop :=
  ∀ {u T n D : ℝ}, 0 ≤ T → T*u^2 ≤ D*n → T*u ≤ Real.sqrt (D*n*T)

theorem dyadic_error : dyadic_error_stmt := by
  intro u T n D ht hu
  have he : (T*u)^2 ≤ D*n*T := by linarith [mul_le_mul_of_nonneg_right hu ht]
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt he)

def integer_copies_stmt : Prop :=
  ∀ {k T n : ℝ}, 0 < n → k ≤ T/n → T/n < k+1 → 1 ≤ k →
    T/(2*n) ≤ k ∧ k*n ≤ T

theorem integer_copies : integer_copies_stmt := by
  intro k T n hn hl hu hk
  have h := (div_lt_iff₀ hn).mp hu
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ hn).mp hl⟩
  linarith [mul_le_mul_of_nonneg_right hk hn.le]

def mode_floor_stmt : Prop :=
  ∀ {eigen c u n T k : ℝ}, 0 ≤ c → 0 < n → n ≤ T*u^2 → c*u^2 ≤ eigen →
    0 ≤ k → T/(2*n) ≤ k → c/2 ≤ k*eigen

theorem mode_floor : mode_floor_stmt := by
  intro eigen c u n T k hc hn he hspec hk hf
  have h := (div_le_iff₀ (by positivity : 0 < 2*n)).mp hf
  have hh : 1 ≤ 2*k*u^2 := by
    apply le_of_mul_le_mul_right _ hn
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg u)]
  linarith [mul_le_mul_of_nonneg_left hh hc, mul_le_mul_of_nonneg_left hspec hk]

def information_price_stmt : Prop :=
  ∀ {n} {c Γ : ℝ} {modes : Row n}, 0 < c →
    (∀ i, c/2 ≤ modes i) → (∑ i, Real.log (1+modes i)) ≤ 2*Γ →
    (n:ℝ) ≤ 2*Γ/Real.log (1+c/2)

theorem information_price : information_price_stmt := by
  intro n c Γ modes hc he hg
  apply (le_div_iff₀ (Real.log_pos (by linarith : 1 < 1+c/2))).mpr
  have h := Finset.sum_le_sum (s := univ) fun i _ =>
    Real.log_le_log (by positivity : 0 < 1+c/2) (add_le_add le_rfl (he i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.trans hg

def two_scales_stmt : Prop :=
  ∀ {n T a b C R : ℝ}, 0 ≤ T → 0 ≤ C → 0 ≤ R → n ≤ T*a → n ≤ C*b →
    a ≤ R ∨ b ≤ T*R → n ≤ max 1 C * T * R

theorem two_scales : two_scales_stmt := by
  intro n T a b C R ht hc hr hx hy h
  have hn : n ≤ max 1 C * (T*R) := by
    rcases h with h | h
    · have hu := mul_le_mul_of_nonneg_left h ht
      linarith [mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) C) (mul_nonneg ht hr)]
    · exact (hy.trans (mul_le_mul_of_nonneg_left h hc)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg ht hr))
  rw [mul_assoc]
  exact hn

/- Optimal-value-only learning. The common signed correction at the
query and at the previous-stage average cancels in the width. -/

def midpoint_gap_stmt : Prop :=
  ∀ {q a b : ℝ}, a ≤ q → q ≤ b → |(a+b)/2-q| ≤ (b-a)/2

theorem midpoint_gap : midpoint_gap_stmt := by
  intro q a b ha hb
  rw [abs_le]
  constructor <;> linarith

def reference_uncertainty_stmt : Prop :=
  ∀ {n} {a b q : Row n} {P : ℝ},
    (∀ i, a i ≤ q i) → (∀ i, q i ≤ b i) → energy (fun i => b i - a i) ≤ P →
    energy (fun i => (a i+b i)/2-q i) ≤ P/4

theorem reference_uncertainty : reference_uncertainty_stmt := by
  intro n a b q P ha hb he
  have h (i) : 4*((a i+b i)/2-q i)^2 ≤ (b i-a i)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (midpoint_gap (ha i) (hb i)) 2
    rw [sq_abs] at hh
    linarith
  have hu := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [← Finset.mul_sum] at hu
  unfold energy at he ⊢
  linarith

def stage_correction_stmt : Prop :=
  ∀ {q μ y lo hi exactDiff estimateDiff ε a b : ℝ},
    |q-μ-exactDiff| ≤ 2*ε → |y-μ| ≤ a → |estimateDiff-exactDiff| ≤ b →
    lo ≤ y → y ≤ hi →
    lo + estimateDiff - b - 2*ε - a ≤ q ∧
    q ≤ hi + estimateDiff + b + 2*ε + a

theorem stage_correction : stage_correction_stmt := by
  intro q μ y lo hi exactDiff estimateDiff ε a b hq hy he hl hh
  rw [abs_le] at hq hy he
  constructor <;> linarith

def difference_width_stmt : Prop :=
  ∀ {q r hi lo d a B P b ε s z : ℝ},
    q ≤ hi + d + B*z + 2*ε + a → lo + d - B*z - 2*ε - a ≤ r →
    B = b + ε*s + P/2 →
    q - r ≤ hi - lo + 2*a + 4*ε + 2*b*z + 2*ε*s*z + P*z

theorem difference_width : difference_width_stmt := by
  intro q r hi lo d a B P b ε s z hq hr hB
  subst B
  linarith

def aggregate_case_stmt : Prop :=
  ∀ {x y u ε : ℝ}, |x-u| ≤ ε → |y-u| ≤ ε → |x-y| ≤ 2*ε

theorem aggregate_case : aggregate_case_stmt := by
  intro x y u ε hx hy
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

def compact_choice_stmt : Prop :=
  ∀ {o q u l g η h : ℝ}, o ≤ h → o ≤ u+η → g ≤ o → l ≤ g →
    q = u+η → g ≤ min h q ∧ min h q - g ≤ u-l+η

theorem compact_choice : compact_choice_stmt := by
  intro o q u l g η h ho hu hg hl hq
  constructor
  · exact le_min (hg.trans ho) ((hg.trans hu).trans hq.ge)
  · linarith [min_le_right h q]

/- Stages in an epoch form a directed path. The factor 1+ρ is paid
for copying an average only once per layer. -/

def copy_stage_stmt : Prop :=
  ∀ {m} (x : Row m) {z ρ k : ℝ}, 0 < (m:ℝ) → 0 ≤ ρ →
    k ≤ (1+ρ)*m → (∑ i, x i) = m*z → k*z^2 ≤ (1+ρ)*energy x

theorem copy_stage : copy_stage_stmt := by
  intro m x z ρ k hm hp hk he
  have h := inner_bound (ones (n := m)) x
  simp only [pairing, ones, one_mul, he] at h
  have h1 : energy (ones (n := m)) = m := by simp [energy, ones]
  change (m*z)^2 ≤ energy (ones (n := m)) * energy x at h
  rw [h1] at h
  have hz : m*z^2 ≤ energy x := by
    apply le_of_mul_le_mul_left _ hm
    linarith
  linarith [mul_le_mul_of_nonneg_left hz hp, mul_le_mul_of_nonneg_right hk (sq_nonneg z)]

def receive_once_stmt : Prop :=
  ∀ {n} (x : Row (n+1)) (r : Row n) {ρ : ℝ}, 0 ≤ ρ →
    0 ≤ x (Fin.last n) → (∀ i : Fin n, r i ≤ (1+ρ)*x i.castSucc) →
    (∑ i, r i) ≤ (1+ρ)*∑ i, x i

theorem receive_once : receive_once_stmt := by
  intro n x r ρ hp hx he
  have h := Finset.sum_le_sum (s := univ) fun i _ => he i
  rw [← Finset.mul_sum] at h
  rw [Fin.sum_univ_castSucc x]
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (by positivity))

def stage_factor_stmt : Prop :=
  ∀ {H m k : ℝ}, 1 ≤ H → H ≤ m → k ≤ m/H → m/H < k+1 → 1 ≤ k →
    (1+1/(2*H))*m ≤ m+k ∧ m+k ≤ (1+1/H)*m ∧ m+k ≤ 2*m

theorem stage_factor : stage_factor_stmt := by
  intro H m k hh hm hk hu hp
  have ht : 0 < H := by linarith
  have h1 : m/(2*H) ≤ k := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [(div_lt_iff₀ ht).mp hu, mul_le_mul_of_nonneg_right hp ht.le]
  have h2 : m/H ≤ m := div_le_self (by linarith) hh
  simp only [add_mul, one_mul, one_div_mul_eq_div]
  exact ⟨by linarith, by linarith, by linarith⟩

def sample_energy_stmt : Prop :=
  ∀ {m k H Λ : ℝ}, 0 < m → k ≤ 2*m → 0 ≤ Λ →
    k*(2*H*Real.sqrt (2*Λ/m))^2 ≤ 16*H^2*Λ

theorem sample_energy : sample_energy_stmt := by
  intro m k H Λ hm hk hl
  apply (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*Λ/m)]
  apply le_of_eq
  field_simp; ring

def shell_error_stmt : Prop :=
  ∀ {x d σ r : ℝ}, 0 ≤ σ → r/2 < x → d ≤ σ*r/2 → d ≤ σ*x

theorem shell_error : shell_error_stmt := by
  intro x d σ r hs hx hd
  linarith [mul_le_mul_of_nonneg_left hx.le hs]

/- The previously fitted values can be amplified through a signed
linear correction. Keep only a small squared budget for that term. -/

def inverse_factor_stmt : Prop :=
  ∀ {u v : ℝ}, 1 ≤ v → u*v ≤ 2 → 0 ≤ u → u ≤ 2

theorem inverse_factor : inverse_factor_stmt := by
  intro u v hv h hu
  linarith [mul_le_mul_of_nonneg_left hv hu]

def distances_stmt : Prop :=
  ∀ {n} {x d : Row n} {σ T D : ℝ},
    (n:ℝ) ≤ T → energy x ≤ 2*D →
    (∀ i, d i^2 ≤ 2*σ^2*x i^2 ∨ d i^2 ≤ (σ/T)^2) →
    energy d ≤ 4*σ^2*D + T*(σ/T)^2

theorem distances : distances_stmt := by
  intro n x d σ T D hn hx he
  have hm (i) : d i^2 ≤ 2*σ^2*x i^2+(σ/T)^2 := by
    rcases he i with h | h
    · exact h.trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact h.trans (le_add_of_nonneg_left (by positivity))
  have h := Finset.sum_le_sum (s := univ) fun i _ => hm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  unfold energy at hx ⊢
  linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg σ),
    mul_le_mul_of_nonneg_right hn (sq_nonneg (σ/T))]

def distance_limit_stmt : Prop :=
  ∀ {T H D σ : ℝ}, 1 ≤ T → 0 < H → 0 ≤ D → σ = 1/(4*H*Real.sqrt (D+1)) →
    4*σ^2*D + T*(σ/T)^2 ≤ (1/(2*H))^2

theorem distance_limit : distance_limit_stmt := by
  intro T H D σ ht hh hd hs
  have hp : 0 < T := by linarith
  have hx : T*(σ/T)^2 = σ^2/T := by field_simp
  have hy : 4*σ^2*(D+1) = (1/(2*H))^2 := by
    rw [hs, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ D+1)]
    field_simp; ring
  linarith [div_le_self (sq_nonneg σ) ht, sq_nonneg σ]

def reference_cost_stmt : Prop :=
  ∀ {n} {d u : Row n} {B H : ℝ}, 0 ≤ B → 0 < H →
    energy d ≤ (1/(2*H))^2 → (∀ i, u i ^ 2 ≤ B * d i^2) →
    energy u ≤ B/(4*H^2)

theorem reference_cost : reference_cost_stmt := by
  intro n d u B H hb hh hd hu
  have h := Finset.sum_le_sum (s := univ) fun i _ => hu i
  rw [← Finset.mul_sum] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hd hb).trans
  apply le_of_eq
  field_simp; ring

def pooled_cost_stmt : Prop :=
  ∀ {n} (x b : Row n) {H S : ℝ}, 0 < H → (∑ i, b i) ≤ S^2 →
    (∀ i, x i ≤ b i/(4*H^2)) → (∑ i, x i) ≤ (S/(2*H))^2

theorem pooled_cost : pooled_cost_stmt := by
  intro n x b H S hh hb hx
  have he := Finset.sum_le_sum (s := univ) fun i _ => hx i
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (4*H^2)⁻¹)).trans
  apply le_of_eq
  field_simp; ring

def stable_transfer_stmt : Prop :=
  ∀ {x y S C ρ : ℝ}, 0 ≤ ρ → 0 ≤ S → x^2 ≤ (1+ρ)*S^2 →
    y ≤ x+ρ*S/2+C → y ≤ (1+ρ)*S+C

theorem stable_transfer : stable_transfer_stmt := by
  intro x y S C ρ hp hs hx hy
  have h : x ≤ (1+ρ/2)*S := by
    have he : x^2 ≤ ((1+ρ/2)*S)^2 := by nlinarith only [hx, sq_nonneg (ρ*S)]
    nlinarith [show 0 ≤ (1+ρ/2)*S by positivity]
  linarith

/- The total optimal action gap in the second algorithm uses all
layer widths. This potential is different from the one in §5. -/

def all_layers_stmt : Prop :=
  ∀ {H : ℕ} {S : Row (H+1)} {C ρ : ℝ},
    0 ≤ ρ → (H:ℝ)*ρ ≤ 1 → 0 ≤ C →
    S (Fin.last H) = 0 → (∀ i : Fin H, 0 ≤ S i.castSucc) →
    (∀ i : Fin H, S i.castSucc ≤ (1+ρ)*S i.succ+C) →
    (∑ i : Fin H, S i.castSucc) ≤ Real.exp 1 * H^2*C

theorem all_layers : all_layers_stmt := by
  intro H S C ρ hp hh hc hz hn he
  let a : Row (H+1) := fun i => (i.val:ℝ) * weight ρ i.val * S i
  let b : Row H := fun i => weight ρ i.val * (H*C) - S i.castSucc
  have step (i : Fin H) : a i.castSucc ≤ b i + a i.succ := by
    have hw := weight_ge hp i.val
    have h0 : 0 ≤ weight ρ i.val := zero_le_one.trans hw
    have hi : (i.val:ℝ)+1 ≤ H := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr i.isLt
    have h1 := mul_le_mul_of_nonneg_left (he i)
      (show 0 ≤ ((i.val:ℝ)+1)*weight ρ i.val by positivity)
    have h2 := mul_le_mul_of_nonneg_right hi (mul_nonneg h0 hc)
    have h3 := mul_le_mul_of_nonneg_right hw (hn i)
    have hw' : weight ρ (i.val+1) = weight ρ i.val * (1+ρ) := by
      unfold weight
      rw [pow_succ]
    simp only [a,b, Fin.coe_castSucc, Fin.val_succ, Nat.cast_succ, hw']
    linarith only [h1,h2,h3]
  have ht := transport a b step
  have h0 : a 0 = 0 := by simp [a]
  have hf : a (Fin.last H) = 0 := by simp [a,hz]
  rw [h0, hf, add_zero] at ht
  unfold b at ht
  rw [Finset.sum_sub_distrib] at ht
  have hu := uniform_price (H := H) (p := fun _ => H*C) hp hh
    (show 0 ≤ (H:ℝ)*C by positivity) (fun _ => le_rfl)
  linarith

def optimal_gap_budget_stmt : Prop :=
  ∀ {T H : ℕ} {S : Row (H+1)} {g : Fin H → Row T} {C ρ : ℝ},
    0 ≤ ρ → (H:ℝ)*ρ ≤ 1 → 0 ≤ C → S (Fin.last H) = 0 →
    (∀ i : Fin H, 0 ≤ S i.castSucc) →
    (∀ i : Fin H, S i.castSucc ≤ (1+ρ)*S i.succ+C) →
    (∀ i : Fin H, energy (g i) ≤ (S i.castSucc)^2) →
    (∑ i, ∑ t, g i t) ≤ Real.sqrt T * (Real.exp 1 * H^2*C)

theorem optimal_gap_budget : optimal_gap_budget_stmt := by
  intro T H S g C ρ hp hh hc hz hn he hg
  apply le_trans _ (mul_le_mul_of_nonneg_left (all_layers hp hh hc hz hn he)
    (Real.sqrt_nonneg (T:ℝ)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => l1_budget (hn i) (hg i)

/- Proof of the finite triangular estimate. The row t is nonnegative.
The application pads earlier entries and the diagonal by zero. The
argument applies unchanged to any nonnegative array. -/

def raw_squares_stmt : Prop :=
  ∀ {n} {x : Row n}, (∀ i, 0 ≤ x i) → energy x ≤ (∑ i, x i)^2

theorem raw_squares : raw_squares_stmt := by
  intro n x hx
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := x) (fun j _ => hx j)
    (mem_univ i)) (hx i)

def reduced {n} (x : Row n) (d : ℝ) : Row n := fun i => x i / d

def reduced_row_stmt : Prop :=
  ∀ {n} {x : Row n} {ρ d f α : ℝ}, 0 < ρ → 0 < d → 0 ≤ α →
    (∀ i, 0 ≤ x i) → (∑ i, x i) ≤ f → ρ*f+α < d →
    energy (reduced x d) ≤ (1/ρ)^2

theorem reduced_row : reduced_row_stmt := by
  intro n x ρ d f α hp hd ha hx hs he
  have h (i) : 0 ≤ reduced x d i := div_nonneg (hx i) hd.le
  apply (raw_squares h).trans
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => h i)
  have hid : (∑ i, reduced x d i) = (∑ i, x i)/d := by
    simp only [reduced, div_eq_mul_inv, Finset.sum_mul]
  rw [hid, div_le_div_iff₀ hd hp]
  linarith [mul_le_mul_of_nonneg_left hs hp.le]

def before {m} (x : Fin m → Row m) (j : Fin m) : Row m := fun i => x i j

def exchange_energy_stmt : Prop :=
  ∀ {m} (x : Fin m → Row m), (∑ j, energy (before x j)) = ∑ i, energy (x i)

theorem exchange_energy : exchange_energy_stmt := by
  intro m x
  unfold before energy
  exact Finset.sum_comm

def row_budget_stmt : Prop :=
  ∀ {m} {x : Fin m → Row m} {d f : Row m} {α ρ : ℝ},
    0 < ρ → 0 ≤ α → (∀ i, 0 < d i) → (∀ i j, 0 ≤ x i j) →
    (∀ i, (∑ j, x i j) ≤ f i) → (∀ i, ρ*f i+α < d i) →
    (∑ j, energy (before (fun i => reduced (x i) (d i)) j)) ≤ m*(1/ρ)^2

theorem row_budget : row_budget_stmt := by
  intro m x d f α ρ hp ha hd hx hs he
  rw [exchange_energy]
  have h := Finset.sum_le_sum (s := univ) fun i _ =>
    reduced_row hp (hd i) ha (hx i) (hs i) (he i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

def column_price_stmt : Prop :=
  ∀ {m} {x : Fin m → Row m} {s q : Row m} {A R : ℝ},
    (∀ j, s j ≤ q j + energy (before x j)) → (∑ j, q j) ≤ A →
    (∑ j, energy (before x j)) ≤ m*R →
    (∑ j, s j) ≤ A+m*R

theorem column_price : column_price_stmt := by
  intro m x s q A R hs hq hx
  have h := Finset.sum_le_sum (s := univ) fun i _ => hs i
  rw [Finset.sum_add_distrib] at h
  exact h.trans (add_le_add hq hx)

def row_witness_stmt : Prop :=
  ∀ {y z α ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ z → 0 < α →
    (1+ρ)*z+α < y → ρ^2*(α^2+z^2) < (y-z)^2

theorem row_witness : row_witness_stmt := by
  intro y z α ρ hp hu hz ha he
  have hs : 0 ≤ ρ*z+α := by positivity
  have h := pow_lt_pow_left₀ (show ρ*z+α < y-z by linarith) hs (by decide : (2:ℕ) ≠ 0)
  have hx : ρ*α ≤ α := by linarith [mul_le_mul_of_nonneg_right hu ha.le]
  have ht := pow_le_pow_left₀ (mul_nonneg hp ha.le) hx 2
  linarith [mul_nonneg (mul_nonneg hp hz) ha.le]

def barrier (s : ℝ) := Real.log (1+1/s)

def ratio_log_stmt : Prop :=
  ∀ {x y : ℝ}, 0 < x → 0 < y → 1-y/x ≤ Real.log x - Real.log y

theorem ratio_log : ratio_log_stmt := by
  intro x y hx hy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rwa [inv_div, Real.log_div hx.ne' hy.ne'] at h

def barrier_tangent_stmt : Prop :=
  ∀ {s t : ℝ}, 0 < s → 0 < t → barrier t + (t-s)/(t*(t+1)) ≤ barrier s

theorem barrier_tangent : barrier_tangent_stmt := by
  intro s t hs ht
  have h := ratio_log (by positivity : 0 < 1+1/s) (by positivity : 0 < 1+1/t)
  have hx : 1-(1+1/t)/(1+1/s) = (t-s)/(t*(s+1)) := by
    field_simp
    ring
  have he : (t-s)/(t*(t+1)) ≤ (t-s)/(t*(s+1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg ht.le (sq_nonneg (t-s))]
  unfold barrier
  linarith

def barrier_mean_stmt : Prop :=
  ∀ {m} {s : Row m} {t : ℝ}, 0 < t → (∀ i, 0 < s i) →
    (∑ i, s i) ≤ m*t → m*barrier t ≤ ∑ i, barrier (s i)

theorem barrier_mean : barrier_mean_stmt := by
  intro m s t ht hs he
  have h := Finset.sum_le_sum (s := univ) fun i _ => barrier_tangent (hs i) ht
  have hid : (∑ i, (t-s i)/(t*(t+1))) = ((m:ℝ)*t-∑ i, s i)/(t*(t+1)) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hid, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  exact le_trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr he)
    (by positivity))) h

def barrier_scale_stmt : Prop :=
  ∀ {ρ : ℝ}, 0 < ρ → barrier (2*(1/ρ)^2) = Real.log (1+ρ^2/2)

theorem barrier_scale : barrier_scale_stmt := by
  intro ρ hp
  unfold barrier
  rw [show 1/(2*(1/ρ)^2) = ρ^2/2 by field_simp]

def average_limit_stmt : Prop :=
  ∀ {m} {s : Row m} {A ρ : ℝ}, 0 < ρ → ρ ≤ 1 → A ≤ m →
    (∀ i, 0 < s i) → (∑ i, s i) ≤ A+m*(1/ρ)^2 →
    m*Real.log (1+ρ^2/2) ≤ ∑ i, barrier (s i)

theorem average_limit : average_limit_stmt := by
  intro m s A ρ hp hu ha hs he
  rw [← barrier_scale hp]
  apply barrier_mean (by positivity) hs
  have h : (1:ℝ) ≤ 1/ρ := (le_div_iff₀ hp).mpr (by linarith)
  have h1 : (1:ℝ) ≤ (1/ρ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)]

/- The log determinant is supplied by its sequential increments, and
Cauchy in the design norm gives sᵢ ℓᵢ ≥ 1. No uniform control of the
*column* sums is assumed. -/

def compare_increments_stmt : Prop :=
  ∀ {m} {s l : Row m} {D : ℝ}, (∀ i, 0 < s i) → (∀ i, 1 ≤ s i*l i) →
    (∑ i, Real.log (1+l i)) ≤ D → (∑ i, barrier (s i)) ≤ D

theorem compare_increments : compare_increments_stmt := by
  intro m s l D hs hl hd
  apply le_trans _ hd
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := hs i
  have h : 1/s i ≤ l i := (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact hl i)
  exact Real.log_le_log (by positivity) (add_le_add le_rfl h)

def count_kernel_stmt : Prop :=
  ∀ {m} (x : Fin m → Row m) (d f s q l : Row m) {α ρ a B D : ℝ},
    0 < α → 0 < ρ → ρ ≤ 1 → 0 < a →
    (∀ i, 0 < d i) → (∀ i j, 0 ≤ x i j) →
    (∀ i, (∑ j, x i j) ≤ f i) → (∀ i, ρ*f i+α < d i) →
    (∀ i, 0 < s i) →
    (∀ j, s j ≤ a/α^2*q j + energy (before (fun i => reduced (x i) (d i)) j)) →
    (∑ i, q i) ≤ 4*B^2 → (∀ i, 1 ≤ s i*l i) →
    (∑ i, Real.log (1+l i)) ≤ D →
    (m:ℝ) ≤ max (4*B^2*a/α^2) (D/Real.log (1+ρ^2/2))

theorem count_kernel : count_kernel_stmt := by
  intro m x d f s q l α ρ a B D ha hp hu hr hd hx hf hw hs he hq hl hD
  have hb : (∑ j, a/α^2*q j) ≤ 4*B^2*a/α^2 := by
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ a/α^2)).trans
    exact le_of_eq (by ring)
  have sumS := column_price he hb (row_budget hp ha.le hd hx hf hw)
  rcases le_total (m:ℝ) (4*B^2*a/α^2) with h | h
  · exact h.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    have ht := Real.log_pos (show 1 < 1+ρ^2/2 by linarith [sq_pos_of_pos hp])
    exact (le_div_iff₀ ht).mpr ((average_limit hp hu h hs sumS).trans
      (compare_increments hs hl hD))

def geometric_witness_stmt : Prop :=
  ∀ {x y H T : ℝ}, 0 < H → 0 < T → 2*H/T ≤ y →
    x = (1+2/H)*y → (1+1/H)*y+1/T < x

theorem geometric_witness : geometric_witness_stmt := by
  intro x y H T hh ht he hx
  have h : 2/T ≤ y/H := by
    rw [div_le_div_iff₀ ht hh]
    exact (div_le_iff₀ ht).mp he
  have hp : 0 < 1/T := by positivity
  rw [hx]
  have h1 : 1/H*y = y/H := by ring
  have h2 : 2/H*y = 2*(y/H) := by ring
  rw [add_mul, add_mul, h1, h2]
  have h3 : 2/T = 2*(1/T) := by ring
  rw [h3] at h
  linarith only [h, hp]

/- Expected determinant. The ratio of the falling factorial to n^j
is precisely the cost of requiring different rows in j columns. -/

def weight_bias_stmt : Prop :=
  ∀ {w : ℝ}, 0 ≤ w → w/(1+w) ≤ Real.log (1+w) ∧ Real.log (1+w) ≤ w

theorem weight_bias : weight_bias_stmt := by
  intro w hw
  have hx : 0 < 1+w := by linarith
  have hh : w/(1+w) = 1-(1+w)⁻¹ := by field_simp; ring
  rw [hh]
  exact ⟨Real.one_sub_inv_le_log_of_pos hx, by linarith [Real.log_le_sub_one_of_pos hx]⟩

def spectral_mass_stmt : Prop :=
  ∀ {m} (modes : Row m) {n : ℝ}, 0 ≤ n → (∀ i, 0 ≤ modes i) →
    (∑ i, n*modes i/(1+n*modes i)) ≤ (∑ i, Real.log (1+n*modes i)) ∧
    (∑ i, Real.log (1+n*modes i)) ≤ n*(∑ i, modes i)

theorem spectral_mass : spectral_mass_stmt := by
  intro m modes n hn hs
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (weight_bias (mul_nonneg hn (hs i))).1,
    Finset.sum_le_sum fun i _ => (weight_bias (mul_nonneg hn (hs i))).2⟩

def log_retained_stmt : Prop :=
  ∀ {x : ℝ}, 0 ≤ x → x ≤ 1/2 → -2*x ≤ Real.log (1-x)

theorem log_retained : log_retained_stmt := by
  intro x hx hb
  have h : 0 < 1-x := by linarith
  have hi : (1-x)⁻¹ ≤ 1+2*x := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith
  linarith [Real.one_sub_inv_le_log_of_pos h]

def retention (j : ℕ) (n : ℝ) := ∏ i : Fin j, (1 - (i.val:ℝ)/n)

def triangular_sum_stmt : Prop :=
  ∀ j : ℕ, 2*(∑ i : Fin j, (i.val : ℝ)) = (j:ℝ)*((j:ℝ)-1)

theorem triangular_sum : triangular_sum_stmt := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.cast_succ]
    linarith

def retention_budget_stmt : Prop :=
  ∀ {j : ℕ} {n μ : ℝ}, 0 < n → (j:ℝ) ≤ 2*μ → 4*μ ≤ n →
    Real.exp (-(4*μ^2/n)) ≤ retention j n

theorem retention_budget : retention_budget_stmt := by
  intro j n μ hn hj he
  have h (i : Fin j) : (i.val:ℝ)/n ≤ 1/2 := by
    apply (div_le_iff₀ hn).mpr
    have hv : (i.val:ℝ) ≤ j := Nat.cast_le.mpr i.isLt.le
    linarith
  have h1 (i : Fin j) : 0 < 1-(i.val:ℝ)/n := by linarith [h i]
  have hpos : 0 < retention j n := Finset.prod_pos fun i _ => h1 i
  apply (Real.le_log_iff_exp_le hpos).mp
  unfold retention
  rw [Real.log_prod univ (fun i : Fin j => 1-(i.val:ℝ)/n) (fun i _ => (h1 i).ne')]
  have heach := Finset.sum_le_sum (s := univ) fun i _ =>
    log_retained (by positivity : 0 ≤ (i.val:ℝ)/n) (h i)
  apply le_trans _ heach
  have hid : (∑ i : Fin j, (i.val:ℝ)/n) = (∑ i : Fin j, (i.val:ℝ))/n := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [← Finset.mul_sum, hid, ← mul_div_assoc, ← neg_div, div_le_div_iff_of_pos_right hn]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) hj 2
  linarith [triangular_sum j, Nat.cast_nonneg (α:=ℝ) j]

/- A one-sided Markov argument. Outside the retained event we only
need a nonnegative contribution, so no tail truncation loss enters
the exponent. The finite law can place all overflow in one atom. -/

def retention_point_stmt : Prop :=
  ∀ {j : ℕ} {n μ z : ℝ}, 0 < n → 0 < μ → 4*μ ≤ n → 0 ≤ z →
    ((j:ℝ) ≤ 2*μ → retention j n ≤ z) →
    Real.exp (-(4*μ^2/n))*(1-(j:ℝ)/(2*μ)) ≤ z

theorem retention_point : retention_point_stmt := by
  intro j n μ z hn hm he hz hr
  rcases le_total (j:ℝ) (2*μ) with hj | hj
  · have h := (retention_budget hn hj he).trans (hr hj)
    linarith [mul_nonneg (Real.exp_pos (-(4*μ^2/n))).le
      (show 0 ≤ (j:ℝ)/(2*μ) by positivity)]
  · have h : 1 ≤ (j:ℝ)/(2*μ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h)).trans hz

def retention_experiment_stmt : Prop :=
  ∀ {m} (j : Fin m → ℕ) (p z : Row m) {n μ : ℝ},
    0 < n → 0 < μ → 4*μ ≤ n → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∑ i, p i * j i) = μ → (∀ i, 0 ≤ z i) →
    (∀ i, (j i:ℝ) ≤ 2*μ → retention (j i) n ≤ z i) →
    Real.exp (-(4*μ^2/n))/2 ≤ pairing p z

theorem retention_experiment : retention_experiment_stmt := by
  intro m j p z n μ hn hm he hp h1 hμ hz hr
  let t := Real.exp (-(4*μ^2/n))
  have h (i) : t*p i - (t/(2*μ))*(p i*j i) ≤ p i*z i := by
    calc
      _ = p i*(t*(1-(j i:ℝ)/(2*μ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (retention_point hn hm he (hz i) (hr i)) (hp i)
  have hs := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hμ] at hs
  change t/2 ≤ _
  apply le_trans _ hs
  exact le_of_eq (by field_simp; ring)

def achieved_log_stmt : Prop :=
  ∀ {F y μ n : ℝ}, Real.exp F * (Real.exp (-(4*μ^2/n))/2) ≤ y →
    F - 4*μ^2/n - Real.log 2 ≤ Real.log y

theorem achieved_log : achieved_log_stmt := by
  intro F y μ n he
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, Real.log_exp] at h
  linarith

def relative_deficit_stmt : Prop :=
  ∀ {μ F n : ℝ}, 0 ≤ μ → μ ≤ F → 0 < n →
    4*μ^2/n ≤ (4*μ/n)*F

theorem relative_deficit : relative_deficit_stmt := by
  intro μ F n hm he hn
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left he hm]) hn.le

/- Lower experiment. Saturation is coordinate by coordinate. The
squared RKHS price of such a coefficient is at most q times its mass. -/

def cap (q w : ℝ) := min 1 (q*w)

def cap_price_stmt : Prop :=
  ∀ {q w : ℝ}, 0 ≤ q → 0 < w →
    0 ≤ cap q w ∧ cap q w ≤ 1 ∧ cap q w ^ 2 / w ≤ q*cap q w

theorem cap_price : cap_price_stmt := by
  intro q w hq hw
  have hn : 0 ≤ cap q w := le_min zero_le_one (mul_nonneg hq hw.le)
  refine ⟨hn, min_le_left _ _, (div_le_iff₀ hw).mpr ?_⟩
  have hx : cap q w ≤ q*w := min_le_right _ _
  linarith [mul_le_mul_of_nonneg_left hx hn]

def cap_total_stmt : Prop :=
  ∀ {n} {w : Row n} {q : ℝ}, 0 ≤ q → (∀ i, 0 < w i) →
    (∑ i, cap q (w i)^2/w i) ≤ q * ∑ i, cap q (w i)

theorem cap_total : cap_total_stmt := by
  intro n w q hq hw
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (cap_price hq (hw i)).2.2

def weighted_inner_stmt : Prop :=
  ∀ {n} {x w : Row n} {s : ℝ}, (∀ i, 0 < w i) →
    (∑ i, x i^2/w i) ≤ 1 → (∑ i, w i) ≤ s →
    (∑ i, x i)^2 ≤ s

theorem weighted_inner : weighted_inner_stmt := by
  intro n x w s hw hx hs
  let u := fun i => Real.sqrt (w i)
  let v := fun i => x i / u i
  have hp (i) : 0 < u i := Real.sqrt_pos.2 (hw i)
  have hu : energy u = ∑ i, w i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw i).le
  have hv : energy v = ∑ i, x i^2/w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold v u
    rw [div_pow, Real.sq_sqrt (hw i).le]
  have h : pairing u v = ∑ i, x i :=
    Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (hp i).ne'
  have hc := inner_bound u v
  rw [h] at hc
  have h1 : energy v ≤ 1 := hv.trans_le hx
  have h2 : energy u ≤ s := hu.trans_le hs
  exact hc.trans ((mul_le_of_le_one_right (energy_nonneg _) h1).trans h2)

def split_price_stmt : Prop :=
  ∀ {k q s M T L : ℝ}, 0 ≤ k → 0 ≤ q → 0 ≤ s → M = k+q*s → T ≤ q*M →
    L ≤ k+Real.sqrt (T*s) → L ≤ 2*M

theorem split_price : split_price_stmt := by
  intro k q s M T L hk hq hs he ht hl
  have hm : 0 ≤ M := by rw [he]; positivity
  have h1 : T*s ≤ M^2 := by
    linarith [mul_le_mul_of_nonneg_right ht hs, mul_le_mul_of_nonneg_left
      (show q*s ≤ M by linarith) hm]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq hm] at h2
  linarith [mul_nonneg hq hs]

def odd_mass_stmt : Prop :=
  ∀ {n} (a b : Row n), (∀ i, b i ≤ a i) →
    (∑ i, (a i+b i)) ≤ 2*∑ i, a i

theorem odd_mass : odd_mass_stmt := by
  intro n a b he
  rw [Finset.sum_add_distrib]
  linarith [Finset.sum_le_sum (s := univ) fun i _ => he i]

def retained_mass_stmt : Prop :=
  ∀ {M L s T : ℝ}, L ≤ 2*M → M/4 ≤ s → 0 < T →
    L/(8*Real.sqrt T) ≤ s/Real.sqrt T

theorem retained_mass : retained_mass_stmt := by
  intro M L s T hl hs ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (show L ≤ 8*s by linarith) (Real.sqrt_nonneg T)]

/- Testing two models which differ by the sign of one coefficient.
The Bernoulli comparison is directed. -/

def binary (p q : ℝ) :=
  p*Real.log (p/q) + (1-p)*Real.log ((1-p)/(1-q))

def binary_cost_stmt : Prop :=
  ∀ {p q : ℝ}, 0 < p → p < 1 → 0 < q → q < 1 →
    binary p q ≤ (p-q)^2/(q*(1-q))

theorem binary_cost : binary_cost_stmt := by
  intro p q hp hu hq hv
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 1-q := by linarith
  calc
    _ ≤ p*(p/q-1) + (1-p)*((1-p)/(1-q)-1) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (div_pos hp hq)) hp.le) (mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos h1 h2)) h1.le)
    _ = _ := by field_simp; ring

def sign_band_stmt : Prop :=
  ∀ {n} {a z : Row n}, (∀ i, 0 ≤ a i) → (∑ i, a i) ≤ 1 → (∀ i, |z i| ≤ 1) →
    1/4 ≤ 1/2 + (1/32)*pairing a z ∧ 1/2 + (1/32)*pairing a z ≤ 3/4

theorem sign_band : sign_band_stmt := by
  intro n a z ha he hz
  have h : |pairing a z| ≤ 1 := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _) _
    apply le_trans _ he
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (ha i)]
    exact mul_le_of_le_one_right (ha i) (hz i)
  rw [abs_le] at h
  constructor <;> linarith

def sign_flip_stmt : Prop :=
  ∀ {u t a κ : ℝ}, 0 ≤ a → 0 ≤ κ → |t| ≤ 1 →
    |(u+κ*a*t) - (u-κ*a*t)| ≤ 2*κ*a

theorem sign_flip : sign_flip_stmt := by
  intro u t a κ ha hk ht
  rw [abs_le] at ht ⊢
  have h := mul_nonneg hk ha
  constructor <;> linarith [mul_le_mul_of_nonneg_left ht.1 h, mul_le_mul_of_nonneg_left ht.2 h]

def one_observation_stmt : Prop :=
  ∀ {p q a κ : ℝ}, 0 < p → p < 1 → 1/4 ≤ q → q ≤ 3/4 →
    |p-q| ≤ 2*κ*a → binary p q ≤ 22*κ^2*a^2

theorem one_observation : one_observation_stmt := by
  intro p q a κ hp hu hq hv he
  have h : 3/16 ≤ q*(1-q) := by nlinarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  apply (binary_cost hp hu (by linarith : 0 < q) (by linarith : q < 1)).trans
  apply (div_le_iff₀ (by linarith : 0 < q*(1-q))).mpr
  have hn : 0 ≤ κ^2*a^2 := by positivity
  linarith [mul_le_mul_of_nonneg_left h hn]

def history_cost_stmt : Prop :=
  ∀ {n} {x : Row n} {a κ T : ℝ}, (n:ℝ) ≤ T → T*a^2 ≤ 1 →
    (∀ i, x i ≤ 22*κ^2*a^2) → (∑ i, x i) ≤ 22*κ^2

theorem history_cost : history_cost_stmt := by
  intro n x a κ T ht ha he
  have h := Finset.sum_le_sum (s := univ) fun i _ => he i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hc : (n:ℝ)*a^2 ≤ 1 := (mul_le_mul_of_nonneg_right ht (sq_nonneg a)).trans ha
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg κ)]

/- The simultaneous sign choice is a single action in a circle.
Prepending a digit does not change any of the later responses. -/

def wave (j : ℕ) (x : ℝ) := Real.cos (2*Real.pi*16^j*x)

def small_arc_stmt : Prop :=
  ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → 9/10 ≤ Real.cos (Real.pi*x/8)

theorem small_arc : small_arc_stmt := by
  intro x hx hu
  have h0 : 0 ≤ Real.pi*x/8 := by positivity
  have h1 : Real.pi*x/8 ≤ 2/5 := by
    linarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  have h2 := pow_le_pow_left₀ h0 h1 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi*x/8)]

def new_digit_stmt : Prop :=
  ∀ {s x : ℝ}, s = 1 ∨ s = -1 → 0 ≤ x → x < 1 →
    ∃ d : ℕ, 0 ≤ (x+d)/16 ∧ (x+d)/16 < 1 ∧ 9/10 ≤ s*wave 0 ((x+d)/16)

theorem new_digit : new_digit_stmt := by
  intro s x hs hx hu
  have h := small_arc hx hu.le
  rcases hs with h1 | h1
  · refine ⟨0, by positivity, by norm_num; linarith, ?_⟩
    rw [h1, one_mul, wave]
    rw [show 2*Real.pi*16^0*((x+(0:ℕ))/16) = Real.pi*x/8 by norm_num; ring]
    exact h
  · refine ⟨8, by positivity, by norm_num; linarith, ?_⟩
    rw [h1, neg_one_mul, wave]
    rw [show 2*Real.pi*16^0*((x+(8:ℕ))/16) = Real.pi*x/8+Real.pi by norm_num; ring,
      Real.cos_add_pi, neg_neg]
    exact h

def keep_digits_stmt : Prop :=
  ∀ (j d : ℕ) (x : ℝ), wave (j+1) ((x+d)/16) = wave j x

theorem keep_digits : keep_digits_stmt := by
  intro j d x
  have h : 2*Real.pi*16^(j+1)*((x+d)/16) =
      2*Real.pi*16^j*x + ((16^j*d:ℕ):ℝ)*(2*Real.pi) := by
    rw [Nat.cast_mul, Nat.cast_pow, pow_succ]
    norm_num
    ring
  unfold wave
  rw [h, Real.cos_add_nat_mul_two_pi]

def synchronized_stmt : Prop :=
  ∀ {n} (σ : Row n), signs σ →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ∀ i, 9/10 ≤ σ i * wave i.val x

theorem synchronized : synchronized_stmt := by
  intro n
  induction n with
  | zero =>
    intro σ _
    exact ⟨0,le_rfl,zero_lt_one,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro σ hs
    obtain ⟨x,hx,hu,he⟩ := ih (fun i => σ i.succ) (fun i => hs i.succ)
    obtain ⟨d,h0,h1,hd⟩ := new_digit (hs 0) hx hu
    refine ⟨(x+d)/16,h0,h1,?_⟩
    intro i
    refine Fin.cases hd (fun j => ?_) i
    rw [Fin.val_succ, keep_digits]
    exact he j

def one_action_stmt : Prop :=
  ∀ {n} {σ a : Row n}, signs σ → (∀ i, 0 ≤ a i) →
    ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      9/10 * (∑ i, a i) ≤ ∑ i, a i * (σ i * wave (i.val+1) z)

theorem one_action : one_action_stmt := by
  intro n σ a hs ha
  obtain ⟨x,hx,hu,he⟩ := synchronized σ hs
  refine ⟨x/16, by positivity, by linarith, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := keep_digits i.val 0 x
  rw [Nat.cast_zero, add_zero] at h
  rw [h, mul_comm (9/10:ℝ)]
  exact mul_le_mul_of_nonneg_left (he i) (ha i)

def tv_test_stmt : Prop :=
  ∀ {m} (p q z : Row m), (∀ i, |z i| ≤ 1) →
    |(pairing p z - pairing q z)/2| ≤ (∑ i, |p i-q i|)/2

theorem tv_test : tv_test_stmt := by
  intro m p q z hz
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold pairing
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _) _
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz i)

def testing_loss_stmt : Prop :=
  ∀ {g V D : ℝ}, g ≤ V → 2*V^2 ≤ D → D ≤ 22*(1/32)^2 → g ≤ 1/8

theorem testing_loss : testing_loss_stmt := by
  intro g V D hg he hd
  nlinarith

def signed_regret_stmt : Prop :=
  ∀ {n} {a p : Row n} {T L q : ℝ}, 0 < T → (∀ i, 0 ≤ a i) →
    L/(8*Real.sqrt T) ≤ (∑ i, a i) → 9/10 * (∑ i, a i) ≤ q →
    (∀ i, p i ≤ 1/8) →
    Real.sqrt T * L/400 ≤ T*(1/32)*(q - pairing a p)

theorem signed_regret : signed_regret_stmt := by
  intro n a p T L q ht ha hl hq hp
  have h0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have h1 := Finset.sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hp i) (ha i)
  rw [← Finset.sum_mul] at h1
  have h2 : Real.sqrt T*L ≤ 8*T*(∑ i, a i) := by
    have h := (div_le_iff₀ (by positivity : 0 < 8*Real.sqrt T)).mp hl
    have hu := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg T)
    have hid := congrArg (fun v : ℝ => 8*v*(∑ i, a i)) (Real.sq_sqrt ht.le)
    linarith
  have h3 : (16/25)*(∑ i, a i) ≤ q - pairing a p := by
    unfold pairing
    linarith
  linarith [mul_le_mul_of_nonneg_left h3 ht.le]

def probability_budget_stmt : Prop :=
  ∀ {n} {a w : Row n}, (∀ i, 0 < w i) → (∑ i, a i^2/w i) ≤ 1 →
    (∑ i, w i) ≤ 1 →
    (∑ i, a i) ≤ 1 ∧ 2*(1/32)^2*(∑ i, a i^2/w i) ≤ 1/512

theorem probability_budget : probability_budget_stmt := by
  intro n a w hw ha hs
  have h := weighted_inner hw ha hs
  constructor
  · nlinarith
  · linarith

/- Upper comparison for arbitrary orderings. The one-step planning
error uses the reward and three fixed indicator regressions. -/

def branch_price_stmt : Prop :=
  ∀ {n} {w p q : Row n} {c H : ℝ},
    (∀ i, 0 ≤ w i) → (∀ i, w i ≤ H) → (∀ i, |p i-q i| ≤ c) →
    |pairing p w - pairing q w| ≤ n*(c*H)

theorem branch_price : branch_price_stmt := by
  intro n w p q c H hw hu he
  unfold pairing
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _) _
  have h (i) : |p i*w i-q i*w i| ≤ c*H := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul (he i) (hu i) (hw i) ((abs_nonneg _).trans (he i))
  have ht := Finset.sum_le_sum (s := univ) fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  exact ht

def full_backup_stmt : Prop :=
  ∀ {w p q : Row 3} {c H r a : ℝ},
    (∀ i, 0 ≤ w i) → (∀ i, w i ≤ H) → (∀ i, |p i-q i| ≤ c) →
    |r-a| ≤ c →
    r + pairing p w ≤ a + pairing q w + (1+3*H)*c ∧
    a + pairing q w + (1+3*H)*c ≤ r + pairing p w + 2*(1+3*H)*c

theorem full_backup : full_backup_stmt := by
  intro w p q c H r a hw hu he hr
  have h := branch_price hw hu he
  norm_num only [Nat.cast_ofNat] at h
  rw [abs_le] at h hr
  constructor <;> linarith

def regularization_scale_stmt : Prop :=
  ∀ {k s T L u : ℝ}, 0 ≤ k → 0 ≤ T → 0 ≤ s → 1 ≤ L → k+Real.sqrt (T*s) ≤ L →
    1 ≤ u → 3*(1+2*k)*u+T*s/(2*L) ≤ 10*L*u

theorem regularization_scale : regularization_scale_stmt := by
  intro k s T L u hk ht hs hl he hu
  have hp : 0 < L := by linarith
  have h1 : Real.sqrt (T*s) ≤ L := by linarith
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (mul_nonneg ht hs)] at h2
  have h3 : T*s/(2*L) ≤ L/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h4 : k ≤ L := by linarith [Real.sqrt_nonneg (T*s)]
  linarith [mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ u),
    mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ u),
    mul_le_mul_of_nonneg_right hu hp.le]

def price_sqrt_stmt : Prop :=
  ∀ {x y C L B z : ℝ}, 0 ≤ B →
    x^2 ≤ L → y^2 ≤ C*L → z^2 ≤ C*L → L ≤ C*L →
    (B*x+y)*z ≤ (B+1)*(C*L)

theorem price_sqrt : price_sqrt_stmt := by
  intro x y C L B z hb h1 h2 h3 h4
  have h5 : x*z ≤ C*L := by nlinarith [sq_nonneg (x-z)]
  have h6 : y*z ≤ C*L := by nlinarith [sq_nonneg (y-z)]
  linarith [mul_le_mul_of_nonneg_left h5 hb]

def distinct_powers_stmt : Prop :=
  ∀ β : ℝ, 0 < β →
    (1/2+1/(2+2*β)) < (1/2+1/(2+β)) ∧
    (1/2+1/(2+β))-(1/2+1/(2+2*β)) = β/((2+β)*(2+2*β))

theorem distinct_powers : distinct_powers_stmt := by
  intro β hb
  constructor
  · have h := one_div_lt_one_div_of_lt (by positivity : 0 < 2+β)
      (show 2+β < 2+2*β by linarith)
    linarith
  · field_simp
    ring

end

end StaleValues

-- Public statement comparisons and dependency reports.
example : StaleValues.candidate_stmt := StaleValues.candidate
#print axioms StaleValues.candidate
example : StaleValues.intersection_stmt := StaleValues.intersection
#print axioms StaleValues.intersection
example : StaleValues.greedy_stmt := StaleValues.greedy
#print axioms StaleValues.greedy
example : StaleValues.charge_range_stmt := StaleValues.charge_range
#print axioms StaleValues.charge_range
example : StaleValues.width_step_stmt := StaleValues.width_step
#print axioms StaleValues.width_step
example : StaleValues.value_step_stmt := StaleValues.value_step
#print axioms StaleValues.value_step
example : StaleValues.layer_step_stmt := StaleValues.layer_step
#print axioms StaleValues.layer_step
example : StaleValues.balance_stmt := StaleValues.balance
#print axioms StaleValues.balance
example : StaleValues.weight_ge_stmt := StaleValues.weight_ge
#print axioms StaleValues.weight_ge
example : StaleValues.transport_stmt := StaleValues.transport
#print axioms StaleValues.transport
example : StaleValues.flux_formula_stmt := StaleValues.flux_formula
#print axioms StaleValues.flux_formula
example : StaleValues.layer_budget_stmt := StaleValues.layer_budget
#print axioms StaleValues.layer_budget
example : StaleValues.target_budget_stmt := StaleValues.target_budget
#print axioms StaleValues.target_budget
example : StaleValues.weight_upper_stmt := StaleValues.weight_upper
#print axioms StaleValues.weight_upper
example : StaleValues.uniform_price_stmt := StaleValues.uniform_price
#print axioms StaleValues.uniform_price
example : StaleValues.bounded_prices_stmt := StaleValues.bounded_prices
#print axioms StaleValues.bounded_prices
example : StaleValues.compress_stmt := StaleValues.compress
#print axioms StaleValues.compress
example : StaleValues.demo_chain_stmt := StaleValues.demo_chain
#print axioms StaleValues.demo_chain
example : StaleValues.demo_bound_stmt := StaleValues.demo_bound
#print axioms StaleValues.demo_bound
example : StaleValues.overshoot_stmt := StaleValues.overshoot
#print axioms StaleValues.overshoot
example : StaleValues.epoch_width_stmt := StaleValues.epoch_width
#print axioms StaleValues.epoch_width
example : StaleValues.average_test_stmt := StaleValues.average_test
#print axioms StaleValues.average_test
example : StaleValues.witness_stmt := StaleValues.witness
#print axioms StaleValues.witness
example : StaleValues.difference_error_stmt := StaleValues.difference_error
#print axioms StaleValues.difference_error
example : StaleValues.total_dec_stmt := StaleValues.total_dec
#print axioms StaleValues.total_dec
example : StaleValues.sign_choice_stmt := StaleValues.sign_choice
#print axioms StaleValues.sign_choice
example : StaleValues.signed_range_stmt := StaleValues.signed_range
#print axioms StaleValues.signed_range
example : StaleValues.residual_price_stmt := StaleValues.residual_price
#print axioms StaleValues.residual_price
example : StaleValues.direction_sum_stmt := StaleValues.direction_sum
#print axioms StaleValues.direction_sum
example : StaleValues.general_suffix_stmt := StaleValues.general_suffix
#print axioms StaleValues.general_suffix
example : StaleValues.linear_suffix_stmt := StaleValues.linear_suffix
#print axioms StaleValues.linear_suffix
example : StaleValues.direction_price_stmt := StaleValues.direction_price
#print axioms StaleValues.direction_price
example : StaleValues.general_test_stmt := StaleValues.general_test
#print axioms StaleValues.general_test
example : StaleValues.linear_test_stmt := StaleValues.linear_test
#print axioms StaleValues.linear_test
example : StaleValues.box_support_stmt := StaleValues.box_support
#print axioms StaleValues.box_support
example : StaleValues.chord_stmt := StaleValues.chord
#print axioms StaleValues.chord
example : StaleValues.chord_sum_stmt := StaleValues.chord_sum
#print axioms StaleValues.chord_sum
example : StaleValues.log_step_stmt := StaleValues.log_step
#print axioms StaleValues.log_step
example : StaleValues.growth_count_stmt := StaleValues.growth_count
#print axioms StaleValues.growth_count
example : StaleValues.replacement_limit_stmt := StaleValues.replacement_limit
#print axioms StaleValues.replacement_limit
example : StaleValues.domain_cap_stmt := StaleValues.domain_cap
#print axioms StaleValues.domain_cap
example : StaleValues.energy_nonneg_stmt := StaleValues.energy_nonneg
#print axioms StaleValues.energy_nonneg
example : StaleValues.square_shift_stmt := StaleValues.square_shift
#print axioms StaleValues.square_shift
example : StaleValues.inner_bound_stmt := StaleValues.inner_bound
#print axioms StaleValues.inner_bound
example : StaleValues.product_limit_stmt := StaleValues.product_limit
#print axioms StaleValues.product_limit
example : StaleValues.norm_sum_stmt := StaleValues.norm_sum
#print axioms StaleValues.norm_sum
example : StaleValues.uniform_energy_stmt := StaleValues.uniform_energy
#print axioms StaleValues.uniform_energy
example : StaleValues.ridge_error_stmt := StaleValues.ridge_error
#print axioms StaleValues.ridge_error
example : StaleValues.l1_budget_stmt := StaleValues.l1_budget
#print axioms StaleValues.l1_budget
example : StaleValues.log_energy_stmt := StaleValues.log_energy
#print axioms StaleValues.log_energy
example : StaleValues.ell_sum_stmt := StaleValues.ell_sum
#print axioms StaleValues.ell_sum
example : StaleValues.ridge_sum_stmt := StaleValues.ridge_sum
#print axioms StaleValues.ridge_sum
example : StaleValues.counts_stmt := StaleValues.counts
#print axioms StaleValues.counts
example : StaleValues.charge_all_stmt := StaleValues.charge_all
#print axioms StaleValues.charge_all
example : StaleValues.dyadic_crossing_stmt := StaleValues.dyadic_crossing
#print axioms StaleValues.dyadic_crossing
example : StaleValues.dyadic_error_stmt := StaleValues.dyadic_error
#print axioms StaleValues.dyadic_error
example : StaleValues.integer_copies_stmt := StaleValues.integer_copies
#print axioms StaleValues.integer_copies
example : StaleValues.mode_floor_stmt := StaleValues.mode_floor
#print axioms StaleValues.mode_floor
example : StaleValues.information_price_stmt := StaleValues.information_price
#print axioms StaleValues.information_price
example : StaleValues.two_scales_stmt := StaleValues.two_scales
#print axioms StaleValues.two_scales
example : StaleValues.midpoint_gap_stmt := StaleValues.midpoint_gap
#print axioms StaleValues.midpoint_gap
example : StaleValues.reference_uncertainty_stmt := StaleValues.reference_uncertainty
#print axioms StaleValues.reference_uncertainty
example : StaleValues.stage_correction_stmt := StaleValues.stage_correction
#print axioms StaleValues.stage_correction
example : StaleValues.difference_width_stmt := StaleValues.difference_width
#print axioms StaleValues.difference_width
example : StaleValues.aggregate_case_stmt := StaleValues.aggregate_case
#print axioms StaleValues.aggregate_case
example : StaleValues.compact_choice_stmt := StaleValues.compact_choice
#print axioms StaleValues.compact_choice
example : StaleValues.copy_stage_stmt := StaleValues.copy_stage
#print axioms StaleValues.copy_stage
example : StaleValues.receive_once_stmt := StaleValues.receive_once
#print axioms StaleValues.receive_once
example : StaleValues.stage_factor_stmt := StaleValues.stage_factor
#print axioms StaleValues.stage_factor
example : StaleValues.sample_energy_stmt := StaleValues.sample_energy
#print axioms StaleValues.sample_energy
example : StaleValues.shell_error_stmt := StaleValues.shell_error
#print axioms StaleValues.shell_error
example : StaleValues.inverse_factor_stmt := StaleValues.inverse_factor
#print axioms StaleValues.inverse_factor
example : StaleValues.distances_stmt := StaleValues.distances
#print axioms StaleValues.distances
example : StaleValues.distance_limit_stmt := StaleValues.distance_limit
#print axioms StaleValues.distance_limit
example : StaleValues.reference_cost_stmt := StaleValues.reference_cost
#print axioms StaleValues.reference_cost
example : StaleValues.pooled_cost_stmt := StaleValues.pooled_cost
#print axioms StaleValues.pooled_cost
example : StaleValues.stable_transfer_stmt := StaleValues.stable_transfer
#print axioms StaleValues.stable_transfer
example : StaleValues.all_layers_stmt := StaleValues.all_layers
#print axioms StaleValues.all_layers
example : StaleValues.optimal_gap_budget_stmt := StaleValues.optimal_gap_budget
#print axioms StaleValues.optimal_gap_budget
example : StaleValues.raw_squares_stmt := StaleValues.raw_squares
#print axioms StaleValues.raw_squares
example : StaleValues.reduced_row_stmt := StaleValues.reduced_row
#print axioms StaleValues.reduced_row
example : StaleValues.exchange_energy_stmt := StaleValues.exchange_energy
#print axioms StaleValues.exchange_energy
example : StaleValues.row_budget_stmt := StaleValues.row_budget
#print axioms StaleValues.row_budget
example : StaleValues.column_price_stmt := StaleValues.column_price
#print axioms StaleValues.column_price
example : StaleValues.row_witness_stmt := StaleValues.row_witness
#print axioms StaleValues.row_witness
example : StaleValues.ratio_log_stmt := StaleValues.ratio_log
#print axioms StaleValues.ratio_log
example : StaleValues.barrier_tangent_stmt := StaleValues.barrier_tangent
#print axioms StaleValues.barrier_tangent
example : StaleValues.barrier_mean_stmt := StaleValues.barrier_mean
#print axioms StaleValues.barrier_mean
example : StaleValues.barrier_scale_stmt := StaleValues.barrier_scale
#print axioms StaleValues.barrier_scale
example : StaleValues.average_limit_stmt := StaleValues.average_limit
#print axioms StaleValues.average_limit
example : StaleValues.compare_increments_stmt := StaleValues.compare_increments
#print axioms StaleValues.compare_increments
example : StaleValues.count_kernel_stmt := StaleValues.count_kernel
#print axioms StaleValues.count_kernel
example : StaleValues.geometric_witness_stmt := StaleValues.geometric_witness
#print axioms StaleValues.geometric_witness
example : StaleValues.weight_bias_stmt := StaleValues.weight_bias
#print axioms StaleValues.weight_bias
example : StaleValues.spectral_mass_stmt := StaleValues.spectral_mass
#print axioms StaleValues.spectral_mass
example : StaleValues.log_retained_stmt := StaleValues.log_retained
#print axioms StaleValues.log_retained
example : StaleValues.triangular_sum_stmt := StaleValues.triangular_sum
#print axioms StaleValues.triangular_sum
example : StaleValues.retention_budget_stmt := StaleValues.retention_budget
#print axioms StaleValues.retention_budget
example : StaleValues.retention_point_stmt := StaleValues.retention_point
#print axioms StaleValues.retention_point
example : StaleValues.retention_experiment_stmt := StaleValues.retention_experiment
#print axioms StaleValues.retention_experiment
example : StaleValues.achieved_log_stmt := StaleValues.achieved_log
#print axioms StaleValues.achieved_log
example : StaleValues.relative_deficit_stmt := StaleValues.relative_deficit
#print axioms StaleValues.relative_deficit
example : StaleValues.cap_price_stmt := StaleValues.cap_price
#print axioms StaleValues.cap_price
example : StaleValues.cap_total_stmt := StaleValues.cap_total
#print axioms StaleValues.cap_total
example : StaleValues.weighted_inner_stmt := StaleValues.weighted_inner
#print axioms StaleValues.weighted_inner
example : StaleValues.split_price_stmt := StaleValues.split_price
#print axioms StaleValues.split_price
example : StaleValues.odd_mass_stmt := StaleValues.odd_mass
#print axioms StaleValues.odd_mass
example : StaleValues.retained_mass_stmt := StaleValues.retained_mass
#print axioms StaleValues.retained_mass
example : StaleValues.binary_cost_stmt := StaleValues.binary_cost
#print axioms StaleValues.binary_cost
example : StaleValues.sign_band_stmt := StaleValues.sign_band
#print axioms StaleValues.sign_band
example : StaleValues.sign_flip_stmt := StaleValues.sign_flip
#print axioms StaleValues.sign_flip
example : StaleValues.one_observation_stmt := StaleValues.one_observation
#print axioms StaleValues.one_observation
example : StaleValues.history_cost_stmt := StaleValues.history_cost
#print axioms StaleValues.history_cost
example : StaleValues.small_arc_stmt := StaleValues.small_arc
#print axioms StaleValues.small_arc
example : StaleValues.new_digit_stmt := StaleValues.new_digit
#print axioms StaleValues.new_digit
example : StaleValues.keep_digits_stmt := StaleValues.keep_digits
#print axioms StaleValues.keep_digits
example : StaleValues.synchronized_stmt := StaleValues.synchronized
#print axioms StaleValues.synchronized
example : StaleValues.one_action_stmt := StaleValues.one_action
#print axioms StaleValues.one_action
example : StaleValues.tv_test_stmt := StaleValues.tv_test
#print axioms StaleValues.tv_test
example : StaleValues.testing_loss_stmt := StaleValues.testing_loss
#print axioms StaleValues.testing_loss
example : StaleValues.signed_regret_stmt := StaleValues.signed_regret
#print axioms StaleValues.signed_regret
example : StaleValues.probability_budget_stmt := StaleValues.probability_budget
#print axioms StaleValues.probability_budget
example : StaleValues.branch_price_stmt := StaleValues.branch_price
#print axioms StaleValues.branch_price
example : StaleValues.full_backup_stmt := StaleValues.full_backup
#print axioms StaleValues.full_backup
example : StaleValues.regularization_scale_stmt := StaleValues.regularization_scale
#print axioms StaleValues.regularization_scale
example : StaleValues.price_sqrt_stmt := StaleValues.price_sqrt
#print axioms StaleValues.price_sqrt
example : StaleValues.distinct_powers_stmt := StaleValues.distinct_powers
#print axioms StaleValues.distinct_powers

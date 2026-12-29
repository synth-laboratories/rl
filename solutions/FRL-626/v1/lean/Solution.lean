import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-timescale descent and ascent

The feedback gains in the first game are k and l. Coordinates in the
proof are k and z = -l/2, so the closed-loop coefficient is z-k.
-/

open Filter Topology Finset

namespace SharedStep
noncomputable section

def N (k z : ℝ) := 1 + k^2 - 400*z^2
def D (k z : ℝ) := 1 - (z-k)^2
def X (k z : ℝ) := 1 - (z-k)
def P (k z : ℝ) := N k z / D k z
def cost (k l : ℝ) := P k (-l/2)
def Stable (k z : ℝ) : Prop := |z-k| < 1
def U (k z : ℝ) := 2 * (k*D k z - (z-k)*N k z) / (D k z)^2
def V (k z : ℝ) := (400*z*D k z - (z-k)*N k z) / (2*(D k z)^2)

def stable_denom_stmt : Prop :=
  ∀ k z : ℝ, Stable k z ↔ 0 < D k z

theorem stable_denom : stable_denom_stmt := by
  intro k z
  unfold Stable D
  rw [abs_lt]
  constructor
  · rintro ⟨h, p⟩
    nlinarith [mul_pos (show 0 < 1 + (z-k) by linarith)
      (show 0 < 1 - (z-k) by linarith)]
  · intro h
    constructor <;> nlinarith [sq_nonneg (z-k+1), sq_nonneg (z-k-1)]

def stable_margin_stmt : Prop :=
  ∀ k z : ℝ, Stable k z ↔ 0 < X k z ∧ X k z < 2

theorem stable_margin : stable_margin_stmt := by
  intro k z
  unfold Stable X
  rw [abs_lt]
  constructor <;> rintro ⟨h, p⟩ <;> constructor <;> linarith

def state_cost_stmt : Prop :=
  ∀ k z : ℝ, Stable k z →
    HasSum (fun t : ℕ => (1 + k^2 - 400*z^2) * ((z-k)^t)^2) (P k z)

theorem state_cost : state_cost_stmt := by
  intro k z hs
  have h : (z-k)^2 < 1 := sub_pos.mp ((stable_denom k z).mp hs)
  have a := (hasSum_geometric_of_lt_one (sq_nonneg (z-k)) h).mul_left (N k z)
  have r : ∀ t : ℕ, ((z-k)^t)^2 = ((z-k)^2)^t := by
    intro t
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [r, P, div_eq_mul_inv]
  exact a

def saddle_stmt : Prop :=
  Stable 0 0 ∧ P 0 0 = 1 ∧
  (∀ z : ℝ, Stable 0 z → P 0 z ≤ 1 ∧ (P 0 z = 1 → z = 0)) ∧
  (∀ k : ℝ, Stable k 0 → 1 ≤ P k 0 ∧ (P k 0 = 1 → k = 0))

theorem saddle : saddle_stmt := by
  refine ⟨by norm_num [Stable], by norm_num [P, D, N], ?_, ?_⟩
  · intro z hs
    have hd := (stable_denom 0 z).mp hs
    unfold P
    rw [div_le_iff₀ hd, div_eq_iff hd.ne']
    unfold N D
    constructor
    · nlinarith [sq_nonneg z]
    · intro e
      apply sq_eq_zero_iff.mp
      linarith
  · intro k hs
    have hd := (stable_denom k 0).mp hs
    unfold P
    rw [le_div_iff₀ hd, div_eq_iff hd.ne']
    unfold N D
    constructor
    · nlinarith [sq_nonneg k]
    · intro e
      apply sq_eq_zero_iff.mp
      linarith

def gradients_stmt : Prop :=
  ∀ k l : ℝ, Stable k (-l/2) →
    deriv (fun a => cost a l) k = U k (-l/2) ∧
    deriv (fun b => cost k b) l = 2 * V k (-l/2)

theorem gradients : gradients_stmt := by
  intro k l hs
  have hd := ((stable_denom k (-l/2)).mp hs).ne'
  have ka := hasDerivAt_id' k
  have la := hasDerivAt_id' l
  have kn := ((ka.fun_pow 2).const_add 1).sub_const (400*(-l/2)^2)
  have kd := ((ka.const_sub (-l/2)).fun_pow 2).const_sub 1
  have ln := (((la.fun_neg.div_const 2).fun_pow 2).const_mul 400).const_sub (1+k^2)
  have ld := (((la.fun_neg.div_const 2).sub_const k).fun_pow 2).const_sub 1
  constructor
  · have h := (kn.fun_div kd hd).deriv
    refine h.trans ?_
    unfold U D N
    norm_num
    ring
  · have h := (ln.fun_div ld hd).deriv
    refine h.trans ?_
    have cancel (a b : ℝ) : 2 * (a / (2 * b)) = a / b := by
      rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    unfold V
    rw [cancel _ (D k (-l/2) ^ 2)]
    unfold D N
    norm_num
    ring

def stationarity_stmt : Prop :=
  ∀ k z : ℝ, Stable k z → U k z = 0 → V k z = 0 → k = 0 ∧ z = 0

theorem stationarity : stationarity_stmt := by
  intro k z hs hu hv
  unfold U at hu
  unfold V at hv
  have hd := (stable_denom k z).mp hs
  have a : 2 * (k*D k z - (z-k)*N k z) = 0 := by
    have p := (div_eq_iff (show (D k z)^2 ≠ 0 by positivity)).mp hu
    linarith
  have b : 400*z*D k z - (z-k)*N k z = 0 := by
    have p := (div_eq_iff (show (2:ℝ)*(D k z)^2 ≠ 0 by positivity)).mp hv
    linarith
  have h : (k-400*z)*D k z = 0 := by linarith
  have e : k = 400*z := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hd.ne')
  have hn : 0 < N k z := by
    unfold N
    rw [e]
    nlinarith [sq_nonneg z]
  have w : z*(400*D k z + 399*N k z) = 0 := by
    have eq := congrArg (fun y : ℝ => y * N k z) e
    dsimp only at eq
    linarith
  have zz : z = 0 := (mul_eq_zero.mp w).resolve_right (by positivity)
  exact ⟨by linarith, zz⟩

/- The local strip and uniform, outward velocity estimates. -/
def Strip (k z : ℝ) : Prop :=
  -(1/50) ≤ k ∧ k ≤ 1/50 ∧ 0 < X k z ∧ X k z ≤ 1/100

def strip_ranges_stmt : Prop :=
  ∀ k z : ℝ, Strip k z →
    97/100 ≤ z ∧ z ≤ 102/100 ∧ 370 < -N k z ∧ -N k z < 420 ∧
      0 < D k z ∧ D k z ≤ 1/50

theorem strip_ranges : strip_ranges_stmt := by
  intro k z h
  rcases h with ⟨ka, kb, xa, xb⟩
  unfold X at xa xb
  have za : 97/100 ≤ z := by linarith
  have zb : z ≤ 102/100 := by linarith
  refine ⟨za, zb, ?_, ?_, ?_, ?_⟩
  · unfold N
    nlinarith [mul_nonneg (sub_nonneg.mpr kb) (sub_nonneg.mpr ka),
      mul_nonneg (sub_nonneg.mpr za) (show 0 ≤ z + 97/100 by linarith)]
  · unfold N
    nlinarith [sq_nonneg k,
      mul_nonneg (sub_nonneg.mpr zb) (show 0 ≤ 102/100 + z by linarith)]
  · apply (stable_denom k z).mp
    apply (stable_margin k z).mpr
    exact ⟨xa, by unfold X; linarith⟩
  · unfold D
    nlinarith [sq_nonneg (z-k-99/100)]

def strip_numerators_stmt : Prop :=
  ∀ k z : ℝ, Strip k z →
    366 < k*D k z - (z-k)*N k z ∧ k*D k z - (z-k)*N k z < 421 ∧
    366 < 400*z*D k z - (z-k)*N k z ∧ 400*z*D k z - (z-k)*N k z < 429

theorem strip_numerators : strip_numerators_stmt := by
  intro k z h
  obtain ⟨za, zb, na, nb, da, db⟩ := strip_ranges k z h
  rcases h with ⟨ka, kb, xa, xb⟩
  unfold X at xa xb
  have p : 3663/10 < (z-k)*(-N k z) := by
    nlinarith [mul_nonneg (show 0 ≤ z-k-99/100 by linarith)
      (show 0 ≤ -N k z-370 by linarith)]
  have q : (z-k)*(-N k z) < 420 := by
    nlinarith [mul_pos xa (show 0 < -N k z by linarith)]
  have t : 0 < z*D k z := mul_pos (by linarith) da
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr ka) da.le]
  · linarith [mul_nonneg (sub_nonneg.mpr kb) da.le]
  · linarith
  · linarith [mul_nonneg (sub_nonneg.mpr zb) da.le]

def scaled_fields_stmt : Prop :=
  ∀ k z : ℝ, 0 < X k z →
    (X k z)^2 * U k z =
        2 * (k*D k z - (z-k)*N k z) / (2-X k z)^2 ∧
    (X k z)^2 * V k z =
        (400*z*D k z - (z-k)*N k z) / (2*(2-X k z)^2)

theorem scaled_fields : scaled_fields_stmt := by
  intro k z hx
  have e : (D k z)^2 = (X k z)^2*(2-X k z)^2 := by
    unfold D X
    ring
  have h : (X k z)^2 ≠ 0 := by positivity
  unfold U V
  rw [e]
  constructor
  · rw [← mul_div_assoc, mul_div_mul_left _ _ h]
  · rw [show 2*((X k z)^2*(2-X k z)^2) = (X k z)^2*(2*(2-X k z)^2) by ring,
      ← mul_div_assoc, mul_div_mul_left _ _ h]

def strip_speed_stmt : Prop :=
  ∀ k z : ℝ, Strip k z →
    180 < (X k z)^2 * U k z ∧ (X k z)^2 * U k z < 214 ∧
    45 < (X k z)^2 * V k z ∧ (X k z)^2 * V k z < 55

theorem strip_speed : strip_speed_stmt := by
  intro k z h
  obtain ⟨ua, ub, va, vb⟩ := strip_numerators k z h
  rcases h with ⟨_, _, hx, hy⟩
  obtain ⟨eu, ev⟩ := scaled_fields k z hx
  have a : 396/100 < (2-X k z)^2 := by
    nlinarith [sq_nonneg (X k z)]
  have b : (2-X k z)^2 ≤ 4 := by nlinarith
  have p : 0 < (2-X k z)^2 := by linarith
  have q := mul_pos (show (0:ℝ) < 2 by norm_num) p
  rw [eu, ev, lt_div_iff₀ p, div_lt_iff₀ p, lt_div_iff₀ q, div_lt_iff₀ q]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def strip_motion_stmt : Prop :=
  ∀ k z : ℝ, Strip k z →
    0 < V k z ∧ 3 * V k z < U k z ∧
    125 < (X k z)^2 * (U k z - V k z) ∧
    (X k z)^2 * (U k z - V k z) < 169

theorem strip_motion : strip_motion_stmt := by
  intro k z h
  obtain ⟨a, b, c, d⟩ := strip_speed k z h
  have hx := h.2.2.1
  have p : 0 < (X k z)^2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ p.le
    linarith
  · apply lt_of_mul_lt_mul_left _ p.le
    linarith
  · linarith
  · linarith

def cubic_stmt : Prop :=
  ∀ x y : ℝ, 0 ≤ y → y ≤ x → (x-y)*x^2 ≤ x^3 - y^3

theorem cubic : cubic_stmt := by
  intro x y hy h
  have hx := hy.trans h
  have p : 0 ≤ (x-y)*y*(x+y) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hy) (add_nonneg hx hy)
  linarith

def Region (x k z : ℝ) : Prop :=
  0 < X k z ∧ X k z ≤ x ∧ -3*(x-X k z) ≤ 2*k ∧ k ≤ 0

def region_strip_stmt : Prop :=
  ∀ x k z : ℝ, x ≤ 1/100 → Region x k z → Strip k z ∧ 97/100 ≤ z

theorem region_strip : region_strip_stmt := by
  intro x k z h r
  obtain ⟨a,b,c,d⟩ := r
  have w : Strip k z := ⟨by linarith, by linarith, a, b.trans h⟩
  exact ⟨w, (strip_ranges k z w).1⟩

def stable_step_stmt : Prop :=
  ∀ x k z η p q : ℝ, x ≤ 1/100 → Region x k z → 0 ≤ η →
    p = k - η * U k z → q = z - η * V k z → Stable p q →
      Region x p q ∧ 125*η ≤ (X k z)^3 - (X p q)^3

theorem stable_step : stable_step_stmt := by
  intro x k z η p q hx hr he hp hq hs
  obtain ⟨hv, hu, hlo, _⟩ := strip_motion k z (region_strip x k z hx hr).1
  have ep := mul_nonneg he hv.le
  have ec := mul_le_mul_of_nonneg_left hu.le he
  have en := mul_le_mul_of_nonneg_left hlo.le he
  have g : X k z - X p q = η*(U k z - V k z) := by
    unfold X
    rw [hp, hq]
    ring
  have h := ((stable_margin p q).mp hs).1
  have r : X p q ≤ X k z := by linarith
  obtain ⟨_, xb, ka, kb⟩ := hr
  refine ⟨⟨h, r.trans xb, by linarith, by linarith⟩, ?_⟩
  have t := cubic _ _ h.le r
  rw [g] at t
  linarith

def ray_step_stmt : Prop :=
  ∀ k z : ℝ, Strip k z → ∃ η p q : ℝ,
    0 < η ∧ p = k - η * U k z ∧ q = z - η * V k z ∧
    Stable p q ∧ X p q = X k z / 2 ∧ (X k z)^3 ≤ 338*η

theorem ray_step : ray_step_stmt := by
  intro k z h
  obtain ⟨hv, hu, _, hb⟩ := strip_motion k z h
  have hd : 0 < U k z - V k z := by linarith
  obtain ⟨_, _, hx, hy⟩ := h
  let η := X k z / (2*(U k z - V k z))
  have hp : 0 < η := by unfold η; positivity
  have a : η*(2*(U k z - V k z)) = X k z := div_mul_cancel₀ _ (by positivity)
  have e : X (k-η*U k z) (z-η*V k z) = X k z / 2 := by
    unfold X at a ⊢
    linarith
  refine ⟨η, _, _, hp, rfl, rfl, ?_, e, ?_⟩
  · apply (stable_margin _ _).mpr
    rw [e]
    constructor <;> linarith
  · have t := congrArg (fun w : ℝ => (X k z)^2 * w) a
    dsimp only at t
    linarith [mul_lt_mul_of_pos_left hb hp]

def Sim (k l η : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 0 ≤ η i ∧
    k (i+1) = k i - η i * deriv (fun a => cost a (l i)) (k i) ∧
    l (i+1) = l i + η i * deriv (fun b => cost (k i) b) (l i)

def prefix_budget_stmt : Prop :=
  ∀ (x : ℝ) (k l η : ℕ → ℝ), 0 < x → x ≤ 1/100 →
    k 0 = 0 → l 0 = -2*(1-x) → Sim k l η →
    ∀ n : ℕ, (∀ i ≤ n, Stable (k i) (-(l i)/2)) →
    Region x (k n) (-(l n)/2) ∧
      125 * (∑ i ∈ range n, η i) + (X (k n) (-(l n)/2))^3 ≤ x^3

theorem prefix_budget : prefix_budget_stmt := by
  intro x k l η hx hy hk hl hsim n
  induction n with
  | zero =>
    intro _
    have e : X (k 0) (-(l 0)/2) = x := by
      rw [hk, hl]
      unfold X
      ring
    unfold Region
    rw [e, hk]
    simp [hx]
  | succ n ih =>
    intro hs
    obtain ⟨hr, hsum⟩ := ih (fun i hi => hs i (Nat.le_succ_of_le hi))
    obtain ⟨u, v⟩ := gradients (k n) (l n) (hs n (Nat.le_succ _))
    obtain ⟨he, kp, lp⟩ := hsim n
    rw [u] at kp
    rw [v] at lp
    have z : -(l (n+1))/2 = -(l n)/2 - η n * V (k n) (-(l n)/2) := by
      rw [lp]
      ring
    obtain ⟨r, b⟩ := stable_step _ _ _ _ _ _ hy hr he kp z (hs _ (le_refl _))
    refine ⟨r, ?_⟩
    rw [sum_range_succ]
    linarith

def no_recovery_stmt : Prop :=
  ∀ (x : ℝ) (k l η : ℕ → ℝ), 0 < x → x ≤ 1/100 →
    k 0 = 0 → l 0 = -2*(1-x) → Sim k l η →
    (∀ i, Stable (k i) (-(l i)/2)) →
    (∀ n, l n ≤ -97/50 ∧ 125 * (∑ i ∈ range n, η i) ≤ x^3) ∧
    ¬ Tendsto l atTop (𝓝 0)

theorem no_recovery : no_recovery_stmt := by
  intro x k l η hx hy hk hl hsim hs
  have bound : ∀ n, l n ≤ -97/50 ∧ 125 * (∑ i ∈ range n, η i) ≤ x^3 := by
    intro n
    obtain ⟨r, b⟩ := prefix_budget x k l η hx hy hk hl hsim n (fun i _ => hs i)
    have z := (region_strip x _ _ hy r).2
    have t := pow_pos r.1 3
    constructor <;> linarith
  refine ⟨bound, ?_⟩
  intro h
  obtain ⟨n, p⟩ := (h.eventually (Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num))).exists
  change -1 < l n at p
  linarith [(bound n).1]

def overspend_stmt : Prop :=
  ∀ (x : ℝ) (k l η : ℕ → ℝ), 0 < x → x ≤ 1/100 →
    k 0 = 0 → l 0 = -2*(1-x) → Sim k l η →
    ∀ n, x^3 < 125*(∑ i ∈ range n, η i) →
      ∃ i ≤ n, ¬ Stable (k i) (-(l i)/2)

theorem overspend : overspend_stmt := by
  intro x k l η hx hy hk hl hsim n hsum
  by_contra h
  have ss : ∀ i ≤ n, Stable (k i) (-(l i)/2) := by
    intro i hi
    by_contra hn
    exact h ⟨i, hi, hn⟩
  obtain ⟨r, b⟩ := prefix_budget x k l η hx hy hk hl hsim n ss
  linarith [pow_pos r.1 3]

def initial_strip_stmt : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ 1/100 →
    Stable 0 (1-x) ∧ Strip 0 (1-x) ∧ X 0 (1-x) = x ∧
    ∀ z : ℝ, Stable 0 z → P 0 z ≤ 1

theorem initial_strip : initial_strip_stmt := by
  intro x hx hy
  have e : X 0 (1-x) = x := by unfold X; ring
  refine ⟨?_, ?_, e, fun z hs => (saddle.2.2.1 z hs).1⟩
  · rw [stable_margin 0 (1-x), e]
    exact ⟨hx, by linarith⟩
  · unfold Strip
    rw [e]
    exact ⟨by norm_num, by norm_num, hx, hy⟩

def all_orders_stmt : Prop :=
  ∀ η : ℝ, 0 < η → ∃ z : ℝ, Stable 0 z ∧
    (∀ y : ℝ, Stable 0 y → P 0 y ≤ 1) ∧
    ¬ Stable (0 - η*U 0 z) (z - η*V 0 z) ∧
    ¬ Stable (0 - η*U 0 z) z ∧
    ¬ Stable 0 (z - η*V 0 z)

theorem all_orders : all_orders_stmt := by
  intro η he
  let x : ℝ := min η (1/100)
  have ax : 0 < x := lt_min he (by norm_num)
  have bx : x ≤ 1/100 := min_le_right _ _
  have cx : x ≤ η := min_le_left _ _
  have de : 2*x^2 < 45*η := by
    nlinarith [mul_nonneg ax.le (sub_nonneg.mpr bx)]
  obtain ⟨hs, ht, e, f⟩ := initial_strip x ax bx
  obtain ⟨_, hu, _, _⟩ := strip_motion _ _ ht
  have hz := (strip_speed _ _ ht).2.2.1
  rw [e] at hz
  have q : 2 < η * V 0 (1-x) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg x)
    linarith [mul_lt_mul_of_pos_left hz he]
  have r := mul_lt_mul_of_pos_left hu he
  refine ⟨1-x, hs, f, ?_, ?_, ?_⟩
  · intro h
    have p := ((stable_margin _ _).mp h).1
    unfold X at p
    linarith
  · intro h
    have p := ((stable_margin _ _).mp h).1
    unfold X at p
    linarith
  · intro h
    have p := ((stable_margin _ _).mp h).2
    unfold X at p
    linarith

def reversal_stmt : Prop :=
  let z : ℝ := 99/100
  let η := (1/200) / U 0 z
  let k := -(η * U 0 z)
  let p := z - η * V 0 z
  let q := z - η * V k z
  0 < η ∧ Stable k z ∧ X k z = 1/200 ∧
    0 < X k p ∧ X k p < 1/100 ∧ 1/100 < X k q ∧ X k q < 1

theorem reversal : reversal_stmt := by
  norm_num [reversal_stmt, Stable, X, U, V, D, N]

/- A spectral lower bound on the worst intermediate margin.

During controller-first steps with Z ≥ 4, the positive margin goes
down and the scalar multiplier satisfies the following inequality.
The combinatorial argument charges degree only for a selected step
in each segment, irrespective of how many tiny steps the rule takes.
-/
def Trace (x α : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ j ≤ n, 0 < x j) ∧
  (∀ i < n, x (i+1) ≤ x i ∧ 0 ≤ α i ∧
    α i * x (i+1) ≤ 4 * (x i - x (i+1)) * (x i)^2)

def mass (α : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, α i

def envelope (e u : ℝ) : ℕ → ℝ
  | 0 => u
  | d+1 => 4 * (envelope e u d)^3 / e

def envelope_pos_stmt : Prop :=
  ∀ e u : ℝ, 0 < e → 0 < u → ∀ d : ℕ, 0 < envelope e u d

theorem envelope_pos : envelope_pos_stmt := by
  intro e u he hu d
  induction d with
  | zero => exact hu
  | succ d ih =>
    rw [envelope]
    exact div_pos (mul_pos (by norm_num) (pow_pos ih 3)) he

def charge_stmt : Prop :=
  ∀ k p Z η α : ℝ, 1/2 ≤ k → k < 1 → p < 1 → 4 ≤ Z → 0 ≤ η →
    p = k + 2*η*k*(Z-2)/(1-k^2)^2 →
    α = 2*η/(1-p^2) →
    k ≤ p ∧ 0 ≤ α ∧ α*(1-p) ≤ 4*((1-k)-(1-p))*(1-k)^2

theorem charge : charge_stmt := by
  intro k p Z η α ka kb pb z e pp aa
  have kk : 0 < k := by linarith
  have zz : 0 < Z-2 := by linarith
  have d : 0 < 1-k^2 := by nlinarith
  have pos : 0 ≤ 2*η*k*(Z-2)/(1-k^2)^2 := by positivity
  have kp : k ≤ p := by linarith
  have pd : 0 < 1-p^2 := by nlinarith
  have ap : 0 ≤ α := by rw [aa]; positivity
  have q : α * (1-p^2) = 2*η := (eq_div_iff pd.ne').mp aa
  have step : (p-k)*(1-k^2)^2 = 2*η*k*(Z-2) := by
    apply (eq_div_iff (by positivity : (1-k^2)^2 ≠ 0)).mp
    linarith
  have t : 1 ≤ k*(Z-2) := by nlinarith
  have t' := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*η by positivity)
  have r : (1-k^2)^2 ≤ 4*(1-k)^2 := by
    have h : (1+k)^2 ≤ 4 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (1-k))]
  have f := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr kp)
  have l := mul_nonneg (mul_nonneg ap (show 0 ≤ p by linarith)) (sub_nonneg.mpr pb.le)
  refine ⟨kp, ap, ?_⟩
  linarith

def controller_trace_stmt : Prop :=
  ∀ (k Z η α : ℕ → ℝ) (n : ℕ), 1/2 ≤ k 0 → (∀ i ≤ n, k i < 1) →
    (∀ i < n, 4 ≤ Z i ∧ 0 ≤ η i ∧
      k (i+1) = k i + 2*η i*k i*(Z i-2)/(1-k i^2)^2 ∧
      α i = 2*η i/(1-k (i+1)^2)) →
    Trace (fun i => 1-k i) α n

theorem controller_trace : controller_trace_stmt := by
  intro k Z η α n ka kb h
  have step : ∀ i < n, 1/2 ≤ k i →
      k i ≤ k (i+1) ∧ 0 ≤ α i ∧ α i*(1-k (i+1)) ≤
        4*((1-k i)-(1-k (i+1)))*(1-k i)^2 := by
    intro i hi a
    obtain ⟨z, e, p, q⟩ := h i hi
    exact charge _ _ _ _ _ a (kb i hi.le) (kb (i+1) hi) z e p q
  have keep : ∀ i ≤ n, 1/2 ≤ k i := by
    intro i
    induction i with
    | zero => exact fun _ => ka
    | succ i ih =>
      intro hi
      have a := ih (Nat.le_of_succ_le hi)
      exact a.trans (step i hi a).1
  refine ⟨fun i hi => sub_pos.mpr (kb i hi), ?_⟩
  intro i hi
  obtain ⟨p, q⟩ := step i hi (keep i hi.le)
  exact ⟨sub_le_sub_left p 1, q⟩

def trace_cut_stmt : Prop :=
  ∀ (x α : ℕ → ℝ) (n : ℕ), Trace x α n → ∀ j ≤ n, Trace x α j

theorem trace_cut : trace_cut_stmt := by
  intro x α n t j hj
  exact ⟨fun i hi => t.1 i (hi.trans hj), fun i hi => t.2 i (hi.trans_le hj)⟩

def suffix_bound_stmt : Prop :=
  ∀ (x α : ℕ → ℝ) (n : ℕ), Trace x α n → ∀ b ≤ n,
    x n ≤ x b ∧ mass α b ≤ mass α n ∧
    (mass α n - mass α b)*x n ≤ 4*(x b - x n)*(x b)^2

theorem suffix_bound : suffix_bound_stmt := by
  intro x α n
  induction n with
  | zero =>
    intro _ b hb
    have e := Nat.eq_zero_of_le_zero hb
    simp [e]
  | succ n ih =>
    intro t b hb
    rcases Nat.eq_or_lt_of_le hb with eq | lt
    · simp [eq]
    have h := Nat.le_of_lt_succ lt
    obtain ⟨p, q, v⟩ := ih (trace_cut _ _ _ t n (Nat.le_succ n)) b h
    obtain ⟨r, s, a⟩ := t.2 n (Nat.lt_succ_self n)
    have m : mass α (n+1) = mass α n + α n := sum_range_succ α n
    have z := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr q)
    have u : x n ^ 2 ≤ x b ^ 2 := by
      have j := t.1 n (Nat.le_succ n)
      nlinarith
    have c := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr r)
    rw [m]
    refine ⟨r.trans p, by linarith, ?_⟩
    linarith

def suffix_drop_stmt : Prop :=
  ∀ (x α : ℕ → ℝ) (n b : ℕ) (e : ℝ), Trace x α n → b ≤ n →
    0 < e → mass α b + e ≤ mass α n → x n ≤ 4 * (x b)^3 / e

theorem suffix_drop : suffix_drop_stmt := by
  intro x α n b e t h he q
  have p := t.1 n (le_refl _)
  have v := (suffix_bound _ _ n t b h).2.2
  apply (le_div_iff₀ he).mpr
  linarith [mul_le_mul_of_nonneg_right q p.le, mul_nonneg p.le (sq_nonneg (x b))]

def last_charge_stmt : Prop :=
  ∀ (α : ℕ → ℝ) (n : ℕ) (e : ℝ), 0 < e → e ≤ mass α n →
    ∃ b < n, mass α b + e ≤ mass α n ∧ mass α n < mass α (b+1) + e

theorem last_charge : last_charge_stmt := by
  classical
  intro α n e he h
  let F := (range (n+1)).filter (fun i => mass α i + e ≤ mass α n)
  have zero : 0 ∈ F := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.zero_lt_succ _), by simpa [mass] using h⟩
  have ne : F.Nonempty := ⟨0,zero⟩
  let b := F.max' ne
  have hi : b ∈ F := F.max'_mem ne
  obtain ⟨u,v⟩ := mem_filter.mp hi
  have hn := Nat.le_of_lt_succ (mem_range.mp u)
  have hb : b < n := by
    rcases Nat.eq_or_lt_of_le hn with eq | lt
    · rw [eq] at v
      linarith
    · exact lt
  refine ⟨b,hb,v,?_⟩
  by_contra hw
  have w := le_of_not_gt hw
  have nxt : b+1 ∈ F := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ hb),w⟩
  have le : b+1 ≤ b := F.le_max' (b+1) nxt
  exact (Nat.lt_irrefl b) le

def cube_order_stmt : Prop :=
  ∀ u v e : ℝ, 0 < u → 0 < e → u ≤ v → 4*u^3/e ≤ 4*v^3/e

theorem cube_order : cube_order_stmt := by
  intro u v e hu he h
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h 3) (by norm_num)) he.le

def sparse_cover_stmt : Prop :=
  ∀ (x α : ℕ → ℝ) (e : ℝ), 0 < e → ∀ d n : ℕ,
    Trace x α n → envelope e (x 0) d < x n →
    ∃ s : Finset ℕ, s ⊆ range n ∧ s.card < d ∧
      mass α n < (∑ i ∈ s, α i) + d*e

theorem sparse_cover : sparse_cover_stmt := by
  intro x α e he d
  induction d with
  | zero =>
    intro n t h
    have le := (suffix_bound x α n t 0 (Nat.zero_le n)).1
    exact False.elim (not_lt_of_ge le h)
  | succ d ih =>
    intro n t h
    by_cases hm : mass α n < e
    · refine ⟨∅, empty_subset _, by simp, ?_⟩
      rw [sum_empty, Nat.cast_succ]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) he.le]
    obtain ⟨b, hb, p, q⟩ := last_charge α n e he (le_of_not_gt hm)
    have drop := suffix_drop x α n b e t hb.le he p
    have lt : envelope e (x 0) d < x b := by
      by_contra hn
      have le := cube_order _ _ _ (t.1 b hb.le) he (le_of_not_gt hn)
      rw [envelope] at h
      linarith
    obtain ⟨s, sub, card, w⟩ := ih b (trace_cut x α n t b hb.le) lt
    have out : b ∉ s := fun a => Nat.lt_irrefl b (mem_range.mp (sub a))
    refine ⟨insert b s, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with eq | inS
      · exact mem_range.mpr (by rw [eq]; exact hb)
      · exact mem_range.mpr ((mem_range.mp (sub inS)).trans hb)
    · rw [card_insert_of_notMem out]
      exact Nat.succ_lt_succ card
    · rw [sum_insert out, Nat.cast_succ]
      have r : mass α (b+1) = mass α b + α b := sum_range_succ α b
      linarith

def factors (s : Finset ℕ) (α : ℕ → ℝ) (u : ℝ) :=
  ∏ i ∈ s, (1 - α i * u)

def remaining_product_stmt : Prop :=
  ∀ (α : ℕ → ℝ) (u : ℝ), 0 ≤ u → ∀ s : Finset ℕ,
    (∀ i ∈ s, 0 ≤ α i) → (∑ i ∈ s, α i) * u ≤ 1/2 →
    1 - (∑ i ∈ s, α i) * u ≤ factors s α u

theorem remaining_product : remaining_product_stmt := by
  intro α u hu s
  induction s using Finset.induction_on with
  | empty => simp [factors]
  | @insert i s hi ih =>
    intro h q
    have p : 0 ≤ α i := h _ (mem_insert_self _ _)
    have z : ∀ j ∈ s, 0 ≤ α j := fun j hj => h _ (mem_insert_of_mem hj)
    rw [sum_insert hi] at q
    have a := mul_nonneg p hu
    have b := mul_nonneg (sum_nonneg z) hu
    have v := ih z (by linarith)
    have c : 0 ≤ 1-α i*u := by linarith
    have g := mul_le_mul_of_nonneg_left v c
    unfold factors at g ⊢
    rw [prod_insert hi, sum_insert hi]
    linarith [mul_nonneg a b]

def residual {ι : Type} [Fintype ι] (w lam : ι → ℝ) (α : ℕ → ℝ)
    (s : Finset ℕ) :=
  ∑ j, w j * (factors s α (lam j))^2

def factor_comparison_stmt : Prop :=
  ∀ (α : ℕ → ℝ) (n : ℕ) (s : Finset ℕ) (u : ℝ), 0 ≤ u →
    s ⊆ range n → (∀ i < n, 0 ≤ α i) →
    (mass α n - ∑ i ∈ s, α i) * u ≤ 1/2 →
    (factors s α u)^2 ≤ 4 * (factors (range n) α u)^2

theorem factor_comparison : factor_comparison_stmt := by
  intro α n s u hu sub h q
  have z : ∀ i ∈ range n \ s, 0 ≤ α i := by
    intro i hi
    exact h i (mem_range.mp (mem_sdiff.mp hi).1)
  have e : (∑ i ∈ range n \ s, α i) = mass α n - ∑ i ∈ s, α i :=
    sum_sdiff_eq_sub sub
  have p := remaining_product α u hu _ z (by rw [e]; exact q)
  rw [e] at p
  have a : 1 ≤ 4*(factors (range n \ s) α u)^2 := by nlinarith
  have mul : factors (range n \ s) α u * factors s α u =
      factors (range n) α u := prod_sdiff sub
  rw [← mul, mul_pow]
  linarith [mul_le_mul_of_nonneg_right a (sq_nonneg (factors s α u))]

def residual_bound_stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] (w lam : ι → ℝ) (α : ℕ → ℝ) (n d : ℕ)
    (e : ℝ) (s : Finset ℕ), (∀ j, 0 ≤ w j) →
    (∀ j, 0 ≤ lam j ∧ (d:ℝ)*e*lam j ≤ 1/2) →
    (∀ i < n, 0 ≤ α i) → s ⊆ range n →
    mass α n < (∑ i ∈ s, α i) + d*e →
    residual w lam α s ≤ 4 * residual w lam α (range n)

theorem residual_bound : residual_bound_stmt := by
  intro ι _ w lam α n d e s hw hl ha hs h
  unfold residual
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  obtain ⟨p, q⟩ := hl j
  have m : mass α n - (∑ i ∈ s, α i) ≤ d*e := by linarith
  have a := factor_comparison α n s _ p hs ha
    ((mul_le_mul_of_nonneg_right m p).trans q)
  linarith [mul_le_mul_of_nonneg_left a (hw j)]

def spectral_margin_stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] (w lam : ι → ℝ) (x α : ℕ → ℝ)
    (n d : ℕ) (e : ℝ), 0 < e → Trace x α n →
    (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ lam j ∧ (d:ℝ)*e*lam j ≤ 1/2) →
    (∀ s : Finset ℕ, s ⊆ range n → s.card < d → 16 < residual w lam α s) →
    residual w lam α (range n) ≤ 4 → x n ≤ envelope e (x 0) d

theorem spectral_margin : spectral_margin_stmt := by
  intro ι _ w lam x α n d e he t hw hl lower upper
  by_contra hn
  obtain ⟨s, hs, c, h⟩ := sparse_cover x α e he d n t (lt_of_not_ge hn)
  have a := residual_bound w lam α n d e s hw hl
    (fun i hi => (t.2 i hi).2.1) hs h
  linarith [lower s hs c]

def two_modes_stmt : Prop :=
  ∀ a : ℝ, 200/9 ≤ 100*(1-a)^2 + 200*(1-2*a)^2

theorem two_modes : two_modes_stmt := by
  intro a
  nlinarith [sq_nonneg (9*a-5)]

def pair_res (a : ℕ → ℝ) (s : Finset ℕ) :=
  residual (fun i : Bool => if i then 200 else 100)
    (fun i : Bool => if i then 2 else 1) a s

def pair_lower_stmt : Prop :=
  ∀ (α : ℕ → ℝ) (s : Finset ℕ), s.card < 2 → 16 < pair_res α s

theorem pair_lower : pair_lower_stmt := by
  intro α s h
  have le : s.card ≤ 1 := Nat.le_of_lt_succ h
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · obtain ⟨i, rfl⟩ := card_eq_one.mp eq
    simp [pair_res, residual, factors]
    linarith [two_modes (α i)]
  · have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt))
    rw [eq]
    norm_num [pair_res, residual, factors, Fintype.sum_bool]

def ninth_power_stmt : Prop :=
  ∀ (k η α : ℕ → ℝ) (n : ℕ), 1/2 ≤ k 0 → (∀ i ≤ n, k i < 1) →
    (∀ i < n, 4 ≤ pair_res α (range i) ∧ 0 ≤ η i ∧
      k (i+1) = k i + 2*η i*k i*(pair_res α (range i)-2)/(1-k i^2)^2 ∧
      α i = 2*η i/(1-k (i+1)^2)) →
    pair_res α (range n) ≤ 4 → 1-k n ≤ 32^4 * (1-k 0)^9

theorem ninth_power : ninth_power_stmt := by
  intro k η α n ka kb h hz
  have t := controller_trace k (fun i => pair_res α (range i)) η α n ka kb h
  have b := spectral_margin (fun i : Bool => if i then 200 else 100)
    (fun i : Bool => if i then 2 else 1) (fun i => 1-k i) α n 2 (1/8)
    (by norm_num) t (by intro j; cases j <;> norm_num)
    (by intro j; cases j <;> norm_num) (fun s _ p => pair_lower α s p) hz
  refine b.trans ?_
  simp only [envelope]
  exact le_of_eq (by ring)

end

end SharedStep

-- Public statement comparisons and dependency reports.
example : SharedStep.stable_denom_stmt := SharedStep.stable_denom
#print axioms SharedStep.stable_denom
example : SharedStep.stable_margin_stmt := SharedStep.stable_margin
#print axioms SharedStep.stable_margin
example : SharedStep.state_cost_stmt := SharedStep.state_cost
#print axioms SharedStep.state_cost
example : SharedStep.saddle_stmt := SharedStep.saddle
#print axioms SharedStep.saddle
example : SharedStep.gradients_stmt := SharedStep.gradients
#print axioms SharedStep.gradients
example : SharedStep.stationarity_stmt := SharedStep.stationarity
#print axioms SharedStep.stationarity
example : SharedStep.strip_ranges_stmt := SharedStep.strip_ranges
#print axioms SharedStep.strip_ranges
example : SharedStep.strip_numerators_stmt := SharedStep.strip_numerators
#print axioms SharedStep.strip_numerators
example : SharedStep.scaled_fields_stmt := SharedStep.scaled_fields
#print axioms SharedStep.scaled_fields
example : SharedStep.strip_speed_stmt := SharedStep.strip_speed
#print axioms SharedStep.strip_speed
example : SharedStep.strip_motion_stmt := SharedStep.strip_motion
#print axioms SharedStep.strip_motion
example : SharedStep.cubic_stmt := SharedStep.cubic
#print axioms SharedStep.cubic
example : SharedStep.region_strip_stmt := SharedStep.region_strip
#print axioms SharedStep.region_strip
example : SharedStep.stable_step_stmt := SharedStep.stable_step
#print axioms SharedStep.stable_step
example : SharedStep.ray_step_stmt := SharedStep.ray_step
#print axioms SharedStep.ray_step
example : SharedStep.prefix_budget_stmt := SharedStep.prefix_budget
#print axioms SharedStep.prefix_budget
example : SharedStep.no_recovery_stmt := SharedStep.no_recovery
#print axioms SharedStep.no_recovery
example : SharedStep.overspend_stmt := SharedStep.overspend
#print axioms SharedStep.overspend
example : SharedStep.initial_strip_stmt := SharedStep.initial_strip
#print axioms SharedStep.initial_strip
example : SharedStep.all_orders_stmt := SharedStep.all_orders
#print axioms SharedStep.all_orders
example : SharedStep.reversal_stmt := SharedStep.reversal
#print axioms SharedStep.reversal
example : SharedStep.envelope_pos_stmt := SharedStep.envelope_pos
#print axioms SharedStep.envelope_pos
example : SharedStep.charge_stmt := SharedStep.charge
#print axioms SharedStep.charge
example : SharedStep.controller_trace_stmt := SharedStep.controller_trace
#print axioms SharedStep.controller_trace
example : SharedStep.trace_cut_stmt := SharedStep.trace_cut
#print axioms SharedStep.trace_cut
example : SharedStep.suffix_bound_stmt := SharedStep.suffix_bound
#print axioms SharedStep.suffix_bound
example : SharedStep.suffix_drop_stmt := SharedStep.suffix_drop
#print axioms SharedStep.suffix_drop
example : SharedStep.last_charge_stmt := SharedStep.last_charge
#print axioms SharedStep.last_charge
example : SharedStep.cube_order_stmt := SharedStep.cube_order
#print axioms SharedStep.cube_order
example : SharedStep.sparse_cover_stmt := SharedStep.sparse_cover
#print axioms SharedStep.sparse_cover
example : SharedStep.remaining_product_stmt := SharedStep.remaining_product
#print axioms SharedStep.remaining_product
example : SharedStep.factor_comparison_stmt := SharedStep.factor_comparison
#print axioms SharedStep.factor_comparison
example : SharedStep.residual_bound_stmt := SharedStep.residual_bound
#print axioms SharedStep.residual_bound
example : SharedStep.spectral_margin_stmt := SharedStep.spectral_margin
#print axioms SharedStep.spectral_margin
example : SharedStep.two_modes_stmt := SharedStep.two_modes
#print axioms SharedStep.two_modes
example : SharedStep.pair_lower_stmt := SharedStep.pair_lower
#print axioms SharedStep.pair_lower
example : SharedStep.ninth_power_stmt := SharedStep.ninth_power
#print axioms SharedStep.ninth_power

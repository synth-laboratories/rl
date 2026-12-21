import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
namespace FrontierRL.Rewards
noncomputable section
open Finset

variable {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}

-- Work in any single projection of the feature table. Paths start at stage zero.
structure Process (Ω S A : Type) [Fintype Ω] [Fintype S] [Fintype A] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  unit : ∑ ω, mass ω = 1
  state : ℕ → Ω → S
  act : ℕ → Ω → A
  init : S → ℝ
  trans : ℕ → S → A → S → ℝ
  expert : ℕ → S → A → ℝ

abbrev Table (S : Type) := ℕ → S → ℝ
abbrev Features (S A : Type) := ℕ → S → A → ℝ

def avg (w : Process Ω S A) (f : Ω → ℝ) : ℝ := ∑ ω, w.mass ω * f ω

def past (w : Process Ω S A) (i : ℕ) (ω ν : Ω) : Prop :=
  ∀ j, j < i → w.state j ω = w.state j ν ∧ w.act j ω = w.act j ν

def prior (w : Process Ω S A) (i : ℕ) (k : Ω → ℝ) : Prop :=
  ∀ ω ν, past w i ω ν → k ω = k ν

def current (w : Process Ω S A) (i : ℕ) (k : Ω → ℝ) : Prop :=
  ∀ ω ν, past w i ω ν → w.state i ω = w.state i ν → k ω = k ν

def forecast (w : Process Ω S A) (f : S → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  match i with
  | 0 => ∑ s, w.init s * f s
  | j+1 => ∑ s, w.trans j (w.state j ω) (w.act j ω) s * f s

-- Finite conditional expectation identities. State draws include the initial draw.
structure Laws (w : Process Ω S A) (T : ℕ) : Prop where
  states : ∀ i, i < T → ∀ k, prior w i k → ∀ f : S → ℝ,
    avg w (fun ω => k ω * f (w.state i ω)) =
      avg w (fun ω => k ω * forecast w f i ω)
  actions : ∀ i, i < T → ∀ k, current w i k → ∀ g : S → A → ℝ,
    avg w (fun ω => k ω * g (w.state i ω) (w.act i ω)) =
      avg w (fun ω => k ω * ∑ a, w.expert i (w.state i ω) a * g (w.state i ω) a)

def score (w : Process Ω S A) (φ : Features S A) (u : Table S)
    (i : ℕ) (s : S) (a : A) : ℝ :=
  φ i s a + ∑ y, w.trans i s a y * u (i+1) y

structure Suffix (w : Process Ω S A) (φ : Features S A) (u : Table S) (T : ℕ) : Prop where
  last : ∀ s, u T s = 0
  step : ∀ i, i < T → ∀ s, u i s = ∑ a, w.expert i s a * score w φ u i s a

def actionNoise (w : Process Ω S A) (φ : Features S A) (u : Table S) (i : ℕ) (ω : Ω) : ℝ :=
  score w φ u i (w.state i ω) (w.act i ω) - u i (w.state i ω)

def stateNoise (w : Process Ω S A) (p : Table S) (i : ℕ) (ω : Ω) : ℝ :=
  p i (w.state i ω) - forecast w (p i) i ω

def corrected (w : Process Ω S A) (φ : Features S A) (p : Table S) (T : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range T, φ i (w.state i ω) (w.act i ω)) - ∑ i ∈ range T, stateNoise w p i ω

def center (w : Process Ω S A) (u : Table S) : ℝ := ∑ s, w.init s * u 0 s

def actionVar (w : Process Ω S A) (φ : Features S A) (u : Table S) (T : ℕ) : ℝ :=
  ∑ i ∈ range T, avg w (fun ω => (actionNoise w φ u i ω)^2)

def errorVar (w : Process Ω S A) (u p : Table S) (T : ℕ) : ℝ :=
  ∑ i ∈ range T, avg w (fun ω => (stateNoise w (u-p) i ω)^2)

def correctedVar (w : Process Ω S A) (φ : Features S A) (u p : Table S) (T : ℕ) : ℝ :=
  avg w (fun ω => (corrected w φ p T ω - center w u)^2)

-- The pilot table p is arbitrary and need not obey a Bellman equation.
def pathIdentity : Prop :=
  ∀ {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}
    (w : Process Ω S A) (φ : Features S A) (u p : Table S),
    Suffix w φ u T → ∀ ω, corrected w φ p T ω - center w u =
      ∑ i ∈ range T, (actionNoise w φ u i ω + stateNoise w (u-p) i ω)

def unbiased : Prop :=
  ∀ {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}
    (w : Process Ω S A) (φ : Features S A) (u p : Table S),
    Laws w T → Suffix w φ u T → avg w (corrected w φ p T) = center w u

def orthogonal : Prop :=
  ∀ {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}
    (w : Process Ω S A) (φ : Features S A) (u p : Table S),
    Laws w T → Suffix w φ u T →
    correctedVar w φ u p T = actionVar w φ u T + errorVar w u p T

def directionalVariance : Prop :=
  ∀ {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}
    (w : Process Ω S A) (φ : Features S A) (u p : Table S) {β b : ℝ},
    Laws w T → Suffix w φ u T → actionVar w φ u T = β →
    (∀ i, i < T → ∀ s, (u i s - p i s)^2 ≤ b) → T*b ≤ β →
    correctedVar w φ u p T ≤ 2*β

end
end FrontierRL.Rewards
set_option autoImplicit false
namespace FrontierRL.Rewards
noncomputable section
open Finset


-- The path from the true parameter to a feasible candidate. For scale s the
-- Hessian norm of the displacement is s*y. The local radius is in that norm.
structure Segment (gap : ℝ → ℝ) (y a ρ ε : ℝ) : Prop where
  norm : 0 ≤ y
  dual : 0 ≤ a
  convex : ∀ s, 0 ≤ s → s ≤ 1 → gap s ≤ s * gap 1
  fit : gap 1 ≤ ε^2
  lower : ∀ s, 0 ≤ s → s ≤ 1 → s*y ≤ ρ → (s*y)^2 / 4 - a*(s*y) ≤ gap s

def localization : Prop :=
  ∀ {gap : ℝ → ℝ} {y a ρ ε : ℝ}, Segment gap y a ρ ε →
    0 ≤ ε → 4*a + 2*ε < ρ → y ≤ 4*a + 2*ε

-- The pilot scale u = B sqrt(x/(m λ)), the final scale v = sqrt(β x/m),
-- ε = sqrt(β)/m, ρ = r sqrt(λ). The explicit threshold implies 32*u ≤ ρ.
structure Scales (u v ρ ε : ℝ) : Prop where
  positive : 0 < v
  order : v ≤ u
  tolerance : 0 ≤ ε
  small : ε ≤ v
  sample : 32*u ≤ ρ

def pilotBound : Prop :=
  ∀ {gap : ℝ → ℝ} {u v ρ ε y a : ℝ},
    Scales u v ρ ε → Segment gap y a ρ ε → a ≤ 3*u → y ≤ 14*u ∧ y ≤ ρ

-- The pooled inverse norm a is bounded by the convex combination of fold norms.
def finalBound : Prop :=
  ∀ {gap : ℝ → ℝ} {u v ρ ε y a a₁ a₂ w m n β x d l : ℝ},
    Scales u v ρ ε → Segment gap y a ρ ε →
    0 ≤ w → w ≤ 1 → a ≤ w*a₁ + (1-w)*a₂ → a₁ ≤ 6*v → a₂ ≤ 6*v →
    0 < m → n ≤ 3*m → 0 < β → m*v^2 = β*x → x ≤ 4*d*l →
    m*y^2 ≤ 676*β*x ∧ n*y^2 ≤ 8192*β*d*l

-- gap i is the objective gap after update i. dist i is the squared distance
-- before that update. The tolerance for this theorem is in objective units.
def solverBound : Prop :=
  ∀ (dist gap : ℕ → ℝ) (n : ℕ) (K R err tol loss : ℝ),
    0 < n → 0 ≤ K → 0 ≤ dist n → dist 0 ≤ 4*R^2 →
    4*K*R^2 ≤ n*tol → 4*R*err ≤ tol →
    (∀ i, i < n → gap i ≤ K/2*(dist i - dist (i+1)) + 2*R*err) →
    n*loss ≤ ∑ i ∈ range n, gap i → loss ≤ tol

end
end FrontierRL.Rewards
set_option autoImplicit false
namespace FrontierRL.Rewards
noncomputable section
open Finset

variable {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}

variable (w : Process Ω S A) (φ : Features S A) (u p : Table S)

lemma forecast_sub (i : ℕ) (ω : Ω) :
    forecast w ((u-p) i) i ω = forecast w (u i) i ω - forecast w (p i) i ω := by
  cases i <;> simp only [forecast, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma telescopes (ω : Ω) (n : ℕ) :
    (∑ i ∈ range n, (actionNoise w φ u i ω + stateNoise w (u-p) i ω)) =
      corrected w φ p n ω - center w u + forecast w (u n) n ω := by
  induction n with
  | zero => simp [corrected, center, forecast]
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold corrected
    rw [sum_range_succ, sum_range_succ]
    unfold stateNoise
    rw [forecast_sub]
    simp only [actionNoise, score, forecast, Pi.sub_apply]
    ring

theorem checkedPath : pathIdentity := by
  intro Ω S A _ _ _ T w φ u p su ω
  rw [telescopes]
  have last : forecast w (u T) T ω = 0 := by
    have h (n : ℕ) : forecast w (u T) n ω = 0 := by
      cases n <;> simp [forecast, su.last]
    exact h T
  rw [last, add_zero]

lemma known_forecast {i : ℕ} (f : S → ℝ) : prior w i (forecast w f i) := by
  intro ω ν eq
  cases i with
  | zero => rfl
  | succ j =>
    obtain ⟨hs, ha⟩ := eq j (Nat.lt_succ_self _)
    simp only [forecast, hs, ha]

lemma known_noise (i : ℕ) : current w i (stateNoise w p i) := by
  intro ω ν eq hs
  unfold stateNoise
  rw [hs, known_forecast w (p i) ω ν eq]

def increment (i : ℕ) (ω : Ω) : ℝ :=
  actionNoise w φ u i ω + stateNoise w (u-p) i ω

def historySum (i : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range i, increment w φ u p j ω

lemma known_history (i : ℕ) : prior w i (historySum w φ u p i) := by
  intro ω ν eq
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  obtain ⟨hs, ha⟩ := eq j h
  have priorEq : past w j ω ν := fun k hk => eq k (hk.trans h)
  have stateEq := known_noise w (u-p) j ω ν priorEq hs
  simp only [increment, stateEq, actionNoise, hs, ha]

lemma before_action {i : ℕ} {k : Ω → ℝ} (hk : prior w i k) : current w i k :=
  fun ω ν eq _ => hk ω ν eq

end
end FrontierRL.Rewards
set_option autoImplicit false
namespace FrontierRL.Rewards
noncomputable section
open Finset

variable {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}

variable (w : Process Ω S A) (φ : Features S A) (u p : Table S)

lemma avg_add (f g : Ω → ℝ) :
    avg w (fun ω => f ω + g ω) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (f g : Ω → ℝ) :
    avg w (fun ω => f ω - g ω) = avg w f - avg w g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_const (b : ℝ) : avg w (fun _ => b) = b := by
  rw [avg, ← sum_mul, w.unit, one_mul]

lemma avg_scale (b : ℝ) (f : Ω → ℝ) :
    avg w (fun ω => b * f ω) = b * avg w f := by
  rw [avg, avg, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma state_centered (h : Laws w T) {i : ℕ} (hi : i < T)
    {k : Ω → ℝ} (hk : prior w i k) :
    avg w (fun ω => k ω * stateNoise w p i ω) = 0 := by
  simp only [stateNoise, mul_sub, avg_sub, h.states i hi k hk (p i), sub_self]

lemma choice_centered (h : Laws w T) (su : Suffix w φ u T) {i : ℕ} (hi : i < T)
    {k : Ω → ℝ} (hk : current w i k) :
    avg w (fun ω => k ω * actionNoise w φ u i ω) = 0 := by
  simp only [actionNoise, mul_sub, avg_sub, h.actions i hi k hk (score w φ u i),
    ← su.step i hi, sub_self]

lemma diff_centered (h : Laws w T) (su : Suffix w φ u T) {i : ℕ} (hi : i < T)
    {k : Ω → ℝ} (hk : prior w i k) :
    avg w (fun ω => k ω * increment w φ u p i ω) = 0 := by
  simp only [increment, mul_add, avg_add, state_centered w (u-p) h hi hk,
    choice_centered w φ u h su hi (before_action w hk), add_zero]

theorem checkedMean : unbiased := by
  intro Ω S A _ _ _ T w φ u p h su
  have zero : avg w (fun ω => corrected w φ p T ω - center w u) = 0 := by
    simp only [checkedPath w φ u p su, avg, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    have one : prior w i (fun _ => 1) := fun _ _ _ => rfl
    have total := diff_centered w φ u p h su (mem_range.mp hi) one
    simpa only [one_mul, increment, avg] using total
  rw [avg_sub, avg_const] at zero
  exact sub_eq_zero.mp zero

end
end FrontierRL.Rewards
set_option autoImplicit false
namespace FrontierRL.Rewards
noncomputable section
open Finset

variable {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}

variable (w : Process Ω S A) (φ : Features S A) (u p : Table S)

lemma pythagoras (f g : Ω → ℝ) (orth : avg w (fun ω => f ω * g ω) = 0) :
    avg w (fun ω => (f ω + g ω)^2) =
    avg w (fun ω => (f ω)^2) + avg w (fun ω => (g ω)^2) := by
  have ident (ω : Ω) : (f ω + g ω)^2 = (f ω)^2 + (g ω)^2 + 2 * (f ω * g ω) := by ring
  simp only [ident, avg_add, avg_scale, orth, mul_zero, add_zero]

lemma moment_step (h : Laws w T) (su : Suffix w φ u T) (i : ℕ) (hi : i < T) :
    avg w (fun ω => (historySum w φ u p (i+1) ω)^2) =
      avg w (fun ω => (historySum w φ u p i ω)^2) +
      (avg w (fun ω => (actionNoise w φ u i ω)^2) +
        avg w (fun ω => (stateNoise w (u-p) i ω)^2)) := by
  have add (ω : Ω) : historySum w φ u p (i+1) ω =
      historySum w φ u p i ω + increment w φ u p i ω := sum_range_succ _ _
  have orth := diff_centered w φ u p h su hi (known_history w φ u p i)
  have now : avg w (fun ω => actionNoise w φ u i ω * stateNoise w (u-p) i ω) = 0 := by
    have zero := choice_centered w φ u h su hi (known_noise w (u-p) i)
    simpa only [mul_comm] using zero
  simp only [add]
  rw [pythagoras w _ _ orth]
  unfold increment
  rw [pythagoras w _ _ now]

theorem checkedOrthogonal : orthogonal := by
  intro Ω S A _ _ _ T w φ u p h su
  have total (n : ℕ) (hn : n ≤ T) :
      avg w (fun ω => (historySum w φ u p n ω)^2) =
        actionVar w φ u n + errorVar w u p n := by
    induction n with
    | zero => simp [historySum, actionVar, errorVar, avg_const]
    | succ i ih =>
      rw [moment_step w φ u p h su i hn, ih (Nat.le_of_succ_le hn)]
      unfold actionVar errorVar
      rw [sum_range_succ, sum_range_succ]
      ring
  unfold correctedVar
  simp only [checkedPath w φ u p su]
  exact total T le_rfl

lemma state_bound (h : Laws w T) {i : ℕ} (hi : i < T) (b : ℝ)
    (hb : ∀ s, (p i s)^2 ≤ b) :
    avg w (fun ω => (stateNoise w p i ω)^2) ≤ b := by
  let f := forecast w (p i) i
  have zero : avg w (fun ω => f ω * stateNoise w p i ω) = 0 :=
    state_centered w p h hi (known_forecast w (p i))
  have sq := pythagoras w f _ zero
  have ident (ω : Ω) : f ω + stateNoise w p i ω = p i (w.state i ω) :=
    add_sub_cancel _ _
  simp only [ident] at sq
  have bound : avg w (fun ω => (p i (w.state i ω))^2) ≤ b := by
    calc
      _ ≤ avg w (fun _ => b) := sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hb _) (w.nonneg ω)
      _ = b := avg_const _ _
  have positive : 0 ≤ avg w (fun ω => (f ω)^2) :=
    sum_nonneg fun ω _ => mul_nonneg (w.nonneg ω) (sq_nonneg _)
  linarith

theorem checkedVariance : directionalVariance := by
  intro Ω S A _ _ _ T w φ u p β b h su cov bound cover
  rw [checkedOrthogonal w φ u p h su, cov]
  have residual : errorVar w u p T ≤ β := calc
    _ ≤ ∑ _i ∈ range T, b := sum_le_sum fun i hi =>
      state_bound w (u-p) h (mem_range.mp hi) b (bound i (mem_range.mp hi))
    _ = T*b := by simp
    _ ≤ β := cover
  linarith

end
end FrontierRL.Rewards
set_option autoImplicit false
namespace FrontierRL.Rewards
noncomputable section
open Finset


lemma quadratic {z a ε : ℝ} (ha : 0 ≤ a) (he : 0 ≤ ε) (h : z^2/4 - a*z ≤ ε^2) :
    z ≤ 4*a + 2*ε := by
  by_contra! hz
  have pos : 0 < (z - (4*a + 2*ε)) * (z + 2*ε) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg ha he]

theorem checkedLocal : localization := by
  intro gap y a ρ ε seg he within
  have small (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (locality : s*y ≤ ρ) :
      s*y ≤ 4*a + 2*ε := by
    apply quadratic seg.dual he
    calc
      _ ≤ gap s := seg.lower s hs hs1 locality
      _ ≤ s * gap 1 := seg.convex s hs hs1
      _ ≤ s * ε^2 := mul_le_mul_of_nonneg_left seg.fit hs
      _ ≤ ε^2 := mul_le_of_le_one_left (sq_nonneg ε) hs1
  by_cases hy : y ≤ ρ
  · simpa using small 1 zero_le_one le_rfl (by simpa using hy)
  · have pos : 0 < ρ := by linarith [seg.dual]
    have hp : 0 < y := by linarith
    have eq : (ρ/y)*y = ρ := div_mul_cancel₀ _ hp.ne'
    have upper := small (ρ/y) (by positivity) ((div_le_one hp).mpr (by linarith)) eq.le
    linarith

theorem checkedPilot : pilotBound := by
  intro gap u v ρ ε y a c seg ha
  have thresh : 4*a + 2*ε ≤ 14*u := by linarith [c.small, c.order]
  have inside : 14*u < ρ := by linarith [c.positive, c.order, c.sample]
  have fit := checkedLocal seg c.tolerance (thresh.trans_lt inside)
  exact ⟨fit.trans thresh, (fit.trans thresh).trans inside.le⟩

theorem checkedFinal : finalBound := by
  intro gap u v ρ ε y a a₁ a₂ w m n β x d l c seg hw h1 mix hleft hright hm hn hb hscale hx
  have pool : a ≤ 6*v := by
    linarith [mul_le_mul_of_nonneg_left hleft hw,
      mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr h1)]
  have thresh : 4*a + 2*ε ≤ 26*v := by linarith [c.small]
  have inside : 26*v < ρ := by linarith [c.positive, c.order, c.sample]
  have fit := (checkedLocal seg c.tolerance (thresh.trans_lt inside)).trans thresh
  have square : y^2 ≤ (26*v)^2 := pow_le_pow_left₀ seg.norm fit 2
  have risk : m*y^2 ≤ 676*β*x := by linarith [mul_le_mul_of_nonneg_left square hm.le]
  have lower : 0 ≤ β*x := hscale ▸ mul_nonneg hm.le (sq_nonneg v)
  have pad : β*x ≤ 4*β*d*l := by linarith [mul_le_mul_of_nonneg_left hx hb.le]
  exact ⟨risk, by linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg y)]⟩

theorem checkedSolver : solverBound := by
  intro dist gap n K R err tol loss hn hk hd h0 ht he step mean
  have telescopes (m : ℕ) (hm : m ≤ n) :
      ∑ i ∈ range m, gap i ≤ K/2 * (dist 0 - dist m) + m * (2*R*err) := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith [ih (Nat.le_of_succ_le hm), step i hm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  linarith [telescopes n le_rfl, mul_le_mul_of_nonneg_left h0 hk,
    mul_nonneg hk hd, mul_le_mul_of_nonneg_left he hn'.le]

end
end FrontierRL.Rewards

set_option autoImplicit false
namespace FrontierRL.Rewards
noncomputable section
open Finset


-- The quadratic form of the action covariance is always bounded by the
-- total second moment of the projected feature sum.
def actionBudget : Prop :=
  ∀ {Ω S A : Type} [Fintype Ω] [Fintype S] [Fintype A] {T : ℕ}
    (w : Process Ω S A) (φ : Features S A) (u : Table S) {B : ℝ},
    Laws w T → Suffix w φ u T →
    (∀ ω, (∑ i ∈ range T, φ i (w.state i ω) (w.act i ω))^2 ≤ B^2) →
    actionVar w φ u T ≤ B^2

-- Expected value over a noisy choice and an independent fair state draw.
-- The first action has mean μ. The second action is forced.
def twoMean (μ : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ((1+μ)*(f 1 1 + f 1 (-1)) + (1-μ)*(f (-1) 1 + f (-1) (-1))) / 4

def twoMoments : Prop :=
  ∀ μ C : ℝ, -1 ≤ μ → μ ≤ 1 →
    twoMean μ (fun a y => a + C*y) = μ ∧
    twoMean μ (fun a y => a + C*y - C*y) = μ ∧
    twoMean μ (fun a y => (a + C*y - μ)^2) = 1-μ^2+C^2 ∧
    twoMean μ (fun a y => (a + C*y - C*y - μ)^2) = 1-μ^2

-- Each draw has eight equiprobable labels. Six give a positive action and
-- four give a positive state. Use twice the win indicator to split ties.
def points (n C i j : ℕ) : ℕ :=
  let plus := 2 * (i + C*j)
  let mid := n * (1+C)
  if mid < plus then 2 else if plus = mid then 1 else 0

def tally (n C : ℕ) : ℕ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    points n C i j * n.choose i * n.choose j * 3^i

def eightGames : Prop :=
  tally 8 0 * 4096 = 3807 * (2 * 8^8) ∧
  tally 8 3 * 524288 = 350477 * (2 * 8^8)

end
end FrontierRL.Rewards
set_option autoImplicit false
namespace FrontierRL.Rewards
noncomputable section
open Finset


theorem checkedBudget : actionBudget := by
  intro Ω S A _ _ _ T w φ u B h su bound
  let y := corrected w φ 0 T
  let c := center w u
  have use (i : ℕ) (ω : Ω) : stateNoise w (0 : Table S) i ω = 0 := by
    cases i <;> simp [stateNoise, forecast]
  have small (ω : Ω) : (y ω)^2 ≤ B^2 := by
    simpa only [y, corrected, use, sum_const_zero, sub_zero] using bound ω
  have mean : avg w y = c := checkedMean w φ u 0 h su
  have second : avg w (fun ω => (y ω)^2) ≤ B^2 := by
    calc
      _ ≤ avg w (fun _ => B^2) := sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (small ω) (w.nonneg ω)
      _ = _ := avg_const _ _
  have ident (ω : Ω) : (y ω - c)^2 = (y ω)^2 - 2*c * y ω + c^2 := by ring
  have var : correctedVar w φ u 0 T ≤ B^2 := by
    change avg w (fun ω => (y ω - c)^2) ≤ B^2
    simp only [ident, avg_add, avg_sub, avg_scale, mean, avg_const]
    nlinarith [sq_nonneg c]
  rw [checkedOrthogonal w φ u 0 h su] at var
  have pos : 0 ≤ errorVar w u 0 T :=
    sum_nonneg fun i _ => sum_nonneg fun ω _ => mul_nonneg (w.nonneg ω) (sq_nonneg _)
  linarith

theorem checkedMoments : twoMoments := by
  intro μ C _ _
  unfold twoMean
  exact ⟨by ring, by ring, by ring, by ring⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem checkedEight : eightGames := by
  unfold eightGames tally
  decide

end
end FrontierRL.Rewards

-- Public target comparisons and axiom reports.
example : FrontierRL.Rewards.pathIdentity := FrontierRL.Rewards.checkedPath
#print axioms FrontierRL.Rewards.checkedPath
example : FrontierRL.Rewards.unbiased := FrontierRL.Rewards.checkedMean
#print axioms FrontierRL.Rewards.checkedMean
example : FrontierRL.Rewards.orthogonal := FrontierRL.Rewards.checkedOrthogonal
#print axioms FrontierRL.Rewards.checkedOrthogonal
example : FrontierRL.Rewards.directionalVariance := FrontierRL.Rewards.checkedVariance
#print axioms FrontierRL.Rewards.checkedVariance
example : FrontierRL.Rewards.localization := FrontierRL.Rewards.checkedLocal
#print axioms FrontierRL.Rewards.checkedLocal
example : FrontierRL.Rewards.pilotBound := FrontierRL.Rewards.checkedPilot
#print axioms FrontierRL.Rewards.checkedPilot
example : FrontierRL.Rewards.finalBound := FrontierRL.Rewards.checkedFinal
#print axioms FrontierRL.Rewards.checkedFinal
example : FrontierRL.Rewards.solverBound := FrontierRL.Rewards.checkedSolver
#print axioms FrontierRL.Rewards.checkedSolver
example : FrontierRL.Rewards.actionBudget := FrontierRL.Rewards.checkedBudget
#print axioms FrontierRL.Rewards.checkedBudget
example : FrontierRL.Rewards.twoMoments := FrontierRL.Rewards.checkedMoments
#print axioms FrontierRL.Rewards.checkedMoments
example : FrontierRL.Rewards.eightGames := FrontierRL.Rewards.checkedEight
#print axioms FrontierRL.Rewards.checkedEight

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hidden sign changes in a scalar linear system

A node is a finite history of reversals, with the most recent bit first.
The two children of a node share the same command in the coordinates
of the previous sign. Stopping at the reversal budget or the depth limit
gives a finite extremal problem. The weighted cancellation is exact.

The sections on bilinear planning below concern a separate system.
-/

namespace HiddenModes
noncomputable section
open Finset
open scoped Classical

abbrev Path := List Bool

def changes : Path → ℕ
  | [] => 0
  | false :: p => changes p
  | true :: p => changes p + 1

def join_changes_stmt : Prop :=
  ∀ p q : Path, changes (p ++ q) = changes p + changes q

theorem join_changes : join_changes_stmt := by
  intro p q
  induction p with
  | nil => simp [changes]
  | cons i p ih =>
    cases i <;> simp only [List.cons_append, changes, ih]
    omega

/-- Depth and remaining changes are separate stopping conditions. -/
def mass (a : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | s + 1, n + 1 => (mass a (s+1) n + mass a s n)/(2*a)

def mass_pos_stmt : Prop :=
  ∀ {a : ℝ}, 1 < a → ∀ s n, 0 < mass a s n

theorem mass_pos : mass_pos_stmt := by
  intro a h s n
  induction n generalizing s with
  | zero => cases s <;> simp [mass]
  | succ n ih =>
    cases s with
    | zero => simp [mass]
    | succ s =>
      rw [mass]
      exact div_pos (add_pos (ih (s+1)) (ih s)) (by linarith)

def majorant_step_stmt : Prop :=
  ∀ {a : ℝ}, 1 < a → ∀ s n : ℕ,
    (((1/(2*a-1))^(s+1)+(1/a)^n)+((1/(2*a-1))^s+(1/a)^n))/(2*a) =
      (1/(2*a-1))^(s+1)+(1/a)^(n+1)

theorem majorant_step : majorant_step_stmt := by
  intro a ha s n
  have h : 0 < 2*a-1 := by linarith
  have p : 0 < a := by linarith
  rw [pow_succ, pow_succ (1/a)]
  field_simp
  ring

def mass_bound_stmt : Prop :=
  ∀ {a : ℝ}, 1 < a → ∀ s n : ℕ,
    mass a s n ≤ (1/(2*a-1))^s+(1/a)^n

theorem mass_bound : mass_bound_stmt := by
  intro a ha s n
  have h : 0 < 2*a-1 := by linarith
  have p : 0 < a := by linarith
  induction n generalizing s with
  | zero =>
    cases s <;> rw [mass, pow_zero (1/a)] <;> exact le_add_of_nonneg_left (by positivity)
  | succ n ih =>
    cases s with
    | zero =>
      rw [mass, pow_zero]
      exact le_add_of_nonneg_right (by positivity)
    | succ s =>
      rw [mass, ← majorant_step ha]
      exact div_le_div_of_nonneg_right (add_le_add (ih (s+1)) (ih s)) (by positivity)

/-- A stopped continuation has used all the time or all the changes. -/
def Ended (s n : ℕ) (q : Path) : Prop :=
  q.length ≤ n ∧ changes q ≤ s ∧ (q.length = n ∨ changes q = s)

def stay_end_stmt : Prop :=
  ∀ {s n : ℕ} {p : Path}, Ended (s+1) n p → Ended (s+1) (n+1) (p ++ [false])

theorem stay_end : stay_end_stmt := by
  intro s n p hp
  unfold Ended at *
  rw [join_changes p]
  simp only [List.length_append, List.length_cons, List.length_nil, changes]
  omega

def flip_end_stmt : Prop :=
  ∀ {s n : ℕ} {p : Path}, Ended s n p → Ended (s+1) (n+1) (p ++ [true])

theorem flip_end : flip_end_stmt := by
  intro s n p hp
  unfold Ended at *
  rw [join_changes p]
  simp only [List.length_append, List.length_cons, List.length_nil, changes]
  omega

def fork_bound_stmt : Prop :=
  ∀ {a v l r L R m : ℝ}, 1 < a → 2*a*v = l+r →
    |l| ≤ L*m → |r| ≤ R*m → |v| ≤ (L+R)/(2*a)*m

theorem fork_bound : fork_bound_stmt := by
  intro a v l r L R m ha he hl hr
  have hp : 0 < 2*a := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  have h : 2*a*|v| ≤ |l|+|r| := by
    calc
      _ = |2*a*v| := by rw [abs_mul, abs_of_pos hp]
      _ = |l+r| := by rw [he]
      _ ≤ _ := abs_add_le _ _
  linarith

def stopped_peak_stmt : Prop :=
  ∀ {a : ℝ}, 1 < a → ∀ m : Path → ℝ,
    (∀ p, 2*a*m p = m (false::p)+m (true::p)) →
    ∀ (p : Path) (s n : ℕ), ∃ q : Path, Ended s n q ∧
      |m p| ≤ mass a s n * |m (q ++ p)|

theorem stopped_peak : stopped_peak_stmt := by
  intro a ha m h p s n
  induction n generalizing s p with
  | zero =>
    refine ⟨[], ?_, ?_⟩
    · simp [Ended, changes]
    · cases s <;> simp [mass]
  | succ n ih =>
    cases s with
    | zero =>
      exact ⟨[], by simp [Ended, changes], by simp [mass]⟩
    | succ s =>
      obtain ⟨q, hq, uq⟩ := ih (false::p) (s+1)
      obtain ⟨r, hr, ur⟩ := ih (true::p) s
      rcases le_total |m (q ++ (false::p))| |m (r ++ (true::p))| with huv | huv
      · refine ⟨r ++ [true], flip_end hr, ?_⟩
        rw [List.append_assoc, mass]
        exact fork_bound ha (h p)
          (uq.trans (mul_le_mul_of_nonneg_left huv (mass_pos ha _ _).le)) ur
      · refine ⟨q ++ [false], stay_end hq, ?_⟩
        rw [List.append_assoc, mass]
        exact fork_bound ha (h p) uq
          (ur.trans (mul_le_mul_of_nonneg_left huv (mass_pos ha _ _).le))

/-- The residual mass attains the boundary value one at each stopped leaf. -/
def profile (a : ℝ) (s n : ℕ) (p : Path) :=
  mass a (s-changes p) (n-p.length)

def profile_root_stmt : Prop :=
  ∀ (a : ℝ) (s n : ℕ), profile a s n [] = mass a s n

theorem profile_root : profile_root_stmt := by
  intro a s n
  simp [profile, changes]

def profile_leaf_stmt : Prop :=
  ∀ (a : ℝ) {s n : ℕ} {q : Path}, Ended s n q → profile a s n q = 1

theorem profile_leaf : profile_leaf_stmt := by
  intro a s n q hq
  unfold profile
  rcases hq.2.2 with h | h
  · rw [h, Nat.sub_self]
    cases s-changes q <;> rw [mass]
  · rw [h, Nat.sub_self, mass]

def profile_fork_stmt : Prop :=
  ∀ {a : ℝ}, 1 < a → ∀ (s n : ℕ) (p : Path), changes p < s → p.length < n →
    2*a*profile a s n p = profile a s n (false::p) + profile a s n (true::p)

theorem profile_fork : profile_fork_stmt := by
  intro a ha s n p hs hn
  have es : s-changes p = s-(changes p+1)+1 := by omega
  have en : n-p.length = n-(p.length+1)+1 := by omega
  have hp : 0 < 2*a := by linarith
  simp only [profile, changes, List.length_cons]
  rw [es, en, mass]
  field_simp

def realizable_stmt : Prop :=
  ∀ {a : ℝ}, 1 < a → ∀ (s n : ℕ),
    ∃ u : Path → ℝ, ∀ p : Path, changes p < s → p.length < n →
      profile a s n (false::p) = a*profile a s n p + u p ∧
      profile a s n (true::p) = a*profile a s n p - u p

theorem realizable : realizable_stmt := by
  intro a ha s n
  refine ⟨fun p => profile a s n (false::p) - a*profile a s n p, ?_⟩
  intro p hs hn
  have h := profile_fork ha s n p hs hn
  constructor <;> linarith

structure Distribution (Ω : Type) [Fintype Ω] where
  wt : Ω → ℝ
  nonneg : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i = 1

variable {Ω : Type} [Fintype Ω]

def test (P : Distribution Ω) (z x : Ω → ℝ) : ℝ :=
  ∑ i, P.wt i * (z i * x i)

def energy (P : Distribution Ω) (x : Ω → ℝ) : ℝ :=
  ∑ i, P.wt i * (x i)^2

/-- The new input in previous-sign coordinates cannot use the current sign. -/
def state {X : Type} (a : ℝ) (x : X → ℝ) (u w : Path → X → ℝ) : Path → X → ℝ
  | [] => x
  | false :: p => fun i => a * state a x u w p i + u p i + w p i
  | true :: p => fun i => a * state a x u w p i - u p i + w p i

def cancel_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) (a : ℝ) (z x : Ω → ℝ)
    (u w : Path → Ω → ℝ), (∀ p, test P z (w p) = 0) → ∀ p,
    2*a*test P z (state a x u w p) =
      test P z (state a x u w (false::p)) + test P z (state a x u w (true::p))

theorem cancel : cancel_stmt := by
  intro Ω _ P a z x u w hw p
  calc
    _ = 2*a*test P z (state a x u w p) + 2*test P z (w p) := by rw [hw, mul_zero, add_zero]
    _ = _ := by
      unfold test
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [state]
      ring

def energy_nonneg_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) (x : Ω → ℝ), 0 ≤ energy P x

theorem energy_nonneg : energy_nonneg_stmt := by
  intro Ω _ P x
  exact sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _)

def dual_cost_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) (z x : Ω → ℝ),
    (∀ i, |z i| ≤ 1) → (test P z x)^2 ≤ energy P x

theorem dual_cost : dual_cost_stmt := by
  intro Ω _ P z x hz
  let t := test P z x
  have h : 2*t*test P z x ≤ energy P x + t^2 := by
    have hu : t^2 = ∑ i, P.wt i * t^2 := by rw [← sum_mul, P.total, one_mul]
    unfold test energy
    rw [hu, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hv : (z i)^2 ≤ 1 := by
      have e := sq_le_sq' (abs_le.mp (hz i)).1 (abs_le.mp (hz i)).2
      simpa only [one_pow] using e
    have h1 := mul_le_mul_of_nonneg_left hv (sq_nonneg t)
    have h2 : 2*t*(z i*x i) ≤ (x i)^2+t^2 := by
      nlinarith only [h1, sq_nonneg (x i-t*z i)]
    linear_combination mul_le_mul_of_nonneg_left h2 (P.nonneg i)
  unfold t at h
  linarith

def weighted_peak_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) {a : ℝ}, 1 < a →
    ∀ (z x : Ω → ℝ) (u w : Path → Ω → ℝ),
    (∀ i, |z i| ≤ 1) → (∀ p, test P z (w p) = 0) →
    ∀ s n, ∃ q : Path, Ended s n q ∧
      (test P z x)^2 ≤ (mass a s n)^2 * energy P (state a x u w q)

theorem weighted_peak : weighted_peak_stmt := by
  intro Ω _ P a ha z x u w hz hw s n
  obtain ⟨q, hq, hv⟩ := stopped_peak ha (fun p => test P z (state a x u w p))
    (cancel P a z x u w hw) [] s n
  refine ⟨q, hq, ?_⟩
  simp only [state, List.append_nil] at hv
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left (dual_cost P z _ hz) (sq_nonneg _))

/--
One deterministic path amplifies an initial correlation in the finite experiment.
It is chosen after averaging the controller and disturbance seeds.
-/
def amplify_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) {a : ℝ}, 1 < a →
    ∀ (z x : Ω → ℝ) (u w : Path → Ω → ℝ),
    (∀ i, |z i| ≤ 1) → (∀ p, test P z (w p) = 0) →
    ∀ s n, ∃ q : Path, q.length ≤ n ∧ changes q ≤ s ∧
      (test P z x)^2 ≤ ((1/(2*a-1))^s+(1/a)^n)^2 * energy P (state a x u w q)

theorem amplify : amplify_stmt := by
  intro Ω _ P a ha z x u w hz hw s n
  obtain ⟨q, hq, hv⟩ := weighted_peak P ha z x u w hz hw s n
  refine ⟨q, hq.1, hq.2.1, hv.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mass_pos ha s n).le (mass_bound ha s n) 2) (energy_nonneg P _)

def fair : Distribution Bool where
  wt _ := 1/2
  nonneg _ := by norm_num
  total := by simp

def coin (i : Bool) : ℝ := if i then 1 else -1

def sign_example_stmt : Prop :=
  ∀ (u : Path → Bool → ℝ) (s : ℕ), ∃ q : Path,
    q.length ≤ 2*s ∧ changes q ≤ s ∧
    (9:ℝ)^s ≤ 4 * energy fair (state 2 (fun _ => 1) u (fun _ => coin) q)

theorem sign_example : sign_example_stmt := by
  intro u s
  have hz : ∀ _ : Bool, |(1:ℝ)| ≤ 1 := by simp
  have hw : ∀ p : Path, test fair (fun _ => 1) ((fun _ : Path => coin) p) = 0 := by
    intro p
    norm_num [test, fair, Fintype.sum_bool, coin]
  obtain ⟨q, h1, h2, h⟩ := amplify fair (show (1:ℝ) < 2 by norm_num)
    (fun _ => 1) (fun _ => 1) u (fun _ => coin) hz hw s (2*s)
  refine ⟨q, h1, h2, ?_⟩
  have h3 : test fair (fun _ => 1) (fun _ => 1) = 1 := by
    norm_num [test, fair, Fintype.sum_bool]
  rw [h3, one_pow, pow_mul] at h
  let e := energy fair (state 2 (fun _ => 1) u (fun _ => coin) q)
  have he : 0 ≤ e := energy_nonneg fair _
  have hp : 0 < (3:ℝ)^s := by positivity
  have h4 : ((1:ℝ)/2)^2 ≤ 1/(2*2-1) := by norm_num
  have ht := pow_le_pow_left₀ (sq_nonneg _) h4 s
  have hh : 1 ≤ ((1:ℝ)/3^s + 1/3^s)^2 * e := by
    have h5 : 1/((2:ℝ)*2-1) = 1/3 := by norm_num
    have h7 : (1/((2:ℝ)*2-1))^s = 1/3^s := by rw [h5, div_pow, one_pow]
    rw [h7] at h ht
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ht) 2) he)
  have h6 : (9:ℝ)^s = (3^s)^2 := by
    calc
      _ = ((3:ℝ)^2)^s := by norm_num
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm (2:ℕ) s]
  rw [h6]
  change ((3:ℝ)^s)^2 ≤ 4 * e
  field_simp at hh
  nlinarith

/-- Stage loss in stationary tracking coordinates, initialized at state one. -/
def tracking (P : Distribution Ω) (k : ℝ) (u w : Path → Ω → ℝ) : Path → ℝ
  | [] => 0
  | false :: p => tracking P k u w p +
    energy P (fun i => u p i + k*state 2 (fun _ => 1) u w p i)
  | true :: p => tracking P k u w p +
    energy P (fun i => u p i - k*state 2 (fun _ => 1) u w p i)

def tracking_nonneg_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) (k : ℝ) (u w : Path → Ω → ℝ)
    (p : Path), 0 ≤ tracking P k u w p

theorem tracking_nonneg : tracking_nonneg_stmt := by
  intro Ω _ P k u w p
  induction p with
  | nil => exact le_rfl
  | cons i p ih =>
    cases i <;> rw [tracking] <;> exact add_nonneg ih (energy_nonneg P _)

def square_step_stmt : Prop :=
  ∀ {k : ℝ}, |2-k| ≤ 1/2 → ∀ x v w : ℝ,
    ((2-k)*x+v+w)^2 ≤ 3/4*x^2+3*v^2+3*w^2

theorem square_step : square_step_stmt := by
  intro k hk x v w
  have h := sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2
  have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  nlinarith only [h1, sq_nonneg ((2-k)*x-v), sq_nonneg ((2-k)*x-w), sq_nonneg (v-w)]

def energy_step_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) {k : ℝ}, |2-k| ≤ 1/2 →
    ∀ (x v w : Ω → ℝ), energy P (fun i => (2-k)*x i+v i+w i) ≤
      3/4*energy P x + 3*energy P v + 3*energy P w

theorem energy_step : energy_step_stmt := by
  intro Ω _ P k hk x v w
  unfold energy
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linear_combination mul_le_mul_of_nonneg_left (square_step hk (x i) (v i) (w i)) (P.nonneg i)

def negative_input_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) (v : Ω → ℝ),
    energy P (fun i => -(v i)) = energy P v

theorem negative_input : negative_input_stmt := by
  intro Ω _ P v
  simp only [energy, neg_sq]

def unit_input_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω), energy P (fun _ => 1) = 1

theorem unit_input : unit_input_stmt := by
  intro Ω _ P
  simpa only [energy, one_pow, mul_one] using P.total

def state_bound_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) {k : ℝ}, |2-k| ≤ 1/2 →
    ∀ (u w : Path → Ω → ℝ), (∀ p, energy P (w p) ≤ 1) → ∀ p,
      energy P (state 2 (fun _ => 1) u w p) ≤ 12 + 3*tracking P k u w p

theorem state_bound : state_bound_stmt := by
  intro Ω _ P k hk u w hw p
  induction p with
  | nil =>
    rw [state, unit_input, tracking]
    norm_num
  | cons i p ih =>
    let x := state 2 (fun _ => 1) u w p
    have hi : energy P x ≤ 12 + 3*tracking P k u w p := ih
    have hp := tracking_nonneg P k u w p
    cases i with
    | false =>
      let v := fun j => u p j + k*x j
      have h : state 2 (fun _ => 1) u w (false::p) =
          fun j => (2-k)*x j+v j+w p j := by
        funext j
        rw [state]
        dsimp [v, x]
        ring
      rw [h, tracking]
      change _ ≤ 12 + 3*(tracking P k u w p + energy P v)
      linarith only [hi, hp, hw p, energy_step P hk x v (w p)]
    | true =>
      let v := fun j => u p j - k*x j
      have h : state 2 (fun _ => 1) u w (true::p) =
          fun j => (2-k)*x j+ -(v j)+w p j := by
        funext j
        rw [state]
        dsimp [v, x]
        ring
      rw [h, tracking]
      change _ ≤ 12 + 3*(tracking P k u w p + energy P v)
      have he := energy_step P hk x (fun j => -(v j)) (w p)
      rw [negative_input P v] at he
      linarith only [hi, hp, hw p, he]

def forced_tracking_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (P : Distribution Ω) {k : ℝ}, |2-k| ≤ 1/2 →
    ∀ (u w : Path → Ω → ℝ), (∀ p, test P (fun _ => 1) (w p) = 0) →
    (∀ p, energy P (w p) ≤ 1) → ∀ s n, ∃ q : Path, Ended s n q ∧
      1 ≤ (mass 2 s n)^2 * (12+3*tracking P k u w q)

theorem forced_tracking : forced_tracking_stmt := by
  intro Ω _ P k hk u w hw hv s n
  obtain ⟨q, hq, he⟩ := weighted_peak P (show (1:ℝ) < 2 by norm_num) (fun _ => 1)
    (fun _ => 1) u w (by simp) hw s n
  have hz : test P (fun _ => 1) (fun _ => 1) = 1 := by
    simpa only [test, mul_one] using P.total
  rw [hz, one_pow] at he
  exact ⟨q, hq, he.trans (mul_le_mul_of_nonneg_left
    (state_bound P hk u w hv q) (sq_nonneg _))⟩

def riccati_control_stmt : Prop :=
  ∀ {P : ℝ}, 0 < P → P^2 = 1+4*P → |2-(2*P/(1+P))| ≤ 1/2 ∧
    ∀ x u : ℝ, x^2+u^2+P*(2*x+u)^2 =
      P*x^2+(1+P)*(u+2*P/(1+P)*x)^2

theorem riccati_control : riccati_control_stmt := by
  intro P hp he
  have h : 4 < P := by nlinarith
  have h1 : 0 < 1+P := by linarith
  constructor
  · rw [abs_le]
    constructor <;> field_simp <;> linarith
  intro x u
  field_simp
  nlinarith only [congrArg (fun t => t*x^2) he, congrArg (fun t => t*P*x^2) he]

/-- At the critical multiplier, s is the intended amplitude and L the probe size. -/
def direction (p : ℝ) := p - (1-p)
def mixture (s L p : ℝ) := (s/L)*p + (1-s/L)*(1/2)

def mixture_valid_stmt : Prop :=
  ∀ {s L p : ℝ}, 0 < L → 0 ≤ s → s ≤ L → 0 ≤ p → p ≤ 1 →
    0 ≤ mixture s L p ∧ mixture s L p ≤ 1

theorem mixture_valid : mixture_valid_stmt := by
  intro s L p hl hs h hp hu
  have h1 := div_nonneg hs hl.le
  have h2 : s/L ≤ 1 := (div_le_one hl).mpr h
  unfold mixture
  constructor <;> nlinarith

def center_stmt : Prop :=
  ∀ {L : ℝ}, 0 < L → ∀ s p σ g : ℝ,
    -g*σ*L*direction (mixture s L p) =
      p*(-s*g*σ) + (1-p)*(s*g*σ)

theorem center : center_stmt := by
  intro L hl s p σ g
  unfold direction mixture
  field_simp
  ring

def virtualMove (r v report : ℝ) := v - (2*r-v)/4*report

def slack_stmt : Prop :=
  ∀ r v report : ℝ, 2*r-virtualMove r v report = (2*r-v)*(1+report/4)

theorem slack : slack_stmt := by
  intro r v report
  unfold virtualMove
  ring

def phase_range_stmt : Prop :=
  ∀ {r v report : ℝ}, 0 < r → r/2 < v → v < 2*r → |report| ≤ 1 →
    r/8 ≤ virtualMove r v report ∧ virtualMove r v report < 2*r

theorem phase_range : phase_range_stmt := by
  intro r v report hr h1 h2 h3
  obtain ⟨hm, hp⟩ := abs_le.mp h3
  unfold virtualMove
  have ha := mul_le_mul_of_nonneg_left hm (sub_pos.mpr h2).le
  have hb := mul_le_mul_of_nonneg_left hp (sub_pos.mpr h2).le
  constructor <;> linarith

def phase (r : ℝ) : List Bool → ℝ
  | [] => r
  | true :: p => virtualMove r (phase r p) 1
  | false :: p => virtualMove r (phase r p) (-1)

def slack_product_stmt : Prop :=
  ∀ (r : ℝ) (p : List Bool), 2*r-phase r p =
    r * ((5:ℝ)/4)^p.count true * ((3:ℝ)/4)^p.count false

theorem slack_product : slack_product_stmt := by
  intro r p
  induction p with
  | nil => simp [phase]; ring
  | cons i p ih =>
    cases i <;> simp [phase, pow_succ] <;>
      rw [slack r (phase r p) _, ih] <;> ring

def phase_count_stmt : Prop :=
  ∀ {r : ℝ}, 0 < r → ∀ p : List Bool, 0 ≤ phase r p →
    (p.count true : ℝ) * Real.log (5/4) ≤
      Real.log 2 - (p.count false : ℝ)*Real.log (3/4)

theorem phase_count : phase_count_stmt := by
  intro r hr p hp
  have h := slack_product r p
  have hl : (((5:ℝ)/4)^p.count true)*(((3:ℝ)/4)^p.count false) ≤ 2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith
  have hx : 0 < ((5:ℝ)/4)^p.count true := by positivity
  have hy : 0 < ((3:ℝ)/4)^p.count false := by positivity
  have hv := Real.log_le_log (mul_pos hx hy) hl
  rw [Real.log_mul hx.ne' hy.ne', Real.log_pow, Real.log_pow] at hv
  linarith

/-- A scalar change of variable for the high-state controller. -/
def transport (K r : ℝ) := r - r^2/(2*(K+r))
def bump (K r : ℝ) := r^2*K/(K+r)^2

def diff_transport_stmt : Prop :=
  ∀ {K r s : ℝ}, 0 < K → 0 ≤ r → 0 ≤ s →
    transport K s - transport K r =
      (s-r)*(1/2+K^2/(2*(K+s)*(K+r)))

theorem diff_transport : diff_transport_stmt := by
  intro K r s hk hr hs
  unfold transport
  field_simp
  ring

def slope_stmt : Prop :=
  ∀ {K r s : ℝ}, 0 < K → 0 ≤ r → r ≤ s →
    (s-r)/2 ≤ transport K s-transport K r ∧
    transport K s-transport K r ≤ s-r

theorem slope : slope_stmt := by
  intro K r s hk hr h
  have hs := hr.trans h
  rw [diff_transport hk hr hs]
  have hu : K^2/(2*(K+s)*(K+r)) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hk.le hs, mul_nonneg hk.le hr, mul_nonneg hr hs]
  have hv : 0 ≤ K^2/(2*(K+s)*(K+r)) := by positivity
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h) hv]
  · linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]

def b_gap_stmt : Prop :=
  ∀ {K r b : ℝ}, 0 < K → 0 ≤ r → 1 < b →
    b*transport K r-transport K (b*r) =
      b*(b-1)*K*r^2/(2*(K+b*r)*(K+r))

theorem b_gap : b_gap_stmt := by
  intro K r b hk hr hb
  have h : 0 < b := by linarith
  unfold transport
  field_simp
  ring

def price_stmt : Prop :=
  ∀ {K r b δ : ℝ}, 0 < K → 0 ≤ r → 1 < b → δ ≤ (b-1)/4 →
    δ*bump K r ≤ b*transport K r-transport K (b*r)

theorem price : price_stmt := by
  intro K r b δ hk hr hb hd
  rw [b_gap hk hr hb]
  have hp : 0 < b := by linarith
  have h : 0 ≤ bump K r := by unfold bump; positivity
  refine (mul_le_mul_of_nonneg_right hd h).trans ?_
  unfold bump
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (b-1)*r^2*K := by
    have : 0 < b-1 := by linarith
    positivity
  have h2 : K+b*r ≤ 2*b*(K+r) := by
    nlinarith [mul_nonneg hp.le hr]
  linarith only [mul_le_mul_of_nonneg_left h2
    (mul_nonneg h1 (show 0 ≤ K+r by positivity))]

def damping (K H δ r : ℝ) := H/4+δ*bump K r

def flip_transport_stmt : Prop :=
  ∀ {K H b r δ : ℝ}, 0 < K → 0 ≤ H → 1 < b → 0 ≤ r →
    0 ≤ δ → δ ≤ (b-1)/4 →
    transport K (b*r+damping K H δ r) ≤ b*transport K r + H/4

theorem flip_transport : flip_transport_stmt := by
  intro K H b r δ hk hh hb hr hd hu
  have hp : 0 < b := by linarith
  have hx : 0 ≤ damping K H δ r := by unfold damping bump; positivity
  have h := (slope hk (mul_nonneg hp.le hr) (le_add_of_nonneg_right hx)).2
  unfold damping at h ⊢
  linarith only [h, price hk hr hb hu]

def bump_upper_stmt : Prop :=
  ∀ {K r : ℝ}, 0 < K → 0 ≤ r → bump K r ≤ r

theorem bump_upper : bump_upper_stmt := by
  intro K r hk hr
  unfold bump
  rw [div_le_iff₀ (by positivity)]
  have h : r*K ≤ (K+r)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h hr]

def bump_lower_stmt : Prop :=
  ∀ {K r z : ℝ}, 0 < K → 0 ≤ z → z ≤ r →
    min (z^2/K) K ≤ 4*bump K r

theorem bump_lower : bump_lower_stmt := by
  intro K r z hk hz h
  have hr := hz.trans h
  unfold bump
  rcases le_total r K with hu | hu
  · refine (min_le_left _ _).trans ?_
    have hx : z*(K+r) ≤ r*(2*K) :=
      mul_le_mul h (by linarith) (by positivity) hr
    have hy := pow_le_pow_left₀ (by positivity) hx 2
    field_simp
    linarith
  · refine (min_le_right _ _).trans ?_
    have hx : K+r ≤ 2*r := by linarith
    have hy := pow_le_pow_left₀ (by positivity) hx 2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hy hk.le]

def decrement (K δ z : ℝ) := δ/8*min (z^2/K) K

def stay_transport_stmt : Prop :=
  ∀ {K H r δ : ℝ}, 0 < K → 0 ≤ H → H ≤ r → 0 ≤ δ → δ ≤ 1/4 →
    transport K (r-damping K H δ r) ≤ transport K r-H/8-decrement K δ (transport K r)

theorem stay_transport : stay_transport_stmt := by
  intro K H r δ hk hh h hd hu
  have hr := hh.trans h
  have hb : 0 ≤ bump K r := by unfold bump; positivity
  have hc : 0 ≤ damping K H δ r := by unfold damping; positivity
  have hm : damping K H δ r ≤ r := by
    unfold damping
    linarith only [h, hr, mul_le_mul hu (bump_upper hk hr) hb (by norm_num)]
  have hs := (slope hk (sub_nonneg.mpr hm) (sub_le_self r hc)).1
  have hz : 0 ≤ transport K r ∧ transport K r ≤ r := by
    have hv := slope hk (le_refl (0:ℝ)) hr
    have h0 : transport K 0 = 0 := by simp [transport]
    rw [h0] at hv
    constructor <;> linarith
  have hl := mul_le_mul_of_nonneg_left (bump_lower hk hz.1 hz.2) hd
  unfold damping at hs ⊢
  unfold decrement
  linarith only [hl, hs]

def charge (K z : ℝ) := K*z+z^3/K

def dissipation_stmt : Prop :=
  ∀ {K y δ : ℝ}, 0 < K → 0 ≤ y → 0 ≤ δ → δ ≤ 1/4 →
    δ/8*y^2 ≤ charge K y-charge K (y-decrement K δ y)

theorem dissipation : dissipation_stmt := by
  intro K y δ hk hy hd hu
  let v := decrement K δ y
  have hp : 0 ≤ min (y^2/K) K := le_min (by positivity) hk.le
  have hv : 0 ≤ v := mul_nonneg (by positivity) hp
  have hx : min (y^2/K) K ≤ y := by
    rcases le_total y K with h | h
    · exact (min_le_left _ _).trans ((div_le_iff₀ hk).mpr (by nlinarith))
    · exact (min_le_right _ _).trans h
  have hm : v ≤ y := by
    exact (mul_le_mul_of_nonneg_right (show δ/8 ≤ 1 by linarith) hp).trans (by simpa using hx)
  have hc : v*y^2 ≤ y^3-(y-v)^3 := by
    have h : 0 ≤ v*(y-v)*(2*y-v) :=
      mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hm)) (by linarith)
    linarith
  calc
    _ ≤ v*K+v*y^2/K := by
      unfold v decrement
      rcases le_total (y^2/K) K with h | h
      · rw [min_eq_left h]
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact le_of_eq (by field_simp)
      · rw [min_eq_right h]
        apply le_add_of_nonneg_of_le (by positivity)
        exact le_of_eq (by field_simp)
    _ ≤ _ := by
      change _ ≤ charge K y-charge K (y-v)
      unfold charge
      have he := div_le_div_of_nonneg_right hc hk.le
      rw [sub_div] at he
      linarith only [he]

/-! ## A noisy row of the bilinear plant

The arguments for a row are the current observed y, sum U and squared
sum V of neighboring coordinates, and target h including its coefficient.
The coupling l is the square of the edge coefficient.
-/

def row (y U V h l d q : ℝ) :=
  q^2+(h-q*y)^2+l*(d*h^2+2*q*h*U+q^2*V)
def den (y V l : ℝ) := 1+y^2+l*V
def best (y U V h l : ℝ) := h*(y-l*U)/den y V l
def residual (y U V l d : ℝ) :=
  1+l*d-(y-l*U)^2/den y V l

def den_pos_stmt : Prop :=
  ∀ {V l : ℝ}, 0 ≤ V → 0 ≤ l → ∀ y, 0 < den y V l

theorem den_pos : den_pos_stmt := by
  intro V l hv hl y
  unfold den
  positivity

def row_square_stmt : Prop :=
  ∀ {V l : ℝ}, 0 ≤ V → 0 ≤ l → ∀ y U h d q,
    row y U V h l d q =
      h^2*residual y U V l d + den y V l*(q-best y U V h l)^2

theorem row_square : row_square_stmt := by
  intro V l hv hl y U h d q
  have hd := den_pos hv hl y
  unfold row residual best
  field_simp
  unfold den
  ring

def row_minimum_stmt : Prop :=
  ∀ {V l : ℝ}, 0 ≤ V → 0 ≤ l → ∀ y U h d q,
    (∀ v, row y U V h l d q ≤ row y U V h l d v) ↔
    q = best y U V h l

theorem row_minimum : row_minimum_stmt := by
  intro V l hv hl y U h d q
  constructor
  · intro hm
    have h1 := hm (best y U V h l)
    rw [row_square hv hl, row_square hv hl, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at h1
    by_contra hne
    have hp := mul_pos (den_pos hv hl y) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · rintro rfl v
    rw [row_square hv hl, row_square hv hl, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (den_pos hv hl y).le (sq_nonneg _))

def linearRow (y U V d : ℝ) :=
  d + 2*y*U/(1+y^2) + y^2*V/(1+y^2)^2
def tailRow (y U V l : ℝ) :=
  ((1+y^2)*U+y*V)^2/((1+y^2)^2*den y V l)

def edge_expansion_stmt : Prop :=
  ∀ {V l : ℝ}, 0 ≤ V → 0 ≤ l → ∀ y U d,
    residual y U V l d = 1/(1+y^2)+l*linearRow y U V d - l^2*tailRow y U V l

theorem edge_expansion : edge_expansion_stmt := by
  intro V l hv hl y U d
  have hd := den_pos hv hl y
  unfold residual linearRow tailRow
  field_simp
  unfold den
  ring

def remainder_bound_stmt : Prop :=
  ∀ {V l : ℝ}, 0 ≤ V → 0 ≤ l → ∀ y U,
    0 ≤ tailRow y U V l ∧ tailRow y U V l ≤ 2*U^2+2*V^2

theorem remainder_bound : remainder_bound_stmt := by
  intro V l hv hl y U
  have hd := den_pos hv hl y
  have h1 : 1 ≤ den y V l := by
    unfold den
    linarith [sq_nonneg y, mul_nonneg hl hv]
  have h2 : y^2 ≤ (1+y^2)^2 := by nlinarith [sq_nonneg (y^2)]
  unfold tailRow
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg V)
  have h4 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (2*U^2+2*V^2)*(1+y^2)^2 by positivity)
  linarith only [h3,h4,sq_nonneg ((1+y^2)*U-y*V)]

/-- One edge per undirected edge, in any fixed ordering of its ends. -/
def cut {I : Type} (G : Finset (I × I)) (z : I → Bool) : ℝ :=
  ∑ e ∈ G, if z e.1 = z e.2 then (0:ℝ) else 1

def coupling {I : Type} (G : Finset (I × I)) (z : I → Bool) (C : ℝ) :=
  ∑ e ∈ G, 4*C*coin (z e.1)*coin (z e.2)

def graph_price_stmt : Prop :=
  ∀ {I : Type} (G : Finset (I × I)) (z : I → Bool) (C : ℝ),
    coupling G z C = G.card*(4*C)-8*C*cut G z

theorem graph_price : graph_price_stmt := by
  intro I G z C
  have hc : ∑ _e ∈ G, (4:ℝ)*C = G.card*(4*C) := by
    rw [sum_const, nsmul_eq_mul]
  unfold coupling cut
  rw [← hc, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  cases h : z e.1 <;> cases g : z e.2 <;> norm_num [coin] <;> ring

def gap_absorption_stmt : Prop :=
  ∀ {I : Type} [Fintype I] {c : ℝ}, 0 < c → ∀ (L : ℝ) (v : I → ℝ),
    L*(∑ i, v i) ≤ c*(∑ i, (v i)^2) + (Fintype.card I:ℝ)*(L^2/(4*c))

theorem gap_absorption : gap_absorption_stmt := by
  intro I _ c hc L v
  have he : ∑ _i : I, L^2/(4*c) = (Fintype.card I:ℝ)*(L^2/(4*c)) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [← he, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*c*v i-L)]

/-- Combine a box estimate, interaction variation and a signed comparison point. -/
def graph_rounding_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (G : Finset (I × I)) (z z' : I → Bool)
    (v : I → ℝ) {c C F F' b b' L l E A : ℝ}, 0 < c → 0 ≤ l →
    b + c*(∑ i, (v i)^2) + l*b' - E ≤ F →
    A + coupling G z C - b' ≤ L*(∑ i, v i) →
    F' ≤ b + l*(A + coupling G z' C) →
    8*l*C*(cut G z'-cut G z) ≤
      F-F'+E+(Fintype.card I:ℝ)*((l*L)^2/(4*c))

theorem graph_rounding : graph_rounding_stmt := by
  intro I _ G z z' v c C F F' b b' L l E A hc hl h1 h2 h3
  rw [graph_price] at h2 h3
  have h := gap_absorption hc (l*L) v
  linarith only [h1, h3, h, mul_le_mul_of_nonneg_left h2 hl]

def cut_extraction_stmt : Prop :=
  ∀ {I : Type} (G : Finset (I × I)) (z : I → Bool) (p : ℕ → I → Bool)
    (gap : ℕ → ℝ) {a r e : ℝ} {n : ℕ}, 0 < a →
    (∀ i < n, a*(cut G z-cut G (p i)) ≤ gap i+e) →
    (∑ i ∈ range n, gap i) < n*(a*r-e) →
    ∃ i < n, cut G z-r < cut G (p i)

theorem cut_extraction : cut_extraction_stmt := by
  intro I G z p gap a r e n ha h hg
  by_contra! hc
  have h1 : (∑ _i ∈ range n, (a*r-e)) ≤ ∑ i ∈ range n, gap i := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    linarith only [h i hi', mul_le_mul_of_nonneg_left (hc i hi') ha.le]
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  exact hg.not_ge h1

end

end HiddenModes

-- Public statement comparisons and dependency reports.
example : HiddenModes.join_changes_stmt := HiddenModes.join_changes
#print axioms HiddenModes.join_changes
example : HiddenModes.mass_pos_stmt := HiddenModes.mass_pos
#print axioms HiddenModes.mass_pos
example : HiddenModes.majorant_step_stmt := HiddenModes.majorant_step
#print axioms HiddenModes.majorant_step
example : HiddenModes.mass_bound_stmt := HiddenModes.mass_bound
#print axioms HiddenModes.mass_bound
example : HiddenModes.stay_end_stmt := HiddenModes.stay_end
#print axioms HiddenModes.stay_end
example : HiddenModes.flip_end_stmt := HiddenModes.flip_end
#print axioms HiddenModes.flip_end
example : HiddenModes.fork_bound_stmt := HiddenModes.fork_bound
#print axioms HiddenModes.fork_bound
example : HiddenModes.stopped_peak_stmt := HiddenModes.stopped_peak
#print axioms HiddenModes.stopped_peak
example : HiddenModes.profile_root_stmt := HiddenModes.profile_root
#print axioms HiddenModes.profile_root
example : HiddenModes.profile_leaf_stmt := HiddenModes.profile_leaf
#print axioms HiddenModes.profile_leaf
example : HiddenModes.profile_fork_stmt := HiddenModes.profile_fork
#print axioms HiddenModes.profile_fork
example : HiddenModes.realizable_stmt := HiddenModes.realizable
#print axioms HiddenModes.realizable
example : HiddenModes.cancel_stmt := HiddenModes.cancel
#print axioms HiddenModes.cancel
example : HiddenModes.energy_nonneg_stmt := HiddenModes.energy_nonneg
#print axioms HiddenModes.energy_nonneg
example : HiddenModes.dual_cost_stmt := HiddenModes.dual_cost
#print axioms HiddenModes.dual_cost
example : HiddenModes.weighted_peak_stmt := HiddenModes.weighted_peak
#print axioms HiddenModes.weighted_peak
example : HiddenModes.amplify_stmt := HiddenModes.amplify
#print axioms HiddenModes.amplify
example : HiddenModes.sign_example_stmt := HiddenModes.sign_example
#print axioms HiddenModes.sign_example
example : HiddenModes.tracking_nonneg_stmt := HiddenModes.tracking_nonneg
#print axioms HiddenModes.tracking_nonneg
example : HiddenModes.square_step_stmt := HiddenModes.square_step
#print axioms HiddenModes.square_step
example : HiddenModes.energy_step_stmt := HiddenModes.energy_step
#print axioms HiddenModes.energy_step
example : HiddenModes.negative_input_stmt := HiddenModes.negative_input
#print axioms HiddenModes.negative_input
example : HiddenModes.unit_input_stmt := HiddenModes.unit_input
#print axioms HiddenModes.unit_input
example : HiddenModes.state_bound_stmt := HiddenModes.state_bound
#print axioms HiddenModes.state_bound
example : HiddenModes.forced_tracking_stmt := HiddenModes.forced_tracking
#print axioms HiddenModes.forced_tracking
example : HiddenModes.riccati_control_stmt := HiddenModes.riccati_control
#print axioms HiddenModes.riccati_control
example : HiddenModes.mixture_valid_stmt := HiddenModes.mixture_valid
#print axioms HiddenModes.mixture_valid
example : HiddenModes.center_stmt := HiddenModes.center
#print axioms HiddenModes.center
example : HiddenModes.slack_stmt := HiddenModes.slack
#print axioms HiddenModes.slack
example : HiddenModes.phase_range_stmt := HiddenModes.phase_range
#print axioms HiddenModes.phase_range
example : HiddenModes.slack_product_stmt := HiddenModes.slack_product
#print axioms HiddenModes.slack_product
example : HiddenModes.phase_count_stmt := HiddenModes.phase_count
#print axioms HiddenModes.phase_count
example : HiddenModes.diff_transport_stmt := HiddenModes.diff_transport
#print axioms HiddenModes.diff_transport
example : HiddenModes.slope_stmt := HiddenModes.slope
#print axioms HiddenModes.slope
example : HiddenModes.b_gap_stmt := HiddenModes.b_gap
#print axioms HiddenModes.b_gap
example : HiddenModes.price_stmt := HiddenModes.price
#print axioms HiddenModes.price
example : HiddenModes.flip_transport_stmt := HiddenModes.flip_transport
#print axioms HiddenModes.flip_transport
example : HiddenModes.bump_upper_stmt := HiddenModes.bump_upper
#print axioms HiddenModes.bump_upper
example : HiddenModes.bump_lower_stmt := HiddenModes.bump_lower
#print axioms HiddenModes.bump_lower
example : HiddenModes.stay_transport_stmt := HiddenModes.stay_transport
#print axioms HiddenModes.stay_transport
example : HiddenModes.dissipation_stmt := HiddenModes.dissipation
#print axioms HiddenModes.dissipation
example : HiddenModes.den_pos_stmt := HiddenModes.den_pos
#print axioms HiddenModes.den_pos
example : HiddenModes.row_square_stmt := HiddenModes.row_square
#print axioms HiddenModes.row_square
example : HiddenModes.row_minimum_stmt := HiddenModes.row_minimum
#print axioms HiddenModes.row_minimum
example : HiddenModes.edge_expansion_stmt := HiddenModes.edge_expansion
#print axioms HiddenModes.edge_expansion
example : HiddenModes.remainder_bound_stmt := HiddenModes.remainder_bound
#print axioms HiddenModes.remainder_bound
example : HiddenModes.graph_price_stmt := HiddenModes.graph_price
#print axioms HiddenModes.graph_price
example : HiddenModes.gap_absorption_stmt := HiddenModes.gap_absorption
#print axioms HiddenModes.gap_absorption
example : HiddenModes.graph_rounding_stmt := HiddenModes.graph_rounding
#print axioms HiddenModes.graph_rounding
example : HiddenModes.cut_extraction_stmt := HiddenModes.cut_extraction
#print axioms HiddenModes.cut_extraction

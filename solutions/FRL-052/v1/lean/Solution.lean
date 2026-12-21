import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

variable {S A : Type} [Fintype S] [Fintype A] {H N d : ℕ} {B : ℝ}

-- Stage h starts at zero. Stage H is terminal. A cap B can be any
-- common upper bound on the optimal value from every state and stage.
structure Game (S A : Type) [Fintype S] where
  r : ℕ → S × A → ℝ
  p : ℕ → S × A → S → ℝ
  reward : ∀ h z, 0 ≤ r h z
  pos : ∀ h z t, 0 ≤ p h z t
  prob : ∀ h z, ∑ t, p h z t = 1

def avg (g : Game S A) (h : ℕ) (z : S × A) (v : S → ℝ) : ℝ :=
  ∑ t, g.p h z t * v t

def backup (g : Game S A) (h : ℕ) (z : S × A) (v : S → ℝ) : ℝ :=
  g.r h z + avg g h z v

structure Opt (g : Game S A) (H : ℕ) (B : ℝ) where
  v : ℕ → S → ℝ
  best : ℕ → S → A
  zero : ∀ x, v H x = 0
  bounds : ∀ h, h ≤ H → ∀ x, 0 ≤ v h x ∧ v h x ≤ B
  upper : ∀ h, h < H → ∀ z, backup g h z (v (h+1)) ≤ v h z.1
  tight : ∀ h, h < H → ∀ x, backup g h (x, best h x) (v (h+1)) = v h x

-- The behavior policy need not be optimal. Only the population flow
-- of states is used. The action at the terminal stage is immaterial.
structure LogLaw (g : Game S A) (H : ℕ) where
  mass : ℕ → S × A → ℝ
  pos : ∀ h z, 0 ≤ mass h z
  prob : ∀ h, ∑ z, mass h z = 1
  flow : ∀ h, h < H → ∀ f : S → ℝ,
    ∑ z : S × A, mass (h+1) z * f z.1 = ∑ z, mass h z * avg g h z f

def condVar (g : Game S A) (h : ℕ) (z : S × A) (v : S → ℝ) : ℝ :=
  avg g h z (fun t => (v t - avg g h z v)^2)

def variance {g : Game S A} (o : Opt g H B) (l : LogLaw g H) (h : ℕ) : ℝ :=
  ∑ z, l.mass h z * condVar g h z (o.v (h+1))

-- An unweighted least squares prediction is a signed combination
-- of the responses. No positivity of these coefficients is assumed.
structure Sample (S A : Type) (N : ℕ) where
  z : ℕ → Fin N → S × A
  y : ℕ → Fin N → S
  w : ℕ → S × A → Fin N → ℝ

def estimate (g : Game S A) (D : Sample S A N) (h : ℕ) (z : S × A) (v : S → ℝ) : ℝ :=
  ∑ i, D.w h z i * (g.r h (D.z h i) + v (D.y h i))

def noise (g : Game S A) (D : Sample S A N) (h : ℕ) (z : S × A) (v : S → ℝ) : ℝ :=
  ∑ i, D.w h z i * (v (D.y h i) - avg g h (D.z h i) v)

def exact (g : Game S A) (D : Sample S A N) (H : ℕ) : Prop :=
  ∀ h, h < H → ∀ z v,
    ∑ i, D.w h z i * backup g h (D.z h i) v = backup g h z v

def spans (g : Game S A) (φ : S × A → Fin d → ℝ) (H : ℕ) : Prop :=
  ∀ h, h < H → ∀ v, ∃ θ : Fin d → ℝ, ∀ z,
    backup g h z v = ∑ j, φ z j * θ j

def reproduces (D : Sample S A N) (φ : S × A → Fin d → ℝ) (H : ℕ) : Prop :=
  ∀ h, h < H → ∀ z j, ∑ i, D.w h z i * φ (D.z h i) j = φ z j

def clip (B u : ℝ) : ℝ := max 0 (min B u)

-- u is the fitted value. J is the true return of the chosen policy.
structure Fit (g : Game S A) (D : Sample S A N) (H : ℕ) (B : ℝ) where
  u : ℕ → S → ℝ
  J : ℕ → S → ℝ
  pick : ℕ → S → A
  endFit : ∀ x, u H x = 0
  endTrue : ∀ x, J H x = 0
  greedy : ∀ h, h < H → ∀ x a,
    estimate g D h (x, a) (u (h+1)) ≤ estimate g D h (x, pick h x) (u (h+1))
  step : ∀ h, h < H → ∀ x,
    u h x = clip B (estimate g D h (x, pick h x) (u (h+1)))
  value : ∀ h, h < H → ∀ x, J h x = backup g h (x, pick h x) (J (h+1))

def closeTo (v w : S → ℝ) (r : ℝ) : Prop := ∀ x, |v x - w x| ≤ r

-- a and b bound the reference noise. eta controls the continuation
-- differences on a finite test set. W bounds the sum of absolute weights.
structure Bounds (H : ℕ) where
  a : ℝ
  b : ℝ
  eta : ℝ
  eps : ℝ
  W : ℝ
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  eta0 : 0 ≤ eta
  eps0 : 0 ≤ eps
  W0 : 0 ≤ W
  small : 2 * H * eta ≤ 1

def slack (c : Bounds H) : ℝ := c.b + (c.eta + 2 * c.W) * c.eps

structure Tests {g : Game S A} {D : Sample S A N} (o : Opt g H B)
    (l : LogLaw g H) (f : Fit g D H B) (c : Bounds H) (F : Finset (S → ℝ)) : Prop where
  weights : ∀ h, h < H → ∀ z, ∑ i, |D.w h z i| ≤ c.W
  cover : ∀ h, h < H → ∃ v ∈ F, closeTo (f.u (h+1)) v c.eps
  fixed : ∀ h, h < H → ∀ z,
    |noise g D h z (o.v (h+1))| ≤ c.a * Real.sqrt (variance o l h) + c.b
  centered : ∀ h, h < H → ∀ z v, v ∈ F → ∀ R : ℝ, 0 ≤ R →
    closeTo v (o.v (h+1)) R →
    |noise g D h z v - noise g D h z (o.v (h+1))| ≤ c.eta * R

def varianceBudget : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] {H : ℕ} {B : ℝ} {g : Game S A}
    (o : Opt g H B) (l : LogLaw g H), ∑ h ∈ range H, variance o l h ≤ B^2

def linearReproduction : Prop :=
  ∀ {S A : Type} [Fintype S] {H N d : ℕ} {g : Game S A}
    {D : Sample S A N} {φ : S × A → Fin d → ℝ},
    spans g φ H → reproduces D φ H → exact g D H

def adaptiveError : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] {H N : ℕ} {B : ℝ} {g : Game S A}
    {D : Sample S A N} {o : Opt g H B} {l : LogLaw g H} {f : Fit g D H B}
    {c : Bounds H} {F : Finset (S → ℝ)}, exact g D H → Tests o l f c F →
    ∀ h, h < H → ∀ E : ℝ, 0 ≤ E → closeTo (f.u (h+1)) (o.v (h+1)) E → ∀ z,
      |estimate g D h z (f.u (h+1)) - backup g h z (f.u (h+1))| ≤
        c.a * Real.sqrt (variance o l h) + slack c + c.eta * E

def controlBound : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] {H N : ℕ} {B : ℝ} {g : Game S A}
    {D : Sample S A N} {o : Opt g H B} {l : LogLaw g H} {f : Fit g D H B}
    {c : Bounds H} {F : Finset (S → ℝ)}, exact g D H → Tests o l f c F →
    ∀ x, o.v 0 x - f.J 0 x ≤
      4 * (c.a * (∑ h ∈ range H, Real.sqrt (variance o l h)) + H * slack c)

-- Substitute m = d/cov, t = sqrt(logarithm/N). The polynomial sample
-- threshold in the manuscript ensures the bounds on a, eta and slack.
def cubicBound : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] {H N d : ℕ} {B : ℝ} {g : Game S A}
    {D : Sample S A N} {o : Opt g H B} {l : LogLaw g H} {f : Fit g D H B}
    {c : Bounds H} {F : Finset (S → ℝ)} {φ : S × A → Fin d → ℝ},
    spans g φ H → reproduces D φ H → Tests o l f c F → 0 ≤ B →
    ∀ m t : ℝ, 0 ≤ m → 0 ≤ t → c.a ≤ 3*m*t →
      H * slack c ≤ m * B * Real.sqrt H * t →
      ∀ x, o.v 0 x - f.J 0 x ≤ 16*m*B*Real.sqrt H*t

end
end FrontierRL.Offline
set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Matrix (d : ℕ) := Fin d → Fin d → ℝ
variable {S A : Type} [Fintype S] {d N H : ℕ} {B : ℝ} {g : Game S A}

def unit (u : Vec d) : Prop := ∑ j, (u j)^2 ≤ 1

def dot (u v : Vec d) : ℝ := ∑ j, u j * v j

-- L is the inverse empirical covariance matrix, used as a row operator.
def row (L : Matrix d) (u : Vec d) : Vec d := fun j => ∑ k, u k * L k j

def weight (D : Sample S A N) (φ : S × A → Vec d) (L : ℕ → Matrix d)
    (h : ℕ) (u : Vec d) (i : Fin N) : ℝ :=
  dot (row (L h) u) (φ (D.z h i)) / N

structure Regular (D : Sample S A N) (φ : S × A → Vec d) (L : ℕ → Matrix d)
    (H : ℕ) (m : ℝ) : Prop where
  bounded : ∀ z, unit (φ z)
  fit : ∀ h, h < H → ∀ z i, D.w h z i = weight D φ L h (φ z) i
  inverse : ∀ h, h < H → ∀ u j,
    ∑ i, weight D φ L h u i * φ (D.z h i) j = u j
  small : ∀ h, h < H → ∀ u, unit u → ∑ j, (row (L h) u j)^2 ≤ (2*m)^2

-- The feature representation may use signed coefficients.
def linearModel (g : Game S A) (φ : S × A → Vec d) (H : ℕ) : Prop :=
  ∀ h, h < H → ∃ (r : Vec d) (p : S → Vec d),
    (∀ z, g.r h z = dot (φ z) r) ∧ (∀ z y, g.p h z y = dot (φ z) (p y))

def moment (g : Game S A) (D : Sample S A N) (φ : S × A → Vec d) (h : ℕ)
    (v : S → ℝ) : Vec d :=
  fun j => (∑ i, φ (D.z h i) j * (v (D.y h i) - avg g h (D.z h i) v)) / N

def project (g : Game S A) (D : Sample S A N) (φ : S × A → Vec d)
    (L : ℕ → Matrix d) (h : ℕ) (u : Vec d) (v : S → ℝ) : ℝ :=
  ∑ i, weight D φ L h u i * (v (D.y h i) - avg g h (D.z h i) v)

-- U only needs to see half the maximum absolute value of each linear form.
def norming (U : Finset (Vec d)) : Prop :=
  (∀ q ∈ U, unit q) ∧ ∀ v u, unit u → ∃ q ∈ U, |dot u v| ≤ 2 * |dot q v|

def leverageBound : Prop :=
  ∀ {S A : Type} {d N H : ℕ} {φ : S × A → Vec d} {D : Sample S A N}
    {L : ℕ → Matrix d} {m : ℝ}, 0 < N → 0 ≤ m → Regular D φ L H m →
    ∀ h, h < H → ∀ u, unit u → ∑ i, (weight D φ L h u i)^2 ≤ 2*m / N

variable [Fintype A]

def coordinateVar (o : Opt g H B) (l : LogLaw g H) (φ : S × A → Vec d) (h : ℕ)
    (j : Fin d) : ℝ :=
  ∑ z, l.mass h z * condVar g h z (o.v (h+1)) * (φ z j)^2

def bernsteinTest (o : Opt g H B) (l : LogLaw g H) (D : Sample S A N)
    (φ : S × A → Vec d) (t : ℝ) : Prop :=
  ∀ h, h < H → ∀ j, |moment g D φ h (o.v (h+1)) j| ≤
    (3/2 : ℝ) * Real.sqrt (coordinateVar o l φ h j) * t + B * t^2

def referenceBound : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] {d N H : ℕ} {g : Game S A} {B m t : ℝ}
    {φ : S × A → Vec d} {D : Sample S A N} {L : ℕ → Matrix d}
    {o : Opt g H B} {l : LogLaw g H},
    0 ≤ m → 0 ≤ t → 0 ≤ B → Regular D φ L H m → bernsteinTest o l D φ t →
    ∀ h, h < H → ∀ z, |noise g D h z (o.v (h+1))| ≤
      3*m*t*Real.sqrt (variance o l h) + 2*m*Real.sqrt d*B*t^2

-- This last target assumes only coordinate tests at the true continuation
-- and scalar tests at finitely many direction and value pairs.
def scalarBound : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] {d N H : ℕ} {g : Game S A} {B m t : ℝ}
    {φ : S × A → Vec d} {D : Sample S A N} {L : ℕ → Matrix d}
    {o : Opt g H B} {l : LogLaw g H} {f : Fit g D H B}
    {F : Finset (S → ℝ)} {U : Finset (Vec d)},
    0 < H → 0 < N → 0 < d → 1 ≤ m → 0 ≤ t → 0 ≤ B →
    1 / (N : ℝ) ≤ t^2 → 32*H*Real.sqrt d*Real.sqrt m*t ≤ 1 →
    linearModel g φ H → Regular D φ L H m → norming U →
    bernsteinTest o l D φ t →
    (∀ h, h < H → ∃ v ∈ F, closeTo (f.u (h+1)) v (B / N)) →
    (∀ h, h < H → ∀ q ∈ U, ∀ v ∈ F, ∀ R : ℝ, 0 ≤ R →
      closeTo v (o.v (h+1)) R →
      |project g D φ L h q v - project g D φ L h q (o.v (h+1))| ≤
        5 * Real.sqrt d * Real.sqrt m * t * R) →
    ∀ x, o.v 0 x - f.J 0 x ≤ 16*m*B*Real.sqrt H*t

end
end FrontierRL.Offline
set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

variable {S A : Type} [Fintype S] {H : ℕ} {B : ℝ} {g : Game S A}

-- Center the next optimal value before comparing it with the cap.
theorem secondMoment (g : Game S A) (h : ℕ) (z : S × A) (v : S → ℝ) (b : ℝ) :
    avg g h z (fun t => (b - v t)^2) = condVar g h z v + (b - avg g h z v)^2 := by
  let m := avg g h z v
  have center : ∑ t, g.p h z t * (v t - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, g.prob, one_mul, m, avg, sub_self]
  have shift : ∑ t, g.p h z t * (b - m)^2 = (b - m)^2 := by
    rw [← sum_mul, g.prob, one_mul]
  calc
    _ = (∑ t, g.p h z t * (v t - m)^2) + (∑ t, g.p h z t * (b - m)^2) -
        2 * (b - m) * (∑ t, g.p h z t * (v t - m)) := by
      rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by ring
    _ = _ := by rw [shift, center, mul_zero, sub_zero]; rfl

theorem stageBound (o : Opt g H B) (h : ℕ) (hh : h < H) (z : S × A) :
    condVar g h z (o.v (h+1)) ≤
      avg g h z (fun t => (B - o.v (h+1) t)^2) - (B - o.v h z.1)^2 := by
  rw [secondMoment]
  have h1 := (o.bounds h hh.le z.1).2
  have h2 := o.upper h hh z
  unfold backup at h2
  have h3 := g.reward h z
  have h4 : B - o.v h z.1 ≤ B - avg g h z (o.v (h+1)) := by linarith
  have h5 := pow_le_pow_left₀ (sub_nonneg.mpr h1) h4 2
  linarith

variable [Fintype A]

def potential (o : Opt g H B) (l : LogLaw g H) (h : ℕ) : ℝ :=
  ∑ z : S × A, l.mass h z * (B - o.v h z.1)^2

theorem potentialStep (o : Opt g H B) (l : LogLaw g H) (h : ℕ) (hh : h < H) :
    variance o l h ≤ potential o l (h+1) - potential o l h := by
  unfold potential
  rw [l.flow h hh (fun t => (B - o.v (h+1) t)^2), ← sum_sub_distrib]
  apply sum_le_sum
  intro z _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (stageBound o h hh z) (l.pos h z)

theorem checkedVariance : varianceBudget := by
  intro S A _ _ H B g o l
  have first : 0 ≤ potential o l 0 := by
    exact sum_nonneg fun z _ => mul_nonneg (l.pos 0 z) (sq_nonneg _)
  have last : potential o l H = B^2 := by
    unfold potential
    simp only [o.zero, sub_zero, ← sum_mul, l.prob, one_mul]
  calc
    _ ≤ ∑ h ∈ range H, (potential o l (h+1) - potential o l h) :=
      sum_le_sum fun h hh => potentialStep o l h (mem_range.mp hh)
    _ ≤ _ := by rw [sum_range_sub, last]; exact sub_le_self _ first

theorem sqrtBudget (o : Opt g H B) (l : LogLaw g H) (hb : 0 ≤ B) :
    ∑ h ∈ range H, Real.sqrt (variance o l h) ≤ Real.sqrt H * B := by
  have hvar : ∀ h, 0 ≤ variance o l h := by
    intro h
    apply sum_nonneg
    intro z _
    exact mul_nonneg (l.pos h z)
      (sum_nonneg fun t _ => mul_nonneg (g.pos h z t) (sq_nonneg _))
  have bound := Real.sum_sqrt_mul_sqrt_le (range H) (fun _ => zero_le_one) hvar
  simp only [Real.sqrt_one, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨hb, checkedVariance o l⟩) (Real.sqrt_nonneg _))

end
end FrontierRL.Offline
set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

variable {S A : Type} [Fintype S] {H N : ℕ} {B : ℝ}
  {g : Game S A} {D : Sample S A N}

theorem checkedLinear : linearReproduction := by
  intro S A _ H N d g D φ lin rep h hh z v
  obtain ⟨θ, identity⟩ := lin h hh v
  simp_rw [identity, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [← mul_assoc, ← sum_mul, rep h hh]

theorem residual (hD : exact g D H) (h : ℕ) (hh : h < H) (z : S × A) (v : S → ℝ) :
    estimate g D h z v - backup g h z v = noise g D h z v := by
  unfold estimate noise
  rw [← hD h hh z v, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold backup
  ring

theorem meanClose (g : Game S A) (h : ℕ) (z : S × A) {u v : S → ℝ} {e : ℝ}
    (near : closeTo u v e) : |avg g h z u - avg g h z v| ≤ e := by
  unfold avg
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t, g.p h z t * e := by
      apply sum_le_sum
      intro t _
      rw [← mul_sub, abs_mul, abs_of_nonneg (g.pos h z t)]
      exact mul_le_mul_of_nonneg_left (near t) (g.pos h z t)
    _ = e := by rw [← sum_mul, g.prob, one_mul]

theorem noiseClose (g : Game S A) (h : ℕ) (z : S × A) {u v : S → ℝ} {e W : ℝ}
    (he : 0 ≤ e) (hw : ∑ i, |D.w h z i| ≤ W) (near : closeTo u v e) :
    |noise g D h z u - noise g D h z v| ≤ 2 * W * e := by
  unfold noise
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |D.w h z i| * (2 * e) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have h1 := abs_le.mp (near (D.y h i))
      have h2 := abs_le.mp (meanClose g h (D.z h i) near)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ 2 * W * e := by
      rw [← sum_mul]
      calc
        _ ≤ W * (2 * e) := mul_le_mul_of_nonneg_right hw (by positivity)
        _ = 2 * W * e := by ring

-- At the random continuation, invoke only inequalities already valid
-- simultaneously on the deterministic finite net.
theorem checkedAdaptive : adaptiveError := by
  intro S A _ _ H N B g D o l f c F hD test h hh E hE near z
  obtain ⟨v, hv, approx⟩ := test.cover h hh
  have near' : closeTo v (o.v (h+1)) (E + c.eps) := by
    intro x
    have h1 := abs_le.mp (near x)
    have h2 := abs_le.mp (approx x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have main := abs_le.mp (test.fixed h hh z)
  have diff := abs_le.mp (test.centered h hh z v hv _ (add_nonneg hE c.eps0) near')
  have net := abs_le.mp (noiseClose g h z c.eps0 (test.weights h hh z) approx)
  rw [residual hD h hh]
  unfold slack
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end FrontierRL.Offline
set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

variable {S A : Type} [Fintype S] {H N : ℕ} {B : ℝ}
  {g : Game S A} {D : Sample S A N}

theorem clipBound {x y e B : ℝ} (lo : 0 ≤ y) (hi : y ≤ B) (d : |x - y| ≤ e) :
    |clip B x - y| ≤ e := by
  have he := (abs_nonneg _).trans d
  obtain ⟨left, right⟩ := abs_le.mp d
  unfold clip
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    exact le_max_of_le_right (le_min (by linarith) (by linarith))
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

theorem trueBounds (o : Opt g H B) (f : Fit g D H B) {h : ℕ} (hh : h ≤ H) (x : S) :
    0 ≤ f.J h x ∧ f.J h x ≤ o.v h x := by
  induction hh using Nat.decreasingInduction generalizing x with
  | self => simp [f.endTrue, o.zero]
  | of_succ h hh ih =>
    rw [f.value h hh]
    constructor
    · exact add_nonneg (g.reward _ _) (sum_nonneg fun t _ =>
        mul_nonneg (g.pos _ _ _) (ih t).1)
    · refine le_trans ?_ (o.upper h hh (x, f.pick h x))
      exact add_le_add le_rfl (sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (ih t).2 (g.pos _ _ _))

theorem fitStep (o : Opt g H B) (f : Fit g D H B) (h : ℕ) (hh : h < H)
    {r e : ℝ} (near : closeTo (f.u (h+1)) (o.v (h+1)) e)
    (actual : closeTo (f.u (h+1)) (f.J (h+1)) e)
    (err : ∀ z, |estimate g D h z (f.u (h+1)) - backup g h z (f.u (h+1))| ≤ r) :
    closeTo (f.u h) (o.v h) (r+e) ∧ closeTo (f.u h) (f.J h) (r+e) := by
  have step : ∀ v, closeTo (f.u (h+1)) v e → ∀ z,
      |estimate g D h z (f.u (h+1)) - backup g h z v| ≤ r+e := by
    intro v hv z
    have first := abs_le.mp (err z)
    have second := abs_le.mp (meanClose g h z hv)
    unfold backup at first ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · intro x
    rw [f.step h hh]
    apply clipBound (o.bounds h hh.le x).1 (o.bounds h hh.le x).2
    have high := (abs_le.mp (step _ near (x, f.pick h x))).2
    have low := (abs_le.mp (step _ near (x, o.best h x))).1
    rw [o.tight h hh] at low
    have top : backup g h (x, f.pick h x) (o.v (h+1)) ≤ o.v h x :=
      o.upper h hh (x, f.pick h x)
    have chosen := f.greedy h hh x (o.best h x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x
    obtain ⟨lo, hi⟩ := trueBounds o f hh.le x
    rw [f.step h hh]
    apply clipBound lo (hi.trans (o.bounds h hh.le x).2)
    rw [f.value h hh]
    exact step _ actual _

-- For a collection of one-step bounds β, the suffix starting at h
-- costs its full sum minus the prefix preceding h.
def tail (H : ℕ) (β : ℕ → ℝ) (h : ℕ) : ℝ :=
  (∑ i ∈ range H, β i) - (∑ i ∈ range h, β i)

theorem bySuffix (o : Opt g H B) (f : Fit g D H B) (β : ℕ → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (E : ℝ) (sumβ : ∑ i ∈ range H, β i ≤ E)
    (step : ∀ h, h < H → closeTo (f.u (h+1)) (o.v (h+1)) E → ∀ z,
      |estimate g D h z (f.u (h+1)) - backup g h z (f.u (h+1))| ≤ β h)
    {h : ℕ} (hh : h ≤ H) :
    closeTo (f.u h) (o.v h) (tail H β h) ∧ closeTo (f.u h) (f.J h) (tail H β h) := by
  induction hh using Nat.decreasingInduction with
  | self => simp [closeTo, tail, f.endFit, f.endTrue, o.zero]
  | of_succ h hh ih =>
    have ready : closeTo (f.u (h+1)) (o.v (h+1)) E := by
      intro x
      exact (ih.1 x).trans ((sub_le_self _ (sum_nonneg fun i _ => hβ i)).trans sumβ)
    have unfoldTail : tail H β h = β h + tail H β (h+1) := by
      unfold tail
      rw [sum_range_succ]
      ring
    rw [unfoldTail]
    exact fitStep o f h hh ih.1 ih.2 (step h hh ready)

end
end FrontierRL.Offline
set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

theorem checkedControl : controlBound := by
  intro S A _ _ H N B g D o l f c F hD test x
  let s := c.a * (∑ h ∈ range H, Real.sqrt (variance o l h)) + H * slack c
  have rem : 0 ≤ slack c := by
    unfold slack
    exact add_nonneg c.b0 (mul_nonneg
      (add_nonneg c.eta0 (mul_nonneg (by norm_num) c.W0)) c.eps0)
  have nonneg : 0 ≤ s := add_nonneg
    (mul_nonneg c.a0 (sum_nonneg fun _ _ => Real.sqrt_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) rem)
  have two : 0 ≤ 2 * s := by positivity
  let β := fun h => c.a * Real.sqrt (variance o l h) + slack c + c.eta * (2*s)
  have hβ : ∀ h, 0 ≤ β h := fun _ =>
    add_nonneg (add_nonneg (mul_nonneg c.a0 (Real.sqrt_nonneg _)) rem) (mul_nonneg c.eta0 two)
  have total : ∑ i ∈ range H, β i ≤ 2 * s := by
    simp only [β, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    change s + H * (c.eta * (2*s)) ≤ 2*s
    linarith only [mul_le_mul_of_nonneg_right c.small nonneg]
  have both := bySuffix o f β hβ (2*s) total
    (fun h hh near => checkedAdaptive hD test h hh _ two near) (Nat.zero_le H)
  have small : tail H β 0 ≤ 2*s := by simpa [tail] using total
  change o.v 0 x - f.J 0 x ≤ 4 * s
  linarith only [small, (abs_le.mp (both.1 x)).1, (abs_le.mp (both.2 x)).2]

theorem checkedCubic : cubicBound := by
  intro S A _ _ H N d B g D o l f c F φ lin rep test hb m t _ _ ha hr x
  have gain := mul_le_mul_of_nonneg_left (sqrtBudget o l hb) c.a0
  have coef := mul_le_mul_of_nonneg_right ha (mul_nonneg (Real.sqrt_nonneg (H : ℝ)) hb)
  have total := checkedControl (checkedLinear lin rep) test x
  linarith only [total, gain, coef, hr]

end
end FrontierRL.Offline
set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

variable {S A : Type} {d N H : ℕ} {B m t : ℝ}
  {φ : S × A → Vec d} {D : Sample S A N} {L : ℕ → Matrix d}

theorem dotBound {u v : Vec d} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∑ j, (u j)^2 ≤ a^2) (hv : ∑ j, (v j)^2 ≤ b^2) :
    |dot u v| ≤ a*b := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ u v
  have h2 := mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have h3 : |dot u v|^2 ≤ (a*b)^2 := by
    rw [sq_abs, mul_pow]
    exact h1.trans h2
  exact le_of_sq_le_sq h3 (mul_nonneg ha hb)

theorem checkedLeverage : leverageBound := by
  intro S A d N H φ D L m hN hm reg h hh u hu
  have pos : (0:ℝ) < N := by exact_mod_cast hN
  let w := weight D φ L h u
  let r := row (L h) u
  have norm : |dot r u| ≤ 2*m*1 :=
    dotBound (by positivity) zero_le_one (reg.small h hh u hu) (by simpa using hu)
  have trans : (∑ i, (w i)^2) * N = dot r u := by
    calc
      _ = ∑ i, w i * dot r (φ (D.z h i)) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        have eq : w i * N = dot r (φ (D.z h i)) := div_mul_cancel₀ _ pos.ne'
        rw [sq, mul_assoc, eq]
      _ = ∑ i, ∑ j, r j * (w i * φ (D.z h i) j) := by
        simp only [dot, mul_sum, mul_left_comm]
      _ = _ := by
        rw [sum_comm]
        simp only [← mul_sum, w, reg.inverse h hh, dot]
  apply (le_div_iff₀ pos).mpr
  rw [trans]
  exact (le_abs_self _).trans (by simpa using norm)

theorem weightSum (hN : 0 < N) (hm : 1 ≤ m) (reg : Regular D φ L H m)
    (h : ℕ) (hh : h < H) (z : S × A) : ∑ i, |D.w h z i| ≤ 2*m := by
  have hm0 : 0 ≤ m := by linarith
  have h1 := checkedLeverage hN hm0 reg h hh (φ z) (reg.bounded z)
  have pos : (0:ℝ) < N := by exact_mod_cast hN
  have h2 := (le_div_iff₀ pos).mp h1
  have h3 := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin N => |D.w h z i|)
    (fun _ => (1:ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, reg.fit h hh] at h3 ⊢
  apply le_of_sq_le_sq _ (by positivity)
  exact h3.trans (h2.trans (by nlinarith))

theorem designExact (reg : Regular D φ L H m) : reproduces D φ H := by
  intro h hh z j
  simp only [reg.fit h hh, reg.inverse h hh]

variable [Fintype S] {g : Game S A}

theorem backupLinear (lin : linearModel g φ H) : spans g φ H := by
  intro h hh v
  obtain ⟨r, p, hr, hp⟩ := lin h hh
  refine ⟨fun j => r j + ∑ y, p y j * v y, ?_⟩
  intro z
  simp only [backup, avg, hr, hp, dot, mul_add, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (γ := S)]

theorem projected (g : Game S A) (D : Sample S A N) (φ : S × A → Vec d)
    (L : ℕ → Matrix d) (h : ℕ) (u : Vec d) (v : S → ℝ) :
    project g D φ L h u v = dot (row (L h) u) (moment g D φ h v) := by
  unfold project weight moment dot
  simp only [div_mul_eq_mul_div, mul_div_assoc', sum_mul, mul_sum, mul_assoc]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (γ := Fin N)]

theorem asProject (reg : Regular D φ L H m) (h : ℕ) (hh : h < H) (z : S × A)
    (g : Game S A) (v : S → ℝ) :
    noise g D h z v = project g D φ L h (φ z) v := by
  simp only [noise, reg.fit h hh, project]

end
end FrontierRL.Offline
set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

variable {S A : Type} [Fintype S] {d N H : ℕ} {B m t : ℝ}
  {φ : S × A → Vec d} {D : Sample S A N} {L : ℕ → Matrix d} {g : Game S A}

theorem productSwap (L : Matrix d) (u v : Vec d) :
    dot (row L u) v = dot u (fun k => ∑ j, L k j * v j) := by
  unfold dot row
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem throughDirections (reg : Regular D φ L H m) (h : ℕ) (hh : h < H)
    {U : Finset (Vec d)} (sp : norming U) (g : Game S A) (z : S × A) (v b : S → ℝ)
    {r : ℝ} (test : ∀ q ∈ U, |project g D φ L h q v - project g D φ L h q b| ≤ r) :
    |noise g D h z v - noise g D h z b| ≤ 2*r := by
  let y := fun k => (∑ j, L h k j * moment g D φ h v j) -
      (∑ j, L h k j * moment g D φ h b j)
  have eq : ∀ u, project g D φ L h u v - project g D φ L h u b = dot u y := by
    intro u
    rw [projected, projected, productSwap, productSwap]
    simp only [y, dot, mul_sub, sum_sub_distrib]
  obtain ⟨q, hq, bound⟩ := sp.2 y (φ z) (reg.bounded z)
  have fixed := test q hq
  rw [eq] at fixed
  rw [asProject reg h hh, asProject reg h hh, eq]
  exact bound.trans (mul_le_mul_of_nonneg_left fixed (by norm_num))

variable [Fintype A]

theorem traceBound {o : Opt g H B} {l : LogLaw g H} (bounded : ∀ z, unit (φ z)) (h : ℕ) :
    ∑ j, coordinateVar o l φ h j ≤ variance o l h := by
  unfold coordinateVar variance
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  rw [← mul_sum]
  have hp : 0 ≤ condVar g h z (o.v (h+1)) :=
    sum_nonneg fun t _ => mul_nonneg (g.pos h z t) (sq_nonneg _)
  exact mul_le_of_le_one_right (mul_nonneg (l.pos h z) hp) (bounded z)

theorem checkedReference : referenceBound := by
  intro S A _ _ d N H g B m t φ D L o l hm ht hb reg test h hh z
  let r := row (L h) (φ z)
  let v := coordinateVar o l φ h
  let w := moment g D φ h (o.v (h+1))
  have positive : ∀ j, 0 ≤ v j := by
    intro j
    apply sum_nonneg
    intro z _
    have hp : 0 ≤ condVar g h z (o.v (h+1)) :=
      sum_nonneg fun t _ => mul_nonneg (g.pos h z t) (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (l.pos h z) hp) (sq_nonneg _)
  have hv : ∑ j, (Real.sqrt (v j))^2 ≤ (Real.sqrt (variance o l h))^2 := by
    have tr : ∑ j, v j ≤ variance o l h := traceBound reg.bounded h
    have h0 := (sum_nonneg (s := univ) (fun j _ => positive j)).trans tr
    simp only [Real.sq_sqrt h0, Real.sq_sqrt (positive _)]
    exact tr
  have hr : ∑ j, |r j|^2 ≤ (2*m)^2 := by
    simp only [sq_abs]
    exact reg.small h hh _ (reg.bounded z)
  have lead : ∑ j, |r j| * Real.sqrt (v j) ≤ 2*m*Real.sqrt (variance o l h) :=
    (le_abs_self _).trans (dotBound (u := fun j => |r j|) (v := fun j => Real.sqrt (v j))
      (by positivity) (Real.sqrt_nonneg _) hr hv)
  have rest : ∑ j, |r j| ≤ 2*m*Real.sqrt d := by
    have ones : ∑ _ : Fin d, (1:ℝ)^2 ≤ (Real.sqrt d)^2 := by
      simp [Real.sq_sqrt]
    have aux := (le_abs_self _).trans (dotBound (u := fun j => |r j|) (v := fun _ => 1)
      (by positivity) (Real.sqrt_nonneg _) hr ones)
    simpa only [dot, mul_one] using aux
  rw [asProject reg h hh, projected]
  change |∑ j, r j * w j| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, (3/2*t * (|r j| * Real.sqrt (v j)) + B*t^2 * |r j|) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      have aux := mul_le_mul_of_nonneg_left (test h hh j) (abs_nonneg (r j))
      exact aux.trans_eq (by dsimp [v]; ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have h1 := mul_le_mul_of_nonneg_left lead (show 0 ≤ 3/2*t by positivity)
      have h2 := mul_le_mul_of_nonneg_left rest (show 0 ≤ B*t^2 by positivity)
      exact (add_le_add h1 h2).trans_eq (by ring)

end
end FrontierRL.Offline
set_option autoImplicit false
namespace FrontierRL.Offline
noncomputable section
open Finset

theorem numeric {H N d : ℕ} {m t B : ℝ} (hH : 0 < H) (hd : 0 < d)
    (hm : 1 ≤ m) (ht : 0 ≤ t) (hb : 0 ≤ B) (hN : 1 / (N : ℝ) ≤ t^2)
    (scale : 32*H*Real.sqrt d*Real.sqrt m*t ≤ 1) :
    2 * H * (10 * Real.sqrt d * Real.sqrt m * t) ≤ 1 ∧
    H * (2*m*Real.sqrt d*B*t^2 + (10*Real.sqrt d*Real.sqrt m*t+2*(2*m))*(B/N)) ≤
      m * B * Real.sqrt H * t := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have s1 : 1 ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (by simpa)
  have s2 : 1 ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by simpa)
  have s3 : 1 ≤ Real.sqrt H := Real.le_sqrt_of_sq_le (by simpa)
  have hyp : 2 * H * (10 * Real.sqrt d * Real.sqrt m * t) ≤ 1 := by
    linarith only [scale]
  refine ⟨hyp, ?_⟩
  have eta : 10 * Real.sqrt d * Real.sqrt m * t ≤ 1 := by
    have pos : 0 ≤ 10 * Real.sqrt d * Real.sqrt m * t := by positivity
    linarith only [hyp, mul_le_mul_of_nonneg_right h1 pos, pos]
  have eps : B / N ≤ B * t^2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hN hb
  have rem : (10*Real.sqrt d*Real.sqrt m*t+2*(2*m))*(B/N) ≤
      5*m*Real.sqrt d*B*t^2 := by
    have c : 10*Real.sqrt d*Real.sqrt m*t+2*(2*m) ≤ 5*m*Real.sqrt d := by
      linarith only [eta, hm, mul_le_mul_of_nonneg_left s2 hm0]
    exact (mul_le_mul c eps (by positivity) (by positivity)).trans_eq (by ring)
  have hsmall : 7 * H * Real.sqrt d * t ≤ 1 := by
    have p := mul_le_mul_of_nonneg_left s1 (show 0 ≤ (H:ℝ)*Real.sqrt d*t by positivity)
    linarith only [scale, p, show 0 ≤ (H:ℝ)*Real.sqrt d*t by positivity]
  have b := mul_le_mul_of_nonneg_right (hsmall.trans s3)
    (show 0 ≤ m * B * t by positivity)
  linarith only [mul_le_mul_of_nonneg_left rem (Nat.cast_nonneg H), b]

theorem checkedScalar : scalarBound := by
  intro S A _ _ d N H g B m t φ D L o l f F U hH hN hd hm ht hb ht2 scale
    lin reg norming test cover centered x
  have nums := numeric hH hd hm ht hb ht2 scale
  have hm0 : 0 ≤ m := by linarith
  let c : Bounds H := {
    a := 3*m*t
    b := 2*m*Real.sqrt d*B*t^2
    eta := 10*Real.sqrt d*Real.sqrt m*t
    eps := B/N
    W := 2*m
    a0 := by positivity
    b0 := by positivity
    eta0 := by positivity
    eps0 := by positivity
    W0 := by positivity
    small := nums.1
  }
  have events : Tests o l f c F := by
    refine ⟨weightSum hN hm reg, cover, checkedReference hm0 ht hb reg test, ?_⟩
    intro h hh z v hv R hR close
    have result := throughDirections reg h hh norming g z v (o.v (h+1))
      (fun q hq => centered h hh q hq v hv R hR close)
    exact result.trans_eq (by dsimp [c]; ring)
  exact checkedCubic (backupLinear lin) (designExact reg) events hb m t hm0 ht le_rfl nums.2 x

end
end FrontierRL.Offline

-- Public target comparisons and axiom reports.
example : FrontierRL.Offline.varianceBudget := FrontierRL.Offline.checkedVariance
#print axioms FrontierRL.Offline.checkedVariance
example : FrontierRL.Offline.linearReproduction := FrontierRL.Offline.checkedLinear
#print axioms FrontierRL.Offline.checkedLinear
example : FrontierRL.Offline.adaptiveError := FrontierRL.Offline.checkedAdaptive
#print axioms FrontierRL.Offline.checkedAdaptive
example : FrontierRL.Offline.controlBound := FrontierRL.Offline.checkedControl
#print axioms FrontierRL.Offline.checkedControl
example : FrontierRL.Offline.cubicBound := FrontierRL.Offline.checkedCubic
#print axioms FrontierRL.Offline.checkedCubic
example : FrontierRL.Offline.leverageBound := FrontierRL.Offline.checkedLeverage
#print axioms FrontierRL.Offline.checkedLeverage
example : FrontierRL.Offline.referenceBound := FrontierRL.Offline.checkedReference
#print axioms FrontierRL.Offline.checkedReference
example : FrontierRL.Offline.scalarBound := FrontierRL.Offline.checkedScalar
#print axioms FrontierRL.Offline.checkedScalar

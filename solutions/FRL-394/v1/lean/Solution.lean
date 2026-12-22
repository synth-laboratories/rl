import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

namespace FrontierRL.Emphasis394

open Filter Topology

noncomputable section

abbrev S := Bool × Bool

def total (g : S → ℝ) : ℝ :=
  g (false,false) + g (false,true) + g (true,false) + g (true,true)

-- The action set equals S. The transition copies the selected action.
def move (_ : S) (a : S) : S := a

def reward (_ _ : S) : ℝ := 0

def u (β : ℝ) : ℝ := (1-β)/4

def flip (β : ℝ) : ℝ := (u β)^2/16

def mu (_ _ : S) : ℝ := 1/4

def pi (β : ℝ) (x a : S) : ℝ :=
  (if x.1 == a.1 then 1-flip β else flip β) *
    (if a.2 then 3/4 else 1/4)

def phi (β : ℝ) (x : S) : ℝ :=
  (if x.1 then 1 else -1) * (if x.2 then 1+u β else 1)

def ratio (β : ℝ) (x a : S) : ℝ := pi β x a / mu x a

def behavior (g : S → ℝ) : ℝ := total g / 4

def stationary (g : S → ℝ) : ℝ :=
  (g (false,false) + 3*g (false,true) + g (true,false) + 3*g (true,true))/8

-- Expectation on all behavior histories, indexed by the current state and trace.
def path (β : ℝ) : ℕ → (S → ℝ → ℝ) → ℝ
  | 0, g => behavior (fun x => g x 1)
  | n+1, g => path β n (fun x f =>
      total (fun a => mu x a * g (move x a) (1 + β * ratio β x a * f)))

def traceWeight (β : ℝ) (g : S → ℝ) : ℝ :=
  behavior g + (β / (1-β)) * stationary g

def err (β j w : ℝ) (x a : S) : ℝ :=
  reward x a - j + (phi β (move x a) - phi β x)*w

def atState (β j w : ℝ) (v : S → ℝ) (x : S) : ℝ :=
  total (fun a => mu x a * (ratio β x a * err β j w x a * v x))

def update (β j w : ℝ) (v : S → ℝ) (n : ℕ) : ℝ :=
  path β n (fun x f => f * atState β j w v x)

def lower (β : ℝ) : ℝ :=
  (-(11/16:ℝ)*(u β)^2 - (u β)^3/16 - 7*(u β)^4/128 - 3*(u β)^5/32)/(1-β)

end

end FrontierRL.Emphasis394
namespace FrontierRL.Emphasis394

noncomputable section

-- Pointwise positivity is stronger than coverage, irreducibility and aperiodicity
-- here because the next state equals the sampled action.
def fullRows (policy : S → S → ℝ) : Prop :=
  ∀ x, total (policy x) = 1 ∧ ∀ a, 0 < policy x a ∧ move x a = a

def featureRank (φ : S → ℝ) : Prop :=
  ∀ k c : ℝ, (∀ x, k * φ x = c) → k = 0 ∧ c = 0

def Valid (β : ℝ) : Prop :=
  fullRows mu ∧ fullRows (pi β) ∧ featureRank (phi β) ∧
  (∀ x a, reward x a = 0) ∧
  (∀ x a, mu x a * ratio β x a = pi β x a) ∧
  (∀ g : S → ℝ, behavior (fun x => total (fun a => mu x a * g (move x a))) = behavior g)

theorem u_bounds (β : ℝ) (hp : 0 < β) (hb : β < 1) : 0 < u β ∧ u β < 1/4 := by
  unfold u
  constructor <;> linarith

theorem full_mu : fullRows mu := by
  intro x
  constructor
  · norm_num [total, mu]
  · intro a
    exact ⟨by norm_num [mu], rfl⟩

theorem full_pi (β : ℝ) (hp : 0 < β) (hb : β < 1) : fullRows (pi β) := by
  obtain ⟨h, h'⟩ := u_bounds β hp hb
  have hf : 0 < flip β := by unfold flip; positivity
  have hg : 0 < 1-flip β := by
    unfold flip
    nlinarith
  intro x
  constructor
  · rcases x with ⟨s,b⟩
    cases s <;> norm_num [total, pi] <;> ring
  · intro a
    refine ⟨?_, rfl⟩
    unfold pi
    split <;> split <;> positivity

theorem independent_feature (β : ℝ) : featureRank (phi β) := by
  intro k c h
  have h₁ := h (false,false)
  have h₂ := h (true,false)
  norm_num [phi] at h₁ h₂
  constructor <;> linarith

theorem admissible (β : ℝ) (hp : 0 < β) (hb : β < 1) : Valid β := by
  refine ⟨full_mu, full_pi β hp hb, independent_feature β, fun _ _ => rfl, ?_, ?_⟩
  · intro x a
    unfold ratio mu
    ring
  · intro g
    simp only [behavior, total, mu, move]
    ring

end

end FrontierRL.Emphasis394
namespace FrontierRL.Emphasis394

open Filter Topology

noncomputable section

private def lawKernel (β : ℝ) (g : S → ℝ) (x : S) : ℝ :=
  total (fun a => pi β x a * g a)

private theorem law_behavior_const (c : ℝ) : behavior (fun _ => c) = c := by
  unfold behavior total
  ring

private theorem law_behavior_kernel (β : ℝ) (g : S → ℝ) :
    behavior (lawKernel β g) = stationary g := by
  simp [behavior, stationary, lawKernel, total, pi]
  ring

private theorem law_stationary_kernel (β : ℝ) (g : S → ℝ) :
    stationary (lawKernel β g) = stationary g := by
  simp [stationary, lawKernel, total, pi]
  ring

private theorem law_behavior_scale (c : ℝ) (g : S → ℝ) :
    behavior (fun x => c * g x) = c * behavior g := by
  unfold behavior total
  ring

private theorem law_stationary_scale (c : ℝ) (g : S → ℝ) :
    stationary (fun x => c * g x) = c * stationary g := by
  unfold stationary
  ring

private theorem law_behavior_add (g k : S → ℝ) :
    behavior (fun x => g x + k x) = behavior g + behavior k := by
  unfold behavior total
  ring

private theorem law_affine_step (β : ℝ) (g k : S → ℝ) (x : S) (f : ℝ) :
    total (fun a => mu x a * (g (move x a) +
      (1 + β * ratio β x a * f) * k (move x a))) =
      (behavior g + behavior k) + f * (β * lawKernel β k x) := by
  simp only [total, mu, move, ratio, behavior, lawKernel]
  norm_num
  ring

-- Every time marginal is the behavior law, because the next behavior action
-- is uniform and the state is the selected action.
theorem path_marginal (β : ℝ) (n : ℕ) (g : S → ℝ) :
    path β n (fun x _ => g x) = behavior g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [path]
    have h : (fun (x : S) (_ : ℝ) =>
        total (fun a => mu x a * g (move x a))) =
        (fun (_ : S) (_ : ℝ) => behavior g) := by
      funext x f
      simp only [total, mu, move, behavior]
      ring
    rw [h, ih, law_behavior_const]

private theorem law_affine_formula (β : ℝ) (hb : β < 1) (n : ℕ) (g k : S → ℝ) :
    path β n (fun x f => g x + f * k x) =
      behavior g + behavior k + (β * (1 - β^n) / (1-β)) * stationary k := by
  have hd : 1 - β ≠ 0 := by linarith
  induction n generalizing g k with
  | zero =>
    simp [path, law_behavior_add]
  | succ n ih =>
    rw [path]
    simp only [law_affine_step]
    rw [ih, law_behavior_const, law_behavior_scale, law_stationary_scale,
      law_behavior_kernel, law_stationary_kernel, pow_succ]
    field_simp
    ring

-- The finite-time trace-weighted state law, with its initial behavior-law
-- term and the geometric stationary contribution.
theorem path_formula (β : ℝ) (hb : β < 1) (n : ℕ) (g : S → ℝ) :
    path β n (fun x f => f * g x) =
      behavior g + (β * (1 - β^n) / (1-β)) * stationary g := by
  have hz : behavior (fun _ => (0 : ℝ)) = 0 := law_behavior_const 0
  simpa [hz] using law_affine_formula β hb n (fun _ => 0) g

-- The unnormalized limiting trace-weighted state law.
theorem path_limit (β : ℝ) (h0 : 0 < β) (hb : β < 1) (g : S → ℝ) :
    Tendsto (fun n => path β n (fun x f => f * g x)) atTop (𝓝 (traceWeight β g)) := by
  have hp : Tendsto (fun n : ℕ => β^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt h0) hb
  have h : Tendsto (fun n : ℕ => behavior g +
      (β * (1 - β^n) / (1-β)) * stationary g) atTop
      (𝓝 (behavior g + (β * (1 - 0) / (1 - β)) * stationary g)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hp)).div_const _ |>.mul tendsto_const_nhds)
  simpa only [path_formula β hb, traceWeight, sub_zero, mul_one] using h

end

end FrontierRL.Emphasis394
namespace FrontierRL.Emphasis394

noncomputable section

private theorem atState_ff (β j w : ℝ) (v : S → ℝ) :
    atState β j w v (false, false) =
      (-j - ((1 - 2 * flip β) * (1 + 3 * u β / 4) - 1) * w) * v (false, false) := by
  norm_num [atState, total, mu, ratio, err, reward, move, pi, phi]
  ring

private theorem atState_ft (β j w : ℝ) (v : S → ℝ) :
    atState β j w v (false, true) =
      (-j - ((1 - 2 * flip β) * (1 + 3 * u β / 4) - (1 + u β)) * w) * v (false, true) := by
  norm_num [atState, total, mu, ratio, err, reward, move, pi, phi]
  ring

private theorem atState_tf (β j w : ℝ) (v : S → ℝ) :
    atState β j w v (true, false) =
      (-j + ((1 - 2 * flip β) * (1 + 3 * u β / 4) - 1) * w) * v (true, false) := by
  norm_num [atState, total, mu, ratio, err, reward, move, pi, phi]
  ring

private theorem atState_tt (β j w : ℝ) (v : S → ℝ) :
    atState β j w v (true, true) =
      (-j + ((1 - 2 * flip β) * (1 + 3 * u β / 4) - (1 + u β)) * w) * v (true, true) := by
  norm_num [atState, total, mu, ratio, err, reward, move, pi, phi]
  ring

theorem mean_gain (β j w η : ℝ) (hb : β < 1) :
    traceWeight β (atState β j w (fun _ => η)) = -(η / (1 - β)) * j := by
  simp only [traceWeight, behavior, stationary, total, atState_ff, atState_ft,
    atState_tf, atState_tt]
  field_simp [ne_of_gt (sub_pos.mpr hb)]
  ring

theorem mean_feature (β j w : ℝ) (hb : β < 1) :
    traceWeight β (atState β j w (phi β)) = -(lower β) * w := by
  norm_num [traceWeight, behavior, stationary, total, atState_ff, atState_ft,
    atState_tf, atState_tt, phi, lower, flip, u]
  field_simp [ne_of_gt (sub_pos.mpr hb)]
  ring

theorem lower_margin (β : ℝ) (hb : β < 1) : lower β < -(11 / 64 : ℝ) * u β := by
  have hd : 0 < 1 - β := sub_pos.mpr hb
  have hu : 0 < u β := by
    unfold u
    positivity
  have hu3 : 0 < (u β)^3 := pow_pos hu 3
  have hu4 : 0 ≤ (u β)^4 := pow_nonneg hu.le 4
  have hu5 : 0 ≤ (u β)^5 := pow_nonneg hu.le 5
  have hscale : 1 - β = 4 * u β := by
    unfold u
    ring
  rw [lower, div_lt_iff₀ hd, hscale]
  nlinarith

end

end FrontierRL.Emphasis394
namespace FrontierRL.Emphasis394

open Filter Topology

noncomputable section

abbrev Param := ℝ × ℝ

-- The convention is h(z) = b - B z. Here b = 0 since the reward is zero.
def meanMatrix (β η : ℝ) : Param →ₗ[ℝ] Param where
  toFun z := ((η / (1-β))*z.1, lower β*z.2)
  map_add' := by
    intro x y
    exact Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' := by
    intro r z
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    exact Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)

def meanField (β η : ℝ) (z : Param) (n : ℕ) : Param :=
  (update β z.1 z.2 (fun _ => η) n, update β z.1 z.2 (phi β) n)

theorem field_limit (β η : ℝ) (hp : 0 < β) (hb : β < 1) (z : Param) :
    Tendsto (meanField β η z) atTop (𝓝 (-(meanMatrix β η z))) := by
  have gain := path_limit β hp hb (atState β z.1 z.2 (fun _ => η))
  have weight := path_limit β hp hb (atState β z.1 z.2 (phi β))
  rw [mean_gain β z.1 z.2 η hb, neg_mul] at gain
  rw [mean_feature β z.1 z.2 hb, neg_mul] at weight
  exact gain.prodMk_nhds weight

theorem negative_lower (β : ℝ) (hp : 0 < β) (hb : β < 1) : lower β < 0 := by
  have hu := (u_bounds β hp hb).1
  exact (lower_margin β hb).trans (mul_neg_of_neg_of_pos (by norm_num) hu)

theorem eigen (β η : ℝ) :
    ((0,1) : Param) ≠ 0 ∧ meanMatrix β η (0,1) = lower β • ((0,1) : Param) := by
  constructor
  · intro h
    have h' : (1:ℝ) = 0 := congrArg Prod.snd h
    exact one_ne_zero h'
  · change (η / (1-β) * 0, lower β * 1) = (lower β * 0, lower β * 1)
    rw [mul_zero, mul_zero]

def meanStep (β η α : ℝ) (z : Param) : Param := z - α • meanMatrix β η z

theorem growth (β η α : ℝ) (n : ℕ) :
    (meanStep β η α)^[n] (0,1) = (0, (1 - α*lower β)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    change (0 - α * (η / (1-β) * 0),
      (1-α * lower β)^n - α * (lower β * (1-α * lower β)^n)) = _
    apply Prod.ext
    · simp
    · dsimp
      ring

end

end FrontierRL.Emphasis394
namespace FrontierRL.Emphasis394.Certificate

open Filter Topology

def assumptions : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → Valid β

theorem checkedAssumptions : assumptions := admissible

def marginals : Prop :=
  ∀ (β : ℝ) (n : ℕ) (g : S → ℝ), path β n (fun x _ => g x) = behavior g

theorem checkedMarginals : marginals := path_marginal

def weightedOccupancy : Prop :=
  ∀ β : ℝ, β < 1 → ∀ (n : ℕ) (g : S → ℝ),
    path β n (fun x f => f * g x) =
      behavior g + (β * (1 - β^n) / (1-β)) * stationary g

theorem checkedWeightedOccupancy : weightedOccupancy := path_formula

def asymptoticTrace : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → ∀ g : S → ℝ,
    Tendsto (fun n => path β n (fun x f => f * g x)) atTop (𝓝 (traceWeight β g))

theorem checkedTrace : asymptoticTrace := path_limit

def limitingField : Prop :=
  ∀ β η : ℝ, 0 < β → β < 1 → ∀ z : Param,
    Tendsto (meanField β η z) atTop (𝓝 (-(meanMatrix β η z)))

theorem checkedField : limitingField := field_limit

def margin : Prop :=
  ∀ β : ℝ, β < 1 → lower β < -(11/64:ℝ)*u β

theorem checkedMargin : margin := lower_margin

def instability : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 →
    Valid β ∧ ∀ η : ℝ, 0 < η →
      ∃ B : Param →ₗ[ℝ] Param,
        (∀ z, Tendsto (meanField β η z) atTop (𝓝 (-(B z)))) ∧
        ∃ (eig : ℝ) (v : Param), eig < 0 ∧ v ≠ 0 ∧ B v = eig • v

theorem checkedInstability : instability := by
  intro β hp hb
  refine ⟨admissible β hp hb, ?_⟩
  intro η _
  exact ⟨meanMatrix β η, field_limit β η hp hb, lower β, (0,1),
    negative_lower β hp hb, eigen β η⟩

def expandingMean : Prop :=
  ∀ β η α : ℝ, 0 < β → β < 1 → 0 < η → 0 < α →
    ∃ c : ℝ, 1 < c ∧ (∀ n : ℕ, (meanStep β η α)^[n] (0,1) = (0,c^n)) ∧
      Tendsto (fun n : ℕ => ((meanStep β η α)^[n] (0,1)).2) atTop atTop

theorem checkedExpansion : expandingMean := by
  intro β η α hp hb _ ha
  have hc : 1 < 1 - α*lower β := by
    linarith [mul_neg_of_pos_of_neg ha (negative_lower β hp hb)]
  refine ⟨1 - α*lower β, hc, growth β η α, ?_⟩
  simp only [growth]
  exact tendsto_pow_atTop_atTop_of_one_lt hc

end FrontierRL.Emphasis394.Certificate

set_option autoImplicit false

namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

abbrev V := Fin 2 → ℝ

def clock (α : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, α i

def Faster (A s : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ᶠ n in atTop, Real.exp (r * A n) ≤ s n

def timeAverage (s : ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n => (∑ i ∈ Finset.range n, s i) / (n:ℝ)) atTop (𝓝 c)

end

end FrontierRL.Sample394

namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

abbrev Toss := Bool × Bool

abbrev Tape := ℕ → Toss

def avgToss (a : ℝ) (f : Toss → ℝ) : ℝ :=
  ((1-a) * (f (false,false) + f (false,true)) + a * (f (true,false) + f (true,true))) / 2

def TapeLaw (μ : Measure Tape) (a : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Toss) → Toss → ℝ),
    (∫ ω, f (fun i => ω i.val) (ω n) ∂μ) = ∫ ω, avgToss a (f (fun i => ω i.val)) ∂μ

def Prefix {X : Type} (f : Tape → X) (n : ℕ) : Prop :=
  ∀ ω ω' : Tape, (∀ i : ℕ, i < n → ω i = ω' i) → f ω = f ω'

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

def offset (β ε : ℝ) : ℝ := min ((1-β)/4) (ε/4)

def gap (β ε : ℝ) : ℝ := (1-β) * offset β ε

def side (β ε : ℝ) : ℝ := 1/2 + offset β ε

def flipProb (β ε : ℝ) : ℝ := gap β ε ^ 2 / 16

def scale (β η ε : ℝ) : ℝ := 2 * Real.sqrt η / gap β ε

def driftAt (β η ε x : ℝ) : ℝ :=
  let u := gap β ε
  let r := side β ε
  let a := flipProb β ε
  scale β η ε ^ 2 * ((1+u*x) * ((1-2*a)*(1+u*r) - (1+u*x))) - η

def drift (β η ε : ℝ) : ℝ :=
  let p := 1/2 + β * offset β ε
  ((1-p) * driftAt β η ε 0 + p * driftAt β η ε 1) / (1-β)

end

end FrontierRL.Sample394

namespace FrontierRL.Sample394

noncomputable section

def td (η x y m α : ℝ) : V →ₗ[ℝ] V where
  toFun z := ![z 0 + α*m*η*(-z 0 + (y-x)*z 1),
    z 1 + α*m*x*(-z 0 + (y-x)*z 1)]
  map_add' z z' := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r z := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp] theorem td_zero (η x y m α : ℝ) (z : V) :
    td η x y m α z 0 = z 0 + α*m*η*(-z 0 + (y-x)*z 1) := rfl

@[simp] theorem td_one (η x y m α : ℝ) (z : V) :
    td η x y m α z 1 = z 1 + α*m*x*(-z 0 + (y-x)*z 1) := rfl

def width (η x y m : ℝ) : ℝ := m * (x*(y-x)-η)

theorem td_det (η x y m α : ℝ) : (td η x y m α).det = 1 + α*width η x y m := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply, td_zero, td_one, width]
  norm_num
  ring

def matrixBudget (η X M : ℝ) : ℝ := M*(η+X)*(1+2*X)

theorem matrixBudget_pos (η X M : ℝ) (hη : 0 < η) (hX : 0 < X) (hM : 0 < M) :
    0 < matrixBudget η X M := by
  unfold matrixBudget
  positivity

theorem td_bounds (η x y m α X M : ℝ) (hη : 0 < η) (hx : |x| ≤ X) (hy : |y| ≤ X)
    (hm : |m| ≤ M) (ha : 0 < α) :
    |width η x y m| ≤ matrixBudget η X M ∧
      ∀ z : V, ‖td η x y m α z‖ ≤ Real.exp (matrixBudget η X M * α) * ‖z‖ := by
  have hX : 0 ≤ X := (abs_nonneg x).trans hx
  have hM : 0 ≤ M := (abs_nonneg m).trans hm
  have hdiff : |y-x| ≤ 2*X := by
    have ht := abs_sub_le y 0 x
    rw [sub_zero, zero_sub, abs_neg] at ht
    linarith
  have hU : 0 ≤ η+X := add_nonneg hη.le hX
  constructor
  · have hinside : |x*(y-x)-η| ≤ (η+X)*(1+2*X) := calc
      _ ≤ |x*(y-x)| + |η| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le (x*(y-x)) (-η)
      _ = |x| * |y-x| + η := by rw [abs_mul, abs_of_pos hη]
      _ ≤ X*(2*X) + η := add_le_add_right (mul_le_mul hx hdiff (abs_nonneg _) hX) η
      _ ≤ _ := by nlinarith [mul_nonneg hη.le hX]
    rw [width,abs_mul,matrixBudget]
    calc
      |m| * |x*(y-x)-η| ≤ M*((η+X)*(1+2*X)) :=
        mul_le_mul hm hinside (abs_nonneg _) hM
      _ = _ := by ring
  · intro z
    have hZ (i : Fin 2) : |z i| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
    have hdelta : |-z 0+(y-x)*z 1| ≤ (1+2*X)*‖z‖ := calc
      _ ≤ |-z 0| + |(y-x)*z 1| := abs_add_le _ _
      _ = |z 0| + |y-x| * |z 1| := by rw [abs_neg,abs_mul]
      _ ≤ ‖z‖ + (2*X)*‖z‖ :=
        add_le_add (hZ 0) (mul_le_mul hdiff (hZ 1) (abs_nonneg _) (by positivity))
      _ = _ := by ring
    have hcorrection (r : ℝ) (hr : |r| ≤ η+X) :
        |α*m*r*(-z 0+(y-x)*z 1)| ≤ α*matrixBudget η X M*‖z‖ := calc
      _ = α* |m| * |r| * |-z 0+(y-x)*z 1| := by simp [abs_mul, abs_of_pos ha]
      _ ≤ α*M*(η+X)*((1+2*X)*‖z‖) := by
        apply mul_le_mul _ hdelta (abs_nonneg _) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hm ha.le) hr (abs_nonneg _) (by positivity)
      _ = _ := by unfold matrixBudget; ring
    have hcoordinate (r : ℝ) (i : Fin 2) (hr : |r| ≤ η+X) :
        |z i+α*m*r*(-z 0+(y-x)*z 1)| ≤ Real.exp (matrixBudget η X M*α)*‖z‖ := calc
      _ ≤ |z i| + |α*m*r*(-z 0+(y-x)*z 1)| := abs_add_le _ _
      _ ≤ ‖z‖ + α*matrixBudget η X M*‖z‖ := add_le_add (hZ i) (hcorrection r hr)
      _ = (matrixBudget η X M*α+1)*‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg z)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg z))]
    intro i
    fin_cases i
    · change ‖td η x y m α z 0‖ ≤ _
      rw [Real.norm_eq_abs, td_zero]
      exact hcoordinate η 0 (by rw [abs_of_pos hη]; linarith)
    · change ‖td η x y m α z 1‖ ≤ _
      rw [Real.norm_eq_abs, td_one]
      exact hcoordinate x 1 (by linarith)

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

-- A state stores the sign (true for negative) and a bit. An action names the
-- next state, so a flip and a fresh bit specify exactly one action.
def advance (s x : Toss) : Toss := (xor s.1 x.1, x.2)

def state (s : Toss) (ω : Tape) : ℕ → Toss
  | 0 => s
  | n+1 => advance (state s ω n) (ω n)

def digit (b : Bool) : ℝ := if b then 1 else 0

def feature (β η ε : ℝ) (s : Toss) : ℝ :=
  scale β η ε * (if s.1 then -1 else 1) * (1 + gap β ε * digit s.2)

def ratio (β ε : ℝ) (x : Toss) : ℝ :=
  1 + 2 * offset β ε * (2 * digit x.2 - 1)

def follow (β ε : ℝ) (ω : Tape) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + β * ratio β ε (ω n) * follow β ε ω n

def stepWidth (β η ε : ℝ) (s : Toss) (f : ℝ) (x : Toss) : ℝ :=
  width η (feature β η ε s) (feature β η ε (advance s x)) (ratio β ε x * f)

def widthAt (β η ε : ℝ) (s : Toss) (ω : Tape) (n : ℕ) : ℝ :=
  stepWidth β η ε (state s ω n) (follow β ε ω n) (ω n)

def hBit (β η ε : ℝ) (b : Bool) : ℝ :=
  let r := side β ε
  driftAt β η ε (digit b) +
    β / (1-β) * ((1-r) * driftAt β η ε 0 + r * driftAt β η ε 1)

def potential (β η ε : ℝ) (s : Toss) (f : ℝ) : ℝ :=
  f * hBit β η ε s.2

def centered (β η ε : ℝ) (s : Toss) (f : ℝ) (x : Toss) : ℝ :=
  stepWidth β η ε s f x - drift β η ε +
    potential β η ε (advance s x) (1 + β * ratio β ε x * f) - potential β η ε s f

def featureMax (β η ε : ℝ) : ℝ := scale β η ε * (1 + gap β ε)

def weightMax (β ε : ℝ) : ℝ := (1 + 2 * offset β ε) * (2 / (1-β))

def budget (β η ε : ℝ) : ℝ := matrixBudget η (featureMax β η ε) (weightMax β ε)

def trajectory (β η ε : ℝ) (s : Toss) (α : ℕ → ℝ) (ω : Tape) : ℕ → V →ₗ[ℝ] V
  | 0 => LinearMap.id
  | n+1 =>
    (td η (feature β η ε (state s ω n)) (feature β η ε (state s ω (n+1)))
      (ratio β ε (ω n) * follow β ε ω n) (α n)).comp (trajectory β η ε s α ω n)

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

noncomputable section

theorem offset_bounds (β ε : ℝ) (hb : 0 < β) (hb' : β < 1) (he : 0 < ε) :
    0 < offset β ε ∧ offset β ε ≤ (1-β)/4 ∧ 2 * offset β ε < ε := by
  unfold offset
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb, hb'⟩
  have hε : min ((1-β)/4) (ε/4) ≤ ε/4 := min_le_right _ _
  exact ⟨lt_min (div_pos (sub_pos.mpr hβ.2) (by norm_num)) (by linarith),
    min_le_left _ _, by linarith⟩

theorem gap_bounds (β ε : ℝ) (hb : 0 < β) (hb' : β < 1) (he : 0 < ε) :
    0 < gap β ε ∧ gap β ε ≤ 1/4 := by
  obtain ⟨ho, hou, _⟩ := offset_bounds β ε hb hb' he
  unfold gap
  constructor
  · exact mul_pos (by linarith) ho
  · calc
      (1-β) * offset β ε ≤ 1 * offset β ε :=
        mul_le_mul_of_nonneg_right (by linarith) ho.le
      _ ≤ 1/4 := by linarith

theorem flip_bounds (β ε : ℝ) (hb : 0 < β) (hb' : β < 1) (he : 0 < ε) :
    0 < flipProb β ε ∧ flipProb β ε < 1 := by
  obtain ⟨hu, huu⟩ := gap_bounds β ε hb hb' he
  unfold flipProb
  constructor
  · positivity
  · have hsq : gap β ε ^ 2 ≤ (1/4 : ℝ)^2 := by
      nlinarith [mul_nonneg hu.le (sub_nonneg.mpr huu)]
    linarith

theorem scale_pos (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η)
    (he : 0 < ε) : 0 < scale β η ε := by
  have hu := (gap_bounds β ε hb hb' he).1
  unfold scale
  positivity

theorem drift_pos (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η)
    (he : 0 < ε) : 0 < drift β η ε := by
  obtain ⟨ho, hou, _⟩ := offset_bounds β ε hb hb' he
  obtain ⟨hg, hgu⟩ := gap_bounds β ε hb hb' he
  let u := gap β ε
  let r := side β ε
  let p := 1/2 + β * offset β ε
  let a := flipProb β ε
  let L := scale β η ε
  have hu : 0 < u := hg
  have huu : u ≤ 1/4 := hgu
  have hpr : p = r - u := by
    dsimp [p, r, u, side, gap]
    ring
  have hrlo : 1/2 ≤ r := by
    dsimp [r, side]
    linarith
  have hrhi : r ≤ 3/4 := by
    dsimp [r, side]
    linarith
  have hp0 : 0 ≤ p := by
    dsimp [p]
    positivity
  have hple : p ≤ r := by linarith
  have hp_r : p * (1-r) ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_right hple (show 0 ≤ 1-r by linarith)
    nlinarith [sq_nonneg (r-1/2)]
  have hpu : p*u ≤ 3/16 := by
    calc
      p*u ≤ (3/4 : ℝ)*u := mul_le_mul_of_nonneg_right (hple.trans hrhi) hu.le
      _ ≤ 3/16 := by linarith
  have hru : r*u ≤ 3/16 := by
    calc
      r*u ≤ (3/4 : ℝ)*u := mul_le_mul_of_nonneg_right hrhi hu.le
      _ ≤ 3/16 := by linarith
  have hr_pos : 0 ≤ r := by linarith
  have hprod : (1+p*u)*(1+r*u) ≤ (19/16 : ℝ)^2 := by
    calc
      (1+p*u)*(1+r*u) ≤ (19/16 : ℝ)*(19/16 : ℝ) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ = (19/16 : ℝ)^2 := by ring
  have hbracket : 1/2 < 1 - p*(1-r) - (1/8)*(1+p*u)*(1+r*u) := by
    linarith
  have hLu : L * u = 2 * Real.sqrt η := by
    dsimp [L, scale, u]
    field_simp [ne_of_gt hg]
  have hL : L^2 * u^2 = 4 * η := by
    calc
      L^2 * u^2 = (L*u)^2 := by ring
      _ = (2 * Real.sqrt η)^2 := by rw [hLu]
      _ = 4 * η := by nlinarith [Real.sq_sqrt hη.le]
  have ha : a = u^2/16 := rfl
  have hform : drift β η ε =
      (L^2*u^2*(1 - p*(1-r) - (1/8)*(1+p*u)*(1+r*u)) - η)/(1-β) := by
    change ((1-p)*(L^2*((1+u*0)*((1-2*a)*(1+u*r)-(1+u*0)))-η) +
      p*(L^2*((1+u*1)*((1-2*a)*(1+u*r)-(1+u*1)))-η))/(1-β) = _
    rw [ha, hpr]
    ring
  rw [hform, hL]
  apply div_pos _ (by linarith)
  have h := mul_lt_mul_of_pos_left hbracket (show 0 < 4 * η by positivity)
  linarith

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

noncomputable section

theorem ratio_bounds (β ε : ℝ) (hb : 0 < β) (hb' : β < 1) (he : 0 < ε)
    (x : Toss) : 0 < ratio β ε x ∧ ratio β ε x ≤ 1 + 2 * offset β ε ∧
      |ratio β ε x - 1| < ε := by
  obtain ⟨ho, hou, heps⟩ := offset_bounds β ε hb hb' he
  have hrlo : 1 - 2 * offset β ε ≤ ratio β ε x := by
    rcases x with ⟨s,b⟩
    cases b <;> norm_num [ratio, digit]
    linarith
  have hrhi : ratio β ε x ≤ 1 + 2 * offset β ε := by
    rcases x with ⟨s,b⟩
    cases b <;> norm_num [ratio, digit]
    linarith
  refine ⟨by linarith, hrhi, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

theorem follow_bounds (β ε : ℝ) (hb : 0 < β) (hb' : β < 1) (he : 0 < ε)
    (ω : Tape) (n : ℕ) : 1 ≤ follow β ε ω n ∧ follow β ε ω n ≤ 2 / (1-β) := by
  have hd : 0 < 1-β := by linarith
  obtain ⟨ho, hou, _⟩ := offset_bounds β ε hb hb' he
  have hβo : β * offset β ε ≤ offset β ε := by
    simpa using mul_le_mul_of_nonneg_right hb'.le ho.le
  have hκ : β * (1 + 2 * offset β ε) ≤ (1+β)/2 := by linarith
  induction n with
  | zero =>
    rw [follow]
    exact ⟨le_rfl, (le_div_iff₀ hd).mpr (by linarith)⟩
  | succ n ih =>
    obtain ⟨hr, hru, _⟩ := ratio_bounds β ε hb hb' he (ω n)
    have hf0 : 0 ≤ follow β ε ω n := by linarith [ih.1]
    have hprod : β * ratio β ε (ω n) ≤ (1+β)/2 :=
      (mul_le_mul_of_nonneg_left hru hb.le).trans hκ
    rw [follow]
    constructor
    · have h := mul_nonneg (mul_nonneg hb.le hr.le) hf0
      linarith
    · calc
        1 + β * ratio β ε (ω n) * follow β ε ω n ≤
            1 + (1+β)/2 * (2/(1-β)) :=
          add_le_add_left (mul_le_mul hprod ih.2 hf0 (by positivity)) 1
        _ = 2/(1-β) := by
          field_simp [ne_of_gt hd]
          ring

theorem feature_bound (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η)
    (he : 0 < ε) (s : Toss) : |feature β η ε s| ≤ featureMax β η ε := by
  have hg := (gap_bounds β ε hb hb' he).1
  have hs := scale_pos β η ε hb hb' hη he
  have hsign : |if s.1 then (-1 : ℝ) else 1| = 1 := by
    rcases s with ⟨a,b⟩
    cases a <;> norm_num
  have hb0 : 0 ≤ digit s.2 := by
    rcases s with ⟨a,b⟩
    cases b <;> norm_num [digit]
  have hb1 : digit s.2 ≤ 1 := by
    rcases s with ⟨a,b⟩
    cases b <;> norm_num [digit]
  have hfeature : 0 < 1 + gap β ε * digit s.2 := by positivity
  unfold feature featureMax
  rw [abs_mul, abs_mul, abs_of_pos hs, hsign, mul_one, abs_of_pos hfeature]
  apply mul_le_mul_of_nonneg_left _ hs.le
  have h := mul_le_mul_of_nonneg_left hb1 hg.le
  linarith

theorem budget_pos (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η)
    (he : 0 < ε) : 0 < budget β η ε := by
  have hs := scale_pos β η ε hb hb' hη he
  have hg := (gap_bounds β ε hb hb' he).1
  have ho := (offset_bounds β ε hb hb' he).1
  have hd : 0 < 1-β := by linarith
  unfold budget
  apply matrixBudget_pos _ _ _ hη
  · unfold featureMax
    positivity
  · unfold weightMax
    positivity

theorem potential_bounded (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η)
    (he : 0 < ε) : ∃ B : ℝ, ∀ (s : Toss) (ω : Tape) (n : ℕ),
      |potential β η ε s (follow β ε ω n)| ≤ B := by
  refine ⟨2/(1-β) * (|hBit β η ε false| + |hBit β η ε true| + η), ?_⟩
  intro s ω n
  obtain ⟨hflo, hfhi⟩ := follow_bounds β ε hb hb' he ω n
  have hbit : |hBit β η ε s.2| ≤ |hBit β η ε false| + |hBit β η ε true| + η := by
    rcases s with ⟨a,b⟩
    cases b <;> simp only <;> linarith [abs_nonneg (hBit β η ε false),
      abs_nonneg (hBit β η ε true)]
  have hf0 : 0 ≤ follow β ε ω n := by linarith
  unfold potential
  rw [abs_mul, abs_of_nonneg hf0]
  exact mul_le_mul hfhi hbit (abs_nonneg _) (by linarith)

theorem sample_bound (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η)
    (he : 0 < ε) (s : Toss) (ω : Tape) (n : ℕ) (α : ℝ) (hα : 0 < α) :
    |widthAt β η ε s ω n| ≤ budget β η ε ∧ ∀ z : V,
      ‖td η (feature β η ε (state s ω n)) (feature β η ε (state s ω (n+1)))
        (ratio β ε (ω n) * follow β ε ω n) α z‖ ≤ Real.exp (budget β η ε * α) * ‖z‖ := by
  have hx := feature_bound β η ε hb hb' hη he (state s ω n)
  have hy := feature_bound β η ε hb hb' hη he (state s ω (n+1))
  obtain ⟨hr, hru, _⟩ := ratio_bounds β ε hb hb' he (ω n)
  obtain ⟨hflo, hfhi⟩ := follow_bounds β ε hb hb' he ω n
  have hf0 : 0 ≤ follow β ε ω n := by linarith
  have hm : |ratio β ε (ω n) * follow β ε ω n| ≤ weightMax β ε := by
    unfold weightMax
    rw [abs_mul, abs_of_pos hr, abs_of_nonneg hf0]
    exact mul_le_mul hru hfhi hf0 (hr.le.trans hru)
  exact td_bounds η _ _ _ α (featureMax β η ε) (weightMax β ε) hη hx hy hm hα

end

end FrontierRL.Sample394

namespace FrontierRL.Sample394

open Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

private def tossWeight (a : ℝ) (x : Toss) : ℝ :=
  if x.1 then a / 2 else (1 - a) / 2

private theorem tossWeight_nonneg (a : ℝ) (ha : 0 < a) (ha' : a < 1) (x : Toss) :
    0 ≤ tossWeight a x := by
  unfold tossWeight
  split <;> linarith

private def tossPMF (a : ℝ) (ha : 0 < a) (ha' : a < 1) : PMF Toss :=
  PMF.ofFintype (fun x => ENNReal.ofReal (tossWeight a x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => tossWeight_nonneg a ha ha' x)]
    have h : (∑ x : Toss, tossWeight a x) = 1 := by
      simp [Fintype.sum_prod_type, tossWeight]
    rw [h, ENNReal.ofReal_one])

private theorem integral_toss (a : ℝ) (ha : 0 < a) (ha' : a < 1) (f : Toss → ℝ) :
    (∫ x, f x ∂(tossPMF a ha ha').toMeasure) = avgToss a f := by
  rw [integral_fintype f Integrable.of_finite]
  simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    tossPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (tossWeight_nonneg a ha ha' _), smul_eq_mul]
  simp [Fintype.sum_prod_type, tossWeight, avgToss]
  ring

private theorem tape_map_prefix (ν : Measure Toss) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun ω : Tape => fun i : Fin n => ω i.val) =
      Measure.pi (fun _ : Fin n => ν) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))
    (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set Toss := fun i => if hi : i < n then s ⟨i, hi⟩ else Set.univ
  have ht : (fun (ω : Tape) (i : Fin n) => ω i.val) ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range n : Set ℕ) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro h i hi
      simpa [t, hi] using h ⟨i, hi⟩
    · intro h i
      simpa [t, i.isLt] using h i.val i.isLt
  rw [ht, Measure.infinitePi_pi (fun _ : ℕ => ν)]
  · rw [← Fin.prod_univ_eq_prod_range (fun i => ν (t i))]
    apply Finset.prod_congr rfl
    intro i _
    simp [t, i.isLt]
  · intro i hi
    simpa [t, Finset.mem_range.mp hi] using hs ⟨i, Finset.mem_range.mp hi⟩

private theorem tape_prefix_integral (ν : Measure Toss) [IsProbabilityMeasure ν]
    (n : ℕ) (f : (Fin n → Toss) → ℝ) :
    (∫ ω : Tape, f (fun i => ω i.val) ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      ∫ x, f x ∂Measure.pi (fun _ : Fin n => ν) := by
  rw [← tape_map_prefix ν n, integral_map]
  · exact (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)).aemeasurable
  · exact Measurable.of_discrete.aestronglyMeasurable

private theorem tape_last_integral (ν : Measure Toss) [IsProbabilityMeasure ν]
    (n : ℕ) (f : (Fin n → Toss) → Toss → ℝ) :
    (∫ ω : Tape, f (fun i => ω i.val) (ω n) ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      ∫ x, ∫ y, f x y ∂ν ∂Measure.pi (fun _ : Fin n => ν) := by
  let g : (Fin (n + 1) → Toss) → ℝ := fun z => f (fun i => z i.castSucc) (z (Fin.last n))
  have h₁ := tape_prefix_integral ν (n + 1) g
  have h₂ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)).integral_comp'
    (fun p : Toss × (Fin n → Toss) => f p.2 p.1)
  have h₃ : (∫ z, g z ∂Measure.pi (fun _ : Fin (n + 1) => ν)) =
      ∫ p : Toss × (Fin n → Toss), f p.2 p.1 ∂ν.prod (Measure.pi (fun _ : Fin n => ν)) := by
    convert h₂ using 1
    simp [g, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
    rfl
  calc
    _ = ∫ z, g z ∂Measure.pi (fun _ : Fin (n + 1) => ν) := by simpa [g] using h₁
    _ = ∫ p : Toss × (Fin n → Toss), f p.2 p.1 ∂ν.prod (Measure.pi (fun _ : Fin n => ν)) := h₃
    _ = _ := integral_prod_symm _ Integrable.of_finite

theorem tape_exists (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ μ : Measure Tape, IsProbabilityMeasure μ ∧ TapeLaw μ a := by
  let ν := (tossPMF a ha ha').toMeasure
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  refine ⟨Measure.infinitePi (fun _ : ℕ => ν), inferInstance, ?_⟩
  intro n f
  rw [tape_last_integral ν n f, tape_prefix_integral ν n (fun x => avgToss a (f x))]
  congr 1 with x
  exact integral_toss a ha ha' (f x)

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

noncomputable section

def behavior (β ε : ℝ) (s t : Toss) : ℝ :=
  (if s.1 = t.1 then 1-flipProb β ε else flipProb β ε) / 2

def target (β ε : ℝ) (s t : Toss) : ℝ :=
  (if s.1 = t.1 then 1-flipProb β ε else flipProb β ε) *
    (if t.2 then side β ε else 1-side β ε)

theorem full_policies (β ε : ℝ) (hb : 0 < β) (hb' : β < 1) (he : 0 < ε) (s : Toss) :
    (∑ t : Toss, behavior β ε s t) = 1 ∧
    (∑ t : Toss, target β ε s t) = 1 ∧
    (∀ t : Toss, 0 < behavior β ε s t ∧ 0 < target β ε s t ∧
      target β ε s t / behavior β ε s t = ratio β ε t) ∧
    ∀ f : Toss → ℝ, avgToss (flipProb β ε) (fun x => f (advance s x)) =
      ∑ t : Toss, behavior β ε s t * f t := by
  obtain ⟨hoff, hoffupper, _⟩ := offset_bounds β ε hb hb' he
  obtain ⟨hflip, hflipupper⟩ := flip_bounds β ε hb hb' he
  have hside : 0 < side β ε ∧ side β ε < 1 := by
    unfold side
    constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases s with ⟨sign, bit⟩
    cases sign <;> simp [behavior, Fintype.sum_prod_type]
  · rcases s with ⟨sign, bit⟩
    cases sign <;> simp [target, Fintype.sum_prod_type] <;> ring
  · intro t
    have hsign : 0 < (if s.1 = t.1 then 1-flipProb β ε else flipProb β ε) := by
      split <;> linarith
    have hbit : 0 < (if t.2 then side β ε else 1-side β ε) := by
      split <;> linarith [hside.1, hside.2]
    have hbehavior : 0 < behavior β ε s t := by
      unfold behavior
      exact div_pos hsign (by norm_num)
    have htarget : 0 < target β ε s t := by
      unfold target
      exact mul_pos hsign hbit
    refine ⟨hbehavior, htarget, (div_eq_iff hbehavior.ne').2 ?_⟩
    have hbitratio : (if t.2 then side β ε else 1-side β ε) = ratio β ε t / 2 := by
      rcases t with ⟨sign, bit⟩
      cases bit <;> simp [ratio, digit, side] <;> ring
    unfold target behavior
    rw [hbitratio]
    ring
  · intro f
    rcases s with ⟨sign, bit⟩
    cases sign <;> simp [avgToss, behavior, advance, Fintype.sum_prod_type] <;> ring

theorem state_action_ratio (β ε : ℝ) (s x : Toss) :
    ratio β ε (advance s x) = ratio β ε x := rfl

theorem nonconstant (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η) (he : 0 < ε) :
    ∀ c w : ℝ, (∀ s, w * feature β η ε s = c) → w = 0 ∧ c = 0 := by
  intro c w hw
  have hscale := scale_pos β η ε hb hb' hη he
  have hplus := hw (false, false)
  have hminus := hw (true, false)
  simp [feature, digit] at hplus hminus
  have hzero : w * scale β η ε = 0 := by linarith
  have hwzero : w = 0 := (mul_eq_zero.mp hzero).resolve_right hscale.ne'
  exact ⟨hwzero, by simpa [hwzero] using hplus.symm⟩

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

noncomputable section

private theorem step_width_average (β η ε : ℝ) (s : Toss) (f : ℝ) :
    avgToss (flipProb β ε) (stepWidth β η ε s f) = f * driftAt β η ε (digit s.2) := by
  rcases s with ⟨sign,bit⟩
  cases sign <;> cases bit <;>
    norm_num [avgToss,stepWidth,width,feature,advance,ratio,digit,driftAt,side] <;> ring

private theorem next_potential_average (β η ε : ℝ) (s : Toss) (f : ℝ) :
    avgToss (flipProb β ε) (fun x =>
      potential β η ε (advance s x) (1+β*ratio β ε x*f)) =
      (hBit β η ε false + hBit β η ε true)/2 + β*f *
        ((1-side β ε)*hBit β η ε false + side β ε*hBit β η ε true) := by
  norm_num [avgToss,potential,advance,ratio,digit,side]
  ring

private theorem fair_hBit_average (β η ε : ℝ) (hb' : β < 1) :
    (hBit β η ε false + hBit β η ε true)/2 = drift β η ε := by
  have hne : 1-β ≠ 0 := (sub_pos.mpr hb').ne'
  norm_num [hBit,drift,digit,side]
  field_simp
  ring

theorem centered_zero (β η ε : ℝ) (hb' : β < 1) (s : Toss) (f : ℝ) :
    avgToss (flipProb β ε) (centered β η ε s f) = 0 := by
  have hne : 1-β ≠ 0 := (sub_pos.mpr hb').ne'
  have hsplit : avgToss (flipProb β ε) (centered β η ε s f) =
      avgToss (flipProb β ε) (stepWidth β η ε s f) - drift β η ε +
        avgToss (flipProb β ε) (fun x =>
          potential β η ε (advance s x) (1+β*ratio β ε x*f)) - potential β η ε s f := by
    simp only [avgToss,centered]
    ring
  rw [hsplit,step_width_average,next_potential_average,fair_hBit_average β η ε hb']
  norm_num [potential,hBit,digit,side]
  field_simp
  ring

end

end FrontierRL.Sample394

namespace FrontierRL.Sample394

open Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

private def noiseSum {Ω : Type} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, Y i ω

private theorem noise_integrable_bound {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ}
    (hm : Measurable f) (hb : ∀ ω, |f ω| ≤ B) : Integrable f P := by
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := B) ?_⟩
  exact ae_of_all P (fun ω => by simpa [Real.norm_eq_abs] using hb ω)

private theorem noise_prod_integrable {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (C : ℝ)
    (hC : 0 < C) (hm : ∀ i, Measurable (Y i)) (hb : ∀ i ω, |Y i ω| ≤ C)
    (i j : ℕ) : Integrable (fun ω => Y i ω * Y j ω) P := by
  apply noise_integrable_bound P ((hm i).mul (hm j)) (B := C^2)
  intro ω
  rw [abs_mul, pow_two]
  exact mul_le_mul (hb i ω) (hb j ω) (abs_nonneg _) hC.le

private theorem noise_sum_sq_integrable {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (C : ℝ)
    (hC : 0 < C) (hm : ∀ i, Measurable (Y i)) (hb : ∀ i ω, |Y i ω| ≤ C)
    (n : ℕ) : Integrable (fun ω => (noiseSum Y n ω)^2) P := by
  have he : (fun ω => (noiseSum Y n ω)^2) =
      (fun ω => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Y i ω * Y j ω) := by
    funext ω
    unfold noiseSum
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [he]
  apply integrable_finset_sum
  intro i _
  exact integrable_finset_sum _ (fun j _ => noise_prod_integrable P Y C hC hm hb i j)

private theorem noise_second_moment {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (C : ℝ)
    (hC : 0 < C) (hm : ∀ i, Measurable (Y i)) (hb : ∀ i ω, |Y i ω| ≤ C)
    (ho : ∀ i j : ℕ, i < j → (∫ ω, Y i ω * Y j ω ∂P) = 0) (n : ℕ) :
    (∫ ω, (noiseSum Y n ω)^2 ∂P) ≤ (n:ℝ) * C^2 := by
  have hint := noise_prod_integrable P Y C hC hm hb
  have hz (i j : ℕ) (hij : i ≠ j) : (∫ ω, Y i ω * Y j ω ∂P) = 0 := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact ho i j hij
    · simpa only [mul_comm] using ho j i hji
  calc
    (∫ ω, (noiseSum Y n ω)^2 ∂P) =
        ∫ ω, (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Y i ω * Y j ω) ∂P := by
      congr 1
      funext ω
      unfold noiseSum
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∫ ω, Y i ω * Y j ω ∂P := by
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finset_sum _ (fun j _ => hint i j)
    _ = ∑ i ∈ Finset.range n, ∫ ω, Y i ω * Y i ω ∂P := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        exact hz i j (Ne.symm hj)
      · exact fun hn => False.elim (hn hi)
    _ ≤ ∑ _i ∈ Finset.range n, C^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hmono (ω : Ω) : Y i ω * Y i ω ≤ C^2 := by
        rw [← pow_two, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb i ω) 2
      simpa using integral_mono (hint i i) (integrable_const (C^2)) hmono
    _ = (n:ℝ)*C^2 := by simp

private theorem noise_square_eventually {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (C : ℝ)
    (hC : 0 < C) (hm : ∀ i, Measurable (Y i)) (hb : ∀ i ω, |Y i ω| ≤ C)
    (ho : ∀ i j : ℕ, i < j → (∫ ω, Y i ω * Y j ω ∂P) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, |noiseSum Y (k^2) ω| < ε * (k:ℝ)^2 := by
  let bad : ℕ → Set Ω := fun k => if k = 0 then ∅ else
    {ω | ε * (k:ℝ)^2 ≤ |noiseSum Y (k^2) ω|}
  have hbound (k : ℕ) : P (bad k) ≤ ENNReal.ofReal ((C^2/ε^2) * ((k:ℝ)^2)⁻¹) := by
    by_cases hk : k = 0
    · subst k
      simp [bad]
    have hkpos : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hden : 0 < (ε * (k:ℝ)^2)^2 := by positivity
    have hfi := (noise_sum_sq_integrable P Y C hC hm hb (k^2)).div_const ((ε*(k:ℝ)^2)^2)
    have hnonneg : 0 ≤ᵐ[P] (fun ω => (noiseSum Y (k^2) ω)^2 / (ε*(k:ℝ)^2)^2) :=
      ae_of_all P (fun _ => by dsimp; positivity)
    have hmass : P (bad k) ≤ ENNReal.ofReal
        (∫ ω, (noiseSum Y (k^2) ω)^2 / (ε*(k:ℝ)^2)^2 ∂P) := by
      apply hfi.measure_le_integral hnonneg
      intro ω hω
      simp only [bad, if_neg hk, Set.mem_setOf_eq] at hω
      rw [le_div_iff₀ hden, one_mul, ← sq_abs (noiseSum Y (k^2) ω)]
      exact pow_le_pow_left₀ (by positivity) hω 2
    refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_div]
    calc
      (∫ ω, (noiseSum Y (k^2) ω)^2 ∂P) / (ε * (k:ℝ)^2)^2 ≤
          (((k^2 : ℕ):ℝ) * C^2) / (ε * (k:ℝ)^2)^2 :=
        div_le_div_of_nonneg_right (noise_second_moment P Y C hC hm hb ho (k^2)) hden.le
      _ = C^2/ε^2 * ((k:ℝ)^2)⁻¹ := by
        push_cast
        field_simp
  have hgeo : Summable (fun k : ℕ => ((k:ℝ)^2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have hsum : (∑' k, P (bad k)) ≠ ∞ :=
    ne_top_of_le_ne_top (hgeo.mul_left (C^2/ε^2)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hbound)
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with k hk hk1
  simpa only [bad, if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt hk1)), Set.mem_setOf_eq,
    not_le] using hk

-- The additional summands between two sample sizes are bounded pathwise.
private theorem noise_sum_gap {Ω : Type} (Y : ℕ → Ω → ℝ) (C : ℝ)
    (hb : ∀ i ω, |Y i ω| ≤ C) (ω : Ω) (n m : ℕ) (h : n ≤ m) :
    |noiseSum Y m ω - noiseSum Y n ω| ≤ ((m-n:ℕ):ℝ)*C := by
  have he : noiseSum Y m ω - noiseSum Y n ω =
      ∑ i ∈ Finset.range (m-n), Y (n+i) ω := by
    unfold noiseSum
    have hs := Finset.sum_range_add (fun i => Y i ω) n (m-n)
    rw [Nat.add_sub_of_le h] at hs
    rw [hs]
    ring
  rw [he]
  calc
    |∑ i ∈ Finset.range (m-n), Y (n+i) ω| ≤
        ∑ i ∈ Finset.range (m-n), |Y (n+i) ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (m-n), C := Finset.sum_le_sum (fun i _ => hb (n+i) ω)
    _ = ((m-n:ℕ):ℝ)*C := by simp

-- The strong law for bounded uncorrelated random variables. No independence
-- or martingale hypotheses are needed in addition to the off-diagonal moments.
theorem orthogonal_slln {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (C : ℝ) (hC : 0 < C) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i ω, |Y i ω| ≤ C)
    (ho : ∀ i j : ℕ, i < j → (∫ ω, Y i ω * Y j ω ∂P) = 0) :
    ∀ᵐ ω ∂P, timeAverage (fun i => Y i ω) 0 := by
  have hsq : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
      |noiseSum Y (k^2) ω| < (1/((j:ℝ)+1)) * (k:ℝ)^2 :=
    ae_all_iff.mpr (fun j => noise_square_eventually P Y C hC hm hb ho _ (by positivity))
  filter_upwards [hsq] with ω hω
  unfold timeAverage
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (2/ε)
  have hjε : 1/((j:ℝ)+1) < ε/2 := by
    have h := (div_lt_iff₀ hε).mp hj
    apply (div_lt_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
    nlinarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hω j)
  obtain ⟨L, hL⟩ := exists_nat_gt (4*C/ε)
  let Q := max 1 (max L M)
  refine ⟨Q^2, ?_⟩
  intro n hn
  let k := Nat.sqrt n
  have hkQ : Q ≤ k := Nat.le_sqrt.mpr (by simpa [pow_two] using hn)
  have hkM : M ≤ k := (le_max_right L M).trans ((le_max_right 1 _).trans hkQ)
  have hkL : L ≤ k := (le_max_left L M).trans ((le_max_right 1 _).trans hkQ)
  have hk1 : 1 ≤ k := (le_max_left 1 (max L M)).trans hkQ
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk1
  have hkn : k^2 ≤ n := Nat.sqrt_le' n
  have hknR : (k:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hkn
  have hkGap : (n:ℝ) ≤ (k:ℝ)^2 + 2*(k:ℝ) := by
    have hs : n ≤ k*k+k+k := Nat.sqrt_le_add n
    have ht : n ≤ k^2+2*k := by rw [pow_two]; omega
    exact_mod_cast ht
  have hnpos : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hknR
  have hgap := noise_sum_gap Y C hb ω (k^2) n hkn
  have hgap' : |noiseSum Y n ω - noiseSum Y (k^2) ω| ≤ 2*(k:ℝ)*C := by
    rw [Nat.cast_sub hkn, Nat.cast_pow] at hgap
    exact hgap.trans (mul_le_mul_of_nonneg_right (by linarith) hC.le)
  have hεk : 2*(k:ℝ)*C ≤ (ε/2)*(k:ℝ)^2 := by
    have hLK : (L:ℝ) ≤ k := by exact_mod_cast hkL
    have ha := (div_lt_iff₀ hε).mp (hL.trans_le hLK)
    nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr ha.le)]
  have hs := hM k hkM
  have hs' : |noiseSum Y (k^2) ω| < (ε/2)*(k:ℝ)^2 :=
    hs.trans (mul_lt_mul_of_pos_right hjε (by positivity))
  have hsmall : |noiseSum Y n ω| < ε * (n:ℝ) := by
    calc
      |noiseSum Y n ω| ≤ |noiseSum Y (k^2) ω| +
          |noiseSum Y n ω - noiseSum Y (k^2) ω| := by
        convert abs_add_le (noiseSum Y (k^2) ω) (noiseSum Y n ω - noiseSum Y (k^2) ω) using 2; ring
      _ < (ε/2)*(k:ℝ)^2 + 2*(k:ℝ)*C := add_lt_add_of_lt_of_le hs' hgap'
      _ ≤ ε * (n:ℝ) := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hknR)]
  change dist (noiseSum Y n ω / (n:ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  exact hsmall

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

private def extendToss (n : ℕ) (p : Fin n → Toss) : Tape :=
  fun i => if hi : i < n then p ⟨i, hi⟩ else (false, false)

private theorem extendToss_agrees (n : ℕ) (ω : Tape) (i : ℕ) (hi : i < n) :
    extendToss n (fun j => ω j.val) i = ω i := by
  simp [extendToss, hi]

-- Prefix functions factor through a finite discrete product.
theorem prefix_measurable {X : Type} [MeasurableSpace X] (f : Tape → X)
    (n : ℕ) (h : Prefix f n) : Measurable f := by
  let project : Tape → (Fin n → Toss) := fun ω i => ω i.val
  have hp : Measurable project := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  have he : Measurable (fun p : Fin n → Toss => f (extendToss n p)) :=
    measurable_of_countable _
  have hf : f = (fun p : Fin n → Toss => f (extendToss n p)) ∘ project := by
    funext ω
    exact h ω (extendToss n (project ω)) (fun i hi => (extendToss_agrees n ω i hi).symm)
  rw [hf]
  exact he.comp hp

private theorem centered_update_agrees (n : ℕ) (ω : Tape) (i : ℕ) (hi : i < n+1) :
    Function.update (extendToss n (fun j => ω j.val)) n (ω n) i = ω i := by
  by_cases h : i = n
  · subst i
    simp
  have hil : i < n := by omega
  rw [Function.update_of_ne h, extendToss_agrees n ω i hil]

-- A fresh centered term is orthogonal to each strictly earlier term under TapeLaw.
theorem centered_average (μ : Measure Tape) [IsProbabilityMeasure μ] (a : ℝ)
    (hμ : TapeLaw μ a) (Y : ℕ → Tape → ℝ) (C : ℝ) (hC : 0 < C)
    (hp : ∀ i, Prefix (Y i) (i+1)) (hb : ∀ i ω, |Y i ω| ≤ C)
    (hz : ∀ i ω, avgToss a (fun x => Y i (Function.update ω i x)) = 0) :
    ∀ᵐ ω ∂μ, timeAverage (fun i => Y i ω) 0 := by
  apply orthogonal_slln μ Y C hC (fun i => prefix_measurable _ _ (hp i)) hb
  intro i j hij
  let F : (Fin j → Toss) → Toss → ℝ := fun p x =>
    Y i (Function.update (extendToss j p) j x) *
    Y j (Function.update (extendToss j p) j x)
  have hprod (ω : Tape) : F (fun k => ω k.val) (ω j) = Y i ω * Y j ω := by
    dsimp [F]
    rw [hp i _ ω (fun k hk => centered_update_agrees j ω k (by omega)),
      hp j _ ω (centered_update_agrees j ω)]
  have havg (p : Fin j → Toss) : avgToss a (F p) = 0 := by
    have hi (x : Toss) : Y i (Function.update (extendToss j p) j x) =
        Y i (extendToss j p) := by
      apply hp i
      intro k hk
      exact Function.update_of_ne (by omega) _ _
    have he : F p = fun x => Y i (extendToss j p) * Y j (Function.update (extendToss j p) j x) := by
      funext x
      dsimp [F]
      rw [hi x]
    rw [he]
    have hscale : avgToss a (fun x => Y i (extendToss j p) *
        Y j (Function.update (extendToss j p) j x)) =
        Y i (extendToss j p) * avgToss a (fun x => Y j (Function.update (extendToss j p) j x)) := by
      unfold avgToss
      ring
    rw [hscale, hz j (extendToss j p), mul_zero]
  calc
    (∫ ω, Y i ω * Y j ω ∂μ) = ∫ ω, F (fun k => ω k.val) (ω j) ∂μ := by
      simp_rw [hprod]
    _ = ∫ ω, avgToss a (F (fun k => ω k.val)) ∂μ := hμ j F
    _ = 0 := by simp_rw [havg, integral_zero]

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

theorem state_prefix (s : Toss) (n : ℕ) : Prefix (fun ω => state s ω n) n := by
  induction n with
  | zero => intro ω ω' _; rfl
  | succ n ih =>
    intro ω ω' h
    simp only [state]
    have hpast := ih ω ω' (fun i hi => h i (by omega))
    change state s ω n = state s ω' n at hpast
    rw [hpast, h n (by omega)]

theorem follow_prefix (β ε : ℝ) (n : ℕ) : Prefix (fun ω => follow β ε ω n) n := by
  induction n with
  | zero => intro ω ω' _; rfl
  | succ n ih =>
    intro ω ω' h
    simp only [follow]
    have hpast := ih ω ω' (fun i hi => h i (by omega))
    change follow β ε ω n = follow β ε ω' n at hpast
    rw [hpast, h n (by omega)]

private theorem transfer_bounded_div {f : ℕ → ℝ} (B : ℝ) (h : ∀ n, |f n| ≤ B) :
    Tendsto (fun n => f n / (n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (B/ε)
  refine ⟨max 1 N, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn1
  have hNn : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_max_right 1 N).trans hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have hlt := (div_lt_iff₀ hε).mp (hN.trans_le hNn)
  exact (h n).trans_lt (by simpa [mul_comm] using hlt)

private theorem transfer_averages {W D U : ℕ → ℝ} (c B : ℝ)
    (hU : ∀ n, |U n| ≤ B) (hstep : ∀ n, D n = W n - c + U (n+1) - U n)
    (hD : timeAverage D 0) : timeAverage W c := by
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, D i =
      (∑ i ∈ Finset.range n, W i) - (n:ℝ)*c + U n - U 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hstep n, Nat.cast_succ]
      ring
  have hUlim : Tendsto (fun n => U n/(n:ℝ)) atTop (𝓝 0) := transfer_bounded_div B hU
  have hU0lim : Tendsto (fun n : ℕ => U 0/(n:ℝ)) atTop (𝓝 0) :=
    transfer_bounded_div B (fun _ => hU 0)
  unfold timeAverage at hD ⊢
  have hlim := (hD.add (tendsto_const_nhds (x := c)) |>.sub hUlim).add hU0lim
  simp only [zero_add, sub_zero, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  rw [hsum]
  field_simp
  ring

theorem sampled_average (μ : Measure Tape) [IsProbabilityMeasure μ] (β η ε : ℝ) (s : Toss)
    (hμ : TapeLaw μ (flipProb β ε))
    (hz : ∀ t f, avgToss (flipProb β ε) (centered β η ε t f) = 0)
    (hW : ∀ ω n, |widthAt β η ε s ω n| ≤ budget β η ε) (B : ℝ)
    (hB : ∀ (ω : Tape) (n : ℕ), |potential β η ε (state s ω n) (follow β ε ω n)| ≤ B) :
    ∀ᵐ ω ∂μ, timeAverage (widthAt β η ε s ω) (drift β η ε) := by
  let Y : ℕ → Tape → ℝ := fun n ω =>
    centered β η ε (state s ω n) (follow β ε ω n) (ω n)
  let U : Tape → ℕ → ℝ := fun ω n =>
    potential β η ε (state s ω n) (follow β ε ω n)
  have hstep (ω : Tape) (n : ℕ) : Y n ω =
      widthAt β η ε s ω n - drift β η ε + U ω (n+1) - U ω n := by rfl
  have hpre (n : ℕ) : Prefix (Y n) (n+1) := by
    intro ω ω' h
    have hn (k : ℕ) (hk : k < n) : ω k = ω' k := h k (by omega)
    dsimp [Y]
    have hs : state s ω n = state s ω' n := state_prefix s n ω ω' hn
    have hf : follow β ε ω n = follow β ε ω' n := follow_prefix β ε n ω ω' hn
    rw [hs, hf, h n (by omega)]
  have hcent (n : ℕ) (ω : Tape) :
      avgToss (flipProb β ε) (fun x => Y n (Function.update ω n x)) = 0 := by
    have he : (fun x => Y n (Function.update ω n x)) =
        centered β η ε (state s ω n) (follow β ε ω n) := by
      funext x
      have hn (k : ℕ) (hk : k < n) : Function.update ω n x k = ω k :=
        Function.update_of_ne (by omega) _ _
      dsimp [Y]
      have hs : state s (Function.update ω n x) n = state s ω n := state_prefix s n _ ω hn
      have hf : follow β ε (Function.update ω n x) n = follow β ε ω n :=
        follow_prefix β ε n _ ω hn
      rw [hs, hf, Function.update_self]
    rw [he]
    exact hz _ _
  let C := |budget β η ε| + |drift β η ε| + 2*|B|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hY (n : ℕ) (ω : Tape) : |Y n ω| ≤ C := by
    rw [hstep]
    have h1 := abs_sub_le (widthAt β η ε s ω n - drift β η ε + U ω (n+1)) 0 (U ω n)
    rw [sub_zero, zero_sub, abs_neg] at h1
    have h2 := abs_add_le (widthAt β η ε s ω n - drift β η ε) (U ω (n+1))
    have h3 := abs_sub_le (widthAt β η ε s ω n) 0 (drift β η ε)
    rw [sub_zero, zero_sub, abs_neg] at h3
    have hu₀ : |U ω n| ≤ B := hB ω n
    have hu₁ : |U ω (n+1)| ≤ B := hB ω (n+1)
    dsimp [C]
    linarith [hW ω n, hu₀, hu₁, le_abs_self (budget β η ε), le_abs_self B]
  have hAvg := centered_average μ (flipProb β ε) hμ Y C hC hpre hY hcent
  filter_upwards [hAvg] with ω hω
  exact transfer_averages (drift β η ε) B (hB ω) (hstep ω) hω

end

end FrontierRL.Sample394

namespace FrontierRL.Sample394

open Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

-- A positive determinant gives an exact change of volume for a ball preimage.
private theorem area_preimage_bound (P : V →ₗ[ℝ] V) (a b r : ℝ)
    (hd : Real.exp (2*b*a) ≤ P.det) :
    volume (P ⁻¹' Metric.closedBall 0 (Real.exp (r*a))) ≤
      ENNReal.ofReal (4 * Real.exp ((2*r-2*b)*a)) := by
  have hp : 0 < P.det := (Real.exp_pos _).trans_le hd
  rw [Measure.addHaar_preimage_linearMap volume hp.ne',
    Real.volume_pi_closedBall _ (Real.exp_pos _).le]
  simp only [Fintype.card_fin, abs_of_pos (inv_pos.mpr hp)]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  apply ENNReal.ofReal_le_ofReal
  have hinv : P.det⁻¹ ≤ (Real.exp (2*b*a))⁻¹ :=
    (inv_le_inv₀ hp (Real.exp_pos _)).mpr hd
  calc
    P.det⁻¹ * (2 * Real.exp (r*a))^2 ≤
        (Real.exp (2*b*a))⁻¹ * (2 * Real.exp (r*a))^2 :=
      mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = 4 * Real.exp ((2*r-2*b)*a) := by
      rw [← Real.exp_neg]
      rw [show (2 * Real.exp (r*a))^2 = 4 * (Real.exp (r*a) * Real.exp (r*a)) by ring]
      rw [← Real.exp_add, ← mul_left_comm, ← Real.exp_add]
      congr 2
      ring

private theorem area_geometric_summable (b r : ℝ) (hr : r < b) :
    Summable (fun n : ℕ => 4 * Real.exp ((2*r-2*b)*(n:ℝ))) := by
  have hneg : 2*r-2*b < 0 := by linarith
  have hg : Summable (fun n : ℕ => (Real.exp (2*r-2*b))^n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hneg)
  convert hg.mul_left 4 using 1
  ext n
  rw [← Real.exp_nat_mul, mul_comm (2*r-2*b) (n:ℝ)]

-- Outside a Lebesgue null set, the expanding images exceed every fixed lower
-- exponential rate strictly below the half-determinant rate.
theorem area_ae (P : ℕ → V →ₗ[ℝ] V) (A : ℕ → ℝ) (b r : ℝ)
    (hr : r < b) (hA : ∀ n : ℕ, (n:ℝ) ≤ A n)
    (hD : Faster A (fun n => (P n).det) (2*b)) :
    ∀ᵐ z ∂(volume : Measure V), Faster A (fun n => ‖P n z‖) r := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hD
  let bad : ℕ → Set V := fun n => if N ≤ n then
    P n ⁻¹' Metric.closedBall 0 (Real.exp (r * A n)) else ∅
  have hbound (n : ℕ) : volume (bad n) ≤
      ENNReal.ofReal (4 * Real.exp ((2*r-2*b)*(n:ℝ))) := by
    by_cases hn : N ≤ n
    · simp only [bad, if_pos hn]
      refine (area_preimage_bound (P n) (A n) b r (hN n hn)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hh : 0 ≤ 2*b - 2*r := by linarith
      have hmul : (2*r-2*b)*A n ≤ (2*r-2*b)*(n:ℝ) := by
        nlinarith [mul_nonneg hh (sub_nonneg.mpr (hA n))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (by norm_num)
    · simp [bad, hn]
  have hsum : (∑' n, volume (bad n)) ≠ ∞ :=
    ne_top_of_le_ne_top (area_geometric_summable b r hr).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hbound)
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with z hz
  unfold Faster
  filter_upwards [hz, eventually_ge_atTop N] with n hn hlarge
  simp only [bad, if_pos hlarge, Set.mem_preimage, Metric.mem_closedBall,
    dist_eq_norm, sub_zero, not_le] at hn
  exact hn.le

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

noncomputable def hit (A : ℕ → ℝ) (j : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, (j : ℝ) ≤ A n then Nat.find h else 0

private theorem hit_exists (A : ℕ → ℝ) (hd : Tendsto A atTop atTop) (j : ℕ) :
    ∃ n, (j : ℝ) ≤ A n :=
  (tendsto_atTop.mp hd (j : ℝ)).exists

theorem hit_lower (A : ℕ → ℝ) (hd : Tendsto A atTop atTop) (j : ℕ) :
    (j : ℝ) ≤ A (hit A j) := by
  classical
  have h := hit_exists A hd j
  unfold hit
  rw [dif_pos h]
  exact Nat.find_spec h

private theorem hit_before (A : ℕ → ℝ) (hd : Tendsto A atTop atTop)
    (j n : ℕ) (hn : n < hit A j) : A n < (j : ℝ) := by
  classical
  have h := hit_exists A hd j
  have hfind : n < Nat.find h := by simpa only [hit, dif_pos h] using hn
  exact lt_of_not_ge (Nat.find_min h hfind)

theorem hit_tendsto (A : ℕ → ℝ) (hd : Tendsto A atTop atTop) :
    Tendsto (hit A) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  induction N with
  | zero => exact Eventually.of_forall (fun j => Nat.zero_le (hit A j))
  | succ N ih =>
    obtain ⟨J, hJ⟩ := exists_nat_gt (A N)
    filter_upwards [ih, eventually_ge_atTop J] with j hj hjJ
    have hj' : (J : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hjJ
    have hlow := hit_lower A hd j
    have hne : N ≠ hit A j := by
      intro heq
      rw [← heq] at hlow
      linarith
    exact Nat.succ_le_iff.mpr (Nat.lt_of_le_of_ne hj hne)

private theorem growth_upper (A s : ℕ → ℝ) (K : ℝ)
    (hg : ∀ n, s (n+1) ≤ Real.exp (K*(A (n+1) - A n)) * s n)
    (n m : ℕ) (hnm : n ≤ m) : s m ≤ Real.exp (K * (A m - A n)) * s n := by
  refine Nat.le_induction ?_ ?_ m hnm
  · simp
  · intro k _ ih
    calc
      s (k+1) ≤ Real.exp (K * (A (k+1) - A k)) * s k := hg k
      _ ≤ Real.exp (K * (A (k+1) - A k)) * (Real.exp (K * (A k - A n)) * s n) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = Real.exp (K * (A (k+1) - A n)) * s n := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem interpolate (A s : ℕ → ℝ) (K r b : ℝ) (hK : 0 < K) (hr : 0 < r)
    (hb : r < b) (hd : Tendsto A atTop atTop) (hm : Monotone A)
    (hu : ∀ n, A (n+1) ≤ A n + 1)
    (hg : ∀ n, s (n+1) ≤ Real.exp (K*(A (n+1) - A n)) * s n)
    (hs : Faster (A ∘ hit A) (s ∘ hit A) b) : Faster A s r := by
  unfold Faster at hs ⊢
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hs
  have hbr : 0 < b - r := sub_pos.mpr hb
  have hbpos : 0 < b := hr.trans hb
  filter_upwards [tendsto_atTop.mp hd (J : ℝ), tendsto_atTop.mp hd 0,
    tendsto_atTop.mp hd (2*K/(b-r))] with n hnJ hn0 hsize
  let j : ℕ := ⌊A n⌋₊ + 1
  have hjcast : (j : ℝ) = (⌊A n⌋₊ : ℝ) + 1 := by simp [j]
  have hnj : A n < (j : ℝ) := by
    rw [hjcast]
    exact Nat.lt_floor_add_one (A n)
  have hjn : (j : ℝ) ≤ A n + 1 := by
    rw [hjcast]
    linarith [Nat.floor_le hn0]
  have hjJ : J ≤ j := Nat.cast_le.mp (hnJ.trans hnj.le)
  have hnhit : n < hit A j := by
    by_contra! hc
    exact (not_le_of_gt hnj) ((hit_lower A hd j).trans (hm hc))
  have hcost : A (hit A j) < A n + 2 := by
    have hpos : 0 < hit A j := (Nat.zero_le n).trans_lt hnhit
    obtain ⟨m, heq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hmhit : m < hit A j := by rw [heq]; exact Nat.lt_succ_self m
    have hmj := hit_before A hd j m hmhit
    rw [heq]
    have hstep := hu m
    linarith
  have hmon := hm hnhit.le
  have hgap : 2*K ≤ (b-r)*A n := by
    calc
      2*K ≤ A n * (b-r) := (div_le_iff₀ hbr).mp hsize
      _ = (b-r)*A n := mul_comm _ _
  have he : K*(A (hit A j) - A n) + r*A n ≤ b*A (hit A j) := by
    have hcost' : K*(A (hit A j) - A n) ≤ K*2 := by
      exact mul_le_mul_of_nonneg_left (by linarith) hK.le
    have hmono' : b*A n ≤ b*A (hit A j) := mul_le_mul_of_nonneg_left hmon hbpos.le
    linarith
  have hthread : Real.exp (K*(A (hit A j) - A n)) * Real.exp (r*A n) ≤ s (hit A j) := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr he).trans (hJ j hjJ)
  have hbound := growth_upper A s K hg n (hit A j) hnhit.le
  exact le_of_mul_le_mul_left (hthread.trans hbound) (Real.exp_pos _)

end

end FrontierRL.Sample394

namespace FrontierRL.Sample394

open Filter Topology

noncomputable section

private theorem log_quad_lower (x : ℝ) (hx : |x| ≤ 1/2) :
    x - x^2 ≤ Real.log (1+x) := by
  let f : ℝ → ℝ := fun y => Real.log (1+y) - y + y^2
  have hder (y : ℝ) (hy : -1/2 ≤ y) :
      HasDerivAt f (1/(1+y) - 1 + 2*y) y := by
    have hne : 1+y ≠ 0 := by linarith
    have hi : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
    have hlog := (hi.const_add 1).log hne
    convert (hlog.sub hi).add (hi.pow 2) using 1
    simp
  have hform (y : ℝ) (hy : -1/2 ≤ y) :
      1/(1+y)-1+2*y = y*(1+2*y)/(1+y) := by
    have hne : 1+y ≠ 0 := by linarith
    field_simp
    ring
  have hleft : AntitoneOn f (Set.Icc (-1/2:ℝ) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro y hy
      exact (hder y hy.1).continuousAt.continuousWithinAt
    · intro y hy
      exact (hder y (interior_subset hy).1).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc (-1/2:ℝ) 0 := interior_subset hy
      rw [(hder y hy'.1).deriv, hform y hy'.1]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hy'.2 (by linarith [hy'.1])) (by linarith [hy'.1])
  have hright : MonotoneOn f (Set.Icc 0 (1/2:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hder y (by linarith [hy.1])).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc 0 (1/2:ℝ) := interior_subset hy
      exact (hder y (by linarith [hy'.1])).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc 0 (1/2:ℝ) := interior_subset hy
      have hylo : -1/2 ≤ y := by linarith [hy'.1]
      rw [(hder y hylo).deriv, hform y hylo]
      exact div_nonneg (mul_nonneg hy'.1 (by linarith [hy'.1])) (by linarith [hy'.1])
  have hfx : f 0 ≤ f x := by
    rcases le_total x 0 with h | h
    · exact hleft ⟨by linarith [(abs_le.mp hx).1],h⟩ (by norm_num) h
    · exact hright (by norm_num) ⟨h,(abs_le.mp hx).2⟩ h
  dsimp [f] at hfx
  norm_num at hfx
  linarith

private theorem weighted_above (α W : ℕ → ℝ) (c q : ℝ)
    (ha : ∀ i, 0 < α i) (hm : Antitone α)
    (hd : Tendsto (clock α) atTop atTop) (hw : timeAverage W c) (hq : q < c) :
    ∀ᶠ n in atTop, q * clock α n ≤ ∑ i ∈ Finset.range n, α i * W i := by
  let v := (q+c)/2
  have hqv : q < v := by dsimp [v]; linarith
  have hvc : v < c := by dsimp [v]; linarith
  let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, (W i - v)
  let D : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, α i * (W i - v)
  have hS (n : ℕ) : S n = (∑ i ∈ Finset.range n, W i) - (n:ℝ)*v := by
    simp [S, Finset.sum_sub_distrib, nsmul_eq_mul]
  have hD (n : ℕ) : D n = (∑ i ∈ Finset.range n, α i * W i) - v * clock α n := by
    simp_rw [D, mul_sub, Finset.sum_sub_distrib, clock, mul_comm _ v, Finset.mul_sum]
  have ht : ∀ᶠ n in atTop, v ≤ (∑ i ∈ Finset.range n, W i) / (n:ℝ) := hw.eventually_const_le hvc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.and (eventually_ge_atTop (1:ℕ)))
  have htail (n : ℕ) (hn : N ≤ n) : 0 ≤ S n := by
    obtain ⟨hav,hn1⟩ := hN n hn
    have hnpos : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    have hh := (le_div_iff₀ hnpos).mp hav
    rw [hS]
    nlinarith [hh]
  let C := ∑ n ∈ Finset.range N, |S n|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun n _ => abs_nonneg (S n))
  have hprefix (n : ℕ) : 0 ≤ S n + C := by
    by_cases hn : N ≤ n
    · linarith [htail n hn]
    · have hle : |S n| ≤ C := Finset.single_le_sum (fun i _ => abs_nonneg (S i)) (Finset.mem_range.mpr (by omega))
      linarith [neg_abs_le (S n)]
  have hAbel (n : ℕ) : α n * (S n + C) - C * α 0 ≤ D n := by
    induction n with
    | zero => simp [S, D, mul_comm]
    | succ n ih =>
      have hstep : S (n+1) = S n + (W n-v) := Finset.sum_range_succ _ _
      have hdstep : D (n+1) = D n + α n*(W n-v) := Finset.sum_range_succ _ _
      have hmono := mul_le_mul_of_nonneg_right (hm (Nat.le_succ n)) (hprefix (n+1))
      rw [hstep] at hmono ⊢
      rw [hdstep]
      linarith [hmono, ih]
  have hbound (n : ℕ) : v * clock α n - C * α 0 ≤ ∑ i ∈ Finset.range n, α i * W i := by
    have hh := hAbel n
    rw [hD] at hh
    linarith [mul_nonneg (ha n).le (hprefix n)]
  have hgap : 0 < v-q := sub_pos.mpr hqv
  filter_upwards [tendsto_atTop.mp hd ((C*α 0)/(v-q))] with n hn
  have hh := (div_le_iff₀ hgap).mp hn
  linarith [hbound n, hh]

private theorem squared_penalty_small (α : ℕ → ℝ) (K t : ℝ)
    (ht : 0 < t) (hk : 0 < K) (ha : ∀ i, 0 < α i)
    (hd : Tendsto (clock α) atTop atTop) (hz : Tendsto α atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, K^2 * (α i)^2) ≤ t * clock α n := by
  have hk2 : 0 < K^2 := pow_pos hk 2
  have hb : 0 < t/(2*K^2) := div_pos ht (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually_lt_const hb)
  let C := ∑ i ∈ Finset.range N, K^2 * (α i)^2
  have hsmall (i : ℕ) (hi : N ≤ i) : K^2 * (α i)^2 ≤ (t/2)*α i := by
    have h := (lt_div_iff₀ (show 0 < 2*K^2 by positivity)).mp (hN i hi)
    have h' : K^2 * α i ≤ t/2 := by nlinarith only [h]
    nlinarith only [mul_le_mul_of_nonneg_right h' (ha i).le]
  have hall (n : ℕ) : (∑ i ∈ Finset.range n, K^2 * (α i)^2) ≤ (t/2)*clock α n + C := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ((t/2)*α i + if i < N then K^2*(α i)^2 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i < N
        · simp only [if_pos hi]; linarith [mul_nonneg (show 0 ≤ t/2 by positivity) (ha i).le]
        · simp only [if_neg hi, add_zero]; exact hsmall i (by omega)
      _ = (t/2)*clock α n + ∑ i ∈ Finset.range n, (if i < N then K^2*(α i)^2 else 0) := by
        rw [Finset.sum_add_distrib, clock, Finset.mul_sum]
      _ ≤ (t/2)*clock α n + C := by
        apply add_le_add_left
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i _ _; positivity
  have hhalf : 0 < t/2 := by positivity
  filter_upwards [tendsto_atTop.mp hd (C/(t/2))] with n hn
  have hh := (div_le_iff₀ hhalf).mp hn
  linarith [hall n, hh]

theorem log_growth (α W : ℕ → ℝ) (c K g : ℝ) (hc : 0 < c) (hk : 0 < K)
    (ha : ∀ i, 0 < α i) (hm : Antitone α) (hbound : ∀ i, |W i| ≤ K)
    (hstep : ∀ i, α i ≤ min (1/(2*K)) (c/(2*K^2)))
    (hd : Tendsto (clock α) atTop atTop) (hw : timeAverage W c)
    (hr : g < c/2 ∨ (Tendsto α atTop (𝓝 0) ∧ g < c)) :
    Faster (clock α) (fun n => ∏ i ∈ Finset.range n, (1+α i*W i)) g := by
  have hK2 : 0 < K^2 := pow_pos hk 2
  have hhalf (i : ℕ) : |α i * W i| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (ha i)]
    have h := (le_div_iff₀ (show 0 < 2*K by positivity)).mp ((le_min_iff.mp (hstep i)).1)
    have h' := mul_le_mul_of_nonneg_left (hbound i) (ha i).le
    linarith [h,h']
  have hpos (i : ℕ) : 0 < 1+α i*W i := by linarith [(abs_le.mp (hhalf i)).1]
  have hlog (i : ℕ) : α i*W i - K^2*(α i)^2 ≤ Real.log (1+α i*W i) := by
    have hs := pow_le_pow_left₀ (abs_nonneg (W i)) (hbound i) 2
    rw [sq_abs] at hs
    have hs' := mul_le_mul_of_nonneg_right hs (sq_nonneg (α i))
    have h := log_quad_lower (α i*W i) (hhalf i)
    nlinarith only [hs',h]
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, α i*W i) - (∑ i ∈ Finset.range n, K^2*(α i)^2) ≤
        Real.log (∏ i ∈ Finset.range n, (1+α i*W i)) := by
    rw [Real.log_prod _ _ (fun i _ => (hpos i).ne'), ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i _ => hlog i)
  have hexp (n : ℕ) (h : g*clock α n ≤ Real.log (∏ i ∈ Finset.range n, (1+α i*W i))) :
      Real.exp (g*clock α n) ≤ ∏ i ∈ Finset.range n, (1+α i*W i) :=
    (Real.le_log_iff_exp_le (Finset.prod_pos (fun i _ => hpos i))).mp h
  rcases hr with hr | ⟨hz,hr⟩
  · have hcost (n : ℕ) : (∑ i ∈ Finset.range n, K^2*(α i)^2) ≤ (c/2)*clock α n := by
      rw [clock, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have h := (le_div_iff₀ (show 0 < 2*K^2 by positivity)).mp ((le_min_iff.mp (hstep i)).2)
      have h' : K^2*α i ≤ c/2 := by nlinarith only [h]
      have hh := mul_le_mul h' (le_refl (α i)) (ha i).le (half_pos hc).le
      nlinarith only [hh]
    have hq : g+c/2 < c := by linarith
    filter_upwards [weighted_above α W c (g+c/2) ha hm hd hw hq] with n hn
    apply hexp
    linarith [hcost n, hsum n]
  · let t := (c-g)/2
    have ht : 0 < t := by dsimp [t]; linarith
    have hq : g+t < c := by dsimp [t]; linarith
    filter_upwards [weighted_above α W c (g+t) ha hm hd hw hq,
      squared_penalty_small α K t ht hk ha hd hz] with n hn hp
    apply hexp
    linarith [hsum n]

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

private theorem growth_one (P : ℕ → V →ₗ[ℝ] V) (α W : ℕ → ℝ) (c K r : ℝ)
    (hc : 0 < c) (hk : 0 < K) (ha : ∀ i, 0 < α i) (hm : Antitone α)
    (hbound : ∀ i, |W i| ≤ K)
    (hstep : ∀ i, α i ≤ min 1 (min (1/(2*K)) (c/(2*K^2))))
    (hd : Tendsto (clock α) atTop atTop) (hw : timeAverage W c)
    (hdets : ∀ n, (P n).det = ∏ i ∈ Finset.range n, (1+α i*W i))
    (hop : ∀ n z, ‖P (n+1) z‖ ≤ Real.exp (K * α n) * ‖P n z‖)
    (hr : 0 < r) (hrange : r < c/4 ∨ (Tendsto α atTop (𝓝 0) ∧ r < c/2)) :
    ∀ᵐ z ∂(volume : Measure V), Faster (clock α) (fun n => ‖P n z‖) r := by
  obtain ⟨b, g, hrb, hbg, hgrange⟩ : ∃ b g : ℝ, r < b ∧ b < g ∧
      (2*g < c/2 ∨ (Tendsto α atTop (𝓝 0) ∧ 2*g < c)) := by
    rcases hrange with hrange | ⟨hz, hrange⟩
    · refine ⟨(2*r+c/4)/3, (r+2*(c/4))/3, by linarith, by linarith, Or.inl ?_⟩
      linarith
    · refine ⟨(2*r+c/2)/3, (r+2*(c/2))/3, by linarith, by linarith, Or.inr ⟨hz, ?_⟩⟩
      linarith
  have hdFull : Faster (clock α) (fun n => (P n).det) (2*g) := by
    simpa only [hdets] using
      log_growth α W c K (2*g) hc hk ha hm hbound
        (fun i => (le_min_iff.mp (hstep i)).2) hd hw hgrange
  have hdHit : Faster (clock α ∘ hit (clock α))
      (fun n => (P (hit (clock α) n)).det) (2*g) := by
    exact (hit_tendsto (clock α) hd).eventually hdFull
  have hz := area_ae (P ∘ hit (clock α)) (clock α ∘ hit (clock α)) g b hbg
    (hit_lower (clock α) hd) hdHit
  have hclock (n : ℕ) : clock α (n+1) = clock α n + α n := by
    simp only [clock, Finset.sum_range_succ]
  have hmono : Monotone (clock α) := monotone_nat_of_le_succ (fun n => by
    rw [hclock]
    linarith [ha n])
  have hupper (n : ℕ) : clock α (n+1) ≤ clock α n + 1 := by
    rw [hclock]
    exact add_le_add_left (le_min_iff.mp (hstep n)).1 _
  filter_upwards [hz] with z hz
  apply interpolate (clock α) (fun n => ‖P n z‖) K r b hk hr hrb hd hmono hupper ?_ hz
  intro n
  rw [hclock, add_sub_cancel_left]
  exact hop n z

theorem growth_all (P : ℕ → V →ₗ[ℝ] V) (α W : ℕ → ℝ) (c K : ℝ)
    (hc : 0 < c) (hk : 0 < K) (ha : ∀ i, 0 < α i) (hm : Antitone α)
    (hbound : ∀ i, |W i| ≤ K)
    (hstep : ∀ i, α i ≤ min 1 (min (1/(2*K)) (c/(2*K^2))))
    (hd : Tendsto (clock α) atTop atTop) (hw : timeAverage W c)
    (hdets : ∀ n, (P n).det = ∏ i ∈ Finset.range n, (1+α i*W i))
    (hop : ∀ n z, ‖P (n+1) z‖ ≤ Real.exp (K * α n) * ‖P n z‖) :
    ∀ᵐ z ∂(volume : Measure V), ∀ r : ℝ, 0 < r →
      (r < c/4 ∨ (Tendsto α atTop (𝓝 0) ∧ r < c/2)) →
      Faster (clock α) (fun n => ‖P n z‖) r := by
  have hrat : ∀ q : ℚ, ∀ᵐ z ∂(volume : Measure V), 0 < (q : ℝ) →
      ((q : ℝ) < c/4 ∨ (Tendsto α atTop (𝓝 0) ∧ (q : ℝ) < c/2)) →
      Faster (clock α) (fun n => ‖P n z‖) (q : ℝ) := by
    intro q
    by_cases hq : 0 < (q : ℝ) ∧
      ((q : ℝ) < c/4 ∨ (Tendsto α atTop (𝓝 0) ∧ (q : ℝ) < c/2))
    · filter_upwards [growth_one P α W c K (q : ℝ) hc hk ha hm hbound hstep hd hw hdets
        hop hq.1 hq.2] with z hz _ _
      exact hz
    · exact Eventually.of_forall (fun _ hqr hqrange => (hq ⟨hqr, hqrange⟩).elim)
  have hall := ae_all_iff.mpr hrat
  filter_upwards [hall] with z hz
  intro r hr hrange
  obtain ⟨q, hrq, hqrange⟩ : ∃ q : ℚ, r < (q : ℝ) ∧
      ((q : ℝ) < c/4 ∨ (Tendsto α atTop (𝓝 0) ∧ (q : ℝ) < c/2)) := by
    rcases hrange with hrange | ⟨hzero, hrange⟩
    · obtain ⟨q, hqr, hqu⟩ := exists_rat_btwn hrange
      exact ⟨q, hqr, Or.inl hqu⟩
    · obtain ⟨q, hqr, hqu⟩ := exists_rat_btwn hrange
      exact ⟨q, hqr, Or.inr ⟨hzero, hqu⟩⟩
  have hnonneg (n : ℕ) : 0 ≤ clock α n := Finset.sum_nonneg (fun i _ => (ha i).le)
  filter_upwards [hz q (hr.trans hrq) hqrange] with n hn
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrq.le (hnonneg n))).trans hn

end

end FrontierRL.Sample394

namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

private theorem measurable_growth {Ω : Type} [MeasurableSpace Ω]
    (P : Ω → ℕ → V →ₗ[ℝ] V) (A : ℕ → ℝ) (r : ℝ)
    (hm : ∀ n, Measurable (fun p : Ω × V => P p.1 n p.2)) :
    MeasurableSet {p : Ω × V | Faster A (fun n => ‖P p.1 n p.2‖) r} := by
  have heq : {p : Ω × V | Faster A (fun n => ‖P p.1 n p.2‖) r} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {p : Ω × V | Real.exp (r * A n) ≤ ‖P p.1 n p.2‖} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, Faster, eventually_atTop]
  rw [heq]
  exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun n =>
    MeasurableSet.iInter (fun _ => measurableSet_le measurable_const (hm n).norm)))

theorem exchange {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → ℕ → V →ₗ[ℝ] V) (A : ℕ → ℝ) (b : ℝ) (hA : ∀ n, 0 ≤ A n)
    (hm : ∀ n, Measurable (fun p : Ω × V => P p.1 n p.2))
    (h : ∀ᵐ ω ∂μ, ∀ᵐ z ∂(volume : Measure V), ∀ r : ℝ, 0 < r → r < b →
      Faster A (fun n => ‖P ω n z‖) r) :
    ∀ᵐ z ∂(volume : Measure V), ∀ᵐ ω ∂μ, ∀ r : ℝ, 0 < r → r < b →
      Faster A (fun n => ‖P ω n z‖) r := by
  have hrat (q : ℚ) : ∀ᵐ z ∂(volume : Measure V), ∀ᵐ ω ∂μ,
      0 < (q : ℝ) → (q : ℝ) < b → Faster A (fun n => ‖P ω n z‖) (q : ℝ) := by
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < b
    · have hqf : ∀ᵐ ω ∂μ, ∀ᵐ z ∂(volume : Measure V),
          Faster A (fun n => ‖P ω n z‖) (q : ℝ) := by
        filter_upwards [h] with ω hω
        filter_upwards [hω] with z hz
        exact hz q hq.1 hq.2
      have hflip := (Measure.ae_ae_comm (measurable_growth P A q hm)).mp hqf
      filter_upwards [hflip] with z hz
      filter_upwards [hz] with ω hω _ _
      exact hω
    · exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ hqr hqb =>
        (hq ⟨hqr, hqb⟩).elim))
  have hall := ae_all_iff.mpr hrat
  filter_upwards [hall] with z hz
  have hallω := ae_all_iff.mpr hz
  filter_upwards [hallω] with ω hω
  intro r hr hrb
  obtain ⟨q, hrq, hqb⟩ := exists_rat_btwn hrb
  filter_upwards [hω q (hr.trans hrq) hqb] with n hn
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrq.le (hA n))).trans hn

-- Prefix dependence makes the map a finite measurable selection of continuous
-- linear maps. Extend each finite tape by the same fixed tail.
theorem joint_measurable (P : Tape → V →ₗ[ℝ] V) (n : ℕ) (hp : Prefix P n) :
    Measurable (fun p : Tape × V => P p.1 p.2) := by
  let pre : Tape → Fin n → Toss := fun ω i => ω i.val
  let extTape : (Fin n → Toss) → Tape := fun u i => if h : i < n then u ⟨i,h⟩ else (false,false)
  have hpre : Measurable pre := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  have hext (ω : Tape) : P ω = P (extTape (pre ω)) := by
    apply hp
    intro i hi
    simp [extTape, pre, hi]
  intro s hs
  have heq : (fun p : Tape × V => P p.1 p.2) ⁻¹' s =
      ⋃ u : Fin n → Toss, (pre ∘ Prod.fst) ⁻¹' {u} ∩
        (fun p : Tape × V => P (extTape u) p.2) ⁻¹' s := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Function.comp_apply,
      Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨pre p.1, rfl, by simpa only [← hext p.1] using h⟩
    · rintro ⟨u, he, h⟩
      rw [hext p.1, he]
      exact h
  rw [heq]
  apply MeasurableSet.iUnion
  intro u
  exact ((hpre.comp measurable_fst) (measurableSet_singleton u)).inter
    (((P (extTape u)).continuous_of_finiteDimensional.measurable.comp measurable_snd) hs)

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

theorem trajectory_prefix (β η ε : ℝ) (s : Toss) (α : ℕ → ℝ) (n : ℕ) :
    Prefix (fun ω => trajectory β η ε s α ω n) n := by
  induction n with
  | zero => intro ω ω' _; rfl
  | succ n ih =>
    intro ω ω' hh
    have hprev : ∀ i, i < n → ω i = ω' i :=
      fun i hi => hh i (Nat.lt_succ_of_lt hi)
    have h₁ : state s ω n = state s ω' n := state_prefix s n ω ω' hprev
    have h₂ : state s ω (n+1) = state s ω' (n+1) := state_prefix s (n+1) ω ω' hh
    have h₃ : follow β ε ω n = follow β ε ω' n := follow_prefix β ε n ω ω' hprev
    have h₄ : trajectory β η ε s α ω n = trajectory β η ε s α ω' n := ih ω ω' hprev
    simp only [trajectory, h₁, h₂, hh n (Nat.lt_succ_self n), h₃, h₄]

theorem trajectory_det (β η ε : ℝ) (s : Toss) (α : ℕ → ℝ) (ω : Tape) (n : ℕ) :
    (trajectory β η ε s α ω n).det =
      ∏ i ∈ Finset.range n, (1 + α i * widthAt β η ε s ω i) := by
  induction n with
  | zero => simp [trajectory]
  | succ n ih =>
    rw [trajectory, LinearMap.det_comp, td_det, ih, Finset.prod_range_succ, mul_comm]
    rfl

def ceiling (β η ε : ℝ) : ℝ :=
  let K := budget β η ε
  min 1 (min (1/(2*K)) (drift β η ε/(2*K^2)))

open scoped Classical in
def rate (β η ε : ℝ) (α : ℕ → ℝ) : ℝ :=
  if Tendsto α atTop (𝓝 0) then drift β η ε / 2 else drift β η ε / 4

theorem positive_constants (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η)
    (he : 0 < ε) (α : ℕ → ℝ) : 0 < ceiling β η ε ∧ 0 < rate β η ε α := by
  have hc := drift_pos β η ε hb hb' hη he
  have hK := budget_pos β η ε hb hb' hη he
  constructor
  · unfold ceiling
    dsimp only
    positivity
  · unfold rate
    split <;> positivity

theorem online (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η) (he : 0 < ε)
    (μ : Measure Tape) [IsProbabilityMeasure μ] (hμ : TapeLaw μ (flipProb β ε))
    (s : Toss) (α : ℕ → ℝ) (ha : ∀ i, 0 < α i) (hm : Antitone α)
    (hstep : ∀ i, α i ≤ ceiling β η ε) (hd : Tendsto (clock α) atTop atTop) :
    ∀ᵐ z ∂(volume : Measure V), ∀ᵐ ω ∂μ, ∀ r : ℝ, 0 < r → r < rate β η ε α →
      Faster (clock α) (fun n => ‖trajectory β η ε s α ω n z‖) r := by
  have hc := drift_pos β η ε hb hb' hη he
  have hK := budget_pos β η ε hb hb' hη he
  have hbnd (ω : Tape) (n : ℕ) := sample_bound β η ε hb hb' hη he s ω n (α n) (ha n)
  obtain ⟨B, hB⟩ := potential_bounded β η ε hb hb' hη he
  have hw := sampled_average μ β η ε s hμ (centered_zero β η ε hb')
    (fun ω n => (hbnd ω n).1) B (fun ω n => hB (state s ω n) ω n)
  have hA (n : ℕ) : 0 ≤ clock α n :=
    Finset.sum_nonneg (fun i _ => (ha i).le)
  refine exchange μ (trajectory β η ε s α) (clock α) (rate β η ε α) hA
    (fun n => joint_measurable _ n (trajectory_prefix β η ε s α n)) ?_
  filter_upwards [hw] with ω hω
  have hg := growth_all (trajectory β η ε s α ω) α (widthAt β η ε s ω)
    (drift β η ε) (budget β η ε) hc hK ha hm (fun n => (hbnd ω n).1)
    hstep hd hω (trajectory_det β η ε s α ω)
    (fun n z => (hbnd ω n).2 (trajectory β η ε s α ω n z))
  filter_upwards [hg] with z hz
  intro r hr hr'
  refine hz r hr ?_
  unfold rate at hr'
  split at hr'
  · exact Or.inr ⟨by assumption, hr'⟩
  · exact Or.inl hr'

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

noncomputable section

def invariant (β ε : ℝ) (s : Toss) : ℝ :=
  (if s.2 then side β ε else 1 - side β ε) / 2

def risk (β η ε : ℝ) (z : V) : ℝ :=
  z 0 ^ 2 + ∑ s : Toss, invariant β ε s * (z 1 * feature β η ε s)^2

theorem stationary (β ε : ℝ) (hb : 0 < β) (hb' : β < 1) (he : 0 < ε) :
    (∑ s : Toss, invariant β ε s) = 1 ∧ (∀ s, 0 < invariant β ε s) ∧
      ∀ t : Toss, (∑ s : Toss, invariant β ε s * target β ε s t) = invariant β ε t := by
  obtain ⟨hoff, hoffupper, _⟩ := offset_bounds β ε hb hb' he
  have hside : 0 < side β ε ∧ side β ε < 1 := by
    unfold side
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [invariant, Fintype.sum_prod_type]
    ring
  · intro s
    unfold invariant
    split <;> linarith [hside.1, hside.2]
  · rintro ⟨sign, bit⟩
    cases sign <;> cases bit <;>
      simp [invariant, target, Fintype.sum_prod_type] <;> ring

theorem risk_eq (β η ε : ℝ) (z : V) :
    risk β η ε z = z 0 ^ 2 + scale β η ε ^ 2 *
      (1 + side β ε * (2 * gap β ε + gap β ε ^ 2)) * z 1 ^ 2 := by
  simp [risk, invariant, feature, digit, Fintype.sum_prod_type]
  ring

theorem risk_lower (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η) (he : 0 < ε) (z : V) :
    min 1 (scale β η ε ^ 2) * ‖z‖ ^ 2 ≤ risk β η ε z := by
  have hgap := (gap_bounds β ε hb hb' he).1
  have hside : 0 < side β ε := by
    unfold side
    linarith [(offset_bounds β ε hb hb' he).1]
  let q := min 1 (scale β η ε ^ 2)
  let k := scale β η ε ^ 2 * (1 + side β ε * (2 * gap β ε + gap β ε ^ 2))
  have hscale := scale_pos β η ε hb hb' hη he
  have hq : 0 ≤ q := le_min (by norm_num) (pow_nonneg hscale.le _)
  have hk : scale β η ε ^ 2 ≤ k := by
    change _ ≤ scale β η ε ^ 2 * (1 + side β ε * (2 * gap β ε + gap β ε ^ 2))
    have hterm : 0 ≤ 2 * gap β ε + gap β ε ^ 2 := by positivity
    calc
      _ = scale β η ε ^ 2 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hside.le hterm]) (sq_nonneg _)
  have hnorm : ‖z‖ ≤ max |z 0| |z 1| := by
    rw [pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hsum : ‖z‖ ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 := by
    rcases le_total |z 0| |z 1| with h | h
    · rw [max_eq_right h] at hnorm
      have hsquare := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
      rw [sq_abs] at hsquare
      linarith [sq_nonneg (z 0)]
    · rw [max_eq_left h] at hnorm
      have hsquare := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
      rw [sq_abs] at hsquare
      linarith [sq_nonneg (z 1)]
  rw [risk_eq]
  change q * ‖z‖ ^ 2 ≤ z 0 ^ 2 + k * z 1 ^ 2
  calc
    _ ≤ q * (z 0 ^ 2 + z 1 ^ 2) := mul_le_mul_of_nonneg_left hsum hq
    _ = q * z 0 ^ 2 + q * z 1 ^ 2 := by ring
    _ ≤ _ := add_le_add
      (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (scale β η ε ^ 2)) (sq_nonneg (z 0)))
      (mul_le_mul_of_nonneg_right ((min_le_right 1 (scale β η ε ^ 2)).trans hk) (sq_nonneg (z 1)))

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394

open Filter Topology MeasureTheory

noncomputable section

-- The state law is obtained by applying the next sampled action to the
-- current state. This theorem makes the conditional behavior kernel explicit.
theorem behavior_step (β ε : ℝ) (hb : 0 < β) (hb' : β < 1) (he : 0 < ε)
    (μ : Measure Tape) (hμ : TapeLaw μ (flipProb β ε)) (s : Toss) (n : ℕ)
    (f : (Fin n → Toss) → Toss → ℝ) :
    (∫ ω, f (fun i => ω i.val) (state s ω (n+1)) ∂μ) =
      ∫ ω, ∑ t : Toss, behavior β ε (state s ω n) t * f (fun i => ω i.val) t ∂μ := by
  let past : (Fin n → Toss) → Toss := fun u =>
    state s (fun i => if h : i < n then u ⟨i,h⟩ else (false,false)) n
  have agreement (ω : Tape) : past (fun i => ω i.val) = state s ω n := by
    apply state_prefix
    intro i hi
    simp [hi]
  have eq := hμ n (fun u x => f u (advance (past u) x))
  have bridge (ω : Tape) :
      avgToss (flipProb β ε) (fun x => f (fun i => ω i.val) (advance (state s ω n) x)) =
        ∑ t : Toss, behavior β ε (state s ω n) t * f (fun i => ω i.val) t :=
    (full_policies β ε hb hb' he _).2.2.2 (f (fun i => ω i.val))
  simp only [state, agreement, bridge] at eq ⊢
  exact eq

theorem risk_growth (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η) (he : 0 < ε)
    (A : ℕ → ℝ) (hA : Tendsto A atTop atTop) (z : ℕ → V) (b : ℝ)
    (h : ∀ r : ℝ, 0 < r → r < b → Faster A (fun n => ‖z n‖) r) :
    ∀ r : ℝ, 0 < r → r < 2*b → Faster A (fun n => risk β η ε (z n)) r := by
  let m := min 1 (scale β η ε ^ 2)
  have hscale := scale_pos β η ε hb hb' hη he
  have hm : 0 < m := by unfold m; positivity
  intro r hr hrb
  obtain ⟨q,hq,hbq⟩ := exists_between (show r/2 < b by linarith)
  have hdiff : 0 < 2*q-r := by linarith
  filter_upwards [tendsto_atTop.mp hA (-Real.log m / (2*q-r)), h q (by linarith) hbq]
    with n hn hzn
  have lower : -Real.log m ≤ A n * (2*q-r) := (div_le_iff₀ hdiff).mp hn
  calc
    Real.exp (r * A n) ≤ Real.exp (Real.log m + (q * A n + q * A n)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = m * Real.exp (q * A n) ^ 2 := by rw [Real.exp_add, Real.exp_log hm, Real.exp_add, sq]
    _ ≤ m * ‖z n‖ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hzn 2) hm.le
    _ ≤ risk β η ε (z n) := risk_lower β η ε hb hb' hη he _

-- A single law works for every deterministic admissible step schedule.
-- The exceptional initializations may depend on that schedule.
theorem example_online (β η ε : ℝ) (hb : 0 < β) (hb' : β < 1) (hη : 0 < η) (he : 0 < ε) :
    (∀ s t, 0 < behavior β ε s t ∧ 0 < target β ε s t ∧
      |target β ε s t / behavior β ε s t - 1| < ε) ∧
    (∀ c w : ℝ, (∀ s, w * feature β η ε s = c) → w = 0 ∧ c = 0) ∧
    (∀ ω n, 1 ≤ follow β ε ω n ∧ follow β ε ω n ≤ 2/(1-β)) ∧
    0 < ceiling β η ε ∧
    ∃ μ : Measure Tape, IsProbabilityMeasure μ ∧ TapeLaw μ (flipProb β ε) ∧
      ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Antitone α →
        (∀ i, α i ≤ ceiling β η ε) → Tendsto (clock α) atTop atTop →
      0 < rate β η ε α ∧
      ∀ᵐ z ∂(volume : Measure V), ∀ᵐ ω ∂μ, ∀ s : Toss,
        (∀ r : ℝ, 0 < r → r < rate β η ε α →
          Faster (clock α) (fun n => ‖trajectory β η ε s α ω n z‖) r) ∧
        (∀ r : ℝ, 0 < r → r < 2 * rate β η ε α →
          Faster (clock α) (fun n => risk β η ε (trajectory β η ε s α ω n z)) r) := by
  refine ⟨?_, nonconstant β η ε hb hb' hη he, follow_bounds β ε hb hb' he,
    (positive_constants β η ε hb hb' hη he (fun _ => 1)).1, ?_⟩
  · intro s t
    obtain ⟨hm,ht,heq⟩ := (full_policies β ε hb hb' he s).2.2.1 t
    exact ⟨hm,ht,by rw [heq]; exact (ratio_bounds β ε hb hb' he t).2.2⟩
  obtain ⟨ha,ha'⟩ := flip_bounds β ε hb hb' he
  obtain ⟨μ,hprob,hμ⟩ := tape_exists _ ha ha'
  refine ⟨μ,hprob,hμ,?_⟩
  intro α hα hm hstep hd
  refine ⟨(positive_constants β η ε hb hb' hη he α).2,?_⟩
  have h := ae_all_iff.mpr (fun s : Toss => online β η ε hb hb' hη he μ hμ s α hα hm hstep hd)
  filter_upwards [h] with z hz
  filter_upwards [ae_all_iff.mpr hz] with ω hω
  intro s
  exact ⟨hω s, risk_growth β η ε hb hb' hη he _ hd _ _ (hω s)⟩

end

end FrontierRL.Sample394
namespace FrontierRL.Sample394.Certificate

open Filter Topology MeasureTheory

noncomputable section

def policies : Prop :=
  ∀ β ε : ℝ, 0 < β → β < 1 → 0 < ε → ∀ s : Toss,
    (∑ t : Toss, behavior β ε s t) = 1 ∧ (∑ t : Toss, target β ε s t) = 1 ∧
    (∀ t : Toss, 0 < behavior β ε s t ∧ 0 < target β ε s t ∧
      target β ε s t / behavior β ε s t = ratio β ε t) ∧
    ∀ f : Toss → ℝ, avgToss (flipProb β ε) (fun x => f (advance s x)) =
      ∑ t : Toss, behavior β ε s t * f t

theorem checkedPolicies : policies := full_policies

def initialization : Prop :=
  ∀ β ε : ℝ, ∀ t : Toss, (∑ s : Toss, (1/4:ℝ) * behavior β ε s t) = 1/4

theorem checkedInitialization : initialization := by
  rintro β ε ⟨sign, bit⟩
  cases sign <;> simp [behavior, Fintype.sum_prod_type] <;> ring

def transitionLaw : Prop :=
  ∀ β ε : ℝ, 0 < β → β < 1 → 0 < ε → ∀ μ : Measure Tape, TapeLaw μ (flipProb β ε) →
    ∀ (s : Toss) (n : ℕ) (f : (Fin n → Toss) → Toss → ℝ),
    (∫ ω, f (fun i => ω i.val) (state s ω (n+1)) ∂μ) =
      ∫ ω, ∑ t : Toss, behavior β ε (state s ω n) t * f (fun i => ω i.val) t ∂μ

theorem checkedTransitionLaw : transitionLaw := behavior_step

-- Both coordinates use the same observed difference and the same trace.
def update : Prop :=
  ∀ β η ε : ℝ, 0 < β → β < 1 → 0 < ε →
    ∀ (s : Toss) (α : ℕ → ℝ) (ω : Tape) (z : V) (n : ℕ),
    let u := state s ω n
    let v := state s ω (n+1)
    let ρ := target β ε u v / behavior β ε u v
    let p := trajectory β η ε s α ω n z
    let q := trajectory β η ε s α ω (n+1) z
    let δ := -p 0 + (feature β η ε v - feature β η ε u) * p 1
    trajectory β η ε s α ω 0 z = z ∧ follow β ε ω 0 = 1 ∧
    follow β ε ω (n+1) = 1 + β * ρ * follow β ε ω n ∧
    q 0 = p 0 + α n * (ρ * follow β ε ω n) * η * δ ∧
    q 1 = p 1 + α n * (ρ * follow β ε ω n) * feature β η ε u * δ

theorem checkedUpdate : update := by
  intro β η ε hb hb' he s α ω z n
  have hr : target β ε (state s ω n) (state s ω (n+1)) /
      behavior β ε (state s ω n) (state s ω (n+1)) = ratio β ε (ω n) := by
    rw [((full_policies β ε hb hb' he _).2.2.1 _).2.2]
    rfl
  dsimp only
  rw [hr]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def singularStart : Prop :=
  ∀ (β η ε : ℝ) (s : Toss) (α : ℕ → ℝ) (ω : Tape) (n : ℕ),
    trajectory β η ε s α ω n 0 = 0

theorem checkedSingularStart : singularStart := by
  intro β η ε s α ω n
  exact map_zero _

def determinant : Prop :=
  ∀ (β η ε : ℝ) (s : Toss) (α : ℕ → ℝ) (ω : Tape) (n : ℕ),
    (trajectory β η ε s α ω n).det =
      ∏ i ∈ Finset.range n, (1 + α i * widthAt β η ε s ω i)

theorem checkedDeterminant : determinant := trajectory_det

def meanWidth : Prop :=
  ∀ β η ε : ℝ, 0 < β → β < 1 → 0 < η → 0 < ε →
    0 < drift β η ε ∧ ∀ (μ : Measure Tape) [IsProbabilityMeasure μ],
      TapeLaw μ (flipProb β ε) → ∀ s : Toss,
        ∀ᵐ ω ∂μ, timeAverage (widthAt β η ε s ω) (drift β η ε)

theorem checkedMeanWidth : meanWidth := by
  intro β η ε hb hb' hη he
  refine ⟨drift_pos β η ε hb hb' hη he, ?_⟩
  intro μ hprob hμ s
  obtain ⟨B,hB⟩ := potential_bounded β η ε hb hb' hη he
  exact sampled_average μ β η ε s hμ (centered_zero β η ε hb')
    (fun ω n => (sample_bound β η ε hb hb' hη he s ω n 1 zero_lt_one).1)
    B (fun ω n => hB _ ω n)

def targetLaw : Prop :=
  ∀ β ε : ℝ, 0 < β → β < 1 → 0 < ε →
    (∑ s : Toss, invariant β ε s) = 1 ∧ (∀ s, 0 < invariant β ε s) ∧
    ∀ t : Toss, (∑ s : Toss, invariant β ε s * target β ε s t) = invariant β ε t

theorem checkedTargetLaw : targetLaw := stationary

def prediction : Prop :=
  ∀ (β η ε : ℝ) (z : V), risk β η ε z = z 0 ^ 2 + scale β η ε ^ 2 *
    (1 + side β ε * (2 * gap β ε + gap β ε ^ 2)) * z 1 ^ 2

theorem checkedPrediction : prediction := risk_eq

def fixedSchedule : Prop :=
  ∀ a : ℝ, 0 < a → Antitone (fun _ : ℕ => a) ∧
    Tendsto (clock (fun _ => a)) atTop atTop

theorem checkedFixedSchedule : fixedSchedule := by
  intro a ha
  refine ⟨fun _ _ _ => le_rfl, ?_⟩
  unfold clock
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const ha

def everyLaw : Prop :=
  ∀ β η ε : ℝ, 0 < β → β < 1 → 0 < η → 0 < ε →
    ∀ (μ : Measure Tape) [IsProbabilityMeasure μ], TapeLaw μ (flipProb β ε) →
    ∀ (s : Toss) (α : ℕ → ℝ), (∀ i, 0 < α i) → Antitone α →
    (∀ i, α i ≤ ceiling β η ε) → Tendsto (clock α) atTop atTop →
    ∀ᵐ z ∂(volume : Measure V), ∀ᵐ ω ∂μ, ∀ r : ℝ, 0 < r → r < rate β η ε α →
      Faster (clock α) (fun n => ‖trajectory β η ε s α ω n z‖) r

theorem checkedEveryLaw : everyLaw := online

def divergence : Prop :=
  ∀ β η ε : ℝ, 0 < β → β < 1 → 0 < η → 0 < ε →
    (∀ s t, 0 < behavior β ε s t ∧ 0 < target β ε s t ∧
      |target β ε s t / behavior β ε s t - 1| < ε) ∧
    (∀ c w : ℝ, (∀ s, w * feature β η ε s = c) → w = 0 ∧ c = 0) ∧
    (∀ ω n, 1 ≤ follow β ε ω n ∧ follow β ε ω n ≤ 2/(1-β)) ∧
    0 < ceiling β η ε ∧
    ∃ μ : Measure Tape, IsProbabilityMeasure μ ∧ TapeLaw μ (flipProb β ε) ∧
      ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Antitone α →
        (∀ i, α i ≤ ceiling β η ε) → Tendsto (clock α) atTop atTop →
      0 < rate β η ε α ∧
      ∀ᵐ z ∂(volume : Measure V), ∀ᵐ ω ∂μ, ∀ s : Toss,
        (∀ r : ℝ, 0 < r → r < rate β η ε α →
          Faster (clock α) (fun n => ‖trajectory β η ε s α ω n z‖) r) ∧
        (∀ r : ℝ, 0 < r → r < 2 * rate β η ε α →
          Faster (clock α) (fun n => risk β η ε (trajectory β η ε s α ω n z)) r)

theorem checkedDivergence : divergence := example_online

end

end FrontierRL.Sample394.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Emphasis394.Certificate.assumptions := FrontierRL.Emphasis394.Certificate.checkedAssumptions
#print axioms FrontierRL.Emphasis394.Certificate.checkedAssumptions
example : FrontierRL.Emphasis394.Certificate.marginals := FrontierRL.Emphasis394.Certificate.checkedMarginals
#print axioms FrontierRL.Emphasis394.Certificate.checkedMarginals
example : FrontierRL.Emphasis394.Certificate.weightedOccupancy := FrontierRL.Emphasis394.Certificate.checkedWeightedOccupancy
#print axioms FrontierRL.Emphasis394.Certificate.checkedWeightedOccupancy
example : FrontierRL.Emphasis394.Certificate.asymptoticTrace := FrontierRL.Emphasis394.Certificate.checkedTrace
#print axioms FrontierRL.Emphasis394.Certificate.checkedTrace
example : FrontierRL.Emphasis394.Certificate.limitingField := FrontierRL.Emphasis394.Certificate.checkedField
#print axioms FrontierRL.Emphasis394.Certificate.checkedField
example : FrontierRL.Emphasis394.Certificate.margin := FrontierRL.Emphasis394.Certificate.checkedMargin
#print axioms FrontierRL.Emphasis394.Certificate.checkedMargin
example : FrontierRL.Emphasis394.Certificate.instability := FrontierRL.Emphasis394.Certificate.checkedInstability
#print axioms FrontierRL.Emphasis394.Certificate.checkedInstability
example : FrontierRL.Emphasis394.Certificate.expandingMean := FrontierRL.Emphasis394.Certificate.checkedExpansion
#print axioms FrontierRL.Emphasis394.Certificate.checkedExpansion
example : FrontierRL.Sample394.Certificate.policies := FrontierRL.Sample394.Certificate.checkedPolicies
#print axioms FrontierRL.Sample394.Certificate.checkedPolicies
example : FrontierRL.Sample394.Certificate.initialization := FrontierRL.Sample394.Certificate.checkedInitialization
#print axioms FrontierRL.Sample394.Certificate.checkedInitialization
example : FrontierRL.Sample394.Certificate.transitionLaw := FrontierRL.Sample394.Certificate.checkedTransitionLaw
#print axioms FrontierRL.Sample394.Certificate.checkedTransitionLaw
example : FrontierRL.Sample394.Certificate.update := FrontierRL.Sample394.Certificate.checkedUpdate
#print axioms FrontierRL.Sample394.Certificate.checkedUpdate
example : FrontierRL.Sample394.Certificate.singularStart := FrontierRL.Sample394.Certificate.checkedSingularStart
#print axioms FrontierRL.Sample394.Certificate.checkedSingularStart
example : FrontierRL.Sample394.Certificate.determinant := FrontierRL.Sample394.Certificate.checkedDeterminant
#print axioms FrontierRL.Sample394.Certificate.checkedDeterminant
example : FrontierRL.Sample394.Certificate.meanWidth := FrontierRL.Sample394.Certificate.checkedMeanWidth
#print axioms FrontierRL.Sample394.Certificate.checkedMeanWidth
example : FrontierRL.Sample394.Certificate.targetLaw := FrontierRL.Sample394.Certificate.checkedTargetLaw
#print axioms FrontierRL.Sample394.Certificate.checkedTargetLaw
example : FrontierRL.Sample394.Certificate.prediction := FrontierRL.Sample394.Certificate.checkedPrediction
#print axioms FrontierRL.Sample394.Certificate.checkedPrediction
example : FrontierRL.Sample394.Certificate.fixedSchedule := FrontierRL.Sample394.Certificate.checkedFixedSchedule
#print axioms FrontierRL.Sample394.Certificate.checkedFixedSchedule
example : FrontierRL.Sample394.Certificate.everyLaw := FrontierRL.Sample394.Certificate.checkedEveryLaw
#print axioms FrontierRL.Sample394.Certificate.checkedEveryLaw
example : FrontierRL.Sample394.Certificate.divergence := FrontierRL.Sample394.Certificate.checkedDivergence
#print axioms FrontierRL.Sample394.Certificate.checkedDivergence

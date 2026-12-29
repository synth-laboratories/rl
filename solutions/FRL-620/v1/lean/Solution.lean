import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry traps and finite local trials for dynamic output feedback

All four weights and both plant port gains are one. The plant drift
is -1 in continuous time and 1/2 in discrete time. We use the covariance
of plant state and applied control. The second development treats the
local-to-uniform step of the perturbed method.
-/

open Filter Topology Finset
namespace DirectLoop
noncomputable section

structure Controller where
  pole : ℝ
  input : ℝ
  output : ℝ

def gain (K : Controller) := K.input * K.output

def stablePair (dt : Bool) (d g : ℝ) : Prop :=
  if dt then 0 < 2 + 2*g - d ∧ 0 < 1 - 2*g - d ∧ 0 < 3 + 3*d - 2*g
  else 0 < 1-d ∧ 0 < -d-g

def Stable (dt : Bool) (K : Controller) := stablePair dt K.pole (gain K)

def criteria_stmt : Prop :=
  ∀ (dt : Bool) (d g : ℝ),
    let a : ℝ := if dt then 1/2 else -1
    let tr := a+d
    let det := a*d-g
    stablePair dt d g ↔
      if dt then 0 < 1-det ∧ 0 < 1-tr+det ∧ 0 < 1+tr+det
      else tr < 0 ∧ 0 < det

theorem criteria : criteria_stmt := by
  intro dt d g
  cases dt
  · simp only [stablePair, Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨h, k⟩
      constructor <;> linarith
    · rintro ⟨h, k⟩
      constructor <;> linarith
  · simp only [stablePair, if_true]
    constructor
    · rintro ⟨h, k, p⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h, k, p⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith

def Moments (dt : Bool) (d g x y z : ℝ) : Prop :=
  if dt then
    -3*x/4+y+z+1=0 ∧ d*(y/2+z)+g*(x/2+y)-y=0 ∧
      d*(d*z+g*y)+g^2+g*(d*y+g*x)-z=0
  else
    -2*x+2*y+1=0 ∧ d*y+g*x-y+z=0 ∧ 2*d*z+g^2+2*g*y=0

def scale (dt : Bool) (d g : ℝ) :=
  if dt then 3*(2+2*g-d)*(1-2*g-d)*(3+3*d-2*g)
  else 2*(1-d)*(-d-g)

def poly (dt : Bool) (d g : ℝ) :=
  if dt then 16-16*d^2+63*d*g-110*g^2+98*g
  else -d*g-d-g^2+3*g

def baseline (dt : Bool) : ℝ := if dt then 4/3 else 1/2

def cost (dt : Bool) (d g : ℝ) :=
  baseline dt + g * poly dt d g / scale dt d g

def value (dt : Bool) (K : Controller) := cost dt K.pole (gain K)

def scale_pos_stmt : Prop :=
  ∀ {dt : Bool} {d g : ℝ}, stablePair dt d g → 0 < scale dt d g

theorem scale_pos : scale_pos_stmt := by
  intro dt d g h
  cases dt
  · change 0 < 1-d ∧ 0 < -d-g at h
    exact mul_pos (mul_pos (by norm_num) h.1) h.2
  · change 0 < 2+2*g-d ∧ 0 < 1-2*g-d ∧ 0 < 3+3*d-2*g at h
    exact mul_pos (mul_pos (mul_pos (by norm_num) h.1) h.2.1) h.2.2

def dx (d g : ℝ) :=
  12*(d^3 - 2*d^2*g - 2*d^2 + d*g^2 - d - 2*g^3 + 2*g^2 - 2*g + 2)

def dy (d g : ℝ) := -6*g*(2*d^2 - 7*d*g - 2*g^2 - 2)

def dz (d g : ℝ) := 3*g^2*(d-18*g+14)

def cx (d g : ℝ) := d^2-d+g^2-g
def cy (d g : ℝ) := -g*(d-g)
def cz (d g : ℝ) := -g^2*(d+g-2)

def solve_continuous_stmt : Prop :=
  ∀ {d g : ℝ}, stablePair false d g →
    let r := scale false d g
    Moments false d g (cx d g/r) (cy d g/r) (cz d g/r)

theorem solve_continuous : solve_continuous_stmt := by
  intro d g h
  have hr := (scale_pos h).ne'
  simp only [Moments, Bool.false_eq_true, if_false]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> simp [scale, cx, cy, cz] <;> ring

def solve_discrete_stmt : Prop :=
  ∀ {d g : ℝ}, stablePair true d g →
    let r := scale true d g
    Moments true d g (dx d g/r) (dy d g/r) (dz d g/r)

theorem solve_discrete : solve_discrete_stmt := by
  intro d g h
  have hr := (scale_pos h).ne'
  simp only [Moments, if_true]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> simp [scale, dx, dy, dz] <;> ring

def has_moments_stmt : Prop :=
  ∀ {dt : Bool} {d g : ℝ}, stablePair dt d g → ∃ x y z, Moments dt d g x y z

theorem has_moments : has_moments_stmt := by
  intro dt d g h
  cases dt
  · exact ⟨_, _, _, solve_continuous h⟩
  · exact ⟨_, _, _, solve_discrete h⟩

def cost_identity_stmt : Prop :=
  ∀ {dt : Bool} {d g x y z : ℝ}, Moments dt d g x y z →
    (x + z - baseline dt)*scale dt d g = g * poly dt d g

theorem cost_identity : cost_identity_stmt := by
  intro dt d g x y z h
  cases dt
  · simp only [Moments, scale, poly, baseline, Bool.false_eq_true, if_false] at h ⊢
    linear_combination (-d^2+d-g^2+g) * h.1 + 2*(d-g) * h.2.1 + (d+g-2) * h.2.2
  · simp only [Moments, scale, poly, baseline, if_true] at h ⊢
    linear_combination
      (-12*(d^3 - 2*d^2*g - 2*d^2 + d*g^2 - d - 2*g^3 + 2*g^2 - 2*g + 2)) * h.1
      + 12*(2*d^2-7*d*g-2*g^2-2) * h.2.1 - 3*(d-18*g+14) * h.2.2

def stationary_cost_stmt : Prop :=
  ∀ {dt : Bool} {K : Controller}, Stable dt K → ∀ x y z,
    Moments dt K.pole (gain K) x y z → x + z = value dt K

theorem stationary_cost : stationary_cost_stmt := by
  intro dt K h x y z hm
  have hc := (eq_div_iff (scale_pos h).ne').2 (cost_identity hm)
  unfold value cost
  linarith

def attained_cost_stmt : Prop :=
  ∀ {dt : Bool} {K : Controller}, Stable dt K →
    ∃ x y z, Moments dt K.pole (gain K) x y z ∧ x+z = value dt K

theorem attained_cost : attained_cost_stmt := by
  intro dt K h
  obtain ⟨x,y,z,hm⟩ := has_moments h
  exact ⟨x, y, z, hm, stationary_cost h x y z hm⟩

def poly_pos_stmt : Prop :=
  ∀ {dt : Bool} {d g : ℝ}, stablePair dt d g → 0 ≤ g → 0 < poly dt d g

theorem poly_pos : poly_pos_stmt := by
  intro dt d g h hg
  cases dt
  · change 0 < 1-d ∧ 0 < -d-g at h
    have e : poly false d g = (1+g)*(-d-g)+4*g := by
      simp [poly]
      ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h.2) (by positivity)
  · change 0 < 2+2*g-d ∧ 0 < 1-2*g-d ∧ 0 < 3+3*d-2*g at h
    have b : 0 < 3 - 4*g := by linarith [h.2.1, h.2.2]
    have p : 0 < d+1-2*g/3 := by linarith [h.2.2]
    have q : 0 < 16*(1-2*g/3-d)+63*g := by linarith [h.2.1]
    have e : poly true d g = 169/9*g*(3-4*g)+(d+1-2*g/3)*(16*(1-2*g/3-d)+63*g) := by
      simp [poly]
      ring
    rw [e]
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos p q)

def nonnegative_branch_stmt : Prop :=
  ∀ {dt : Bool} {d g : ℝ}, stablePair dt d g → 0 ≤ g → baseline dt ≤ cost dt d g

theorem nonnegative_branch : nonnegative_branch_stmt := by
  intro dt d g h hg
  unfold cost
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hg (poly_pos h hg).le) (scale_pos h).le)

def start (dt : Bool) : Controller := ⟨if dt then 0 else -1,1/4,1/4⟩

def comparison (dt : Bool) : Controller := ⟨if dt then 0 else -1,1/4,-1/4⟩

def start_stable_stmt : Prop := ∀ dt, Stable dt (start dt)

theorem start_stable : start_stable_stmt := by
  intro dt
  cases dt <;> norm_num [Stable, stablePair, gain, start]

def competitor_stable_stmt : Prop := ∀ dt, Stable dt (comparison dt)

theorem competitor_stable : competitor_stable_stmt := by
  intro dt
  cases dt <;> norm_num [Stable, stablePair, gain, comparison]

def initial_value_stmt : Prop :=
  ∀ dt, value dt (start dt) = if dt then 15523/10948 else 7999/15360

theorem initial_value : initial_value_stmt := by
  intro dt
  cases dt <;> norm_num [value, cost, gain, start, poly, scale, baseline]

def comparison_value_stmt : Prop :=
  ∀ dt, value dt (comparison dt) = if dt then 17597/13500 else 8513/17408

theorem comparison_value : comparison_value_stmt := by
  intro dt
  cases dt <;> norm_num [value, cost, gain, comparison, poly, scale, baseline]

def margin_stmt : Prop :=
  ∀ dt, value dt (comparison dt) + 1/100 ≤ baseline dt

theorem margin : margin_stmt := by
  intro dt
  rw [comparison_value]
  cases dt <;> norm_num [baseline]

/-! ## Entrywise Euclidean gradients -/

def pg (dt : Bool) (K : Controller) : Controller :=
  ⟨deriv (fun d => cost dt d (gain K)) K.pole,
   deriv (fun b => cost dt K.pole (b*K.output)) K.input,
   deriv (fun c => cost dt K.pole (K.input*c)) K.output⟩

def gain_diff_stmt : Prop :=
  ∀ {dt : Bool} {d g : ℝ}, stablePair dt d g → DifferentiableAt ℝ (cost dt d) g

theorem gain_diff : gain_diff_stmt := by
  intro dt d g h
  refine (differentiableAt_const (baseline dt)).add (DifferentiableAt.div ?_ ?_ (scale_pos h).ne')
  · cases dt <;> simp [poly] <;> fun_prop
  · cases dt
    · change DifferentiableAt ℝ (fun t : ℝ => 2*(1-d)*(-d-t)) g
      fun_prop
    · change DifferentiableAt ℝ (fun t : ℝ => 3*(2+2*t-d)*(1-2*t-d)*(3+3*d-2*t)) g
      fun_prop

def pole_diff_stmt : Prop :=
  ∀ {dt : Bool} {d g : ℝ}, stablePair dt d g →
    DifferentiableAt ℝ (fun u => cost dt u g) d

theorem pole_diff : pole_diff_stmt := by
  intro dt d g h
  refine (differentiableAt_const (baseline dt)).add (DifferentiableAt.div ?_ ?_ (scale_pos h).ne')
  · cases dt
    · change DifferentiableAt ℝ (fun t : ℝ => g * (-t*g-t-g^2+3*g)) d
      fun_prop
    · change DifferentiableAt ℝ (fun t : ℝ => g * (16-16*t^2+63*t*g-110*g^2+98*g)) d
      fun_prop
  · cases dt
    · change DifferentiableAt ℝ (fun t : ℝ => 2*(1-t)*(-t-g)) d
      fun_prop
    · change DifferentiableAt ℝ (fun t : ℝ => 3*(2+2*g-t)*(1-2*g-t)*(3+3*t-2*g)) d
      fun_prop

def gradient_formula_stmt : Prop :=
  ∀ {dt : Bool} {K : Controller}, Stable dt K →
    let j := deriv (cost dt K.pole) (gain K)
    (pg dt K).input = j * K.output ∧ (pg dt K).output = j * K.input

theorem gradient_formula : gradient_formula_stmt := by
  intro dt K h
  have H := (gain_diff h).hasDerivAt
  have u := (hasDerivAt_id' K.input).mul_const K.output
  have v := (hasDerivAt_id' K.output).const_mul K.input
  have e := (H.comp K.input u).deriv
  have f := (H.comp K.output v).deriv
  simpa only [one_mul, mul_one] using And.intro e f

def nonzero_slope_stmt : Prop :=
  ∀ dt, deriv (cost dt (start dt).pole) (gain (start dt)) =
    if dt then 13886080/7491169 else 3017/7200

theorem nonzero_slope : nonzero_slope_stmt := by
  intro dt
  have h := hasDerivAt_id' (1/16 : ℝ)
  have sqr := h.pow 2
  cases dt
  · have p := (((h.const_mul (-(-1:ℝ))).sub_const (-1)).sub sqr).add (h.const_mul 3)
    have r := ((h.const_sub (-(-1:ℝ))).const_mul (2*(1-(-1:ℝ))))
    have h₁ := ((h.mul p).div r (by norm_num)).const_add (1/2)
    have g : gain (start false) = 1/16 := by norm_num [gain, start]
    rw [g]
    exact h₁.deriv.trans (by norm_num)
  · have p := (((h.const_mul (63*0)).const_add (16-16*(0:ℝ)^2)).sub
        (sqr.const_mul 110)).add (h.const_mul 98)
    have r₀ := (((h.const_mul 2).const_add 2).sub_const 0).const_mul 3
    have r₁ := ((h.const_mul 2).const_sub 1).sub_const 0
    have r₂ := (h.const_mul 2).const_sub (3+3*(0:ℝ))
    have h₁ := ((h.mul p).div ((r₀.mul r₁).mul r₂) (by norm_num)).const_add (4/3)
    have g : gain (start true) = 1/16 := by norm_num [gain, start]
    rw [g]
    exact h₁.deriv.trans (by norm_num)

def initial_gradient_stmt : Prop :=
  ∀ dt, 0 < (pg dt (start dt)).input

theorem initial_gradient : initial_gradient_stmt := by
  intro dt
  rw [(gradient_formula (start_stable dt)).1, nonzero_slope]
  cases dt <;> norm_num [start]

def move (dt : Bool) (η : ℝ) (K : Controller) : Controller :=
  ⟨K.pole-η*(pg dt K).pole, K.input-η*(pg dt K).input, K.output-η*(pg dt K).output⟩

def symmetric_step_stmt : Prop :=
  ∀ (dt : Bool) (η : ℝ) (K : Controller), K.input = K.output →
    (move dt η K).input = (move dt η K).output

theorem symmetric_step : symmetric_step_stmt := by
  intro dt η K h
  have eq : (pg dt K).input = (pg dt K).output := by
    change deriv (fun b => cost dt K.pole (b*K.output)) K.input =
      deriv (fun c => cost dt K.pole (K.input*c)) K.output
    rw [h]
    have e : (fun b => cost dt K.pole (b*K.output)) =
        fun b => cost dt K.pole (K.output*b) := by
      funext b
      rw [mul_comm]
    rw [e]
  simp only [move, h, eq]

def trajectory (dt : Bool) (η : ℕ → ℝ) : ℕ → Controller
  | 0 => start dt
  | t+1 => move dt (η t) (trajectory dt η t)

def symmetry_stmt : Prop :=
  ∀ dt η t, (trajectory dt η t).input = (trajectory dt η t).output

theorem symmetry : symmetry_stmt := by
  intro dt η t
  induction t with
  | zero => rfl
  | succ t ih => exact symmetric_step dt (η t) _ ih

def open_floor_stmt : Prop :=
  ∀ dt η t, Stable dt (trajectory dt η t) →
    baseline dt ≤ value dt (trajectory dt η t)

theorem open_floor : open_floor_stmt := by
  intro dt η t h
  apply nonnegative_branch h
  unfold gain
  rw [symmetry]
  exact mul_self_nonneg _

def minimal_trap_stmt : Prop :=
  ∀ dt, Stable dt (start dt) ∧ (start dt).input ≠ 0 ∧ (start dt).output ≠ 0 ∧
    0 < (pg dt (start dt)).input ∧ Stable dt (comparison dt) ∧
    ∀ (η : ℕ → ℝ) (t : ℕ), Stable dt (trajectory dt η t) →
      value dt (comparison dt) + 1/100 ≤ value dt (trajectory dt η t)

theorem minimal_trap : minimal_trap_stmt := by
  intro dt
  refine ⟨start_stable dt, by norm_num [start], by norm_num [start], initial_gradient dt,
    competitor_stable dt, ?_⟩
  intro η t h
  exact (margin dt).trans (open_floor dt η t h)

def not_optimal_stmt : Prop :=
  ∀ dt η, (∀ t, Stable dt (trajectory dt η t)) →
    ∀ j : ℝ, j ≤ value dt (comparison dt) →
    ¬ Tendsto (fun t => value dt (trajectory dt η t)) atTop (𝓝 j)

theorem not_optimal : not_optimal_stmt := by
  intro dt η hs j hj hjlim
  have he := le_of_tendsto_of_tendsto tendsto_const_nhds hjlim
    (Eventually.of_forall (fun t => (minimal_trap dt).2.2.2.2.2 η t (hs t)))
  linarith

/-! ## From improving perturbations to a finite list

X is the compact closure of the chart and cost pairs. D is the open
offset ball. Y includes points where decoding fails. Only values at
feasible seeds constrain a round. The response of a finite gradient
run need not be continuous.
-/

structure Trials (X D Y : Type) [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace Y] where
  gap : X → ℝ
  seed : X → D → Y
  offset : ℕ → D
  feasible : Set Y
  score : Y → ℝ
  run : Y → ℕ → ℝ
  rate : ℕ → ℝ
  gap_nonneg : ∀ x, 0 ≤ gap x
  gap_cont : Continuous gap
  left : ∀ d, Continuous (fun x => seed x d)
  right : ∀ x, Continuous (seed x)
  dense : DenseRange offset
  opened : IsOpen feasible
  score_cont : ContinuousOn score feasible
  rate_nn : ∀ L, 0 ≤ rate L
  descent : ∀ y ∈ feasible, ∀ L, run y L ≤ score y
  improve : ∀ x, 0 < gap x → ∃ d, seed x d ∈ feasible ∧ score (seed x d) < gap x
  regular : Set Y
  repair : ∀ x, gap x = 0 → ∃ d, seed x d ∈ feasible ∧ score (seed x d) = 0 ∧
    seed x d ∈ regular
  basin : ∀ y ∈ feasible, score y = 0 → y ∈ regular → ∃ A : ℝ, ∀ᶠ z in 𝓝 y,
    z ∈ feasible ∧ ∀ L, run z L ≤ A * rate L

def listed {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace Y] (P : Trials X D Y) (x : X) (i : ℕ) :=
  P.seed x (P.offset i)

def choose_offset_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    (P : Trials X D Y) (x : X) (d : D) (U : Set Y), U ∈ 𝓝 (P.seed x d) →
    ∃ i, ∀ᶠ z in 𝓝 x, listed P z i ∈ U

theorem choose_offset : choose_offset_stmt := by
  intro X D Y tX tD tY P x d U h
  have h₁ := mem_interior_iff_mem_nhds.mpr h
  have h₂ : (P.seed x) ⁻¹' interior U ∈ 𝓝 d :=
    (P.right x).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h₁)
  obtain ⟨i, hi⟩ := P.dense.mem_nhds h₂
  refine ⟨i, ?_⟩
  have ha : listed P x i ∈ interior U := hi
  exact (P.left (P.offset i)).continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp ha)

def near_improvement_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    (P : Trials X D Y) (x : X), 0 < P.gap x →
    ∃ (i : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ z in 𝓝 x,
      listed P z i ∈ P.feasible ∧ ∀ L, P.run (listed P z i) L ≤ P.gap z - δ

theorem near_improvement : near_improvement_stmt := by
  intro X D Y tX tD tY P x hx
  obtain ⟨d, hd, he⟩ := P.improve x hx
  obtain ⟨q, hq, hq'⟩ := exists_between he
  have h₁ := P.opened.mem_nhds hd
  have h₂ : ∀ᶠ y in 𝓝 (P.seed x d), P.score y < q :=
    (P.score_cont.continuousAt h₁).eventually (gt_mem_nhds hq)
  have hu : {y | y ∈ P.feasible ∧ P.score y < q} ∈ 𝓝 (P.seed x d) :=
    inter_mem h₁ h₂
  obtain ⟨i, hi⟩ := choose_offset P x d _ hu
  obtain ⟨r, hr, hr'⟩ := exists_between hq'
  have hrn : ∀ᶠ z in 𝓝 x, r < P.gap z := P.gap_cont.continuousAt.eventually (lt_mem_nhds hr')
  refine ⟨i, r - q, sub_pos.mpr hr, ?_⟩
  filter_upwards [hi, hrn] with z hz hz'
  have hf : listed P z i ∈ P.feasible ∧ P.score (listed P z i) < q := hz
  refine ⟨hf.1, fun L => (P.descent _ hf.1 L).trans ?_⟩
  linarith [hf.2]

def near_optimum_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    (P : Trials X D Y) (x : X), P.gap x = 0 →
    ∃ (i : ℕ) (A : ℝ), ∀ᶠ z in 𝓝 x,
      listed P z i ∈ P.feasible ∧ ∀ L, P.run (listed P z i) L ≤ A * P.rate L

theorem near_optimum : near_optimum_stmt := by
  intro X D Y tX tD tY P x hx
  obtain ⟨d, hd, he, hr⟩ := P.repair x hx
  obtain ⟨A, ha⟩ := P.basin _ hd he hr
  obtain ⟨i, hi⟩ := choose_offset P x d
    {y | y ∈ P.feasible ∧ ∀ L, P.run y L ≤ A * P.rate L} ha
  exact ⟨i, A, hi⟩

def useful {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace Y] (P : Trials X D Y) (h : ℕ) : Set X :=
  {x | ∃ i < h, listed P x i ∈ P.feasible ∧ ∀ L,
    P.run (listed P x i) L ≤ P.gap x - 1 / ((h:ℝ) + 1) ∨
    P.run (listed P x i) L ≤ ((h:ℝ) + 1) * P.rate L}

def threshold_stmt : Prop :=
  ∀ (i : ℕ) (δ : ℝ), 0 < δ → ∃ h : ℕ, i < h ∧ 1 / ((h:ℝ) + 1) ≤ δ

theorem threshold : threshold_stmt := by
  intro i δ hd
  obtain ⟨n, hn⟩ := exists_nat_gt (1/δ)
  refine ⟨i+n+1, by omega, ?_⟩
  have hh : 1 < (n:ℝ)*δ := (div_lt_iff₀ hd).mp hn
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd.le]

def each_center_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    (P : Trials X D Y) (x : X), ∃ h, x ∈ interior (useful P h)

theorem each_center : each_center_stmt := by
  intro X D Y tX tD tY P x
  rcases (P.gap_nonneg x).eq_or_lt with h|h
  · obtain ⟨i, A, ha⟩ := near_optimum P x h.symm
    obtain ⟨n, hn⟩ := exists_nat_gt A
    refine ⟨i+n+1, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ha] with z hz
    refine ⟨i, by omega, hz.1, fun L => Or.inr ((hz.2 L).trans ?_)⟩
    apply mul_le_mul_of_nonneg_right _ (P.rate_nn L)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · obtain ⟨i, δ, hd, ha⟩ := near_improvement P x h
    obtain ⟨n, hi, hn⟩ := threshold i δ hd
    refine ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ha] with z hz
    exact ⟨i, hi, hz.1, fun L => Or.inl ((hz.2 L).trans (sub_le_sub_left hn _))⟩

def list_mono_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    (P : Trials X D Y) {h k : ℕ}, h ≤ k → useful P h ⊆ useful P k

theorem list_mono : list_mono_stmt := by
  intro X D Y tX tD tY P h k hle x hx
  have hk : (h:ℝ) + 1 ≤ (k:ℝ) + 1 := add_le_add (by exact_mod_cast hle) le_rfl
  obtain ⟨i, hi, hf, ha⟩ := hx
  refine ⟨i, hi.trans_le hle, hf, fun L => ?_⟩
  rcases ha L with hd|hb
  · exact Or.inl (hd.trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hk) _))
  · exact Or.inr (hb.trans (mul_le_mul_of_nonneg_right hk (P.rate_nn L)))

def uniform_list_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    [CompactSpace X] (P : Trials X D Y), ∃ h, ∀ x, x ∈ useful P h

theorem uniform_list : uniform_list_stmt := by
  intro X D Y tX tD tY compactX P
  have covered : Set.univ ⊆ ⋃ h, interior (useful P h) := by
    intro x _
    exact Set.mem_iUnion.mpr (each_center P x)
  have hd : Directed (· ⊆ ·) (fun h => interior (useful P h)) := by
    intro h k
    exact ⟨max h k, interior_mono (list_mono P (le_max_left h k)),
      interior_mono (list_mono P (le_max_right h k))⟩
  obtain ⟨h, hh⟩ := isCompact_univ.elim_directed_cover (fun n => interior (useful P n))
    (fun _ => isOpen_interior) covered hd
  exact ⟨h, fun x => interior_subset (hh (Set.mem_univ x))⟩

/-! A block contains k consecutive rounds, each offering k offsets.
The best valid trial and the incumbent compete at every round. -/

def Block {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D]
    [TopologicalSpace Y] (P : Trials X D Y) (k L : ℕ) (path : ℕ → X) : Prop :=
  ∀ t < k, P.gap (path (t+1)) ≤ P.gap (path t) ∧
    ∀ i < k, listed P (path t) i ∈ P.feasible →
      P.gap (path (t+1)) ≤ P.run (listed P (path t) i) L

def one_block_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    (P : Trials X D Y) {h k L : ℕ} {path : ℕ → X}, (∀ x, x ∈ useful P h) →
    h ≤ k → Block P k L path →
    ∀ t ≤ k, P.gap (path t) ≤ ((h:ℝ)+1) * P.rate L ∨
      P.gap (path t) ≤ P.gap (path 0) - (t:ℝ) * (1 / ((h:ℝ)+1))

theorem one_block : one_block_stmt := by
  intro X D Y tX tD tY P h k L path hu hh hb t ht
  induction t with
  | zero => exact Or.inr (by simp)
  | succ t ih =>
    obtain ⟨hm, he⟩ := hb t ht
    rcases ih (Nat.le_of_succ_le ht) with hr|hd
    · exact Or.inl (hm.trans hr)
    obtain ⟨i, hi, hf, ha⟩ := hu (path t)
    have hnext := he i (hi.trans_le hh) hf
    rcases ha L with hi'|hr
    · right
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
    · exact Or.inl (hnext.trans hr)

def large_block_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    [CompactSpace X] (P : Trials X D Y) (B : ℝ),
    ∃ (k : ℕ) (A : ℝ), 0 < k ∧ 0 < A ∧ ∀ (L : ℕ) (path : ℕ → X), P.gap (path 0) ≤ B →
      Block P k L path → P.gap (path k) ≤ A * P.rate L

theorem large_block : large_block_stmt := by
  intro X D Y tX tD tY compactX P B
  obtain ⟨h, hu⟩ := uniform_list P
  obtain ⟨n, hn⟩ := exists_nat_gt (B * ((h:ℝ)+1))
  let k := n + h + 1
  have hk : h ≤ k := by unfold k; omega
  have hk' : B < (k:ℝ) * (1 / ((h:ℝ)+1)) := by
    rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
    unfold k
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) h]
  refine ⟨k, (h:ℝ)+1, Nat.succ_pos _, by positivity, ?_⟩
  intro L path h₀ hb
  rcases one_block P hu hk hb k le_rfl with hr|hd
  · exact hr
  · linarith [P.gap_nonneg (path k)]

def dyadic_block_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    [CompactSpace X] (P : Trials X D Y) (B : ℝ),
    ∃ (k : ℕ) (A : ℝ), 0 < k ∧ 0 < A ∧
      ∀ (s : ℕ), k ≤ s → ∀ (path : ℕ → X) (J : ℝ), P.gap (path 0) ≤ B →
        Block P k (2^(s-k)) path → J ≤ P.gap (path k) → J ≤ A * P.rate (2^(s-k))

theorem dyadic_block : dyadic_block_stmt := by
  intro X D Y tX tD tY compactX P B
  obtain ⟨k, A, hk, ha, hb⟩ := large_block P B
  exact ⟨k, A, hk, ha, fun s _ path J h₀ he hj =>
    hj.trans (hb (2^(s-k)) path h₀ he)⟩

/-! ## Oracle counts for a schedule which never uses the list length -/

def weight (s : ℕ) : ℕ := ∑ i ∈ range s, (i+1)^2 * 2^(s-(i+1))

def stagePrice (s : ℕ) : ℕ :=
  ∑ i ∈ range s, (i+1)^2 * (1 + 2*2^(s-(i+1)))

def price (s : ℕ) : ℕ := 1 + ∑ i ∈ range s, stagePrice (i+1)

def work_step_stmt : Prop :=
  ∀ s, weight (s+1) = 2 * weight s + (s+1)^2

theorem work_step : work_step_stmt := by
  intro s
  unfold weight
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show s+1-(i+1) = s-(i+1)+1 by omega, pow_succ]
  ring

def weight_exact_stmt : Prop :=
  ∀ s, weight s + s^2 + 4*s + 6 = 6 * 2^s

theorem weight_exact : weight_exact_stmt := by
  intro s
  induction s with
  | zero => simp [weight]
  | succ s ih =>
    rw [work_step, pow_succ 2 s]
    calc
      _ = 2 * (weight s + s^2 + 4*s + 6) := by ring
      _ = _ := by rw [ih]; ring

def stage_bound_stmt : Prop :=
  ∀ s, stagePrice s ≤ 18 * 2^s

theorem stage_bound : stage_bound_stmt := by
  intro s
  calc
    stagePrice s ≤ 3 * weight s := by
      unfold stagePrice weight
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hp : 0 < 2^(s-(i+1)) := pow_pos (by decide : 0 < (2:ℕ)) _
      rw [mul_left_comm 3]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by have := weight_exact s; omega

def price_bound_stmt : Prop :=
  ∀ s, price s + 35 ≤ 36 * 2^s

theorem price_bound : price_bound_stmt := by
  intro s
  induction s with
  | zero => simp [price]
  | succ s ih =>
    have e : price (s+1) = price s + stagePrice (s+1) := by
      unfold price
      rw [sum_range_succ, add_assoc]
    have h := stage_bound (s+1)
    rw [e, pow_succ]
    rw [pow_succ] at h
    omega

def take_stage_stmt : Prop :=
  ∀ (N : ℕ), ∃ s : ℕ, (s = 0 ∨ price s ≤ N) ∧ N+1 ≤ 74 * 2^s

theorem take_stage : take_stage_stmt := by
  intro N
  induction N with
  | zero => exact ⟨0, Or.inl rfl, by decide⟩
  | succ N ih =>
    obtain ⟨s, h, hb⟩ := ih
    by_cases hnext : N+1+1 ≤ 74 * 2^s
    · exact ⟨s, by omega, hnext⟩
    have he := price_bound (s+1)
    rw [pow_succ] at he
    refine ⟨s+1, Or.inr (by omega), ?_⟩
    rw [pow_succ]
    omega

def Scheduled {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    (P : Trials X D Y) (B : ℝ) (inc : ℕ → ℝ) : Prop :=
  (∀ N, 0 ≤ inc N ∧ inc N ≤ B) ∧
    ∀ (N s : ℕ), price s ≤ N → ∀ k, 0 < k → k ≤ s → ∃ path : ℕ → X,
      P.gap (path 0) ≤ B ∧ Block P k (2^(s-k)) path ∧ inc N ≤ P.gap (path k)

def scale_time_stmt : Prop :=
  ∀ {N s k : ℕ}, N+1 ≤ 74 * 2^s → k ≤ s →
    (N:ℝ)+1 ≤ (74*2^k : ℝ)*(((2^(s-k):ℕ):ℝ)+1)

theorem scale_time : scale_time_stmt := by
  intro N s k hn hk
  have h : N+1 ≤ (74*2^k)*(2^(s-k)+1) := by
    calc
      _ ≤ 74 * 2^s := hn
      _ = (74*2^k)*2^(s-k) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact_mod_cast h

def any_budget_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    [CompactSpace X] (P : Trials X D Y) (B β : ℝ), 0 ≤ B → 0 ≤ β →
    (∀ L, P.rate L * ((L:ℝ)+1)^β ≤ 1) →
    ∃ C : ℝ, 0 < C ∧ ∀ inc, Scheduled P B inc → ∀ N,
      inc N ≤ C / ((N:ℝ)+1)^β

theorem any_budget : any_budget_stmt := by
  intro X D Y tX tD tY compactX P B β hB hβ hr
  obtain ⟨k, A, hk, ha, hb⟩ := large_block P B
  let M := (74 * 2^k : ℝ)
  have hM : 0 < M := by unfold M; positivity
  have hm := Real.rpow_pos_of_pos hM β
  refine ⟨(B+A) * M^β, by positivity, ?_⟩
  intro inc H N
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) β)]
  obtain ⟨s, hs, hn⟩ := take_stage N
  obtain ⟨hi, hi'⟩ := H.1 N
  by_cases hks : k ≤ s
  · have hc := H.2 N s (hs.resolve_left (by omega)) k hk hks
    obtain ⟨path, h₀, he, hj⟩ := hc
    let L := (2^(s-k) : ℕ)
    have hu : inc N ≤ A * P.rate L := hj.trans (hb _ path h₀ he)
    have hscale : (N:ℝ)+1 ≤ M * ((L:ℝ)+1) := scale_time hn hks
    have hpow := Real.rpow_le_rpow (by positivity) hscale hβ
    rw [Real.mul_rpow hM.le (by positivity)] at hpow
    calc
      _ ≤ inc N * (M^β * ((L:ℝ)+1)^β) := mul_le_mul_of_nonneg_left hpow hi
      _ ≤ A * P.rate L * (M^β * ((L:ℝ)+1)^β) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (A * (P.rate L * ((L:ℝ)+1)^β)) * M^β := by ring
      _ ≤ (B+A) * M^β := by
        apply mul_le_mul_of_nonneg_right _ hm.le
        nlinarith [hr L]
  · have hd : N+1 ≤ 74 * 2^k :=
      hn.trans (Nat.mul_le_mul_left 74 (Nat.pow_le_pow_right (by decide) (by omega)))
    have hp : (N:ℝ)+1 ≤ M := by unfold M; exact_mod_cast hd
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow (by positivity) hp hβ)
      (by positivity) (by positivity)

def geometric_budget_stmt : Prop :=
  ∀ {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    [CompactSpace X] (P : Trials X D Y) (B a : ℝ), 0 ≤ B → 0 < a →
    (∀ L, P.rate L ≤ Real.exp (-a * L)) →
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ inc, Scheduled P B inc → ∀ N,
      inc N ≤ C * Real.exp (-σ * N)

theorem geometric_budget : geometric_budget_stmt := by
  intro X D Y tX tD tY compactX P B a hB ha hr
  obtain ⟨k, A, hk, hA, hb⟩ := large_block P B
  let M := (74 * 2^k : ℝ)
  have hM : 0 < M := by unfold M; positivity
  have he : 0 ≤ B * Real.exp a := mul_nonneg hB (Real.exp_pos a).le
  refine ⟨B * Real.exp a + A, a/M, by linarith, by positivity, ?_⟩
  intro inc H N
  have hslope : ∀ t : ℝ, (N:ℝ) ≤ M * t → a / M * N ≤ a * t := by
    intro t ht
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    nlinarith [mul_le_mul_of_nonneg_left ht ha.le]
  obtain ⟨s, hs, hn⟩ := take_stage N
  have hn' : N ≤ 74 * 2^s := (Nat.le_succ N).trans hn
  by_cases hks : k ≤ s
  · obtain ⟨path, h₀, hu, hj⟩ := H.2 N s (hs.resolve_left (by omega)) k hk hks
    let L := (2^(s-k) : ℕ)
    have hp : N ≤ (74*2^k)*L := by
      unfold L
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hks]
      exact hn'
    have hd := hslope (L:ℝ) (by unfold M; exact_mod_cast hp)
    have hx : Real.exp (-a * L) ≤ Real.exp (-(a/M) * N) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ A * P.rate L := hj.trans (hb _ path h₀ hu)
      _ ≤ A * Real.exp (-(a/M) * N) := mul_le_mul_of_nonneg_left ((hr L).trans hx) hA.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have hp : N ≤ 74 * 2^k :=
      hn'.trans (Nat.mul_le_mul_left 74 (Nat.pow_le_pow_right (by decide) (by omega)))
    have hd := hslope 1 (by rw [mul_one]; unfold M; exact_mod_cast hp)
    have hx : 1 ≤ Real.exp (a + -(a/M)*N) := Real.one_le_exp (by linarith)
    calc
      _ ≤ B := (H.1 N).2
      _ = B * 1 := (mul_one _).symm
      _ ≤ B * Real.exp (a + -(a/M)*N) := mul_le_mul_of_nonneg_left hx hB
      _ = B * Real.exp a * Real.exp (-(a/M)*N) := by rw [Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-! ## Minimal realization tangent space

Use the left factors G D^j and their formal first variations. The
derivative of every Markov parameter is zero precisely for changes
of state basis in a reachable and observable realization.
-/

abbrev Vec (n : ℕ) := Fin n → ℝ

structure Variation (n p m : ℕ) where
  D : Vec n →ₗ[ℝ] Vec n
  E : Vec p →ₗ[ℝ] Vec n
  G : Vec n →ₗ[ℝ] Vec m
  dD : Vec n →ₗ[ℝ] Vec n
  dE : Vec p →ₗ[ℝ] Vec n
  dG : Vec n →ₗ[ℝ] Vec m

def rows {n p m : ℕ} (K : Variation n p m) : ℕ → (Vec n →ₗ[ℝ] Vec m)
  | 0 => K.G
  | j+1 => (rows K j).comp K.D

def changeRows {n p m : ℕ} (K : Variation n p m) : ℕ → (Vec n →ₗ[ℝ] Vec m)
  | 0 => K.dG
  | j+1 => (changeRows K j).comp K.D + (rows K j).comp K.dD

def Silent {n p m : ℕ} (K : Variation n p m) (x dx : Vec n) : Prop :=
  ∀ j, rows K j dx + changeRows K j x = 0

def Reachable {n p m : ℕ} (K : Variation n p m) : Prop :=
  ∀ S : Submodule ℝ (Vec n), (∀ u, K.E u ∈ S) → (∀ x ∈ S, K.D x ∈ S) → ∀ x, x ∈ S

def Observable {n p m : ℕ} (K : Variation n p m) : Prop :=
  ∀ x y, (∀ j, rows K j x = rows K j y) → x = y

def silent_add_stmt : Prop :=
  ∀ {n p m : ℕ} {K : Variation n p m} {x u y v}, Silent K x u → Silent K y v →
    Silent K (x+y) (u+v)

theorem silent_add : silent_add_stmt := by
  intro n p m K x u y v hu hv j
  rw [map_add, map_add, add_add_add_comm, hu j, hv j, zero_add]

def silent_mul_stmt : Prop :=
  ∀ {n p m : ℕ} {K : Variation n p m} {x u}, Silent K x u →
    ∀ r : ℝ, Silent K (r • x) (r • u)

theorem silent_mul : silent_mul_stmt := by
  intro n p m K x u hu r j
  rw [map_smul, map_smul, ← smul_add, hu j, smul_zero]

def silent_next_stmt : Prop :=
  ∀ {n p m : ℕ} {K : Variation n p m} {x u}, Silent K x u →
    Silent K (K.D x) (K.dD x + K.D u)

theorem silent_next : silent_next_stmt := by
  intro n p m K x u h j
  have ht := h (j+1)
  change rows K j (K.D u) + (changeRows K j (K.D x) + rows K j (K.dD x)) = 0 at ht
  rw [map_add, add_assoc, add_comm (rows K j (K.dD x)), add_assoc, ht]

def silent_unique_stmt : Prop :=
  ∀ {n p m : ℕ} {K : Variation n p m}, Observable K →
    ∀ {x u v}, Silent K x u → Silent K x v → u = v

theorem silent_unique : silent_unique_stmt := by
  intro n p m K ho x u v hu hv
  exact ho u v (fun j => add_right_cancel ((hu j).trans (hv j).symm))

def directions {n p m : ℕ} (K : Variation n p m) : Submodule ℝ (Vec n) where
  carrier := {x | ∃ dx, Silent K x dx}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u+v, silent_add hu hv⟩
  smul_mem' := by
    rintro r x ⟨u, hu⟩
    exact ⟨r • u, silent_mul hu r⟩

def ChangeBasis {n p m : ℕ} (K : Variation n p m) (X : Vec n →ₗ[ℝ] Vec n) : Prop :=
  (∀ u, X (K.E u) = K.dE u) ∧
  (∀ x, X (K.D x) = K.dD x + K.D (X x)) ∧
  (∀ x, K.G (X x) + K.dG x = 0)

def tangent_forward_stmt : Prop :=
  ∀ {n p m : ℕ} (K : Variation n p m), Reachable K → Observable K →
    (∀ u, Silent K (K.E u) (K.dE u)) → ∃ X, ChangeBasis K X

theorem tangent_forward : tangent_forward_stmt := by
  intro n p m K hr ho hm
  have hall : ∀ x, ∃ dx, Silent K x dx := by
    apply hr (directions K) (fun u => ⟨_, hm u⟩)
    rintro x ⟨u, hu⟩
    exact ⟨_, silent_next hu⟩
  let f := fun x => (hall x).choose
  have hf : ∀ x, Silent K x (f x) := fun x => (hall x).choose_spec
  let X : Vec n →ₗ[ℝ] Vec n := {
    toFun := f
    map_add' := fun x y => silent_unique ho (hf _) (silent_add (hf x) (hf y))
    map_smul' := fun r x => silent_unique ho (hf _) (silent_mul (hf x) r) }
  refine ⟨X, ?_, ?_, ?_⟩
  · exact fun u => silent_unique ho (hf _) (hm u)
  · exact fun x => silent_unique ho (hf _) (silent_next (hf x))
  · exact fun x => hf x 0

def tangent_reverse_stmt : Prop :=
  ∀ {n p m : ℕ} {K : Variation n p m} {X}, ChangeBasis K X →
    ∀ x, Silent K x (X x)

theorem tangent_reverse : tangent_reverse_stmt := by
  intro n p m K X hc x j
  induction j generalizing x with
  | zero => exact hc.2.2 x
  | succ j ih =>
    have ht := ih (K.D x)
    rw [hc.2.1 x, map_add] at ht
    change rows K j (K.D (X x)) + (changeRows K j (K.D x) + rows K j (K.dD x)) = 0
    rw [add_comm (rows K j (K.dD x)), add_assoc, add_comm (rows K j (K.dD x))] at ht
    exact ht

def minimal_tangent_stmt : Prop :=
  ∀ {n p m : ℕ} (K : Variation n p m), Reachable K → Observable K →
    ((∀ u, Silent K (K.E u) (K.dE u)) ↔ ∃! X, ChangeBasis K X)

theorem minimal_tangent : minimal_tangent_stmt := by
  intro n p m K hr ho
  constructor
  · intro hm
    obtain ⟨X, hx⟩ := tangent_forward K hr ho hm
    refine ⟨X, hx, ?_⟩
    intro Y hy
    exact LinearMap.ext fun x => silent_unique ho (tangent_reverse hy x) (tangent_reverse hx x)
  · rintro ⟨X, hx, _⟩ u
    rw [← hx.1 u]
    exact tangent_reverse hx _

end

end DirectLoop

-- Public statement comparisons and dependency reports.
example : DirectLoop.criteria_stmt := DirectLoop.criteria
#print axioms DirectLoop.criteria
example : DirectLoop.scale_pos_stmt := DirectLoop.scale_pos
#print axioms DirectLoop.scale_pos
example : DirectLoop.solve_continuous_stmt := DirectLoop.solve_continuous
#print axioms DirectLoop.solve_continuous
example : DirectLoop.solve_discrete_stmt := DirectLoop.solve_discrete
#print axioms DirectLoop.solve_discrete
example : DirectLoop.has_moments_stmt := DirectLoop.has_moments
#print axioms DirectLoop.has_moments
example : DirectLoop.cost_identity_stmt := DirectLoop.cost_identity
#print axioms DirectLoop.cost_identity
example : DirectLoop.stationary_cost_stmt := DirectLoop.stationary_cost
#print axioms DirectLoop.stationary_cost
example : DirectLoop.attained_cost_stmt := DirectLoop.attained_cost
#print axioms DirectLoop.attained_cost
example : DirectLoop.poly_pos_stmt := DirectLoop.poly_pos
#print axioms DirectLoop.poly_pos
example : DirectLoop.nonnegative_branch_stmt := DirectLoop.nonnegative_branch
#print axioms DirectLoop.nonnegative_branch
example : DirectLoop.start_stable_stmt := DirectLoop.start_stable
#print axioms DirectLoop.start_stable
example : DirectLoop.competitor_stable_stmt := DirectLoop.competitor_stable
#print axioms DirectLoop.competitor_stable
example : DirectLoop.initial_value_stmt := DirectLoop.initial_value
#print axioms DirectLoop.initial_value
example : DirectLoop.comparison_value_stmt := DirectLoop.comparison_value
#print axioms DirectLoop.comparison_value
example : DirectLoop.margin_stmt := DirectLoop.margin
#print axioms DirectLoop.margin
example : DirectLoop.gain_diff_stmt := DirectLoop.gain_diff
#print axioms DirectLoop.gain_diff
example : DirectLoop.pole_diff_stmt := DirectLoop.pole_diff
#print axioms DirectLoop.pole_diff
example : DirectLoop.gradient_formula_stmt := DirectLoop.gradient_formula
#print axioms DirectLoop.gradient_formula
example : DirectLoop.nonzero_slope_stmt := DirectLoop.nonzero_slope
#print axioms DirectLoop.nonzero_slope
example : DirectLoop.initial_gradient_stmt := DirectLoop.initial_gradient
#print axioms DirectLoop.initial_gradient
example : DirectLoop.symmetric_step_stmt := DirectLoop.symmetric_step
#print axioms DirectLoop.symmetric_step
example : DirectLoop.symmetry_stmt := DirectLoop.symmetry
#print axioms DirectLoop.symmetry
example : DirectLoop.open_floor_stmt := DirectLoop.open_floor
#print axioms DirectLoop.open_floor
example : DirectLoop.minimal_trap_stmt := DirectLoop.minimal_trap
#print axioms DirectLoop.minimal_trap
example : DirectLoop.not_optimal_stmt := DirectLoop.not_optimal
#print axioms DirectLoop.not_optimal
example : DirectLoop.choose_offset_stmt := DirectLoop.choose_offset
#print axioms DirectLoop.choose_offset
example : DirectLoop.near_improvement_stmt := DirectLoop.near_improvement
#print axioms DirectLoop.near_improvement
example : DirectLoop.near_optimum_stmt := DirectLoop.near_optimum
#print axioms DirectLoop.near_optimum
example : DirectLoop.threshold_stmt := DirectLoop.threshold
#print axioms DirectLoop.threshold
example : DirectLoop.each_center_stmt := DirectLoop.each_center
#print axioms DirectLoop.each_center
example : DirectLoop.list_mono_stmt := DirectLoop.list_mono
#print axioms DirectLoop.list_mono
example : DirectLoop.uniform_list_stmt := DirectLoop.uniform_list
#print axioms DirectLoop.uniform_list
example : DirectLoop.one_block_stmt := DirectLoop.one_block
#print axioms DirectLoop.one_block
example : DirectLoop.large_block_stmt := DirectLoop.large_block
#print axioms DirectLoop.large_block
example : DirectLoop.dyadic_block_stmt := DirectLoop.dyadic_block
#print axioms DirectLoop.dyadic_block
example : DirectLoop.work_step_stmt := DirectLoop.work_step
#print axioms DirectLoop.work_step
example : DirectLoop.weight_exact_stmt := DirectLoop.weight_exact
#print axioms DirectLoop.weight_exact
example : DirectLoop.stage_bound_stmt := DirectLoop.stage_bound
#print axioms DirectLoop.stage_bound
example : DirectLoop.price_bound_stmt := DirectLoop.price_bound
#print axioms DirectLoop.price_bound
example : DirectLoop.take_stage_stmt := DirectLoop.take_stage
#print axioms DirectLoop.take_stage
example : DirectLoop.scale_time_stmt := DirectLoop.scale_time
#print axioms DirectLoop.scale_time
example : DirectLoop.any_budget_stmt := DirectLoop.any_budget
#print axioms DirectLoop.any_budget
example : DirectLoop.geometric_budget_stmt := DirectLoop.geometric_budget
#print axioms DirectLoop.geometric_budget
example : DirectLoop.silent_add_stmt := DirectLoop.silent_add
#print axioms DirectLoop.silent_add
example : DirectLoop.silent_mul_stmt := DirectLoop.silent_mul
#print axioms DirectLoop.silent_mul
example : DirectLoop.silent_next_stmt := DirectLoop.silent_next
#print axioms DirectLoop.silent_next
example : DirectLoop.silent_unique_stmt := DirectLoop.silent_unique
#print axioms DirectLoop.silent_unique
example : DirectLoop.tangent_forward_stmt := DirectLoop.tangent_forward
#print axioms DirectLoop.tangent_forward
example : DirectLoop.tangent_reverse_stmt := DirectLoop.tangent_reverse
#print axioms DirectLoop.tangent_reverse
example : DirectLoop.minimal_tangent_stmt := DirectLoop.minimal_tangent
#print axioms DirectLoop.minimal_tangent

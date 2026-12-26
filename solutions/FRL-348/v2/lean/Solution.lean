import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# Gaussian thresholding at a fixed budget

Use a reference experiment with common drift zero. At round t the
information F t includes all earlier observations, the randomization
used in choosing the arm, and the current arm, but the next draw is
fresh. A policy is evaluated under every mean vector on this *same*
space by the sequential Gaussian likelihood. The symbol none denotes
a discarded pull replaced by learner noise. Actual pulls take values
some i. All time intervals are zero based, with the right end excluded.

The proof of the converse uses a separate deterministic switch for
each possible least sampled label, and transfers probability on the
corresponding prefix event. This avoids selecting a stationary law
after conditioning on a future observation.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace AllSigns

noncomputable section

structure Noise (Ω : Type) [m : MeasurableSpace Ω] where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  Y : ℕ → Ω → ℝ
  F : ℕ → MeasurableSpace Ω
  inc : Monotone F
  sub : ∀ t, F t ≤ m
  obs : ∀ t, Measurable[F (t+1)] (Y t)
  normal : ∀ t, P.map (Y t) = gaussianReal 0 1
  fresh : ∀ t (f : Ω → ℝ), Measurable[F t] f → IndepFun f (Y t) P

abbrev Moves (β Ω : Type) := ℕ → Ω → Option β
abbrev Drift (β : Type) := ℕ → Option β → ℝ

def pre {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) :=
  ∀ t i, MeasurableSet[Z.F t] {ω | a t ω = i}

def pay (x b : ℝ) := b*x-b^2/2

def ell {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω)
    (u : Drift β) (T : ℕ) (ω : Ω) :=
  ∑ t ∈ range T, pay (Z.Y t ω) (u t (a t ω))

def wt {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω)
    (u : Drift β) (T : ℕ) (ω : Ω) := Real.exp (ell Z a u T ω)

def mass {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω)
    (u : Drift β) (T : ℕ) (E : Set Ω) := ∫ ω in E, wt Z a u T ω ∂Z.P

def gain_one_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω)
    (t : ℕ) (b : ℝ), Integrable (fun ω => Real.exp (pay (Z.Y t ω) b)) Z.P ∧
    (∫ ω, Real.exp (pay (Z.Y t ω) b) ∂Z.P) = 1
theorem gain_one : gain_one_stmt := by
  intro Ω _ Z t b
  letI := Z.prob
  have h : Integrable (fun ω => Real.exp (b*Z.Y t ω)) Z.P := by
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal (Z.normal t)]
    exact Real.exp_pos _
  have he (ω) : Real.exp (pay (Z.Y t ω) b) =
      Real.exp (-(b^2/2)) * Real.exp (b*Z.Y t ω) := by
    rw [← Real.exp_add]
    unfold pay
    congr 1
    ring
  simp_rw [he]
  refine ⟨h.const_mul _,?_⟩
  rw [integral_const_mul]
  change _ * mgf (Z.Y t) Z.P b = _
  rw [mgf_gaussianReal (Z.normal t),NNReal.coe_one,zero_mul,zero_add,one_mul,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero]

def predictable_factor_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (t : ℕ) (b : ℝ) (f : Ω → ℝ), Measurable[Z.F t] f →
    Integrable f Z.P → Integrable (fun ω => f ω * Real.exp (pay (Z.Y t ω) b)) Z.P ∧
    (∫ ω, f ω * Real.exp (pay (Z.Y t ω) b) ∂Z.P) = ∫ ω, f ω ∂Z.P
theorem predictable_factor : predictable_factor_stmt := by
  intro Ω _ Z t b f hf hfi
  obtain ⟨hg,he⟩ := gain_one Z t b
  have hi : IndepFun f (fun ω => Real.exp (pay (Z.Y t ω) b)) Z.P := by
    apply (Z.fresh t f hf).comp (φ := id) (ψ := fun x => Real.exp (pay x b)) measurable_id
    exact ((measurable_const.mul measurable_id).sub measurable_const).exp
  refine ⟨hi.integrable_mul hfi hg,?_⟩
  rw [hi.integral_fun_mul_eq_mul_integral hfi.aestronglyMeasurable hg.aestronglyMeasurable,
    he,mul_one]

def choose_measurable_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (a : Ω → β) (f : β → ℝ), (∀ i, MeasurableSet {ω | a ω=i}) →
    Measurable (fun ω => f (a ω))
theorem choose_measurable : choose_measurable_stmt := by
  classical
  intro β Ω _ _ a f ha
  have he : (fun ω => f (a ω)) = fun ω =>
      ∑ i : β, {x | a x=i}.indicator (fun _ => f i) ω := by
    ext ω
    simp [Set.indicator]
  rw [he]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (ha i)

def seen_weight_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β), pre Z a →
    ∀ t, Measurable[Z.F t] (wt Z a u t)
theorem seen_weight : seen_weight_stmt := by
  intro β Ω _ _ Z a u ha t
  apply Measurable.exp
  apply Finset.measurable_sum
  intro s hs
  have hst := mem_range.mp hs
  have hY := (Z.obs s).mono (Z.inc hst) le_rfl
  have hA := (@choose_measurable (Option β) Ω _ (Z.F s) (a s) (u s) (ha s)).mono (Z.inc hst.le) le_rfl
  exact (hA.mul hY).sub ((hA.pow_const 2).div_const 2)

def draw_step_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β) (t : ℕ) (f : Ω → ℝ),
    pre Z a → Measurable[Z.F t] f → Integrable f Z.P →
    Integrable (fun ω => f ω * Real.exp (pay (Z.Y t ω) (u t (a t ω)))) Z.P ∧
    (∫ ω, f ω * Real.exp (pay (Z.Y t ω) (u t (a t ω))) ∂Z.P) = ∫ ω, f ω ∂Z.P
theorem draw_step : draw_step_stmt := by
  classical
  intro β Ω _ m Z a u t f ha hf hi
  let g (i : Option β) := {x | a t x=i}.indicator f
  let k (i : Option β) (ω : Ω) := g i ω * Real.exp (pay (Z.Y t ω) (u t i))
  have hg (i) : Integrable (g i) Z.P := hi.indicator (Z.sub t _ (ha t i))
  have hs (i) : Integrable (k i) Z.P ∧ (∫ ω, k i ω ∂Z.P) = ∫ ω, g i ω ∂Z.P :=
    predictable_factor Z t (u t i) (g i) (hf.indicator (ha t i)) (hg i)
  have he : (fun ω => f ω * Real.exp (pay (Z.Y t ω) (u t (a t ω)))) =
      fun ω => ∑ i, k i ω := by
    ext ω
    rw [sum_eq_single (a t ω)]
    · simp [k,g]
    · intro i _ h
      simp [k,g,Ne.symm h]
    · simp
  rw [he]
  refine ⟨integrable_finset_sum _ fun i _ => (hs i).1,?_⟩
  rw [integral_finset_sum _ (fun i _ => (hs i).1)]
  simp_rw [fun i => (hs i).2]
  rw [← integral_finset_sum _ (fun i _ => hg i)]
  congr 1
  ext ω
  rw [sum_eq_single (a t ω)]
  · simp [g]
  · intro i _ h
    simp [g,Ne.symm h]
  · simp

def step_wt_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β) (t : ℕ),
    wt Z a u (t+1) = fun ω => wt Z a u t ω * Real.exp (pay (Z.Y t ω) (u t (a t ω)))
theorem step_wt : step_wt_stmt := by
  intro β Ω _ Z a u t
  ext ω
  simp [wt,ell,sum_range_succ,Real.exp_add]

def normalized_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β), pre Z a →
    ∀ t, Integrable (wt Z a u t) Z.P ∧ (∫ ω, wt Z a u t ω ∂Z.P) = 1
theorem normalized : normalized_stmt := by
  intro β Ω _ _ Z a u ha t
  letI := Z.prob
  induction t with
  | zero =>
    unfold wt ell
    simp
  | succ t ih =>
    rw [step_wt]
    exact (draw_step Z a u t _ ha (seen_weight Z a u ha t) ih.1).imp_right
      fun h => h.trans ih.2

def prefix_mass_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β) (E : Set Ω) (s T : ℕ),
    pre Z a → MeasurableSet[Z.F s] E → s ≤ T → mass Z a u T E = mass Z a u s E
theorem prefix_mass : prefix_mass_stmt := by
  intro β Ω _ _ Z a u E s T ha he h
  induction T, h using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    refine Eq.trans ?_ ih
    have hE := Z.inc ht _ he
    have hM := Z.sub t _ hE
    have hs := (draw_step Z a u t (E.indicator (wt Z a u t)) ha
      ((seen_weight Z a u ha t).indicator hE)
      ((normalized Z a u ha t).1.indicator hM)).2
    unfold mass
    rw [← integral_indicator hM,← integral_indicator hM,step_wt]
    refine Eq.trans ?_ hs
    congr 1
    ext ω
    by_cases b : ω ∈ E <;> simp [b]

def same_prefix_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u v : Drift β) (E : Set Ω) (s T : ℕ),
    pre Z a → MeasurableSet[Z.F s] E → s ≤ T → (∀ t, t < s → u t=v t) →
    mass Z a u T E = mass Z a v T E
theorem same_prefix : same_prefix_stmt := by
  intro β Ω _ _ Z a u v E s T ha he h huv
  rw [prefix_mass Z a u E s T ha he h,prefix_mass Z a v E s T ha he h]
  have hh : wt Z a u s = wt Z a v s := by
    funext ω
    unfold wt ell
    congr 1
    exact sum_congr rfl fun t ht => by rw [huv t (mem_range.mp ht)]
  unfold mass
  rw [hh]

def many_mass_stmt : Prop := ∀ {β Ω ι : Type} [Fintype β] [Fintype ι] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β) (T : ℕ) (E : ι → Set Ω),
    pre Z a → (∀ i, MeasurableSet (E i)) → (∀ ω, ∃ i, ω ∈ E i) →
    1 ≤ ∑ i, mass Z a u T (E i)
theorem many_mass : many_mass_stmt := by
  intro β Ω ι _ _ _ Z a u T E ha hE hc
  obtain ⟨hf,he⟩ := normalized Z a u ha T
  let g (i : ι) := (E i).indicator (wt Z a u T)
  have hg (i) : Integrable (g i) Z.P := hf.indicator (hE i)
  have heq (i) : mass Z a u T (E i) = ∫ ω, g i ω ∂Z.P := (integral_indicator (hE i)).symm
  simp_rw [heq]
  rw [← integral_finset_sum _ (fun i _ => hg i),← he]
  apply integral_mono hf (integrable_finset_sum _ fun i _ => hg i)
  intro ω
  obtain ⟨i,hi⟩ := hc ω
  exact le_trans (le_of_eq (Set.indicator_of_mem hi _).symm)
    (single_le_sum (f := fun j => g j ω)
      (fun j _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (mem_univ i))

def far {β : Type} (u v : Drift β) (h : ℝ) : Drift β :=
  fun t i => u t i + h*(u t i-v t i)

def energy {β Ω : Type} (a : Moves β Ω) (u v : Drift β) (T : ℕ) (ω : Ω) :=
  ∑ t ∈ range T, (u t (a t ω)-v t (a t ω))^2

def square_identity_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u v : Drift β) (T : ℕ) (h : ℝ) (ω : Ω),
    ell Z a (far u v h) T ω =
      ell Z a u T ω + h*(ell Z a u T ω-ell Z a v T ω) -
        h*(1+h)/2 * energy a u v T ω
theorem square_identity : square_identity_stmt := by
  intro β Ω _ Z a u v T h ω
  unfold ell energy
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  unfold pay far
  ring

def change_point_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u v : Drift β) (T : ℕ) (h b c : ℝ) (ω : Ω),
    0 < h → c + h*(1+h)/2 * energy a u v T ω ≤ h*b →
    wt Z a u T ω ≤ Real.exp b * wt Z a v T ω +
      Real.exp (-c) * wt Z a (far u v h) T ω
theorem change_point : change_point_stmt := by
  intro β Ω _ Z a u v T h b c ω hh hc
  unfold wt
  rw [← Real.exp_add,← Real.exp_add]
  rcases le_or_gt (ell Z a u T ω) (b+ell Z a v T ω) with hl|hl
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    rw [Real.exp_le_exp,square_identity]
    linarith [mul_lt_mul_of_pos_left hl hh]

def transfer_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u v : Drift β) (T : ℕ) (h b c : ℝ) (E D : Set Ω),
    pre Z a → MeasurableSet E → MeasurableSet D → E ⊆ D → 0 < h →
    (∀ ω ∈ E, c + h*(1+h)/2 * energy a u v T ω ≤ h*b) →
    mass Z a u T E ≤ Real.exp b * mass Z a v T D + Real.exp (-c)
theorem transfer : transfer_stmt := by
  intro β Ω _ _ Z a u v T h b c E D ha he hd hs hh hc
  obtain ⟨hf,hm⟩ := normalized Z a (far u v h) ha T
  have hI := (normalized Z a u ha T).1.indicator he
  have hJ := (normalized Z a v ha T).1.indicator hd
  unfold mass
  rw [← integral_indicator he,← integral_indicator hd]
  have hx : Real.exp (-c) = ∫ ω, Real.exp (-c) * wt Z a (far u v h) T ω ∂Z.P := by
    rw [integral_const_mul,hm,mul_one]
  rw [hx,← integral_const_mul,← integral_add (hJ.const_mul _) (hf.const_mul _)]
  apply integral_mono hI ((hJ.const_mul _).add (hf.const_mul _))
  intro ω
  simp only [Pi.add_apply]
  by_cases bE : ω ∈ E
  · rw [Set.indicator_of_mem bE,Set.indicator_of_mem (hs bE)]
    exact change_point Z a u v T h b c ω hh (hc ω bE)
  · rw [Set.indicator_of_notMem bE]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le
      (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-! The least-count cover at the switching time. -/

structure Policy (β Ω : Type) where
  acts : Moves β Ω
  report : Ω → β → Bool

def legal {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (A : Policy β Ω) :=
  pre Z A.acts ∧ ∀ s, MeasurableSet {ω | A.report ω=s}

def signVec {β : Type} (μ : β → ℝ) (i : β) : Bool := decide (0 < μ i)

def err {β Ω : Type} (A : Policy β Ω) (μ : β → ℝ) : Set Ω :=
  {ω | A.report ω ≠ signVec μ}

def fixed {β : Type} (μ : β → ℝ) : Drift β := fun _ i => i.elim 0 μ

def risk {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (A : Policy β Ω)
    (T : ℕ) (μ : β → ℝ) := mass Z A.acts (fixed μ) T (err A μ)

def err_meas_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (A : Policy β Ω) (μ : β → ℝ), legal Z A → MeasurableSet (err A μ)
theorem err_meas : err_meas_stmt := by
  intro β Ω _ Z A μ ha
  exact (ha.2 (signVec μ)).compl

def tally {β Ω : Type} [DecidableEq β] (a : Moves β Ω) (n : ℕ) (i : β) (ω : Ω) : ℝ :=
  ∑ t ∈ range n, if a t ω=some i then (1:ℝ) else 0

def count_meas_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω), pre Z a →
    ∀ n i, Measurable[Z.F n] (tally a n i)
theorem count_meas : count_meas_stmt := by
  intro β Ω _ _ Z a ha n i
  apply Finset.measurable_sum
  intro s hs
  exact Measurable.ite (Z.inc (mem_range.mp hs).le _ (ha s (some i)))
    measurable_const measurable_const

def count_budget_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    (a : Moves β Ω) (n : ℕ) (ω : Ω), ∑ i, tally a n i ω ≤ (n:ℝ)
theorem count_budget : count_budget_stmt := by
  intro β Ω _ _ a n ω
  unfold tally
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ range n, (1:ℝ) := by
      apply sum_le_sum
      intro t _
      cases a t ω <;> simp
    _ = _ := by simp

def small {β Ω : Type} [Fintype β] [DecidableEq β]
    (a : Moves β Ω) (m : ℕ) (i : β) :=
  {ω | tally a (Fintype.card β*m) i ω ≤ (m:ℝ)}

def low_count_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (a : Moves β Ω) (m : ℕ) (ω : Ω), ∃ i, ω ∈ small a m i
theorem low_count : low_count_stmt := by
  intro β Ω _ _ _ a m ω
  have hs : ∑ i, tally a (Fintype.card β*m) i ω ≤ ∑ _ : β, (m:ℝ) := by
    simpa using count_budget a (Fintype.card β*m) ω
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨i,hi⟩

def unitAlt {β : Type} [DecidableEq β] (j : Option β) (i : β) : ℝ :=
  if some i=j then -1 else 1

def flip_different_stmt : Prop := ∀ {β : Type} [DecidableEq β] (i : β),
    signVec (unitAlt none) ≠ signVec (unitAlt (some i))
theorem flip_different : flip_different_stmt := by
  intro β _ i h
  have hh := congrFun h i
  norm_num [signVec,unitAlt,show some i ≠ (none : Option β) by simp] at hh

def level (K : ℕ) := ((K:ℝ)-1)/(K+1)
def price (K : ℕ) := 4*(K:ℝ)/(K+1)^2

def switch {β : Type} [DecidableEq β] (i : β) (n : ℕ) (l : ℝ) : Drift β :=
  fun t j => if n ≤ t ∧ j=some i then -l else j.elim 0 (fun _ => l)

def range_price_stmt : Prop := ∀ K : ℕ, 2 ≤ K →
    0 < level K ∧ level K < 1 ∧ 0 < price K ∧ price K < 1 ∧
    (1-level K)^2+4*level K/(K+1)=price K
theorem range_price : range_price_stmt := by
  intro K hk
  have h : (2:ℝ) ≤ K := by exact_mod_cast hk
  have ht : 0 < (K:ℝ)-1 := by linarith
  unfold level price
  refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos ht]
  · field_simp
    ring

def prefix_same_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (i : β) (m T : ℕ) (l : ℝ),
    pre Z a → Fintype.card β*m ≤ T →
    mass Z a (fixed (fun _ => l)) T (small a m i) =
    mass Z a (switch i (Fintype.card β*m) l) T (small a m i)
theorem prefix_same : prefix_same_stmt := by
  intro β Ω _ _ _ Z a i m T l ha hm
  apply same_prefix Z a _ _ _ _ T ha _ hm
  · intro t h
    ext j
    simp [switch,fixed,not_le.mpr h]
  · exact measurableSet_le (count_meas Z a ha _ _) measurable_const

def segment_cost_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β]
    (a : Moves β Ω) (i : β) (s m : ℕ) (ω : Ω) (l : ℝ),
    0 ≤ l → tally a s i ω ≤ m →
    ∀ j : Option β, (j=none ∨ j=some i) →
    energy a (switch i s l) (fixed (unitAlt j)) (s+m) ω ≤
      ((s:ℝ)+m)*(1-l)^2+4*l*m
theorem segment_cost : segment_cost_stmt := by
  intro β Ω _ a i s m ω l hl ht j hj
  have hs : ∑ _t ∈ range s, (1-l)^2 = (s:ℝ)*(1-l)^2 := by simp
  have hm : ∑ _t ∈ range m, (1-l)^2 = (m:ℝ)*(1-l)^2 := by simp
  unfold energy
  rw [sum_range_add]
  have he : (1+l)^2=(1-l)^2+4*l := by ring
  rcases hj with rfl|rfl
  · have h₁ : ∑ t ∈ range s, (switch i s l t (a t ω)-fixed (unitAlt none) t (a t ω))^2 ≤
        ∑ _t ∈ range s, (1-l)^2 := by
      apply sum_le_sum
      intro t h
      have he' : ¬s ≤ t := not_le.mpr (mem_range.mp h)
      cases a t ω with
      | none => simpa [switch,fixed,he'] using sq_nonneg (1-l)
      | some x =>
        simp [switch,fixed,unitAlt,he',show some x ≠ (none : Option β) by simp]
        nlinarith
    have h₂ : ∑ t ∈ range m, (switch i s l (s+t) (a (s+t) ω)-
        fixed (unitAlt none) (s+t) (a (s+t) ω))^2 ≤
        ∑ _t ∈ range m, ((1-l)^2+4*l) := by
      apply sum_le_sum
      intro t _
      cases a (s+t) ω with
      | none => simp [switch,fixed]; positivity
      | some x =>
        by_cases h : x=i <;>
          simp [switch,fixed,unitAlt,h,show some x ≠ (none : Option β) by simp,
            show some i ≠ (none : Option β) by simp] <;> nlinarith
    rw [hs] at h₁
    simp only [sum_const,card_range,nsmul_eq_mul] at h₂
    linarith
  · have h₁ : ∑ t ∈ range s, (switch i s l t (a t ω)-fixed (unitAlt (some i)) t (a t ω))^2 ≤
        ∑ t ∈ range s, ((1-l)^2+4*l*(if a t ω=some i then 1 else 0)) := by
      apply sum_le_sum
      intro t h
      have he' : ¬s ≤ t := not_le.mpr (mem_range.mp h)
      cases a t ω with
      | none => simpa [switch,fixed,he'] using sq_nonneg (1-l)
      | some x =>
        by_cases b : x=i <;> simp [switch,fixed,unitAlt,he',b] <;> nlinarith
    have h₂ : ∑ t ∈ range m, (switch i s l (s+t) (a (s+t) ω)-
        fixed (unitAlt (some i)) (s+t) (a (s+t) ω))^2 ≤
        ∑ _t ∈ range m, (1-l)^2 := by
      apply sum_le_sum
      intro t _
      cases a (s+t) ω with
      | none => simpa [switch,fixed] using sq_nonneg (1-l)
      | some x =>
        by_cases b : x=i <;> simp [switch,fixed,unitAlt,b] <;> nlinarith
    rw [hm] at h₂
    rw [sum_add_distrib,hs,← mul_sum] at h₁
    unfold tally at ht
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*l)]

def budget (K m : ℕ) := K*m+m

def reversal_cost_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    (a : Moves β Ω) (i : β) (m : ℕ) (ω : Ω), 2 ≤ Fintype.card β →
    ω ∈ small a m i → ∀ j : Option β, (j=none ∨ j=some i) →
    energy a (switch i (Fintype.card β*m) (level (Fintype.card β)))
      (fixed (unitAlt j)) (budget (Fintype.card β) m) ω ≤
    price (Fintype.card β)*budget (Fintype.card β) m
theorem reversal_cost : reversal_cost_stmt := by
  intro β Ω _ _ a i m ω hk h j hj
  obtain ⟨hl,_,_,_,he⟩ := range_price _ hk
  apply (segment_cost a i _ m ω _ hl.le h j hj).trans
  rw [← he]
  unfold budget
  push_cast
  apply le_of_eq
  field_simp

def mass_add_cover_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β) (T : ℕ) (E D G : Set Ω),
    pre Z a → MeasurableSet E → MeasurableSet D → MeasurableSet G → E ⊆ D ∪ G →
    mass Z a u T E ≤ mass Z a u T (E ∩ D) + mass Z a u T (E ∩ G)
theorem mass_add_cover : mass_add_cover_stmt := by
  intro β Ω _ _ Z a u T E D G ha he hd hg hs
  have hi := (normalized Z a u ha T).1
  have hi₁ := hi.indicator (he.inter hd)
  have hi₂ := hi.indicator (he.inter hg)
  unfold mass
  rw [← integral_indicator he,← integral_indicator (he.inter hd),
    ← integral_indicator (he.inter hg),← integral_add hi₁ hi₂]
  apply integral_mono (hi.indicator he) (hi₁.add hi₂)
  intro ω
  simp only [Pi.add_apply]
  have hn (F : Set Ω) : 0 ≤ F.indicator (wt Z a u T) ω :=
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  by_cases e : ω ∈ E
  · rw [Set.indicator_of_mem e]
    rcases hs e with d|g
    · rw [Set.indicator_of_mem (show ω ∈ E ∩ D from ⟨e,d⟩)]
      exact le_add_of_nonneg_right (hn _)
    · rw [Set.indicator_of_mem (show ω ∈ E ∩ G from ⟨e,g⟩)]
      exact le_add_of_nonneg_left (hn _)
  · rw [Set.indicator_of_notMem e]
    exact add_nonneg (hn _) (hn _)

def switch_pair_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (A : Policy β Ω) (i : β) (m T : ℕ)
    (h b c : ℝ), legal Z A → 2 ≤ Fintype.card β → T=budget (Fintype.card β) m →
    0 < h → c + h*(1+h)/2 * (price (Fintype.card β)*T) ≤ h*b →
    mass Z A.acts (fixed (fun _ => level (Fintype.card β))) T (small A.acts m i) ≤
      (Real.exp b * risk Z A T (unitAlt none) + Real.exp (-c)) +
      (Real.exp b * risk Z A T (unitAlt (some i)) + Real.exp (-c))
theorem switch_pair : switch_pair_stmt := by
  intro β Ω _ _ _ Z A i m T h b c ha hk ht hh hc
  let s := Fintype.card β*m
  let E := small A.acts m i
  let u := switch i s (level (Fintype.card β))
  have hE : MeasurableSet E := Z.sub s _ (measurableSet_le
    (count_meas Z A.acts ha.1 s i) measurable_const)
  have he (j : Option β) := err_meas Z A (unitAlt j) ha
  have hf (j : Option β) (hj : j=none ∨ j=some i) :
      mass Z A.acts u T (E ∩ err A (unitAlt j)) ≤
      Real.exp b * risk Z A T (unitAlt j) + Real.exp (-c) := by
    apply transfer Z A.acts u (fixed (unitAlt j)) T h b c _ _ ha.1
      (hE.inter (he j)) (he j) Set.inter_subset_right hh
    intro ω hω
    apply le_trans _ hc
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [ht]
    exact reversal_cost A.acts i m ω hk hω.1 j hj
  have hs : E ⊆ err A (unitAlt none) ∪ err A (unitAlt (some i)) := by
    intro ω _
    by_cases b₀ : A.report ω=signVec (unitAlt none)
    · exact Or.inr (fun b₁ => flip_different i (b₀.symm.trans b₁))
    · exact Or.inl b₀
  rw [prefix_same Z A.acts i m T _ ha.1 (by rw [ht]; exact Nat.le_add_right _ _)]
  exact (mass_add_cover Z A.acts u T E _ _ ha.1 hE (he _) (he _) hs).trans
    (add_le_add (hf none (Or.inl rfl)) (hf (some i) (Or.inr rfl)))

def all_tests_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (A : Policy β Ω) (m T : ℕ)
    (h b c : ℝ), legal Z A → 2 ≤ Fintype.card β → T=budget (Fintype.card β) m →
    0 < h → c + h*(1+h)/2 * (price (Fintype.card β)*T) ≤ h*b →
    1 ≤ ∑ i : β, ((Real.exp b * risk Z A T (unitAlt none) + Real.exp (-c)) +
      (Real.exp b * risk Z A T (unitAlt (some i)) + Real.exp (-c)))
theorem all_tests : all_tests_stmt := by
  intro β Ω _ _ _ Z A m T h b c ha hk ht hh hc
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have hm (i) : MeasurableSet (small A.acts m i) :=
    Z.sub (Fintype.card β*m) _ (measurableSet_le (count_meas Z A.acts ha.1 _ i) measurable_const)
  exact (many_mass Z A.acts _ T _ ha.1 hm (low_count A.acts m)).trans
    (sum_le_sum fun i _ => switch_pair Z A i m T h b c ha hk ht hh hc)

/-!
A rate lower bound is recorded using all strictly smaller exponential
bounds. This order test includes zero risks, with no logarithm at zero.
-/

def faster (p : ℕ → ℝ) (c : ℝ) :=
  ∃ r : ℝ, c < r ∧ ∀ᶠ T : ℕ in atTop, p T ≤ Real.exp (-(r*T))

def achieves (p : ℕ → ℝ) (c : ℝ) :=
  ∀ r : ℝ, r < c → ∀ᶠ T : ℕ in atTop, p T ≤ Real.exp (-(r*T))

def errors {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (A : ℕ → Policy β Ω)
    (μ : β → ℝ) (T : ℕ) := risk Z (A T) T μ

def consistent {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (A : ℕ → Policy β Ω) :=
  (∀ T, legal Z (A T)) ∧
  ∀ μ : β → ℝ, (∀ i, μ i ≠ 0) → Tendsto (errors Z A μ) atTop (𝓝 0)

def exp_decay_stmt : Prop := ∀ a : ℝ, 0 < a →
    Tendsto (fun T : ℕ => Real.exp (-(a*T))) atTop (𝓝 0)
theorem exp_decay : exp_decay_stmt := by
  intro a ha
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

def vanish_stmt : Prop := ∀ (p : ℕ → ℝ) (d : ℝ), 0 < d → faster p (d/2) →
    ∀ M : ℝ, 0 < M → ∀ᶠ T : ℕ in atTop, ∃ h b c : ℝ,
      0 < h ∧ c + h*(1+h)/2 * (d*T) ≤ h*b ∧
      Real.exp b * p T + Real.exp (-c) < M
theorem vanish : vanish_stmt := by
  intro p d hd hp M hM
  obtain ⟨r,hr,he⟩ := hp
  let h := (r-d/2)/d
  have hh : 0 < h := div_pos (by linarith) hd
  have hi : (1+h)*d/2 < r := by
    have heq : h*d=r-d/2 := div_mul_cancel₀ _ hd.ne'
    linarith
  obtain ⟨b₀,h₀,h₁⟩ := exists_between hi
  let c₀ := h*(b₀-(1+h)*d/2)
  have hc₀ : 0 < c₀ := mul_pos hh (by linarith)
  have he₁ := exp_decay (r-b₀) (by linarith)
  have he₂ := exp_decay c₀ hc₀
  filter_upwards [he,he₁.eventually_lt_const (half_pos hM),
    he₂.eventually_lt_const (half_pos hM)] with T hT hx hy
  refine ⟨h,b₀*T,c₀*T,hh,?_,?_⟩
  · unfold c₀
    exact le_of_eq (by ring)
  · have hlo := mul_le_mul_of_nonneg_left hT (Real.exp_pos (b₀*T)).le
    rw [← Real.exp_add,show b₀*(T:ℝ)+ -(r*T)= -((r-b₀)*T) by ring] at hlo
    linarith

def simultaneous_fast_stmt : Prop := ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (p : ι → ℕ → ℝ) (d : ℝ), (∀ i, faster (p i) d) →
    ∃ q : ℕ → ℝ, faster q d ∧ ∀ᶠ T in atTop, ∀ i, p i T ≤ q T
theorem simultaneous_fast : simultaneous_fast_stmt := by
  intro ι _ _ p d hp
  unfold faster at hp
  choose r hr he using hp
  obtain ⟨i,_,hi⟩ := exists_min_image univ r univ_nonempty
  refine ⟨fun T => Real.exp (-(r i*T)),⟨r i,hr i,Eventually.of_forall (fun _ => le_rfl)⟩,?_⟩
  apply eventually_all.mpr
  intro j
  filter_upwards [he j] with T ht
  exact ht.trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (hi j (mem_univ j)) (Nat.cast_nonneg _))))

def price_converse_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (A : ℕ → Policy β Ω),
    2 ≤ Fintype.card β → (∀ T, legal Z (A T)) →
    ∃ j : Option β, ¬faster (errors Z A (unitAlt j)) (price (Fintype.card β)/2)
theorem price_converse : price_converse_stmt := by
  intro β Ω _ _ _ Z A hk ha
  by_contra! hx
  obtain ⟨q,hq,hd⟩ := simultaneous_fast (fun j => errors Z A (unitAlt j)) _ hx
  let K := Fintype.card β
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hp := (range_price K hk).2.2.1
  let M := 1/(2*(K:ℝ))
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.and (vanish q _ hp hq M hm))
  let T := budget K N
  obtain ⟨hT,h,b,c,hh,hc,he⟩ := hN T (Nat.le_add_left _ _)
  have hi (j : Option β) :
      Real.exp b * risk Z (A T) T (unitAlt j) + Real.exp (-c) < M :=
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left (hT j)
      (Real.exp_pos _).le) _) he
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have hf := all_tests Z (A T) N T h b c (ha T) hk rfl hh hc
  have hl : 1 < ∑ _ : β, (M+M) :=
    hf.trans_lt (sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => add_lt_add (hi none) (hi (some i))))
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  change 1 < (K:ℝ)*(M+M) at hl
  unfold M at hl
  field_simp at hl
  linarith

def separated_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (Z : Noise Ω) (A : ℕ → Policy β Ω) (μ ν : β → ℝ) (d : ℝ),
    consistent Z A → (∀ i, ν i ≠ 0) → signVec μ ≠ signVec ν →
    0 < d → (∀ i, (ν i-μ i)^2 ≤ d) → ¬faster (errors Z A μ) (d/2)
theorem separated : separated_stmt := by
  intro β Ω _ _ Z A μ ν d ha hn hs hd hi hx
  obtain ⟨T,⟨h,b,c,hh,hc,he⟩,ht⟩ := ((vanish _ d hd hx (1/2) (by norm_num)).and
    ((ha.2 ν hn).eventually_lt_const (by norm_num : (0:ℝ)<1/2))).exists
  have hA := (ha.1 T).1
  have hf := err_meas Z (A T) μ (ha.1 T)
  have hg := err_meas Z (A T) ν (ha.1 T)
  have hcomp : (err (A T) ν)ᶜ ⊆ err (A T) μ := by
    intro ω hω hbad
    exact hω (fun g => hs (Eq.trans (Eq.symm hbad) g))
  have hm := transfer Z (A T).acts (fixed ν) (fixed μ) T h b c _ _
    hA hg.compl hf hcomp hh
  have ho (ω : Ω) (_ : ω ∈ (err (A T) ν)ᶜ) :
      c + h*(1+h)/2 * energy (A T).acts (fixed ν) (fixed μ) T ω ≤ h*b := by
    apply le_trans _ hc
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold energy
    calc
      _ ≤ ∑ _t ∈ range T, d := by
        apply sum_le_sum
        intro t _
        cases (A T).acts t ω with
        | none => simpa [fixed] using hd.le
        | some i => exact hi i
      _ = _ := by simp [mul_comm]
  have hl := (hm ho).trans_lt he
  have hsum := mass_add_cover Z (A T).acts (fixed ν) T Set.univ _ _ hA
    MeasurableSet.univ hg hg.compl (by simp)
  rw [Set.univ_inter,Set.univ_inter] at hsum
  have heq : mass Z (A T).acts (fixed ν) T Set.univ = 1 := by
    rw [mass,setIntegral_univ]
    exact (normalized Z _ _ hA T).2
  rw [heq] at hsum
  unfold errors risk at ht
  linarith

def point_ceiling_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (A : ℕ → Policy β Ω) (μ : β → ℝ),
    consistent Z A → (∀ i, μ i ≠ 0) → ∀ i, ¬faster (errors Z A μ) ((μ i)^2/2)
theorem point_ceiling : point_ceiling_stmt := by
  intro β Ω _ _ _ Z A μ ha hp i hx
  obtain ⟨r,hr,he⟩ := hx
  have hc : ContinuousAt (fun x : ℝ => (-x*μ i-μ i)^2/2) 0 := by fun_prop
  have h₀ : (-(0:ℝ)*μ i-μ i)^2/2 < r := by simpa using hr
  have hc' : ∀ᶠ x : ℝ in 𝓝[>] 0, (-x*μ i-μ i)^2/2 < r :=
    (hc.continuousWithinAt.eventually (gt_mem_nhds h₀))
  obtain ⟨x,h₁,h₂⟩ := (hc'.and self_mem_nhdsWithin).exists
  have hx : 0 < x := h₂
  let ν := Function.update μ i (-x*μ i)
  have hi : ν i = -x*μ i := Function.update_self _ _ _
  have hn (j) : ν j ≠ 0 := by
    by_cases h : j=i
    · rw [h,hi]
      exact mul_ne_zero (neg_ne_zero.mpr hx.ne') (hp i)
    · simpa [ν,h] using hp j
  have hs : signVec μ ≠ signVec ν := by
    intro h
    have hb := congrFun h i
    simp only [signVec,hi,decide_eq_decide] at hb
    rcases lt_or_gt_of_ne (hp i) with hneg|hpos
    · exact (not_lt_of_ge hneg.le) (hb.mpr (mul_pos_of_neg_of_neg (neg_neg_of_pos hx) hneg))
    · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) hpos.le))
        (hb.mp hpos)
  have hd : 0 < (-x*μ i-μ i)^2 := by
    rw [← sub_one_mul]
    exact sq_pos_of_ne_zero (mul_ne_zero (by linarith) (hp i))
  apply separated Z A μ ν _ ha hn hs hd _ ⟨r,h₁,he⟩
  intro j
  by_cases h : j=i
  · rw [h,hi]
  · simpa [ν,h] using hd.le

/-! Measurable adaptive samplers with finitely many choices. -/

def finite_min_stmt : Prop := ∀ {ι Ω : Type} [MeasurableSpace Ω] (f : ι → Ω → ℝ),
    (∀ i, Measurable (f i)) → ∀ s : Finset ι, s.Nonempty →
    ∃ a : Ω → ι, (∀ i, MeasurableSet {ω | a ω=i}) ∧
      ∀ ω, a ω ∈ s ∧ ∀ i ∈ s, f (a ω) ω ≤ f i ω
theorem finite_min : finite_min_stmt := by
  classical
  intro ι Ω _ f hf s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl|hs
    · refine ⟨fun _ => i,?_,by simp⟩
      intro j
      by_cases h : i=j <;> simp [h]
    obtain ⟨a,ha,he⟩ := ih hs
    let E := {ω | ∀ j ∈ s, f i ω ≤ f j ω}
    have hE : MeasurableSet E := by
      have heq : E = ⋂ j ∈ s, {ω | f i ω ≤ f j ω} := by ext; simp [E]
      rw [heq]
      exact MeasurableSet.biInter s.countable_toSet fun j _ => measurableSet_le (hf i) (hf j)
    refine ⟨fun ω => if ω ∈ E then i else a ω,?_,?_⟩
    · intro j
      have heq : {ω | (if ω ∈ E then i else a ω)=j} =
          (E ∩ {ω : Ω | i=j}) ∪ (Eᶜ ∩ {ω | a ω=j}) := by
        ext ω
        by_cases h : ω ∈ E <;> simp [h]
      rw [heq]
      exact (hE.inter (by by_cases h : i=j <;> simp [h])).union (hE.compl.inter (ha j))
    · intro ω
      obtain ⟨h₁,h₂⟩ := he ω
      by_cases h : ω ∈ E
      · simp only [if_pos h]
        exact ⟨mem_insert_self _ _,fun j hj => (mem_insert.mp hj).elim
          (fun h => by rw [h]) (h j)⟩
      · simp only [if_neg h]
        refine ⟨mem_insert_of_mem h₁,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl|h'
        · exact le_of_not_gt (fun hlt => h (fun k hk => hlt.le.trans (h₂ k hk)))
        · exact h₂ j h'

def amount {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω] (Z : Noise Ω)
    (a : Moves β Ω) (t : ℕ) (i : β) (ω : Ω) :=
  ∑ s ∈ range t, if a s ω=some i then Z.Y s ω else 0

def amount_meas_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω), pre Z a →
    ∀ t i, Measurable[Z.F t] (amount Z a t i)
theorem amount_meas : amount_meas_stmt := by
  intro β Ω _ _ Z a ha t i
  apply Finset.measurable_sum
  intro s hs
  have h := mem_range.mp hs
  exact Measurable.ite (Z.inc h.le _ (ha s (some i))) ((Z.obs s).mono (Z.inc h) le_rfl)
    measurable_const

def empirical {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω] (Z : Noise Ω)
    (a : Moves β Ω) (T : ℕ) : Policy β Ω :=
  ⟨a,fun ω => signVec (fun i => amount Z a T i ω)⟩

def empirical_legal_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω), pre Z a →
    ∀ T, legal Z (empirical Z a T)
theorem empirical_legal : empirical_legal_stmt := by
  intro β Ω _ _ _ Z a ha T
  refine ⟨ha,?_⟩
  intro s
  have he : {ω | (empirical Z a T).report ω=s} =
      ⋂ i, {ω | decide (0 < amount Z a T i ω)=s i} := by
    ext ω
    simp [funext_iff,empirical,signVec]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hi := (amount_meas Z a ha T i).mono (Z.sub T) le_rfl
  cases s i
  · simpa using (measurableSet_le hi (measurable_const (a := (0:ℝ))))
  · simpa using (measurableSet_lt (measurable_const (a := (0:ℝ))) hi)

abbrev Index (β : Type) := Option β → (β → ℝ) → (β → ℝ) → ℝ

def rankAt {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω] (Z : Noise Ω)
    (a : Moves β Ω) (F : Index β) (t : ℕ) (i : Option β) (ω : Ω) :=
  F i (fun j => tally a t j ω) (fun j => amount Z a t j ω)

def follows {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω] (Z : Noise Ω)
    (a : Moves β Ω) (F : Index β) (T : ℕ) :=
  ∀ t, t < T → ∀ ω i, rankAt Z a F t (a t ω) ω ≤ rankAt Z a F t i ω

def predictable_index {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (F : Index β) :=
  ∀ a : Moves β Ω, pre Z a → ∀ t i, Measurable[Z.F t] (rankAt Z a F t i)

def past_rank_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a b : Moves β Ω) (F : Index β) (t : ℕ), (∀ s, s < t → a s=b s) →
    ∀ i ω, rankAt Z a F t i ω = rankAt Z b F t i ω
theorem past_rank : past_rank_stmt := by
  intro β Ω _ _ Z a b F t h i ω
  unfold rankAt tally amount
  congr 1 <;> funext j <;> exact sum_congr rfl (fun s hs => by rw [h s (mem_range.mp hs)])

def sample_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (F : Index β), predictable_index Z F →
    ∀ T, ∃ a, pre Z a ∧ follows Z a F T
theorem sample : sample_stmt := by
  intro β Ω _ _ _ Z F hf T
  induction T with
  | zero =>
    refine ⟨fun _ _ => none,?_,by simp [follows]⟩
    intro t i
    cases i <;> simp
  | succ t ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨g,hg,hmin⟩ := @finite_min (Option β) Ω (Z.F t)
      (rankAt Z a F t) (hf a ha t) univ univ_nonempty
    let b : Moves β Ω := Function.update a t g
    have hs (s) (h : s < t) : b s = a s := Function.update_of_ne h.ne _ _
    refine ⟨b,?_,?_⟩
    · intro k i
      by_cases h : k=t
      · subst k
        simpa [b] using hg i
      · simpa [b,h] using ha k i
    · intro k hk ω i
      have h (j) := past_rank Z b a F k (fun s h => hs s (by omega)) j ω
      rw [h,h]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl|rfl
      · rw [hs k hl]
        exact he k hl ω i
      · rw [show b k=g by simp [b]]
        exact (hmin ω).2 _ (mem_univ i)

/-!
First attain an arbitrary favored orthant. After the pilot a label can
only be queried when its signed total is nonpositive. A none indicates
completion, and the signs always use the unpadded observations.
-/

def favor {β : Type} (ν : β → ℝ) (m : ℕ) : Index β
  | none, _, _ => 0
  | some i, n, x => if n i < m then -2 else if ν i*x i ≤ 0 then -1 else 1

def favor_index_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (ν : β → ℝ) (m : ℕ), predictable_index Z (favor ν m)
theorem favor_index : favor_index_stmt := by
  intro β Ω _ _ Z ν m a ha t i
  cases i with
  | none => exact measurable_const
  | some i =>
    exact Measurable.ite (measurableSet_lt (count_meas Z a ha t i) measurable_const)
      measurable_const (Measurable.ite (measurableSet_le
        (measurable_const.mul (amount_meas Z a ha t i)) measurable_const)
        measurable_const measurable_const)

def count_next_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] (a : Moves β Ω)
    (t : ℕ) (i : β) (ω), tally a (t+1) i ω =
      tally a t i ω + if a t ω=some i then (1:ℝ) else 0
theorem count_next : count_next_stmt := by
  intro β Ω _ a t i ω
  rw [tally,sum_range_succ]
  rfl

def amount_next_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (t : ℕ) (i : β) (ω), amount Z a (t+1) i ω =
      amount Z a t i ω + if a t ω=some i then Z.Y t ω else 0
theorem amount_next : amount_next_stmt := by
  intro β Ω _ _ Z a t i ω
  rw [amount,sum_range_succ]
  rfl

def full_step_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    (a : Moves β Ω) (t : ℕ) (i : β) (ω), a t ω=some i →
    (∑ j, tally a t j ω)=(t:ℝ) → (∑ j, tally a (t+1) j ω)=((t+1:ℕ):ℝ)
theorem full_step : full_step_stmt := by
  intro β Ω _ _ a t i ω h he
  simp_rw [count_next a t]
  rw [sum_add_distrib,he]
  simp [h]

def pilot_step_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (ν : β → ℝ) (m T : ℕ),
    follows Z a (favor ν m) T → ∀ t, t < T → ∀ ω i, tally a t i ω < m →
    ∃ j, a t ω=some j ∧ tally a t j ω < m
theorem pilot_step : pilot_step_stmt := by
  intro β Ω _ _ Z a ν m T h t ht ω i hi
  have he := h t ht ω (some i)
  cases b : a t ω with
  | none => norm_num [rankAt,favor,b,hi] at he
  | some j =>
    refine ⟨j,rfl,?_⟩
    by_contra hn
    simp [rankAt,favor,b,hi,hn] at he
    split at he <;> norm_num at he

def pilot_progress_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (ν : β → ℝ) (m T : ℕ),
    follows Z a (favor ν m) T → ∀ t, t ≤ T → ∀ ω i, tally a t i ω < m →
    (∑ j, tally a t j ω)=(t:ℝ) ∧ ∀ j, tally a t j ω ≤ (m:ℝ)+1
theorem pilot_progress : pilot_progress_stmt := by
  intro β Ω _ _ _ Z a ν m T h t
  induction t with
  | zero =>
    intro _ ω i _
    simp only [tally,range_zero,sum_empty,Nat.cast_zero]
    exact ⟨sum_const_zero,fun _ => by positivity⟩
  | succ t ih =>
    intro ht ω i hi
    have hprev : tally a t i ω < m := by
      rw [count_next] at hi
      split at hi <;> linarith
    obtain ⟨j,hj,hlt⟩ := pilot_step Z a ν m T h t ht ω i hprev
    obtain ⟨hs,hb⟩ := ih (by omega) ω i hprev
    refine ⟨full_step a t j ω hj hs,?_⟩
    intro k
    by_cases b : j=k
    · subst k
      rw [count_next,if_pos hj]
      linarith
    · rw [count_next]
      simpa [hj,b] using hb k

def pilot_complete_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (ν : β → ℝ) (m T : ℕ),
    follows Z a (favor ν m) T → Fintype.card β*(m+1) < T →
    ∀ ω i, (m:ℝ) ≤ tally a T i ω
theorem pilot_complete : pilot_complete_stmt := by
  intro β Ω _ _ _ Z a ν m T h ht ω i
  by_contra! hl
  obtain ⟨he,hb⟩ := pilot_progress Z a ν m T h T le_rfl ω i hl
  have hs : (T:ℝ) ≤ ∑ _j : β, ((m:ℝ)+1) :=
    he ▸ sum_le_sum (fun j _ => hb j)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  exact (not_le.mpr ht) (by exact_mod_cast hs)

def required {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω] (Z : Noise Ω)
    (a : Moves β Ω) (ν : β → ℝ) (m t : ℕ) (ω : Ω) (i : β) :=
  tally a t i ω < m ∨ ν i * amount Z a t i ω ≤ 0

def active_step_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (ν : β → ℝ) (m T : ℕ),
    follows Z a (favor ν m) T → ∀ t, t < T → ∀ ω i, a t ω=some i →
    required Z a ν m t ω i
theorem active_step : active_step_stmt := by
  intro β Ω _ _ Z a ν m T h t ht ω i hi
  have he := h t ht ω none
  unfold required
  by_contra! hn
  norm_num [rankAt,favor,hi,not_lt.mpr hn.1,not_le.mpr hn.2] at he

def uses_budget_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (ν : β → ℝ) (m T : ℕ),
    follows Z a (favor ν m) T → ∀ t, t ≤ T → ∀ ω i, required Z a ν m t ω i →
    (∑ j, tally a t j ω)=(t:ℝ)
theorem uses_budget : uses_budget_stmt := by
  intro β Ω _ _ _ Z a ν m T h t
  induction t with
  | zero => simp [tally]
  | succ t ih =>
    intro ht ω i hi
    cases b : a t ω with
    | some j =>
      exact full_step a t j ω b (ih (by omega) ω j (active_step Z a ν m T h t ht ω j b))
    | none =>
      have he := h t ht ω (some i)
      simp only [rankAt,favor,b] at he
      rw [required,count_next,amount_next,b] at hi
      simp at hi
      split at he
      · norm_num at he
      · split at he
        · norm_num at he
        · rcases hi with h'|h' <;> contradiction

def wrong_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (T : ℕ) (μ : β → ℝ) (ω : Ω),
    ω ∈ err (empirical Z a T) μ → ∃ i, μ i * amount Z a T i ω ≤ 0
theorem wrong : wrong_stmt := by
  intro β Ω _ _ Z a T μ ω h
  by_contra! he
  apply h
  ext i
  simp only [empirical,signVec,decide_eq_decide]
  rcases mul_pos_iff.mp (he i) with ha|ha <;> constructor <;> intro <;> linarith

/-!
Any finite set of comparison drifts yields an error bound if one of
them has a sufficient pathwise likelihood advantage on each error.
No measurability of the witness selection is needed.
-/

def finite_cover_stmt : Prop := ∀ {β Ω ι : Type} [Fintype β] [Fintype ι]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (v : Drift β)
    (u : ι → Drift β) (T : ℕ) (E : Set Ω) (e : ℝ), pre Z a → MeasurableSet E →
    (∀ ω ∈ E, ∃ i, ell Z a v T ω ≤ e + ell Z a (u i) T ω) →
    mass Z a v T E ≤ Fintype.card ι * Real.exp e
theorem finite_cover : finite_cover_stmt := by
  intro β Ω ι _ _ _ Z a v u T E e ha he hh
  have hi := (normalized Z a v ha T).1.indicator he
  let g (i : ι) (ω : Ω) := Real.exp e * wt Z a (u i) T ω
  have hg (i) : Integrable (g i) Z.P := (normalized Z a (u i) ha T).1.const_mul _
  have hn (i ω) : 0 ≤ g i ω := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hs (i) : (∫ ω, g i ω ∂Z.P) = Real.exp e := by
    unfold g
    rw [integral_const_mul,(normalized Z a (u i) ha T).2,mul_one]
  unfold mass
  rw [← integral_indicator he]
  calc
    _ ≤ ∫ ω, ∑ i, g i ω ∂Z.P := by
      apply integral_mono hi (integrable_finset_sum _ fun i _ => hg i)
      intro ω
      by_cases h : ω ∈ E
      · obtain ⟨i,he'⟩ := hh ω h
        rw [Set.indicator_of_mem h]
        have hl : wt Z a v T ω ≤ g i ω := by
          unfold g wt
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr he'
        exact hl.trans (single_le_sum (f := fun i => g i ω) (fun i _ => hn i ω) (mem_univ _))
      · rw [Set.indicator_of_notMem h]
        exact sum_nonneg (fun i _ => hn i ω)
    _ = _ := by
      rw [integral_finset_sum _ (fun i _ => hg i)]
      simp [hs]

def scoreSum {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (μ : β → ℝ) (T : ℕ) (ω : Ω) (i : β) :=
  μ i*amount Z a T i ω-(μ i)^2/2*tally a T i ω

def label_weight_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ : β → ℝ) (T : ℕ) (ω : Ω),
    ell Z a (fixed μ) T ω = ∑ i, scoreSum Z a μ T ω i
theorem label_weight : label_weight_stmt := by
  intro β Ω _ _ _ Z a μ T ω
  have he (i : β) : scoreSum Z a μ T ω i =
      ∑ t ∈ range T, if a t ω=some i then pay (Z.Y t ω) (μ i) else 0 := by
    unfold scoreSum amount tally
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp [pay]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  cases a t ω <;> simp [fixed,pay]

def erase_label_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ : β → ℝ)
    (T : ℕ) (ω) (i : β),
    ell Z a (fixed μ) T ω = scoreSum Z a μ T ω i +
      ell Z a (fixed (Function.update μ i 0)) T ω
theorem erase_label : erase_label_stmt := by
  intro β Ω _ _ _ Z a μ T ω i
  rw [label_weight,label_weight,← add_sum_erase _ _ (mem_univ i)]
  congr 1
  rw [← add_sum_erase univ (scoreSum Z a (Function.update μ i 0) T ω) (mem_univ i)]
  have he : scoreSum Z a (Function.update μ i 0) T ω i = 0 := by simp [scoreSum]
  rw [he,zero_add]
  exact sum_congr rfl fun j hj => by simp [scoreSum,(mem_erase.mp hj).1]

def count_tail_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ : β → ℝ)
    (m T : ℕ) (d : ℝ), pre Z a → (∀ i, d ≤ (μ i)^2/2) →
    (∀ ω i, (m:ℝ) ≤ tally a T i ω) →
    risk Z (empirical Z a T) T μ ≤ Fintype.card β * Real.exp (-(d*m))
theorem count_tail : count_tail_stmt := by
  intro β Ω _ _ _ Z a μ m T d ha hd hm
  apply finite_cover Z a (fixed μ) (fun i => fixed (Function.update μ i 0))
    T _ _ ha (err_meas Z _ _ (empirical_legal Z a ha T))
  intro ω hω
  obtain ⟨i,hi⟩ := wrong Z a T μ ω hω
  refine ⟨i,?_⟩
  rw [erase_label Z a μ T ω i]
  apply add_le_add _ le_rfl
  unfold scoreSum
  linarith [mul_le_mul_of_nonneg_left (hm ω i) (by positivity : 0 ≤ (μ i)^2/2),
    mul_le_mul_of_nonneg_right (hd i) (Nat.cast_nonneg (α := ℝ) m)]

def risk_nonnegative_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (A : Policy β Ω) (T : ℕ) (μ : β → ℝ), 0 ≤ risk Z A T μ
theorem risk_nonnegative : risk_nonnegative_stmt := by
  intro β Ω _ Z A T μ
  exact integral_nonneg fun ω => (Real.exp_pos _).le

def orient (s : Bool) (r : ℝ) : ℝ := if s then r else -r

def spike {β : Type} (u : Drift β) (b : ℝ) {T : ℕ} (k : Fin T × Bool) : Drift β :=
  fun t i => if t=k.1.val then u t i + orient k.2 b else u t i

def spike_log_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β) (b : ℝ) (T : ℕ)
    (k : Fin T × Bool) (ω : Ω),
    ell Z a (spike u b k) T ω = ell Z a u T ω +
      (orient k.2 b*(Z.Y k.1.val ω-u k.1.val (a k.1.val ω))-b^2/2)
theorem spike_log : spike_log_stmt := by
  intro β Ω _ Z a u b T k ω
  rw [← sub_eq_iff_eq_add']
  unfold ell
  rw [← sum_sub_distrib,sum_eq_single k.1.val]
  · simp only [spike,if_true,pay,orient]
    split <;> ring
  · intro j _ hj
    simp [spike,hj]
  · exact fun h => (h (mem_range.mpr k.1.isLt)).elim

def largest_jump_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (T : ℕ) (ω), 0 < T →
    ∃ k : Fin T × Bool, (∀ t, t < T → |Z.Y t ω| ≤ |Z.Y k.1.val ω|) ∧
      ∀ b : ℝ, orient k.2 b * Z.Y k.1.val ω = b*|Z.Y k.1.val ω|
theorem largest_jump : largest_jump_stmt := by
  intro Ω _ Z T ω hT
  obtain ⟨t,ht,he⟩ := exists_max_image (range T) (fun j => |Z.Y j ω|) (nonempty_range_iff.mpr hT.ne')
  have hh (j) (hj : j < T) := he j (mem_range.mpr hj)
  rcases le_total 0 (Z.Y t ω) with h|h
  · refine ⟨(⟨t,mem_range.mp ht⟩,true),hh,?_⟩
    intro b
    simp [orient,abs_of_nonneg h]
  · refine ⟨(⟨t,mem_range.mp ht⟩,false),hh,?_⟩
    intro b
    simp [orient,abs_of_nonpos h]

def spike_bound_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (u : Drift β) (b M : ℝ) (T : ℕ)
    (k : Fin T × Bool) (ω : Ω), 0 ≤ b →
    (∀ t i, |u t i| ≤ M) →
    orient k.2 b * Z.Y k.1.val ω = b*|Z.Y k.1.val ω| →
    ell Z a u T ω + b*|Z.Y k.1.val ω| ≤
      b^2/2 + b*M + ell Z a (spike u b k) T ω
theorem spike_bound : spike_bound_stmt := by
  intro β Ω _ Z a u b M T k ω hb hM h
  have hs : |orient k.2 b|=b := by
    unfold orient
    split <;> simp [abs_of_nonneg hb]
  have hh := le_abs_self (orient k.2 b * u k.1.val (a k.1.val ω))
  rw [abs_mul,hs] at hh
  rw [spike_log]
  linarith [mul_le_mul_of_nonneg_left (hM k.1.val (a k.1.val ω)) hb]

def raw_bound_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (R : ℝ) (T : ℕ) (ω : Ω),
    (∀ t, t < T → |Z.Y t ω| ≤ R) → ∀ i, |amount Z a T i ω| ≤ tally a T i ω * R
theorem raw_bound : raw_bound_stmt := by
  intro β Ω _ _ Z a R T ω h i
  unfold amount tally
  rw [sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  apply sum_le_sum
  intro t ht
  split
  · simpa using h t (mem_range.mp ht)
  · simp

def last_active_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (ν : β → ℝ) (m T : ℕ) (ω : Ω) (R : ℝ),
    follows Z a (favor ν m) T → 0 ≤ R → (∀ t, t < T → |Z.Y t ω| ≤ R) →
    ∀ t, t ≤ T → ∀ i, ν i*amount Z a t i ω ≤ |ν i| *((m:ℝ)+1)*R
theorem last_active : last_active_stmt := by
  intro β Ω _ _ Z a ν m T ω R h hR he t
  induction t with
  | zero =>
    intro _ i
    simp only [amount,range_zero,sum_empty,mul_zero]
    positivity
  | succ t ih =>
    intro ht i
    rw [amount_next]
    by_cases b : a t ω=some i
    · rw [if_pos b,mul_add]
      have h₁ : ν i*Z.Y t ω ≤ |ν i| *R := by
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (he t ht) (abs_nonneg _)
      rcases active_step Z a ν m T h t ht ω i b with h₂|h₂
      · have h₃ := raw_bound Z a R t ω (fun s hs => he s (by omega)) i
        have h₄ := h₃.trans (mul_le_mul_of_nonneg_right h₂.le hR)
        have h₅ := le_abs_self (ν i*amount Z a t i ω)
        rw [abs_mul] at h₅
        linarith [mul_le_mul_of_nonneg_left h₄ (abs_nonneg (ν i))]
      · linarith [show 0 ≤ |ν i| *m*R by positivity]
    · rw [if_neg b,add_zero]
      exact ih (by omega) i

def absTotal {β : Type} [Fintype β] (μ : β → ℝ) := ∑ i, |μ i|

def count_nonneg_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] (a : Moves β Ω)
    (t : ℕ) (i : β) (ω : Ω), 0 ≤ tally a t i ω
theorem count_nonneg : count_nonneg_stmt := by
  intro β Ω _ a t i ω
  apply sum_nonneg
  intro s _
  split <;> norm_num

def favorite_weight_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (ν : β → ℝ) (m T : ℕ)
    (d R : ℝ) (ω : Ω), follows Z a (favor ν m) T → (∀ i, d ≤ (ν i)^2/2) →
    0 ≤ R → (∀ t, t < T → |Z.Y t ω| ≤ R) → ω ∈ err (empirical Z a T) ν →
    ell Z a (fixed ν) T ω ≤ (absTotal ν*((m:ℝ)+1))*R-d*T
theorem favorite_weight : favorite_weight_stmt := by
  intro β Ω _ _ _ Z a ν m T d R ω h hd hR he hω
  obtain ⟨i,hi⟩ := wrong Z a T ν ω hω
  have hn := uses_budget Z a ν m T h T le_rfl ω i (Or.inr hi)
  rw [label_weight]
  calc
    _ ≤ ∑ j, (|ν j| *((m:ℝ)+1)*R - d*tally a T j ω) := by
      apply sum_le_sum
      intro j _
      exact sub_le_sub (last_active Z a ν m T ω R h hR he T le_rfl j)
        (mul_le_mul_of_nonneg_right (hd j) (count_nonneg _ _ _ _))
    _ = _ := by
      unfold absTotal
      rw [sum_sub_distrib,← sum_mul,← sum_mul,← mul_sum,hn]

def favorite_bound_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (ν : β → ℝ) (m T : ℕ)
    (d : ℝ), pre Z a → follows Z a (favor ν m) T → (∀ i, d ≤ (ν i)^2/2) → 0 < T →
    risk Z (empirical Z a T) T ν ≤ 2*T*Real.exp ((absTotal ν*((m:ℝ)+1))^2/2-d*T)
theorem favorite_bound : favorite_bound_stmt := by
  intro β Ω _ _ _ Z a ν m T d ha h hd ht
  let b := absTotal ν*((m:ℝ)+1)
  have hb : 0 ≤ b := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have he := err_meas Z _ ν (empirical_legal Z a ha T)
  have hw := finite_cover Z a (fixed ν) (spike (fun _ _ => 0) b (T := T)) T _
    (b^2/2-d*T) ha he
  have hc : (Fintype.card (Fin T × Bool):ℝ) = 2*T := by simp [mul_comm]
  rw [← hc]
  apply hw
  intro ω hω
  obtain ⟨k,hk,heq⟩ := largest_jump Z T ω ht
  refine ⟨k,?_⟩
  have hl := favorite_weight Z a ν m T d _ ω h hd (abs_nonneg _) hk hω
  have hm := spike_bound Z a (fun _ _ => 0) b 0 T k ω hb
    (fun _ _ => by simp) (heq b)
  have hz : ell Z a (fun _ _ => 0) T ω = 0 := by simp [ell,pay]
  change ell Z a (fixed ν) T ω ≤ b*_ - _ at hl
  rw [hz] at hm
  unfold b at *
  linarith

def root_grows_stmt : Prop := Tendsto Nat.sqrt atTop atTop
theorem root_grows : root_grows_stmt := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n*n)] with T ht
  exact Nat.le_sqrt.mpr ht

def sublinear_root_stmt : Prop := ∀ C d : ℝ, 0 < d →
    ∀ᶠ T : ℕ in atTop, C*T.sqrt ≤ d*T
theorem sublinear_root : sublinear_root_stmt := by
  intro C d hd
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp root_grows
  filter_upwards [h.eventually (eventually_ge_atTop (C/d))] with T ht
  have hh : C ≤ (T.sqrt:ℝ)*d := (div_le_iff₀ hd).mp ht
  have he : (T.sqrt:ℝ)*T.sqrt ≤ T := by exact_mod_cast Nat.sqrt_le T
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) T.sqrt),
    mul_le_mul_of_nonneg_left he hd.le]

def polynomial_rate_stmt : Prop := ∀ (p : ℕ → ℝ) (M C d : ℝ) (n : ℕ), 0 ≤ M →
    (∀ᶠ T : ℕ in atTop, p T ≤ M*(T:ℝ)^n * Real.exp (C*T.sqrt-d*T)) → achieves p d
theorem polynomial_rate : polynomial_rate_stmt := by
  intro p M C d n hM hp r hr
  let e := (d-r)/2
  have he : 0 < e := by unfold e; linarith
  have hx : Real.exp (-e) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one n (Real.exp_pos _).le hx).const_mul M
  rw [mul_zero] at ht
  filter_upwards [hp,sublinear_root C e he,ht.eventually_le_const (by norm_num : (0:ℝ)<1)]
    with T hT h₁ h₂
  change M*((T:ℝ)^n*Real.exp (-e)^T) ≤ 1 at h₂
  rw [← Real.exp_nat_mul,← mul_assoc] at h₂
  refine hT.trans ?_
  calc
    _ ≤ M*(T:ℝ)^n * Real.exp ((T:ℝ)*(-e)+ -(r*T)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      unfold e at *
      linarith
    _ ≤ _ := by
      rw [Real.exp_add,← mul_assoc]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h₂

def pilot (T : ℕ) := T.sqrt.sqrt

def pilot_size_stmt : Prop := ∀ K : ℕ, ∀ᶠ T : ℕ in atTop,
    0 < T ∧ K*(pilot T+1) < T ∧ ((pilot T:ℝ)+1)^2 ≤ 4*(T.sqrt:ℝ)
theorem pilot_size : pilot_size_stmt := by
  intro K
  have ht : Tendsto pilot atTop atTop := root_grows.comp root_grows
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 1),
    sublinear_root (2*K) (1/2) (by norm_num)] with T hp hm he
  have hl : (pilot T:ℝ) ≤ T.sqrt := by exact_mod_cast Nat.sqrt_le_self T.sqrt
  have hs : (1:ℝ) ≤ pilot T := by exact_mod_cast hm
  have hu : (pilot T:ℝ)*pilot T ≤ T.sqrt := by exact_mod_cast Nat.sqrt_le T.sqrt
  refine ⟨hp,?_,?_⟩
  · have hc : (K:ℝ)*((pilot T:ℝ)+1) < T := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (pilot T:ℝ)+1 ≤ 2*T.sqrt)
        (Nat.cast_nonneg (α := ℝ) K),show (0:ℝ) < T by exact_mod_cast hp]
    exact_mod_cast hc
  · nlinarith [sq_nonneg ((pilot T:ℝ)-1)]

def favorite_rate_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : ℕ → Moves β Ω) (ν : β → ℝ)
    (d : ℝ), (∀ T, pre Z (a T)) → (∀ T, follows Z (a T) (favor ν (pilot T)) T) →
    (∀ i, d ≤ (ν i)^2/2) → achieves (errors Z (fun T => empirical Z (a T) T) ν) d
theorem favorite_rate : favorite_rate_stmt := by
  intro β Ω _ _ _ Z a ν d ha hf hd
  apply polynomial_rate _ 2 (2*(absTotal ν)^2) d 1 (by norm_num)
  filter_upwards [pilot_size (Fintype.card β)] with T ht
  rw [pow_one]
  refine (favorite_bound Z (a T) ν (pilot T) T d (ha T) (hf T) hd ht.1).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,mul_pow]
  linarith [mul_le_mul_of_nonneg_left ht.2.2 (sq_nonneg (absTotal ν))]

def least_rate_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] (μ : β → ℝ),
    (∀ i, μ i ≠ 0) → ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ (μ i)^2/2
theorem least_rate : least_rate_stmt := by
  intro β _ _ μ hp
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => (μ i)^2/2) univ_nonempty
  exact ⟨_,half_pos (sq_pos_of_ne_zero (hp i)),fun j => hi j (mem_univ j)⟩

def favorite_consistent_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : ℕ → Moves β Ω) (ν : β → ℝ),
    (∀ T, pre Z (a T)) → (∀ T, follows Z (a T) (favor ν (pilot T)) T) →
    consistent Z (fun T => empirical Z (a T) T)
theorem favorite_consistent : favorite_consistent_stmt := by
  intro β Ω _ _ _ _ Z a ν ha hf
  refine ⟨fun T => empirical_legal Z (a T) (ha T) T,?_⟩
  intro μ hμ
  obtain ⟨d,hd,hl⟩ := least_rate μ hμ
  have ht : Tendsto pilot atTop atTop := root_grows.comp root_grows
  have he := ((exp_decay d hd).comp ht).const_mul (Fintype.card β:ℝ)
  rw [mul_zero] at he
  apply squeeze_zero' (Eventually.of_forall (fun T => risk_nonnegative Z _ T μ)) _ he
  filter_upwards [pilot_size (Fintype.card β)] with T hT
  exact count_tail Z (a T) μ (pilot T) T d (ha T) hl
    (pilot_complete Z (a T) ν (pilot T) T (hf T) hT.2.1)

def point_witness_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (ν : β → ℝ),
    ∃ B : ℕ → Policy β Ω, consistent Z B ∧
      ∀ d : ℝ, (∀ i, d ≤ (ν i)^2/2) → achieves (errors Z B ν) d
theorem point_witness : point_witness_stmt := by
  intro β Ω _ _ _ _ Z ν
  have hs (T : ℕ) := sample Z _ (favor_index Z ν (pilot T)) T
  choose a ha hf using hs
  exact ⟨_,favorite_consistent Z a ν ha hf,fun d => favorite_rate Z a ν d ha hf⟩

def unit_witness_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (A : ℕ → Policy β Ω),
    2 ≤ Fintype.card β → (∀ T, legal Z (A T)) →
    ∃ μ : β → ℝ, (∀ i, |μ i|=1) ∧
      ¬faster (errors Z A μ) (price (Fintype.card β)/2) ∧
      ∃ B : ℕ → Policy β Ω, consistent Z B ∧ achieves (errors Z B μ) (1/2)
theorem unit_witness : unit_witness_stmt := by
  intro β Ω _ _ _ Z A hk ha
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j,hj⟩ := price_converse Z A hk ha
  obtain ⟨B,hB,he⟩ := point_witness Z (unitAlt j)
  refine ⟨unitAlt j,?_,hj,B,hB,he _ ?_⟩ <;> intro i <;>
    unfold unitAlt <;> split <;> norm_num

def optimum {β Ω : Type} [MeasurableSpace Ω] (Z : Noise Ω) (A : ℕ → Policy β Ω) :=
  consistent Z A ∧ ∀ B, consistent Z B → ∀ μ, (∀ i, μ i ≠ 0) →
    ∀ d, achieves (errors Z B μ) d → achieves (errors Z A μ) d

def no_optimum_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω), 2 ≤ Fintype.card β →
    ¬∃ A : ℕ → Policy β Ω, optimum Z A
theorem no_optimum : no_optimum_stmt := by
  intro β Ω _ _ _ Z hk ha
  obtain ⟨A,hA,hopt⟩ := ha
  obtain ⟨μ,hμ,hf,B,hB,he⟩ := unit_witness Z A hk hA.1
  have hn (i) : μ i ≠ 0 := by
    intro h
    have := hμ i
    simp [h] at this
  obtain ⟨r,hr,ht⟩ := exists_between
    (show price (Fintype.card β)/2 < 1/2 by linarith [(range_price _ hk).2.2.2.1])
  exact hf ⟨r,hr,hopt B hB μ hn _ he r ht⟩

/-! A concrete instance of the experiment, with the zeroth coordinate
available as a random seed and all subsequent coordinates for draws. -/

abbrev Tape := ℕ → ℝ

def white : Measure Tape := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
def coord (i : ℕ) : MeasurableSpace Tape :=
  MeasurableSpace.comap (fun ω : Tape => ω i) inferInstance
def past (t : ℕ) : MeasurableSpace Tape := ⨆ i ∈ Set.Iic t, coord i

def product_noise_stmt : Prop := ∃ Z : Noise Tape, Z.P=white ∧ Z.F=past ∧
    ∀ t ω, Z.Y t ω=ω (t+1)
theorem product_noise : product_noise_stmt := by
  have hle (i : ℕ) : coord i ≤ (inferInstance : MeasurableSpace Tape) :=
    (measurable_pi_apply i).comap_le
  have hi : iIndep coord white :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have ha : Monotone past := by
    intro s t h
    apply iSup₂_le
    intro i hi
    exact le_iSup₂ (f := fun i (_ : i ∈ Set.Iic t) => coord i)
      i (le_trans (show i ≤ s from hi) h)
  have hb (t) : past t ≤ (inferInstance : MeasurableSpace Tape) :=
    iSup₂_le fun i _ => hle i
  have hc (t : ℕ) : Measurable[past (t+1)] (fun ω : Tape => ω (t+1)) :=
    measurable_iff_comap_le.mpr
      (le_iSup₂ (f := fun i (_ : i ∈ Set.Iic (t+1)) => coord i) (t+1) (Set.mem_Iic.mpr le_rfl))
  have hd (t : ℕ) (f : Tape → ℝ) (hf : Measurable[past t] f) :
      IndepFun f (fun ω : Tape => ω (t+1)) white := by
    have hsep : Disjoint (Set.Iic t) ({t+1} : Set ℕ) := by simp
    have hh := indep_iSup_of_disjoint hle hi hsep
    have h₁ : Indep (past t) (coord (t+1)) white :=
      indep_of_indep_of_le_right hh
        (le_iSup₂ (f := fun i (_ : i ∈ ({t+1} : Set ℕ)) => coord i) (t+1) rfl)
    exact indep_of_indep_of_le_left h₁ hf.comap_le
  let Z : Noise Tape :=
    ⟨white,by unfold white; infer_instance,fun t ω => ω (t+1),past,ha,hb,hc,
      fun t => (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) (t+1)).map_eq,hd⟩
  exact ⟨Z,rfl,rfl,fun _ _ => rfl⟩

def canonical_no_optimum_stmt : Prop := ∀ K : ℕ, 2 ≤ K →
    ∃ Z : Noise Tape, Z.P=white ∧ Z.F=past ∧ (∀ t ω, Z.Y t ω=ω (t+1)) ∧
      (∃ A : ℕ → Policy (Fin K) Tape, consistent Z A) ∧
      ¬∃ A : ℕ → Policy (Fin K) Tape, optimum Z A
theorem canonical_no_optimum : canonical_no_optimum_stmt := by
  intro K hk
  haveI : NeZero K := ⟨by omega⟩
  obtain ⟨Z,hz,hf,hy⟩ := product_noise
  obtain ⟨B,hB,_⟩ := point_witness Z (fun _ : Fin K => (1:ℝ))
  exact ⟨Z,hz,hf,hy,⟨B,hB⟩,no_optimum Z (by simpa using hk)⟩

/-! Minimum absolute sum sampling. The sentinel is strictly more
expensive than every real arm. The proof need not prescribe tie order. -/

def balance {β : Type} [Fintype β] : Index β
  | none, _, x => absTotal x+1
  | some i, _, x => |x i|

def absolute_meas_stmt : Prop := ∀ {Ω : Type} (m : MeasurableSpace Ω) (f : Ω → ℝ),
    Measurable[m] f → Measurable[m] (fun ω => |f ω|)
theorem absolute_meas : absolute_meas_stmt := by
  intro Ω m f h
  exact continuous_abs.measurable.comp h

def balance_index_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω), predictable_index Z (balance (β := β))
theorem balance_index : balance_index_stmt := by
  intro β Ω _ _ _ Z a ha t i
  cases i with
  | some j => exact absolute_meas (Z.F t) _ (amount_meas Z a ha t j)
  | none =>
    exact (Finset.measurable_sum _ fun j _ => absolute_meas (Z.F t) _ (amount_meas Z a ha t j)).add measurable_const

def actual_pull_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (T : ℕ), follows Z a balance T →
    ∀ t, t < T → ∀ ω, ∃ i, a t ω=some i ∧
      ∀ j, |amount Z a t i ω| ≤ |amount Z a t j ω|
theorem actual_pull : actual_pull_stmt := by
  intro β Ω _ _ _ _ Z a T h t ht ω
  cases b : a t ω with
  | some i =>
    refine ⟨i,rfl,?_⟩
    intro j
    simpa [rankAt,balance,b] using h t ht ω (some j)
  | none =>
    obtain ⟨i⟩ := (inferInstance : Nonempty β)
    have hl := h t ht ω (some i)
    simp only [rankAt,balance,absTotal,b] at hl
    have hs : |amount Z a t i ω| ≤ ∑ j, |amount Z a t j ω| :=
      single_le_sum (f := fun j => |amount Z a t j ω|) (fun _ _ => abs_nonneg _) (mem_univ i)
    linarith

def exact_count_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (T : ℕ), follows Z a balance T →
    ∀ ω, (∑ j, tally a T j ω)=(T:ℝ)
theorem exact_count : exact_count_stmt := by
  intro β Ω _ _ _ _ Z a T h ω
  suffices ∀ t, t ≤ T → (∑ j, tally a t j ω)=(t:ℝ) from this _ le_rfl
  intro t
  induction t with
  | zero => simp [tally]
  | succ t ih =>
    intro ht
    obtain ⟨i,hi,_⟩ := actual_pull Z a T h t ht ω
    exact full_step a t i ω hi (ih (by omega))

def balance_split_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (T : ℕ) (R : ℝ)
    (ω : Ω) (i : β), follows Z a balance T → 0 < T → 0 ≤ R →
    (∀ t, t < T → |Z.Y t ω| ≤ R) → ∃ s : Fin T,
      ∀ j, |amount Z a T j ω| ≤ |amount Z a s.val i ω| + R
theorem balance_split : balance_split_stmt := by
  intro β Ω _ _ _ _ Z a T R ω i h ht hr he
  obtain ⟨s,hs,hmax⟩ := exists_max_image (range T) (fun t => |amount Z a t i ω|)
    (nonempty_range_iff.mpr ht.ne')
  refine ⟨⟨s,mem_range.mp hs⟩,?_⟩
  intro j
  suffices ∀ t, t ≤ T → |amount Z a t j ω| ≤ |amount Z a s i ω|+R from this _ le_rfl
  intro t
  induction t with
  | zero => intro _; simp only [amount,range_zero,sum_empty,abs_zero]; positivity
  | succ t ih =>
    intro hT
    rw [amount_next]
    by_cases b : a t ω=some j
    · rw [if_pos b]
      obtain ⟨k,hk,hmin⟩ := actual_pull Z a T h t hT ω
      obtain rfl := Option.some.inj (hk.symm.trans b)
      exact (abs_add_le _ _).trans
        (add_le_add ((hmin i).trans (hmax t (mem_range.mpr hT))) (he t hT))
    · rw [if_neg b,add_zero]
      exact ih (by omega)

def changeArm {β : Type} [DecidableEq β] (w : β → ℝ) (i : β) (z : ℝ) (s : ℕ) :
    Drift β := fun t j =>
  if j=some i then if t < s then z else -z else fixed w t j

def truncated_sum_stmt : Prop := ∀ (f : ℕ → ℝ) (s T : ℕ), s ≤ T →
    (∑ t ∈ range T, if t < s then f t else 0) = ∑ t ∈ range s, f t
theorem truncated_sum : truncated_sum_stmt := by
  intro f s T h
  rw [← sum_filter]
  have he : (range T).filter (fun t => t < s) = range s := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  rw [he]

def tilted_weight_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (w : β → ℝ) (i : β) (z : ℝ) (s T : ℕ) (ω),
    s ≤ T → z^2=(w i)^2 →
    ell Z a (changeArm w i z s) T ω = ell Z a (fixed w) T ω +
      2*z*amount Z a s i ω - (z+w i)*amount Z a T i ω
theorem tilted_weight : tilted_weight_stmt := by
  intro β Ω _ _ Z a w i z s T ω hs hz
  let f (t : ℕ) := if a t ω=some i then Z.Y t ω else 0
  have he : amount Z a s i ω=∑ t ∈ range T, if t < s then f t else 0 :=
    (truncated_sum f s T hs).symm
  rw [he]
  unfold ell amount
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases h : a t ω=some i
  · by_cases b : t < s <;> simp [f,changeArm,h,b,fixed,pay] <;> linarith
  · simp [f,changeArm,h]

def admissible {β : Type} [Fintype β] [DecidableEq β] (μ w : β → ℝ) (r : ℝ) :=
  (∀ i, |w i| ≤ |μ i|) ∧ (∀ i, r ≤ (μ i)^2-(w i)^2) ∧
  (∀ i, (∑ j ∈ univ.erase i, |μ j-w j|) ≤ 2*|w i|)

def tilt_amplitude_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ w : β → ℝ) (r : ℝ) (i : β) (s : ℕ) (b : Bool),
    admissible μ w r → ∀ t j, |changeArm w i (orient b |w i|) s t j| ≤ absTotal μ
theorem tilt_amplitude : tilt_amplitude_stmt := by
  intro β _ _ μ w r i s b h t j
  have hm (k : β) : |w k| ≤ absTotal μ := (h.1 k).trans
    (single_le_sum (f := fun j => |μ j|) (fun _ _ => abs_nonneg _) (mem_univ _))
  have hn : 0 ≤ absTotal μ := sum_nonneg fun _ _ => abs_nonneg _
  by_cases hj : j=some i
  · cases b <;> simpa [changeArm,hj,orient,apply_ite abs] using hm i
  · rw [changeArm,if_neg hj]
    cases j with
    | none => simpa [fixed] using hn
    | some j => exact hm j

def wrong_linear_stmt : Prop := ∀ x u z : ℝ, u ≠ 0 → u*x ≤ 0 → |z| ≤ |u| → (u+z)*x ≤ 0
theorem wrong_linear : wrong_linear_stmt := by
  intro x u z hu hx hz
  rcases lt_or_gt_of_ne hu with h|h
  · rw [abs_of_neg h] at hz
    have hb : 0 ≤ x := le_of_not_gt fun h₁ => (mul_pos_of_neg_of_neg h h₁).not_ge hx
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp hz).2]) hb
  · rw [abs_of_pos h] at hz
    have hb : x ≤ 0 := le_of_not_gt fun h₁ => (mul_pos h h₁).not_ge hx
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(abs_le.mp hz).1]) hb

def totalGap {β : Type} [Fintype β] (μ w : β → ℝ) := ∑ j, |μ j-w j|

def tilted_contrast_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ w : β → ℝ)
    (T : ℕ) (ω : Ω) (r : ℝ), (∀ i, r ≤ (μ i)^2-(w i)^2) →
    (∑ j, tally a T j ω)=(T:ℝ) →
    ell Z a (fixed μ) T ω - ell Z a (fixed w) T ω ≤
      (∑ i, (μ i-w i)*amount Z a T i ω)-r/2*T
theorem tilted_contrast : tilted_contrast_stmt := by
  intro β Ω _ _ _ Z a μ w T ω r h hs
  rw [label_weight,label_weight,← sum_sub_distrib]
  calc
    _ ≤ ∑ j, ((μ j-w j)*amount Z a T j ω - r/2*tally a T j ω) := by
      apply sum_le_sum
      intro j _
      unfold scoreSum
      linarith [mul_le_mul_of_nonneg_right (h j) (count_nonneg a T j ω)]
    _ = _ := by rw [sum_sub_distrib,← mul_sum,hs]

def contrasts_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ w x : β → ℝ) (M R z r : ℝ) (i : β),
    admissible μ w r → 0 ≤ M → 0 ≤ R → (∀ j, |x j| ≤ M+R) →
    |z|=|w i| → μ i ≠ 0 → μ i*x i ≤ 0 →
    (∑ j, (μ j-w j)*x j) ≤ 2*|w i| *M-(z+w i)*x i + totalGap μ w * R
theorem contrasts : contrasts_stmt := by
  intro β _ _ μ w x M R z r i h hm hr hb hz hn he
  have h₁ := wrong_linear (x i) (μ i) z hn he (hz.le.trans (h.1 i))
  have h₂ : (∑ j ∈ univ.erase i, (μ j-w j)*x j) ≤
      ∑ j ∈ univ.erase i, |μ j-w j| *(M+R) := by
    apply sum_le_sum
    intro j _
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
  rw [← sum_mul,mul_add] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (h.2.2 i) hm
  have h₄ : (∑ j ∈ univ.erase i, |μ j-w j|) ≤ totalGap μ w :=
    sum_le_sum_of_subset_of_nonneg (erase_subset i univ) (fun _ _ _ => abs_nonneg _)
  rw [← add_sum_erase _ _ (mem_univ i)]
  linarith [mul_le_mul_of_nonneg_right h₄ hr]

def balance_comp_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ w : β → ℝ) (T : ℕ)
    (r R : ℝ) (ω : Ω), (∀ j, μ j ≠ 0) → admissible μ w r →
    follows Z a balance T → 0 < T → 0 ≤ R →
    (∀ t, t < T → |Z.Y t ω| ≤ R) → ω ∈ err (empirical Z a T) μ →
    ∃ i : β, ∃ s : Fin T, ∃ b : Bool,
      ell Z a (fixed μ) T ω ≤ ell Z a (changeArm w i (orient b |w i|) s.val) T ω +
      totalGap μ w * R - r/2*T
theorem balance_comp : balance_comp_stmt := by
  intro β Ω _ _ _ _ Z a μ w T r R ω hp h ha ht hr he hf
  obtain ⟨i,hi⟩ := wrong Z a T μ ω hf
  obtain ⟨s,hs⟩ := balance_split Z a T R ω i ha ht hr he
  let y := amount Z a s.val i ω
  let b := decide (0 ≤ y)
  let z := orient b |w i|
  have hz : |z|=|w i| := by unfold z orient; split <;> simp
  have hsq : z^2=(w i)^2 := by rw [← sq_abs z,hz,sq_abs]
  have heq : z*y=|w i| * |y| := by
    rcases le_or_gt 0 y with h'|h'
    · simp [z,b,orient,h',abs_of_nonneg h']
    · simp [z,b,orient,not_le.mpr h',abs_of_neg h']
  have hx := contrasts μ w (fun j => amount Z a T j ω) |y| R z r i h
    (abs_nonneg _) hr hs hz (hp i) hi
  have hc := tilted_contrast Z a μ w T ω r h.2.1 (exact_count Z a T ha ω)
  refine ⟨i,s,b,?_⟩
  rw [tilted_weight Z a w i z s.val T ω s.isLt.le hsq]
  unfold y at *
  linarith

def surcharge {β : Type} [Fintype β] (μ w : β → ℝ) :=
  (totalGap μ w)^2/2 + totalGap μ w * absTotal μ

def balance_bound_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ w : β → ℝ) (T : ℕ)
    (r : ℝ), (∀ j, μ j ≠ 0) → admissible μ w r →
    pre Z a → follows Z a balance T → 0 < T →
    risk Z (empirical Z a T) T μ ≤
      4*Fintype.card β*(T:ℝ)^2*Real.exp (surcharge μ w-r/2*T)
theorem balance_bound : balance_bound_stmt := by
  intro β Ω _ _ _ _ Z a μ w T r hp h ha hf ht
  let v (j : β × Fin T × Bool) := changeArm w j.1 (orient j.2.2 |w j.1|) j.2.1.val
  let u (j : (β × Fin T × Bool) × Fin T × Bool) := spike (v j.1) (totalGap μ w) j.2
  have hm := err_meas Z _ μ (empirical_legal Z a ha T)
  have hc : (Fintype.card ((β × Fin T × Bool) × Fin T × Bool):ℝ) =
      4*Fintype.card β*(T:ℝ)^2 := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    ring
  rw [← hc]
  apply finite_cover Z a (fixed μ) u _ _ _ ha hm
  intro ω he
  obtain ⟨k,hk,heq⟩ := largest_jump Z T ω ht
  obtain ⟨i,s,b,h₁⟩ := balance_comp Z a μ w T r _ ω hp h hf ht (abs_nonneg _) hk he
  have h₂ := spike_bound Z a (v (i,s,b)) (totalGap μ w) (absTotal μ) T k ω
    (sum_nonneg fun _ _ => abs_nonneg _) (tilt_amplitude μ w r i s.val b h) (heq _)
  refine ⟨((i,s,b),k),?_⟩
  change _ ≤ _ + ell Z a (spike (v (i,s,b)) (totalGap μ w) k) T ω
  change _ ≤ ell Z a (v (i,s,b)) T ω + _ - _ at h₁
  unfold surcharge
  linarith

def balance_rate_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : ℕ → Moves β Ω) (μ w : β → ℝ)
    (r : ℝ), (∀ j, μ j ≠ 0) → admissible μ w r →
    (∀ T, pre Z (a T)) → (∀ T, follows Z (a T) balance T) →
    achieves (errors Z (fun T => empirical Z (a T) T) μ) (r/2)
theorem balance_rate : balance_rate_stmt := by
  intro β Ω _ _ _ _ Z a μ w r hp h ha hf
  apply polynomial_rate _ (4*Fintype.card β*Real.exp (surcharge μ w)) 0 (r/2) 2 (by positivity)
  filter_upwards [eventually_gt_atTop 0] with T ht
  refine (balance_bound Z (a T) μ w T r hp h (ha T) (hf T) ht).trans ?_
  rw [Real.exp_sub,zero_mul,zero_sub,Real.exp_neg]
  exact le_of_eq (by ring)

def shrink {β : Type} (μ : β → ℝ) (c : ℝ) (i : β) := if μ i < 0 then μ i+c else μ i-c

def shrink_eq_stmt : Prop := ∀ {β : Type} (μ : β → ℝ) (c : ℝ), 0 ≤ c →
    ∀ i, c ≤ |μ i| → |μ i-shrink μ c i|=c ∧ |shrink μ c i|=|μ i|-c
theorem shrink_eq : shrink_eq_stmt := by
  intro β μ c hc i hi
  unfold shrink
  split
  next h =>
    rw [abs_of_neg h] at hi ⊢
    rw [abs_of_nonpos (by linarith : μ i+c ≤ 0),show μ i-(μ i+c)= -c by ring,
      abs_neg,abs_of_nonneg hc]
    exact ⟨rfl,by ring⟩
  next h =>
    rw [abs_of_nonneg (le_of_not_gt h)] at hi ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ μ i-c),show μ i-(μ i-c)=c by ring,
      abs_of_nonneg hc]
    exact ⟨rfl,rfl⟩

def price_shift_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ)
    (d : ℝ), 2 ≤ Fintype.card β → 0 < d → (∀ i, d ≤ |μ i|) →
    admissible μ (shrink μ (2*d/(Fintype.card β+1))) (price (Fintype.card β)*d^2)
theorem price_shift : price_shift_stmt := by
  intro β _ _ μ d hk hd hμ
  let K := Fintype.card β
  let c : ℝ := 2*d/(K+1)
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : c ≤ d := by
    unfold c
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he (i) := shrink_eq μ c hc i (hb.trans (hμ i))
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [(he i).2]
    exact sub_le_self _ hc
  · intro i
    rw [← sq_abs (μ i),← sq_abs (shrink μ c i),(he i).2]
    have heq : price K*d^2=d^2-(d-c)^2 := by
      unfold price c
      field_simp
      ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right (hμ i) hc]
  · intro i
    rw [(he i).2]
    have heq : (∑ j ∈ univ.erase i, |μ j-shrink μ c j|) =
        ((K:ℝ)-1)*c := by
      simp_rw [fun j => (he j).1]
      rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,
        Nat.cast_sub (by omega),Nat.cast_one]
    rw [heq]
    have hc' : ((K:ℝ)+1)*c=2*d := by unfold c; field_simp
    linarith [hμ i]

/-! The same measurable choices can be used at all horizons. -/

def anytime_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (F : Index β), predictable_index Z F →
    ∃ a, pre Z a ∧ ∀ T, follows Z a F T
theorem anytime : anytime_stmt := by
  intro β Ω _ _ _ Z F hf
  let D := {a : Moves β Ω // pre Z a}
  have step (t : ℕ) (a : D) : ∃ b : D, (∀ s, s < t → b.val s=a.val s) ∧
      ∀ ω i, rankAt Z a.val F t (b.val t ω) ω ≤ rankAt Z a.val F t i ω := by
    obtain ⟨g,hg,hmin⟩ := @finite_min (Option β) Ω (Z.F t)
      (rankAt Z a.val F t) (hf a.val a.property t) univ univ_nonempty
    let b : Moves β Ω := Function.update a.val t g
    have hpre : pre Z b := by
      intro s i
      by_cases h : s=t
      · subst s
        simpa [b] using hg i
      · simpa [b,h] using a.property s i
    refine ⟨⟨b,hpre⟩,fun s h => Function.update_of_ne h.ne _ _,?_⟩
    intro ω i
    change rankAt Z a.val F t (b t ω) ω ≤ _
    rw [show b t=g by simp [b]]
    exact (hmin ω).2 i (mem_univ _)
  choose next hn hm using step
  obtain ⟨a₀,h₀,_⟩ := sample Z F hf 0
  let B : ℕ → D := Nat.rec ⟨a₀,h₀⟩ next
  let a : Moves β Ω := fun t => (B (t+1)).val t
  have hb (s t) (h : s < t) : a s=(B t).val s := by
    induction t, h using Nat.le_induction with
    | base => rfl
    | succ t h ih => exact ih.trans (hn t (B t) s h).symm
  refine ⟨a,fun t => (B (t+1)).property t,?_⟩
  intro T t _ ω i
  have he := past_rank Z a (B t).val F t (fun s hs => hb s t hs)
  rw [he,he]
  exact hm t (B t) ω i

def balance_guarantee_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω),
    2 ≤ Fintype.card β → pre Z a → (∀ T, follows Z a balance T) →
    consistent Z (empirical Z a) ∧
      ∀ (μ : β → ℝ) (d : ℝ), 0 < d → (∀ i, d ≤ |μ i|) →
      achieves (errors Z (empirical Z a) μ) (price (Fintype.card β)*d^2/2)
theorem balance_guarantee : balance_guarantee_stmt := by
  intro β Ω _ _ _ Z a hk ha hf
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have hg (μ : β → ℝ) (d : ℝ) (hd : 0 < d) (hm : ∀ i, d ≤ |μ i|) :=
    balance_rate Z (fun _ => a) μ _ _ (fun i => abs_pos.mp (hd.trans_le (hm i)))
      (price_shift μ d hk hd hm) (fun _ => ha) hf
  refine ⟨⟨fun T => empirical_legal Z a ha T,?_⟩,hg⟩
  intro μ hμ
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => |μ i|) univ_nonempty
  have hd := abs_pos.mpr (hμ i)
  have hp := (range_price _ hk).2.2.1
  have hpos : 0 < price (Fintype.card β)*|μ i|^2/2 := by positivity
  obtain ⟨r,hr,he⟩ := exists_between hpos
  exact squeeze_zero' (Eventually.of_forall (fun T => risk_nonnegative Z _ T μ))
    (hg μ |μ i| hd (fun j => hi j (mem_univ j)) r he) (exp_decay r hr)

def sharp_price_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω), 2 ≤ Fintype.card β →
    (∃ a : Moves β Ω, pre Z a ∧ (∀ T, follows Z a balance T) ∧
      consistent Z (empirical Z a) ∧
      ∀ (μ : β → ℝ) (d : ℝ), 0 < d → (∀ i, d ≤ |μ i|) →
      achieves (errors Z (empirical Z a) μ) (price (Fintype.card β)*d^2/2)) ∧
    (∀ A : ℕ → Policy β Ω, (∀ T, legal Z (A T)) →
      ∃ μ : β → ℝ, (∀ i, |μ i|=1) ∧
        ¬faster (errors Z A μ) (price (Fintype.card β)/2) ∧
        ∃ B : ℕ → Policy β Ω, consistent Z B ∧ achieves (errors Z B μ) (1/2))
theorem sharp_price : sharp_price_stmt := by
  intro β Ω _ _ _ Z hk
  obtain ⟨a,ha,hf⟩ := anytime Z _ (@balance_index β Ω _ _ _ Z)
  exact ⟨⟨a,ha,hf,balance_guarantee Z a hk ha hf⟩,fun A => unit_witness Z A hk⟩

/-!
The remaining-budget index. A deterministic likelihood direction will
give the finite error bound directly. Truncating a label at its final
pre-pull count removes any cost from its last jump.
-/

def scale (T : ℕ) (n : ℝ) := Real.sqrt (n*(1-n/T))

def idx (T : ℕ) (n x : ℝ) := |x| / scale T n

def adjusted {β : Type} [Fintype β] (T : ℕ) : Index β
  | none, n, x => (∑ j, idx T (n j) (x j))+1
  | some i, n, x => idx T (n i) (x i)

def observed {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω] (Z : Noise Ω)
    (a : Moves β Ω) (T t : ℕ) (i : β) (ω : Ω) :=
  idx T (tally a t i ω) (amount Z a t i ω)

def idx_meas_stmt : Prop := ∀ {Ω : Type} (m : MeasurableSpace Ω) (T : ℕ)
    (n x : Ω → ℝ), Measurable[m] n → Measurable[m] x →
    Measurable[m] (fun ω => idx T (n ω) (x ω))
theorem idx_meas : idx_meas_stmt := by
  intro Ω m T n x hn hx
  unfold idx scale
  fun_prop

def adj_meas_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (T : ℕ), predictable_index Z (adjusted (β := β) T)
theorem adj_meas : adj_meas_stmt := by
  intro β Ω _ _ _ Z T a ha t i
  have h (j) := idx_meas (Z.F t) T _ _ (count_meas Z a ha t j) (amount_meas Z a ha t j)
  cases i with
  | some j => exact h j
  | none => exact (Finset.measurable_sum _ fun j _ => h j).add measurable_const

def idx_nonneg_stmt : Prop := ∀ (T : ℕ) (n x : ℝ), 0 ≤ idx T n x
theorem idx_nonneg : idx_nonneg_stmt := by
  intro T n x
  unfold idx scale
  positivity

def adj_pull_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (T : ℕ),
    follows Z a (adjusted T) T → ∀ t, t < T → ∀ ω, ∃ i, a t ω=some i ∧
      ∀ j, observed Z a T t i ω ≤ observed Z a T t j ω
theorem adj_pull : adj_pull_stmt := by
  intro β Ω _ _ _ _ Z a T h t ht ω
  cases b : a t ω with
  | some i =>
    refine ⟨i,rfl,?_⟩
    intro j
    simpa [rankAt,adjusted,b,observed] using h t ht ω (some j)
  | none =>
    obtain ⟨i⟩ := (inferInstance : Nonempty β)
    have hl := h t ht ω (some i)
    simp only [rankAt,adjusted,b] at hl
    have hs : observed Z a T t i ω ≤ ∑ j, observed Z a T t j ω :=
      single_le_sum (f := fun j => observed Z a T t j ω)
        (fun _ _ => idx_nonneg _ _ _) (mem_univ i)
    unfold observed at hs
    linarith

def adj_count_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (T : ℕ), follows Z a (adjusted T) T →
    ∀ ω, (∑ j, tally a T j ω)=(T:ℝ)
theorem adj_count : adj_count_stmt := by
  intro β Ω _ _ _ _ Z a T h ω
  suffices ∀ t, t ≤ T → (∑ j, tally a t j ω)=(t:ℝ) from this _ le_rfl
  intro t
  induction t with
  | zero => simp [tally]
  | succ t ih =>
    intro ht
    obtain ⟨i,hi,_⟩ := adj_pull Z a T h t ht ω
    exact full_step a t i ω hi (ih (by omega))

def count_mono_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] (a : Moves β Ω) (i : β)
    (ω : Ω), Monotone (fun t => tally a t i ω)
theorem count_mono : count_mono_stmt := by
  intro β Ω _ a i ω
  apply monotone_nat_of_le_succ
  intro t
  simp only [count_next a t i ω]
  split <;> linarith

def count_cap_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] (a : Moves β Ω) (t : ℕ)
    (i : β) (ω : Ω), tally a t i ω ≤ (t:ℝ)
theorem count_cap : count_cap_stmt := by
  intro β Ω _ a t i ω
  calc
    _ ≤ ∑ _s ∈ range t, (1:ℝ) := sum_le_sum fun s _ => by split <;> norm_num
    _ = _ := by simp

def count_fin_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] (a : Moves β Ω)
    (i : β) (ω : Ω) (t T : ℕ), t < T → ∃ q : Fin T, (q.val:ℝ)=tally a t i ω
theorem count_fin : count_fin_stmt := by
  intro β Ω _ a i ω t T ht
  let n := ∑ s ∈ range t, if a s ω=some i then (1:ℕ) else 0
  have he : (n:ℝ)=tally a t i ω := by simp [n,tally]
  have hn : n < T := by
    have h : (n:ℝ) < T := he ▸ (count_cap a t i ω).trans_lt (Nat.cast_lt.mpr ht)
    exact_mod_cast h
  exact ⟨⟨n,hn⟩,he⟩

def adj_restore_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] [MeasurableSpace Ω]
    (Z : Noise Ω) (a : Moves β Ω) (T t : ℕ) (i : β) (ω : Ω), t < T →
    |amount Z a t i ω| = observed Z a T t i ω * scale T (tally a t i ω)
theorem adj_restore : adj_restore_stmt := by
  intro β Ω _ _ Z a T t i ω ht
  have ht' : tally a t i ω < T := (count_cap a t i ω).trans_lt (Nat.cast_lt.mpr ht)
  rcases (count_nonneg a t i ω).eq_or_lt with h|h
  · have he := raw_bound Z a (∑ s ∈ range t, |Z.Y s ω|) t ω (fun s hs =>
      single_le_sum (f := fun j => |Z.Y j ω|) (fun _ _ => abs_nonneg _) (mem_range.mpr hs)) i
    rw [← h,zero_mul] at he
    simp [le_antisymm he (abs_nonneg _),observed,idx]
  · have h₀ : 0 < scale T (tally a t i ω) :=
      Real.sqrt_pos.2 (mul_pos h (sub_pos.2 ((div_lt_one (h.trans ht')).2 ht')))
    exact (div_mul_cancel₀ _ h₀.ne').symm

def last_pull_stmt : Prop := ∀ {β Ω : Type} [DecidableEq β] (a : Moves β Ω)
    (T : ℕ) (ω : Ω) (j : β), 0 < T →
    ∃ t : Fin T, tally a T j ω ≤ tally a t.val j ω + 1 ∧
       (t.val=0 ∨ a t.val ω=some j)
theorem last_pull : last_pull_stmt := by
  intro β Ω _ a T ω j ht
  induction T with
  | zero => omega
  | succ t ih =>
    by_cases b : a t ω=some j
    · exact ⟨⟨t,lt_add_one t⟩,by rw [count_next,if_pos b],Or.inr b⟩
    rw [count_next,if_neg b,add_zero]
    rcases t.eq_zero_or_pos with rfl|h
    · exact ⟨⟨0,by omega⟩,le_add_of_nonneg_right zero_le_one,Or.inl rfl⟩
    obtain ⟨s,hs,hh⟩ := ih h
    exact ⟨⟨s.val,by omega⟩,hs,hh⟩

def adj_witness_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (T : ℕ) (ω : Ω) (i : β),
    follows Z a (adjusted T) T → 0 < T →
    ∃ L q : β → Fin T,
      (∀ j, ((q j).val:ℝ)=tally a (L j).val j ω) ∧
      (∀ j, j ≠ i → tally a T j ω ≤ ((q j).val:ℝ)+1) ∧
      (∀ j, observed Z a T (L j).val j ω ≤ observed Z a T (L i).val i ω)
theorem adj_witness : adj_witness_stmt := by
  intro β Ω _ _ _ _ Z a T ω i ha ht
  obtain ⟨s,hs,hmax⟩ := exists_max_image (range T) (fun t => observed Z a T t i ω)
    (nonempty_range_iff.mpr ht.ne')
  have hl (j) := last_pull a T ω j ht
  choose ℓ hn he using hl
  let L := Function.update ℓ i (⟨s,mem_range.mp hs⟩ : Fin T)
  have hc (j) := count_fin a j ω (L j).val T (L j).isLt
  choose q hq using hc
  refine ⟨L,q,hq,?_,?_⟩
  · intro j h
    rw [hq j,show L j=ℓ j from Function.update_of_ne h _ _]
    exact hn j
  intro j
  by_cases b : j=i
  · rw [b]
  rw [show L j=ℓ j from Function.update_of_ne b _ _,show L i=⟨s,mem_range.mp hs⟩ by simp [L]]
  apply le_trans _ (hmax (ℓ j).val (mem_range.mpr (ℓ j).isLt))
  rcases he j with h|h
  · rw [h]
    simp [observed,idx,amount]
  obtain ⟨k,hk,hmin⟩ := adj_pull Z a T ha (ℓ j).val (ℓ j).isLt ω
  obtain rfl := Option.some.inj (hk.symm.trans h)
  exact hmin i

def realQ {β : Type} {T : ℕ} (q : β → Fin T) (j : β) := ((q j).val:ℝ)

def contrast_mass {β : Type} [DecidableEq β] [Fintype β]
    (i : β) (T : ℕ) (q g : β → ℝ) :=
  ∑ j ∈ univ.erase i, |g j| * scale T (q j)

def boost {β : Type} [DecidableEq β] [Fintype β]
    (i : β) (T : ℕ) (q g : β → ℝ) :=
  contrast_mass i T q g / scale T (q i)

def cover_linear_stmt : Prop := ∀ {β : Type} [DecidableEq β] [Fintype β]
    (i : β) (T : ℕ) (q g x : β → ℝ),
    (∀ j, |x j|=idx T (q j) (x j) * scale T (q j)) →
    (∀ j, idx T (q j) (x j) ≤ idx T (q i) (x i)) →
    ∃ b : Bool, (∑ j ∈ univ.erase i, g j*x j) ≤ orient b (boost i T q g) * x i
theorem cover_linear : cover_linear_stmt := by
  intro β _ _ i T q g x he hm
  have hl : (∑ j ∈ univ.erase i, g j*x j) ≤ boost i T q g * |x i| := by
    calc
      _ ≤ ∑ j ∈ univ.erase i, |g j| * scale T (q j) * idx T (q i) (x i) := by
        apply sum_le_sum
        intro j _
        apply le_trans (le_abs_self _)
        rw [abs_mul,he j,mul_assoc,mul_comm (idx _ _ _)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hm j) (Real.sqrt_nonneg _)) (abs_nonneg _)
      _ = _ := by
        rw [← sum_mul,boost,contrast_mass,idx]
        ring
  rcases le_or_gt 0 (x i) with h|h
  · exact ⟨true,by simpa [orient,abs_of_nonneg h] using hl⟩
  · exact ⟨false,by simpa [orient,abs_of_neg h] using hl⟩

def scale_sq_stmt : Prop := ∀ (T : ℕ) (n : ℝ), 0 < T → 0 ≤ n → n ≤ T →
    (scale T n)^2=n*(1-n/T)
theorem scale_sq : scale_sq_stmt := by
  intro T n ht hn he
  exact Real.sq_sqrt (mul_nonneg hn
    (sub_nonneg.mpr ((div_le_one (by positivity : 0 < (T:ℝ))).mpr he)))

def boost_sq_stmt : Prop := ∀ {β : Type} [DecidableEq β] [Fintype β]
    (i : β) (T : ℕ) (q g : β → ℝ), 0 < T →
    (∀ j, 0 ≤ q j) → (∀ j, q j < T) → (∑ j, q j) ≤ T →
    (boost i T q g)^2*q i + (∑ j ∈ univ.erase i, (g j)^2*q j) ≤
      T*(∑ j ∈ univ.erase i, (g j)^2)
theorem boost_sq : boost_sq_stmt := by
  intro β _ _ i T q g ht hq hn hu
  let F := univ.erase i
  let U (j) := (g j)^2*(1-q j/T)
  have ht' : 0 < (T:ℝ) := by positivity
  have hp (j) : 0 < 1-q j/T := sub_pos.mpr ((div_lt_one ht').mpr (hn j))
  have hv (j) (_ : j ∈ F) : 0 ≤ U j := mul_nonneg (sq_nonneg _) (hp j).le
  have hh : (contrast_mass i T q g)^2 ≤ (∑ j ∈ F, q j)*(∑ j ∈ F, U j) := by
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul F (fun j _ => hq j) hv
    intro j _
    rw [mul_pow,sq_abs,scale_sq _ _ ht (hq j) (hn j).le]
    unfold U
    ring
  have hu' : ∑ j ∈ F, q j ≤ (T:ℝ)-q i := by
    rw [← add_sum_erase _ _ (mem_univ i)] at hu
    unfold F
    linarith
  have hl : (boost i T q g)^2*q i ≤ (T:ℝ)*(∑ j ∈ F, U j) := by
    rcases (hq i).eq_or_lt with hi|hi
    · rw [← hi,mul_zero]
      exact mul_nonneg ht'.le (sum_nonneg hv)
    have heq : (boost i T q g)^2*q i = (contrast_mass i T q g)^2/(1-q i/T) := by
      rw [boost,div_pow,scale_sq _ _ ht (hq i) (hn i).le]
      field_simp
    rw [heq,div_le_iff₀ (hp i)]
    apply (hh.trans (mul_le_mul_of_nonneg_right hu' (sum_nonneg hv))).trans
    exact le_of_eq (by field_simp)
  have hz : (T:ℝ)*(∑ j ∈ F, U j)+(∑ j ∈ F, (g j)^2*q j) = T*(∑ j ∈ F, (g j)^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold U
    field_simp
    ring
  exact (add_le_add_right hl _).trans_eq hz

def splice {β : Type} {T : ℕ} (μ v : β → ℝ) (L : β → Fin T) : Drift β :=
  fun t j => j.elim 0 (fun k => if t < (L k).val then v k else μ k)

def splice_identity_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (T : ℕ)
    (μ v : β → ℝ) (L : β → Fin T) (ω : Ω),
    ell Z a (splice μ v L) T ω - ell Z a (fixed μ) T ω =
    ∑ j, ((v j-μ j)*amount Z a (L j).val j ω -
      ((v j)^2-(μ j)^2)/2*tally a (L j).val j ω)
theorem splice_identity : splice_identity_stmt := by
  intro β Ω _ _ _ Z a T μ v L ω
  let f (j : β) (t : ℕ) :=
    if a t ω=some j then (v j-μ j)*Z.Y t ω-((v j)^2-(μ j)^2)/2 else 0
  have he (j) : (v j-μ j)*amount Z a (L j).val j ω -
      ((v j)^2-(μ j)^2)/2*tally a (L j).val j ω =
      ∑ t ∈ range T, if t < (L j).val then f j t else 0 := by
    rw [truncated_sum (f j) _ _ (L j).isLt.le]
    unfold amount tally
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : a t ω=some j <;> simp [f,h]
  simp_rw [he]
  rw [sum_comm]
  unfold ell
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  cases h : a t ω with
  | none => simp [splice,fixed,f,h]
  | some k =>
    rw [sum_eq_single k]
    · by_cases b : t < (L k).val <;> simp [splice,fixed,f,h,b,pay]
      ring
    · intro j _ hj
      simp [f,h,hj.symm]
    · simp

def shifted {β : Type} [DecidableEq β] (μ g : β → ℝ) (i : β) (z : ℝ) (j : β) :=
  if j=i then z else μ j-g j

def shifted_log_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (T : ℕ)
    (μ g : β → ℝ) (L : β → Fin T) (ω : Ω) (i : β) (z : ℝ),
    ell Z a (fixed μ) T ω -
      ell Z a (splice (Function.update μ i 0) (shifted μ g i z) L) T ω =
    scoreSum Z a μ T ω i -
      z*amount Z a (L i).val i ω + z^2/2*tally a (L i).val i ω +
      (∑ j ∈ univ.erase i, g j*amount Z a (L j).val j ω) -
      (∑ j ∈ univ.erase i, (μ j*g j-(g j)^2/2)*tally a (L j).val j ω)
theorem shifted_log : shifted_log_stmt := by
  intro β Ω _ _ _ Z a T μ g L ω i z
  let ν := Function.update μ i 0
  let v := shifted μ g i z
  let f (j) := (v j-ν j)*amount Z a (L j).val j ω -
      ((v j)^2-(ν j)^2)/2*tally a (L j).val j ω
  have he := splice_identity Z a T ν v L ω
  have hi : f i = z*amount Z a (L i).val i ω - z^2/2*tally a (L i).val i ω := by
    simp [f,ν,v,shifted]
  have hj : (∑ j ∈ univ.erase i, f j) =
      (∑ j ∈ univ.erase i, (μ j*g j-(g j)^2/2)*tally a (L j).val j ω) -
      (∑ j ∈ univ.erase i, g j*amount Z a (L j).val j ω) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j h
    simp [f,v,ν,shifted,(mem_erase.mp h).1]
    ring
  change _ = ∑ j, f j at he
  rw [← add_sum_erase _ _ (mem_univ i),hi,hj] at he
  have hh := erase_label Z a μ T ω i
  unfold v ν at he
  linarith

def difficulty {β : Type} [Fintype β] (μ : β → ℝ) := ∑ j, 1/(μ j)^2

def otherTime {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ) (i : β) :=
  ∑ j ∈ univ.erase i, 1/(μ j)^2

def coeff {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ) (i : β) :=
  min ((μ i)^2/2) (1/otherTime μ i)

def benefit {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ) (i : β) :=
  2*coeff μ i-(coeff μ i)^2*otherTime μ i

def gradient {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ) (i j : β) :=
  coeff μ i/μ j

def other_pos_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ),
    (∀ j, μ j ≠ 0) → 2 ≤ Fintype.card β → ∀ i, 0 < otherTime μ i
theorem other_pos : other_pos_stmt := by
  intro β _ _ μ hp hk i
  apply sum_pos
  · intro j _
    exact one_div_pos.mpr (sq_pos_of_ne_zero (hp j))
  · rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ]
    omega

def benefit_strict_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ),
    (∀ j, μ j ≠ 0) → 2 ≤ Fintype.card β → ∀ i,
    0 < coeff μ i ∧ coeff μ i ≤ (μ i)^2/2 ∧
      1/difficulty μ < benefit μ i
theorem benefit_strict : benefit_strict_stmt := by
  intro β _ _ μ hp hk i
  have hm := other_pos μ hp hk i
  have hd := sq_pos_of_ne_zero (hp i)
  have he : difficulty μ=1/(μ i)^2+otherTime μ i :=
    (add_sum_erase _ _ (mem_univ i)).symm
  refine ⟨lt_min (half_pos hd) (one_div_pos.mpr hm),min_le_left _ _,?_⟩
  rw [he,benefit,coeff]
  let p := (μ i)^2
  let u := otherTime μ i
  change 1/(1/p+u) < 2*min (p/2) (1/u)-(min (p/2) (1/u))^2*u
  have hP : 0 < p := hd
  have hU : 0 < u := hm
  rw [div_lt_iff₀ (by positivity)]
  rcases le_total (p/2) (1/u) with h|h
  · rw [min_eq_left h]
    have hu := (le_div_iff₀ hU).mp h
    have hpos : 0 < p*u*(3-p*u)/4 := by
      have hlt : 0 < 3-p*u := by linarith
      positivity
    have heq : (2*(p/2)-(p/2)^2*u)*(1/p+u)=1+p*u*(3-p*u)/4 := by
      field_simp
      ring
    linarith
  · rw [min_eq_right h]
    have heq : (2*(1/u)-(1/u)^2*u)*(1/p+u)=1+1/(p*u) := by
      field_simp
      ring
    linarith [show 0 < 1/(p*u) by positivity]

def minimum_value_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ : β → ℝ), (∀ j, μ j ≠ 0) → 2 ≤ Fintype.card β → ∀ i,
    (∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ benefit μ i=x*(μ i)^2+(1-x)^2/otherTime μ i) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → benefit μ i ≤ x*(μ i)^2+(1-x)^2/otherTime μ i)
theorem minimum_value : minimum_value_stmt := by
  intro β _ _ μ hp hk i
  have hm := other_pos μ hp hk i
  obtain ⟨hc,hc',_⟩ := benefit_strict μ hp hk i
  let c := coeff μ i
  let u := otherTime μ i
  have h₁ : c*u ≤ 1 := (le_div_iff₀ hm).mp (min_le_right _ _)
  have h₂ : (1-c*u)*((μ i)^2-2*c)=0 := by
    rcases min_choice ((μ i)^2/2) (1/u) with h|h
    · have he : c=(μ i)^2/2 := h
      rw [he]
      ring
    · have he : c=1/u := h
      rw [he,one_div,inv_mul_cancel₀ hm.ne',sub_self,zero_mul]
  have h₃ (x : ℝ) : x*(μ i)^2+(1-x)^2/u-benefit μ i =
      x*((μ i)^2-2*c)+(1-x-c*u)^2/u := by
    have hu : 0 < u := hm
    change _ - (2*c-c^2*u) = _
    field_simp
    ring
  constructor
  · refine ⟨1-c*u,by linarith,sub_le_self _ (mul_nonneg hc.le hm.le),?_⟩
    have h₄ := h₃ (1-c*u)
    rw [h₂,show 1-(1-c*u)-c*u=0 by ring] at h₄
    simp at h₄
    rw [sub_sub_cancel]
    exact (sub_eq_zero.mp h₄).symm
  · intro x hx _
    apply sub_nonneg.mp
    rw [h₃]
    exact add_nonneg (mul_nonneg hx (by unfold c; linarith)) (div_nonneg (sq_nonneg _) hm.le)

def grad_norm_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ)
    (i : β), (∑ j ∈ univ.erase i, (gradient μ i j)^2) = (coeff μ i)^2 * otherTime μ i
theorem grad_norm : grad_norm_stmt := by
  intro β _ _ μ i
  unfold otherTime gradient
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [div_pow]
  ring

def grad_linear_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ q : β → ℝ) (i : β), (∀ j, μ j ≠ 0) →
    (∑ j ∈ univ.erase i, (μ j*gradient μ i j-(gradient μ i j)^2/2)*q j) =
      coeff μ i * (∑ j ∈ univ.erase i, q j) -
        (∑ j ∈ univ.erase i, (gradient μ i j)^2*q j)/2
theorem grad_linear : grad_linear_stmt := by
  intro β _ _ μ q i hp
  rw [mul_sum,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [show μ j*gradient μ i j=coeff μ i by unfold gradient; field_simp [hp j]]
  ring

def net_budget_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (N q : β → ℝ)
    (i : β) (T : ℕ), (∑ j, N j)=(T:ℝ) → (∀ j, j ≠ i → N j ≤ q j+1) →
    (T:ℝ)-Fintype.card β ≤ N i+∑ j ∈ univ.erase i, q j
theorem net_budget : net_budget_stmt := by
  intro β _ _ N q i T he hq
  have hs : ∑ j ∈ univ.erase i, N j ≤ ∑ j ∈ univ.erase i, (q j+1) :=
    sum_le_sum fun j hj => hq j (mem_erase.mp hj).1
  have hc : ((univ.erase i).card:ℝ) ≤ Fintype.card β := by
    exact_mod_cast card_le_univ (univ.erase i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
  rw [← add_sum_erase _ _ (mem_univ i)] at he
  linarith

def trunc_cost_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ q N : β → ℝ) (i : β) (T : ℕ) (z : ℝ), (∀ j, μ j ≠ 0) → 2 ≤ Fintype.card β →
    0 < T → (∀ j, 0 ≤ q j) → (∀ j, q j < T) → (∀ j, q j ≤ N j) →
    (∀ j, j ≠ i → N j ≤ q j+1) → (∑ j, N j)=(T:ℝ) →
    z^2=(boost i T q (gradient μ i))^2 →
    z^2/2*q i-(μ i)^2/2*N i -
      (∑ j ∈ univ.erase i, (μ j*gradient μ i j-(gradient μ i j)^2/2)*q j) ≤
      coeff μ i * Fintype.card β - benefit μ i/2*T
theorem trunc_cost : trunc_cost_stmt := by
  intro β _ _ μ q N i T z hμ hk ht hq hn hu hl hN hz
  have he : ∑ j, q j ≤ (T:ℝ) := (sum_le_sum fun j _ => hu j).trans_eq hN
  have hb := boost_sq i T q (gradient μ i) ht hq hn he
  rw [← hz,grad_norm] at hb
  have hm := net_budget N q i T hN hl
  obtain ⟨hp,hc,_⟩ := benefit_strict μ hμ hk i
  rw [grad_linear μ q i hμ,benefit]
  linarith [mul_le_mul_of_nonneg_left hm hp.le,
    mul_le_mul_of_nonneg_right hc ((hq i).trans (hu i))]

def adjusted_alt {β : Type} [Fintype β] [DecidableEq β] (μ : β → ℝ)
    (T : ℕ) (i : β) (L q : β → Fin T) (b : Bool) : Drift β :=
  splice (Function.update μ i 0) (shifted μ (gradient μ i) i
    (orient b (boost i T (realQ q) (gradient μ i)))) L

def adjusted_comp_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ : β → ℝ) (T : ℕ)
    (ω : Ω), 2 ≤ Fintype.card β → (∀ i, μ i ≠ 0) →
    follows Z a (adjusted T) T → 0 < T → ω ∈ err (empirical Z a T) μ →
    ∃ i : β, ∃ L q : β → Fin T, ∃ b : Bool,
      ell Z a (fixed μ) T ω ≤ coeff μ i * Fintype.card β - benefit μ i/2*T +
        ell Z a (adjusted_alt μ T i L q b) T ω
theorem adjusted_comp : adjusted_comp_stmt := by
  intro β Ω _ _ _ Z a μ T ω hk hp ha ht he
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,hi⟩ := wrong Z a T μ ω he
  obtain ⟨L,q,hq,hl,hm⟩ := adj_witness Z a T ω i ha ht
  let Q := realQ q
  let X (j) := amount Z a (L j).val j ω
  let N (j) := tally a T j ω
  have hu (j) : Q j=tally a (L j).val j ω := hq j
  have he' (j) : |X j|=idx T (Q j) (X j) * scale T (Q j) := by
    rw [hu]
    exact adj_restore Z a T (L j).val j ω (L j).isLt
  have hm' (j) : idx T (Q j) (X j) ≤ idx T (Q i) (X i) := by
    rw [hu,hu]
    exact hm j
  obtain ⟨b,hb⟩ := cover_linear i T Q (gradient μ i) X he' hm'
  let z := orient b (boost i T Q (gradient μ i))
  have hz : z^2=(boost i T Q (gradient μ i))^2 := by unfold z orient; split <;> ring
  have h₀ (j) : 0 ≤ Q j := Nat.cast_nonneg _
  have h₁ (j) : Q j < T := Nat.cast_lt.mpr (q j).isLt
  have h₂ (j) : Q j ≤ N j := (hu j).le.trans (count_mono a j ω (L j).isLt.le)
  have hc := trunc_cost μ Q N i T z hp hk ht h₀ h₁ h₂ hl (adj_count Z a T ha ω) hz
  have hw := shifted_log Z a T μ (gradient μ i) L ω i z
  simp_rw [← hu] at hw
  refine ⟨i,L,q,b,?_⟩
  rw [← sub_le_iff_le_add,adjusted_alt]
  rw [hw]
  unfold scoreSum
  change (∑ j ∈ univ.erase i, gradient μ i j*X j) ≤ z*X i at hb
  unfold X at hb
  unfold N at hc
  linarith

def adj_bound_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ : β → ℝ) (T : ℕ)
    (C d : ℝ), 2 ≤ Fintype.card β → (∀ i, μ i ≠ 0) → pre Z a →
    follows Z a (adjusted T) T → 0 < T →
    (∀ i, coeff μ i ≤ C) → (∀ i, d ≤ benefit μ i) →
    risk Z (empirical Z a T) T μ ≤
      2*Fintype.card β*Real.exp (C*Fintype.card β)*(T:ℝ)^(Fintype.card β+Fintype.card β)*
      Real.exp (-(d/2*T))
theorem adj_bound : adj_bound_stmt := by
  intro β Ω _ _ _ Z a μ T C d hk hp ha hf ht hc hd
  let u (x : β × (β → Fin T) × (β → Fin T) × Bool) :=
    adjusted_alt μ T x.1 x.2.1 x.2.2.1 x.2.2.2
  have he := err_meas Z _ μ (empirical_legal Z a ha T)
  have hw := finite_cover Z a (fixed μ) u T _ (C*Fintype.card β-d/2*T) ha he
  refine le_trans (hw ?_) ?_
  · intro ω hω
    obtain ⟨i,L,q,b,hb⟩ := adjusted_comp Z a μ T ω hk hp hf ht hω
    exact ⟨(i,L,q,b),hb.trans (add_le_add_right (sub_le_sub
      (mul_le_mul_of_nonneg_right (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hd i)
        (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _))) _)⟩
  · apply le_of_eq
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,sub_eq_add_neg,Real.exp_add]
    ring

def adj_rate_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : ℕ → Moves β Ω) (μ : β → ℝ),
    2 ≤ Fintype.card β → (∀ i, μ i ≠ 0) →
    (∀ T, pre Z (a T)) → (∀ T, follows Z (a T) (adjusted T) T) →
    ∃ i, (∀ j, benefit μ i ≤ benefit μ j) ∧ 1/difficulty μ < benefit μ i ∧
      achieves (errors Z (fun T => empirical Z (a T) T) μ) (benefit μ i/2)
theorem adj_rate : adj_rate_stmt := by
  intro β Ω _ _ _ Z a μ hk hp ha hf
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,hi⟩ := exists_min_image univ (benefit μ) univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ (coeff μ) univ_nonempty
  have he (k) := hi k (mem_univ k)
  refine ⟨i,he,(benefit_strict μ hp hk i).2.2,?_⟩
  apply polynomial_rate _ (2*Fintype.card β*Real.exp (coeff μ j*Fintype.card β))
    0 _ (Fintype.card β+Fintype.card β) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with T ht
  rw [zero_mul,zero_sub]
  exact adj_bound Z (a T) μ T _ _ hk hp (ha T) (hf T) ht (fun k => hj k (mem_univ k)) he

def strict_gain_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω), 2 ≤ Fintype.card β →
    ∃ A : ℕ → Policy β Ω, consistent Z A ∧ ∀ μ, (∀ j, μ j ≠ 0) →
      faster (errors Z A μ) (1/difficulty μ/2)
theorem strict_gain : strict_gain_stmt := by
  intro β Ω _ _ _ Z hk
  have hs (T : ℕ) := sample Z _ (@adj_meas β Ω _ _ _ Z T) T
  choose a ha hf using hs
  let A (T : ℕ) := empirical Z (a T) T
  have hw (μ : β → ℝ) (hp : ∀ j, μ j ≠ 0) :
      faster (errors Z A μ) (1/difficulty μ/2) := by
    obtain ⟨i,_,hi,he⟩ := adj_rate Z a μ hk hp ha hf
    obtain ⟨r,hr,hr'⟩ := exists_between (show 1/difficulty μ/2 < benefit μ i/2 by linarith)
    exact ⟨r,hr,he r hr'⟩
  refine ⟨A,⟨fun T => empirical_legal Z (a T) (ha T) T,?_⟩,hw⟩
  intro μ hp
  obtain ⟨r,hr,he⟩ := hw μ hp
  have hd : 0 ≤ difficulty μ := sum_nonneg fun _ _ => by positivity
  have hh : 0 ≤ 1/difficulty μ/2 := by positivity
  exact squeeze_zero' (Eventually.of_forall (fun T => risk_nonnegative Z (A T) T μ))
    he (exp_decay r (hh.trans_lt hr))

def no_margin_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (A : ℕ → Policy β Ω),
    2 ≤ Fintype.card β → consistent Z A → ∀ ρ : ℝ, 1 < ρ →
    ∃ μ : β → ℝ, (∀ i, μ i ≠ 0) ∧ ¬achieves (errors Z A μ) (ρ/difficulty μ/2)
theorem no_margin : no_margin_stmt := by
  intro β Ω _ _ _ Z A hk ha ρ hr
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := (inferInstance : Nonempty β)
  let n := (univ.erase i).card
  have hn : 0 < n := by
    unfold n
    rw [card_erase_of_mem (mem_univ i),card_univ]
    omega
  let s := 2*(n:ℝ)/(ρ-1)
  have hd : 0 < ρ-1 := by linarith
  have hs : 0 < s := by unfold s; positivity
  let μ : β → ℝ := Function.update (fun _ => Real.sqrt s) i 1
  have hi : μ i=1 := by simp [μ]
  have hp (j) : μ j ≠ 0 := by
    by_cases h : j=i
    · simp [h,hi]
    · simpa [μ,h] using (Real.sqrt_pos.2 hs).ne'
  have he : difficulty μ=1+(n:ℝ)*(1/s) := by
    rw [difficulty,← add_sum_erase _ _ (mem_univ i),hi,one_pow,div_one]
    congr 1
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro j hj
    simp [μ,(mem_erase.mp hj).1,Real.sq_sqrt hs.le]
  have h₁ : 1 < ρ/difficulty μ := by
    rw [he,lt_div_iff₀ (by positivity),one_mul]
    unfold s
    field_simp
    linarith
  refine ⟨μ,hp,?_⟩
  intro hf
  have hl := point_ceiling Z A μ ha hp i
  rw [hi,one_pow] at hl
  obtain ⟨r,hr',hr''⟩ := exists_between (show 1/2 < ρ/difficulty μ/2 by linarith)
  exact hl ⟨r,hr',hf r hr''⟩

/-!
Finite lattice Bayes calculation. The likelihood odds parameter q
is exp(2 b h). At zero both radial moves have the same destination.
In the unequal-magnitude comparison it suffices to compare heights
differing by two. No monotone coupling of entire sample paths is used.
-/

def certainty (q : ℝ) (n : ℕ) := q^n/(1+q^n)
def upChance (q : ℝ) (n : ℕ) := (1+q^(n+1))/((1+q)*(1+q^n))
def lower (n : ℕ) : ℕ := if n=0 then 1 else n-1

def mix (p x y : ℝ) := p*x+(1-p)*y

def odds_mono_stmt : Prop := ∀ x y : ℝ, 1 ≤ x → x ≤ y →
    1/2 ≤ x/(1+x) ∧ x/(1+x) ≤ y/(1+y) ∧ y/(1+y) ≤ 1
theorem odds_mono : odds_mono_stmt := by
  intro x y hx hy
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

def certainty_order_stmt : Prop := ∀ q r : ℝ, 1 ≤ q → q ≤ r → ∀ m n : ℕ, m ≤ n →
    1/2 ≤ certainty q m ∧ certainty q m ≤ certainty r n ∧ certainty r n ≤ 1
theorem certainty_order : certainty_order_stmt := by
  intro q r hq hr m n h
  apply odds_mono
  · exact one_le_pow₀ hq
  · exact (pow_le_pow_left₀ (by linarith) hr m).trans
      (pow_le_pow_right₀ (hq.trans hr) h)

def odds_mixture_stmt : Prop := ∀ q : ℝ, 1 ≤ q → ∀ n,
    upChance q n = mix (certainty q n) (certainty q 1) (1-certainty q 1)
theorem odds_mixture : odds_mixture_stmt := by
  intro q hq n
  have h : 0 < q := by linarith
  unfold upChance mix certainty
  rw [pow_succ,pow_one]
  field_simp
  ring

def chance_order_stmt : Prop := ∀ q r : ℝ, 1 ≤ q → q ≤ r → ∀ m n : ℕ, m ≤ n →
    0 ≤ upChance q m ∧ upChance q m ≤ upChance r n ∧ upChance r n ≤ 1
theorem chance_order : chance_order_stmt := by
  intro q r hq hr m n h
  have hq' : 0 < q := by linarith
  have hr' : 0 < r := by linarith
  refine ⟨by unfold upChance; positivity,?_,?_⟩
  · obtain ⟨ha,hb,_⟩ := certainty_order q r hq hr m n h
    obtain ⟨_,hc,_⟩ := certainty_order q r hq hr 1 1 le_rfl
    have hd := (certainty_order r r (hq.trans hr) le_rfl 1 1 le_rfl).1
    rw [odds_mixture _ hq,odds_mixture _ (hq.trans hr)]
    unfold mix
    nlinarith
  · unfold upChance
    rw [div_le_iff₀ (by positivity),pow_succ]
    nlinarith [pow_nonneg hr'.le n]

def mix_mono_stmt : Prop := ∀ p x y X Y : ℝ, 0 ≤ p → p ≤ 1 →
    x ≤ X → y ≤ Y → mix p x y ≤ mix p X Y
theorem mix_mono : mix_mono_stmt := by
  intro p x y X Y hp hp' hx hy
  exact add_le_add (mul_le_mul_of_nonneg_left hx hp)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'))

def certainty_step_stmt : Prop := ∀ q : ℝ, 1 ≤ q → ∀ n : ℕ, 0 < n →
    mix (upChance q n) (certainty q (n+1)) (certainty q (lower n)) = certainty q n
theorem certainty_step : certainty_step_stmt := by
  intro q hq n hn
  have h : 0 < q := by linarith
  cases n with
  | zero => omega
  | succ n =>
    simp only [mix,upChance,certainty,lower,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    simp only [pow_succ]
    field_simp
    ring

abbrev Grid (β : Type) := β → ℕ

def rise {β : Type} [DecidableEq β] (x : Grid β) (i : β) :=
  Function.update x i (x i+1)

def fall {β : Type} [DecidableEq β] (x : Grid β) (i : β) :=
  Function.update x i (lower (x i))

def step {β : Type} [DecidableEq β] (q : ℝ) (f : Grid β → ℝ) (x : Grid β) (i : β) :=
  mix (upChance q (x i)) (f (rise x i)) (f (fall x i))

def payoff {β : Type} [Fintype β] (q : β → ℝ) (x : Grid β) :=
  ∏ i, certainty (q i) (x i)

def value {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ) : ℕ → Grid β → ℝ
  | 0, x => payoff (fun _ => q) x
  | n+1, x => univ.sup' univ_nonempty (step q (value q n) x)

def step_le_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ) (n : ℕ) (x : Grid β) (i : β),
    step q (value q n) x i ≤ value q (n+1) x
theorem step_le : step_le_stmt := by
  intro β _ _ _ q n x i
  rw [value]
  exact le_sup' _ (mem_univ i)

def move_mono_stmt : Prop := ∀ {β : Type} [DecidableEq β]
    (q : ℝ) (f g : Grid β → ℝ) (x : Grid β) (i : β),
    1 ≤ q → f (rise x i) ≤ g (rise x i) → f (fall x i) ≤ g (fall x i) →
    step q f x i ≤ step q g x i
theorem move_mono : move_mono_stmt := by
  intro β _ q f g x i hq hr hf
  have h := chance_order q q hq le_rfl (x i) (x i) le_rfl
  exact mix_mono _ _ _ _ _ h.1 h.2.2 hr hf

def kernels_commute_stmt : Prop := ∀ {β : Type} [DecidableEq β]
    (q : ℝ) (f : Grid β → ℝ) (x : Grid β) (i j : β), i ≠ j →
    step q (fun y => step q f y j) x i =
      step q (fun y => step q f y i) x j
theorem kernels_commute : kernels_commute_stmt := by
  intro β _ q f x i j h
  have hu (a b : ℕ) :
      Function.update (Function.update x i a) j b =
      Function.update (Function.update x j b) i a := by
    funext k
    by_cases hi : k=i
    · subst k; simp [h]
    by_cases hj : k=j
    · subst k; simp [h.symm]
    · simp [hi,hj]
  simp only [step,mix,rise,fall,Function.update_of_ne h,Function.update_of_ne h.symm,hu]
  ring

def kernel_rename_stmt : Prop := ∀ {β : Type} [DecidableEq β]
    (q : ℝ) (f : Grid β → ℝ) (e : Equiv.Perm β),
    (∀ x, f (x ∘ e) = f x) →
    ∀ (x : Grid β) i, step q f (x ∘ e) i=step q f x (e i)
theorem kernel_rename : kernel_rename_stmt := by
  intro β _ q f e h x i
  have he (a : ℕ) : Function.update (x ∘ e) i a =
      Function.update x (e i) a ∘ e := by
    funext k
    by_cases b : k=i
    · subst k; simp
    · simp [b,show e k ≠ e i from fun hh => b (e.injective hh)]
  simp only [step,rise,fall,he,h,Function.comp_apply]

def value_rename_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ) (e : Equiv.Perm β) (n : ℕ) (x : Grid β), value q n (x ∘ e)=value q n x
theorem value_rename : value_rename_stmt := by
  intro β _ _ _ q e n
  induction n with
  | zero =>
    intro x
    rw [value,value]
    exact Equiv.prod_comp e (fun i => certainty q (x i))
  | succ n ih =>
    intro x
    apply le_antisymm
    · rw [value]
      apply sup'_le
      intro i _
      rw [kernel_rename q _ e ih x i]
      exact step_le q n x _
    · rw [value]
      apply sup'_le
      intro i _
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [← kernel_rename q _ e ih x j]
      exact step_le q n (x ∘ e) _

def tied_steps_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ) (n : ℕ) (x : Grid β) (i j : β), x i=x j →
    step q (value q n) x i=step q (value q n) x j
theorem tied_steps : tied_steps_stmt := by
  intro β _ _ _ q n x i j h
  have he : x ∘ Equiv.swap i j=x := by
    funext k
    by_cases b : k=i
    · simp [b,h]
    by_cases c : k=j
    · simp [c,h]
    simp [Equiv.swap_apply_of_ne_of_ne b c]
  have hx := kernel_rename q _ (Equiv.swap i j) (value_rename q _ n) x i
  rw [he,Equiv.swap_apply_left] at hx
  exact hx

def one_move_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ) (x : Grid β) (i : β), 1 ≤ q →
    value q 0 x ≤ step q (value q 0) x i ∧
      (0 < x i → step q (value q 0) x i=value q 0 x)
theorem one_move : one_move_stmt := by
  intro β _ _ _ q x i hq
  let P := ∏ j ∈ univ.erase i, certainty q (x j)
  have hP : 0 ≤ P := prod_nonneg (fun j _ => by
    have h := (certainty_order q q hq le_rfl (x j) (x j) le_rfl).1
    linarith)
  have he (k) : value q 0 (Function.update x i k) = certainty q k * P := by
    rw [value,payoff,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hx : value q 0 x = certainty q (x i) * P := by simpa using he (x i)
  have hs : step q (value q 0) x i =
      mix (upChance q (x i)) (certainty q (x i+1)) (certainty q (lower (x i))) * P := by
    rw [step,rise,fall,he,he]
    unfold mix
    ring
  rw [hs,hx]
  rcases (x i).eq_zero_or_pos with hi|hi
  · rw [hi]
    have hn := (certainty_order q q hq le_rfl 0 1 (by omega)).2.1
    have hm (p a : ℝ) : mix p a a=a := by unfold mix; ring
    simp only [lower,if_true,zero_add,hm]
    exact ⟨mul_le_mul_of_nonneg_right hn hP,by omega⟩
  · rw [certainty_step q hq _ hi]
    exact ⟨le_rfl,fun _ => rfl⟩

def bottomLabel {β : Type} (x : Grid β) (j : β) := ∀ i, x j ≤ x i

def remains_low_stmt : Prop := ∀ {β : Type} [DecidableEq β]
    (x : Grid β) (i j : β), bottomLabel x j → x j < x i →
    bottomLabel (rise x i) j ∧ bottomLabel (fall x i) j
theorem remains_low : remains_low_stmt := by
  intro β _ x i j h hi
  have hb : j ≠ i := fun b => hi.ne (congrArg x b)
  constructor <;> intro k <;> by_cases hk : k=i
  · subst k; simp [rise,hb]; omega
  · simpa [rise,hb,hk] using h k
  · subst k; simp [fall,hb,lower]; split <;> omega
  · simpa [fall,hb,hk] using h k

def greedy_exact_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ), 1 ≤ q → ∀ (n : ℕ) (x : Grid β) (j : β), bottomLabel x j →
    value q (n+1) x=step q (value q n) x j
theorem greedy_exact : greedy_exact_stmt := by
  intro β _ _ _ q hq n
  induction n with
  | zero =>
    intro x j hj
    apply le_antisymm _ (step_le _ _ _ _)
    rw [value]
    apply sup'_le
    intro i _
    rcases (hj i).eq_or_lt with h|h
    · exact (tied_steps q 0 x i j h.symm).le
    · rw [(one_move q x i hq).2 (by omega)]
      exact (one_move q x j hq).1
  | succ n ih =>
    intro x j hj
    apply le_antisymm _ (step_le _ _ _ _)
    rw [value]
    apply sup'_le
    intro i _
    rcases (hj i).eq_or_lt with h|h
    · exact (tied_steps q _ x i j h.symm).le
    have hij : i ≠ j := fun b => h.ne (congrArg x b.symm)
    obtain ⟨hr,hf⟩ := remains_low x i j hj h
    calc
      _ ≤ step q (fun y => step q (value q n) y j) x i :=
        move_mono _ _ _ _ _ hq (ih _ j hr).le (ih _ j hf).le
      _ = step q (fun y => step q (value q n) y i) x j := kernels_commute q (value q n) x i j hij
      _ ≤ _ := move_mono _ _ _ _ _ hq (step_le _ _ _ i) (step_le _ _ _ i)

def twoStep {β : Type} (x y : Grid β) := ∀ j, y j=x j ∨ y j=x j+2

def grid_order_stmt : Prop := ∀ {β : Type} [DecidableEq β] (x y : Grid β) (i : β),
    twoStep x y → twoStep (rise x i) (rise y i) ∧
      twoStep (fall x i) (fall y i) ∧ twoStep (fall y i) (rise y i)
theorem grid_order : grid_order_stmt := by
  intro β _ x y i h
  have hh := h i
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases b : j=i
    · subst j; simp [rise]; omega
    · simpa [rise,b] using h j
  · intro j
    by_cases b : j=i
    · subst j; simp [fall,lower]; split_ifs <;> omega
    · simpa [fall,b] using h j
  · intro j
    by_cases b : j=i
    · subst j; simp [rise,fall,lower]; split <;> omega
    · simp [rise,fall,b]

def value_order_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ), 1 ≤ q → ∀ (n : ℕ) (x y : Grid β), twoStep x y → value q n x ≤ value q n y
theorem value_order : value_order_stmt := by
  intro β _ _ _ q hq n
  induction n with
  | zero =>
    intro x y h
    rw [value,value,payoff,payoff]
    apply Finset.prod_le_prod
    · intro i _
      exact (by norm_num : (0:ℝ) ≤ 1/2).trans (certainty_order q q hq le_rfl
        (x i) (x i) le_rfl).1
    · intro i _
      exact (certainty_order q q hq le_rfl (x i) (y i) (by have := h i; omega)).2.1
  | succ n ih =>
    intro x y h
    rw [value]
    apply sup'_le
    intro i _
    obtain ⟨hr,hf,hb⟩ := grid_order x y i h
    obtain ⟨h₁,h₂,h₃⟩ := chance_order q q hq le_rfl (x i) (y i) (by have := h i; omega)
    apply le_trans _ (step_le q n y i)
    apply (mix_mono _ _ _ _ _ h₁ (h₂.trans h₃) (ih _ _ hr) (ih _ _ hf)).trans
    unfold step mix
    nlinarith [ih _ _ hb]

def radialValue {β : Type} [Fintype β] [DecidableEq β]
    (r : β → ℝ) (pick : ℕ → Grid β → β) : ℕ → Grid β → ℝ
  | 0, x => payoff r x
  | n+1, x => step (r (pick n x)) (radialValue r pick n) x (pick n x)

def picker_exists_stmt : Prop := ∀ (β : Type) [Fintype β] [Nonempty β],
    ∃ pick : ℕ → Grid β → β, ∀ n x, bottomLabel x (pick n x)
theorem picker_exists : picker_exists_stmt := by
  intro β _ _
  have he (x : Grid β) : ∃ i, bottomLabel x i := by
    obtain ⟨i,_,hi⟩ := exists_min_image univ x univ_nonempty
    exact ⟨i,fun j => hi j (mem_univ _)⟩
  choose g hg using he
  exact ⟨fun _ => g,fun _ => hg⟩

def greedy_attains_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ) (pick : ℕ → Grid β → β), 1 ≤ q → (∀ n x, bottomLabel x (pick n x)) →
    ∀ n x, radialValue (fun _ => q) pick n x=value q n x
theorem greedy_attains : greedy_attains_stmt := by
  intro β _ _ _ q pick hq hp n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    have he := funext ih
    rw [radialValue,he,greedy_exact q hq n x (pick n x) (hp _ _)]

def unequal_advantage_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (q : ℝ) (r : β → ℝ) (pick : ℕ → Grid β → β), 1 ≤ q →
    (∀ i, q ≤ r i) → (∀ n x, bottomLabel x (pick n x)) →
    ∀ n x, value q n x ≤ radialValue r pick n x
theorem unequal_advantage : unequal_advantage_stmt := by
  intro β _ _ _ q r pick hq hr hp n
  induction n with
  | zero =>
    intro x
    rw [value,radialValue,payoff,payoff]
    exact Finset.prod_le_prod (fun i _ => (by norm_num : (0:ℝ) ≤ 1/2).trans
      (certainty_order q (r i) hq (hr i) (x i) (x i) le_rfl).1)
      (fun i _ => (certainty_order q (r i) hq (hr i) (x i) (x i) le_rfl).2.1)
  | succ n ih =>
    intro x
    let i := pick n x
    rw [radialValue,greedy_exact q hq n x i (hp _ _)]
    apply le_trans _ (move_mono (r i) (value q n) (radialValue r pick n)
      x i (hq.trans (hr i)) (ih _) (ih _))
    have hh := (chance_order q (r i) hq (hr i) (x i) (x i) le_rfl).2.1
    have hd := (grid_order x x i (fun _ => Or.inl rfl)).2.2
    have hb := value_order q hq n _ _ hd
    unfold step mix
    nlinarith

/-!
The cutoff for the absolute-sum certificate. At r=1/H, the squared
decreases of the other drifts sum to at most a quarter of the squared
residual drift of the witness. Exactly sixteen other arms are allowed.
-/

def residual {β : Type} (μ : β → ℝ) (r : ℝ) (i : β) :=
  if μ i < 0 then -Real.sqrt ((μ i)^2-r) else Real.sqrt ((μ i)^2-r)

def residual_facts_stmt : Prop := ∀ {β : Type} (μ : β → ℝ) (r : ℝ) (i : β),
    0 < r → r ≤ (μ i)^2 →
    |residual μ r i| ≤ |μ i| ∧ (residual μ r i)^2=(μ i)^2-r ∧
    4*(residual μ r i)^2 ≤ (μ i+residual μ r i)^2
theorem residual_facts : residual_facts_stmt := by
  intro β μ r i hr hi
  let v := residual μ r i
  have hsq : v^2=(μ i)^2-r := by
    unfold v residual
    split <;> simp [Real.sq_sqrt (sub_nonneg.mpr hi)]
  have hle : |v| ≤ |μ i| := by
    nlinarith [sq_abs v,sq_abs (μ i),abs_nonneg (μ i)]
  have ha : v^2 ≤ μ i*v := by
    have hx : |v| * |v| ≤ |μ i| * |v| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    have hm : 0 ≤ μ i*v := by
      unfold v residual
      split
      next h => exact mul_nonneg_of_nonpos_of_nonpos h.le (neg_nonpos.mpr (Real.sqrt_nonneg _))
      next h => exact mul_nonneg (le_of_not_gt h) (Real.sqrt_nonneg _)
    rw [← abs_mul,← abs_mul,abs_of_nonneg hm,abs_of_nonneg (mul_self_nonneg v)] at hx
    linarith
  refine ⟨hle,hsq,?_⟩
  change 4*v^2 ≤ (μ i+v)^2
  nlinarith

def pair_share_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ : β → ℝ) (r : ℝ) (i j : β), 0 < r →
    r*difficulty μ=1 → j ≠ i →
    r*(1/(μ i)^2+1/(μ j)^2) ≤ 1
theorem pair_share : pair_share_stmt := by
  intro β _ _ μ r i j hr he h
  have hl : 1/(μ j)^2 ≤ otherTime μ i :=
    single_le_sum (f := fun k => 1/(μ k)^2) (fun _ _ => by positivity)
      (mem_erase.mpr ⟨h,mem_univ _⟩)
  have hm : 1/(μ i)^2+1/(μ j)^2 ≤ difficulty μ := by
    rw [difficulty,← add_sum_erase _ _ (mem_univ i)]
    exact add_le_add le_rfl hl
  exact (mul_le_mul_of_nonneg_left hm hr.le).trans_eq he

def drift_decrease_stmt : Prop := ∀ p q v r : ℝ,
    0 < r → p ≠ 0 → q ≠ 0 → r*(1/p^2+1/q^2) ≤ 1 →
    v^2=q^2-r → 4*v^2 ≤ (q+v)^2 →
    (q-v)^2 ≤ r*p^2/4*(1/q^2)
theorem drift_decrease : drift_decrease_stmt := by
  intro p q v r hr hp hq he hv hb
  have hi : r*q^2 ≤ v^2*p^2 := by
    rw [show r*(1/p^2+1/q^2)= r*(q^2+p^2)/(p^2*q^2) by field_simp,
      div_le_iff₀ (mul_pos (sq_pos_of_ne_zero hp) (sq_pos_of_ne_zero hq))] at he
    rw [hv]
    linarith
  have hx : (q-v)^2*(q+v)^2=r^2 := by
    rw [← mul_pow,show (q-v)*(q+v)=r by linarith]
  have hy := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)).trans
      (by linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg p)] :
        4*(v^2*p^2) ≤ (q+v)^2*p^2)) (sq_nonneg (q-v))
  have heq : (q-v)^2*(4*(r*q^2)) ≤ r^2*p^2 := by
    rw [← hx]
    exact hy.trans_eq (by ring)
  rw [show r*p^2/4*(1/q^2)=(r*p^2)/(4*q^2) by ring,le_div_iff₀
    (mul_pos (by norm_num : (0:ℝ) < 4) (sq_pos_of_ne_zero hq))]
  apply le_of_mul_le_mul_left _ hr
  linarith

def payment_sq_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ : β → ℝ) (r : ℝ) (i : β), (∀ k, μ k ≠ 0) → 0 < r →
    r*difficulty μ=1 → (∀ k, r ≤ (μ k)^2) →
    (∑ j ∈ univ.erase i, |μ j-residual μ r j|^2) ≤ (residual μ r i)^2/4
theorem payment_sq : payment_sq_stmt := by
  intro β _ _ μ r i hm hr he h
  calc
    _ ≤ ∑ j ∈ univ.erase i, r*(μ i)^2/4*(1/(μ j)^2) := by
      apply sum_le_sum
      intro j hj
      rw [sq_abs]
      have ht := residual_facts μ r j hr (h j)
      exact drift_decrease _ _ _ _ hr (hm i) (hm j)
        (pair_share μ r i j hr he (mem_erase.mp hj).1) ht.2.1 ht.2.2
    _ = _ := by
      rw [← mul_sum,(residual_facts μ r i hr (h i)).2.1]
      rw [difficulty,← add_sum_erase _ _ (mem_univ i)] at he
      have h₀ := hm i
      field_simp at he
      linarith

def H_law_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β]
    (μ : β → ℝ), (∀ k, μ k ≠ 0) →
    0 < 1/difficulty μ ∧ 1/difficulty μ*difficulty μ=1 ∧
    ∀ k, 1/difficulty μ ≤ (μ k)^2
theorem H_law : H_law_stmt := by
  intro β _ _ μ hp
  have hd : 0 < difficulty μ :=
    sum_pos (fun i _ => one_div_pos.mpr (sq_pos_of_ne_zero (hp i))) univ_nonempty
  refine ⟨one_div_pos.mpr hd,div_mul_cancel₀ _ hd.ne',?_⟩
  intro k
  have hg : 1/(μ k)^2 ≤ difficulty μ :=
    single_le_sum (f := fun j => 1/(μ j)^2) (fun _ _ => by positivity) (mem_univ _)
  rw [div_le_iff₀ (sq_pos_of_ne_zero (hp k))] at hg
  rw [div_le_iff₀ hd,mul_comm]
  exact hg

def up_to_seventeen_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (μ : β → ℝ), (∀ k, μ k ≠ 0) → Fintype.card β ≤ 17 →
    admissible μ (residual μ (1/difficulty μ)) (1/difficulty μ)
theorem up_to_seventeen : up_to_seventeen_stmt := by
  intro β _ _ _ μ hp hk
  obtain ⟨hr,he,h⟩ := H_law μ hp
  let r := 1/difficulty μ
  have hm (i) := residual_facts μ r i hr (h i)
  refine ⟨fun i => (hm i).1,?_,?_⟩
  · intro i
    rw [(hm i).2.1]
    exact le_of_eq (by unfold r; ring)
  intro i
  let F := univ.erase i
  let D (j) := |μ j-residual μ r j|
  have hy : (F.card:ℝ) ≤ 16 := by
    have hb : F.card ≤ 16 := by
      unfold F
      rw [card_erase_of_mem (mem_univ i),card_univ]
      omega
    exact_mod_cast hb
  have h₁ : (∑ j ∈ F, D j)^2 ≤ (F.card:ℝ)*(∑ j ∈ F, (D j)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) D
  have h₂ := payment_sq μ r i hp hr he h
  have h₃ : (∑ j ∈ F, D j)^2 ≤ 16*((residual μ r i)^2/4) :=
    h₁.trans (mul_le_mul hy h₂ (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))
  change (∑ j ∈ F, D j) ≤ 2*|residual μ r i|
  nlinarith [sq_abs (residual μ r i), abs_nonneg (residual μ r i)]

def static_balance_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ : β → ℝ),
    Fintype.card β ≤ 17 → (∀ k, μ k ≠ 0) → pre Z a → (∀ T, follows Z a balance T) →
    achieves (errors Z (empirical Z a) μ) (1/difficulty μ/2)
theorem static_balance : static_balance_stmt := by
  intro β Ω _ _ _ _ Z a μ hk hμ ha hf
  exact balance_rate Z (fun _ => a) μ _ _ hμ (up_to_seventeen μ hμ hk) (fun _ => ha) hf

def hard_magnitudes {β : Type} [Fintype β] [DecidableEq β] (i j : β) :=
  if j=i then Real.sqrt (26/25) else Real.sqrt (26*((univ.erase i).card:ℝ))

def hard_difficulty_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (i : β), 18 ≤ Fintype.card β →
    (∀ j, 0 < hard_magnitudes i j) ∧ difficulty (hard_magnitudes i)=1
theorem hard_difficulty : hard_difficulty_stmt := by
  intro β _ _ i hk
  let n := (univ.erase i).card
  have hn : 0 < n := by
    unfold n
    rw [card_erase_of_mem (mem_univ i),card_univ]
    omega
  constructor
  · intro j
    change 0 < if j=i then Real.sqrt (26/25) else Real.sqrt (26*(n:ℝ))
    split <;> positivity
  · rw [difficulty,← add_sum_erase _ _ (mem_univ i)]
    have he : (∑ j ∈ univ.erase i, 1/(hard_magnitudes i j)^2) =
        ∑ _j ∈ univ.erase i, 1/(26*(n:ℝ)) := by
      apply sum_congr rfl
      intro j hj
      rw [hard_magnitudes,if_neg (mem_erase.mp hj).1,Real.sq_sqrt (by positivity)]
    rw [he,sum_const,nsmul_eq_mul,hard_magnitudes,if_pos rfl,Real.sq_sqrt (by norm_num)]
    change 1/(26/25)+(n:ℝ)*(1/(26*n))=1
    field_simp
    ring

def over_seventeen_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (i : β),
    18 ≤ Fintype.card β → ∀ w, ¬admissible (hard_magnitudes i) w 1
theorem over_seventeen : over_seventeen_stmt := by
  intro β _ _ i hk w h
  let n := (univ.erase i).card
  let D := Real.sqrt (26*(n:ℝ))
  have hn : 17 ≤ n := by
    unfold n
    rw [card_erase_of_mem (mem_univ i),card_univ]
    omega
  have hn' : (17:ℝ) ≤ n := by exact_mod_cast hn
  have hD : D^2=26*n := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ D := Real.sqrt_nonneg _
  have hi := h.2.1 i
  rw [hard_magnitudes,if_pos rfl,Real.sq_sqrt (by norm_num)] at hi
  have hw : |w i| ≤ 1/5 := by nlinarith [sq_abs (w i)]
  have hj (j : β) (hji : j ∈ univ.erase i) :
      1 ≤ (2*D)*|hard_magnitudes i j-w j| := by
    have hμ : hard_magnitudes i j = D := if_neg (mem_erase.mp hji).1
    have hb := h.2.1 j
    rw [hμ] at hb ⊢
    have hl := h.1 j
    rw [hμ,abs_of_nonneg hp] at hl
    have hle := (abs_le.mp hl).2
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith [sq_nonneg (D-w j)]
  have hs := sum_le_sum hj
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_left (h.2.2 i) (by positivity : 0 ≤ 2*D))
  change (n:ℝ) ≤ _ at hu
  have hf : (n:ℝ) ≤ (2*D)*(2*(1/5)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hf 2,
    mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n)]

def exact_certificate_range_stmt : Prop := ∀ (β : Type) [Fintype β] [Nonempty β]
    [DecidableEq β], (∀ μ : β → ℝ, (∀ k, μ k ≠ 0) →
      ∃ w, admissible μ w (1/difficulty μ)) ↔ Fintype.card β ≤ 17
theorem exact_certificate_range : exact_certificate_range_stmt := by
  intro β _ _ _
  constructor
  · intro h
    by_contra! hk
    obtain ⟨i⟩ := (inferInstance : Nonempty β)
    obtain ⟨hp,he⟩ := hard_difficulty i hk
    obtain ⟨w,hw⟩ := h (hard_magnitudes i) (fun j => (hp j).ne')
    rw [he,div_one] at hw
    exact over_seventeen i hk w hw
  · intro hk μ hμ
    exact ⟨_,up_to_seventeen μ hμ hk⟩

/-!
Containment of the lattice record in the paths bought at integer costs.
Heights are expressed in units of the lattice spacing. H is a running
maximum along a complete tape, τ is cumulative duration on each tape.
A first-exit segment can raise its running maximum no higher than one
unit above its starting absolute height, unless a higher maximum had
already occurred.
-/

structure Segments (β : Type) where
  H : β → ℝ → ℝ
  τ : ℕ → β → ℝ
  y : ℕ → Grid β
  pick : ℕ → β

def bracket {β : Type} (P : Segments β) (N : β → ℝ) (i : β) (m : ℕ) :=
  (m:ℝ) < P.H i (N i) ∧ P.H i (N i) < (m:ℝ)+1 ∧
    ∀ j, j ≠ i → P.H j (N j-1) < (m:ℝ) ∧ (m:ℝ)+1 < P.H j (N j)

def travel {β : Type} (P : Segments β) (n : ℕ) :=
  (∀ j, Monotone (P.H j)) ∧
  (∀ j, P.τ 0 j=0 ∧ P.H j 0=0) ∧
  (∀ t, t < n →
    bottomLabel (P.y t) (P.pick t) ∧
    (∀ j, (P.y t j:ℝ) ≤ P.H j (P.τ t j)) ∧
    (∀ j, P.τ t j ≤ P.τ (t+1) j) ∧
    (∀ j, P.pick t ≠ j → P.τ (t+1) j=P.τ t j) ∧
    P.H (P.pick t) (P.τ (t+1) (P.pick t)) ≤
      max (P.H (P.pick t) (P.τ t (P.pick t))) ((P.y t (P.pick t):ℝ)+1))

def combinedTime {β : Type} [Fintype β] (N : β → ℝ) := ∑ j, N j

def paid {β : Type} (P : Segments β) (N : β → ℝ) (i : β) (t : ℕ) :=
  ∀ j, j ≠ i → N j-1 ≤ P.τ t j

def duration_budget_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (P : Segments β) (N : β → ℝ) (i : β) (t : ℕ),
    combinedTime (P.τ t) ≤ combinedTime N - Fintype.card β + 1 →
    paid P N i t → P.τ t i ≤ N i
theorem duration_budget : duration_budget_stmt := by
  intro β _ _ P N i t h hp
  have hs : ∑ j ∈ univ.erase i, (N j-1) ≤ ∑ j ∈ univ.erase i, P.τ t j :=
    sum_le_sum fun j hj => hp j (mem_erase.mp hj).1
  have hk : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,
    Nat.cast_sub hk,Nat.cast_one] at hs
  unfold combinedTime at h
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ N (mem_univ i)] at h
  linarith

def controlled {β : Type} (P : Segments β) (N : β → ℝ) (i : β) (m t : ℕ) :=
  P.τ t i ≤ N i ∧ (∀ j, P.H j (P.τ t j) ≤ (m:ℝ)+1) ∧
    (P.H i (P.τ t i) ≤ (m:ℝ) ∨ paid P N i t)

def control_step_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (P : Segments β) (N : β → ℝ) (i : β) (m n t : ℕ),
    travel P n → bracket P N i m → t < n → controlled P N i m t →
    combinedTime (P.τ (t+1)) ≤ combinedTime N - Fintype.card β + 1 →
    controlled P N i m (t+1)
theorem control_step : control_step_stmt := by
  intro β _ _ P N i m n t h hb ht hc he
  obtain ⟨hl,hu,hj⟩ := hb
  obtain ⟨hx,hmax,ho⟩ := hc
  obtain ⟨hp,hy,hm,hf,hh⟩ := h.2.2 t ht
  have hlow : P.y t (P.pick t) ≤ m := by
    have h₁ := (hy i).trans (h.1 i hx)
    have h₂ : (P.y t i:ℝ) < ((m+1:ℕ):ℝ) := by push_cast; linarith
    exact (hp i).trans (Nat.le_of_lt_succ (Nat.cast_lt.mp h₂))
  have hnew (j) : P.H j (P.τ (t+1) j) ≤ (m:ℝ)+1 := by
    by_cases b : P.pick t=j
    · subst j
      exact hh.trans (max_le (hmax _)
        (add_le_add_right (Nat.cast_le.mpr hlow) _))
    · rw [hf j b]
      exact hmax j
  have hr : P.H i (P.τ (t+1) i) ≤ (m:ℝ) ∨ paid P N i (t+1) := by
    rcases ho with h₀|h₀
    · by_cases b : P.pick t=i
      · rcases hlow.eq_or_lt with heq|hlt
        · right
          intro j hn
          have h₃ : (m:ℝ) ≤ P.H j (P.τ t j) :=
            (Nat.cast_le.mpr (heq.ge.trans (hp j))).trans (hy j)
          have h₄ := (hj j hn).1
          exact (le_of_not_gt (fun g => h₄.not_ge (h₃.trans (h.1 j g.le)))).trans (hm j)
        · left
          rw [← b] at h₀ ⊢
          have h₃ : ((P.y t (P.pick t)+1:ℕ):ℝ) ≤ m := Nat.cast_le.mpr hlt
          push_cast at h₃
          exact hh.trans (max_le h₀ h₃)
      · left
        rw [hf i b]
        exact h₀
    · exact Or.inr (fun j hn => (h₀ j hn).trans (hm j))
  refine ⟨?_,hnew,hr⟩
  rcases hr with hr|hr
  · exact le_of_not_gt fun g => hl.not_ge ((h.1 i g.le).trans hr)
  · exact duration_budget P N i (t+1) he hr

def path_coverage_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (P : Segments β) (N : β → ℝ) (i : β) (m n : ℕ),
    travel P n → bracket P N i m → (∀ j, 0 ≤ N j) →
    combinedTime (P.τ n) ≤ combinedTime N - Fintype.card β + 1 →
    ∀ t, t ≤ n → ∀ j, P.τ t j ≤ N j
theorem path_coverage : path_coverage_stmt := by
  intro β _ _ P N i m n h hb hn he
  have ht (t) (h₁ : t ≤ n) : combinedTime (P.τ t) ≤
      combinedTime N - Fintype.card β + 1 := by
    apply le_trans _ he
    apply sum_le_sum
    intro j _
    suffices ∀ k, t ≤ k → k ≤ n → P.τ t j ≤ P.τ k j from this n h₁ le_rfl
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ k _ ih =>
      intro hkn
      exact (ih (by omega)).trans ((h.2.2 k hkn).2.2.1 j)
  have hc (t) (h₁ : t ≤ n) : controlled P N i m t := by
    induction t with
    | zero =>
      have hz (j) : P.H j (P.τ 0 j) = 0 := by rw [(h.2.1 j).1,(h.2.1 j).2]
      refine ⟨(h.2.1 i).1.le.trans (hn i),fun j => ?_,Or.inl ?_⟩ <;> rw [hz] <;> positivity
    | succ t ih =>
      exact control_step P N i m n t h hb h₁ (ih (by omega)) (ht _ h₁)
  intro t h₁ j
  by_cases b : j=i
  · subst j
    exact (hc t h₁).1
  · exact le_of_not_gt fun g => (hb.2.2 j b).2.not_ge
      ((h.1 j g.le).trans ((hc t h₁).2.1 j))

/-! The scalar equation and the achieved instance-dependent rate
for minimum absolute sums. The matching reverse path uses a further
change of probability in the manuscript. -/

def margin {β : Type} [Fintype β] (μ : β → ℝ) (i : β) (r : ℝ) :=
  |μ i|+Real.sqrt ((μ i)^2-r) - ∑ j, (|μ j|-Real.sqrt ((μ j)^2-r))

def margin_form_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ : β → ℝ) (i : β) (r : ℝ), margin μ i r =
      2*Real.sqrt ((μ i)^2-r) - ∑ j ∈ univ.erase i, (|μ j|-Real.sqrt ((μ j)^2-r))
theorem margin_form : margin_form_stmt := by
  intro β _ _ μ i r
  rw [margin,← add_sum_erase _ _ (mem_univ i)]
  ring

def margin_order_stmt : Prop := ∀ {β : Type} [Fintype β] (μ : β → ℝ)
    (i : β) (s t : ℝ), s < t → t ≤ (μ i)^2 → margin μ i t < margin μ i s
theorem margin_order : margin_order_stmt := by
  intro β _ μ i s t hs ht
  have hx : Real.sqrt ((μ i)^2-t) < Real.sqrt ((μ i)^2-s) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr ht) (by linarith)
  have hy : ∑ j, (|μ j|-Real.sqrt ((μ j)^2-s)) ≤ ∑ j, (|μ j|-Real.sqrt ((μ j)^2-t)) := by
    apply sum_le_sum
    intro j _
    exact sub_le_sub le_rfl (Real.sqrt_le_sqrt (by linarith))
  unfold margin
  linarith

def margin_root_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ : β → ℝ) (i : β), 2 ≤ Fintype.card β → (∀ j, μ j ≠ 0) →
    ∃! r : ℝ, 0 < r ∧ r < (μ i)^2 ∧ margin μ i r=0
theorem margin_root : margin_root_stmt := by
  intro β _ _ μ i hk hp
  have hd := sq_pos_of_ne_zero (hp i)
  have he : 0 < margin μ i 0 := by
    simp only [margin,sub_zero,Real.sqrt_sq_eq_abs,sub_self,sum_const_zero]
    linarith [abs_pos.mpr (hp i)]
  have hl : margin μ i ((μ i)^2) < 0 := by
    rw [margin_form,sub_self,Real.sqrt_zero,mul_zero,zero_sub,neg_lt_zero]
    apply sum_pos
    · intro j _
      apply sub_pos.mpr
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_lt_sqrt_iff_of_pos (sq_pos_of_ne_zero (hp j))).2 (by linarith)
    · rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ]
      omega
  have hc : Continuous (margin μ i) := by unfold margin; fun_prop
  obtain ⟨r,⟨hr,hs⟩,heq⟩ := intermediate_value_Ioo' hd.le hc.continuousOn
    (show 0 ∈ Set.Ioo _ _ from ⟨hl,he⟩)
  refine ⟨r,⟨hr,hs,heq⟩,?_⟩
  rintro t ⟨_,ht,he'⟩
  rcases lt_trichotomy t r with h|h|h
  · linarith [margin_order μ i t r h hs.le]
  · exact h
  · linarith [margin_order μ i r t h ht.le]

def signed_magnitudes_stmt : Prop := ∀ {β : Type} (μ : β → ℝ)
    (i : β) (r : ℝ), 0 < r → r ≤ (μ i)^2 →
    |residual μ r i|=Real.sqrt ((μ i)^2-r) ∧
    |μ i-residual μ r i|=|μ i|-Real.sqrt ((μ i)^2-r)
theorem signed_magnitudes : signed_magnitudes_stmt := by
  intro β μ i r hr hi
  have h := (residual_facts μ r i hr hi).1
  have he := Real.sqrt_nonneg ((μ i)^2-r)
  rw [residual] at h ⊢
  split at h
  next hn =>
    rw [if_pos hn,abs_of_neg hn,abs_neg,abs_of_nonneg he]
    rw [abs_of_neg hn,abs_neg,abs_of_nonneg he] at h
    rw [abs_of_nonpos (by linarith : μ i- -Real.sqrt ((μ i)^2-r) ≤ 0)]
    exact ⟨rfl,by ring⟩
  next hn =>
    rw [if_neg hn,abs_of_nonneg (le_of_not_gt hn),abs_of_nonneg he]
    rw [abs_of_nonneg (le_of_not_gt hn),abs_of_nonneg he] at h
    exact ⟨rfl,abs_of_nonneg (by linarith)⟩

def root_admissible_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (μ : β → ℝ) (i : β) (r : ℝ), (∀ j, |μ i| ≤ |μ j|) → 0 < r →
    r ≤ (μ i)^2 → 0 ≤ margin μ i r → admissible μ (residual μ r) r
theorem root_admissible : root_admissible_stmt := by
  intro β _ _ μ i r hmin hr hi hm
  have he (j) : (μ i)^2 ≤ (μ j)^2 := by
    rw [← sq_abs,← sq_abs (μ j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmin j) 2
  have hh (j) := residual_facts μ r j hr (hi.trans (he j))
  have hs (j) := signed_magnitudes μ j r hr (hi.trans (he j))
  refine ⟨fun j => (hh j).1,?_,?_⟩
  · intro j
    rw [(hh j).2.1]
    linarith
  intro j
  have hm' : 0 ≤ margin μ j r := hm.trans
    (sub_le_sub (add_le_add (hmin j) (Real.sqrt_le_sqrt (sub_le_sub (he j) le_rfl))) le_rfl)
  rw [margin_form] at hm'
  simp_rw [fun k => (hs k).2,(hs j).1]
  exact sub_nonneg.mp hm'

def instance_rate_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (Z : Noise Ω) (a : Moves β Ω) (μ : β → ℝ) (i : β),
    2 ≤ Fintype.card β → (∀ j, μ j ≠ 0) → (∀ j, |μ i| ≤ |μ j|) →
    pre Z a → (∀ T, follows Z a balance T) →
    ∃ r : ℝ, 0 < r ∧ r < (μ i)^2 ∧ margin μ i r=0 ∧
      achieves (errors Z (empirical Z a) μ) (r/2)
theorem instance_rate : instance_rate_stmt := by
  intro β Ω _ _ _ Z a μ i hk hp hn ha hf
  haveI : Nonempty β := ⟨i⟩
  obtain ⟨r,⟨hr,hi,he⟩,_⟩ := margin_root μ i hk hp
  exact ⟨r,hr,hi,he,balance_rate Z (fun _ => a) μ _ r hp
    (root_admissible μ i r hn hr hi.le he.ge) (fun _ => ha) hf⟩

end

end AllSigns

-- Public statement comparisons and dependency reports.
example : AllSigns.gain_one_stmt := AllSigns.gain_one
#print axioms AllSigns.gain_one
example : AllSigns.predictable_factor_stmt := AllSigns.predictable_factor
#print axioms AllSigns.predictable_factor
example : AllSigns.choose_measurable_stmt := AllSigns.choose_measurable
#print axioms AllSigns.choose_measurable
example : AllSigns.seen_weight_stmt := AllSigns.seen_weight
#print axioms AllSigns.seen_weight
example : AllSigns.draw_step_stmt := AllSigns.draw_step
#print axioms AllSigns.draw_step
example : AllSigns.step_wt_stmt := AllSigns.step_wt
#print axioms AllSigns.step_wt
example : AllSigns.normalized_stmt := AllSigns.normalized
#print axioms AllSigns.normalized
example : AllSigns.prefix_mass_stmt := AllSigns.prefix_mass
#print axioms AllSigns.prefix_mass
example : AllSigns.same_prefix_stmt := AllSigns.same_prefix
#print axioms AllSigns.same_prefix
example : AllSigns.many_mass_stmt := AllSigns.many_mass
#print axioms AllSigns.many_mass
example : AllSigns.square_identity_stmt := AllSigns.square_identity
#print axioms AllSigns.square_identity
example : AllSigns.change_point_stmt := AllSigns.change_point
#print axioms AllSigns.change_point
example : AllSigns.transfer_stmt := AllSigns.transfer
#print axioms AllSigns.transfer
example : AllSigns.err_meas_stmt := AllSigns.err_meas
#print axioms AllSigns.err_meas
example : AllSigns.count_meas_stmt := AllSigns.count_meas
#print axioms AllSigns.count_meas
example : AllSigns.count_budget_stmt := AllSigns.count_budget
#print axioms AllSigns.count_budget
example : AllSigns.low_count_stmt := AllSigns.low_count
#print axioms AllSigns.low_count
example : AllSigns.flip_different_stmt := AllSigns.flip_different
#print axioms AllSigns.flip_different
example : AllSigns.range_price_stmt := AllSigns.range_price
#print axioms AllSigns.range_price
example : AllSigns.prefix_same_stmt := AllSigns.prefix_same
#print axioms AllSigns.prefix_same
example : AllSigns.segment_cost_stmt := AllSigns.segment_cost
#print axioms AllSigns.segment_cost
example : AllSigns.reversal_cost_stmt := AllSigns.reversal_cost
#print axioms AllSigns.reversal_cost
example : AllSigns.mass_add_cover_stmt := AllSigns.mass_add_cover
#print axioms AllSigns.mass_add_cover
example : AllSigns.switch_pair_stmt := AllSigns.switch_pair
#print axioms AllSigns.switch_pair
example : AllSigns.all_tests_stmt := AllSigns.all_tests
#print axioms AllSigns.all_tests
example : AllSigns.exp_decay_stmt := AllSigns.exp_decay
#print axioms AllSigns.exp_decay
example : AllSigns.vanish_stmt := AllSigns.vanish
#print axioms AllSigns.vanish
example : AllSigns.simultaneous_fast_stmt := AllSigns.simultaneous_fast
#print axioms AllSigns.simultaneous_fast
example : AllSigns.price_converse_stmt := AllSigns.price_converse
#print axioms AllSigns.price_converse
example : AllSigns.separated_stmt := AllSigns.separated
#print axioms AllSigns.separated
example : AllSigns.point_ceiling_stmt := AllSigns.point_ceiling
#print axioms AllSigns.point_ceiling
example : AllSigns.finite_min_stmt := AllSigns.finite_min
#print axioms AllSigns.finite_min
example : AllSigns.amount_meas_stmt := AllSigns.amount_meas
#print axioms AllSigns.amount_meas
example : AllSigns.empirical_legal_stmt := AllSigns.empirical_legal
#print axioms AllSigns.empirical_legal
example : AllSigns.past_rank_stmt := AllSigns.past_rank
#print axioms AllSigns.past_rank
example : AllSigns.sample_stmt := AllSigns.sample
#print axioms AllSigns.sample
example : AllSigns.favor_index_stmt := AllSigns.favor_index
#print axioms AllSigns.favor_index
example : AllSigns.count_next_stmt := AllSigns.count_next
#print axioms AllSigns.count_next
example : AllSigns.amount_next_stmt := AllSigns.amount_next
#print axioms AllSigns.amount_next
example : AllSigns.full_step_stmt := AllSigns.full_step
#print axioms AllSigns.full_step
example : AllSigns.pilot_step_stmt := AllSigns.pilot_step
#print axioms AllSigns.pilot_step
example : AllSigns.pilot_progress_stmt := AllSigns.pilot_progress
#print axioms AllSigns.pilot_progress
example : AllSigns.pilot_complete_stmt := AllSigns.pilot_complete
#print axioms AllSigns.pilot_complete
example : AllSigns.active_step_stmt := AllSigns.active_step
#print axioms AllSigns.active_step
example : AllSigns.uses_budget_stmt := AllSigns.uses_budget
#print axioms AllSigns.uses_budget
example : AllSigns.wrong_stmt := AllSigns.wrong
#print axioms AllSigns.wrong
example : AllSigns.finite_cover_stmt := AllSigns.finite_cover
#print axioms AllSigns.finite_cover
example : AllSigns.label_weight_stmt := AllSigns.label_weight
#print axioms AllSigns.label_weight
example : AllSigns.erase_label_stmt := AllSigns.erase_label
#print axioms AllSigns.erase_label
example : AllSigns.count_tail_stmt := AllSigns.count_tail
#print axioms AllSigns.count_tail
example : AllSigns.risk_nonnegative_stmt := AllSigns.risk_nonnegative
#print axioms AllSigns.risk_nonnegative
example : AllSigns.spike_log_stmt := AllSigns.spike_log
#print axioms AllSigns.spike_log
example : AllSigns.largest_jump_stmt := AllSigns.largest_jump
#print axioms AllSigns.largest_jump
example : AllSigns.spike_bound_stmt := AllSigns.spike_bound
#print axioms AllSigns.spike_bound
example : AllSigns.raw_bound_stmt := AllSigns.raw_bound
#print axioms AllSigns.raw_bound
example : AllSigns.last_active_stmt := AllSigns.last_active
#print axioms AllSigns.last_active
example : AllSigns.count_nonneg_stmt := AllSigns.count_nonneg
#print axioms AllSigns.count_nonneg
example : AllSigns.favorite_weight_stmt := AllSigns.favorite_weight
#print axioms AllSigns.favorite_weight
example : AllSigns.favorite_bound_stmt := AllSigns.favorite_bound
#print axioms AllSigns.favorite_bound
example : AllSigns.root_grows_stmt := AllSigns.root_grows
#print axioms AllSigns.root_grows
example : AllSigns.sublinear_root_stmt := AllSigns.sublinear_root
#print axioms AllSigns.sublinear_root
example : AllSigns.polynomial_rate_stmt := AllSigns.polynomial_rate
#print axioms AllSigns.polynomial_rate
example : AllSigns.pilot_size_stmt := AllSigns.pilot_size
#print axioms AllSigns.pilot_size
example : AllSigns.favorite_rate_stmt := AllSigns.favorite_rate
#print axioms AllSigns.favorite_rate
example : AllSigns.least_rate_stmt := AllSigns.least_rate
#print axioms AllSigns.least_rate
example : AllSigns.favorite_consistent_stmt := AllSigns.favorite_consistent
#print axioms AllSigns.favorite_consistent
example : AllSigns.point_witness_stmt := AllSigns.point_witness
#print axioms AllSigns.point_witness
example : AllSigns.unit_witness_stmt := AllSigns.unit_witness
#print axioms AllSigns.unit_witness
example : AllSigns.no_optimum_stmt := AllSigns.no_optimum
#print axioms AllSigns.no_optimum
example : AllSigns.product_noise_stmt := AllSigns.product_noise
#print axioms AllSigns.product_noise
example : AllSigns.canonical_no_optimum_stmt := AllSigns.canonical_no_optimum
#print axioms AllSigns.canonical_no_optimum
example : AllSigns.absolute_meas_stmt := AllSigns.absolute_meas
#print axioms AllSigns.absolute_meas
example : AllSigns.balance_index_stmt := AllSigns.balance_index
#print axioms AllSigns.balance_index
example : AllSigns.actual_pull_stmt := AllSigns.actual_pull
#print axioms AllSigns.actual_pull
example : AllSigns.exact_count_stmt := AllSigns.exact_count
#print axioms AllSigns.exact_count
example : AllSigns.balance_split_stmt := AllSigns.balance_split
#print axioms AllSigns.balance_split
example : AllSigns.truncated_sum_stmt := AllSigns.truncated_sum
#print axioms AllSigns.truncated_sum
example : AllSigns.tilted_weight_stmt := AllSigns.tilted_weight
#print axioms AllSigns.tilted_weight
example : AllSigns.tilt_amplitude_stmt := AllSigns.tilt_amplitude
#print axioms AllSigns.tilt_amplitude
example : AllSigns.wrong_linear_stmt := AllSigns.wrong_linear
#print axioms AllSigns.wrong_linear
example : AllSigns.tilted_contrast_stmt := AllSigns.tilted_contrast
#print axioms AllSigns.tilted_contrast
example : AllSigns.contrasts_stmt := AllSigns.contrasts
#print axioms AllSigns.contrasts
example : AllSigns.balance_comp_stmt := AllSigns.balance_comp
#print axioms AllSigns.balance_comp
example : AllSigns.balance_bound_stmt := AllSigns.balance_bound
#print axioms AllSigns.balance_bound
example : AllSigns.balance_rate_stmt := AllSigns.balance_rate
#print axioms AllSigns.balance_rate
example : AllSigns.shrink_eq_stmt := AllSigns.shrink_eq
#print axioms AllSigns.shrink_eq
example : AllSigns.price_shift_stmt := AllSigns.price_shift
#print axioms AllSigns.price_shift
example : AllSigns.anytime_stmt := AllSigns.anytime
#print axioms AllSigns.anytime
example : AllSigns.balance_guarantee_stmt := AllSigns.balance_guarantee
#print axioms AllSigns.balance_guarantee
example : AllSigns.sharp_price_stmt := AllSigns.sharp_price
#print axioms AllSigns.sharp_price
example : AllSigns.idx_meas_stmt := AllSigns.idx_meas
#print axioms AllSigns.idx_meas
example : AllSigns.adj_meas_stmt := AllSigns.adj_meas
#print axioms AllSigns.adj_meas
example : AllSigns.idx_nonneg_stmt := AllSigns.idx_nonneg
#print axioms AllSigns.idx_nonneg
example : AllSigns.adj_pull_stmt := AllSigns.adj_pull
#print axioms AllSigns.adj_pull
example : AllSigns.adj_count_stmt := AllSigns.adj_count
#print axioms AllSigns.adj_count
example : AllSigns.count_mono_stmt := AllSigns.count_mono
#print axioms AllSigns.count_mono
example : AllSigns.count_cap_stmt := AllSigns.count_cap
#print axioms AllSigns.count_cap
example : AllSigns.count_fin_stmt := AllSigns.count_fin
#print axioms AllSigns.count_fin
example : AllSigns.adj_restore_stmt := AllSigns.adj_restore
#print axioms AllSigns.adj_restore
example : AllSigns.last_pull_stmt := AllSigns.last_pull
#print axioms AllSigns.last_pull
example : AllSigns.adj_witness_stmt := AllSigns.adj_witness
#print axioms AllSigns.adj_witness
example : AllSigns.cover_linear_stmt := AllSigns.cover_linear
#print axioms AllSigns.cover_linear
example : AllSigns.scale_sq_stmt := AllSigns.scale_sq
#print axioms AllSigns.scale_sq
example : AllSigns.boost_sq_stmt := AllSigns.boost_sq
#print axioms AllSigns.boost_sq
example : AllSigns.splice_identity_stmt := AllSigns.splice_identity
#print axioms AllSigns.splice_identity
example : AllSigns.shifted_log_stmt := AllSigns.shifted_log
#print axioms AllSigns.shifted_log
example : AllSigns.other_pos_stmt := AllSigns.other_pos
#print axioms AllSigns.other_pos
example : AllSigns.benefit_strict_stmt := AllSigns.benefit_strict
#print axioms AllSigns.benefit_strict
example : AllSigns.minimum_value_stmt := AllSigns.minimum_value
#print axioms AllSigns.minimum_value
example : AllSigns.grad_norm_stmt := AllSigns.grad_norm
#print axioms AllSigns.grad_norm
example : AllSigns.grad_linear_stmt := AllSigns.grad_linear
#print axioms AllSigns.grad_linear
example : AllSigns.net_budget_stmt := AllSigns.net_budget
#print axioms AllSigns.net_budget
example : AllSigns.trunc_cost_stmt := AllSigns.trunc_cost
#print axioms AllSigns.trunc_cost
example : AllSigns.adjusted_comp_stmt := AllSigns.adjusted_comp
#print axioms AllSigns.adjusted_comp
example : AllSigns.adj_bound_stmt := AllSigns.adj_bound
#print axioms AllSigns.adj_bound
example : AllSigns.adj_rate_stmt := AllSigns.adj_rate
#print axioms AllSigns.adj_rate
example : AllSigns.strict_gain_stmt := AllSigns.strict_gain
#print axioms AllSigns.strict_gain
example : AllSigns.no_margin_stmt := AllSigns.no_margin
#print axioms AllSigns.no_margin
example : AllSigns.odds_mono_stmt := AllSigns.odds_mono
#print axioms AllSigns.odds_mono
example : AllSigns.certainty_order_stmt := AllSigns.certainty_order
#print axioms AllSigns.certainty_order
example : AllSigns.odds_mixture_stmt := AllSigns.odds_mixture
#print axioms AllSigns.odds_mixture
example : AllSigns.chance_order_stmt := AllSigns.chance_order
#print axioms AllSigns.chance_order
example : AllSigns.mix_mono_stmt := AllSigns.mix_mono
#print axioms AllSigns.mix_mono
example : AllSigns.certainty_step_stmt := AllSigns.certainty_step
#print axioms AllSigns.certainty_step
example : AllSigns.step_le_stmt := AllSigns.step_le
#print axioms AllSigns.step_le
example : AllSigns.move_mono_stmt := AllSigns.move_mono
#print axioms AllSigns.move_mono
example : AllSigns.kernels_commute_stmt := AllSigns.kernels_commute
#print axioms AllSigns.kernels_commute
example : AllSigns.kernel_rename_stmt := AllSigns.kernel_rename
#print axioms AllSigns.kernel_rename
example : AllSigns.value_rename_stmt := AllSigns.value_rename
#print axioms AllSigns.value_rename
example : AllSigns.tied_steps_stmt := AllSigns.tied_steps
#print axioms AllSigns.tied_steps
example : AllSigns.one_move_stmt := AllSigns.one_move
#print axioms AllSigns.one_move
example : AllSigns.remains_low_stmt := AllSigns.remains_low
#print axioms AllSigns.remains_low
example : AllSigns.greedy_exact_stmt := AllSigns.greedy_exact
#print axioms AllSigns.greedy_exact
example : AllSigns.grid_order_stmt := AllSigns.grid_order
#print axioms AllSigns.grid_order
example : AllSigns.value_order_stmt := AllSigns.value_order
#print axioms AllSigns.value_order
example : AllSigns.picker_exists_stmt := AllSigns.picker_exists
#print axioms AllSigns.picker_exists
example : AllSigns.greedy_attains_stmt := AllSigns.greedy_attains
#print axioms AllSigns.greedy_attains
example : AllSigns.unequal_advantage_stmt := AllSigns.unequal_advantage
#print axioms AllSigns.unequal_advantage
example : AllSigns.residual_facts_stmt := AllSigns.residual_facts
#print axioms AllSigns.residual_facts
example : AllSigns.pair_share_stmt := AllSigns.pair_share
#print axioms AllSigns.pair_share
example : AllSigns.drift_decrease_stmt := AllSigns.drift_decrease
#print axioms AllSigns.drift_decrease
example : AllSigns.payment_sq_stmt := AllSigns.payment_sq
#print axioms AllSigns.payment_sq
example : AllSigns.H_law_stmt := AllSigns.H_law
#print axioms AllSigns.H_law
example : AllSigns.up_to_seventeen_stmt := AllSigns.up_to_seventeen
#print axioms AllSigns.up_to_seventeen
example : AllSigns.static_balance_stmt := AllSigns.static_balance
#print axioms AllSigns.static_balance
example : AllSigns.hard_difficulty_stmt := AllSigns.hard_difficulty
#print axioms AllSigns.hard_difficulty
example : AllSigns.over_seventeen_stmt := AllSigns.over_seventeen
#print axioms AllSigns.over_seventeen
example : AllSigns.exact_certificate_range_stmt := AllSigns.exact_certificate_range
#print axioms AllSigns.exact_certificate_range
example : AllSigns.duration_budget_stmt := AllSigns.duration_budget
#print axioms AllSigns.duration_budget
example : AllSigns.control_step_stmt := AllSigns.control_step
#print axioms AllSigns.control_step
example : AllSigns.path_coverage_stmt := AllSigns.path_coverage
#print axioms AllSigns.path_coverage
example : AllSigns.margin_form_stmt := AllSigns.margin_form
#print axioms AllSigns.margin_form
example : AllSigns.margin_order_stmt := AllSigns.margin_order
#print axioms AllSigns.margin_order
example : AllSigns.margin_root_stmt := AllSigns.margin_root
#print axioms AllSigns.margin_root
example : AllSigns.signed_magnitudes_stmt := AllSigns.signed_magnitudes
#print axioms AllSigns.signed_magnitudes
example : AllSigns.root_admissible_stmt := AllSigns.root_admissible
#print axioms AllSigns.root_admissible
example : AllSigns.instance_rate_stmt := AllSigns.instance_rate
#print axioms AllSigns.instance_rate

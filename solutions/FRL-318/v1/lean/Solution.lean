import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Independence.Integration
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false

namespace FrontierRL.Generic318

open MeasureTheory Finset Real

noncomputable def factor (m r x : ℝ) : ℝ := 1-r+r*((1-x)/(1-m))
noncomputable def Y (m x : ℝ) : ℝ := (1-x)/(1-m)
noncomputable def exploration (t : ℕ) : ℝ := Real.log (t:ℝ) + Real.log (Real.log (t:ℝ))
noncomputable def wealth (w : ℕ → ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, w i
noncomputable def moment (μ : Measure ℝ) (m s r : ℝ) : ℝ :=
  ∫ x, factor m r x ^ s ∂μ
def unitLaw (μ : Measure ℝ) : Prop := ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1
noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

end FrontierRL.Generic318
namespace FrontierRL.Generic318.Path

open Set Real

-- Counts are evaluated on the completed-pull clock. The two weak index
-- comparisons admit either deterministic tie-breaking order.
structure CountTrace (I₁ I₂ : ℕ → ℕ → ℝ) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  initLeft : left 2 = 1
  initRight : right 2 = 1
  step : ∀ t : ℕ, 2 ≤ t →
    (left (t+1) = left t + 1 ∧ right (t+1) = right t ∧
      I₂ t (right t) ≤ I₁ t (left t)) ∨
    (left (t+1) = left t ∧ right (t+1) = right t + 1 ∧
      I₁ t (left t) ≤ I₂ t (right t))

variable {I₁ I₂ : ℕ → ℕ → ℝ}

theorem checkedTraceBalance (tr : CountTrace I₁ I₂) (t : ℕ) (ht : 2 ≤ t) :
    tr.left t + tr.right t = t := by
  induction t, ht using Nat.le_induction with
  | base => rw [tr.initLeft, tr.initRight]
  | succ t ht ih =>
      rcases tr.step t ht with h | h
      · rw [h.1, h.2.1]
        omega
      · rw [h.1, h.2.1]
        omega

theorem checkedCountsPositive (tr : CountTrace I₁ I₂) (t : ℕ) (ht : 2 ≤ t) :
    1 ≤ tr.left t ∧ 1 ≤ tr.right t := by
  induction t, ht using Nat.le_induction with
  | base => simp [tr.initLeft, tr.initRight]
  | succ t ht ih =>
      rcases tr.step t ht with h | h
      · rw [h.1, h.2.1]
        omega
      · rw [h.1, h.2.1]
        omega

theorem checkedRightMonotone (tr : CountTrace I₁ I₂) {s t : ℕ}
    (hs : 2 ≤ s) (hst : s ≤ t) : tr.right s ≤ tr.right t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
      rcases tr.step t (hs.trans hst) with h | h
      · rw [h.2.1]
        exact ih
      · rw [h.2.1]
        omega

-- A unit-increment count that starts at one must make its crossing at a
-- decision time, even when the terminal inequality is strict.
theorem checkedCrossingCount (count : ℕ → ℕ) (hinit : count 2 = 1)
    (hstep : ∀ t, 2 ≤ t → count (t+1) = count t ∨ count (t+1) = count t + 1)
    {u T : ℕ} (hu : 1 ≤ u) (hT : 2 ≤ T) (hcross : u < count T) :
    ∃ t, 2 ≤ t ∧ t < T ∧ count t = u ∧ count (t+1) = u + 1 := by
  induction T, hT using Nat.le_induction with
  | base => omega
  | succ T hT ih =>
      by_cases hp : u < count T
      · obtain ⟨t, ht, htT, hprev, hnext⟩ := ih hp
        exact ⟨t, ht, by omega, hprev, hnext⟩
      · have hinc : count (T+1) = count T + 1 := by
          rcases hstep T hT with h | h
          · omega
          · exact h
        refine ⟨T, hT, by omega, ?_, ?_⟩ <;> omega

theorem checkedRightCrossing (tr : CountTrace I₁ I₂) {u T : ℕ}
    (hu : 1 ≤ u) (hT : 2 ≤ T) (hcross : u < tr.right T) :
    ∃ t, 2 ≤ t ∧ t < T ∧ tr.right t = u ∧
        I₁ t (tr.left t) ≤ I₂ t u := by
  have hstep (t : ℕ) (ht : 2 ≤ t) :
      tr.right (t+1) = tr.right t ∨ tr.right (t+1) = tr.right t + 1 := by
    rcases tr.step t ht with h | h
    · exact Or.inl h.2.1
    · exact Or.inr h.2.1
  obtain ⟨t, ht, htT, hprev, hnext⟩ :=
    checkedCrossingCount tr.right tr.initRight hstep hu hT hcross
  refine ⟨t, ht, htT, hprev, ?_⟩
  rcases tr.step t ht with h | h
  · omega
  · simpa [hprev] using h.2.2

theorem checkedLeftCrossing (tr : CountTrace I₁ I₂) {k T : ℕ}
    (hk : 1 ≤ k) (hT : 2 ≤ T) (hcross : k < tr.left T) :
    ∃ t, 2 ≤ t ∧ t < T ∧ tr.left t = k ∧
        I₂ t (tr.right t) ≤ I₁ t k := by
  have hstep (t : ℕ) (ht : 2 ≤ t) :
      tr.left (t+1) = tr.left t ∨ tr.left (t+1) = tr.left t + 1 := by
    rcases tr.step t ht with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  obtain ⟨t, ht, htT, hprev, hnext⟩ :=
    checkedCrossingCount tr.left tr.initLeft hstep hk hT hcross
  refine ⟨t, ht, htT, hprev, ?_⟩
  rcases tr.step t ht with h | h
  · simpa [hprev] using h.2.2
  · omega

end FrontierRL.Generic318.Path
namespace FrontierRL.Generic318.Path

open Set Real Filter Finset

-- Prefix divergence as a function of sample count and mean threshold.
abbrev PrefixDivergence := ℕ → ℝ → ℝ

-- The bounded-support index uses thresholds below one. Zero is included
-- to make the supremum defined even for arbitrary abstract budgets.
def feasible (K : PrefixDivergence) (k : ℕ) (budget : ℝ) : Set ℝ :=
  {b | b = 0 ∨ (b ∈ Set.Ioo (0:ℝ) 1 ∧ (k:ℝ) * K k b ≤ budget)}

noncomputable def indexAt (K : PrefixDivergence) (budget : ℝ) (k : ℕ) : ℝ :=
  sSup (feasible K k budget)

noncomputable def index (K : PrefixDivergence) (t k : ℕ) : ℝ :=
  indexAt K (exploration t) k

theorem feasibleNonempty (K : PrefixDivergence) (k : ℕ) (budget : ℝ) :
    (feasible K k budget).Nonempty := ⟨0, Or.inl rfl⟩

theorem feasibleBddAbove (K : PrefixDivergence) (k : ℕ) (budget : ℝ) :
    BddAbove (feasible K k budget) := by
  refine ⟨1, ?_⟩
  intro b hb
  rcases hb with h | h
  · simp [h]
  · exact h.1.2.le

theorem checkedIndexFeasible {K : PrefixDivergence} {k : ℕ} {b budget : ℝ}
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (h : (k:ℝ) * K k b ≤ budget) :
    b ≤ indexAt K budget k :=
  le_csSup (feasibleBddAbove K k budget) (Or.inr ⟨hb,h⟩)

theorem checkedIndexMonotone (K : PrefixDivergence) (k : ℕ) {l h : ℝ}
    (hlh : l ≤ h) : indexAt K l k ≤ indexAt K h k := by
  apply csSup_le_csSup (feasibleBddAbove K k h) (feasibleNonempty K k l)
  intro b hb
  rcases hb with hzero | ⟨hb,hcost⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨hb, hcost.trans hlh⟩

theorem checkedIndexUnderestimate {K : PrefixDivergence} {k : ℕ} {b budget : ℝ}
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (h : indexAt K budget k < b) :
    budget < (k:ℝ) * K k b := by
  by_contra! hcost
  exact (not_le_of_gt h) (checkedIndexFeasible hb hcost)

-- If a nonnegative monotone divergence excludes a threshold, its
-- supremum is no greater than that threshold, without assuming attainment.
theorem checkedIndexExcluded {K : PrefixDivergence} {k : ℕ} {b budget : ℝ}
    (hmono : MonotoneOn (K k) (Set.Ioo (0:ℝ) 1))
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (h : budget < (k:ℝ) * K k b) :
    indexAt K budget k ≤ b := by
  apply csSup_le (feasibleNonempty K k budget)
  intro m hm
  rcases hm with hzero | ⟨hm,hmcost⟩
  · simpa [hzero] using hb.1.le
  · by_contra! hbm
    have hkm := mul_le_mul_of_nonneg_left (hmono hb hm hbm.le) (Nat.cast_nonneg k)
    exact (not_le_of_gt h) (hkm.trans hmcost)

theorem checkedExplorationMonotone {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) :
    exploration s ≤ exploration t := by
  have hsone : (1:ℝ) < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hcast : (s:ℝ) ≤ (t:ℝ) := by exact_mod_cast hst
  have hh : Real.log (s:ℝ) ≤ Real.log (t:ℝ) := Real.log_le_log (by linarith) hcast
  exact add_le_add hh (Real.log_le_log (Real.log_pos hsone) hh)

theorem checkedIndexClock (K : PrefixDivergence) (k : ℕ) {s t : ℕ}
    (hs : 2 ≤ s) (hst : s ≤ t) : index K s k ≤ index K t k :=
  checkedIndexMonotone K k (checkedExplorationMonotone hs hst)

-- Endpoint likelihood product of a finite prefix. No lower bound on any
-- individual factor is required before the product is known to be positive.
noncomputable def endpointWealth (reward : ℕ → ℝ) (k : ℕ) (m : ℝ) : ℝ :=
  wealth (fun i => Y m (reward i)) k

theorem checkedEndpointContinuous (reward : ℕ → ℝ) (k : ℕ) {a : ℝ} (ha : a < 1) :
    ContinuousAt (fun b => endpointWealth reward k b) a := by
  induction k with
  | zero => simpa [endpointWealth,wealth] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) a)
  | succ k ih =>
      have hden : ContinuousAt (fun b : ℝ => 1-b) a := continuousAt_const.sub continuousAt_id
      have hfac : ContinuousAt (fun b : ℝ => (1-reward k)/(1-b)) a :=
        continuousAt_const.div hden (by linarith)
      simpa only [endpointWealth,wealth,Finset.prod_range_succ,Y] using ih.mul hfac

theorem checkedEndpointBuffer {reward : ℕ → ℝ} {k : ℕ} {a limit : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hhit : Real.exp limit < endpointWealth reward k a) :
    ∃ b, b ∈ Set.Ioo (0:ℝ) a ∧ Real.exp limit < endpointWealth reward k b := by
  have he : ∀ᶠ b in (nhds a), Real.exp limit < endpointWealth reward k b :=
    ContinuousAt.eventually_lt continuousAt_const (checkedEndpointContinuous reward k ha.2) hhit
  have hpos : ∀ᶠ b in (nhds a), 0 < b := eventually_gt_nhds ha.1
  have he' : ∀ᶠ b in (nhds a), 0 < b ∧ Real.exp limit < endpointWealth reward k b := hpos.and he
  haveI : ((nhdsWithin a (Set.Iio a))).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hw : ∀ᶠ b in (nhdsWithin a (Set.Iio a)), 0 < b ∧ Real.exp limit < endpointWealth reward k b :=
    he'.filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hbelow⟩ := (hw.and self_mem_nhdsWithin).exists
  exact ⟨b, ⟨hb.1,hbelow⟩, hb.2⟩

-- Instantiation requirement for the unregularized finite-prefix KLinf
-- representation. The positive endpoint wealth gives a valid lower bound
-- on the count-multiplied divergence.
def EndpointMajorant (K : PrefixDivergence) (reward : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ b ∈ Set.Ioo (0:ℝ) 1,
    0 < endpointWealth reward k b →
    Real.log (endpointWealth reward k b) ≤ (k:ℝ) * K k b

theorem checkedEndpointIndex {K : PrefixDivergence} {reward : ℕ → ℝ}
    (hmaj : EndpointMajorant K reward) {k : ℕ}
    (hmono : MonotoneOn (K k) (Set.Ioo (0:ℝ) 1)) {a budget : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hhit : Real.exp (budget+1) < endpointWealth reward k a) : indexAt K budget k < a := by
  obtain ⟨b,hb,hproduct⟩ := checkedEndpointBuffer ha hhit
  have hb' : b ∈ Set.Ioo (0:ℝ) 1 := ⟨hb.1, hb.2.trans ha.2⟩
  have hp : 0 < endpointWealth reward k b := (Real.exp_pos _).trans hproduct
  have hlog := Real.log_lt_log (Real.exp_pos _) hproduct
  rw [Real.log_exp] at hlog
  have hK : budget < (k:ℝ) * K k b := by linarith [hmaj k b hb' hp]
  exact (checkedIndexExcluded hmono hb' hK).trans_lt hb.2

-- The completed-clock exploration is nonnegative from the first decision.
theorem checkedExplorationNonnegative {t : ℕ} (ht : 2 ≤ t) : 0 ≤ exploration t := by
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hpos : 0 < Real.log (2:ℝ) := by linarith
  have hmul : (1:ℝ) ≤ 2 * Real.log 2 := by linarith
  have hbase := Real.log_nonneg hmul
  rw [Real.log_mul (by norm_num) (ne_of_gt hpos)] at hbase
  have htwo : 0 ≤ exploration 2 := by simpa [exploration] using hbase
  exact htwo.trans (checkedExplorationMonotone (le_refl 2) ht)

theorem checkedFeasibleExact {K : PrefixDivergence} {t k : ℕ} (ht : 2 ≤ t)
    (hzero : K k 0 = 0) : feasible K k (exploration t) =
      {b | b ∈ Set.Ico (0:ℝ) 1 ∧ (k:ℝ) * K k b ≤ exploration t} := by
  ext b
  change (b = 0 ∨ (b ∈ Set.Ioo (0:ℝ) 1 ∧ (k:ℝ) * K k b ≤ exploration t)) ↔
    (b ∈ Set.Ico (0:ℝ) 1 ∧ (k:ℝ) * K k b ≤ exploration t)
  constructor
  · intro hb
    rcases hb with rfl | ⟨hb,hcost⟩
    · exact ⟨⟨le_rfl, by norm_num⟩, by simpa [hzero] using checkedExplorationNonnegative ht⟩
    · exact ⟨⟨hb.1.le,hb.2⟩, hcost⟩
  · rintro ⟨hb,hcost⟩
    rcases eq_or_lt_of_le hb.1 with hz | hp
    · exact Or.inl hz.symm
    · exact Or.inr ⟨⟨hp,hb.2⟩,hcost⟩

-- Including a feasible endpoint at one leaves the supremum unchanged,
-- provided all positive interior thresholds are feasible in that case.
-- Negative thresholds also leave the supremum unchanged.
theorem checkedClosedTargetSup {K : PrefixDivergence} {budget : ℝ} {k : ℕ}
    (full : Set ℝ) (hmax : ∀ m ∈ full, m ≤ 1)
    (hinterior : ∀ m ∈ Set.Ico (0:ℝ) 1, m ∈ full ↔ m ∈ feasible K k budget)
    (hone : 1 ∈ full → ∀ m ∈ Set.Ioo (0:ℝ) 1, m ∈ full) : sSup full = indexAt K budget k := by
  have hsub : feasible K k budget ⊆ full := by
    intro m hm
    have hi : m ∈ Set.Ico (0:ℝ) 1 := by
      rcases hm with rfl | h
      · exact ⟨le_rfl,by norm_num⟩
      · exact ⟨h.1.1.le,h.1.2⟩
    exact (hinterior m hi).mpr hm
  have hfullnonempty : full.Nonempty := ⟨0, hsub (Or.inl rfl)⟩
  have hfullbdd : BddAbove full := ⟨1,hmax⟩
  have hzerole : (0:ℝ) ≤ indexAt K budget k := le_csSup (feasibleBddAbove K k budget) (Or.inl rfl)
  apply le_antisymm
  · apply csSup_le hfullnonempty
    intro m hm
    by_cases hm0 : m ≤ 0
    · exact hm0.trans hzerole
    · have hpos : 0 < m := lt_of_not_ge hm0
      rcases lt_or_eq_of_le (hmax m hm) with hlt | heq
      · exact le_csSup (feasibleBddAbove K k budget) ((hinterior m ⟨hpos.le,hlt⟩).mp hm)
      · rw [heq] at hm ⊢
        by_contra! hidx
        obtain ⟨b,hbl,hbu⟩ := exists_between hidx
        have hb : b ∈ Set.Ioo (0:ℝ) 1 := ⟨hzerole.trans_lt hbl,hbu⟩
        have hbf : b ∈ feasible K k budget := (hinterior b ⟨hb.1.le,hb.2⟩).mp (hone hm b hb)
        exact (not_le_of_gt hbl) (le_csSup (feasibleBddAbove K k budget) hbf)
  · exact csSup_le_csSup hfullbdd (feasibleNonempty K k budget) hsub

end FrontierRL.Generic318.Path
namespace FrontierRL.Generic318.Path

open Set Real

-- At a right-arm crossing, either that fixed prefix remains optimistic at
-- the final clock, or a left-arm prefix has divergence above the earlier
-- clock's exploration threshold.
theorem checkedUpperCrossing {K₁ K₂ : PrefixDivergence}
    (tr : CountTrace (index K₁) (index K₂)) {b : ℝ}
    (hb : b ∈ Set.Ioo (0:ℝ) 1) {u T : ℕ} (hu : 2 ≤ u) (hT : 2 ≤ T)
    (hcross : u < tr.right T) :
    b ≤ index K₂ T u ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ exploration u < (k:ℝ) * K₁ k b := by
  obtain ⟨t,ht,htT,hcount,hchoice⟩ := checkedRightCrossing tr (by omega) hT hcross
  by_cases hlarge : b ≤ index K₂ T u
  · exact Or.inl hlarge
  · have hclock := checkedIndexClock K₂ u ht htT.le
    have hsmall : index K₁ t (tr.left t) < b :=
      hchoice.trans_lt (hclock.trans_lt (lt_of_not_ge hlarge))
    have hcounts := checkedTraceBalance tr t ht
    have hleft := (checkedCountsPositive tr t ht).1
    have hut : u ≤ t := by omega
    have hdiv := checkedIndexUnderestimate hb hsmall
    exact Or.inr ⟨tr.left t,hleft,by omega,(checkedExplorationMonotone hu hut).trans_lt hdiv⟩

theorem checkedUpperRealCrossing {K₁ K₂ : PrefixDivergence}
    (tr : CountTrace (index K₁) (index K₂)) {b x : ℝ}
    (hb : b ∈ Set.Ioo (0:ℝ) 1) {T : ℕ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (hcross : x < (tr.right T:ℝ)) :
    b ≤ index K₂ T ⌊x⌋₊ ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ exploration ⌊x⌋₊ < (k:ℝ) * K₁ k b := by
  exact checkedUpperCrossing tr hb (Nat.le_floor (by exact hx)) hT
    ((Nat.floor_lt (by linarith : 0 ≤ x)).mpr hcross)

-- An optimistic right prefix is checked at its own completed-count
-- clock, which must be at least two (the learner has sampled both arms).
def OwnClockOptimistic (K : PrefixDivergence) (a : ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n → a ≤ index K (max 2 j) j

-- Positivity of the left endpoint product at a hitting prefix, together
-- with optimism of the right prefixes, prevents the next left pull.
-- If the prefix is never reached, the same count bound still holds.
theorem checkedLowerCrossing {K₁ K₂ : PrefixDivergence} {reward₁ : ℕ → ℝ}
    (tr : CountTrace (index K₁) (index K₂))
    (hmaj : EndpointMajorant K₁ reward₁) {a : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) {k m u T : ℕ} (hu : 1 ≤ u)
    (hk : 1 ≤ k) (hkm : k ≤ m)
    (hmono : MonotoneOn (K₁ k) (Set.Ioo (0:ℝ) 1))
    (hT : u+1+m ≤ T)
    (hhit : Real.exp (exploration (u+1+m)+1) < endpointWealth reward₁ k a)
    (hopt : OwnClockOptimistic K₂ a (u+1+m)) : u < tr.right T := by
  let n := u+1+m
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hnT : n ≤ T := hT
  have hbad : index K₁ n k < a := checkedEndpointIndex hmaj hmono ha hhit
  have hcount : tr.left n ≤ k := by
    by_contra! hcross
    obtain ⟨t,ht,htn,hprev,hchoice⟩ := checkedLeftCrossing tr hk hn hcross
    have htcounts := checkedTraceBalance tr t ht
    have hpos := (checkedCountsPositive tr t ht).2
    have hjt : tr.right t ≤ t := by omega
    have hclock : max 2 (tr.right t) ≤ t := max_le ht hjt
    have hfrom : 2 ≤ max 2 (tr.right t) := le_max_left _ _
    have hright : a ≤ index K₂ t (tr.right t) :=
      (hopt (tr.right t) hpos (hjt.trans htn.le)).trans
        (checkedIndexClock K₂ (tr.right t) hfrom hclock)
    have hleft := (checkedIndexClock K₁ k ht htn.le).trans_lt hbad
    exact (not_le_of_gt hleft) (hright.trans hchoice)
  have hbalance := checkedTraceBalance tr n hn
  have hn_def : n = u+1+m := rfl
  have hright : u < tr.right n := by omega
  exact hright.trans_le (checkedRightMonotone tr hn hnT)

theorem checkedLowerRealCrossing {K₁ K₂ : PrefixDivergence} {reward₁ : ℕ → ℝ}
    (tr : CountTrace (index K₁) (index K₂))
    (hmaj : EndpointMajorant K₁ reward₁) {a x : ℝ} (hx : 1 ≤ x)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) {k m T : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m)
    (hmono : MonotoneOn (K₁ k) (Set.Ioo (0:ℝ) 1))
    (hT : ⌊x⌋₊+1+m ≤ T)
    (hhit : Real.exp (exploration (⌊x⌋₊+1+m)+1) < endpointWealth reward₁ k a)
    (hopt : OwnClockOptimistic K₂ a (⌊x⌋₊+1+m)) : x < (tr.right T:ℝ) := by
  exact (Nat.floor_lt (by linarith : 0 ≤ x)).mp
    (checkedLowerCrossing tr hmaj ha (Nat.le_floor (by simpa using hx)) hk hkm hmono hT hhit hopt)

end FrontierRL.Generic318.Path
namespace FrontierRL.Generic318.Path

open Set Real

structure RewardStreams where
  left : ℕ → ℝ
  right : ℕ → ℝ
  leftUnit : ∀ i : ℕ, left i ∈ Set.Icc (0:ℝ) 1
  rightUnit : ∀ i : ℕ, right i ∈ Set.Icc (0:ℝ) 1

-- The fixed tie rule is left when `preferLeft` is true, and right otherwise.
def chooseLeft (preferLeft : Bool) (left right : ℝ) : Prop :=
  right < left ∨ (right = left ∧ preferLeft = true)

noncomputable local instance chooseLeftDecidable (preferLeft : Bool) (left right : ℝ) :
    Decidable (chooseLeft preferLeft left right) := Classical.propDecidable _

theorem checkedChooseLeft {preferLeft : Bool} {left right : ℝ}
    (h : chooseLeft preferLeft left right) : right ≤ left := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem checkedChooseRight {preferLeft : Bool} {left right : ℝ}
    (h : ¬ chooseLeft preferLeft left right) : left ≤ right := by
  by_contra! hr
  exact h (Or.inl hr)

-- Counts following the two initial pulls. The recursive argument is
-- the number of additional decisions, and indices use completed pulls.
noncomputable def afterInitCounts (I₁ I₂ : ℕ → ℕ → ℝ) (preferLeft : Bool) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | j+1 =>
      let counts := afterInitCounts I₁ I₂ preferLeft j
      if chooseLeft preferLeft (I₁ (j+2) counts.1) (I₂ (j+2) counts.2) then
        (counts.1+1, counts.2)
      else (counts.1, counts.2+1)

-- The initial order is independent of the later fixed tie rule.
noncomputable def policyCounts (I₁ I₂ : ℕ → ℕ → ℝ) (firstLeft preferLeft : Bool)
    (t : ℕ) : ℕ × ℕ :=
  if t = 0 then (0,0)
  else if t = 1 then (if firstLeft then (1,0) else (0,1))
  else afterInitCounts I₁ I₂ preferLeft (t-2)

theorem checkedPolicyInitial (I₁ I₂ : ℕ → ℕ → ℝ) (firstLeft preferLeft : Bool) :
    policyCounts I₁ I₂ firstLeft preferLeft 0 = (0,0) ∧
    policyCounts I₁ I₂ firstLeft preferLeft 1 = (if firstLeft then (1,0) else (0,1)) ∧
    policyCounts I₁ I₂ firstLeft preferLeft 2 = (1,1) := by
  simp [policyCounts, afterInitCounts]

theorem checkedPolicyStep (I₁ I₂ : ℕ → ℕ → ℝ) (firstLeft preferLeft : Bool)
    (t : ℕ) (ht : 2 ≤ t) :
    let c := policyCounts I₁ I₂ firstLeft preferLeft t
    policyCounts I₁ I₂ firstLeft preferLeft (t+1) =
      if chooseLeft preferLeft (I₁ t c.1) (I₂ t c.2) then (c.1+1,c.2)
      else (c.1,c.2+1) := by
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  have hnext0 : t+1 ≠ 0 := by omega
  have hnext1 : t+1 ≠ 1 := by omega
  have hsub : t+1-2 = (t-2)+1 := by omega
  have hclock : t-2+2 = t := by omega
  simp only [policyCounts, ht0, ht1, hnext0, hnext1, ↓reduceIte, hsub,
    afterInitCounts, hclock]

noncomputable def policyTrace (I₁ I₂ : ℕ → ℕ → ℝ) (firstLeft preferLeft : Bool) :
    CountTrace I₁ I₂ where
  left t := (policyCounts I₁ I₂ firstLeft preferLeft t).1
  right t := (policyCounts I₁ I₂ firstLeft preferLeft t).2
  initLeft := by rw [(checkedPolicyInitial I₁ I₂ firstLeft preferLeft).2.2]
  initRight := by rw [(checkedPolicyInitial I₁ I₂ firstLeft preferLeft).2.2]
  step t ht := by
    let c := policyCounts I₁ I₂ firstLeft preferLeft t
    have hs := checkedPolicyStep I₁ I₂ firstLeft preferLeft t ht
    change policyCounts I₁ I₂ firstLeft preferLeft (t+1) =
      (if chooseLeft preferLeft (I₁ t c.1) (I₂ t c.2) then (c.1+1,c.2)
        else (c.1,c.2+1)) at hs
    by_cases hchoose : chooseLeft preferLeft (I₁ t c.1) (I₂ t c.2)
    · have hp : policyCounts I₁ I₂ firstLeft preferLeft (t+1) = (c.1+1,c.2) := by
        simpa only [if_pos hchoose] using hs
      refine Or.inl ⟨?_,?_,checkedChooseLeft hchoose⟩
      · exact congrArg Prod.fst hp
      · simpa [c] using congrArg Prod.snd hp
    · have hp : policyCounts I₁ I₂ firstLeft preferLeft (t+1) = (c.1,c.2+1) := by
        simpa only [if_neg hchoose] using hs
      refine Or.inr ⟨?_,?_,checkedChooseRight hchoose⟩
      · simpa [c] using congrArg Prod.fst hp
      · exact congrArg Prod.snd hp

-- The carrier for the empirical divergence is abstract. Supplying a
-- stream maps it to the count/threshold divergence of its prefixes.
abbrev StreamDivergence := (ℕ → ℝ) → PrefixDivergence

noncomputable def boundedPolicy (rewards : RewardStreams) (K : StreamDivergence)
    (firstLeft preferLeft : Bool) : CountTrace (index (K rewards.left)) (index (K rewards.right)) :=
  policyTrace _ _ firstLeft preferLeft

-- An empirical oracle receives exactly the k observations available at the
-- prefix. Permutation invariance is a property of the eventual KL oracle,
-- independent of these deterministic reductions.
abbrev EmpiricalOracle := (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ

def empiricalDivergence (K : EmpiricalOracle) : StreamDivergence :=
  fun reward k b => K k (fun i => reward i.val) b

theorem checkedPrefixLocal (K : EmpiricalOracle) {r r' : ℕ → ℝ} {k : ℕ}
    (h : ∀ i, i < k → r i = r' i) (b : ℝ) :
    empiricalDivergence K r k b = empiricalDivergence K r' k b := by
  have hp : (fun i : Fin k => r i.val) = (fun i : Fin k => r' i.val) := by
    funext i
    exact h i.val i.isLt
  simp only [empiricalDivergence,hp]

noncomputable def empiricalPolicy (rewards : RewardStreams) (K : EmpiricalOracle)
    (firstLeft preferLeft : Bool) :
    CountTrace (index (empiricalDivergence K rewards.left))
      (index (empiricalDivergence K rewards.right)) :=
  boundedPolicy rewards (empiricalDivergence K) firstLeft preferLeft

theorem checkedTieLeft (v : ℝ) : chooseLeft true v v := Or.inr ⟨rfl,rfl⟩

theorem checkedTieRight (v : ℝ) : ¬ chooseLeft false v v := by
  simp [chooseLeft]

end FrontierRL.Generic318.Path
namespace FrontierRL.Generic318.Path

open Set Real Finset

-- At a positive endpoint product every factor in the bounded-reward
-- prefix is positive. This assertion includes streams which elsewhere
-- take reward one, at which an endpoint factor would be zero.
theorem checkedEndpointFactorsPositive {reward : ℕ → ℝ} {k : ℕ} {b : ℝ}
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (hr : ∀ i, i < k → reward i ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < endpointWealth reward k b) : ∀ i ∈ Finset.range k, 0 < Y b (reward i) := by
  intro i hi
  have hnon : 0 ≤ Y b (reward i) := by
    apply div_nonneg
    · linarith [(hr i (Finset.mem_range.mp hi)).2]
    · linarith [hb.2]
  have hprod : (∏ j ∈ Finset.range k, Y b (reward j)) ≠ 0 := ne_of_gt hp
  have hnz := Finset.prod_ne_zero_iff.mp hprod i hi
  exact lt_of_le_of_ne hnon (Ne.symm hnz)

theorem checkedEndpointLogSum {reward : ℕ → ℝ} {k : ℕ} {b : ℝ}
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (hr : ∀ i, i < k → reward i ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < endpointWealth reward k b) :
    Real.log (endpointWealth reward k b) = ∑ i ∈ Finset.range k, Real.log (Y b (reward i)) := by
  exact Real.log_prod _ _ fun i hi => ne_of_gt (checkedEndpointFactorsPositive hb hr hp i hi)

-- To instantiate the abstract endpoint inequality, it suffices to have
-- the empirical variational lower bound at λ=1 when all factors are
-- positive. No evaluation of the extended-real logarithm at zero is needed.
theorem checkedEndpointMajorantOfSum {reward : ℕ → ℝ} {K : PrefixDivergence}
    (hr : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    (hvar : ∀ k : ℕ, ∀ b ∈ Set.Ioo (0:ℝ) 1,
      (∀ i ∈ Finset.range k, 0 < Y b (reward i)) →
      (∑ i ∈ Finset.range k, Real.log (Y b (reward i))) ≤ (k:ℝ)*K k b) :
    EndpointMajorant K reward := by
  intro k b hb hp
  have hpos := checkedEndpointFactorsPositive hb (fun i _ => hr i) hp
  rw [checkedEndpointLogSum hb (fun i _ => hr i) hp]
  exact hvar k b hb hpos

-- If the right arm's divergence is feasible on each own clock, its
-- index is optimistic there. This turns prefix product bounds into a
-- premise of the deterministic lower reduction.
theorem checkedOwnClockFeasible {K : PrefixDivergence} {a : ℝ} {n : ℕ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → (j:ℝ)*K j a ≤ exploration (max 2 j)) :
    OwnClockOptimistic K a n := by
  intro j hj hjn
  exact checkedIndexFeasible ha (h j hj hjn)

end FrontierRL.Generic318.Path
namespace FrontierRL.Generic318.Dual

open Set Real Finset Filter
open Path

-- The finite empirical log-likelihood sum at fractional endpoint weight r.
noncomputable def logSum {k : ℕ} (values : Fin k → ℝ) (m r : ℝ) : ℝ :=
  ∑ i, Real.log (factor m r (values i))

-- Interior weights avoid the extended-real value of log at zero.
def attainable {k : ℕ} (values : Fin k → ℝ) (m : ℝ) : Set ℝ :=
  {v | ∃ r ∈ Set.Ico (0:ℝ) 1, v = logSum values m r}

noncomputable def variational : EmpiricalOracle :=
  fun k values m => sSup (attainable values m) / (k:ℝ)

noncomputable def variationalDivergence (reward : ℕ → ℝ) : PrefixDivergence :=
  empiricalDivergence variational reward

noncomputable def prefixLogSum (reward : ℕ → ℝ) (k : ℕ) (m r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, Real.log (factor m r (reward i))

theorem checkedPrefixLogSum (reward : ℕ → ℝ) (k : ℕ) (m r : ℝ) :
    logSum (fun i : Fin k => reward i.val) m r = prefixLogSum reward k m r := by
  exact Fin.sum_univ_eq_sum_range (fun i => Real.log (factor m r (reward i))) k

theorem checkedFactorPositive {m r x : ℝ} (hm : m < 1)
    (hr : r ∈ Set.Ico (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 < factor m r x := by
  have hy : 0 ≤ (1-x)/(1-m) := div_nonneg (by linarith [hx.2]) (by linarith)
  unfold factor
  linarith [mul_nonneg hr.1 hy, hr.2]

theorem checkedFactorUpper {m r x : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1)
    (hr : r ∈ Set.Ico (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    factor m r x ≤ 1/(1-m) := by
  have hden : 0 < 1-m := by linarith [hm.2]
  have hone : 1 ≤ (1:ℝ)/(1-m) := (le_div_iff₀ hden).mpr (by linarith [hm.1])
  have hfrac : (1-x)/(1-m) ≤ 1/(1-m) := (div_le_div_iff_of_pos_right hden).mpr (by linarith [hx.1])
  have h1 := mul_le_mul_of_nonneg_left hone (show 0 ≤ 1-r by linarith [hr.2])
  have h2 := mul_le_mul_of_nonneg_left hfrac hr.1
  unfold factor
  nlinarith

theorem checkedFactorMonotone {m₁ m₂ r x : ℝ} (h₂ : m₂ < 1)
    (hm : m₁ ≤ m₂) (hr : r ∈ Set.Ico (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    factor m₁ r x ≤ factor m₂ r x := by
  have hf : (1-x)/(1-m₁) ≤ (1-x)/(1-m₂) :=
    div_le_div_of_nonneg_left (by linarith [hx.2]) (by linarith) (by linarith)
  unfold factor
  exact add_le_add_left (mul_le_mul_of_nonneg_left hf hr.1) _

theorem checkedZeroLogSum {k : ℕ} (values : Fin k → ℝ) (m : ℝ) :
    logSum values m 0 = 0 := by simp [logSum,factor]

theorem attainableNonempty {k : ℕ} (values : Fin k → ℝ) (m : ℝ) :
    (attainable values m).Nonempty :=
  ⟨0,0,⟨by norm_num,by norm_num⟩,(checkedZeroLogSum values m).symm⟩

theorem checkedAttainableBound {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1) :
    BddAbove (attainable values m) := by
  refine ⟨(k:ℝ)*Real.log (1/(1-m)), ?_⟩
  rintro v ⟨r,hr,rfl⟩
  unfold logSum
  calc
    (∑ i : Fin k, Real.log (factor m r (values i))) ≤
        ∑ _i : Fin k, Real.log (1/(1-m)) := by
      exact Finset.sum_le_sum fun i _ => Real.log_le_log (checkedFactorPositive hm.2 hr (hx i))
        (checkedFactorUpper hm hr (hx i))
    _ = (k:ℝ)*Real.log (1/(1-m)) := by simp

theorem checkedSupNonnegative {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1) :
    0 ≤ sSup (attainable values m) :=
  le_csSup (checkedAttainableBound hx hm) ⟨0, ⟨le_rfl,by norm_num⟩,(checkedZeroLogSum values m).symm⟩

theorem checkedScaledSup {k : ℕ} (hk : 0 < k) (values : Fin k → ℝ) (m : ℝ) :
    (k:ℝ)*variational k values m = sSup (attainable values m) := by
  unfold variational
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne')]

theorem checkedVariationalNonnegative {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1) :
    0 ≤ variational k values m :=
  div_nonneg (checkedSupNonnegative hx hm) (Nat.cast_nonneg k)

theorem checkedSumMonotoneInMean {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m₁ m₂ r : ℝ}
    (h₁ : m₁ < 1) (h₂ : m₂ < 1) (hm : m₁ ≤ m₂) (hr : r ∈ Set.Ico (0:ℝ) 1) :
    logSum values m₁ r ≤ logSum values m₂ r := by
  apply Finset.sum_le_sum
  intro i _
  exact Real.log_le_log (checkedFactorPositive h₁ hr (hx i))
    (checkedFactorMonotone h₂ hm hr (hx i))

theorem checkedVariationalMonotone {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) :
    MonotoneOn (variational k values) (Set.Ico (0:ℝ) 1) := by
  intro m₁ h₁ m₂ h₂ hle
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  apply csSup_le (attainableNonempty values m₁)
  rintro v ⟨r,hr,rfl⟩
  exact (checkedSumMonotoneInMean hx h₁.2 h₂.2 hle hr).trans
    (le_csSup (checkedAttainableBound hx h₂) ⟨r,hr,rfl⟩)

-- Every strict level crossing of the count-scaled oracle has a finite
-- interior witness. Neither a maximum nor an endpoint optimizer is required.
theorem checkedInteriorWitness {k : ℕ} {values : Fin k → ℝ}
    (hk : 0 < k) (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1)
    {m L : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1) (hcross : L < (k:ℝ)*variational k values m) :
    ∃ r ∈ Set.Ico (0:ℝ) 1, L < logSum values m r := by
  rw [checkedScaledSup hk values m] at hcross
  obtain ⟨v,⟨r,hr,rfl⟩,hlevel⟩ := (lt_csSup_iff (checkedAttainableBound hx hm)
    (attainableNonempty values m)).mp hcross
  exact ⟨r,hr,hlevel⟩

-- Any interior log sum is bounded by the count-scaled variational value.
theorem checkedInteriorMajorant {k : ℕ} {values : Fin k → ℝ}
    (hk : 0 < k) (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1)
    {m r : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1) (hr : r ∈ Set.Ico (0:ℝ) 1) :
    logSum values m r ≤ (k:ℝ)*variational k values m := by
  rw [checkedScaledSup hk values m]
  exact le_csSup (checkedAttainableBound hx hm) ⟨r,hr,rfl⟩

theorem checkedFactorMinusOne {m r x : ℝ} (hm : m < 1) :
    factor m r x - 1 = (r/(1-m))*(m-x) := by
  unfold factor
  field_simp [show 1-m ≠ 0 by linarith]
  ring

theorem checkedMeanBound {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m r : ℝ} (hm : m < 1)
    (hr : r ∈ Set.Ico (0:ℝ) 1) :
    logSum values m r ≤ (r/(1-m))*((k:ℝ)*m - ∑ i, values i) := by
  calc
    logSum values m r ≤ ∑ i : Fin k, (factor m r (values i)-1) :=
      Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (checkedFactorPositive hm hr (hx i))
    _ = (r/(1-m))*((k:ℝ)*m - ∑ i, values i) := by
      simp_rw [checkedFactorMinusOne hm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp

-- When the empirical mean is at least m, the supremum is zero. The
-- statement uses the equivalent count-weighted mean inequality.
theorem checkedVariationalZeroOfMean {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1)
    (hmean : (k:ℝ)*m ≤ ∑ i, values i) : variational k values m = 0 := by
  have hsup : sSup (attainable values m) = 0 := by
    apply le_antisymm _ (checkedSupNonnegative hx hm)
    apply csSup_le (attainableNonempty values m)
    rintro v ⟨r,hr,rfl⟩
    exact (checkedMeanBound hx hm.2 hr).trans
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hr.1 (by linarith [hm.2])) (sub_nonpos.mpr hmean))
  simp [variational,hsup]

theorem checkedVariationalZeroAtZero {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) : variational k values 0 = 0 := by
  apply checkedVariationalZeroOfMean hx ⟨le_rfl, by norm_num⟩
  simp only [mul_zero]
  exact Finset.sum_nonneg fun i _ => (hx i).1

end FrontierRL.Generic318.Dual
namespace FrontierRL.Generic318.Dual

open Set Real Finset Filter
open Path

theorem checkedWeightContinuity (m x r : ℝ) :
    ContinuousAt (fun w => factor m w x) r := by
  unfold factor
  exact (continuousAt_const.sub continuousAt_id).add (continuousAt_id.mul continuousAt_const)

theorem checkedLogSumContinuity {k : ℕ} (values : Fin k → ℝ) (m r : ℝ)
    (hpos : ∀ i, factor m r (values i) ≠ 0) :
    ContinuousAt (fun w => logSum values m w) r := by
  have hs : ∀ s : Finset (Fin k), ContinuousAt (fun w => ∑ i ∈ s,
      Real.log (factor m w (values i))) r := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) r)
    | insert i s hi ih =>
        have hc := (checkedWeightContinuity m (values i) r).log (hpos i)
        simpa only [Finset.sum_insert hi] using hc.add ih
  exact hs Finset.univ

-- The real logarithm at λ=1 is used only when every factor is positive.
-- Continuity lets the open right endpoint be included as a lower bound.
theorem checkedEndpointSumMajorant {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1)
    (hpos : ∀ i, 0 < factor m 1 (values i)) :
    logSum values m 1 ≤ (k:ℝ)*variational k values m := by
  by_cases hk : k = 0
  · subst k
    simp [logSum]
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  by_contra! hgt
  let c := (k:ℝ)*variational k values m
  have hcont := checkedLogSumContinuity values m 1 (fun i => ne_of_gt (hpos i))
  have he : ∀ᶠ r in nhds (1:ℝ), c < logSum values m r :=
    ContinuousAt.eventually_lt continuousAt_const hcont hgt
  have hp : ∀ᶠ r in nhds (1:ℝ), 0 < r := eventually_gt_nhds (by norm_num)
  haveI : (nhdsWithin (1:ℝ) (Set.Iio (1:ℝ))).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hh : ∀ᶠ r in nhdsWithin (1:ℝ) (Set.Iio (1:ℝ)), c < logSum values m r ∧ 0 < r :=
    (he.and hp).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hrone⟩ := (hh.and self_mem_nhdsWithin).exists
  have hr' : r ∈ Set.Ico (0:ℝ) 1 := ⟨hr.2.le,hrone⟩
  exact (not_le_of_gt hr.1) (checkedInteriorMajorant hkpos hx hm hr')

theorem checkedEndpointMajorant (reward : ℕ → ℝ)
    (hx : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1) :
    EndpointMajorant (variationalDivergence reward) reward := by
  apply checkedEndpointMajorantOfSum hx
  intro k b hb hpos
  have hp (i : Fin k) : 0 < factor b 1 (reward i.val) := by
    simpa [factor,Y] using hpos i.val (Finset.mem_range.mpr i.isLt)
  have hmajor := checkedEndpointSumMajorant (fun i : Fin k => hx i.val) ⟨hb.1.le,hb.2⟩ hp
  rw [checkedPrefixLogSum] at hmajor
  simpa [prefixLogSum, factor, Y,variationalDivergence, empiricalDivergence] using hmajor

-- Having no interior witness above a budget is equivalent to feasibility
-- of that target at the given count-scaled variational index.
theorem checkedAllInteriorBounds {k : ℕ} {values : Fin k → ℝ}
    (hk : 0 < k) {m budget : ℝ} (h : ∀ r ∈ Set.Ico (0:ℝ) 1, logSum values m r ≤ budget) :
    (k:ℝ)*variational k values m ≤ budget := by
  rw [checkedScaledSup hk values m]
  apply csSup_le (attainableNonempty values m)
  rintro v ⟨r,hr,rfl⟩
  exact h r hr

theorem checkedStreamMonotone (reward : ℕ → ℝ) (hx : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) : MonotoneOn (variationalDivergence reward k) (Set.Ioo (0:ℝ) 1) := by
  intro m hm n hn hmn
  exact checkedVariationalMonotone (fun i : Fin k => hx i.val) ⟨hm.1.le,hm.2⟩ ⟨hn.1.le,hn.2⟩ hmn

theorem checkedStreamZero (reward : ℕ → ℝ) (hx : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) : variationalDivergence reward k 0 = 0 :=
  checkedVariationalZeroAtZero (fun i : Fin k => hx i.val)

theorem checkedOwnClockVariational (reward : ℕ → ℝ) {a : ℝ} {n : ℕ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hopt : ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ r ∈ Set.Ico (0:ℝ) 1,
      prefixLogSum reward j a r ≤ exploration (max 2 j)) :
    OwnClockOptimistic (variationalDivergence reward) a n := by
  apply checkedOwnClockFeasible ha
  intro j hj hjn
  apply checkedAllInteriorBounds (by omega)
  intro r hr
  rw [checkedPrefixLogSum]
  exact hopt j hj hjn r hr

end FrontierRL.Generic318.Dual
namespace FrontierRL.Generic318.Dual

open Set Real Finset
open Path

-- The explicit empirical variational KLinf-UCB policy, on two arbitrary
-- bounded reward streams and with either fixed tie order.
noncomputable def variationalPolicy (rewards : RewardStreams) (firstLeft preferLeft : Bool) :
    CountTrace (index (variationalDivergence rewards.left))
      (index (variationalDivergence rewards.right)) :=
  empiricalPolicy rewards variational firstLeft preferLeft

theorem checkedExplicitUpper {reward₁ reward₂ : ℕ → ℝ}
    (hr₁ : ∀ i, reward₁ i ∈ Set.Icc (0:ℝ) 1)
    (tr : CountTrace (index (variationalDivergence reward₁))
        (index (variationalDivergence reward₂)))
    {b x : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) {T : ℕ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (hcross : x < (tr.right T:ℝ)) :
    b ≤ index (variationalDivergence reward₂) T ⌊x⌋₊ ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ ∃ r ∈ Set.Ico (0:ℝ) 1,
        exploration ⌊x⌋₊ < prefixLogSum reward₁ k b r := by
  rcases checkedUpperRealCrossing tr hb hx hT hcross with h | ⟨k,hk,hkT,hdiv⟩
  · exact Or.inl h
  · obtain ⟨r,hr,hw⟩ := checkedInteriorWitness (show 0 < k by omega)
      (fun i : Fin k => hr₁ i.val) ⟨hb.1.le,hb.2⟩ hdiv
    exact Or.inr ⟨k,hk,hkT,r,hr,by simpa only [checkedPrefixLogSum] using hw⟩

theorem checkedExplicitLower {reward₁ reward₂ : ℕ → ℝ}
    (hr₁ : ∀ i, reward₁ i ∈ Set.Icc (0:ℝ) 1)
    (tr : CountTrace (index (variationalDivergence reward₁))
      (index (variationalDivergence reward₂)))
    {a x : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : 1 ≤ x) {k m T : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hT : ⌊x⌋₊+1+m ≤ T)
    (hhit : Real.exp (exploration (⌊x⌋₊+1+m)+1) < endpointWealth reward₁ k a)
    (hopt : ∀ j : ℕ, 1 ≤ j → j ≤ ⌊x⌋₊+1+m → ∀ r ∈ Set.Ico (0:ℝ) 1,
      prefixLogSum reward₂ j a r ≤ exploration (max 2 j)) : x < (tr.right T:ℝ) :=
  checkedLowerRealCrossing tr (checkedEndpointMajorant reward₁ hr₁) hx ha hk hkm
    (checkedStreamMonotone reward₁ hr₁ k) hT hhit (checkedOwnClockVariational reward₂ ha hopt)

theorem checkedPolicyUpper (rewards : RewardStreams) (firstLeft preferLeft : Bool)
    {b x : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) {T : ℕ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (hcross : x < ((variationalPolicy rewards firstLeft preferLeft).right T:ℝ)) :
    b ≤ index (variationalDivergence rewards.right) T ⌊x⌋₊ ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ ∃ r ∈ Set.Ico (0:ℝ) 1,
        exploration ⌊x⌋₊ < prefixLogSum rewards.left k b r :=
  checkedExplicitUpper rewards.leftUnit (variationalPolicy rewards firstLeft preferLeft) hb hx hT hcross

theorem checkedPolicyLower (rewards : RewardStreams) (firstLeft preferLeft : Bool)
    {a x : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : 1 ≤ x) {k m T : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hT : ⌊x⌋₊+1+m ≤ T)
    (hhit : Real.exp (exploration (⌊x⌋₊+1+m)+1) < endpointWealth rewards.left k a)
    (hopt : ∀ j : ℕ, 1 ≤ j → j ≤ ⌊x⌋₊+1+m → ∀ r ∈ Set.Ico (0:ℝ) 1,
      prefixLogSum rewards.right j a r ≤ exploration (max 2 j)) :
    x < ((variationalPolicy rewards firstLeft preferLeft).right T:ℝ) :=
  checkedExplicitLower rewards.leftUnit (variationalPolicy rewards firstLeft preferLeft)
    ha hx hk hkm hT hhit hopt

end FrontierRL.Generic318.Dual
namespace FrontierRL.Generic318.Dual

open Real Set Finset Filter

-- Logarithm concavity follows directly from the supporting tangent bound
-- log(t) ≤ t−1, so no further imported calculus module is needed.
theorem checkedLogConcavity {u v p q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    p*Real.log u + q*Real.log v ≤ Real.log (p*u+q*v) := by
  let w := p*u+q*v
  have hw : 0 < w := by
    rcases lt_or_eq_of_le hp with hp' | hp'
    · exact add_pos_of_pos_of_nonneg (mul_pos hp' hu) (mul_nonneg hq hv.le)
    · have hq' : 0 < q := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hp hu.le) (mul_pos hq' hv)
  have hu_log := Real.log_le_sub_one_of_pos (div_pos hu hw)
  have hv_log := Real.log_le_sub_one_of_pos (div_pos hv hw)
  rw [Real.log_div hu.ne' hw.ne'] at hu_log
  rw [Real.log_div hv.ne' hw.ne'] at hv_log
  have hnormalize : p*(u/w)+q*(v/w)=1 := by
    rw [←mul_div_assoc, ←mul_div_assoc, ←add_div]
    exact div_self hw.ne'
  calc
    p*Real.log u+q*Real.log v ≤ p*(Real.log w+u/w-1)+q*(Real.log w+v/w-1) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hp)
        (mul_le_mul_of_nonneg_left (by linarith) hq)
    _ = (p+q)*Real.log w + (p*(u/w)+q*(v/w))-(p+q) := by ring
    _ = Real.log w := by rw [hpq,hnormalize]; ring

theorem checkedFactorAffine (m x r s p q : ℝ) (hpq : p+q=1) :
    factor m (p*r+q*s) x = p*factor m r x+q*factor m s x := by
  calc
    factor m (p*r+q*s) x = p*factor m r x+q*factor m s x+(1-(p+q)) := by
      unfold factor
      ring
    _ = _ := by rw [hpq]; ring

-- Concavity of the finite sum in the fractional endpoint weight, on
-- the complete interior parameter set [0,1).
theorem checkedLogSumConcave {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m : ℝ} (hm : m < 1) :
    ConcaveOn ℝ (Set.Ico (0:ℝ) 1) (logSum values m) := by
  refine ⟨convex_Ico _ _, ?_⟩
  intro r hr s hs p q hp hq hpq
  change p*logSum values m r+q*logSum values m s ≤ logSum values m (p*r+q*s)
  unfold logSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [checkedFactorAffine m (values i) r s p q hpq]
  exact checkedLogConcavity (checkedFactorPositive hm hr (hx i))
    (checkedFactorPositive hm hs (hx i)) hp hq hpq

-- Scaling down an interior weight loses at most the same proportional
-- fraction of its cumulative log gain.
theorem checkedScaleLogSum {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m r s : ℝ} (hm : m < 1)
    (hr : r ∈ Set.Ico (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    s*logSum values m r ≤ logSum values m (s*r) := by
  have h := (checkedLogSumConcave hx hm).2 hr (show (0:ℝ) ∈ Set.Ico (0:ℝ) 1 from
    ⟨le_rfl,by norm_num⟩) hs.1 (by linarith [hs.2] : 0 ≤ 1-s) (by ring : s+(1-s)=1)
  simpa [smul_eq_mul, checkedZeroLogSum] using h

-- For an empirical mean below target, the first-order log gain is
-- positive. We use continuity of a rational finite sum at zero and the
-- global inequality log(t) ≥ 1−1/t.
theorem checkedPositiveLogWitness {k : ℕ} {values : Fin k → ℝ}
    (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m : ℝ} (hm : m < 1)
    (hmean : (∑ i, values i) < (k:ℝ)*m) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, 0 < logSum values m r := by
  let w : Fin k → ℝ := fun i => (m-values i)/(1-m)
  let g : ℝ → ℝ := fun r => ∑ i, w i / factor m r (values i)
  have hsum : 0 < ∑ i, w i := by
    dsimp [w]
    rw [←Finset.sum_div,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact div_pos (sub_pos.mpr hmean) (by linarith)
  have hg0 : 0 < g 0 := by simpa [g,factor] using hsum
  have hgcont : ContinuousAt g 0 := by
    have hfinite : ∀ s : Finset (Fin k), ContinuousAt (fun r => ∑ i ∈ s,
        w i / factor m r (values i)) (0:ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0)
      | insert i s hi ih =>
          have hc : ContinuousAt (fun r => w i / factor m r (values i)) (0:ℝ) :=
            continuousAt_const.div (checkedWeightContinuity m (values i) 0) (by simp [factor])
          simpa only [Finset.sum_insert hi] using hc.add ih
    exact hfinite Finset.univ
  have he : ∀ᶠ r in nhds (0:ℝ), 0 < g r := ContinuousAt.eventually_lt continuousAt_const hgcont hg0
  have hlt : ∀ᶠ r in nhds (0:ℝ), r < 1 := eventually_lt_nhds (by norm_num)
  haveI : (nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ))).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hwithin : ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ)), 0 < g r ∧ r < 1 :=
    (he.and hlt).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hrzero⟩ := (hwithin.and self_mem_nhdsWithin).exists
  have hr' : r ∈ Set.Ico (0:ℝ) 1 := ⟨hrzero.le,hr.2⟩
  have hineq : ∀ i : Fin k, r*(w i / factor m r (values i)) ≤ Real.log (factor m r (values i)) := by
    intro i
    have hpos := checkedFactorPositive hm hr' (hx i)
    have hfactor : factor m r (values i) - 1 = r*w i := by
      rw [checkedFactorMinusOne hm]
      dsimp [w]
      ring
    have hi : r*(w i / factor m r (values i)) = 1 - (factor m r (values i))⁻¹ := by
      rw [←mul_div_assoc, ←hfactor]
      field_simp [hpos.ne']
    rw [hi]
    exact Real.one_sub_inv_le_log_of_pos hpos
  have hsumle : r*g r ≤ logSum values m r := by
    unfold g logSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hineq i
  exact ⟨r,⟨hrzero,hr.2⟩,(mul_pos hrzero hr.1).trans_le hsumle⟩

theorem checkedVariationalPositiveOfMeanBelow {k : ℕ} {values : Fin k → ℝ}
    (hk : 0 < k) (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1) {m : ℝ}
    (hm : m ∈ Set.Ico (0:ℝ) 1) (hmean : (∑ i, values i) < (k:ℝ)*m) :
    0 < variational k values m := by
  obtain ⟨r,hr,hlog⟩ := checkedPositiveLogWitness hx hm.2 hmean
  have habove := hlog.trans_le (checkedInteriorMajorant hk hx hm ⟨hr.1.le,hr.2⟩)
  exact (mul_pos_iff_of_pos_left (by exact_mod_cast hk : (0:ℝ)<(k:ℝ))).mp habove

end FrontierRL.Generic318.Dual

namespace FrontierRL.Generic318

open MeasureTheory ProbabilityTheory Path Dual

variable {Ω : Type*} [MeasurableSpace Ω]

structure Experiment (P : Measure Ω) (μ ν : Measure ℝ) (X Z : ℕ → Ω → ℝ) : Prop where
  leftMeas : ∀ i, Measurable (X i)
  rightMeas : ∀ i, Measurable (Z i)
  leftInd : iIndepFun X P
  rightInd : iIndepFun Z P
  streams : IndepFun (fun ω i => X i ω) (fun ω i => Z i ω) P
  leftLaw : ∀ i, Measure.map (X i) P = μ
  rightLaw : ∀ i, Measure.map (Z i) P = ν
  leftUnit : unitLaw μ
  rightUnit : unitLaw ν
  pos : 0 < mean ν
  gap : mean ν < mean μ
  lt : mean μ < 1

noncomputable def runPolicy (X Z : ℕ → Ω → ℝ) (initial tie : Bool) (ω : Ω) :=
  policyTrace (index (variationalDivergence (fun i => X i ω)))
    (index (variationalDivergence (fun i => Z i ω))) initial tie

def overplay (X Z : ℕ → Ω → ℝ) (initial tie : Bool) (T : ℕ) (x : ℝ) : Set Ω :=
  {ω | x < ((runPolicy X Z initial tie ω).right T : ℝ)}

def window (γ : ℝ) (T : ℕ) : Set ℝ :=
  Set.Icc (Real.log (T:ℝ) ^ (1+γ)) ((1-γ)*(T:ℝ))

end FrontierRL.Generic318

namespace FrontierRL.Generic318.Gibbs

open MeasureTheory Real
open scoped ENNReal
open InformationTheory

theorem scalarFenchel (z h : ℝ) (hz : 0 ≤ z) :
    z * h ≤ klFun z + Real.exp h - 1 := by
  by_cases hz0 : z = 0
  · subst z
    simp [klFun, Real.exp_nonneg]
  have he : 0 < Real.exp h := Real.exp_pos _
  have hnonneg : 0 ≤ Real.exp h * klFun (z / Real.exp h) :=
    mul_nonneg he.le (klFun_nonneg (div_nonneg hz he.le))
  have hidentity :
      Real.exp h * klFun (z / Real.exp h) = klFun z + Real.exp h - 1 - z * h := by
    rw [klFun_apply, klFun_apply, Real.log_div hz0 he.ne', Real.log_exp]
    field_simp
    ring
  rw [hidentity] at hnonneg
  linarith

-- A Gibbs bound for any integrable test whose exponential integral is at most one.
-- The extended-real conclusion is valid also when the KL divergence is infinite.
theorem checkedTestGibbs (q ν : Measure ℝ)
    [IsProbabilityMeasure q] [IsProbabilityMeasure ν] (h : ℝ → ℝ)
    (hi : Integrable h q) (he : Integrable (fun x ↦ Real.exp (h x)) ν)
    (hm : (∫ x, Real.exp (h x) ∂ν) ≤ 1) :
    ENNReal.ofReal (∫ x, h x ∂q) ≤ klDiv q ν := by
  by_cases hk : klDiv q ν = ⊤
  · simp [hk]
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hk
  have hi' : Integrable (fun x ↦ (q.rnDeriv ν x).toReal * h x) ν := by
    simpa [smul_eq_mul] using (integrable_rnDeriv_smul_iff (f := h) hac).mpr hi
  have hk' : Integrable (fun x ↦ klFun (q.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hac).mpr hllr
  have hcomp := integral_mono_ae hi' ((hk'.add he).sub (integrable_const (1 : ℝ)))
    (ae_of_all ν fun x ↦ scalarFenchel (q.rnDeriv ν x).toReal (h x)
      ENNReal.toReal_nonneg)
  have hchange : (∫ x, (q.rnDeriv ν x).toReal * h x ∂ν) = ∫ x, h x ∂q := by
    simpa [smul_eq_mul] using integral_rnDeriv_smul (f := h) hac
  have hkl := toReal_klDiv_eq_integral_klFun hac
  rw [hchange, integral_sub' (hk'.add he) (integrable_const (1 : ℝ)),
    integral_add' hk' he, ← hkl] at hcomp
  simp at hcomp
  rw [← ENNReal.ofReal_toReal hk]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem factor_nonneg {a r x : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (hx : x ≤ 1) : 0 ≤ factor a r x := by
  unfold factor
  exact add_nonneg (sub_nonneg.mpr hr₁)
    (mul_nonneg hr₀ (div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha.le)))

theorem factor_pos {a r x : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) (hx : x ≤ 1) : 0 < factor a r x := by
  unfold factor
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hr₁)
    (mul_nonneg hr₀ (div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha.le)))

theorem continuous_factor (a r : ℝ) : Continuous (fun x : ℝ ↦ factor a r x) := by
  unfold factor
  fun_prop

theorem factorPow_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : unitLaw μ) (a r s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun x ↦ factor a r x ^ s) μ := by
  have hc : Continuous (fun x ↦ factor a r x ^ s) :=
    (Real.continuous_rpow_const hs).comp (continuous_factor a r)
  have hi : IntegrableOn (fun x ↦ factor a r x ^ s) (Set.Icc 0 1) μ :=
    hc.integrableOn_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi
  exact hi

theorem factorLog_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : unitLaw μ) {a r : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Integrable (fun x ↦ Real.log (factor a r x)) μ := by
  have hc : ContinuousOn (fun x ↦ Real.log (factor a r x)) (Set.Icc 0 1) :=
    (continuous_factor a r).continuousOn.log
      (fun x hx ↦ (factor_pos ha hr₀ hr₁ hx.2).ne')
  have hi : IntegrableOn (fun x ↦ Real.log (factor a r x)) (Set.Icc 0 1) μ :=
    hc.integrableOn_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi
  exact hi

-- Convex interpolation of every interior mixture factor to the two endpoint moments.
theorem checkedMomentInterpolation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a r s : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hs : 1 ≤ s) :
    moment μ a s r ≤ (1 - r) + r * moment μ a s 1 := by
  have hpoint : ∀ᵐ x ∂μ, factor a r x ^ s ≤ (1-r) + r * factor a 1 x ^ s := by
    filter_upwards [hμ] with x hx
    have hy : 0 ≤ Y a x := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha.le)
    have hc := (convexOn_rpow hs).2
      (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (show Y a x ∈ Set.Ici 0 from hy)
      (sub_nonneg.mpr hr₁) hr₀ (by ring)
    simpa [factor, Y, smul_eq_mul] using hc
  have hi := factorPow_integrable μ hμ a r s (by linarith)
  have hI := factorPow_integrable μ hμ a 1 s (by linarith)
  have hcomp := integral_mono_ae hi
    ((integrable_const (1-r)).add (hI.const_mul r)) hpoint
  change (∫ x, factor a r x ^ s ∂μ) ≤ ∫ x, (1-r) + r * factor a 1 x ^ s ∂μ at hcomp
  rw [integral_add (integrable_const (1-r)) (hI.const_mul r), integral_const,
    integral_const_mul] at hcomp
  simpa [moment] using hcomp

-- Gibbs lower bound in the orientation KL(q || ν), including singular q.
theorem checkedGibbs (ν q : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure q]
    (hν : unitLaw ν) (hq : unitLaw q) {a r s : ℝ} (ha : a < 1)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hs : 1 ≤ s)
    (hm : moment ν a s 1 ≤ 1) :
    ENNReal.ofReal (s * ∫ x, Real.log (factor a r x) ∂q) ≤ klDiv q ν := by
  have hf : Integrable (fun x ↦ Real.log (factor a r x)) q :=
    factorLog_integrable q hq ha hr₀ hr₁
  have hm' : moment ν a s r ≤ 1 := by
    calc
      _ ≤ (1-r) + r * moment ν a s 1 :=
        checkedMomentInterpolation ν hν ha hr₀ hr₁.le hs
      _ ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hm hr₀
        linarith
  have hExp : (fun x ↦ Real.exp (s * Real.log (factor a r x))) =ᵐ[ν]
      (fun x ↦ factor a r x ^ s) := by
    filter_upwards [hν] with x hx
    rw [Real.rpow_def_of_pos (factor_pos ha hr₀ hr₁ hx.2), mul_comm]
  have hPow := factorPow_integrable ν hν a r s (by linarith)
  have hExpInt : Integrable (fun x ↦ Real.exp (s * Real.log (factor a r x))) ν :=
    hPow.congr hExp.symm
  have hExpMoment : (∫ x, Real.exp (s * Real.log (factor a r x)) ∂ν) ≤ 1 := by
    rw [integral_congr_ae hExp]
    exact hm'
  have hResult := checkedTestGibbs q ν (fun x ↦ s * Real.log (factor a r x))
    (hf.const_mul s) hExpInt hExpMoment
  simpa [integral_const_mul] using hResult

-- Real-valued form when Mathlib's extended KL divergence is finite.
theorem checkedGibbsReal (ν q : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure q]
    (hν : unitLaw ν) (hq : unitLaw q) {a r s : ℝ} (ha : a < 1)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hs : 1 ≤ s)
    (hm : moment ν a s 1 ≤ 1) (hfinite : klDiv q ν ≠ ⊤) :
    s * (∫ x, Real.log (factor a r x) ∂q) ≤ (klDiv q ν).toReal := by
  by_cases hnonneg : 0 ≤ s * (∫ x, Real.log (factor a r x) ∂q)
  · have hle := ENNReal.toReal_mono hfinite
      (checkedGibbs ν q hν hq ha hr₀ hr₁ hs hm)
    rwa [ENNReal.toReal_ofReal hnonneg] at hle
  · exact (le_of_lt (lt_of_not_ge hnonneg)).trans ENNReal.toReal_nonneg

-- At exponent one the endpoint moment is determined only by the mean.
theorem checkedFirstMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) (a : ℝ) :
    moment μ a 1 1 = (1 - mean μ) / (1-a) := by
  have hi : Integrable (fun x : ℝ ↦ x) μ := by
    have hi' : IntegrableOn (fun x : ℝ ↦ x) (Set.Icc 0 1) μ :=
      continuous_id.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi'
  simp only [moment, factor, sub_self, one_mul, zero_add, Real.rpow_one, mean]
  rw [integral_div, integral_sub (integrable_const (1:ℝ)) hi, integral_const]
  simp

-- A direct consequence used for the mean-constrained KL infimum.
theorem checkedGibbsMean (ν q : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure q]
    (hν : unitLaw ν) (hq : unitLaw q) {a r : ℝ} (ha : a < 1)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hmean : a ≤ mean ν) :
    ENNReal.ofReal (∫ x, Real.log (factor a r x) ∂q) ≤ klDiv q ν := by
  have hm : moment ν a 1 1 ≤ 1 := by
    rw [checkedFirstMoment ν hν a, div_le_iff₀ (sub_pos.mpr ha)]
    linarith
  simpa using checkedGibbs ν q hν hq ha hr₀ hr₁ (le_refl (1 : ℝ)) hm

end FrontierRL.Generic318.Gibbs

namespace FrontierRL.Generic318.Root

open MeasureTheory Real Set Filter

private theorem yContinuous (a : ℝ) : Continuous (Y a) := by
  unfold Y
  exact (continuous_const.sub continuous_id).div_const _

private theorem yBounds {x a : ℝ} (ha : a < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ Y a x ∧ Y a x ≤ 1 / (1-a) := by
  unfold Y
  have hd : 0 < 1-a := sub_pos.mpr ha
  exact ⟨div_nonneg (sub_nonneg.mpr hx.2) hd.le,
    div_le_div_of_nonneg_right (by linarith [hx.1]) hd.le⟩

private theorem yIntegrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : unitLaw μ)
    {a : ℝ} (ha : a < 1) : Integrable (Y a) μ := by
  refine ⟨(yContinuous a).measurable.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1 / (1-a)) ?_⟩
  filter_upwards [hμ] with x hx
  rw [Real.norm_of_nonneg (yBounds ha hx).1]
  exact (yBounds ha hx).2

private theorem rpIntegrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : unitLaw μ)
    {a s : ℝ} (ha : a < 1) (hs : 0 ≤ s) :
    Integrable (fun x => (Y a x) ^ s) μ := by
  refine ⟨((Real.continuous_rpow_const hs).comp (yContinuous a)).measurable.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := (1 / (1-a)) ^ s) ?_⟩
  filter_upwards [hμ] with x hx
  have hb := yBounds ha hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hb.1 s)]
  exact Real.rpow_le_rpow hb.1 hb.2 hs

private theorem xIntegrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : unitLaw μ) :
    Integrable (fun x : ℝ => x) μ := by
  refine ⟨continuous_id.measurable.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
  filter_upwards [hμ] with x hx
  rw [Real.norm_of_nonneg hx.1]
  exact hx.2

theorem checkedMeanLeOne (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) : mean μ ≤ 1 := by
  unfold mean
  calc
    (∫ x : ℝ, x ∂μ) ≤ ∫ _ : ℝ, (1:ℝ) ∂μ :=
      integral_mono_ae (xIntegrable μ hμ) (integrable_const _) (by
        filter_upwards [hμ] with x hx
        exact hx.2)
    _ = 1 := by simp

theorem checkedEndpoint (μ : Measure ℝ) (a s : ℝ) :
    moment μ a s 1 = ∫ x, (Y a x) ^ s ∂μ := by
  simp [moment, factor, Y]

theorem checkedEndpointOne (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) (a : ℝ) : moment μ a 1 1 = (1-mean μ)/(1-a) := by
  rw [checkedEndpoint]
  simp only [Real.rpow_one]
  unfold Y mean
  simp only [div_eq_mul_inv, integral_mul_const]
  congr 1
  rw [integral_sub (integrable_const _) (xIntegrable μ hμ)]
  simp

theorem checkedEndpointOneLt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < mean μ) : moment μ a 1 1 < 1 := by
  have ha1 := ha.trans_le (checkedMeanLeOne μ hμ)
  rw [checkedEndpointOne μ hμ a, div_lt_iff₀ (sub_pos.mpr ha1)]
  linarith

private theorem baseConvex {z u v p q : ℝ} (hz : 0 ≤ z) (hu : 0 < u) (hv : 0 < v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    z ^ (p*u+q*v) ≤ p*z^u+q*z^v := by
  rcases hz.eq_or_lt with hzero | hpos
  · subst z
    have hw : 0 < p*u+q*v := by
      by_cases h : 0 < p
      · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hq hv.le)
      · have hp0 : p = 0 := le_antisymm (le_of_not_gt h) hp
        have hq1 : q = 1 := by linarith
        simp [hp0, hq1, hv]
    simp [Real.zero_rpow hu.ne', Real.zero_rpow hv.ne', Real.zero_rpow hw.ne']
  · have hh := convexOn_exp.2 (mem_univ (u*log z)) (mem_univ (v*log z)) hp hq hpq
    simp only [smul_eq_mul] at hh
    simp only [Real.rpow_def_of_pos hpos]
    convert hh using 1 <;> ring_nf

theorem checkedConvex (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < 1) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun s => moment μ a s 1) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro u hu v hv p q hp hq hpq
  have hu' : 0 < u := hu
  have hv' : 0 < v := hv
  simp only [smul_eq_mul, checkedEndpoint]
  have hw : 0 ≤ p*u+q*v := add_nonneg (mul_nonneg hp hu'.le) (mul_nonneg hq hv'.le)
  have hiu := rpIntegrable μ hμ ha hu'.le
  have hiv := rpIntegrable μ hμ ha hv'.le
  calc
    (∫ x, Y a x ^ (p*u+q*v) ∂μ) ≤ ∫ x, p*Y a x^u + q*Y a x^v ∂μ := by
      apply integral_mono_ae (rpIntegrable μ hμ ha hw)
        ((hiu.const_mul p).add (hiv.const_mul q))
      filter_upwards [hμ] with x hx
      exact baseConvex (yBounds ha hx).1 hu' hv' hp hq hpq
    _ = _ := by
      rw [integral_add (hiu.const_mul p) (hiv.const_mul q), integral_const_mul, integral_const_mul]

theorem checkedContinuous (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < 1) :
    ContinuousOn (fun s => moment μ a s 1) (Ioi (0:ℝ)) :=
  (checkedConvex μ hμ ha).continuousOn isOpen_Ioi

private theorem yLeOneIff {a x : ℝ} (ha : a < 1) : Y a x ≤ 1 ↔ a ≤ x := by
  rw [Y, div_le_iff₀ (sub_pos.mpr ha)]
  constructor <;> intro h <;> linarith

theorem checkedNoMass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < mean μ) (hz : μ (Iio a) = 0)
    {s : ℝ} (hs : 1 ≤ s) : moment μ a s 1 < 1 := by
  have ha1 := ha.trans_le (checkedMeanLeOne μ hμ)
  have hbound : ∀ᵐ x ∂μ, a ≤ x := by
    rw [ae_iff]
    simpa only [not_le, Iio] using hz
  apply lt_of_le_of_lt _ (checkedEndpointOneLt μ hμ ha)
  simp only [checkedEndpoint, Real.rpow_one]
  apply integral_mono_ae (rpIntegrable μ hμ ha1 (by linarith)) (yIntegrable μ hμ ha1)
  filter_upwards [hμ, hbound] with x hx hxa
  exact Real.rpow_le_self_of_le_one (yBounds ha1 hx).1 ((yLeOneIff ha1).2 hxa) hs

private theorem positiveLevel (μ : Measure ℝ) {a : ℝ} (ha : a < 1)
    (hm : μ (Iio a) ≠ 0) :
    ∃ b : ℝ, 1 < b ∧ μ {x | b < Y a x} ≠ 0 := by
  let S : ℚ → Set ℝ := fun q => {x | 1 < (q:ℝ) ∧ (q:ℝ) < Y a x}
  have hset : (⋃ q, S q) = Iio a := by
    ext x
    simp only [mem_iUnion, S, mem_setOf_eq, mem_Iio]
    constructor
    · rintro ⟨q, hq, hxy⟩
      exact lt_of_not_ge fun h => (not_lt_of_ge ((yLeOneIff ha).2 h)) (hq.trans hxy)
    · intro hx
      have hy : 1 < Y a x := lt_of_not_ge fun h => (not_le_of_gt hx) ((yLeOneIff ha).1 h)
      exact exists_rat_btwn hy
  obtain ⟨q, hq⟩ := exists_measure_pos_of_not_measure_iUnion_null (s:=S) (by rwa [hset])
  have hq1 : 1 < (q:ℝ) := by
    by_contra! hn
    have e : S q = ∅ := by
      ext x
      simp [S, not_lt.mpr hn]
    rw [e, measure_empty] at hq
    exact (lt_irrefl 0) hq
  refine ⟨(q:ℝ), hq1, ?_⟩
  simpa only [S, hq1, true_and] using hq.ne'

theorem checkedGrowth (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < 1) (hm : μ (Iio a) ≠ 0) :
    ∃ s : ℝ, 1 < s ∧ 1 < moment μ a s 1 := by
  obtain ⟨b, hb, hmass⟩ := positiveLevel μ ha hm
  let A : Set ℝ := {x | b < Y a x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (yContinuous a).measurable
  have hpos : 0 < μ.real A := ENNReal.toReal_pos hmass (measure_ne_top μ A)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / μ.real A) hb
  let k : ℕ := n+2
  have hk : (1:ℝ) < (k:ℝ) := by
    have h : 1 < k := by unfold k; omega
    exact_mod_cast h
  have hpow : b^n ≤ b^k := pow_le_pow_right₀ hb.le (by unfold k; omega)
  have hgt : 1 < μ.real A * b^k := by
    have h := (div_lt_iff₀ hpos).1 (hn.trans_le hpow)
    linarith [mul_comm (b^k) (μ.real A)]
  refine ⟨(k:ℝ), hk, hgt.trans_le ?_⟩
  have hi : (∫ x : ℝ, A.indicator (fun _ => b^k) x ∂μ) = μ.real A * b^k := by
    simpa only [smul_eq_mul] using integral_indicator_const (μ:=μ) (b^k) hA
  rw [checkedEndpoint, ← hi]
  apply integral_mono_ae ((integrable_const (b^k)).indicator hA)
    (rpIntegrable μ hμ ha (by positivity))
  filter_upwards [hμ] with x hx
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith : 0 ≤ b) (le_of_lt hxA) _
  · rw [indicator_of_notMem hxA]
    exact Real.rpow_nonneg (yBounds ha hx).1 _

theorem checkedUniqueRoot (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < mean μ) {c d : ℝ}
    (hc : 1 < c) (hd : 1 < d) (hcr : moment μ a c 1 = 1)
    (hdr : moment μ a d 1 = 1) : c = d := by
  have ha1 := ha.trans_le (checkedMeanLeOne μ hμ)
  have hconv := checkedConvex μ hμ ha1
  have hlt := checkedEndpointOneLt μ hμ ha
  have hl : ∀ x y : ℝ, 1 < x → x < y →
      moment μ a x 1 = 1 → moment μ a y 1 = 1 → False := by
    intro x y hx hxy hxroot hyroot
    have hsl := hconv.slope_mono_adjacent (show (1:ℝ) ∈ Ioi 0 by norm_num)
      (show y ∈ Ioi (0:ℝ) from show 0 < y by linarith) hx hxy
    change (moment μ a x 1 - moment μ a 1 1)/(x-1) ≤
      (moment μ a y 1 - moment μ a x 1)/(y-x) at hsl
    rw [hxroot, hyroot, sub_self, zero_div] at hsl
    have hpos : 0 < (1-moment μ a 1 1)/(x-1) :=
      div_pos (sub_pos.mpr hlt) (sub_pos.mpr hx)
    linarith
  rcases lt_trichotomy c d with h | h | h
  · exact (hl c d hc h hcr hdr).elim
  · exact h
  · exact (hl d c hd h hdr hcr).elim

theorem checkedRoot (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < mean μ) (hm : μ (Iio a) ≠ 0) :
    ∃! c : ℝ, 1 < c ∧ moment μ a c 1 = 1 := by
  have ha1 := ha.trans_le (checkedMeanLeOne μ hμ)
  obtain ⟨s, hs, hsM⟩ := checkedGrowth μ hμ ha1 hm
  have hcont := (checkedContinuous μ hμ ha1).mono
    (show Icc (1:ℝ) s ⊆ Ioi 0 from fun x hx => lt_of_lt_of_le zero_lt_one hx.1)
  have hmOne := checkedEndpointOneLt μ hμ ha
  have im := intermediate_value_Icc hs.le hcont
  have hmem : (1:ℝ) ∈ Icc (moment μ a 1 1) (moment μ a s 1) := ⟨hmOne.le, hsM.le⟩
  obtain ⟨c, hc, hcr⟩ := im hmem
  have hcl : 1 < c := lt_of_le_of_ne hc.1 (by intro h; subst c; linarith)
  refine ⟨c, ⟨hcl, hcr⟩, ?_⟩
  intro d hd
  exact checkedUniqueRoot μ hμ ha hd.1 hcl hd.2 hcr

theorem checkedBelowRoot (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a c s : ℝ} (ha : a < mean μ)
    (hs : 1 < s) (hsc : s < c) (hcr : moment μ a c 1 = 1) :
    moment μ a s 1 < 1 := by
  have ha1 := ha.trans_le (checkedMeanLeOne μ hμ)
  have hconv := checkedConvex μ hμ ha1
  have hlt := checkedEndpointOneLt μ hμ ha
  have hsl := hconv.slope_mono_adjacent (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show c ∈ Ioi (0:ℝ) from show 0 < c by linarith) hs hsc
  change (moment μ a s 1 - moment μ a 1 1)/(s-1) ≤
    (moment μ a c 1 - moment μ a s 1)/(c-s) at hsl
  rw [hcr] at hsl
  by_contra! h
  have hl : 0 < (moment μ a s 1 - moment μ a 1 1)/(s-1) :=
    div_pos (by linarith) (sub_pos.mpr hs)
  have hr : (1 - moment μ a s 1)/(c-s) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hsc).le
  linarith

theorem checkedAboveRoot (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a c s : ℝ} (ha : a < mean μ)
    (hc : 1 < c) (hcs : c < s) (hcr : moment μ a c 1 = 1) :
    1 < moment μ a s 1 := by
  have ha1 := ha.trans_le (checkedMeanLeOne μ hμ)
  have hconv := checkedConvex μ hμ ha1
  have hlt := checkedEndpointOneLt μ hμ ha
  have hsl := hconv.slope_mono_adjacent (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show s ∈ Ioi (0:ℝ) from show 0 < s by linarith) hc hcs
  change (moment μ a c 1 - moment μ a 1 1)/(c-1) ≤
    (moment μ a s 1 - moment μ a c 1)/(s-c) at hsl
  rw [hcr] at hsl
  have hl : 0 < (1 - moment μ a 1 1)/(c-1) :=
    div_pos (sub_pos.mpr hlt) (sub_pos.mpr hc)
  have hr : 0 < (moment μ a s 1 - 1)/(s-c) := hl.trans_le hsl
  have htop := (div_pos_iff_of_pos_right (sub_pos.mpr hcs)).mp hr
  linarith

theorem checkedRootIff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < mean μ) :
    (∃! c : ℝ, 1 < c ∧ moment μ a c 1 = 1) ↔ μ (Iio a) ≠ 0 := by
  constructor
  · rintro ⟨c, hc, _⟩ hz
    have hlt := checkedNoMass μ hμ ha hz hc.1.le
    exact hlt.ne hc.2
  · exact checkedRoot μ hμ ha

end FrontierRL.Generic318.Root

namespace FrontierRL.Generic318.Tilt

open MeasureTheory Real Set Filter
open scoped ENNReal Topology
open InformationTheory

noncomputable def weight (a s : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Y a x ^ s)

noncomputable def tiltLaw (μ : Measure ℝ) (a s : ℝ) : Measure ℝ :=
  μ.withDensity (weight a s)

theorem continuousY (a : ℝ) : Continuous (Y a) := by
  unfold Y
  fun_prop

theorem Y_nonneg {a x : ℝ} (ha : a < 1) (hx : x ≤ 1) : 0 ≤ Y a x :=
  div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha.le)

theorem weight_measurable {a s : ℝ} (hs : 0 ≤ s) : Measurable (weight a s) :=
  ((Real.continuous_rpow_const hs).comp (continuousY a)).measurable.ennreal_ofReal

theorem weight_lt_top (μ : Measure ℝ) (a s : ℝ) :
    ∀ᵐ x ∂μ, weight a s x < ∞ :=
  ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top

theorem tilt_ac (μ : Measure ℝ) (a s : ℝ) : tiltLaw μ a s ≪ μ :=
  withDensity_absolutelyContinuous μ (weight a s)

theorem checkedTiltProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < 1) (hs : 0 ≤ s)
    (hm : moment μ a s 1 = 1) : IsProbabilityMeasure (tiltLaw μ a s) := by
  have hi : Integrable (fun x ↦ Y a x ^ s) μ := by
    simpa [factor, Y] using Gibbs.factorPow_integrable μ hμ a 1 s hs
  refine ⟨?_⟩
  rw [tiltLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x, ENNReal.ofReal (Y a x ^ s) ∂μ) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [← Root.checkedEndpoint μ a s, hm]
    simp
  · filter_upwards [hμ] with x hx
    exact Real.rpow_nonneg (Y_nonneg ha hx.2) s

theorem checkedTiltUnitLaw (μ : Measure ℝ) (hμ : unitLaw μ) (a s : ℝ) :
    unitLaw (tiltLaw μ a s) :=
  (tilt_ac μ a s).ae_le hμ

theorem checkedTiltPositive (μ : Measure ℝ) (hμ : unitLaw μ)
    {a s : ℝ} (ha : a < 1) (hs : 0 < s) :
    ∀ᵐ x ∂tiltLaw μ a s, 0 < Y a x := by
  rw [tiltLaw, ae_withDensity_iff (weight_measurable hs.le)]
  filter_upwards [hμ] with x hx hweight
  have hy := Y_nonneg ha hx.2
  by_contra! hn
  have hz : Y a x = 0 := le_antisymm hn hy
  exact hweight (by simp [weight, hz, Real.zero_rpow hs.ne'])

theorem checkedTiltChange (μ : Measure ℝ) (hμ : unitLaw μ)
    {a s : ℝ} (ha : a < 1) (hs : 0 ≤ s) (f : ℝ → ℝ) :
    ∫ x, f x ∂tiltLaw μ a s = ∫ x, (Y a x ^ s) * f x ∂μ := by
  rw [tiltLaw, integral_withDensity_eq_integral_toReal_smul
    (weight_measurable hs) (weight_lt_top μ a s)]
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  rw [weight, ENNReal.toReal_ofReal (Real.rpow_nonneg (Y_nonneg ha hx.2) s),
    smul_eq_mul]

theorem checkedTiltIntegrableIff (μ : Measure ℝ) (hμ : unitLaw μ)
    {a s : ℝ} (ha : a < 1) (hs : 0 ≤ s) (f : ℝ → ℝ) :
    Integrable f (tiltLaw μ a s) ↔ Integrable (fun x ↦ (Y a x ^ s) * f x) μ := by
  rw [tiltLaw, integrable_withDensity_iff_integrable_smul'
    (weight_measurable hs) (weight_lt_top μ a s)]
  apply integrable_congr
  filter_upwards [hμ] with x hx
  rw [weight, ENNReal.toReal_ofReal (Real.rpow_nonneg (Y_nonneg ha hx.2) s),
    smul_eq_mul]

theorem checkedTiltRN (μ : Measure ℝ) [IsProbabilityMeasure μ] {a s : ℝ} (hs : 0 ≤ s) :
    (tiltLaw μ a s).rnDeriv μ =ᵐ[μ] weight a s := by
  exact Measure.rnDeriv_withDensity μ (weight_measurable hs)

theorem checkedTiltLLR (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < 1) (hs : 0 < s) :
    llr (tiltLaw μ a s) μ =ᵐ[tiltLaw μ a s] (fun x ↦ s * Real.log (Y a x)) := by
  filter_upwards [(tilt_ac μ a s).ae_le (checkedTiltRN μ hs.le),
    checkedTiltPositive μ hμ ha hs] with x hx hpos
  rw [llr, hx, weight, ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le s),
    Real.log_rpow hpos]

theorem checkedTiltLogIntegrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < 1) (hs : 0 < s)
    (hm : moment μ a s 1 = 1) :
    Integrable (fun x ↦ Real.log (Y a x)) (tiltLaw μ a s) := by
  letI : IsProbabilityMeasure (tiltLaw μ a s) := checkedTiltProbability μ hμ ha hs.le hm
  have hc : Continuous (fun x ↦ klFun (Y a x ^ s)) :=
    continuous_klFun.comp ((Real.continuous_rpow_const hs.le).comp (continuousY a))
  have hi : IntegrableOn (fun x ↦ klFun (Y a x ^ s)) (Icc 0 1) μ :=
    hc.integrableOn_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi
  have hrn : Integrable (fun x ↦ klFun ((tiltLaw μ a s).rnDeriv μ x).toReal) μ := by
    refine hi.congr ?_
    filter_upwards [checkedTiltRN μ hs.le, hμ] with x hx hxu
    rw [hx, weight, ENNReal.toReal_ofReal (Real.rpow_nonneg (Y_nonneg ha hxu.2) s)]
  have hllr := (integrable_klFun_rnDeriv_iff (tilt_ac μ a s)).mp hrn
  have hscaled := hllr.congr (checkedTiltLLR μ hμ ha hs)
  have h := hscaled.const_mul s⁻¹
  convert h using 1
  ext x
  rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

theorem checkedTiltKLReal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < 1) (hs : 0 < s)
    (hm : moment μ a s 1 = 1) :
    klDiv (tiltLaw μ a s) μ ≠ ⊤ ∧
    (klDiv (tiltLaw μ a s) μ).toReal =
      s * ∫ x, Real.log (Y a x) ∂tiltLaw μ a s := by
  letI : IsProbabilityMeasure (tiltLaw μ a s) := checkedTiltProbability μ hμ ha hs.le hm
  have hi := checkedTiltLogIntegrable μ hμ ha hs hm
  have hllr : Integrable (llr (tiltLaw μ a s) μ) (tiltLaw μ a s) :=
    (hi.const_mul s).congr (checkedTiltLLR μ hμ ha hs).symm
  refine ⟨klDiv_ne_top_iff.mpr ⟨tilt_ac μ a s, hllr⟩, ?_⟩
  rw [toReal_klDiv (tilt_ac μ a s) hllr, integral_congr_ae (checkedTiltLLR μ hμ ha hs),
    integral_const_mul]
  simp

private theorem powerLogLower {y s : ℝ} (hy : 0 ≤ y) (hs : 1 < s) :
    y ^ s - y ≤ (s-1) * (y ^ s * Real.log y) := by
  rcases hy.eq_or_lt with hz | hpos
  · subst y
    simp [Real.zero_rpow (by linarith : s ≠ 0)]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1-s))
  rw [Real.log_rpow hpos] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hpos.le s)
  have hprod : y ^ s * y ^ (1-s) = y := by
    rw [← Real.rpow_add hpos, show s + (1-s) = 1 by ring, Real.rpow_one]
  rw [mul_sub, hprod, mul_one] at hh
  nlinarith

theorem checkedTiltLogPositive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hm : moment μ a s 1 = 1) :
    0 < ∫ x, Real.log (Y a x) ∂tiltLaw μ a s := by
  have ha1 := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  letI : IsProbabilityMeasure (tiltLaw μ a s) := checkedTiltProbability μ hμ ha1
    (by linarith) hm
  have hlog := checkedTiltLogIntegrable μ hμ ha1 (by linarith) hm
  have hlogs := (checkedTiltIntegrableIff μ hμ ha1 (by linarith) _).mp hlog
  have hy : Integrable (Y a) μ := by
    simpa [factor, Y] using Gibbs.factorPow_integrable μ hμ a 1 1 zero_le_one
  have hp : Integrable (fun x ↦ Y a x ^ s) μ := by
    simpa [factor, Y] using Gibbs.factorPow_integrable μ hμ a 1 s (by linarith)
  have hpoint : ∀ᵐ x ∂μ, Y a x ^ s - Y a x ≤ (s - 1) * (Y a x ^ s * Real.log (Y a x)) := by
    filter_upwards [hμ] with x hx
    exact powerLogLower (Y_nonneg ha1 hx.2) hs
  have hcomp := integral_mono_ae (hp.sub hy) (hlogs.const_mul (s-1)) hpoint
  change (∫ x, Y a x ^ s - Y a x ∂μ) ≤
    ∫ x, (s-1) * (Y a x ^ s * Real.log (Y a x)) ∂μ at hcomp
  rw [integral_sub hp hy, integral_const_mul, ← Root.checkedEndpoint μ a s, hm,
    ← checkedTiltChange μ hμ ha1 (by linarith)] at hcomp
  have hfirst := Root.checkedEndpointOneLt μ hμ ha
  rw [Root.checkedEndpoint] at hfirst
  simp only [Real.rpow_one] at hfirst
  have hpos : 0 < (s-1) * (∫ x, Real.log (Y a x) ∂tiltLaw μ a s) := by linarith
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr hs)).mp hpos

theorem checkedTiltMeanLt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hm : moment μ a s 1 = 1) :
    mean (tiltLaw μ a s) < a := by
  have ha1 := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  letI : IsProbabilityMeasure (tiltLaw μ a s) := checkedTiltProbability μ hμ ha1
    (by linarith) hm
  have hq := checkedTiltUnitLaw μ hμ a s
  have hy : Integrable (Y a) (tiltLaw μ a s) := by
    simpa [factor, Y] using Gibbs.factorPow_integrable (tiltLaw μ a s) hq a 1 1 zero_le_one
  have hlog := checkedTiltLogIntegrable μ hμ ha1 (by linarith) hm
  have hpoint : ∀ᵐ x ∂tiltLaw μ a s, Real.log (Y a x) ≤ Y a x - 1 :=
    (checkedTiltPositive μ hμ ha1 (by linarith)).mono
      (fun _ h ↦ Real.log_le_sub_one_of_pos h)
  have hcomp := integral_mono_ae hlog (hy.sub (integrable_const (1:ℝ))) hpoint
  change (∫ x, Real.log (Y a x) ∂tiltLaw μ a s) ≤
    ∫ x, Y a x - 1 ∂tiltLaw μ a s at hcomp
  rw [integral_sub hy (integrable_const (1:ℝ)), integral_const] at hcomp
  simp at hcomp
  have hpos := checkedTiltLogPositive μ hμ ha hs hm
  have hygt : 1 < ∫ x, Y a x ∂tiltLaw μ a s := by linarith
  have heq := Root.checkedEndpointOne (tiltLaw μ a s) hq a
  rw [Root.checkedEndpoint] at heq
  simp only [Real.rpow_one] at heq
  rw [heq, lt_div_iff₀ (sub_pos.mpr ha1)] at hygt
  linarith

noncomputable def interiorLogScores (q : Measure ℝ) (a : ℝ) : Set ℝ :=
  (fun r ↦ ∫ x, Real.log (factor a r x) ∂q) '' Ico 0 1

noncomputable def interiorLogSup (q : Measure ℝ) (a : ℝ) : ℝ :=
  sSup (interiorLogScores q a)

theorem checkedTiltScoreUpper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a r s : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hs : 1 < s) (hm : moment μ a s 1 = 1) :
    (∫ x, Real.log (factor a r x) ∂tiltLaw μ a s) ≤
      ∫ x, Real.log (Y a x) ∂tiltLaw μ a s := by
  letI : IsProbabilityMeasure (tiltLaw μ a s) := checkedTiltProbability μ hμ ha
    (by linarith) hm
  have hk := checkedTiltKLReal μ hμ ha (by linarith) hm
  have hg := Gibbs.checkedGibbsReal μ (tiltLaw μ a s) hμ (checkedTiltUnitLaw μ hμ a s)
    ha hr₀ hr₁ hs.le hm.le hk.1
  rw [hk.2] at hg
  exact le_of_mul_le_mul_left hg (by linarith : 0 < s)

private theorem logMixNorm {a r x : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hx : 0 < Y a x) : ‖Real.log (factor a r x)‖ ≤ ‖Real.log (Y a x)‖ := by
  have hform : factor a r x = 1-r+r*Y a x := rfl
  rw [hform]
  have hp : 0 < 1-r+r*Y a x :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hr₁) (mul_nonneg hr₀ hx.le)
  rcases le_total 1 (Y a x) with hy | hy
  · have hlo : 1 ≤ 1-r+r*Y a x := by nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hy)]
    have hhi : 1-r+r*Y a x ≤ Y a x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr₁.le) (sub_nonneg.mpr hy)]
    rw [Real.norm_of_nonneg (Real.log_nonneg hlo), Real.norm_of_nonneg (Real.log_nonneg hy)]
    exact Real.log_le_log hp hhi
  · have hlo : Y a x ≤ 1-r+r*Y a x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr₁.le) (sub_nonneg.mpr hy)]
    have hhi : 1-r+r*Y a x ≤ 1 := by
      nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hy)]
    rw [Real.norm_of_nonpos (Real.log_nonpos hp.le hhi),
      Real.norm_of_nonpos (Real.log_nonpos hx.le hy)]
    exact neg_le_neg (Real.log_le_log hx hlo)

private noncomputable def endpointSeq (n : ℕ) : ℝ :=
  1 - 1 / ((n : ℝ) + 1)

private theorem endpointSeq_mem (n : ℕ) : endpointSeq n ∈ Ico 0 1 := by
  have hdenom : 0 < (n : ℝ) + 1 := by positivity
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_iff₀ hdenom).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨sub_nonneg.mpr hinv, sub_lt_self _ (div_pos zero_lt_one hdenom)⟩

private theorem endpointSeq_tendsto : Tendsto endpointSeq atTop (𝓝 1) := by
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  change Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
  simpa using hconst.sub tendsto_one_div_add_atTop_nhds_zero_nat

theorem checkedTiltLogLimit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < 1) (hs : 0 < s)
    (hm : moment μ a s 1 = 1) :
    Tendsto (fun n : ℕ ↦ ∫ x, Real.log (factor a (endpointSeq n) x) ∂tiltLaw μ a s)
      atTop (𝓝 (∫ x, Real.log (Y a x) ∂tiltLaw μ a s)) := by
  letI : IsProbabilityMeasure (tiltLaw μ a s) := checkedTiltProbability μ hμ ha hs.le hm
  have hq := checkedTiltUnitLaw μ hμ a s
  have hlog := checkedTiltLogIntegrable μ hμ ha hs hm
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖Real.log (Y a x)‖)
    (fun n ↦ ?_) hlog.norm (fun n ↦ ?_) ?_
  · exact (Gibbs.factorLog_integrable (tiltLaw μ a s) hq ha
      (endpointSeq_mem n).1 (endpointSeq_mem n).2).aestronglyMeasurable
  · filter_upwards [checkedTiltPositive μ hμ ha hs] with x hx
    exact logMixNorm (endpointSeq_mem n).1 (endpointSeq_mem n).2 hx
  · filter_upwards [checkedTiltPositive μ hμ ha hs] with x hx
    have hc : Continuous (fun r : ℝ ↦ factor a r x) := by unfold factor; fun_prop
    have hfac : Tendsto (fun n ↦ factor a (endpointSeq n) x) atTop (𝓝 (Y a x)) := by
      have h := (hc.continuousAt (x := 1)).tendsto.comp endpointSeq_tendsto
      simpa [factor, Y] using h
    exact (Real.continuousAt_log hx.ne').tendsto.comp hfac

theorem checkedTiltSup (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < 1) (hs : 1 < s)
    (hm : moment μ a s 1 = 1) :
    interiorLogSup (tiltLaw μ a s) a = ∫ x, Real.log (Y a x) ∂tiltLaw μ a s := by
  have hupper : ∀ z ∈ interiorLogScores (tiltLaw μ a s) a,
      z ≤ ∫ x, Real.log (Y a x) ∂tiltLaw μ a s := by
    rintro z ⟨r, hr, rfl⟩
    exact checkedTiltScoreUpper μ hμ ha hr.1 hr.2 hs hm
  have hbdd : BddAbove (interiorLogScores (tiltLaw μ a s) a) := ⟨_, hupper⟩
  have hne : (interiorLogScores (tiltLaw μ a s) a).Nonempty :=
    ⟨_, ⟨0, by norm_num, rfl⟩⟩
  apply le_antisymm (csSup_le hne hupper)
  apply le_of_tendsto' (checkedTiltLogLimit μ hμ ha (by linarith) hm)
  intro n
  exact le_csSup hbdd ⟨endpointSeq n, endpointSeq_mem n, rfl⟩

theorem checkedVariationalLower (μ q : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure q] (hμ : unitLaw μ) (hq : unitLaw q)
    {a s : ℝ} (ha : a < 1) (hs : 1 ≤ s) (hm : moment μ a s 1 ≤ 1)
    (hfinite : klDiv q μ ≠ ⊤) (hpositive : 0 < interiorLogSup q a) :
    s ≤ (klDiv q μ).toReal / interiorLogSup q a := by
  have hspos : 0 < s := by linarith
  have hne : (interiorLogScores q a).Nonempty := ⟨_, ⟨0, by norm_num, rfl⟩⟩
  have hupper : ∀ z ∈ interiorLogScores q a, z ≤ (klDiv q μ).toReal / s := by
    rintro z ⟨r, hr, rfl⟩
    apply (le_div_iff₀ hspos).mpr
    simpa only [mul_comm] using Gibbs.checkedGibbsReal μ q hμ hq ha hr.1 hr.2 hs hm hfinite
  have hsup : interiorLogSup q a ≤ (klDiv q μ).toReal / s := csSup_le hne hupper
  apply (le_div_iff₀ hpositive).mpr
  simpa only [mul_comm] using (le_div_iff₀ hspos).mp hsup

theorem checkedTiltVariationalRatio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hm : moment μ a s 1 = 1) :
    0 < interiorLogSup (tiltLaw μ a s) a ∧
      (klDiv (tiltLaw μ a s) μ).toReal / interiorLogSup (tiltLaw μ a s) a = s := by
  have ha1 := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  have hpos := checkedTiltLogPositive μ hμ ha hs hm
  rw [checkedTiltSup μ hμ ha1 hs hm,
    (checkedTiltKLReal μ hμ ha1 (by linarith) hm).2]
  exact ⟨hpos, mul_div_cancel_right₀ s hpos.ne'⟩

-- Every interior score is bounded above on a unit-support probability law.
theorem checkedInteriorScoresBdd (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (ha : a < 1) :
    BddAbove (interiorLogScores q a) := by
  let B := 1 / (1-a)
  have hB : 0 < B := div_pos zero_lt_one (sub_pos.mpr ha)
  refine ⟨Real.log (1+B), ?_⟩
  rintro z ⟨r, hr, rfl⟩
  have hlog := Gibbs.factorLog_integrable q hq ha hr.1 hr.2
  have hpoint : ∀ᵐ x ∂q, Real.log (factor a r x) ≤ Real.log (1+B) := by
    filter_upwards [hq] with x hx
    apply Real.log_le_log (Gibbs.factor_pos ha hr.1 hr.2 hx.2)
    have hy : Y a x ≤ B := div_le_div_of_nonneg_right (by linarith [hx.1]) (by linarith)
    change 1-r+r*Y a x ≤ 1+B
    have hmul := mul_le_mul_of_nonneg_left hy hr.1
    have hmul' : r * B ≤ B := by simpa using mul_le_mul_of_nonneg_right hr.2.le hB.le
    have hr0 := hr.1
    linarith
  simpa using integral_mono_ae hlog (integrable_const (Real.log (1+B))) hpoint

private theorem logSmallLower {z r : ℝ} (hz : -1 ≤ z)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1/2) :
    r*z - 2*(r*z)^2 ≤ Real.log (1+r*z) := by
  have hlow : 1/2 ≤ 1+r*z := by nlinarith [mul_nonneg hr₀ (by linarith : 0 ≤ z+1)]
  have hp : 0 < 1+r*z := by linarith
  have hinv : (1+r*z)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hbelow := Real.one_sub_inv_le_log_of_pos hp
  have heq : 1-(1+r*z)⁻¹ = r*z - (r*z)^2*(1+r*z)⁻¹ := by
    field_simp
    ring
  rw [heq] at hbelow
  have hsquare := mul_le_mul_of_nonneg_left hinv (sq_nonneg (r*z))
  nlinarith

-- The variational denominator is strictly positive at every mean below the target.
theorem checkedInteriorSupPositive (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (ha₀ : mean q < a) (ha₁ : a < 1) :
    0 < interiorLogSup q a := by
  let B := 1 + 1/(1-a)
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg zero_le_one (sub_nonneg.mpr ha₁.le))
  have hy : Integrable (Y a) q := by
    simpa [factor, Y] using Gibbs.factorPow_integrable q hq a 1 1 zero_le_one
  have hZ : Integrable (fun x ↦ Y a x - 1) q := hy.sub (integrable_const (1 : ℝ))
  let d := (∫ x, Y a x ∂q) - 1
  have hd : 0 < d := by
    have heq := Root.checkedEndpointOne q hq a
    rw [Root.checkedEndpoint] at heq
    simp only [Real.rpow_one] at heq
    change 0 < (∫ x, Y a x ∂q) - 1
    rw [heq]
    have hgt : 1 < (1-mean q)/(1-a) := by
      rw [lt_div_iff₀ (sub_pos.mpr ha₁)]
      linarith
    linarith
  let r := min (1/2) (d / (4*B^2))
  have hBsq : 0 < B^2 := by positivity
  have hrpos : 0 < r := lt_min (by norm_num) (div_pos hd (by positivity))
  have hrhalf : r ≤ 1/2 := min_le_left _ _
  have hr₁ : r < 1 := by linarith
  have hlog := Gibbs.factorLog_integrable q hq ha₁ hrpos.le hr₁
  have hpoint : ∀ᵐ x ∂q,
      r*(Y a x-1) - 2*r^2*B^2 ≤ Real.log (factor a r x) := by
    filter_upwards [hq] with x hx
    have hy0 : 0 ≤ Y a x := Y_nonneg ha₁ hx.2
    have hy1 : Y a x ≤ 1/(1-a) :=
      div_le_div_of_nonneg_right (by linarith [hx.1]) (by linarith)
    have hzabs : |Y a x-1| ≤ B := by
      unfold B
      rw [abs_le]
      have hpos : 0 < 1/(1-a) := div_pos zero_lt_one (sub_pos.mpr ha₁)
      constructor <;> linarith
    have hzsq : (Y a x-1)^2 ≤ B^2 := by
      have hz' := (abs_le.mp hzabs)
      nlinarith [mul_nonneg (sub_nonneg.mpr hz'.2)
        (by linarith [hz'.1] : 0 ≤ B + (Y a x-1))]
    have hineq := logSmallLower (z := Y a x-1) (by linarith) hrpos.le hrhalf
    have heq : factor a r x = 1+r*(Y a x-1) := by unfold factor Y; ring
    rw [← heq] at hineq
    nlinarith [mul_le_mul_of_nonneg_left hzsq (sq_nonneg r)]
  have hcomp := integral_mono_ae
    ((hZ.const_mul r).sub (integrable_const (2*r^2*B^2))) hlog hpoint
  change (∫ x, r*(Y a x-1) - 2*r^2*B^2 ∂q) ≤
    ∫ x, Real.log (factor a r x) ∂q at hcomp
  rw [integral_sub (hZ.const_mul r) (integrable_const (2*r^2*B^2)), integral_const_mul,
    integral_const, integral_sub hy (integrable_const (1:ℝ))] at hcomp
  simp at hcomp
  change r*d ≤ (∫ x, Real.log (factor a r x) ∂q) + 2*r^2*B^2 at hcomp
  have hcomp' : r*d - 2*r^2*B^2 ≤ ∫ x, Real.log (factor a r x) ∂q := by linarith
  have hrsmall : r ≤ d / (4*B^2) := min_le_right _ _
  have hrsmall' := (le_div_iff₀ (by positivity : 0 < 4*B^2)).mp hrsmall
  have hhalf : 0 < d - 2*r*B^2 := by linarith [show 0 < d from hd]
  have hlower : 0 < r*d - 2*r^2*B^2 := by nlinarith [mul_pos hrpos hhalf]
  exact (hlower.trans_le hcomp').trans_le
    (le_csSup (checkedInteriorScoresBdd q hq ha₁) ⟨r, ⟨hrpos.le, hr₁⟩, rfl⟩)

theorem checkedVariationalLowerOfMean (μ q : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure q] (hμ : unitLaw μ) (hq : unitLaw q)
    {a s : ℝ} (ha : a < 1) (hs : 1 ≤ s) (hm : moment μ a s 1 ≤ 1)
    (hmean : mean q < a) (hfinite : klDiv q μ ≠ ⊤) :
    s ≤ (klDiv q μ).toReal / interiorLogSup q a :=
  checkedVariationalLower μ q hμ hq ha hs hm hfinite (checkedInteriorSupPositive q hq hmean ha)

noncomputable def variationalRatio (μ q : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  klDiv q μ / ENNReal.ofReal (interiorLogSup q a)

noncomputable def variationalRatioSet (μ : Measure ℝ) (a : ℝ) : Set ℝ≥0∞ :=
  {z | ∃ q : Measure ℝ, IsProbabilityMeasure q ∧ unitLaw q ∧ mean q < a ∧
    z = variationalRatio μ q a}

theorem checkedExtendedVariationalLower (μ q : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure q] (hμ : unitLaw μ) (hq : unitLaw q)
    {a s : ℝ} (ha : a < 1) (hs : 1 ≤ s) (hm : moment μ a s 1 ≤ 1)
    (hmean : mean q < a) : ENNReal.ofReal s ≤ variationalRatio μ q a := by
  by_cases hf : klDiv q μ = ⊤
  · rw [variationalRatio, hf, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have h := checkedVariationalLowerOfMean μ q hμ hq ha hs hm hmean hf
  have hpos := checkedInteriorSupPositive q hq hmean ha
  have hl := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal hf] at hl

theorem checkedExtendedTiltRatio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hm : moment μ a s 1 = 1) :
    variationalRatio μ (tiltLaw μ a s) a = ENNReal.ofReal s := by
  have ha1 := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  have hpair := checkedTiltVariationalRatio μ hμ ha hs hm
  have hf := (checkedTiltKLReal μ hμ ha1 (by linarith) hm).1
  rw [variationalRatio, ← ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_div_of_pos hpair.1, hpair.2]

-- Infimum over every unit-support law strictly below the target mean, in the
-- interior variational representation. Singular and infinite-KL laws are included.
theorem checkedVariationalExponent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hm : moment μ a s 1 = 1) :
    sInf (variationalRatioSet μ a) = ENNReal.ofReal s := by
  have ha1 := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  apply le_antisymm
  · apply sInf_le
    exact ⟨tiltLaw μ a s, checkedTiltProbability μ hμ ha1 (by linarith) hm,
      checkedTiltUnitLaw μ hμ a s, checkedTiltMeanLt μ hμ ha hs hm,
      (checkedExtendedTiltRatio μ hμ ha hs hm).symm⟩
  · apply le_sInf
    rintro _ ⟨q, hqp, hq, hmean, rfl⟩
    letI : IsProbabilityMeasure q := hqp
    exact checkedExtendedVariationalLower μ q hμ hq ha1 hs.le hm.le hmean

end FrontierRL.Generic318.Tilt

namespace FrontierRL.Generic318.Identity

open MeasureTheory Real Set
open scoped ENNReal

noncomputable def invScore (q : Measure ℝ) (a r : ℝ) : ℝ :=
  ∫ x, (factor a r x)⁻¹ ∂q

noncomputable def invYScore (q : Measure ℝ) (a r : ℝ) : ℝ :=
  ∫ x, Y a x / factor a r x ∂q

noncomputable def slope (q : Measure ℝ) (a r : ℝ) : ℝ :=
  ∫ x, (Y a x - 1) / factor a r x ∂q

theorem factor_lb {a x r : ℝ} (ha : a < 1) (hx : x ≤ 1)
    (hr : 0 ≤ r) : 1 - r ≤ factor a r x := by
  unfold factor
  exact le_add_of_nonneg_right (mul_nonneg hr (Tilt.Y_nonneg ha hx))

theorem Y_ub {a x : ℝ} (ha : a < 1) (hx : 0 ≤ x) :
    Y a x ≤ 1 / (1-a) := by
  unfold Y
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem factor_ub {a x r : ℝ} (ha : a < 1) (hx : 0 ≤ x)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : factor a r x ≤ 1 + 1 / (1-a) := by
  have hY := Y_ub ha hx
  have h := mul_le_mul_of_nonneg_left hY hr₀
  have h' : r * (1 / (1-a)) ≤ 1 / (1-a) :=
    mul_le_of_le_one_left (div_nonneg zero_le_one (sub_nonneg.mpr ha.le)) hr₁
  unfold factor
  change 1-r+r*Y a x ≤ _
  linarith

theorem compact_integrable (q : Measure ℝ) [IsFiniteMeasure q] (hq : unitLaw q)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : Integrable f q := by
  have h : IntegrableOn f (Icc 0 1) q := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hq] at h

theorem inv_integrable (q : Measure ℝ) [IsFiniteMeasure q] (hq : unitLaw q)
    {a r : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Integrable (fun x ↦ (factor a r x)⁻¹) q := by
  apply compact_integrable q hq
  exact (Gibbs.continuous_factor a r).continuousOn.inv₀
    (fun x hx ↦ (Gibbs.factor_pos ha hr₀ hr₁ hx.2).ne')

theorem invY_integrable (q : Measure ℝ) [IsFiniteMeasure q] (hq : unitLaw q)
    {a r : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Integrable (fun x ↦ Y a x / factor a r x) q := by
  apply compact_integrable q hq
  exact (Tilt.continuousY a).continuousOn.div (Gibbs.continuous_factor a r).continuousOn
    (fun x hx ↦ (Gibbs.factor_pos ha hr₀ hr₁ hx.2).ne')

theorem slope_integrable (q : Measure ℝ) [IsFiniteMeasure q] (hq : unitLaw q)
    {a r : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Integrable (fun x ↦ (Y a x - 1) / factor a r x) q := by
  apply compact_integrable q hq
  exact ((Tilt.continuousY a).continuousOn.sub continuousOn_const).div
    (Gibbs.continuous_factor a r).continuousOn
    (fun x hx ↦ (Gibbs.factor_pos ha hr₀ hr₁ hx.2).ne')

theorem checkedReciprocalBalance (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a r : ℝ} (ha : a < 1) (h₀ : 0 ≤ r) (h₁ : r < 1) :
    0 ≤ invScore q a r ∧ 0 ≤ invYScore q a r ∧
    invYScore q a r = invScore q a r + slope q a r ∧
    (1-r) * invScore q a r + r * invYScore q a r = 1 := by
  have hA := inv_integrable q hq ha h₀ h₁
  have hB := invY_integrable q hq ha h₀ h₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [hq] with x hx
    exact inv_nonneg.mpr (Gibbs.factor_pos ha h₀ h₁ hx.2).le
  · apply integral_nonneg_of_ae
    filter_upwards [hq] with x hx
    exact div_nonneg (Tilt.Y_nonneg ha hx.2) (Gibbs.factor_pos ha h₀ h₁ hx.2).le
  · have hs : (fun x ↦ (Y a x - 1) / factor a r x) =
        fun x ↦ Y a x / factor a r x - (factor a r x)⁻¹ := by
      funext x
      rw [sub_div, one_div]
    unfold slope invYScore invScore
    rw [hs, integral_sub hB hA]
    ring
  · unfold invScore invYScore
    rw [← integral_const_mul, ← integral_const_mul]
    rw [← integral_add (hA.const_mul (1-r)) (hB.const_mul r)]
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂q := by
        apply integral_congr_ae
        filter_upwards [hq] with x hx
        have hf := (Gibbs.factor_pos ha h₀ h₁ hx.2).ne'
        have hfac : factor a r x = 1-r+r*Y a x := rfl
        field_simp [hf]
        rw [hfac]
      _ = 1 := by simp

theorem slope_at_zero (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (ha : a < 1) (hm : mean q < a) :
    0 < slope q a 0 := by
  have hY := compact_integrable q hq (Tilt.continuousY a).continuousOn
  have hE : (∫ x, Y a x ∂q) = (1 - mean q)/(1-a) := by
    simpa [moment, factor, Y] using Root.checkedEndpointOne q hq a
  unfold slope
  simp only [factor, sub_zero, zero_mul, add_zero, div_one]
  rw [integral_sub hY (integrable_const 1), hE, integral_const]
  simp
  apply (lt_div_iff₀ (sub_pos.mpr ha)).mpr
  linarith

theorem slope_continuousOn (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    ContinuousOn (slope q a) (Icc 0 b) := by
  apply continuousOn_of_dominated (bound := fun _ : ℝ ↦ (1 + 1/(1-a))/(1-b))
  · intro r hr
    exact (slope_integrable q hq ha hr.1 (hr.2.trans_lt hb)).aestronglyMeasurable
  · intro r hr
    filter_upwards [hq] with x hx
    have hy₀ := Tilt.Y_nonneg ha hx.2
    have hy₁ := Y_ub ha hx.1
    have hg := factor_lb ha hx.2 hr.1
    have hgf := hg.trans' (show 1-b ≤ 1-r by linarith [hr.2])
    have hp := hgf.trans_lt' (sub_pos.mpr hb)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le |>.trans
    · exact div_le_div_of_nonneg_left (add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr ha.le))) (sub_pos.mpr hb) hgf
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact integrable_const _
  · filter_upwards [hq] with x hx
    apply continuousOn_const.div
    · unfold factor
      fun_prop
    · exact fun r hr ↦ (Gibbs.factor_pos ha hr.1 (hr.2.trans_lt hb) hx.2).ne'

end FrontierRL.Generic318.Identity
namespace FrontierRL.Generic318.Identity

open MeasureTheory Real Set InformationTheory
open scoped ENNReal

noncomputable def recipWeight (a r c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c / factor a r x)

noncomputable def recipPart (q : Measure ℝ) (a r c : ℝ) : Measure ℝ :=
  q.withDensity (recipWeight a r c)

noncomputable def recipLaw (q : Measure ℝ) (a r c : ℝ) : Measure ℝ :=
  recipPart q a r c + (1 - recipPart q a r c univ) • Measure.dirac 1

theorem recipWeight_meas (a r c : ℝ) : Measurable (recipWeight a r c) :=
  (measurable_const.div (Gibbs.continuous_factor a r).measurable).ennreal_ofReal

theorem recipWeight_pos (q : Measure ℝ) (hq : unitLaw q)
    {a r c : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hc : 0 < c) :
    ∀ᵐ x ∂q, 0 < recipWeight a r c x := by
  filter_upwards [hq] with x hx
  exact ENNReal.ofReal_pos.mpr (div_pos hc (Gibbs.factor_pos ha hr₀ hr₁ hx.2))

theorem recipPart_mass (q : Measure ℝ) [IsProbabilityMeasure q] (hq : unitLaw q)
    {a r c : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hc : 0 < c) :
    recipPart q a r c univ = ENNReal.ofReal (c * invScore q a r) := by
  have hi := (inv_integrable q hq ha hr₀ hr₁).const_mul c
  rw [recipPart, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold recipWeight
  simp only [div_eq_mul_inv]
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_const_mul]
  · rfl
  · filter_upwards [hq] with x hx
    exact mul_nonneg hc.le (inv_nonneg.mpr (Gibbs.factor_pos ha hr₀ hr₁ hx.2).le)

theorem recipPart_ac (q : Measure ℝ) (a r c : ℝ) : recipPart q a r c ≪ q :=
  withDensity_absolutelyContinuous q (recipWeight a r c)

theorem recipLaw_le (q : Measure ℝ) (a r c : ℝ) :
    recipPart q a r c ≤ recipLaw q a r c := by
  unfold recipLaw
  exact le_add_of_nonneg_right bot_le

theorem checkedReciprocalProbability (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a r c : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hc : 0 < c) (hA : c * invScore q a r ≤ 1) :
    IsProbabilityMeasure (recipLaw q a r c) := by
  have hm := recipPart_mass q hq ha hr₀ hr₁ hc
  have hle : recipPart q a r c univ ≤ 1 := by
    rw [hm]
    exact ENNReal.ofReal_le_one.mpr hA
  refine ⟨?_⟩
  unfold recipLaw
  rw [Measure.add_apply, Measure.smul_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ (1 : ℝ)), smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le hle

theorem checkedReciprocalUnitLaw (q : Measure ℝ) (hq : unitLaw q) (a r c : ℝ) :
    unitLaw (recipLaw q a r c) := by
  unfold unitLaw recipLaw
  rw [ae_add_measure_iff]
  refine ⟨(recipPart_ac q a r c).ae_le hq, ?_⟩
  apply Measure.ae_smul_measure _ _
  simp

theorem checkedReciprocalFeasible (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a r c : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hc : 0 < c) (hA : c * invScore q a r ≤ 1) (hB : c * invYScore q a r ≤ 1) :
    a ≤ mean (recipLaw q a r c) := by
  let β := recipPart q a r c
  let ν := recipLaw q a r c
  have hβq := recipPart_ac q a r c
  have hν := checkedReciprocalUnitLaw q hq a r c
  letI : IsProbabilityMeasure ν := checkedReciprocalProbability q hq ha hr₀ hr₁ hc hA
  haveI : IsFiniteMeasure β := ⟨(lt_of_le_of_lt (recipLaw_le q a r c univ)
    (measure_lt_top ν univ))⟩
  have hβI := compact_integrable β (hβq.ae_le hq) (Tilt.continuousY a).continuousOn
  have hδI : Integrable (Y a) ((1 - β univ) • Measure.dirac 1) := by
    apply Integrable.smul_measure (integrable_dirac (by simp [Y]))
    simp
  have hweighted : (∫ x, Y a x ∂β) = c * invYScore q a r := by
    unfold β recipPart
    rw [integral_withDensity_eq_integral_toReal_smul (recipWeight_meas a r c)]
    · unfold invYScore
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      rw [recipWeight, ENNReal.toReal_ofReal (div_nonneg hc.le
        (Gibbs.factor_pos ha hr₀ hr₁ hx.2).le), smul_eq_mul]
      ring
    · exact ae_of_all _ (fun x ↦ ENNReal.ofReal_lt_top)
  have hY : (∫ x, Y a x ∂ν) ≤ 1 := by
    change (∫ x, Y a x ∂(β + (1 - β univ) • Measure.dirac 1)) ≤ 1
    rw [integral_add_measure hβI hδI, integral_smul_measure, integral_dirac,
      hweighted]
    simpa [Y] using hB
  have hEq := Root.checkedEndpointOne ν hν a
  rw [Root.checkedEndpoint, show (fun x ↦ Y a x ^ (1:ℝ)) = Y a by
    funext x; rw [Real.rpow_one]] at hEq
  rw [hEq, div_le_iff₀ (sub_pos.mpr ha)] at hY
  linarith

end FrontierRL.Generic318.Identity
namespace FrontierRL.Generic318.Identity

open MeasureTheory Real Set InformationTheory
open scoped ENNReal

theorem llr_integrable_of_rn_upper (q ν : Measure ℝ)
    [IsProbabilityMeasure q] [IsProbabilityMeasure ν] (hac : q ≪ ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hup : ∀ᵐ x ∂q, (q.rnDeriv ν x).toReal ≤ C) :
    Integrable (llr q ν) q := by
  have hup' : ∀ᵐ x ∂ν, (q.rnDeriv ν x).toReal ≤ C := by
    have hwd : ∀ᵐ x ∂ν.withDensity (q.rnDeriv ν), (q.rnDeriv ν x).toReal ≤ C := by
      rwa [Measure.withDensity_rnDeriv_eq _ _ hac]
    rw [ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hwd
    filter_upwards [hwd] with x hx
    by_cases hz : q.rnDeriv ν x = 0
    · simpa [hz] using hC
    · exact hx hz
  obtain ⟨z, _, hz⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C)).exists_isMaxOn
    (nonempty_Icc.mpr hC) (continuous_norm.comp continuous_klFun).continuousOn
  apply (integrable_klFun_rnDeriv_iff hac).mp
  refine Integrable.of_bound ((measurable_klFun.comp (ENNReal.measurable_toReal.comp
    (Measure.measurable_rnDeriv _ _))).aestronglyMeasurable) ‖klFun z‖ ?_
  filter_upwards [hup'] with x hx
  exact hz ⟨ENNReal.toReal_nonneg, hx⟩

theorem checkedReciprocalKL (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a r c : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hc : 0 < c) (hA : c * invScore q a r ≤ 1) :
    klDiv q (recipLaw q a r c) ≤
      ENNReal.ofReal ((∫ x, Real.log (factor a r x) ∂q) - Real.log c) := by
  let β := recipPart q a r c
  let ν := recipLaw q a r c
  letI : IsProbabilityMeasure ν := checkedReciprocalProbability q hq ha hr₀ hr₁ hc hA
  have hle : β ≤ ν := recipLaw_le q a r c
  letI : IsFiniteMeasure β := ⟨lt_of_le_of_lt (hle univ) (measure_lt_top ν univ)⟩
  have hqβ : q ≪ β := by
    apply withDensity_absolutelyContinuous' (recipWeight_meas a r c).aemeasurable
    exact (recipWeight_pos q hq ha hr₀ hr₁ hc).mono (fun _ hx ↦ hx.ne')
  have hqν := hqβ.trans hle.absolutelyContinuous
  have hRN : ∀ᵐ x ∂q, (q.rnDeriv β x).toReal = factor a r x / c := by
    have hinv := Measure.inv_rnDeriv' hqβ
    have hden : β.rnDeriv q =ᵐ[q] recipWeight a r c :=
      Measure.rnDeriv_withDensity q (recipWeight_meas a r c)
    filter_upwards [hq, hinv, hden] with x hx hi hd
    have hg := Gibbs.factor_pos ha hr₀ hr₁ hx.2
    rw [Pi.inv_apply, hd] at hi
    rw [← hi, ENNReal.toReal_inv, recipWeight, ENNReal.toReal_ofReal (div_nonneg hc.le hg.le)]
    exact inv_div c (factor a r x)
  have hRNup : ∀ᵐ x ∂q, (q.rnDeriv ν x).toReal ≤ factor a r x / c := by
    have hchain := hqν.ae_le (Measure.rnDeriv_mul_rnDeriv hqβ (κ := ν))
    have hsmall := hqν.ae_le (Measure.rnDeriv_le_one_of_le hle)
    filter_upwards [hchain, hsmall, hRN] with x hch hsm hqβ'
    rw [← hch, Pi.mul_apply, ENNReal.toReal_mul, hqβ']
    exact mul_le_of_le_one_right (by rw [← hqβ']; exact ENNReal.toReal_nonneg)
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hsm)
  have hRNbound : ∀ᵐ x ∂q, (q.rnDeriv ν x).toReal ≤ (1+1/(1-a))/c := by
    filter_upwards [hq, hRNup] with x hx hu
    exact hu.trans (div_le_div_of_nonneg_right (factor_ub ha hx.1 hr₀ hr₁.le) hc.le)
  have hC : 0 ≤ (1+1/(1-a))/c := by
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one
      (sub_nonneg.mpr ha.le))) hc.le
  have hI := llr_integrable_of_rn_upper q ν hqν hC hRNbound
  have hlogup : ∀ᵐ x ∂q, llr q ν x ≤ Real.log (factor a r x) - Real.log c := by
    have hqtop := hqν.ae_le (Measure.rnDeriv_ne_top q ν)
    filter_upwards [hq, Measure.rnDeriv_pos hqν, hqtop, hRNup] with x hx hpos htop hu
    have hz := ENNReal.toReal_pos hpos.ne' htop
    have hh := Real.log_le_log hz hu
    simpa [llr, Real.log_div (Gibbs.factor_pos ha hr₀ hr₁ hx.2).ne' hc.ne'] using hh
  have hup := integral_mono_ae hI
    ((Gibbs.factorLog_integrable q hq ha hr₀ hr₁).sub (integrable_const (Real.log c))) hlogup
  change _ ≤ ∫ x, Real.log (factor a r x) - Real.log c ∂q at hup
  rw [integral_sub (Gibbs.factorLog_integrable q hq ha hr₀ hr₁) (integrable_const _),
    integral_const] at hup
  change klDiv q ν ≤ _
  rw [klDiv_of_ac_of_integrable hqν hI]
  apply ENNReal.ofReal_le_ofReal
  simpa [measureReal_def] using hup

end FrontierRL.Generic318.Identity

namespace FrontierRL.Generic318.Identity

open MeasureTheory Real Set InformationTheory Filter
open scoped ENNReal Topology

noncomputable def actualKLinf (q : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    unitLaw ν ∧ a ≤ mean ν ∧ d = klDiv q ν}

theorem score_le_sup (q : Measure ℝ) [IsProbabilityMeasure q] (hq : unitLaw q)
    {a r : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∫ x, Real.log (factor a r x) ∂q) ≤ Tilt.interiorLogSup q a :=
  le_csSup (Tilt.checkedInteriorScoresBdd q hq ha) ⟨r, ⟨hr₀, hr₁⟩, rfl⟩

theorem checkedKLinfLower (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (ha : a < 1) :
    ENNReal.ofReal (Tilt.interiorLogSup q a) ≤ actualKLinf q a := by
  unfold actualKLinf
  apply le_sInf
  rintro _ ⟨ν, hνprob, hν, hm, rfl⟩
  letI := hνprob
  by_cases htop : klDiv q ν = ⊤
  · simp [htop]
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  apply csSup_le
  · exact ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    have h := Gibbs.checkedGibbsMean ν q hν hq ha hr.1 hr.2 hm
    have hmono := ENNReal.toReal_mono htop h
    by_cases hn : 0 ≤ ∫ x, Real.log (factor a r x) ∂q
    · simpa [ENNReal.toReal_ofReal hn] using hmono
    · exact (le_of_not_ge hn).trans ENNReal.toReal_nonneg

theorem checkedKLinfCandidate (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a r c : ℝ} (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hc : 0 < c) (hA : c * invScore q a r ≤ 1) (hB : c * invYScore q a r ≤ 1) :
    actualKLinf q a ≤ ENNReal.ofReal
      (Tilt.interiorLogSup q a - Real.log c) := by
  calc
    _ ≤ klDiv q (recipLaw q a r c) := by
      apply sInf_le
      exact ⟨recipLaw q a r c, checkedReciprocalProbability q hq ha hr₀ hr₁ hc hA,
        checkedReciprocalUnitLaw q hq a r c,
        checkedReciprocalFeasible q hq ha hr₀ hr₁ hc hA hB, rfl⟩
    _ ≤ ENNReal.ofReal ((∫ x, Real.log (factor a r x) ∂q) - Real.log c) :=
      checkedReciprocalKL q hq ha hr₀ hr₁ hc hA
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sub_le_sub_right (score_le_sup q hq ha hr₀ hr₁) _)

theorem slope_positive_of_no_zero (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (ha : a < 1) (hm : mean q < a)
    (hn : ¬ ∃ r ∈ Ioo (0:ℝ) 1, slope q a r = 0) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < slope q a r := by
  have h0 := slope_at_zero q hq ha hm
  by_contra! hnonpos
  have hcont := slope_continuousOn q hq ha hr.2
  have himage := intermediate_value_Icc' hr.1.le hcont
    (show (0 : ℝ) ∈ Icc (slope q a r) (slope q a 0) from ⟨hnonpos, h0.le⟩)
  obtain ⟨t, ht, htzero⟩ := himage
  have htpos : 0 < t := by
    rcases ht.1.eq_or_lt with hh | hh
    · rw [← hh] at htzero
      exact False.elim (h0.ne' htzero)
    · exact hh
  exact hn ⟨t, ⟨htpos, ht.2.trans_lt hr.2⟩, htzero⟩

-- The reverse variational inequality, including the boundary optimizer.
-- Reciprocal densities at r tending to one are normalized by adding mass at one.
theorem checkedKLinfUpper (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (ha : a < 1) :
    actualKLinf q a ≤ ENNReal.ofReal (Tilt.interiorLogSup q a) := by
  by_cases hm : a ≤ mean q
  · have h : actualKLinf q a ≤ klDiv q q :=
      sInf_le ⟨q, inferInstance, hq, hm, rfl⟩
    simpa using h.trans (show klDiv q q ≤ ENNReal.ofReal (Tilt.interiorLogSup q a) by simp)
  have hm' : mean q < a := lt_of_not_ge hm
  by_cases hz : ∃ r ∈ Ioo (0:ℝ) 1, slope q a r = 0
  · obtain ⟨r, hr, hrzero⟩ := hz
    obtain ⟨_, _, hAB, hbal⟩ := checkedReciprocalBalance q hq ha hr.1.le hr.2
    rw [hrzero, add_zero] at hAB
    rw [hAB] at hbal
    have hA : invScore q a r = 1 := by linarith
    have hB : invYScore q a r = 1 := hAB.trans hA
    simpa using checkedKLinfCandidate q hq ha hr.1.le hr.2 zero_lt_one
      (by simp [hA]) (by simp [hB])
  · have hbound (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
        actualKLinf q a ≤ ENNReal.ofReal (Tilt.interiorLogSup q a - Real.log r) := by
      have hp := slope_positive_of_no_zero q hq ha hm' hz hr
      obtain ⟨hAn, _, hAB, hbal⟩ :=
        checkedReciprocalBalance q hq ha hr.1.le hr.2
      have hA₁ : invScore q a r ≤ 1 := by
        have hh : 0 ≤ r * slope q a r := mul_nonneg hr.1.le hp.le
        rw [hAB] at hbal
        linarith
      have hA : r * invScore q a r ≤ 1 :=
        (mul_le_of_le_one_left hAn hr.2.le).trans hA₁
      have hB : r * invYScore q a r ≤ 1 :=
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hr.2.le) hAn)).trans_eq hbal
      exact checkedKLinfCandidate q hq ha hr.1.le hr.2 hr.1 hA hB
    let t (n : ℕ) : ℝ := 1 - 1/((n:ℝ)+2)
    have ht (n : ℕ) : t n ∈ Ioo (0:ℝ) 1 := by
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      have hp : 0 < (n:ℝ)+2 := by linarith
      have hl : 1 / ((n:ℝ)+2) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
      have hh : 0 < 1 / ((n:ℝ)+2) := div_pos zero_lt_one hp
      exact ⟨by unfold t; linarith, by unfold t; linarith⟩
    have htlim : Tendsto t atTop (𝓝 1) := by
      have hshift := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have hshift' : Tendsto (fun n : ℕ ↦ 1 / ((n:ℝ)+2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using hshift
      simpa [t] using tendsto_const_nhds.sub hshift'
    have hloglim : Tendsto (fun n ↦ Real.log (t n)) atTop (𝓝 0) := by
      simpa using (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp htlim
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal
        (Tilt.interiorLogSup q a - Real.log (t n))) atTop
        (𝓝 (ENNReal.ofReal (Tilt.interiorLogSup q a))) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hloglim)
    exact ge_of_tendsto' hlim (fun n ↦ hbound (t n) (ht n))

-- General reverse-KL infimum over probability laws on the unit interval with
-- mean at least the target, equal to the supremum of interior log scores.
theorem checkedKLinfIdentity (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (ha : a < 1) :
    actualKLinf q a = ENNReal.ofReal (Tilt.interiorLogSup q a) :=
  le_antisymm (checkedKLinfUpper q hq ha) (checkedKLinfLower q hq ha)

end FrontierRL.Generic318.Identity
namespace FrontierRL.Generic318.Identity

open MeasureTheory Real Set InformationTheory
open scoped ENNReal

-- The expression from the question, using Mathlib KL divergence and the
-- infimum over the entire unit-support model class in the denominator.
noncomputable def actualExponent (μ : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  sInf {z : ℝ≥0∞ | ∃ q : Measure ℝ, IsProbabilityMeasure q ∧
    unitLaw q ∧ mean q < a ∧ z = klDiv q μ / actualKLinf q a}

theorem checkedActualKLinfFinitePositive (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (ha : a < 1) (hm : mean q < a) :
    0 < actualKLinf q a ∧ actualKLinf q a < ⊤ := by
  rw [checkedKLinfIdentity q hq ha]
  exact ⟨ENNReal.ofReal_pos.mpr (Tilt.checkedInteriorSupPositive q hq hm ha),
    ENNReal.ofReal_lt_top⟩

theorem checkedActualExponent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hm : moment μ a s 1 = 1) :
    actualExponent μ a = ENNReal.ofReal s := by
  have ha1 := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  have hset : {z : ℝ≥0∞ | ∃ q : Measure ℝ, IsProbabilityMeasure q ∧
      unitLaw q ∧ mean q < a ∧ z = klDiv q μ / actualKLinf q a} =
      Tilt.variationalRatioSet μ a := by
    ext z
    constructor
    · rintro ⟨q, hqp, hq, hmean, rfl⟩
      letI := hqp
      refine ⟨q, hqp, hq, hmean, ?_⟩
      rw [Tilt.variationalRatio, checkedKLinfIdentity q hq ha1]
    · rintro ⟨q, hqp, hq, hmean, rfl⟩
      letI := hqp
      refine ⟨q, hqp, hq, hmean, ?_⟩
      rw [Tilt.variationalRatio, checkedKLinfIdentity q hq ha1]
  rw [actualExponent, hset]
  exact Tilt.checkedVariationalExponent μ hμ ha hs hm

theorem checkedActualExponentInfinite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a : ℝ} (ha : a < mean μ) (hn : μ (Iio a) = 0) :
    actualExponent μ a = ⊤ := by
  have ha1 := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  have hμa : ∀ᵐ x ∂μ, a ≤ x := by
    rw [ae_iff]
    simpa only [not_le, Iio] using hn
  apply top_unique
  unfold actualExponent
  apply le_sInf
  rintro _ ⟨q, hqp, hq, hmean, rfl⟩
  letI := hqp
  have hnac : ¬ q ≪ μ := by
    intro hac
    have hqa := hac.ae_le hμa
    have hI : Integrable (fun x : ℝ ↦ x) q :=
      compact_integrable q hq continuous_id.continuousOn
    have hcomp := integral_mono_ae (integrable_const a) hI hqa
    have hmean' : a ≤ mean q := by simpa [mean] using hcomp
    exact (not_le_of_gt hmean) hmean'
  rw [klDiv_of_not_ac hnac, ENNReal.top_div_of_ne_top]
  exact (checkedActualKLinfFinitePositive q hq ha1 hmean).2.ne

end FrontierRL.Generic318.Identity
namespace FrontierRL.Generic318.Identity

open MeasureTheory Real Set Finset
open scoped ENNReal

noncomputable def empiricalLaw {k : ℕ} (values : Fin k → ℝ) : Measure ℝ :=
  (k : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (values i)

theorem empirical_probability {k : ℕ} (hk : 0 < k) (values : Fin k → ℝ) :
    IsProbabilityMeasure (empiricalLaw values) := by
  refine ⟨?_⟩
  unfold empiricalLaw
  simp [Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel, hk.ne']

theorem empirical_unitLaw {k : ℕ} (values : Fin k → ℝ)
    (hv : ∀ i, values i ∈ Icc (0:ℝ) 1) : unitLaw (empiricalLaw values) := by
  unfold empiricalLaw unitLaw
  apply Measure.ae_smul_measure _ _
  rw [ae_iff, Measure.finset_sum_apply]
  exact Finset.sum_eq_zero (fun i _ ↦ by
    rw [Measure.dirac_apply' _ (by
      exact measurableSet_Icc.compl : MeasurableSet {x : ℝ | x ∉ Icc (0:ℝ) 1})]
    simp
    exact hv i)

theorem empirical_integral {k : ℕ} (values : Fin k → ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂empiricalLaw values) = (∑ i, f (values i))/(k:ℝ) := by
  unfold empiricalLaw
  rw [integral_smul_measure, integral_finset_sum_measure]
  · simp [integral_dirac, div_eq_mul_inv, mul_comm]
  · exact fun i _ ↦ integrable_dirac (by simp)

def sumScores {k : ℕ} (values : Fin k → ℝ) (a : ℝ) : Set ℝ :=
  {v | ∃ r ∈ Ico (0:ℝ) 1, v = ∑ i, Real.log (factor a r (values i))}

theorem checkedEmpiricalKLinf {k : ℕ} (hk : 0 < k) (values : Fin k → ℝ)
    (hv : ∀ i, values i ∈ Icc (0:ℝ) 1) {a : ℝ} (ha : a < 1) :
    actualKLinf (empiricalLaw values) a = ENNReal.ofReal (sSup (sumScores values a)/(k:ℝ)) := by
  let q := empiricalLaw values
  letI : IsProbabilityMeasure q := empirical_probability hk values
  have hq := empirical_unitLaw values hv
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hne : (sumScores values a).Nonempty := ⟨0, 0, ⟨le_rfl, zero_lt_one⟩, by simp [factor]⟩
  have hupper : ∀ z ∈ sumScores values a, z ≤ (k:ℝ)*Tilt.interiorLogSup q a := by
    rintro _ ⟨r, hr, rfl⟩
    have h := score_le_sup q hq ha hr.1 hr.2
    change (∫ x, Real.log (factor a r x) ∂empiricalLaw values) ≤ _ at h
    rw [empirical_integral] at h
    simpa [mul_comm] using (div_le_iff₀ hk').mp h
  have hBdd : BddAbove (sumScores values a) :=
    ⟨(k:ℝ)*Tilt.interiorLogSup q a, hupper⟩
  have hscaled : sSup (sumScores values a) / (k:ℝ) = Tilt.interiorLogSup q a := by
    apply le_antisymm
    · apply (div_le_iff₀ hk').mpr
      simpa [mul_comm] using csSup_le hne hupper
    · apply csSup_le
      · exact ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
      · rintro _ ⟨r, hr, rfl⟩
        change (∫ x, Real.log (factor a r x) ∂empiricalLaw values) ≤ _
        rw [empirical_integral]
        exact div_le_div_of_nonneg_right (le_csSup hBdd ⟨r, hr, rfl⟩) hk'.le
  rw [hscaled]
  exact checkedKLinfIdentity q hq ha

end FrontierRL.Generic318.Identity
namespace FrontierRL.Generic318.Identity

open MeasureTheory Real InformationTheory Set
open scoped ENNReal

theorem checkedActualKLinfZero (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) {a : ℝ} (hm : a ≤ mean q) : actualKLinf q a = 0 := by
  apply le_antisymm _ bot_le
  exact (show actualKLinf q a ≤ klDiv q q from
    sInf_le ⟨q, inferInstance, hq, hm, rfl⟩).trans_eq (klDiv_self q)

theorem ae_one_of_mean_one (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) (hm : 1 ≤ mean q) :
    ∀ᵐ x ∂q, x = 1 := by
  have hI : Integrable (fun x : ℝ ↦ x) q :=
    compact_integrable q hq continuous_id.continuousOn
  have hn : 0 ≤ᵐ[q] (fun x : ℝ ↦ 1-x) := by
    filter_upwards [hq] with x hx
    exact sub_nonneg.mpr hx.2
  have hz : (∫ x, 1-x ∂q) = 0 := by
    rw [integral_sub (integrable_const _) hI, integral_const]
    simp
    have hmean := Root.checkedMeanLeOne q hq
    change 1 - mean q = 0
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn
    ((integrable_const 1).sub hI)).mp hz
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx |>.symm

theorem checkedActualKLinfAtOne (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) :
    actualKLinf q 1 = if mean q = 1 then 0 else ⊤ := by
  split_ifs with hm
  · exact checkedActualKLinfZero q hq hm.ge
  · apply top_unique
    unfold actualKLinf
    apply le_sInf
    rintro _ ⟨ν, hvp, hv, hvmean, rfl⟩
    letI := hvp
    have hnac : ¬ q ≪ ν := by
      intro h
      have hqone := h.ae_le (ae_one_of_mean_one ν hv hvmean)
      apply hm
      unfold mean
      rw [integral_congr_ae hqone]
      simp
    rw [klDiv_of_not_ac hnac]

-- At a finite nonnegative budget, threshold one is feasible exactly when
-- all interior mean thresholds are already feasible by the mean constraint.
theorem checkedOneEndpointFeasible (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : unitLaw q) (budget : ℝ≥0∞) (hB : budget < ⊤) :
    actualKLinf q 1 ≤ budget ↔ mean q = 1 := by
  rw [checkedActualKLinfAtOne q hq]
  split_ifs with hm
  · simp [hm]
  · exact ⟨fun h ↦ (not_le_of_gt hB h).elim, fun h ↦ False.elim (hm h)⟩

end FrontierRL.Generic318.Identity

namespace FrontierRL.Generic318.Crossing

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*}

attribute [local instance] Classical.propDecidable

noncomputable def pathWealth (w : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  wealth (fun i => w i ω) k

def hit (w : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ k ≤ n, b < pathWealth w k ω}

noncomputable def stoppedPower (w : ℕ → Ω → ℝ) (b s : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun ω =>
      if ω ∈ hit w b n then stoppedPower w b s n ω
      else pathWealth w (n+1) ω ^ s

noncomputable def activePower (w : ℕ → Ω → ℝ) (b s : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if ω ∈ hit w b n then 0 else pathWealth w n ω ^ s

@[simp] theorem pathWealth_zero (w : ℕ → Ω → ℝ) (ω : Ω) :
    pathWealth w 0 ω = 1 := by
  simp [pathWealth, wealth]

theorem pathWealth_succ (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    pathWealth w (n+1) ω = pathWealth w n ω * w n ω := by
  simp [pathWealth, wealth, Finset.prod_range_succ]

theorem pathWealth_nonneg (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hw : ∀ i, 0 ≤ w i ω) : 0 ≤ pathWealth w n ω := by
  unfold pathWealth wealth
  exact Finset.prod_nonneg (fun i _ => hw i)

theorem hit_succ_iff (w : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω) :
    ω ∈ hit w b (n+1) ↔ ω ∈ hit w b n ∨ b < pathWealth w (n+1) ω := by
  change (∃ k ≤ n+1, b < pathWealth w k ω) ↔ _
  constructor
  · rintro ⟨k,hk,h⟩
    by_cases hkn : k ≤ n
    · exact Or.inl ⟨k,hkn,h⟩
    · have : k = n+1 := by omega
      exact Or.inr (this ▸ h)
  · rintro (⟨k,hk,h⟩ | h)
    · exact ⟨k, by omega, h⟩
    · exact ⟨n+1, le_rfl, h⟩

theorem absent_le (w : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω)
    (h : ω ∉ hit w b n) : pathWealth w n ω ≤ b := by
  exact le_of_not_gt (fun hgt => h ⟨n,le_rfl,hgt⟩)

theorem stoppedPower_absent (w : ℕ → Ω → ℝ) (b s : ℝ) (n : ℕ) (ω : Ω)
    (h : ω ∉ hit w b n) :
    stoppedPower w b s n ω = pathWealth w n ω ^ s := by
  cases n with
  | zero => simp [stoppedPower]
  | succ n =>
    have hprev : ω ∉ hit w b n := by
      intro hprev
      exact h ((hit_succ_iff w b n ω).2 (Or.inl hprev))
    simp [stoppedPower, hprev]

theorem stoppedPower_nonneg (w : ℕ → Ω → ℝ) (b s : ℝ) (n : ℕ) (ω : Ω)
    (hw : ∀ i, 0 ≤ w i ω) : 0 ≤ stoppedPower w b s n ω := by
  induction n with
  | zero => simp [stoppedPower]
  | succ n ih =>
    by_cases h : ω ∈ hit w b n
    · simpa [stoppedPower,h] using ih
    · simp only [stoppedPower, if_neg h]
      exact Real.rpow_nonneg (pathWealth_nonneg w (n+1) ω hw) _

theorem stoppedPower_hit_le (w : ℕ → Ω → ℝ) (b H s : ℝ) (n : ℕ) (ω : Ω)
    (hb : 1 < b) (hs : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H) (h : ω ∈ hit w b n) :
    stoppedPower w b s n ω ≤ (H*b) ^ s := by
  induction n with
  | zero =>
    obtain ⟨k,hk,hk'⟩ := h
    have hk0 : k = 0 := by omega
    rw [hk0, pathWealth_zero] at hk'
    linarith
  | succ n ih =>
    by_cases hprev : ω ∈ hit w b n
    · simpa [stoppedPower,hprev] using (ih hprev)
    · have hle := absent_le w b n ω hprev
      have hp : 0 ≤ pathWealth w n ω :=
        pathWealth_nonneg w n ω (fun i => (hw i).1)
      have hn : 0 ≤ pathWealth w (n+1) ω :=
        pathWealth_nonneg w (n+1) ω (fun i => (hw i).1)
      have hm : pathWealth w (n+1) ω ≤ H*b := by
        rw [pathWealth_succ, mul_comm H b]
        exact mul_le_mul hle (hw n).2 (hw n).1 (by linarith)
      simp only [stoppedPower, if_neg hprev]
      exact Real.rpow_le_rpow hn hm hs

variable [MeasurableSpace Ω]

theorem measurable_pathWealth (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (n : ℕ) : Measurable (pathWealth w n) := by
  exact Finset.measurable_fun_prod (range n) (fun i _ => hw i)

theorem measurableSet_hit (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (b : ℝ) (n : ℕ) : MeasurableSet (hit w b n) := by
  have heq : hit w b n = ⋃ k : {k : ℕ // k ≤ n}, {ω | b < pathWealth w k ω} := by
    ext ω
    simp only [hit, Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists]
    constructor <;> intro h <;> obtain ⟨k,hk,hv⟩ := h <;> exact ⟨k,hk,hv⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun k => measurableSet_lt measurable_const
    (measurable_pathWealth w hw k))

theorem measurable_stoppedPower (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (b s : ℝ) (n : ℕ) : Measurable (stoppedPower w b s n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simpa only [stoppedPower] using ih.ite (measurableSet_hit w hw b n)
      ((measurable_pathWealth w hw (n+1)).pow_const s)

theorem measurable_activePower (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (b s : ℝ) (n : ℕ) : Measurable (activePower w b s n) := by
  unfold activePower
  exact measurable_const.ite (measurableSet_hit w hw b n)
    ((measurable_pathWealth w hw n).pow_const s)

noncomputable def extendPrefix (n i : ℕ) (p : (range n) → ℝ) : ℝ :=
  if hi : i ∈ range n then p ⟨i, hi⟩ else 1

theorem measurable_extendPrefix (n i : ℕ) : Measurable (extendPrefix n i) := by
  change Measurable (fun p : (range n) → ℝ =>
    if hi : i ∈ range n then p ⟨i, hi⟩ else 1)
  by_cases hi : i ∈ range n
  · simp only [dif_pos hi]
    exact measurable_pi_apply (⟨i, hi⟩ : (range n))
  · simp only [dif_neg hi]
    exact measurable_const

omit [MeasurableSpace Ω] in
theorem pathWealth_prefixExt (w : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω)
    (hk : k ≤ n) :
    pathWealth (extendPrefix n) k (fun i => w i ω) = pathWealth w k ω := by
  unfold pathWealth wealth
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' : i ∈ range n := Finset.mem_range.mpr (lt_of_lt_of_le
    (Finset.mem_range.mp hi) hk)
  simp [extendPrefix, hi']

omit [MeasurableSpace Ω] in
theorem hit_prefixExt (w : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω) :
    (fun i : (range n) => w i ω) ∈ hit (extendPrefix n) b n ↔ ω ∈ hit w b n := by
  constructor <;> rintro ⟨k,hk,h⟩ <;> refine ⟨k,hk,?_⟩
  · rwa [pathWealth_prefixExt w n k ω hk] at h
  · rwa [pathWealth_prefixExt w n k ω hk]

omit [MeasurableSpace Ω] in
theorem activePower_prefixExt (w : ℕ → Ω → ℝ) (b s : ℝ) (n : ℕ) (ω : Ω) :
    activePower (extendPrefix n) b s n (fun i => w i ω) = activePower w b s n ω := by
  unfold activePower
  rw [hit_prefixExt, pathWealth_prefixExt w n n ω le_rfl]

theorem activePower_indep (μ : Measure Ω) (w : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (hInd : iIndepFun w μ) (b s : ℝ) (n : ℕ) :
    IndepFun (activePower w b s n) (fun ω => w n ω ^ s) μ := by
  have hfin := iIndepFun.indepFun_finset (range n) ({n} : Finset ℕ)
    (by simp) hInd hw
  have h := hfin.comp
    (measurable_activePower (extendPrefix n) (measurable_extendPrefix n) b s n)
    ((measurable_pi_apply (⟨n, by simp⟩ : ({n} : Finset ℕ))).pow_const s)
  change IndepFun (fun ω => activePower (extendPrefix n) b s n (fun i => w i ω))
    (fun ω => w n ω ^ s) μ at h
  simp_rw [activePower_prefixExt] at h
  exact h

omit [MeasurableSpace Ω] in
theorem stoppedPower_step (w : ℕ → Ω → ℝ) (b s : ℝ) (n : ℕ) (ω : Ω)
    (hw : ∀ i, 0 ≤ w i ω) :
    stoppedPower w b s (n+1) ω = stoppedPower w b s n ω - activePower w b s n ω +
      activePower w b s n ω * w n ω ^ s := by
  by_cases h : ω ∈ hit w b n
  · simp [stoppedPower, activePower, h]
  · rw [stoppedPower_absent w b s n ω h]
    simp only [stoppedPower, activePower, if_neg h, sub_self, zero_add, pathWealth_succ]
    exact Real.mul_rpow (pathWealth_nonneg w n ω hw) (hw n)

omit [MeasurableSpace Ω] in
theorem pathWealth_le_pow (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (H : ℝ) (hH : 0 ≤ H)
    (hw : ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H) : pathWealth w n ω ≤ H ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pathWealth_succ, pow_succ]
    exact mul_le_mul ih (hw n).2 (hw n).1 (pow_nonneg hH _)

theorem integrable_pathWealth (μ : Measure Ω) [IsProbabilityMeasure μ] (w : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (H : ℝ) (hH : 0 ≤ H)
    (hB : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H) (n : ℕ) :
    Integrable (pathWealth w n) μ := by
  refine Integrable.of_bound (measurable_pathWealth w hw n).aestronglyMeasurable (H^n) ?_
  filter_upwards [hB] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (pathWealth_nonneg w n ω (fun i => (hω i).1))]
  exact pathWealth_le_pow w n ω H hH hω

theorem integrable_stoppedPower (μ : Measure Ω) [IsProbabilityMeasure μ] (w : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (b s H : ℝ) (hb : 1 < b) (hs : 0 ≤ s)
    (hB : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H) (n : ℕ) :
    Integrable (stoppedPower w b s n) μ := by
  refine Integrable.of_bound (measurable_stoppedPower w hw b s n).aestronglyMeasurable
    (max (b^s) ((H*b)^s)) ?_
  filter_upwards [hB] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg
    (stoppedPower_nonneg w b s n ω (fun i => (hω i).1))]
  by_cases h : ω ∈ hit w b n
  · exact le_trans (stoppedPower_hit_le w b H s n ω hb hs hω h) (le_max_right ..)
  · rw [stoppedPower_absent w b s n ω h]
    exact le_trans (Real.rpow_le_rpow (pathWealth_nonneg w n ω
      (fun i => (hω i).1)) (absent_le w b n ω h) hs) (le_max_left ..)

omit [MeasurableSpace Ω] in
theorem activePower_bounds (w : ℕ → Ω → ℝ) (b s : ℝ) (n : ℕ) (ω : Ω)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i ω) :
    0 ≤ activePower w b s n ω ∧ activePower w b s n ω ≤ b^s := by
  by_cases h : ω ∈ hit w b n
  · simp only [activePower, if_pos h, le_refl, true_and]
    exact Real.rpow_nonneg hb s
  · simp only [activePower, if_neg h]
    exact ⟨Real.rpow_nonneg (pathWealth_nonneg w n ω hw) _,
      Real.rpow_le_rpow (pathWealth_nonneg w n ω hw) (absent_le w b n ω h) hs⟩

theorem integrable_activePower (μ : Measure Ω) [IsProbabilityMeasure μ] (w : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (b s H : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hB : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H) (n : ℕ) :
    Integrable (activePower w b s n) μ := by
  refine Integrable.of_bound (measurable_activePower w hw b s n).aestronglyMeasurable
    (b^s) ?_
  filter_upwards [hB] with ω hω
  have hA := activePower_bounds w b s n ω hb hs (fun i => (hω i).1)
  simpa [Real.norm_eq_abs, abs_of_nonneg hA.1] using hA.2

theorem integrable_active_mul (μ : Measure Ω) [IsProbabilityMeasure μ] (w : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (b s H : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hB : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H) (n : ℕ) :
    Integrable (fun ω => activePower w b s n ω * w n ω ^ s) μ := by
  refine Integrable.of_bound ((measurable_activePower w hw b s n).mul
    ((hw n).pow_const s)).aestronglyMeasurable (b^s * H^s) ?_
  filter_upwards [hB] with ω hω
  have hA := activePower_bounds w b s n ω hb hs (fun i => (hω i).1)
  have hP := Real.rpow_nonneg (hω n).1 s
  have hPle := Real.rpow_le_rpow (hω n).1 (hω n).2 hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.1 hP)]
  exact mul_le_mul hA.2 hPle hP (Real.rpow_nonneg hb s)

theorem checkedMeanWealth (μ : Measure Ω) [IsProbabilityMeasure μ] (w : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (hInd : iIndepFun w μ)
    (ρ : ℝ) (hMean : ∀ i, (∫ ω, w i ω ∂μ) = ρ) (n : ℕ) :
    (∫ ω, pathWealth w n ω ∂μ) = ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hInd.indepFun_prod_range_succ hw n
    have h' : IndepFun (pathWealth w n) (w n) μ := by
      convert h using 1
      ext ω
      simp [pathWealth, wealth]
    calc
      (∫ ω, pathWealth w (n+1) ω ∂μ) =
        ∫ ω, pathWealth w n ω * w n ω ∂μ := by simp_rw [pathWealth_succ]
      _ = (∫ ω, pathWealth w n ω ∂μ) * (∫ ω, w n ω ∂μ) :=
        h'.integral_fun_mul_eq_mul_integral
          (measurable_pathWealth w hw n).aestronglyMeasurable (hw n).aestronglyMeasurable
      _ = ρ^(n+1) := by rw [ih,hMean,pow_succ]

theorem checkedStoppedPowerMean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hInd : iIndepFun w μ)
    (b s H : ℝ) (hb : 1 < b) (hs : 0 ≤ s)
    (hB : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H)
    (hMoment : ∀ i, (∫ ω, w i ω ^ s ∂μ) = 1) (n : ℕ) :
    (∫ ω, stoppedPower w b s n ω ∂μ) = 1 := by
  induction n with
  | zero => simp [stoppedPower]
  | succ n ih =>
    have hb0 : 0 ≤ b := by linarith
    have hsInt := integrable_stoppedPower μ w hw b s H hb hs hB n
    have haInt := integrable_activePower μ w hw b s H hb0 hs hB n
    have hmInt := integrable_active_mul μ w hw b s H hb0 hs hB n
    have hfac := (activePower_indep μ w hw hInd b s n).integral_fun_mul_eq_mul_integral
      (measurable_activePower w hw b s n).aestronglyMeasurable
      ((hw n).pow_const s).aestronglyMeasurable
    calc
      (∫ ω, stoppedPower w b s (n+1) ω ∂μ) =
        ∫ ω, stoppedPower w b s n ω - activePower w b s n ω +
          activePower w b s n ω * w n ω ^ s ∂μ := by
            apply integral_congr_ae
            filter_upwards [hB] with ω hω
            exact stoppedPower_step w b s n ω (fun i => (hω i).1)
      _ = (∫ ω, stoppedPower w b s n ω ∂μ) -
        (∫ ω, activePower w b s n ω ∂μ) +
        (∫ ω, activePower w b s n ω * w n ω ^ s ∂μ) := by
          change (∫ ω, (stoppedPower w b s n - activePower w b s n) ω +
            activePower w b s n ω * w n ω ^ s ∂μ) = _
          rw [integral_add (hsInt.sub haInt) hmInt]
          simp only [Pi.sub_apply]
          rw [integral_sub hsInt haInt]
      _ = 1 := by rw [hfac,hMoment,ih]; ring

omit [MeasurableSpace Ω] in
theorem checkedStopWitness (w : ℕ → Ω → ℝ) (b s : ℝ) (hb : 1 < b)
    (n : ℕ) (ω : Ω) (h : ω ∈ hit w b n) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ b < pathWealth w k ω ∧
      (∀ j < k, pathWealth w j ω ≤ b) ∧
      stoppedPower w b s n ω = pathWealth w k ω ^ s := by
  induction n with
  | zero =>
    obtain ⟨k,hk,hgt⟩ := h
    have hzero : k = 0 := by omega
    rw [hzero,pathWealth_zero] at hgt
    linarith
  | succ n ih =>
    by_cases hprev : ω ∈ hit w b n
    · obtain ⟨k,hk1,hk2,hgt,hbefore,heq⟩ := ih hprev
      exact ⟨k,hk1,by omega,hgt,hbefore,by simpa [stoppedPower,hprev] using heq⟩
    · have hgt := ((hit_succ_iff w b n ω).1 h).resolve_left hprev
      refine ⟨n+1,by omega,le_rfl,hgt,?_,by simp [stoppedPower,hprev]⟩
      intro j hj
      exact le_of_not_gt (fun hgt' => hprev ⟨j,by omega,hgt'⟩)

omit [MeasurableSpace Ω] in
theorem stoppedPower_dominate (w : ℕ → Ω → ℝ) (b s H : ℝ) (hb : 1 < b)
    (hs : 1 < s) (m : ℕ) (ω : Ω) (hB : ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H) :
    stoppedPower w b s m ω ≤ b ^ (s-1) * pathWealth w m ω +
      (hit w b m).indicator (fun _ => (H*b)^s) ω := by
  have hb0 : 0 ≤ b := by linarith
  have hs0 : 0 ≤ s-1 := by linarith
  have hW := pathWealth_nonneg w m ω (fun i => (hB i).1)
  by_cases h : ω ∈ hit w b m
  · rw [Set.indicator_of_mem h]
    have hhit := stoppedPower_hit_le w b H s m ω hb (by linarith) hB h
    have hterm := mul_nonneg (Real.rpow_nonneg hb0 (s-1)) hW
    linarith
  · rw [stoppedPower_absent w b s m ω h, Set.indicator_of_notMem h, add_zero]
    have hsplit := Real.rpow_add_of_nonneg hW hs0 (show 0 ≤ (1:ℝ) by norm_num)
    rw [sub_add_cancel, Real.rpow_one] at hsplit
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hW (absent_le w b m ω h) hs0) hW

theorem checkedLowerCrossing (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hInd : iIndepFun w μ)
    (b s H ρ : ℝ) (hb : 1 < b) (hs : 1 < s) (hH : 0 < H)
    (hB : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H)
    (hMoment : ∀ i, (∫ ω, w i ω ^ s ∂μ) = 1)
    (hMean : ∀ i, (∫ ω, w i ω ∂μ) = ρ)
    (m : ℕ) (hSmall : b ^ (s-1) * ρ ^ m ≤ 1/2) :
    1 / (2*(H*b)^s) ≤ μ.real (hit w b m) := by
  have hs0 : 0 ≤ s := by linarith
  have hWint := integrable_pathWealth μ w hw H hH.le hB m
  have hStop := integrable_stoppedPower μ w hw b s H hb hs0 hB m
  have hIndInt : Integrable ((hit w b m).indicator (fun _ : Ω => (H*b)^s)) μ :=
    (integrable_const (μ:=μ) ((H*b)^s)).indicator (measurableSet_hit w hw b m)
  have hScale : Integrable (fun ω => b^(s-1)*pathWealth w m ω) μ :=
    hWint.const_mul _
  have hM := integral_mono_ae hStop (hScale.add hIndInt) (by
    filter_upwards [hB] with ω hω
    exact stoppedPower_dominate w b s H hb hs m ω hω)
  have hI :
      (∫ ω, b^(s-1)*pathWealth w m ω +
        (hit w b m).indicator (fun _ => (H*b)^s) ω ∂μ) =
      b^(s-1)*ρ^m + μ.real (hit w b m) * (H*b)^s := by
    rw [integral_add hScale hIndInt, integral_const_mul,
      checkedMeanWealth μ w hw hInd ρ hMean m,
      integral_indicator_const _ (measurableSet_hit w hw b m), smul_eq_mul]
  simp only [Pi.add_apply] at hM
  rw [checkedStoppedPowerMean μ w hw hInd b s H hb hs0 hB hMoment m, hI] at hM
  have hbpos : 0 < b := by linarith
  have hPpos := Real.rpow_pos_of_pos (mul_pos hH hbpos) s
  apply (div_le_iff₀ (mul_pos (show (0:ℝ) < 2 by norm_num) hPpos)).2
  nlinarith

-- Equivalent pointwise-in-index support assumption.
theorem checkedLowerCrossingEach (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hInd : iIndepFun w μ)
    (b s H ρ : ℝ) (hb : 1 < b) (hs : 1 < s) (hH : 0 < H)
    (hB : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω ∧ w i ω ≤ H)
    (hMoment : ∀ i, (∫ ω, w i ω ^ s ∂μ) = 1)
    (hMean : ∀ i, (∫ ω, w i ω ∂μ) = ρ)
    (m : ℕ) (hSmall : b ^ (s-1) * ρ ^ m ≤ 1/2) :
    1 / (2*(H*b)^s) ≤ μ.real {ω | ∃ k ≤ m, b < wealth (fun i => w i ω) k} :=
  checkedLowerCrossing μ w hw hInd b s H ρ hb hs hH
    (ae_all_iff.2 hB) hMoment hMean m hSmall

end FrontierRL.Generic318.Crossing
namespace FrontierRL.Generic318.Grid

open MeasureTheory Finset Real

-- The exponent bound for a moment raised to the number of observed samples.
-- The mesh has spacing 1/N and N is at most twice the threshold scale L.
theorem momentExponent
    {L A C κ d M : ℝ} {N i k : ℕ}
    (hL : 0 < L) (hN : 0 < N) (hNmax : (N : ℝ) ≤ 2 * L)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hd : 0 < d)
    (hlo : κ * L ≤ (k : ℝ)) (hhi : (k : ℝ) ≤ A * L)
    (hlog : Real.log M ≤ C / L - d * (i : ℝ) / (N : ℝ)) :
    (k : ℝ) * Real.log M ≤ A * C - (κ * d / 2) * (i : ℝ) := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfirst : (k : ℝ) * (C / L) ≤ A * C := by
    calc
      (k : ℝ) * (C / L) ≤ (A * L) * (C / L) :=
        mul_le_mul_of_nonneg_right hhi (div_nonneg hC hL.le)
      _ = A * C := by field_simp
  have hκN : κ * (N : ℝ) / 2 ≤ κ * L := by
    have h := mul_le_mul_of_nonneg_left hNmax hκ.le
    linarith
  have hrate : 0 ≤ d * (i : ℝ) / (N : ℝ) := by positivity
  have hsecond :
      (κ * d / 2) * (i : ℝ) ≤ (k : ℝ) * (d * (i : ℝ) / (N : ℝ)) := by
    calc
      (κ * d / 2) * (i : ℝ) =
          (κ * (N : ℝ) / 2) * (d * (i : ℝ) / (N : ℝ)) := by
        field_simp
      _ ≤ (κ * L) * (d * (i : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hκN hrate
      _ ≤ (k : ℝ) * (d * (i : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hlo hrate
  calc
    (k : ℝ) * Real.log M ≤
        (k : ℝ) * (C / L - d * (i : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    _ = (k : ℝ) * (C / L) - (k : ℝ) * (d * (i : ℝ) / (N : ℝ)) := by ring
    _ ≤ A * C - (κ * d / 2) * (i : ℝ) := sub_le_sub hfirst hsecond

-- A bounded finite subseries of an exponentially decreasing series.
theorem expGridSum {N : ℕ} {J : Finset ℕ} {B β : ℝ}
    (hJ : J ⊆ Finset.range (N + 1)) (hβ : 0 < β) :
    ∑ i ∈ J, Real.exp (B - β * (i : ℝ)) ≤
      Real.exp B / (1 - Real.exp (-β)) := by
  have hq : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ)
  have hgeom :
      ∑ i ∈ Finset.range (N+1), (Real.exp (-β)) ^ i ≤
        1 / (1 - Real.exp (-β)) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).2
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)
  calc
    ∑ i ∈ J, Real.exp (B - β * (i : ℝ)) ≤
        ∑ i ∈ Finset.range (N + 1), Real.exp (B - β * (i : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ (by
        intro i hi hi'
        positivity)
    _ = Real.exp B * ∑ i ∈ Finset.range (N + 1), (Real.exp (-β)) ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp B * (1 / (1 - Real.exp (-β))) :=
      mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
    _ = Real.exp B / (1 - Real.exp (-β)) := by ring

-- The union bound uses the unnormalized product event in terms of the
-- nonnegative, mean-one-normalized process Z. The caller supplies Ville's
-- inequality for each process; only the finite counting and moment estimate
-- are needed here.
theorem finiteVilleGrid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℕ → ℝ) (Z : ℕ → ℕ → Ω → ℝ)
    (J : Finset ℕ) (N u v : ℕ)
    (L A C κ d s C₀ : ℝ)
    (hL : 0 < L) (hN : 0 < N) (hNmax : (N : ℝ) ≤ 2 * L)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hd : 0 < d)
    (hlo : κ * L ≤ (u : ℝ)) (hhi : (v : ℝ) ≤ A * L)
    (hJ : J ⊆ Finset.range (N + 1))
    (hM : ∀ i ∈ J, 0 < M i)
    (hlog : ∀ i ∈ J, Real.log (M i) ≤ C / L - d * (i : ℝ) / (N : ℝ))
    (hZ : ∀ i k ω, 0 ≤ Z i k ω)
    (hVille : ∀ i ∈ J, ∀ a : ℝ, 0 < a →
      μ {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ Z i k ω} ≤ ENNReal.ofReal (1 / a)) :
    μ (⋃ i ∈ J, {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧
        Real.exp (s * (L - C₀)) ≤ (M i) ^ k * Z i k ω}) ≤
      ENNReal.ofReal (Real.exp (-s * L) *
        (Real.exp (s * C₀ + A * C) / (1 - Real.exp (-(κ * d / 2))))) := by
  let β := κ * d / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  let B := -s * L + (s * C₀ + A * C)
  let E : ℕ → Set Ω := fun i =>
    {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧
      Real.exp (s * (L - C₀)) ≤ (M i) ^ k * Z i k ω}
  have perGrid : ∀ i ∈ J, μ (E i) ≤ ENNReal.ofReal (Real.exp (B - β * (i : ℝ))) := by
    intro i hi
    let a := Real.exp (s * (L - C₀) - (A * C - β * (i : ℝ)))
    have hsub : E i ⊆ {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ Z i k ω} := by
      intro ω hω
      obtain ⟨k, huk, hkv, hk⟩ := hω
      have hlok : κ * L ≤ (k : ℝ) := hlo.trans (by exact_mod_cast huk)
      have hhik : (k : ℝ) ≤ A * L := (by exact_mod_cast hkv : (k : ℝ) ≤ (v : ℝ)).trans hhi
      have he := momentExponent hL hN hNmax hC hκ hd hlok hhik (hlog i hi)
      have hp : (M i) ^ k ≤ Real.exp (A * C - β * (i : ℝ)) := by
        calc
          (M i) ^ k = Real.exp ((k : ℝ) * Real.log (M i)) := by
            rw [Real.exp_nat_mul, Real.exp_log (hM i hi)]
          _ ≤ _ := Real.exp_le_exp.mpr he
      have hm : Real.exp (s * (L - C₀)) ≤
          Real.exp (A * C - β * (i : ℝ)) * Z i k ω :=
        hk.trans (mul_le_mul_of_nonneg_right hp (hZ i k ω))
      refine ⟨k, huk, hkv, ?_⟩
      dsimp [a]
      rw [Real.exp_sub]
      exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hm)
    calc
      μ (E i) ≤ μ {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ Z i k ω} :=
        measure_mono hsub
      _ ≤ ENNReal.ofReal (1 / a) := hVille i hi a (Real.exp_pos _)
      _ = ENNReal.ofReal (Real.exp (B - β * (i : ℝ))) := by
        dsimp [a, B]
        rw [one_div, ← Real.exp_neg]
        congr 2
        ring
  calc
    μ (⋃ i ∈ J, E i) ≤ ∑ i ∈ J, μ (E i) := measure_biUnion_finset_le J E
    _ ≤ ∑ i ∈ J, ENNReal.ofReal (Real.exp (B - β * (i : ℝ))) :=
      Finset.sum_le_sum perGrid
    _ = ENNReal.ofReal (∑ i ∈ J, Real.exp (B - β * (i : ℝ))) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)
    _ ≤ ENNReal.ofReal (Real.exp B / (1 - Real.exp (-β))) :=
      ENNReal.ofReal_le_ofReal (expGridSum hJ hβ)
    _ = _ := by
      dsimp [B, β]
      rw [Real.exp_add]
      congr 1
      ring

-- Raw processes may have zero moments at isolated grid points. An
-- almost-sure identity suffices at the positive moments, and at a zero
-- moment an almost-sure vanishing assumption on the relevant prefix
-- products suffices.
theorem finiteVilleGridRaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℕ → ℝ) (W Z : ℕ → ℕ → Ω → ℝ)
    (J : Finset ℕ) (N u v : ℕ)
    (L A C κ d s C₀ : ℝ)
    (hL : 0 < L) (hN : 0 < N) (hNmax : (N : ℝ) ≤ 2 * L)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hd : 0 < d)
    (hlo : κ * L ≤ (u : ℝ)) (hhi : (v : ℝ) ≤ A * L)
    (hJ : J ⊆ Finset.range (N + 1))
    (hlog : ∀ i ∈ J, 0 < M i →
      Real.log (M i) ≤ C / L - d * (i : ℝ) / (N : ℝ))
    (hZ : ∀ i k ω, 0 ≤ Z i k ω)
    (hVille : ∀ i ∈ J, 0 < M i → ∀ a : ℝ, 0 < a →
      μ {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ Z i k ω} ≤ ENNReal.ofReal (1 / a))
    (hRep : ∀ i ∈ J, 0 < M i → ∀ᵐ ω ∂μ, ∀ k, u ≤ k → k ≤ v →
      W i k ω = (M i) ^ k * Z i k ω)
    (hZero : ∀ i ∈ J, M i ≤ 0 → ∀ᵐ ω ∂μ, ∀ k, u ≤ k → k ≤ v → W i k ω = 0) :
    μ (⋃ i ∈ J, {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧
        Real.exp (s * (L - C₀)) ≤ W i k ω}) ≤
      ENNReal.ofReal (Real.exp (-s * L) *
        (Real.exp (s * C₀ + A * C) / (1 - Real.exp (-(κ * d / 2))))) := by
  classical
  let Jp := J.filter (fun i => 0 < M i)
  let Jz := J.filter (fun i => M i ≤ 0)
  let E : ℕ → Set Ω := fun i =>
    {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ Real.exp (s * (L - C₀)) ≤ W i k ω}
  let En : ℕ → Set Ω := fun i =>
    {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧
      Real.exp (s * (L - C₀)) ≤ (M i) ^ k * Z i k ω}
  have hpos : ∀ᵐ ω ∂μ, ∀ i ∈ Jp, ω ∈ E i → ω ∈ En i := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ∈ Jp
    · have ha := Finset.mem_filter.mp hi
      filter_upwards [hRep i ha.1 ha.2] with ω hw _ he
      obtain ⟨k, hk₁, hk₂, hk⟩ := he
      refine ⟨k, hk₁, hk₂, ?_⟩
      simpa [hw k hk₁ hk₂] using hk
    · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)
  have hsub : (⋃ i ∈ Jp, E i) ≤ᵐ[μ] (⋃ i ∈ Jp, En i) := by
    filter_upwards [hpos] with ω hw
    intro he
    change ω ∈ (⋃ i ∈ Jp, E i) at he
    change ω ∈ (⋃ i ∈ Jp, En i)
    simp only [Set.mem_iUnion] at he ⊢
    obtain ⟨i, hi, he⟩ := he
    exact ⟨i, hi, hw i hi he⟩
  have hnulli : ∀ i ∈ Jz, μ (E i) = 0 := by
    intro i hi
    have ha := Finset.mem_filter.mp hi
    have hh : E i ≤ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hZero i ha.1 ha.2] with ω hw
      intro he
      obtain ⟨k, hk₁, hk₂, hk⟩ := he
      rw [hw k hk₁ hk₂] at hk
      exact ((Real.exp_pos _).not_ge hk).elim
    exact le_antisymm ((measure_mono_ae hh).trans_eq (measure_empty)) bot_le
  have hnull : μ (⋃ i ∈ Jz, E i) = 0 := by
    apply le_antisymm _ bot_le
    calc
      μ (⋃ i ∈ Jz, E i) ≤ ∑ i ∈ Jz, μ (E i) := measure_biUnion_finset_le Jz E
      _ = 0 := Finset.sum_eq_zero hnulli
  have hsplit : (⋃ i ∈ J, E i) ⊆ (⋃ i ∈ Jp, E i) ∪ (⋃ i ∈ Jz, E i) := by
    intro ω hw
    simp only [Set.mem_iUnion, Set.mem_union] at hw ⊢
    obtain ⟨i, hi, he⟩ := hw
    by_cases hm : 0 < M i
    · exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨hi, hm⟩, he⟩
    · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨hi, le_of_not_gt hm⟩, he⟩
  calc
    μ (⋃ i ∈ J, E i) ≤ μ ((⋃ i ∈ Jp, E i) ∪ (⋃ i ∈ Jz, E i)) := measure_mono hsplit
    _ ≤ μ (⋃ i ∈ Jp, E i) + μ (⋃ i ∈ Jz, E i) := measure_union_le _ _
    _ = μ (⋃ i ∈ Jp, E i) := by rw [hnull, add_zero]
    _ ≤ μ (⋃ i ∈ Jp, En i) := measure_mono_ae hsub
    _ ≤ _ := finiteVilleGrid μ M Z Jp N u v L A C κ d s C₀
      hL hN hNmax hC hκ hd hlo hhi
      (fun _ hi => hJ (Finset.mem_filter.mp hi).1)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fun i hi => hlog i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      hZ
      (fun i hi => hVille i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)

end FrontierRL.Generic318.Grid

namespace FrontierRL.Generic318.Grid

-- Positive crossing of a concave function vanishing at zero survives
-- downward mesh rounding, at a loss of at most 1/η. It suffices to have
-- concavity on the segment between zero and the crossing point.
theorem concaveRoundComparison
    (F : ℝ → ℝ) {L η r q : ℝ}
    (hF : ConcaveOn ℝ (Set.Icc 0 r) F) (hzero : F 0 = 0)
    (hL : 0 < L) (hη : 0 < η) (hr : η ≤ r)
    (hq : 0 < q) (hle : q ≤ r)
    (hstep : r - q ≤ 1 / L) (hc : L < F r) :
    L - 1 / η < F q := by
  have hrpos := hη.trans_le hr
  have hrc : r ∈ Set.Icc 0 r := ⟨hrpos.le, le_rfl⟩
  have h0c : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hrpos.le⟩
  have hratio : 0 < q / r := div_pos hq hrpos
  have hratio₁ : q / r ≤ 1 := (div_le_one hrpos).mpr hle
  have hh := hF.2 hrc h0c hratio.le (sub_nonneg.mpr hratio₁)
    (show q / r + (1 - q / r) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hzero] at hh
  rw [div_mul_cancel₀ q hrpos.ne'] at hh
  have hprod : (r - q) * L ≤ 1 := by
    calc
      (r - q) * L ≤ (1 / L) * L := mul_le_mul_of_nonneg_right hstep hL.le
      _ = 1 := div_mul_cancel₀ _ hL.ne'
  have hbound : (r - q) * L / r ≤ 1 / η :=
    (div_le_div_of_nonneg_right hprod hrpos.le).trans
      (one_div_le_one_div_of_le hη hr)
  have hid : L - (r - q) * L / r = (q / r) * L := by
    field_simp; ring
  calc
    L - 1 / η ≤ L - (r - q) * L / r := sub_le_sub_left hbound L
    _ = (q / r) * L := hid
    _ < (q / r) * F r := mul_lt_mul_of_pos_left hc hratio
    _ ≤ F q := hh

-- A ceiling mesh of spacing 1/N comparable to 1/L.
theorem ceilMesh {L : ℝ} (hL : 1 ≤ L) :
    0 < ⌈L⌉₊ ∧ L ≤ (⌈L⌉₊ : ℝ) ∧ (⌈L⌉₊ : ℝ) ≤ 2 * L := by
  have hn := Nat.le_ceil L
  have hp : 0 < (⌈L⌉₊ : ℝ) := by linarith
  refine ⟨by exact_mod_cast hp, hn, ?_⟩
  have hh := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
  linarith

-- Round a crossing at r≥η to the lower endpoint on the reciprocal
-- integer grid. Under Lη≥2 the rounded endpoint is at least η/2.
theorem roundMesh
    (F : ℝ → ℝ) {L η r : ℝ} {N : ℕ}
    (hF : ConcaveOn ℝ (Set.Icc 0 r) F) (hzero : F 0 = 0)
    (hL : 0 < L) (hη : 0 < η) (hr : η ≤ r) (hr1 : r ≤ 1)
    (hNL : L ≤ (N : ℝ)) (hetaL : 2 ≤ η * L) (hc : L < F r) :
    ∃ i ∈ Finset.range (N + 1),
      η / 2 ≤ 1 - (i : ℝ) / (N : ℝ) ∧
      1 - (i : ℝ) / (N : ℝ) ≤ r ∧
      L - 1 / η < F (1 - (i : ℝ) / (N : ℝ)) := by
  have hrpos := hη.trans_le hr
  have hnpos := hL.trans_le hNL
  let j := ⌊(N : ℝ) * r⌋₊
  have hjr : (j : ℝ) ≤ (N : ℝ) * r :=
    Nat.floor_le (mul_nonneg hnpos.le hrpos.le)
  have hjr' : (N : ℝ) * r < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjN : j ≤ N := by
    exact_mod_cast hjr.trans (mul_le_of_le_one_right hnpos.le hr1)
  let i := N - j
  have hiN : i ≤ N := Nat.sub_le _ _
  have hgrid : 1 - (i : ℝ) / (N : ℝ) = (j : ℝ) / (N : ℝ) := by
    dsimp [i]
    rw [Nat.cast_sub hjN]
    field_simp; ring
  let q := (j : ℝ) / (N : ℝ)
  have hqle : q ≤ r := (div_le_iff₀ hnpos).mpr (by simpa [mul_comm] using hjr)
  have hstep₀ : r - q ≤ 1 / (N : ℝ) := by
    dsimp [q]
    have hs : r - (j : ℝ) / (N : ℝ) =
        ((N : ℝ) * r - (j : ℝ)) / (N : ℝ) := by
      field_simp
    rw [hs]
    apply (div_le_div_iff_of_pos_right hnpos).mpr
    linarith
  have hstep := hstep₀.trans (one_div_le_one_div_of_le hL hNL)
  have hratio : 1 / L ≤ η / 2 := by
    apply (div_le_iff₀ hL).mpr
    linarith
  have hq : η / 2 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hiN), ?_⟩
  rw [hgrid]
  exact ⟨hq, hqle, concaveRoundComparison F hF hzero hL hη hr hqpos hqle hstep hc⟩

open MeasureTheory

-- A continuous crossing event is contained almost surely in its rounded
-- finite-grid crossing event. The predicate valid permits restricting the
-- concavity and wealth identity assumptions to crossing prefixes whose log
-- factors are finite.
theorem crossingToRawGrid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : ℕ → Ω → ℝ → ℝ) (W : ℕ → ℕ → Ω → ℝ)
    (valid : ℕ → Ω → ℝ → Prop)
    (N u v : ℕ) (L η s : ℝ)
    (hL : 0 < L) (hη : 0 < η) (hs : 0 < s)
    (hNL : L ≤ (N : ℝ)) (hetaL : 2 ≤ η * L)
    (hpath : ∀ᵐ ω ∂μ, ∀ k r, u ≤ k → k ≤ v →
      η ≤ r → r ≤ 1 → valid k ω r → L < S k ω r →
      ConcaveOn ℝ (Set.Icc 0 r) (S k ω) ∧ S k ω 0 = 0 ∧
      ∀ i, i ≤ N → η / 2 ≤ 1 - (i : ℝ) / (N : ℝ) →
        1 - (i : ℝ) / (N : ℝ) ≤ r →
        Real.exp (s * S k ω (1 - (i : ℝ) / (N : ℝ))) ≤ W i k ω) :
    μ {ω | ∃ k r, u ≤ k ∧ k ≤ v ∧ η ≤ r ∧ r ≤ 1 ∧
      valid k ω r ∧ L < S k ω r} ≤
    μ (⋃ i ∈ (Finset.range (N + 1)).filter
        (fun i : ℕ => η / 2 ≤ 1 - (i : ℝ) / (N : ℝ)),
      {ω | ∃ k, u ≤ k ∧ k ≤ v ∧ Real.exp (s * (L - 1 / η)) ≤ W i k ω}) := by
  apply measure_mono_ae
  filter_upwards [hpath] with ω hw
  intro hcross
  obtain ⟨k, r, hk₁, hk₂, hr, hr1, hv, hc⟩ := hcross
  obtain ⟨hF, hzero, hW⟩ := hw k r hk₁ hk₂ hr hr1 hv hc
  obtain ⟨i, hi, hq₁, hq₂, hqcross⟩ :=
    roundMesh (S k ω) hF hzero hL hη hr hr1 hNL hetaL hc
  have hiN := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hwexp := hW i hiN hq₁ hq₂
  have hcrossExp : Real.exp (s * (L - 1 / η)) ≤
      Real.exp (s * S k ω (1 - (i : ℝ) / (N : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqcross.le hs.le)
  change ω ∈ (⋃ i ∈ (Finset.range (N + 1)).filter
        (fun i : ℕ => η / 2 ≤ 1 - (i : ℝ) / (N : ℝ)),
      {ω | ∃ k, u ≤ k ∧ k ≤ v ∧ Real.exp (s * (L - 1 / η)) ≤ W i k ω})
  simp only [Set.mem_iUnion, Finset.mem_filter]
  exact ⟨i, ⟨hi, hq₁⟩, k, hk₁, hk₂, hcrossExp.trans hwexp⟩

end FrontierRL.Generic318.Grid

namespace FrontierRL.Generic318.Ville

open MeasureTheory ProbabilityTheory Finset
open FrontierRL.Generic318.Crossing

variable {Ω : Type*} [MeasurableSpace Ω]

-- Stop on the first strict crossing. Conservation of expectation comes from
-- the independently verified stopped-product identity.
theorem checkedStrictMeanOne (P : Measure Ω) [IsProbabilityMeasure P]
    (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hInd : iIndepFun w P)
    (H b : ℝ) (hb : 1 < b)
    (hB : ∀ᵐ ω ∂P, ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H)
    (hMean : ∀ i, (∫ ω, w i ω ∂P) = 1) (n : ℕ) :
    P.real (hit w b n) ≤ 1 / b := by
  have hMom : ∀ i, (∫ ω, w i ω ^ (1:ℝ) ∂P) = 1 := by
    simpa only [Real.rpow_one] using hMean
  have hInt := integrable_stoppedPower P w hw b 1 H hb (by norm_num) hB n
  have hIndInt : Integrable ((hit w b n).indicator (fun _ : Ω => b)) P :=
    (integrable_const (μ := P) b).indicator (measurableSet_hit w hw b n)
  have hle := integral_mono_ae hIndInt hInt (by
    filter_upwards [hB] with ω hω
    by_cases hhit : ω ∈ hit w b n
    · rw [Set.indicator_of_mem hhit]
      obtain ⟨k,_,_,hgt,_,heq⟩ := checkedStopWitness w b 1 hb n ω hhit
      rw [heq, Real.rpow_one]
      exact hgt.le
    · rw [Set.indicator_of_notMem hhit]
      exact stoppedPower_nonneg w b 1 n ω (fun i => (hω i).1))
  rw [integral_indicator_const _ (measurableSet_hit w hw b n), smul_eq_mul,
    checkedStoppedPowerMean P w hw hInd b 1 H hb (by norm_num) hB hMom n] at hle
  exact (le_div_iff₀ (show 0 < b by linarith)).2 hle

-- A nonstrict crossing at a is contained in every strict crossing at b<a.
-- The intermediate threshold below is chosen algebraically to avoid limit
-- operations on measures.
theorem checkedMeanOneVille (P : Measure Ω) [IsProbabilityMeasure P]
    (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hInd : iIndepFun w P)
    (H a : ℝ) (ha : 0 < a)
    (hB : ∀ᵐ ω ∂P, ∀ i, 0 ≤ w i ω ∧ w i ω ≤ H)
    (hMean : ∀ i, (∫ ω, w i ω ∂P) = 1) (u v : ℕ) :
    P {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ pathWealth w k ω} ≤
      ENNReal.ofReal (1 / a) := by
  let E : Set Ω := {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ pathWealth w k ω}
  change P E ≤ _
  have hreal : P.real E ≤ 1 / a := by
    by_cases ha1 : a ≤ 1
    · calc
        P.real E ≤ P.real (Set.univ : Set Ω) := measureReal_mono (Set.subset_univ E)
        _ = 1 := by simp
        _ ≤ 1 / a := (le_div_iff₀ ha).2 (by simpa using ha1)
    · by_contra! hbad
      let q := P.real E
      have hq : 0 < q := lt_trans (one_div_pos.mpr ha) hbad
      have hqa : 1 / q < a := (div_lt_iff₀ hq).2 (by
        simpa only [mul_comm] using (div_lt_iff₀ ha).1 hbad)
      have hamax : max 1 (1 / q) < a := max_lt (lt_of_not_ge ha1) hqa
      let b := (max 1 (1 / q) + a) / 2
      have hb : 1 < b := by
        dsimp [b]
        have h := le_max_left (1:ℝ) (1/q)
        linarith
      have hba : b < a := by dsimp [b]; linarith
      have hqb : 1 / q < b := by
        dsimp [b]
        have h := le_max_right (1:ℝ) (1/q)
        linarith
      have hsub : E ⊆ hit w b v := by
        rintro ω ⟨k,_,hkv,hka⟩
        exact ⟨k,hkv,lt_of_lt_of_le hba hka⟩
      have hupper : q ≤ 1 / b :=
        (measureReal_mono hsub).trans
          (checkedStrictMeanOne P w hw hInd H b hb hB hMean v)
      have hupper' := (le_div_iff₀ (show 0 < b by linarith)).1 hupper
      have hlower' := (div_lt_iff₀ hq).1 hqb
      rw [mul_comm] at hlower'
      exact (not_lt_of_ge hupper') hlower'
  rw [← ofReal_measureReal (μ := P) (s := E)]
  exact ENNReal.ofReal_le_ofReal hreal

-- Normalisation is by the current prefix length k, including at k=0.
noncomputable def normalized (w : ℕ → Ω → ℝ) (M : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  max 0 (pathWealth w k ω / M^k)

omit [MeasurableSpace Ω] in
theorem normalized_nonneg (w : ℕ → Ω → ℝ) (M : ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ normalized w M k ω := le_max_left _ _

omit [MeasurableSpace Ω] in
theorem pathWealth_div (w : ℕ → Ω → ℝ) (M : ℝ) (k : ℕ) (ω : Ω) :
    pathWealth (fun i ω => w i ω / M) k ω = pathWealth w k ω / M^k := by
  unfold pathWealth wealth
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

omit [MeasurableSpace Ω] in
theorem normalized_eq_product (w : ℕ → Ω → ℝ) (M : ℝ) (hM : 0 < M)
    (ω : Ω) (hw : ∀ i, 0 ≤ w i ω) (k : ℕ) :
    normalized w M k ω = pathWealth (fun i ω => w i ω / M) k ω := by
  rw [pathWealth_div, normalized, max_eq_right]
  exact div_nonneg (pathWealth_nonneg w k ω hw) (pow_nonneg hM.le k)

omit [MeasurableSpace Ω] in
theorem normalized_rep (w : ℕ → Ω → ℝ) (M : ℝ) (hM : 0 < M)
    (ω : Ω) (hw : ∀ i, 0 ≤ w i ω) (k : ℕ) :
    pathWealth w k ω = M^k * normalized w M k ω := by
  unfold normalized
  rw [max_eq_right (div_nonneg (pathWealth_nonneg w k ω hw) (pow_nonneg hM.le k))]
  rw [mul_div_cancel₀]; positivity

theorem checkedPositiveMomentVille (P : Measure Ω) [IsProbabilityMeasure P]
    (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hInd : iIndepFun w P)
    (H M : ℝ) (hM : 0 < M)
    (hB : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω ∧ w i ω ≤ H)
    (hMean : ∀ i, (∫ ω, w i ω ∂P) = M)
    (u v : ℕ) (a : ℝ) (ha : 0 < a) :
    P {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ normalized w M k ω} ≤
      ENNReal.ofReal (1 / a) := by
  let q : ℕ → Ω → ℝ := fun i ω => w i ω / M
  have hq : ∀ i, Measurable (q i) := fun i => (hw i).div_const M
  have hiq : iIndepFun q P := by
    exact hInd.comp (fun _ (x:ℝ) => x / M) (fun _ => measurable_id.div_const M)
  have hBq : ∀ᵐ ω ∂P, ∀ i, 0 ≤ q i ω ∧ q i ω ≤ H / M := by
    filter_upwards [ae_all_iff.2 hB] with ω hω
    intro i
    exact ⟨div_nonneg (hω i).1 hM.le, div_le_div_of_nonneg_right (hω i).2 hM.le⟩
  have hMq : ∀ i, (∫ ω, q i ω ∂P) = 1 := by
    intro i
    change (∫ ω, w i ω / M ∂P) = 1
    rw [integral_div, hMean, div_self hM.ne']
  have hsub :
      {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ normalized w M k ω} ≤ᵐ[P]
      {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ a ≤ pathWealth q k ω} := by
    filter_upwards [ae_all_iff.2 hB] with ω hω
    intro h
    obtain ⟨k,huk,hkv,hka⟩ := h
    exact ⟨k,huk,hkv,by
      rwa [normalized_eq_product w M hM ω (fun i => (hω i).1) k] at hka⟩
  exact (measure_mono_ae hsub).trans
    (checkedMeanOneVille P q hq hiq (H/M) a ha hBq hMq u v)

theorem checkedZeroMoment (P : Measure Ω) [IsProbabilityMeasure P]
    (w : ℕ → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (H M : ℝ)
    (hm : M ≤ 0) (hB : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω ∧ w i ω ≤ H)
    (hMean : ∀ i, (∫ ω, w i ω ∂P) = M) :
    ∀ᵐ ω ∂P, ∀ k, 0 < k → pathWealth w k ω = 0 := by
  have hnn : 0 ≤ᵐ[P] w 0 := (hB 0).mono (fun _ h => h.1)
  have hm0 : M = 0 := le_antisymm hm (by
    rw [← hMean 0]
    exact integral_nonneg_of_ae hnn)
  have hInt : Integrable (w 0) P := Integrable.of_bound (hw 0).aestronglyMeasurable H (by
    filter_upwards [hB 0] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hInt).1 (by rw [hMean 0, hm0])
  filter_upwards [hz] with ω hω
  intro k hk
  unfold pathWealth wealth
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) hω

theorem factor_bounds (b r x : ℝ) (hb : 0 < b) (hb1 : b < 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ factor b r x ∧ factor b r x ≤ 1/(1-b) := by
  have hd : 0 < 1-b := by linarith
  have hC : 1 ≤ 1/(1-b) := (le_div_iff₀ hd).2 (by linarith)
  have hY : 0 ≤ (1-x)/(1-b) := div_nonneg (sub_nonneg.mpr hx.2) hd.le
  have hYle : (1-x)/(1-b) ≤ 1/(1-b) :=
    div_le_div_of_nonneg_right (by linarith [hx.1]) hd.le
  constructor
  · unfold factor
    exact add_nonneg (sub_nonneg.mpr hr.2) (mul_nonneg hr.1 hY)
  · unfold factor
    calc
      1-r+r*((1-x)/(1-b)) ≤ (1-r)*(1/(1-b)) + r*(1/(1-b)) := by
        have h₁ := mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hr.2)
        have h₂ := mul_le_mul_of_nonneg_left hYle hr.1
        linarith
      _ = 1/(1-b) := by ring

theorem measurable_factorPower (b s r : ℝ) :
    Measurable (fun x : ℝ => factor b r x ^ s) := by
  unfold factor
  fun_prop

noncomputable def factorRand (X : ℕ → Ω → ℝ) (b s r : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  factor b r (X i ω) ^ s

-- The measurable inputs and pushforward-law identity are precisely the
-- measurable-random-variable form of HasLaw (this avoids a new cache module).
theorem factorPowerData (P : Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    (b s r : ℝ) (hb : 0 < b) (hb1 : b < 1) (hs : 1 ≤ s)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (∀ i, Measurable (factorRand X b s r i)) ∧
    iIndepFun (factorRand X b s r) P ∧
    (∀ i, ∀ᵐ ω ∂P, 0 ≤ factorRand X b s r i ω ∧
      factorRand X b s r i ω ≤ (1/(1-b))^s) ∧
    (∀ i, (∫ ω, factorRand X b s r i ω ∂P) = moment μ b s r) := by
  have hm := measurable_factorPower b s r
  refine ⟨fun i => hm.comp (hX i), ?_, ?_, ?_⟩
  · exact hInd.comp (fun _ x => factor b r x ^ s) (fun _ => hm)
  · intro i
    have hi : ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0:ℝ) 1 :=
      (ae_map_iff (hX i).aemeasurable measurableSet_Icc).1 (by
        rw [hLaw i]
        exact hUnit)
    filter_upwards [hi] with ω hω
    obtain ⟨hlo,hhi⟩ := factor_bounds b r (X i ω) hb hb1 hr hω
    exact ⟨Real.rpow_nonneg hlo s, Real.rpow_le_rpow hlo hhi (by linarith)⟩
  · intro i
    unfold moment factorRand
    rw [← hLaw i, integral_map (hX i).aemeasurable hm.aestronglyMeasurable]

theorem checkedFactorVille (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    (b s r : ℝ) (hb : 0 < b) (hb1 : b < 1) (hs : 1 ≤ s)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hM : 0 < moment μ b s r)
    (u v : ℕ) (a : ℝ) (ha : 0 < a) :
    P {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧
      a ≤ normalized (factorRand X b s r) (moment μ b s r) k ω} ≤
      ENNReal.ofReal (1 / a) := by
  obtain ⟨hm,hi,hB,hMean⟩ := factorPowerData P μ X hX hInd hLaw hUnit b s r hb hb1 hs hr
  exact checkedPositiveMomentVille P (factorRand X b s r) hm hi ((1/(1-b))^s)
    (moment μ b s r) hM hB hMean u v a ha

theorem checkedFactorZero (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    (b s r : ℝ) (hb : 0 < b) (hb1 : b < 1) (hs : 1 ≤ s)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hM : moment μ b s r ≤ 0) :
    ∀ᵐ ω ∂P, ∀ k, 0 < k → pathWealth (factorRand X b s r) k ω = 0 := by
  obtain ⟨hm,_,hB,hMean⟩ := factorPowerData P μ X hX hInd hLaw hUnit b s r hb hb1 hs hr
  exact checkedZeroMoment P (factorRand X b s r) hm ((1/(1-b))^s)
    (moment μ b s r) hM hB hMean

theorem checkedFactorRepresentation (P : Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    (b s r : ℝ) (hb : 0 < b) (hb1 : b < 1) (hs : 1 ≤ s)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hM : 0 < moment μ b s r) :
    ∀ᵐ ω ∂P, ∀ k, pathWealth (factorRand X b s r) k ω =
      (moment μ b s r)^k * normalized (factorRand X b s r) (moment μ b s r) k ω := by
  obtain ⟨_,_,hB,_⟩ := factorPowerData P μ X hX hInd hLaw hUnit b s r hb hb1 hs hr
  filter_upwards [ae_all_iff.2 hB] with ω hω
  intro k
  exact normalized_rep (factorRand X b s r) (moment μ b s r) hM ω
    (fun i => (hω i).1) k

omit [MeasurableSpace Ω] in
theorem checkedFactorRawLog (X : ℕ → Ω → ℝ) (b s r : ℝ) (k : ℕ) (ω : Ω)
    (hpos : ∀ i ∈ range k, 0 < factor b r (X i ω)) :
    pathWealth (factorRand X b s r) k ω =
      Real.exp (s * ∑ i ∈ range k, Real.log (factor b r (X i ω))) := by
  unfold pathWealth wealth factorRand
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  change factor b r (X i ω) ^ s = Real.exp (s * Real.log (factor b r (X i ω)))
  rw [Real.rpow_def_of_pos (hpos i hi), mul_comm]

end FrontierRL.Generic318.Ville
namespace FrontierRL.Generic318.Ville

open MeasureTheory ProbabilityTheory Finset
open FrontierRL.Generic318.Crossing

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def gridLocation (N i : ℕ) : ℝ :=
  1 - (i:ℝ)/(N:ℝ)

theorem gridLocation_mem (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) :
    gridLocation N i ∈ Set.Icc (0:ℝ) 1 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hi' : (i:ℝ) ≤ N := by exact_mod_cast hi
  unfold gridLocation
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hN').2 (by simpa using hi')),
    sub_le_self _ (div_nonneg (Nat.cast_nonneg i) hN'.le)⟩

noncomputable def gridMoment (μ : Measure ℝ) (b s : ℝ) (N i : ℕ) : ℝ :=
  moment μ b s (gridLocation N i)

omit [MeasurableSpace Ω] in
noncomputable def gridRaw (X : ℕ → Ω → ℝ) (b s : ℝ) (N i k : ℕ) (ω : Ω) : ℝ :=
  pathWealth (factorRand X b s (gridLocation N i)) k ω

noncomputable def gridNormalized (μ : Measure ℝ) (X : ℕ → Ω → ℝ)
    (b s : ℝ) (N i k : ℕ) (ω : Ω) : ℝ :=
  normalized (factorRand X b s (gridLocation N i)) (gridMoment μ b s N i) k ω

-- The earlier finite-grid theorem is now instantiated with actual i.i.d.
-- factors and the checked finite Ville bound, including its zero branch.
theorem checkedFactorVilleGrid
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    (b s : ℝ) (hb : 0 < b) (hb1 : b < 1) (hs : 1 ≤ s)
    (J : Finset ℕ) (N u v : ℕ) (L A C κ d C₀ : ℝ)
    (hL : 0 < L) (hN : 0 < N) (hNmax : (N:ℝ) ≤ 2*L)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hd : 0 < d)
    (hlo : κ * L ≤ (u:ℝ)) (hhi : (v:ℝ) ≤ A * L)
    (hJ : J ⊆ range (N+1))
    (hlog : ∀ i ∈ J, 0 < gridMoment μ b s N i →
      Real.log (gridMoment μ b s N i) ≤ C / L - d * (i:ℝ) / (N:ℝ)) :
    P (⋃ i ∈ J, {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧
      Real.exp (s * (L - C₀)) ≤ gridRaw X b s N i k ω}) ≤
      ENNReal.ofReal (Real.exp (-s*L) *
        (Real.exp (s*C₀+A*C)/(1-Real.exp (-(κ*d/2))))) := by
  have hu : 0 < u := by
    have h : 0 < (u:ℝ) := lt_of_lt_of_le (mul_pos hκ hL) hlo
    exact_mod_cast h
  have hr : ∀ i ∈ J, gridLocation N i ∈ Set.Icc (0:ℝ) 1 := by
    intro i hi
    exact gridLocation_mem N i hN (by
      have hh := mem_range.mp (hJ hi)
      omega)
  refine Grid.finiteVilleGridRaw P (gridMoment μ b s N) (gridRaw X b s N)
    (gridNormalized μ X b s N) J N u v L A C κ d s C₀
    hL hN hNmax hC hκ hd hlo hhi hJ hlog ?_ ?_ ?_ ?_
  · intro i k ω
    exact normalized_nonneg (factorRand X b s (gridLocation N i))
      (gridMoment μ b s N i) k ω
  · intro i hi hM a ha
    exact checkedFactorVille P μ X hX hInd hLaw hUnit b s (gridLocation N i)
      hb hb1 hs (hr i hi) hM u v a ha
  · intro i hi hM
    filter_upwards [checkedFactorRepresentation P μ X hX hInd hLaw hUnit b s
      (gridLocation N i) hb hb1 hs (hr i hi) hM] with ω hω
    intro k _ _
    exact hω k
  · intro i hi hM
    filter_upwards [checkedFactorZero P μ X hX hInd hLaw hUnit b s
      (gridLocation N i) hb hb1 hs (hr i hi) hM] with ω hω
    intro k huk _
    exact hω k (lt_of_lt_of_le hu huk)

end FrontierRL.Generic318.Ville

namespace FrontierRL.Generic318.Deficit

open MeasureTheory Real Set Filter
open FrontierRL.Generic318.Gibbs

-- A bounded-law moment is nonnegative, including zero factors.
theorem moment_nonneg (μ : Measure ℝ) (hμ : unitLaw μ) {a s r : ℝ}
    (ha : a < 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    0 ≤ moment μ a s r := by
  apply integral_nonneg_of_ae
  filter_upwards [hμ] with x hx
  exact Real.rpow_nonneg (factor_nonneg ha hr₀ hr₁ hx.2) s

-- Convexity in the mixture coefficient holds throughout the closed
-- interval, including when the endpoint factor vanishes.
theorem momentConvexParameter (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : unitLaw μ) {a s : ℝ} (ha : a < 1) (hs : 1 ≤ s) :
    ConvexOn ℝ (Icc 0 1) (fun r => moment μ a s r) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro r hr q hq p t hp ht hpt
  have hi := factorPow_integrable μ hμ a r s (by linarith)
  have hj := factorPow_integrable μ hμ a q s (by linarith)
  simp only [smul_eq_mul, moment]
  calc
    (∫ x, factor a (p*r+t*q) x ^ s ∂μ) ≤
        ∫ x, p * factor a r x ^ s + t * factor a q x ^ s ∂μ := by
      apply integral_mono_ae (factorPow_integrable μ hμ a _ s (by linarith))
        ((hi.const_mul p).add (hj.const_mul t))
      filter_upwards [hμ] with x hx
      have hfr := factor_nonneg ha hr.1 hr.2 hx.2
      have hfq := factor_nonneg ha hq.1 hq.2 hx.2
      have hh := (convexOn_rpow hs).2 (show factor a r x ∈ Ici 0 from hfr)
        (show factor a q x ∈ Ici 0 from hfq) hp ht hpt
      simp only [smul_eq_mul] at hh
      have heq : factor a (p*r+t*q) x = p*factor a r x + t*factor a q x := by
        unfold factor
        nlinarith
      rwa [heq]
    _ = _ := by
      rw [integral_add (hi.const_mul p) (hj.const_mul t), integral_const_mul, integral_const_mul]

-- Strict interior deficit follows from strict convexity of the power
-- and the mean assumption. If the integral inequality were an equality,
-- the factor at one would equal one almost surely, contradicting its
-- strictly smaller first moment.
theorem strictInteriorMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s η : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hη : 0 < η) (hη₁ : η < 1) (hend : moment μ a s 1 ≤ 1) :
    moment μ a s η < 1 := by
  have ha₁ := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  let f := fun x : ℝ => factor a η x ^ s
  let g := fun x : ℝ => (1-η) + η * factor a 1 x ^ s
  have hi := factorPow_integrable μ hμ a η s (by linarith)
  have hj := factorPow_integrable μ hμ a 1 s (by linarith)
  have hfi : Integrable f μ := hi
  have hgi : Integrable g μ := (integrable_const (1-η)).add (hj.const_mul η)
  have hpoint : f ≤ᵐ[μ] g := by
    filter_upwards [hμ] with x hx
    have hy : 0 ≤ Y a x := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha₁.le)
    have hh := (convexOn_rpow hs.le).2
      (by norm_num : (1 : ℝ) ∈ Ici 0) (show Y a x ∈ Ici 0 from hy)
      (sub_nonneg.mpr hη₁.le) hη.le (by ring)
    simpa [f, g, factor, Y, smul_eq_mul] using hh
  have hstrict : (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
    apply lt_of_le_of_ne (integral_mono_ae hfi hgi hpoint)
    intro heq
    have hfeq := (integral_eq_iff_of_ae_le hfi hgi hpoint).mp heq
    have hyeq : (fun x : ℝ => Y a x) =ᵐ[μ] (fun _ => 1) := by
      filter_upwards [hμ, hfeq] with x hx hfg
      by_contra hyne
      have hy : 0 ≤ Y a x := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr ha₁.le)
      have hh := (strictConvexOn_rpow hs).2
        (by norm_num : (1 : ℝ) ∈ Ici 0) (show Y a x ∈ Ici 0 from hy)
        (Ne.symm hyne) (sub_pos.mpr hη₁) hη (by ring)
      have hlt : f x < g x := by
        simpa [f, g, factor, Y, smul_eq_mul] using hh
      exact hlt.ne hfg
    have hh := integral_congr_ae hyeq
    have hOne := Root.checkedEndpointOneLt μ hμ ha
    rw [Root.checkedEndpoint] at hOne
    simp only [Real.rpow_one] at hOne
    rw [hh] at hOne
    simp at hOne
  have hgiEq : (∫ x, g x ∂μ) = (1-η) + η * moment μ a s 1 := by
    unfold g moment
    rw [integral_add (integrable_const (1-η)) (hj.const_mul η), integral_const, integral_const_mul]
    simp
  calc
    moment μ a s η = (∫ x, f x ∂μ) := rfl
    _ < ∫ x, g x ∂μ := hstrict
    _ = (1-η) + η * moment μ a s 1 := hgiEq
    _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hend hη.le]

-- Fixed strictly positive chord-slope loss on the interval [η,1].
theorem linearMomentDeficit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s η : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hη : 0 < η) (hη₁ : η < 1) (hend : moment μ a s 1 ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ∈ Icc η 1,
      moment μ a s r ≤ 1 - d * (1-r) := by
  have ha₁ := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  have hηloss := strictInteriorMoment μ hμ ha hs hη hη₁ hend
  let d := (1-moment μ a s η)/(1-η)
  refine ⟨d, div_pos (sub_pos.mpr hηloss) (sub_pos.mpr hη₁), ?_⟩
  intro r hr
  let p := (1-r)/(1-η)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hη₁.le)
  have hp₁ : p ≤ 1 := (div_le_one (sub_pos.mpr hη₁)).mpr (by linarith [hr.1])
  have hmix : p * η + (1-p) * 1 = r := by
    dsimp [p]
    field_simp [(sub_pos.mpr hη₁).ne']; ring
  have hh := (momentConvexParameter μ hμ ha₁ hs.le).2
    (show η ∈ Icc 0 1 from ⟨hη.le,hη₁.le⟩) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    hp (sub_nonneg.mpr hp₁) (by ring : p + (1-p) = 1)
  simp only [smul_eq_mul] at hh
  rw [hmix] at hh
  calc
    moment μ a s r ≤ p * moment μ a s η + (1-p) * moment μ a s 1 := hh
    _ ≤ p * moment μ a s η + (1-p) * 1 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hend (sub_nonneg.mpr hp₁)) _
    _ = 1 - d * (1-r) := by
      dsimp [d, p]
      ring

-- Moving the centering target upward scales each nonnegative factor
-- by at most (1-a)/(1-b). Integrating after taking powers is valid also
-- for zero factors and atoms at the endpoints.
theorem targetMomentRatio (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : unitLaw μ) {a b r s : ℝ} (hab : a ≤ b) (hb : b < 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hs : 0 ≤ s) :
    moment μ b s r ≤ ((1-a)/(1-b)) ^ s * moment μ a s r := by
  have ha := hab.trans_lt hb
  let H := (1-a)/(1-b)
  have hH : 0 < H := div_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hH₁ : 1 ≤ H := (le_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)
  have hi := factorPow_integrable μ hμ a r s hs
  unfold moment
  rw [← integral_const_mul]
  apply integral_mono_ae (factorPow_integrable μ hμ b r s hs) (hi.const_mul _)
  filter_upwards [hμ] with x hx
  have hfa := factor_nonneg ha hr₀ hr₁ hx.2
  have hfb := factor_nonneg hb hr₀ hr₁ hx.2
  have heq : factor b r x = H*factor a r x - (H-1)*(1-r) := by
    unfold factor H
    field_simp [(sub_pos.mpr ha).ne', (sub_pos.mpr hb).ne']; ring
  have hle : factor b r x ≤ H * factor a r x := by
    rw [heq]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hH₁) (sub_nonneg.mpr hr₁))
  change factor b r x ^ s ≤ H ^ s * factor a r x ^ s
  rw [← Real.mul_rpow hH.le hfa]
  exact Real.rpow_le_rpow hfb hle hs

-- On the unit interval the chord from zero to one bounds exponential
-- growth by a fixed linear function.
theorem expUnitChord {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    Real.exp z - 1 ≤ (Real.exp 1 - 1) * z := by
  have hh := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ))
    (sub_nonneg.mpr hz₁) hz₀ (by ring : 1-z+z=1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero, mul_one] at hh
  linarith

-- Quantitative perturbation by 1/L with no regularity assumption on
-- the law. The constant is explicit and independent of r.
theorem momentPerturbation (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : unitLaw μ) {a s r L : ℝ} (ha : a < 1) (hs : 1 < s)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hML : moment μ a s r ≤ 1)
    (hL : 2*s/(1-a) ≤ L) :
    a + 1/L < 1 ∧
    moment μ (a+1/L) s r ≤ moment μ a s r +
      ((Real.exp 1 - 1) * (2*s/(1-a))) / L := by
  have haΔ := sub_pos.mpr ha
  have hLpos : 0 < L := (div_pos (by linarith : 0 < 2*s) haΔ).trans_le hL
  have hΔL : 2*s ≤ L * (1-a) := (div_le_iff₀ haΔ).mp hL
  have hhalf : 1/L ≤ (1-a)/2 := by
    apply (div_le_iff₀ hLpos).mpr
    linarith
  let b := a+1/L
  have hab : a ≤ b := by dsimp [b]; exact le_add_of_nonneg_right (by positivity)
  have hb : b < 1 := by dsimp [b]; linarith
  refine ⟨hb, ?_⟩
  let H := (1-a)/(1-b)
  have hH : 0 < H := div_pos haΔ (sub_pos.mpr hb)
  have hden : (1-a)/2 ≤ 1-b := by dsimp [b]; linarith
  have hratio : H - 1 = (1/L)/(1-b) := by
    dsimp [H]
    rw [div_sub_one (sub_pos.mpr hb).ne']
    congr 1
    dsimp [b]
    ring
  have hlogH : Real.log H ≤ (2/(1-a))/L := by
    calc
      Real.log H ≤ H - 1 := Real.log_le_sub_one_of_pos hH
      _ = (1/L)/(1-b) := hratio
      _ ≤ (1/L)/((1-a)/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (2/(1-a))/L := by field_simp [haΔ.ne', hLpos.ne']
  let z := (2*s/(1-a))/L
  have hz₀ : 0 ≤ z := by dsimp [z]; positivity
  have hz₁ : z ≤ 1 := (div_le_one hLpos).mpr hL
  have hpow : H ^ s ≤ Real.exp z := by
    rw [Real.rpow_def_of_pos hH]
    apply Real.exp_le_exp.mpr
    calc
      Real.log H * s ≤ ((2/(1-a))/L) * s :=
        mul_le_mul_of_nonneg_right hlogH (by linarith)
      _ = z := by dsimp [z]; ring
  have hme := moment_nonneg μ hμ ha (s := s) hr₀ hr₁
  have he : 0 ≤ Real.exp z - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz₀)
  change moment μ b s r ≤ _
  calc
    moment μ b s r ≤ H ^ s * moment μ a s r :=
      targetMomentRatio μ hμ hab hb hr₀ hr₁ (by linarith)
    _ ≤ Real.exp z * moment μ a s r := mul_le_mul_of_nonneg_right hpow hme
    _ = moment μ a s r + (Real.exp z-1)*moment μ a s r := by ring
    _ ≤ moment μ a s r + (Real.exp z-1) := by
      simpa only [mul_one] using add_le_add_left (mul_le_mul_of_nonneg_left hML he) _
    _ ≤ moment μ a s r + (Real.exp 1 - 1)*z :=
      add_le_add_left (expUnitChord hz₀ hz₁) _
    _ = _ := by dsimp [z]; ring

-- Uniform moment and log-moment caps for the perturbed target. These
-- constants depend only on the fixed law, original target, exponent,
-- and left endpoint η.
theorem checkedLinearMomentCap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s η : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hη : 0 < η) (hη₁ : η < 1) (hend : moment μ a s 1 ≤ 1) :
    ∃ d C L₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ r ∈ Icc η 1,
        a+1/L < 1 ∧
        moment μ (a+1/L) s r ≤ 1-d*(1-r)+C/L ∧
        (0 < moment μ (a+1/L) s r →
          Real.log (moment μ (a+1/L) s r) ≤ C/L-d*(1-r)) := by
  have ha₁ := ha.trans_le (Root.checkedMeanLeOne μ hμ)
  obtain ⟨d, hd, hcap⟩ := linearMomentDeficit μ hμ ha hs hη hη₁ hend
  let L₀ := 2*s/(1-a)
  have hL₀ : 0 < L₀ := div_pos (by linarith) (sub_pos.mpr ha₁)
  let C := (Real.exp 1 - 1) * L₀
  have hC : 0 < C := mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)) hL₀
  refine ⟨d, C, L₀, hd, hC, hL₀, ?_⟩
  intro L hL r hr
  have hmd := hcap r hr
  have hm₁ : moment μ a s r ≤ 1 :=
    hmd.trans (sub_le_self _ (mul_nonneg hd.le (sub_nonneg.mpr hr.2)))
  obtain ⟨hb, hpert⟩ := momentPerturbation μ hμ ha₁ hs
    (hη.le.trans hr.1) hr.2 hm₁ hL
  have hpert' : moment μ (a+1/L) s r ≤ moment μ a s r + C/L := hpert
  have htotal := hpert'.trans (add_le_add_right hmd (C/L))
  refine ⟨hb, htotal, ?_⟩
  intro hmpos
  have hlog := Real.log_le_sub_one_of_pos hmpos
  linarith

-- The grid-indexed form of the log cap matches Grid.finiteVilleGridRaw.
-- It applies on the whole subgrid above η.
theorem checkedGridMomentCap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : unitLaw μ) {a s η : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hη : 0 < η) (hη₁ : η < 1) (hend : moment μ a s 1 ≤ 1) :
    ∃ d C L₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ N i : ℕ, 0 < N →
        η ≤ 1 - (i : ℝ)/(N : ℝ) →
        a+1/L < 1 ∧
        moment μ (a+1/L) s (1-(i : ℝ)/(N : ℝ)) ≤
          1-d*(i : ℝ)/(N : ℝ)+C/L ∧
        (0 < moment μ (a+1/L) s (1-(i : ℝ)/(N : ℝ)) →
          Real.log (moment μ (a+1/L) s (1-(i : ℝ)/(N : ℝ))) ≤
            C/L-d*(i : ℝ)/(N : ℝ)) := by
  obtain ⟨d, C, L₀, hd, hC, hL₀, hcap⟩ := checkedLinearMomentCap μ hμ ha hs hη hη₁ hend
  refine ⟨d,C,L₀,hd,hC,hL₀,?_⟩
  intro L hL N i hN hi
  have hq₁ : 1 - (i : ℝ)/(N : ℝ) ≤ 1 := by
    apply sub_le_self
    positivity
  obtain ⟨hb, hm, hl⟩ := hcap L hL (1-(i : ℝ)/(N : ℝ)) ⟨hi,hq₁⟩
  refine ⟨hb, ?_, ?_⟩
  · convert hm using 1; ring
  · intro hp
    convert hl hp using 1; ring

end FrontierRL.Generic318.Deficit
namespace FrontierRL.Generic318.Deficit

open MeasureTheory Real Set

-- The actual law's moments supply the log cap on the retained mesh.
-- Combining with the verified rounding and probability inequalities gives
-- the restricted continuous-crossing estimate. Only the pathwise and
-- Ville inputs from the logged process remain.
theorem checkedMomentGridCrossing
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : unitLaw μ)
    {a s η A κ : ℝ} (ha : a < mean μ) (hs : 1 < s)
    (hη : 0 < η) (hη₁ : η < 1) (hκ : 0 < κ)
    (hend : moment μ a s 1 ≤ 1) :
    ∃ d C L₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L →
      ∀ N u v : ℕ, 0 < N → L ≤ (N : ℝ) → (N : ℝ) ≤ 2*L →
      2 ≤ η*L → κ*L ≤ (u : ℝ) → (v : ℝ) ≤ A*L →
      ∀ (S : ℕ → Ω → ℝ → ℝ) (W Z : ℕ → ℕ → Ω → ℝ)
        (valid : ℕ → Ω → ℝ → Prop),
      let M : ℕ → ℝ := fun i => moment μ (a+1/L) s (1-(i : ℝ)/(N : ℝ))
      let J := (Finset.range (N+1)).filter (fun i : ℕ => η/2 ≤ 1-(i : ℝ)/(N : ℝ))
      (∀ i k ω, 0 ≤ Z i k ω) →
      (∀ i ∈ J, 0 < M i → ∀ q : ℝ, 0 < q →
        ν {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ q ≤ Z i k ω} ≤ ENNReal.ofReal (1/q)) →
      (∀ i ∈ J, 0 < M i → ∀ᵐ ω ∂ν, ∀ k, u ≤ k → k ≤ v →
        W i k ω = M i ^ k * Z i k ω) →
      (∀ i ∈ J, M i ≤ 0 → ∀ᵐ ω ∂ν, ∀ k, u ≤ k → k ≤ v → W i k ω = 0) →
      (∀ᵐ ω ∂ν, ∀ k r, u ≤ k → k ≤ v → η ≤ r → r ≤ 1 →
        valid k ω r → L < S k ω r →
        ConcaveOn ℝ (Icc 0 r) (S k ω) ∧ S k ω 0 = 0 ∧
        ∀ i, i ≤ N → η/2 ≤ 1-(i : ℝ)/(N : ℝ) →
          1-(i : ℝ)/(N : ℝ) ≤ r →
          Real.exp (s*S k ω (1-(i : ℝ)/(N : ℝ))) ≤ W i k ω) →
      ν {ω | ∃ k r, u ≤ k ∧ k ≤ v ∧ η ≤ r ∧ r ≤ 1 ∧
        valid k ω r ∧ L < S k ω r} ≤
        ENNReal.ofReal (Real.exp (-s*L) *
          (Real.exp (s*(1/η)+A*C)/(1-Real.exp (-(κ*d/2))))) := by
  obtain ⟨d,C,L₀,hd,hC,hL₀,hcap⟩ := checkedGridMomentCap μ hμ ha hs
    (show 0 < η/2 by positivity) (show η/2 < 1 by linarith) hend
  refine ⟨d,C,L₀,hd,hC,hL₀,?_⟩
  intro L hL N u v hN hNL hNmax hetaL hlo hhi S W Z valid
  dsimp only
  intro hZ hVille hRep hZero hpath
  let M : ℕ → ℝ := fun i => moment μ (a+1/L) s (1-(i : ℝ)/(N : ℝ))
  let J := (Finset.range (N+1)).filter (fun i : ℕ => η/2 ≤ 1-(i : ℝ)/(N : ℝ))
  have hLp := hL₀.trans_le hL
  have hgrid := Grid.crossingToRawGrid ν S W valid N u v L η (s)
    hLp hη (by linarith) hNL hetaL hpath
  refine hgrid.trans ?_
  apply Grid.finiteVilleGridRaw ν M W Z J N u v L A C κ d s (1/η)
    hLp hN hNmax hC.le hκ hd hlo hhi
  · exact Finset.filter_subset _ _
  · intro i hi hM
    exact (hcap L hL N i hN (Finset.mem_filter.mp hi).2).2.2 hM
  · exact hZ
  · exact hVille
  · exact hRep
  · exact hZero

end FrontierRL.Generic318.Deficit
namespace FrontierRL.Generic318.Small

open MeasureTheory Real Set Finset
open FrontierRL.Generic318.Dual

-- For fixed original target a, a uniform cap on individual log factors
-- under the small upward perturbation of the target.
noncomputable def gainCap (a : ℝ) : ℝ := 2/(1-a)

noncomputable def countRate (a : ℝ) : ℝ := 1/gainCap a

noncomputable def weightFloor (a A : ℝ) : ℝ :=
  min (1/2) (1/(A*gainCap a))

theorem gainCap_pos {a : ℝ} (ha : a < 1) : 0 < gainCap a :=
  div_pos (by norm_num) (sub_pos.mpr ha)

theorem countRate_pos {a : ℝ} (ha : a < 1) : 0 < countRate a :=
  one_div_pos.mpr (gainCap_pos ha)

theorem weightFloor_range {a A : ℝ} (ha : a < 1) (hA : 0 < A) :
    0 < weightFloor a A ∧ weightFloor a A < 1 := by
  unfold weightFloor
  exact ⟨lt_min (by norm_num) (one_div_pos.mpr (mul_pos hA (gainCap_pos ha))),
    (min_le_left _ _).trans_lt (by norm_num)⟩

-- The target b stays bounded away from one uniformly for L above the gain cap.
theorem perturbedTargetBounds {a L : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hL : gainCap a ≤ L) :
    0 < L ∧ 0 < a+1/L ∧ a+1/L < 1 ∧ (1-a)/2 ≤ 1-(a+1/L) := by
  have hLp := (gainCap_pos ha₁).trans_le hL
  have hhalf : 1/L ≤ (1-a)/2 := by
    apply (div_le_iff₀ hLp).mpr
    unfold gainCap at hL
    have hh := (div_le_iff₀ (sub_pos.mpr ha₁)).mp hL
    linarith
  refine ⟨hLp, by positivity, by linarith, by linarith⟩

-- At an interior weight, log g is at most r times the fixed gain cap.
theorem logFactorCap {a b r x : ℝ} (ha₁ : a < 1)
    (hb : b < 1) (hden : (1-a)/2 ≤ 1-b)
    (hr : r ∈ Set.Ico (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Real.log (factor b r x) ≤ gainCap a * r := by
  have hpos := checkedFactorPositive hb hr hx
  have hfrac : 1/(1-b) ≤ gainCap a := by
    unfold gainCap
    calc
      1/(1-b) ≤ 1/((1-a)/2) :=
        one_div_le_one_div_of_le (by linarith) hden
      _ = 2/(1-a) := by field_simp [(sub_pos.mpr ha₁).ne']
  calc
    Real.log (factor b r x) ≤ factor b r x - 1 :=
      Real.log_le_sub_one_of_pos hpos
    _ = (r/(1-b))*(b-x) := checkedFactorMinusOne hb
    _ ≤ (r/(1-b))*1 :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1])
        (div_nonneg hr.1 (sub_nonneg.mpr hb.le))
    _ = (1/(1-b))*r := by ring
    _ ≤ gainCap a * r := mul_le_mul_of_nonneg_right hfrac hr.1

theorem prefixLogCap (reward : ℕ → ℝ) (hx : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) {a b r : ℝ} (ha₁ : a < 1) (hb : b < 1)
    (hden : (1-a)/2 ≤ 1-b) (hr : r ∈ Set.Ico (0:ℝ) 1) :
    prefixLogSum reward k b r ≤ (k:ℝ) * (gainCap a * r) := by
  unfold prefixLogSum
  calc
    (∑ i ∈ Finset.range k, Real.log (factor b r (reward i))) ≤
        ∑ _i ∈ Finset.range k, gainCap a * r :=
      Finset.sum_le_sum (fun i _ => logFactorCap ha₁ hb hden hr (hx i))
    _ = _ := by simp

-- A positive crossing with at most A L observations must be in the cone
-- k≥κL and r≥η with constants independent of L.
theorem checkedCrossingCone (reward : ℕ → ℝ)
    (hx : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    {a b A L r : ℝ} {k : ℕ}
    (ha₁ : a < 1) (hb : b < 1) (hden : (1-a)/2 ≤ 1-b)
    (hA : 0 < A) (hL : 0 < L)
    (hr : r ∈ Set.Ico (0:ℝ) 1) (hk : (k:ℝ) ≤ A*L)
    (hcross : L < prefixLogSum reward k b r) :
    countRate a * L < (k:ℝ) ∧ weightFloor a A ≤ r := by
  have hB := gainCap_pos ha₁
  have hs := prefixLogCap reward hx k ha₁ hb hden hr
  have hcount : L < (k:ℝ)*gainCap a := by
    calc
      L < (k:ℝ)*(gainCap a*r) := hcross.trans_le hs
      _ ≤ (k:ℝ)*gainCap a :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB.le hr.2.le) (Nat.cast_nonneg k)
  have hκ : countRate a * L < (k:ℝ) := by
    unfold countRate
    rw [one_div_mul_eq_div]
    apply (div_lt_iff₀ hB).mpr
    exact hcount
  have hrgt : L < (A*L)*(gainCap a*r) :=
    (hcross.trans_le hs).trans_le (mul_le_mul_of_nonneg_right hk (mul_nonneg hB.le hr.1))
  have hrbound : 1/(A*gainCap a) < r := by
    apply (div_lt_iff₀ (mul_pos hA hB)).mpr
    have hh : L*1 < L*(r*(A*gainCap a)) := by
      convert hrgt using 1 <;> ring
    exact lt_of_mul_lt_mul_left hh hL.le
  exact ⟨hκ, (min_le_right _ _).trans hrbound.le⟩

-- Apply the checked variational witness extraction to the empirical prefix.
theorem variationalWitness (reward : ℕ → ℝ)
    (hx : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    {b L : ℝ} (hb : b ∈ Set.Ico (0:ℝ) 1) {k : ℕ} (hk : 0 < k)
    (hcross : L < (k:ℝ)*variationalDivergence reward k b) :
    ∃ r ∈ Set.Ico (0:ℝ) 1, L < prefixLogSum reward k b r := by
  obtain ⟨r, hr, hw⟩ := checkedInteriorWitness hk (fun i : Fin k => hx i.val) hb hcross
  exact ⟨r,hr,by rwa [checkedPrefixLogSum] at hw⟩

end FrontierRL.Generic318.Small
namespace FrontierRL.Generic318.Small

open MeasureTheory ProbabilityTheory Real Set Finset
open FrontierRL.Generic318.Dual
open FrontierRL.Generic318.Ville

-- The common supported pushforward law implies simultaneous support
-- of all coordinates almost surely.
theorem aeSupportedCoordinates {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℝ) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hLaw : ∀ i, Measure.map (X i) P = μ)
    (hUnit : unitLaw μ) :
    ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc (0:ℝ) 1 := by
  apply ae_all_iff.2
  intro i
  apply (ae_map_iff (hX i).aemeasurable measurableSet_Icc).1
  rwa [hLaw i]

-- The restricted event bound is instantiated with the actual i.i.d.
-- powered factors, concave prefix log sums, and the cone restrictions.
-- All constants are independent of the threshold and the prefix length.
theorem checkedSmallLogCrossing
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    {a s A : ℝ} (ha : 0 < a) (haMean : a < mean μ) (hs : 1 < s)
    (hA : 0 < A) (hend : moment μ a s 1 ≤ 1) :
    ∃ K L₁ : ℝ, 0 < K ∧ 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L →
      P {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
        ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k (a+1/L) r} ≤
        ENNReal.ofReal (K*Real.exp (-s*L)) := by
  have ha₁ := haMean.trans_le (Root.checkedMeanLeOne μ hUnit)
  let κ := countRate a
  let η := weightFloor a A
  have hκ : 0 < κ := countRate_pos ha₁
  have ⟨hη, hη₁⟩ := weightFloor_range ha₁ hA
  have hη' : 0 < η := hη
  have hη₁' : η < 1 := hη₁
  obtain ⟨d,C,L₀,hd,hC,hL₀,hbridge⟩ :=
    Deficit.checkedMomentGridCrossing P μ hUnit haMean hs hη' hη₁' hκ hend (A := A)
  let K := Real.exp (s*(1/η)+A*C)/(1-Real.exp (-(κ*d/2)))
  have hK : 0 < K := div_pos (Real.exp_pos _) (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hκ hd])))
  let L₁ := max 1 (max (gainCap a) (max (2/η) L₀))
  have hL₁ : 0 < L₁ := (by norm_num : (0:ℝ) < 1).trans_le (le_max_left _ _)
  refine ⟨K,L₁,hK,hL₁,?_⟩
  intro L hL
  have hLpos := hL₁.trans_le hL
  have hLone : 1 ≤ L := (le_max_left _ _).trans hL
  have hLB : gainCap a ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLη : 2/η ≤ L := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hLdef : L₀ ≤ L := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hηL : 2 ≤ η*L := by simpa [mul_comm] using (div_le_iff₀ hη').mp hLη
  let b := a+1/L
  obtain ⟨_,hb,hb1,hden⟩ := perturbedTargetBounds ha ha₁ hLB
  have hb' : 0 < b := hb
  have hb1' : b < 1 := hb1
  let N := ⌈L⌉₊
  let u := ⌈κ*L⌉₊
  let v := ⌊A*L⌋₊
  obtain ⟨hN,hNL,hNmax⟩ := Grid.ceilMesh hLone
  have hu : κ*L ≤ (u:ℝ) := Nat.le_ceil _
  have hv : (v:ℝ) ≤ A*L := Nat.floor_le (mul_nonneg hA.le hLpos.le)
  have hupos : 0 < u := by
    have hh : 0 < (u:ℝ) := (mul_pos hκ hLpos).trans_le hu
    exact_mod_cast hh
  let S : ℕ → Ω → ℝ → ℝ := fun k ω r => prefixLogSum (fun i => X i ω) k b r
  let W := gridRaw X b s N
  let Z := gridNormalized μ X b s N
  let valid : ℕ → Ω → ℝ → Prop := fun _ _ r => r < 1
  let M := gridMoment μ b s N
  let J := (Finset.range (N+1)).filter (fun i : ℕ => η/2 ≤ 1-(i : ℝ)/(N : ℝ))
  have hloc : ∀ i ∈ J, gridLocation N i ∈ Icc (0:ℝ) 1 := by
    intro i hi
    exact gridLocation_mem N i hN (Nat.le_of_lt_succ (Finset.mem_range.mp
      (Finset.mem_filter.mp hi).1))
  have hZ : ∀ i k ω, 0 ≤ Z i k ω := by
    intro i k ω
    exact normalized_nonneg (factorRand X b s (gridLocation N i)) (M i) k ω
  have hVille : ∀ i ∈ J, 0 < M i → ∀ q : ℝ, 0 < q →
      P {ω | ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ q ≤ Z i k ω} ≤ ENNReal.ofReal (1/q) := by
    intro i hi hM q hq
    exact checkedFactorVille P μ X hX hInd hLaw hUnit b s (gridLocation N i)
      hb' hb1' hs.le (hloc i hi) hM u v q hq
  have hRep : ∀ i ∈ J, 0 < M i → ∀ᵐ ω ∂P, ∀ k, u ≤ k → k ≤ v →
      W i k ω = M i ^ k * Z i k ω := by
    intro i hi hM
    filter_upwards [checkedFactorRepresentation P μ X hX hInd hLaw hUnit b s
      (gridLocation N i) hb' hb1' hs.le (hloc i hi) hM] with ω hw
    intro k _ _
    exact hw k
  have hZero : ∀ i ∈ J, M i ≤ 0 → ∀ᵐ ω ∂P, ∀ k, u ≤ k → k ≤ v → W i k ω = 0 := by
    intro i hi hM
    filter_upwards [checkedFactorZero P μ X hX hInd hLaw hUnit b s
      (gridLocation N i) hb' hb1' hs.le (hloc i hi) hM] with ω hw
    intro k hk _
    exact hw k (hupos.trans_le hk)
  have hsupport := aeSupportedCoordinates P μ X hX hLaw hUnit
  have hpath : ∀ᵐ ω ∂P, ∀ k r, u ≤ k → k ≤ v → η ≤ r → r ≤ 1 →
      valid k ω r → L < S k ω r →
      ConcaveOn ℝ (Icc 0 r) (S k ω) ∧ S k ω 0 = 0 ∧
      ∀ i, i ≤ N → η/2 ≤ 1-(i : ℝ)/(N : ℝ) →
        1-(i : ℝ)/(N : ℝ) ≤ r →
        Real.exp (s*S k ω (1-(i : ℝ)/(N : ℝ))) ≤ W i k ω := by
    filter_upwards [hsupport] with ω hx
    intro k r _ _ _ _ hvalid _
    have hr₁ : r < 1 := hvalid
    have hF := checkedLogSumConcave (fun i : Fin k => hx i.val) hb1'
    refine ⟨⟨convex_Icc _ _, ?_⟩,?_,?_⟩
    · intro p hp q hq α β hα hβ hab
      have hp' : p ∈ Ico (0:ℝ) 1 := ⟨hp.1, hp.2.trans_lt hr₁⟩
      have hq' : q ∈ Ico (0:ℝ) 1 := ⟨hq.1, hq.2.trans_lt hr₁⟩
      have hh := hF.2 hp' hq' hα hβ hab
      change α • logSum (fun i : Fin k => X i.val ω) b p +
        β • logSum (fun i : Fin k => X i.val ω) b q ≤
        logSum (fun i : Fin k => X i.val ω) b (α • p + β • q) at hh
      rw [checkedPrefixLogSum (fun i => X i ω) k b p,
        checkedPrefixLogSum (fun i => X i ω) k b q,
        checkedPrefixLogSum (fun i => X i ω) k b (α • p + β • q)] at hh
      exact hh
    · exact (checkedPrefixLogSum (fun i => X i ω) k b 0).symm.trans
        (checkedZeroLogSum _ _)
    · intro i _ hiq hqr
      have hq : gridLocation N i ∈ Ico (0:ℝ) 1 :=
        ⟨(show 0 ≤ η/2 by positivity).trans hiq, hqr.trans_lt hr₁⟩
      change Real.exp (s*prefixLogSum (fun j => X j ω) k b (gridLocation N i)) ≤
        Crossing.pathWealth (factorRand X b s (gridLocation N i)) k ω
      rw [checkedFactorRawLog X b s (gridLocation N i) k ω
        (fun j _ => checkedFactorPositive hb1' hq (hx j))]
      rfl
  have hbound := hbridge L hLdef N u v hN hNL hNmax hηL hu hv S W Z valid
    hZ hVille hRep hZero hpath
  have hsub : {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
      ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k (a+1/L) r}
      ≤ᵐ[P] {ω | ∃ k r, u ≤ k ∧ k ≤ v ∧ η ≤ r ∧ r ≤ 1 ∧
      valid k ω r ∧ L < S k ω r} := by
    filter_upwards [hsupport] with ω hx
    rintro ⟨k,_,hk,r,hr,hcross⟩
    obtain ⟨hκk,hηr⟩ := checkedCrossingCone (fun i => X i ω) hx
      ha₁ hb1 hden hA hLpos hr hk hcross
    have huk : u ≤ k := Nat.ceil_le.mpr hκk.le
    have hkv : k ≤ v := Nat.le_floor hk
    exact ⟨k,r,huk,hkv,hηr,hr.2.le,hr.2,hcross⟩
  exact (measure_mono_ae hsub).trans (by simpa only [K, mul_comm] using hbound)

-- A probability bound directly on the count-scaled finite empirical
-- variational oracle, with no oracle-measurability assumption needed.
theorem checkedSmallVariational
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    {a s A : ℝ} (ha : 0 < a) (haMean : a < mean μ) (hs : 1 < s)
    (hA : 0 < A) (hend : moment μ a s 1 ≤ 1) :
    ∃ K L₁ : ℝ, 0 < K ∧ 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L →
      P {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
        L < (k:ℝ)*variationalDivergence (fun i => X i ω) k (a+1/L)} ≤
        ENNReal.ofReal (K*Real.exp (-s*L)) := by
  obtain ⟨K,L₁,hK,hL₁,hbound⟩ :=
    checkedSmallLogCrossing P μ X hX hInd hLaw hUnit ha haMean hs hA hend
  have ha₁ := haMean.trans_le (Root.checkedMeanLeOne μ hUnit)
  refine ⟨K,max L₁ (gainCap a),hK,hL₁.trans_le (le_max_left _ _),?_⟩
  intro L hL
  have hLa : gainCap a ≤ L := (le_max_right _ _).trans hL
  obtain ⟨_,hb,hb1,_⟩ := perturbedTargetBounds ha ha₁ hLa
  have hsub : {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
      L < (k:ℝ)*variationalDivergence (fun i => X i ω) k (a+1/L)}
      ≤ᵐ[P] {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
      ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k (a+1/L) r} := by
    filter_upwards [aeSupportedCoordinates P μ X hX hLaw hUnit] with ω hx
    rintro ⟨k,hk₁,hk₂,hcross⟩
    exact ⟨k,hk₁,hk₂,variationalWitness (fun i => X i ω) hx ⟨hb.le,hb1⟩ hk₁ hcross⟩
  exact (measure_mono_ae hsub).trans (hbound L ((le_max_left _ _).trans hL))

end FrontierRL.Generic318.Small
namespace FrontierRL.Generic318.Small

open MeasureTheory Real Set Finset Filter
open FrontierRL.Generic318.Dual

-- A strict finite log-sum crossing has a rational interior witness.
-- Only local continuity at the crossing point is necessary.
theorem rationalInteriorWitness {k : ℕ} (values : Fin k → ℝ)
    (hx : ∀ i, values i ∈ Icc (0:ℝ) 1) {b r L : ℝ}
    (hb : b < 1) (hr : r ∈ Ico (0:ℝ) 1) (hL : 0 < L)
    (hcross : L < logSum values b r) :
    ∃ q : ℚ, (q:ℝ) ∈ Ico (0:ℝ) 1 ∧ L < logSum values b (q:ℝ) := by
  have hr0 : 0 < r := by
    by_contra! hn
    have hzero : r = 0 := le_antisymm hn hr.1
    rw [hzero, checkedZeroLogSum] at hcross
    linarith
  have hc := checkedLogSumContinuity values b r (fun i =>
    (checkedFactorPositive hb hr (hx i)).ne')
  have he : ∀ᶠ t in nhds r, L < logSum values b t :=
    ContinuousAt.eventually_lt continuousAt_const hc hcross
  have hp : ∀ᶠ t in nhds r, 0 < t := eventually_gt_nhds hr0
  have hlt : ∀ᶠ t in nhds r, t < 1 := eventually_lt_nhds hr.2
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (he.and (hp.and hlt))
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show r-ε < r by linarith)
  have hdist : dist (q:ℝ) r < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hh := hball hdist
  exact ⟨q,⟨hh.2.1.le,hh.2.2⟩,hh.1⟩

theorem measurablePrefixLog
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (k : ℕ) (b r : ℝ) :
    Measurable (fun ω => prefixLogSum (fun i => X i ω) k b r) := by
  have hm : ∀ i, Measurable (fun ω => Real.log (factor b r (X i ω))) := by
    intro i
    exact (Real.measurable_log.comp (Gibbs.continuous_factor b r).measurable).comp (hX i)
  unfold prefixLogSum
  exact Finset.measurable_sum _ (fun i _ => hm i)

-- The log crossing and variational crossing are measurable in the
-- completion of P. On the simultaneous support event they agree with the
-- countable union over finite prefixes and rational interior weights.
theorem checkedSmallCrossingNullMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    {b A L : ℝ} (hb : b ∈ Ico (0:ℝ) 1) (hL : 0 < L) :
    NullMeasurableSet {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
      ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k b r} P ∧
    NullMeasurableSet {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
      L < (k:ℝ)*variationalDivergence (fun i => X i ω) k b} P := by
  let E : Set Ω := {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
    ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k b r}
  let V : Set Ω := {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
    L < (k:ℝ)*variationalDivergence (fun i => X i ω) k b}
  let R : Set Ω := ⋃ k : ℕ, ⋃ q : ℚ,
    {ω | (1 ≤ k ∧ (k:ℝ) ≤ A*L ∧ (q:ℝ) ∈ Ico (0:ℝ) 1) ∧
      L < prefixLogSum (fun i => X i ω) k b (q:ℝ)}
  have hRm : MeasurableSet R := by
    apply MeasurableSet.iUnion
    intro k
    apply MeasurableSet.iUnion
    intro q
    by_cases h : 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧ (q:ℝ) ∈ Ico (0:ℝ) 1
    · simpa only [h,true_and] using
        measurableSet_lt measurable_const (measurablePrefixLog X hX k b (q:ℝ))
    · have he :
        {ω | (1 ≤ k ∧ (k:ℝ) ≤ A*L ∧ (q:ℝ) ∈ Ico (0:ℝ) 1) ∧
          L < prefixLogSum (fun i => X i ω) k b (q:ℝ)} = (∅ : Set Ω) := by
        ext ω
        constructor
        · intro hw
          exact (h hw.1).elim
        · intro hw
          exact hw.elim
      rw [he]
      exact MeasurableSet.empty
  have hsupport := aeSupportedCoordinates P μ X hX hLaw hUnit
  have hER : E =ᵐ[P] R := by
    filter_upwards [hsupport] with ω hx
    apply propext
    change (ω ∈ E) ↔ (ω ∈ R)
    constructor
    · rintro ⟨k,hk₁,hk₂,r,hr,hw⟩
      have hw' := (checkedPrefixLogSum (fun i => X i ω) k b r).symm ▸ hw
      obtain ⟨q,hq,hqw⟩ := rationalInteriorWitness (fun i : Fin k => X i.val ω)
        (fun i => hx i.val) hb.2 hr hL hw'
      have hq' := (checkedPrefixLogSum (fun i => X i ω) k b (q:ℝ)) ▸ hqw
      simp only [R, Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨k,q,⟨hk₁,hk₂,hq⟩,hq'⟩
    · intro hw
      simp only [R, Set.mem_iUnion, Set.mem_setOf_eq] at hw
      obtain ⟨k,q,⟨hk₁,hk₂,hq⟩,hqw⟩ := hw
      exact ⟨k,hk₁,hk₂,(q:ℝ),hq,hqw⟩
  have hVE : V =ᵐ[P] E := by
    filter_upwards [hsupport] with ω hx
    apply propext
    change (ω ∈ V) ↔ (ω ∈ E)
    constructor
    · rintro ⟨k,hk₁,hk₂,hw⟩
      exact ⟨k,hk₁,hk₂,variationalWitness (fun i => X i ω) hx hb hk₁ hw⟩
    · rintro ⟨k,hk₁,hk₂,r,hr,hw⟩
      have hmaj := checkedInteriorMajorant hk₁ (fun i : Fin k => hx i.val) hb hr
      rw [checkedPrefixLogSum (fun i => X i ω) k b r] at hmaj
      exact ⟨k,hk₁,hk₂,hw.trans_le hmaj⟩
  have hEm := hRm.nullMeasurableSet.congr hER.symm
  exact ⟨hEm,hEm.congr hVE.symm⟩

end FrontierRL.Generic318.Small
namespace FrontierRL.Generic318.Inferior

open Set Real Finset
open Path Dual

-- A conservative quadratic bound, derived from log(t) ≥ 1−1/t.
-- The lower bound z≥−1/2 suffices.
theorem checkedLogLower {z : ℝ} (hz : -(1:ℝ)/2 ≤ z) :
    z-2*z^2 ≤ Real.log (1+z) := by
  have hp : 0 < 1+z := by linarith
  have hfrac : z^2/(1+z) ≤ 2*z^2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1+2*z by linarith)]
  have heq : 1-(1+z)⁻¹ = z-z^2/(1+z) := by
    field_simp [hp.ne']
    ring
  have hlow := Real.one_sub_inv_le_log_of_pos hp
  rw [heq] at hlow
  linarith

theorem checkedEmpiricalGapLower {k : ℕ} {values : Fin k → ℝ}
    (hk : 0 < k) (hx : ∀ i, values i ∈ Set.Icc (0:ℝ) 1)
    {m δ : ℝ} (hm : m ∈ Set.Ico (0:ℝ) 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmean : (∑ i, values i) ≤ (k:ℝ)*(m-δ)) :
    (k:ℝ)*δ^2/8 ≤ (k:ℝ)*variational k values m := by
  let s : ℝ := δ/4
  let r : ℝ := (1-m)*s
  have hs : 0 < s := by dsimp [s]; linarith
  have hs4 : s ≤ 1/4 := by dsimp [s]; linarith
  have hr : r ∈ Set.Ico (0:ℝ) 1 := by
    have hden : 0 ≤ 1-m := by linarith [hm.2]
    have hr0 : 0 ≤ r := mul_nonneg hden hs.le
    have hr1 : r ≤ s := by
      dsimp [r]
      nlinarith [mul_nonneg hm.1 hs.le]
    exact ⟨hr0,by linarith⟩
  have hpoint (i : Fin k) : s*(m-values i)-2*s^2 ≤ Real.log (factor m r (values i)) := by
    let z := s*(m-values i)
    have hlow : -s ≤ z := by
      dsimp [z]
      nlinarith [mul_nonneg hs.le (show 0 ≤ 1+m-values i by linarith [hm.1,(hx i).2])]
    have hhigh : z ≤ s := by
      dsimp [z]
      nlinarith [mul_nonneg hs.le (show 0 ≤ 1-m+values i by linarith [hm.2,(hx i).1])]
    have hz : -(1:ℝ)/2 ≤ z := by linarith
    have hsq : z^2 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) (show 0 ≤ s+z by linarith)]
    have hfactor : factor m r (values i) = 1+z := by
      have hf := checkedFactorMinusOne (r := r) (x := values i) hm.2
      have hratio : r/(1-m)=s := by
        dsimp [r]
        exact mul_div_cancel_left₀ _ (show 1-m ≠ 0 by linarith [hm.2])
      rw [hratio] at hf
      dsimp [z]
      linarith
    rw [hfactor]
    exact (show z-2*s^2 ≤ z-2*z^2 by linarith).trans (checkedLogLower hz)
  have hkcast : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hgap : (k:ℝ)*δ ≤ (k:ℝ)*m - ∑ i, values i := by linarith
  calc
    (k:ℝ)*δ^2/8 = (k:ℝ)*(s*δ-2*s^2) := by dsimp [s]; ring
    _ ≤ s*((k:ℝ)*m-∑ i, values i)-(k:ℝ)*(2*s^2) := by
      nlinarith [mul_le_mul_of_nonneg_left hgap hs.le]
    _ = ∑ i : Fin k, (s*(m-values i)-2*s^2) := by
      rw [Finset.sum_sub_distrib, ←Finset.mul_sum, Finset.sum_sub_distrib]
      simp
    _ ≤ logSum values m r := Finset.sum_le_sum fun i _ => hpoint i
    _ ≤ (k:ℝ)*variational k values m := checkedInteriorMajorant hk hx hm hr

noncomputable def prefixMean (reward : ℕ → ℝ) (u : ℕ) : ℝ :=
  (∑ i ∈ Finset.range u, reward i)/(u:ℝ)

-- With b=a+1/L, the fixed inferior-arm index cannot be b or higher
-- unless its empirical mean exceeds a+1/(2L). The conservative constant
-- 128 comes from a strict exclusion at a+3/(4L). No probabilistic premise
-- or supremum attainment is needed.
theorem checkedInferiorIndex {reward : ℕ → ℝ} {u T : ℕ} (hu : 2 ≤ u)
    (hr : ∀ i, i < u → reward i ∈ Set.Icc (0:ℝ) 1)
    {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (hb : a+1/L < 1)
    (hbudget : exploration T < (u:ℝ)/(128*L^2))
    (hlarge : a+1/L ≤ index (variationalDivergence reward) T u) :
    a+1/(2*L) < prefixMean reward u := by
  by_contra! hmean
  let m := a+3/(4*L)
  let δ := 1/(4*L)
  have hL4 : 0 < 4*L := by positivity
  have hδ : 0 < δ := div_pos one_pos hL4
  have h1L : 0 < 1/L := div_pos one_pos hL
  have hmEq : m = a+3*(1/L)/4 := by dsimp [m]; ring
  have hδEq : δ = (1/L)/4 := by dsimp [δ]; ring
  have hsmaller : m < a+1/L := by linarith
  have hm : m ∈ Set.Ico (0:ℝ) 1 := ⟨by linarith, hsmaller.trans hb⟩
  have hmI : m ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith,hm.2⟩
  have hδ1 : δ ≤ 1 := by linarith
  have hu0 : 0 < u := by omega
  have huReal : (0:ℝ) < (u:ℝ) := by exact_mod_cast hu0
  have hmeanSum : (∑ i : Fin u, reward i.val) ≤ (u:ℝ)*(m-δ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => reward i) u]
    have hh := (div_le_iff₀ huReal).mp hmean
    have hmδ : m-δ = a+1/(2*L) := by dsimp [m,δ]; ring
    rw [hmδ]
    exact hh.trans_eq (mul_comm _ _)
  have hlower := checkedEmpiricalGapLower hu0 (fun i : Fin u => hr i.val i.isLt)
    hm hδ hδ1 hmeanSum
  have heq : (u:ℝ)*δ^2/8 = (u:ℝ)/(128*L^2) := by
    dsimp [δ]
    field_simp [hL.ne']
    ring
  rw [←heq] at hbudget
  have hdiv : exploration T < (u:ℝ)*variationalDivergence reward u m :=
    hbudget.trans_le hlower
  have hmono : MonotoneOn (variationalDivergence reward u) (Set.Ioo (0:ℝ) 1) := by
    intro x hx y hy hxy
    exact checkedVariationalMonotone (fun i : Fin u => hr i.val i.isLt)
      ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ hxy
  have hidx : index (variationalDivergence reward) T u ≤ m :=
    checkedIndexExcluded hmono hmI hdiv
  exact (not_le_of_gt hsmaller) (hlarge.trans hidx)

-- A positive interior log crossing forces the prefix mean below its
-- target. This is the deterministic event used for the best-arm long
-- prefix concentration estimate.
theorem checkedPositiveWitnessMeanBelow {reward : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hr : ∀ i, i < k → reward i ∈ Set.Icc (0:ℝ) 1)
    {b r : ℝ} (hb : b < 1) (hrweight : r ∈ Set.Ico (0:ℝ) 1)
    (hpositive : 0 < prefixLogSum reward k b r) : prefixMean reward k < b := by
  by_contra! hmean
  have hkReal : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hmean' : (k:ℝ)*b ≤ ∑ i ∈ Finset.range k, reward i := by
    have h := (le_div_iff₀ hkReal).mp hmean
    linarith
  have hbound := checkedMeanBound (fun i : Fin k => hr i.val i.isLt) hb hrweight
  rw [checkedPrefixLogSum, Fin.sum_univ_eq_sum_range reward k] at hbound
  have hnon : r/(1-b) ≥ 0 := div_nonneg hrweight.1 (by linarith)
  exact (not_le_of_gt hpositive) (hbound.trans
    (mul_nonpos_of_nonneg_of_nonpos hnon (sub_nonpos.mpr hmean')))

end FrontierRL.Generic318.Inferior

namespace FrontierRL.Generic318.Inferior

open Set Real Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

-- The centered version of any unit-bounded coordinate is sub-Gaussian
-- with variance proxy 1/4, directly by Mathlib's Hoeffding lemma.
theorem checkedCenteredSubGaussian (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (hbound : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0:ℝ) 1)
    {a : ℝ} (hmean : (∫ ω, X ω ∂P) = a) :
    HasSubgaussianMGF (fun ω => X ω-a) (1/4 : ℝ≥0) P := by
  have h := hasSubgaussianMGF_of_mem_Icc hX.aemeasurable hbound
  rw [hmean] at h
  convert h using 1
  norm_num

-- Hoeffding prefix sum inequality, expressed for the full measure rather
-- than `Measure.real`. It applies to any independent centered coordinates
-- satisfying Mathlib's sub-Gaussian estimate with proxy 1/4.
theorem checkedCenteredSumTail (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (hInd : iIndepFun Y P) {n : ℕ} (hn : 0 < n)
    (hsub : ∀ i, i < n → HasSubgaussianMGF (Y i) (1/4 : ℝ≥0) P)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P {ω | (n:ℝ)*δ ≤ ∑ i ∈ Finset.range n, Y i ω} ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*δ^2)) := by
  have hnReal : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hε : 0 ≤ (n:ℝ)*δ := mul_nonneg hnReal.le hδ
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hInd hsub hε
  have heq : -((n:ℝ)*δ)^2/(2*(n:ℝ)*(↑(1/4:ℝ≥0):ℝ)) = -2*(n:ℝ)*δ^2 := by
    norm_num
    field_simp [hnReal.ne']
    ring
  rw [heq] at h
  have h' := ENNReal.ofReal_le_ofReal h
  change ENNReal.ofReal (P {ω | (n:ℝ)*δ ≤ ∑ i ∈ Finset.range n, Y i ω}).toReal ≤ _ at h'
  rw [ENNReal.ofReal_toReal (measure_ne_top P _)] at h'
  exact h'

-- Upper concentration for a fixed prefix of independent unit-bounded
-- observations with common mean; no identical-distribution premise is
-- needed beyond common means.
theorem checkedPrefixUpperConcentration (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0:ℝ) 1)
    {a : ℝ} (hmean : ∀ i, (∫ ω, X i ω ∂P) = a) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P {ω | a+δ ≤ prefixMean (fun i => X i ω) n} ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*δ^2)) := by
  let Y : ℕ → Ω → ℝ := fun i ω => X i ω-a
  have hYInd : iIndepFun Y P :=
    hInd.comp (fun _ (x:ℝ) => x-a) (fun _ => measurable_id.sub_const a)
  have hYsub : ∀ i, i < n → HasSubgaussianMGF (Y i) (1/4 : ℝ≥0) P :=
    fun i _ => checkedCenteredSubGaussian P (X i) (hX i) (hb i) (hmean i)
  have htail := checkedCenteredSumTail P Y hYInd hn hYsub hδ
  have hnReal : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hevent : {ω | a+δ ≤ prefixMean (fun i => X i ω) n} =
      {ω | (n:ℝ)*δ ≤ ∑ i ∈ Finset.range n, Y i ω} := by
    ext ω
    simp only [Set.mem_setOf_eq,prefixMean,Y,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    rw [le_div_iff₀ hnReal]
    constructor <;> intro h <;> linarith
  rw [hevent]
  exact htail

-- Lower concentration for a fixed prefix, using the same Hoeffding
-- lemma on the negative of the centered variables.
theorem checkedPrefixLowerConcentration (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0:ℝ) 1)
    {a : ℝ} (hmean : ∀ i, (∫ ω, X i ω ∂P) = a) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P {ω | prefixMean (fun i => X i ω) n ≤ a-δ} ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*δ^2)) := by
  let Y : ℕ → Ω → ℝ := fun i ω => -(X i ω-a)
  have hYInd : iIndepFun Y P :=
    hInd.comp (fun _ (x:ℝ) => -(x-a)) (fun _ => (measurable_id.sub_const a).neg)
  have hYsub : ∀ i, i < n → HasSubgaussianMGF (Y i) (1/4 : ℝ≥0) P :=
    fun i _ => (checkedCenteredSubGaussian P (X i) (hX i) (hb i) (hmean i)).neg
  have htail := checkedCenteredSumTail P Y hYInd hn hYsub hδ
  have hnReal : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hevent : {ω | prefixMean (fun i => X i ω) n ≤ a-δ} =
      {ω | (n:ℝ)*δ ≤ ∑ i ∈ Finset.range n, Y i ω} := by
    ext ω
    simp only [Set.mem_setOf_eq,prefixMean,Y,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [div_le_iff₀ hnReal]
    constructor <;> intro h <;> linarith
  rw [hevent]
  exact htail

-- A common law on [0,1], specified by its pushforward identity, implies
-- the marginal bounds and means used above.
theorem checkedCommonLawData (P : Measure Ω) (μ : Measure ℝ) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hLaw : ∀ i, Measure.map (X i) P = μ)
    (hunit : unitLaw μ) :
    (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i, (∫ ω, X i ω ∂P) = mean μ) := by
  constructor
  · intro i
    apply (ae_map_iff (hX i).aemeasurable (p := fun x => x ∈ Set.Icc (0:ℝ) 1)
      measurableSet_Icc).mp
    rw [hLaw i]
    exact hunit
  · intro i
    have h := integral_map_of_stronglyMeasurable (μ := P) (hX i) (f := id) continuous_id.stronglyMeasurable
    rw [hLaw i] at h
    exact h.symm

theorem checkedIidPrefixUpper (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hLaw : ∀ i, Measure.map (X i) P = μ) (hunit : unitLaw μ)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    P {ω | mean μ+δ ≤ prefixMean (fun i => X i ω) n} ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*δ^2)) :=
  checkedPrefixUpperConcentration P X hX hInd (checkedCommonLawData P μ X hX hLaw hunit).1
    (checkedCommonLawData P μ X hX hLaw hunit).2 hn hδ

theorem checkedIidPrefixLower (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hLaw : ∀ i, Measure.map (X i) P = μ) (hunit : unitLaw μ)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    P {ω | prefixMean (fun i => X i ω) n ≤ mean μ-δ} ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*δ^2)) :=
  checkedPrefixLowerConcentration P X hX hInd (checkedCommonLawData P μ X hX hLaw hunit).1
    (checkedCommonLawData P μ X hX hLaw hunit).2 hn hδ

end FrontierRL.Generic318.Inferior
namespace FrontierRL.Generic318.Inferior

open Set Real Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open Path Dual

variable {Ω : Type*} [MeasurableSpace Ω]

-- Probability of an optimistic inferior-arm index at its fixed prefix
-- count u. The event uses the deterministic terminal clock T and no
-- sampling-time conditioning.
theorem checkedInferiorIndexTail (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0:ℝ) 1)
    {a L : ℝ} (hmean : ∀ i, (∫ ω, X i ω ∂P) = a)
    (ha : 0 < a) (hL : 0 < L) (hb : a+1/L < 1) {u T : ℕ} (hu : 2 ≤ u)
    (hbudget : exploration T < (u:ℝ)/(128*L^2)) :
    P {ω | a+1/L ≤ index (variationalDivergence (fun i => X i ω)) T u} ≤
      ENNReal.ofReal (Real.exp (-(u:ℝ)/(2*L^2))) := by
  have hsub : {ω | a+1/L ≤ index (variationalDivergence (fun i => X i ω)) T u} ≤ᵐ[P]
      {ω | a+1/(2*L) ≤ prefixMean (fun i => X i ω) u} := by
    filter_upwards [ae_all_iff.mpr hbound] with ω hω
    intro hlarge
    exact (checkedInferiorIndex hu (fun i _ => hω i) ha hL hb hbudget hlarge).le
  have hfirst := measure_mono_ae hsub
  have hδ : 0 ≤ (1:ℝ)/(2*L) := by positivity
  have hsecond := checkedPrefixUpperConcentration P X hX hInd hbound hmean
    (show 0 < u by omega) hδ
  have hrewrite : -2*(u:ℝ)*(1/(2*L))^2 = -(u:ℝ)/(2*L^2) := by
    field_simp [hL.ne']
  rw [hrewrite] at hsecond
  exact hfirst.trans hsecond

-- Frozen iid bounded-support setup, stated by each coordinate's
-- pushforward equality to its common law.
theorem checkedIidInferiorIndexTail (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hLaw : ∀ i, Measure.map (X i) P = μ) (hunit : unitLaw μ)
    {L : ℝ} (ha : 0 < mean μ) (hL : 0 < L) (hb : mean μ+1/L < 1)
    {u T : ℕ} (hu : 2 ≤ u) (hbudget : exploration T < (u:ℝ)/(128*L^2)) :
    P {ω | mean μ+1/L ≤ index (variationalDivergence (fun i => X i ω)) T u} ≤
      ENNReal.ofReal (Real.exp (-(u:ℝ)/(2*L^2))) :=
  checkedInferiorIndexTail P X hX hInd (checkedCommonLawData P μ X hX hLaw hunit).1
    (checkedCommonLawData P μ X hX hLaw hunit).2 ha hL hb hu hbudget

-- Fixed best-arm prefix. Every positive finite interior witness at a
-- threshold below the arm's mean is covered by the lower-tail deviation
-- estimate simultaneously, with no union over weights.
theorem checkedIidPositiveWitnessTail (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hLaw : ∀ i, Measure.map (X i) P = μ) (hunit : unitLaw μ)
    {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : b < 1) (hbelow : b < mean μ) :
    P {ω | ∃ r ∈ Set.Ico (0:ℝ) 1, 0 < prefixLogSum (fun i => X i ω) k b r} ≤
      ENNReal.ofReal (Real.exp (-2*(k:ℝ)*(mean μ-b)^2)) := by
  have hdata := checkedCommonLawData P μ X hX hLaw hunit
  have hsub : {ω | ∃ r ∈ Set.Ico (0:ℝ) 1, 0 < prefixLogSum (fun i => X i ω) k b r} ≤ᵐ[P]
      {ω | prefixMean (fun i => X i ω) k ≤ mean μ-(mean μ-b)} := by
    filter_upwards [ae_all_iff.mpr hdata.1] with ω hω
    rintro ⟨r,hr,hpos⟩
    have hmean := checkedPositiveWitnessMeanBelow hk (fun i _ => hω i) hb hr hpos
    change prefixMean (fun i => X i ω) k ≤ _
    linarith
  exact (measure_mono_ae hsub).trans
    (checkedIidPrefixLower P μ X hX hInd hLaw hunit hk (sub_nonneg.mpr hbelow.le))

end FrontierRL.Generic318.Inferior
namespace FrontierRL.Generic318.Optimistic

open MeasureTheory ProbabilityTheory Finset
open FrontierRL.Generic318.Dual
open FrontierRL.Generic318.Path
open FrontierRL.Generic318.Crossing
open FrontierRL.Generic318.Ville

noncomputable def dyadic (j : ℕ) : ℝ := ((1:ℝ)/2)^j

theorem dyadic_pos (j : ℕ) : 0 < dyadic j := by
  unfold dyadic
  positivity

theorem dyadic_le_one (j : ℕ) : dyadic j ≤ 1 := by
  unfold dyadic
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadic_inverse (j : ℕ) : dyadic j * (2:ℝ)^j = 1 := by
  unfold dyadic
  rw [← mul_pow]
  norm_num

-- Every positive interior parameter has a dyadic point below it that
-- retains strictly more than half its magnitude.
theorem checkedDyadicRound {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ∃ j, r/2 < dyadic j ∧ dyadic j ≤ r := by
  classical
  have h : ∃ j, dyadic j ≤ r := by
    obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hr.1 (show (1:ℝ)/2 < 1 by norm_num)
    exact ⟨j,hj.le⟩
  let j := Nat.find h
  have hj : dyadic j ≤ r := Nat.find_spec h
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz,dyadic,pow_zero] at hj
    linarith [hr.2]
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hprev : r < dyadic i := lt_of_not_ge (Nat.find_min h (show i < j by
    rw [hi]; omega))
  refine ⟨j,?_,hj⟩
  rw [hi,dyadic,pow_succ,← dyadic]
  linarith

noncomputable def slope (a : ℝ) : ℝ := a/(1-a)

theorem slope_pos {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) : 0 < slope a :=
  div_pos ha.1 (sub_pos.mpr ha.2)

theorem prefixLogUpper (reward : ℕ → ℝ) (k : ℕ) {a r : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hX : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1) :
    prefixLogSum reward k a r ≤ (k:ℝ) * r * slope a := by
  unfold prefixLogSum
  calc
    ∑ i ∈ range k, Real.log (factor a r (reward i)) ≤
        ∑ _i ∈ range k, r * slope a := by
          apply Finset.sum_le_sum
          intro i _
          have hp := checkedFactorPositive ha.2 hr (hX i)
          have hlog := Real.log_le_sub_one_of_pos hp
          have hfac := checkedFactorMinusOne (m:=a) (r:=r) (x:=reward i) ha.2
          rw [hfac] at hlog
          calc
            Real.log (factor a r (reward i)) ≤ (r/(1-a))*(a-reward i) := hlog
            _ ≤ (r/(1-a))*a := mul_le_mul_of_nonneg_left
              (by linarith [(hX i).1]) (div_nonneg hr.1 (sub_pos.mpr ha.2).le)
            _ = r*slope a := by unfold slope; ring
    _ = (k:ℝ)*r*slope a := by
      simp [mul_assoc]

theorem checkedScalePrefix (reward : ℕ → ℝ) (k : ℕ) {a r q : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hX : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1) (hq1 : r/2 ≤ q) (hq2 : q ≤ r)
    (hpos : 0 ≤ prefixLogSum reward k a r) :
    prefixLogSum reward k a r / 2 ≤ prefixLogSum reward k a q := by
  let θ := q/r
  have hq0 : 0 ≤ q := by linarith [hr.1]
  have hθ : θ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hq0 hr.1.le,(div_le_one hr.1).2 hq2⟩
  have hθhalf : 1/2 ≤ θ := (le_div_iff₀ hr.1).2 (by linarith)
  have hscaled := checkedScaleLogSum (values:=fun i : Fin k => reward i.val)
    (fun i => hX i.val) ha.2 ⟨hr.1.le,hr.2⟩ hθ
  rw [checkedPrefixLogSum,checkedPrefixLogSum] at hscaled
  have hθr : θ*r = q := div_mul_cancel₀ _ hr.1.ne'
  rw [hθr] at hscaled
  have hh := mul_le_mul_of_nonneg_right hθhalf hpos
  linarith

-- A summable geometric family of thresholds, chosen so its square grows
-- strictly more slowly than 2^j.
noncomputable def gridThreshold (j : ℕ) : ℝ := 10*((5:ℝ)/4)^j

theorem gridThreshold_pos (j : ℕ) : 0 < gridThreshold j := by
  unfold gridThreshold
  positivity

theorem gridThreshold_sq (j : ℕ) : gridThreshold j ^ 2 ≤ 100*(2:ℝ)^j := by
  calc
    gridThreshold j ^ 2 = 100 * (((5:ℝ)/4)^2)^j := by
      unfold gridThreshold
      rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

theorem checkedDyadicGainBound (reward : ℕ → ℝ) (k : ℕ) {a r : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hX : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    (hgrid : ∀ j, wealth (fun i => factor a (dyadic j) (reward i)) k <
      gridThreshold j)
    (hlarge : 1 < prefixLogSum reward k a r) :
    Real.exp (prefixLogSum reward k a r) ≤ 200*slope a*(k:ℝ) := by
  obtain ⟨j,hq1,hq2⟩ := checkedDyadicRound hr
  have hq : dyadic j ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(dyadic_pos j).le,lt_of_le_of_lt hq2 hr.2⟩
  have hscaled := checkedScalePrefix reward k ha hr hX hq1.le hq2
    (by linarith)
  have hprod : Real.exp (prefixLogSum reward k a (dyadic j)) =
      wealth (fun i => factor a (dyadic j) (reward i)) k := by
    unfold prefixLogSum wealth
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    exact Real.exp_log (checkedFactorPositive ha.2 hq (hX i))
  have hqexp : Real.exp (prefixLogSum reward k a r / 2) ≤ gridThreshold j := by
    exact (Real.exp_le_exp.mpr hscaled).trans (by rw [hprod]; exact (hgrid j).le)
  have hsq : Real.exp (prefixLogSum reward k a r) ≤ 100*(2:ℝ)^j := by
    calc
      Real.exp (prefixLogSum reward k a r) =
          (Real.exp (prefixLogSum reward k a r / 2))^2 := by
            rw [pow_two,←Real.exp_add]
            congr 1
            ring
      _ ≤ gridThreshold j ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hqexp _
      _ ≤ _ := gridThreshold_sq j
  have hlim := prefixLogUpper reward k ha ⟨hr.1.le,hr.2⟩ hX
  have hkr : 1 < (k:ℝ)*r*slope a := lt_of_lt_of_le hlarge hlim
  have hkD : 0 < (k:ℝ)*slope a := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn hr.1.le
    nlinarith
  have hqD : 1 < dyadic j * (2*(k:ℝ)*slope a) := by
    have h := mul_lt_mul_of_pos_left hq1 hkD
    nlinarith
  have hpow : (2:ℝ)^j < 2*(k:ℝ)*slope a := by
    have h := mul_lt_mul_of_pos_right hqD (pow_pos (show (0:ℝ)<2 by norm_num) j)
    rw [one_mul] at h
    have hrearr : dyadic j * (2*(k:ℝ)*slope a) * (2:ℝ)^j =
        (dyadic j*(2:ℝ)^j)*(2*(k:ℝ)*slope a) := by ring
    rw [hrearr,dyadic_inverse,one_mul] at h
    exact h
  exact hsq.trans (by nlinarith)

theorem checkedLargeInitialBlock (a : ℝ) :
    ∃ J : ℕ, 2 ≤ J ∧ 1 ≤ Real.log (J:ℝ) ∧ 200*slope a ≤ Real.log (J:ℝ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 2 (Real.exp (max 1 (200*slope a))))
  have hJ2 : (2:ℝ) < J := lt_of_le_of_lt (le_max_left ..) hJ
  have hJexp := lt_of_le_of_lt (le_max_right (2:ℝ) (Real.exp (max 1 (200*slope a)))) hJ
  have hlog := Real.log_le_log (Real.exp_pos _) hJexp.le
  rw [Real.log_exp] at hlog
  exact ⟨J,by exact_mod_cast hJ2.le,(le_max_left ..).trans hlog,(le_max_right ..).trans hlog⟩

theorem checkedSuffixClockBound (reward : ℕ → ℝ) (J k : ℕ) {a r : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hX : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    (hJ : 2 ≤ J) (hJ1 : 1 ≤ Real.log (J:ℝ))
    (hJC : 200*slope a ≤ Real.log (J:ℝ))
    (hgrid : ∀ j, wealth (fun i => factor a (dyadic j) (reward i)) k <
      gridThreshold j) :
    prefixLogSum reward k a r ≤ exploration (J+k) := by
  have hJpos : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hclockpos : (0:ℝ) < (J+k:ℕ) := by positivity
  have hlogclock : Real.log (J:ℝ) ≤ Real.log (J+k:ℕ) :=
    Real.log_le_log hJpos (by exact_mod_cast (Nat.le_add_right J k))
  have hlog1 := hJ1.trans hlogclock
  have hlogpos : 0 < Real.log (J+k:ℕ) := by linarith
  have hexpl : 1 ≤ exploration (J+k) := by
    unfold exploration
    linarith [Real.log_nonneg hlog1]
  by_cases hsmall : prefixLogSum reward k a r ≤ 1
  · exact hsmall.trans hexpl
  · have hr0 : 0 < r := by
      rcases eq_or_lt_of_le hr.1 with hzero | hpos
      · rw [← hzero] at hsmall
        simp [prefixLogSum,factor] at hsmall
      · exact hpos
    have hbound := checkedDyadicGainBound reward k ha ⟨hr0,hr.2⟩ hX hgrid
      (lt_of_not_ge hsmall)
    have hc : (200*slope a)*(k:ℝ) ≤ ((J+k:ℕ):ℝ)*Real.log (J+k:ℕ) := by
      rw [mul_comm (200*slope a)]
      apply mul_le_mul
      · exact_mod_cast (Nat.le_add_left k J)
      · exact hJC.trans hlogclock
      · exact (mul_nonneg (by norm_num) (slope_pos ha).le)
      · positivity
    have hh := Real.log_le_log (Real.exp_pos _) (hbound.trans hc)
    rw [Real.log_exp, Real.log_mul hclockpos.ne' hlogpos.ne'] at hh
    exact hh

theorem highPrefixNonpositive (reward : ℕ → ℝ) (k : ℕ) {a r : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hX : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    (hhigh : ∀ i < k, a ≤ reward i) :
    prefixLogSum reward k a r ≤ 0 := by
  unfold prefixLogSum
  apply Finset.sum_nonpos
  intro i hi
  have hp := checkedFactorPositive ha.2 hr (hX i)
  have hm := checkedFactorMinusOne (m:=a) (r:=r) (x:=reward i) ha.2
  have hn : r/(1-a)*(a-reward i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg hr.1 (sub_pos.mpr ha.2).le)
    (sub_nonpos.mpr (hhigh i (mem_range.mp hi)))
  exact Real.log_nonpos hp.le (by linarith)

theorem prefixLogSum_add (reward : ℕ → ℝ) (J k : ℕ) (a r : ℝ) :
    prefixLogSum reward (J+k) a r =
      prefixLogSum reward J a r + prefixLogSum (fun i => reward (J+i)) k a r := by
  unfold prefixLogSum
  rw [Finset.sum_range_add]

theorem checkedForcedPrefix (reward : ℕ → ℝ) (J n : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hX : ∀ i, reward i ∈ Set.Icc (0:ℝ) 1)
    (hJ : 2 ≤ J) (hJ1 : 1 ≤ Real.log (J:ℝ))
    (hJC : 200*slope a ≤ Real.log (J:ℝ))
    (hhigh : ∀ i < J, a ≤ reward i)
    (hgrid : ∀ j k, k ≤ n →
      wealth (fun i => factor a (dyadic j) (reward (J+i))) k < gridThreshold j) :
    OwnClockOptimistic (variationalDivergence reward) a n := by
  apply checkedOwnClockVariational reward ha
  intro j _ hjn r hr
  by_cases hj : j ≤ J
  · exact (highPrefixNonpositive reward j ha hr hX
      (fun i hi => hhigh i (lt_of_lt_of_le hi hj))).trans
      (checkedExplorationNonnegative (le_max_left ..))
  · have hj' : J ≤ j := by omega
    let k := j-J
    have hk : k ≤ n := by dsimp [k]; omega
    have hJk : J+k = j := by dsimp [k]; omega
    have hp := highPrefixNonpositive reward J ha hr hX hhigh
    have hs := checkedSuffixClockBound (fun i => reward (J+i)) J k ha hr
      (fun i => hX (J+i)) hJ hJ1 hJC (fun l => hgrid l k hk)
    have hex : max 2 j = j := max_eq_right (hJ.trans hj')
    rw [hex,← hJk,prefixLogSum_add]
    linarith

end FrontierRL.Generic318.Optimistic

namespace FrontierRL.Generic318.Optimistic

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open FrontierRL.Generic318.Crossing
open FrontierRL.Generic318.Ville

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_unitIdentity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hUnit : unitLaw μ) : Integrable (fun x : ℝ => x) μ := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [hUnit] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

theorem checkedMeanFactor (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hUnit : unitLaw μ) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hMean : mean μ = a) (r : ℝ) :
    moment μ a 1 r = 1 := by
  have hInt := integrable_unitIdentity μ hUnit
  have hMean' : (∫ x, x ∂μ) = a := hMean
  have hD : 1-a ≠ 0 := (sub_pos.mpr ha.2).ne'
  have hY : Integrable (fun x => (1-x)/(1-a)) μ :=
    ((integrable_const (1:ℝ)).sub hInt).div_const _
  have hYMean : (∫ x, (1-x)/(1-a) ∂μ) = 1 := by
    rw [integral_div, integral_sub (integrable_const (1:ℝ)) hInt,
      hMean', integral_const]
    simp [hD]
  unfold moment factor
  simp only [Real.rpow_one]
  rw [integral_add (integrable_const (1-r)) (hY.const_mul r), integral_const,
    integral_const_mul, hYMean]
  simp

theorem checkedHighMass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hUnit : unitLaw μ) (a : ℝ) (hMean : mean μ = a) :
    0 < μ (Set.Ici a) := by
  by_contra! h
  have hzero : μ (Set.Ici a) = 0 := le_antisymm h bot_le
  have hlt : ∀ᵐ x ∂μ, x < a := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hzero)] with x hx
    exact lt_of_not_ge hx
  have hInt := integrable_unitIdentity μ hUnit
  have hInt' : Integrable (fun x => a-x) μ := (integrable_const a).sub hInt
  have hμnon : 0 ≤ᵐ[μ] (fun x => a-x) :=
    hlt.mono (fun _ hx => sub_nonneg.mpr hx.le)
  have hMean' : (∫ x, x ∂μ) = a := hMean
  have hz : (∫ x, a-x ∂μ) = 0 := by
    rw [integral_sub (integrable_const a) hInt, hMean', integral_const]
    simp
  have hEq := (integral_eq_zero_iff_of_nonneg_ae hμnon hInt').1 hz
  obtain ⟨x,hx,hx'⟩ := (hlt.and hEq).exists
  change a-x = 0 at hx'
  linarith

theorem checkedStreamSupport (P : Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ) :
    ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Set.Icc (0:ℝ) 1 := by
  apply ae_all_iff.2
  intro i
  exact (ae_map_iff (hX i).aemeasurable measurableSet_Icc).1 (by
    rw [hLaw i]
    exact hUnit)

noncomputable def rawPrefix (X : ℕ → Ω → ℝ) (a r : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  pathWealth (fun i ω => factor a r (X i ω)) k ω

theorem measurable_rawPrefix (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (a r : ℝ) (k : ℕ) : Measurable (rawPrefix X a r k) := by
  apply measurable_pathWealth
  intro i
  simpa only [Real.rpow_one] using (measurable_factorPower a 1 r).comp (hX i)

def gridBad (X : ℕ → Ω → ℝ) (a : ℝ) (n j : ℕ) : Set Ω :=
  {ω | ∃ k ≤ n, gridThreshold j ≤ rawPrefix X a (dyadic j) k ω}

def gridGood (X : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) : Set Ω :=
  (⋃ j : ℕ, gridBad X a n j)ᶜ

omit [MeasurableSpace Ω] in
theorem gridGood_iff (X : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (ω : Ω) :
    ω ∈ gridGood X a n ↔
      ∀ j k, k ≤ n → wealth (fun i => factor a (dyadic j) (X i ω)) k < gridThreshold j := by
  constructor
  · intro h j k hk
    apply lt_of_not_ge
    intro hbad
    exact h (Set.mem_iUnion.mpr ⟨j, k, hk, hbad⟩)
  · intro h hbad
    obtain ⟨j,k,hk,hbad⟩ := Set.mem_iUnion.mp hbad
    exact (not_le_of_gt (h j k hk)) hbad

theorem measurableSet_gridBad (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (a : ℝ) (n j : ℕ) : MeasurableSet (gridBad X a n j) := by
  have heq : gridBad X a n j =
      ⋃ k : {k:ℕ // k≤n}, {ω | gridThreshold j ≤ rawPrefix X a (dyadic j) k ω} := by
    ext ω
    simp only [gridBad,Set.mem_setOf_eq,Set.mem_iUnion,Subtype.exists]
    constructor <;> rintro ⟨k,hk,h⟩ <;> exact ⟨k,hk,h⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun k => measurableSet_le measurable_const
    (measurable_rawPrefix X hX a (dyadic j) k))

theorem measurableSet_gridGood (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (a : ℝ) (n : ℕ) : MeasurableSet (gridGood X a n) :=
  (MeasurableSet.iUnion (fun j => measurableSet_gridBad X hX a n j)).compl

theorem gridThreshold_recip (j : ℕ) :
    1/gridThreshold j = (1/10:ℝ)*((4:ℝ)/5)^j := by
  unfold gridThreshold
  have heq : (4:ℝ)/5 = ((5:ℝ)/4)⁻¹ := by norm_num
  rw [heq, inv_pow, one_div, mul_inv]
  norm_num

theorem checkedGridSum :
    (∑' j : ℕ, ENNReal.ofReal (1/gridThreshold j)) = ENNReal.ofReal (1/2) := by
  simp_rw [gridThreshold_recip]
  have hh : Summable (fun j : ℕ => ((4:ℝ)/5)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hh.mul_left (1/10)),
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem checkedGridGoodProbability (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hLaw : ∀ i, Measure.map (X i) P = μ)
    (hUnit : unitLaw μ) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hMean : mean μ = a) (n : ℕ) :
    ENNReal.ofReal (1/2) ≤ P (gridGood X a n) := by
  have hbad : ∀ j, P (gridBad X a n j) ≤ ENNReal.ofReal (1/gridThreshold j) := by
    intro j
    have hr : dyadic j ∈ Set.Icc (0:ℝ) 1 := ⟨(dyadic_pos j).le,dyadic_le_one j⟩
    obtain ⟨hm,hi,hB,hMoment⟩ :=
      factorPowerData P μ X hX hInd hLaw hUnit a 1 (dyadic j) ha.1 ha.2 (by norm_num) hr
    have hMo : ∀ i, (∫ ω, factorRand X a 1 (dyadic j) i ω ∂P) = 1 := by
      intro i
      rw [hMoment i, checkedMeanFactor μ hUnit ha hMean]
    have hbound := checkedMeanOneVille P (factorRand X a 1 (dyadic j)) hm hi
      ((1/(1-a))^(1:ℝ)) (gridThreshold j) (gridThreshold_pos j) (ae_all_iff.2 hB)
      hMo 0 n
    have hraw : ∀ k ω, pathWealth (factorRand X a 1 (dyadic j)) k ω =
        rawPrefix X a (dyadic j) k ω := by
      intro k ω
      simp only [pathWealth, rawPrefix, wealth, factorRand, Real.rpow_one]
    simp only [hraw,zero_le,true_and] at hbound
    exact hbound
  let bad := ⋃ j : ℕ, gridBad X a n j
  have hb : P bad ≤ ENNReal.ofReal (1/2) := by
    calc
      P bad ≤ ∑' j, P (gridBad X a n j) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (1/gridThreshold j) := ENNReal.tsum_le_tsum hbad
      _ = ENNReal.ofReal (1/2) := checkedGridSum
  have hbReal : P.real bad ≤ 1/2 := by
    rw [← ofReal_measureReal (μ:=P) (s:=bad)] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hb
  have hcomp := measureReal_add_measureReal_compl (μ:=P)
    (MeasurableSet.iUnion (fun j => measurableSet_gridBad X hX a n j))
  change P.real bad + P.real badᶜ = P.real Set.univ at hcomp
  simp only [measureReal_univ_eq_one] at hcomp
  change ENNReal.ofReal (1/2) ≤ P badᶜ
  rw [← ofReal_measureReal (μ:=P) (s:=badᶜ)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

def highPrefix (X : ℕ → Ω → ℝ) (a : ℝ) (J : ℕ) : Set Ω :=
  {ω | ∀ i < J, a ≤ X i ω}

theorem checkedHighPrefixMeasure (P : Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hLaw : ∀ i, Measure.map (X i) P = μ)
    (a : ℝ) (J : ℕ) :
    P (highPrefix X a J) = (μ (Set.Ici a))^J := by
  let E : ℕ → Set Ω := fun i => (X i) ⁻¹' Set.Ici a
  have hset : ∀ i ∈ range J, MeasurableSet[(MeasurableSpace.comap (X i) inferInstance)] (E i) := by
    intro i _
    exact ⟨Set.Ici a,measurableSet_Ici,rfl⟩
  have heq : highPrefix X a J = ⋂ i ∈ range J, E i := by
    ext ω
    simp [highPrefix,E,mem_range]
  rw [heq,hInd.meas_biInter hset]
  have he : ∀ i, P (E i) = μ (Set.Ici a) := by
    intro i
    rw [← hLaw i, Measure.map_apply (hX i) measurableSet_Ici]
  simp_rw [he]
  simp

def tupleHigh (J : ℕ) (a : ℝ) : Set ((range J) → ℝ) :=
  {p | ∀ i : (range J), a ≤ p i}

theorem measurableSet_tupleHigh (J : ℕ) (a : ℝ) :
    MeasurableSet (tupleHigh J a) := by
  have heq : tupleHigh J a = ⋂ i : (range J), {p | a ≤ p i} := by
    ext p
    simp [tupleHigh]
  rw [heq]
  exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (measurable_pi_apply i))

omit [MeasurableSpace Ω] in
theorem highPrefix_preimage (X : ℕ → Ω → ℝ) (a : ℝ) (J : ℕ) :
    highPrefix X a J =
      (fun ω (i : (range J)) => X i ω) ⁻¹' tupleHigh J a := by
  ext ω
  simp only [highPrefix,tupleHigh,Set.mem_setOf_eq,Set.mem_preimage,Subtype.forall,mem_range]

noncomputable def extendSuffix (J n i : ℕ) (p : (Finset.Ico J (J+n)) → ℝ) : ℝ :=
  if hi : J+i ∈ Finset.Ico J (J+n) then p ⟨J+i,hi⟩ else 0

theorem measurable_extendSuffix (J n i : ℕ) : Measurable (extendSuffix J n i) := by
  change Measurable (fun p : (Finset.Ico J (J+n)) → ℝ =>
    if hi : J+i ∈ Finset.Ico J (J+n) then p ⟨J+i,hi⟩ else 0)
  by_cases hi : J+i ∈ Finset.Ico J (J+n)
  · simp only [dif_pos hi]
    exact measurable_pi_apply (⟨J+i,hi⟩ : (Finset.Ico J (J+n)))
  · simp only [dif_neg hi]
    exact measurable_const

omit [MeasurableSpace Ω] in
theorem rawPrefix_suffixTuple (X : ℕ → Ω → ℝ) (J n k : ℕ) (a r : ℝ)
    (ω : Ω) (hk : k ≤ n) :
    rawPrefix (extendSuffix J n) a r k (fun i => X i ω) =
      rawPrefix (fun i => X (J+i)) a r k ω := by
  unfold rawPrefix pathWealth wealth
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' : J+i ∈ Finset.Ico J (J+n) := by
    rw [Finset.mem_Ico]
    have hh := mem_range.mp hi
    omega
  simp [extendSuffix,hi']

omit [MeasurableSpace Ω] in
theorem gridGood_suffixTuple (X : ℕ → Ω → ℝ) (J n : ℕ) (a : ℝ) :
    gridGood (fun i => X (J+i)) a n =
      (fun ω (i : Finset.Ico J (J+n)) => X i ω) ⁻¹' gridGood (extendSuffix J n) a n := by
  ext ω
  change ω ∈ gridGood (fun i => X (J+i)) a n ↔
    (fun i : Finset.Ico J (J+n) => X i ω) ∈ gridGood (extendSuffix J n) a n
  rw [gridGood_iff,gridGood_iff]
  constructor <;> intro h j k hk
  · change rawPrefix (extendSuffix J n) a (dyadic j) k (fun i => X i ω) < gridThreshold j
    rw [rawPrefix_suffixTuple X J n k a (dyadic j) ω hk]
    exact h j k hk
  · change rawPrefix (fun i => X (J+i)) a (dyadic j) k ω < gridThreshold j
    rw [← rawPrefix_suffixTuple X J n k a (dyadic j) ω hk]
    exact h j k hk

theorem checkedHighGridIndependent (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (J n : ℕ) (a : ℝ) :
    P (highPrefix X a J ∩ gridGood (fun i => X (J+i)) a n) =
      P (highPrefix X a J) * P (gridGood (fun i => X (J+i)) a n) := by
  have hdis : Disjoint (range J) (Finset.Ico J (J+n)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hi' := mem_range.mp hi
    have hj' := Finset.mem_Ico.mp hj
    omega
  have hind := iIndepFun.indepFun_finset (range J) (Finset.Ico J (J+n)) hdis hInd hX
  have heq := hind.measure_inter_preimage_eq_mul (tupleHigh J a)
    (gridGood (extendSuffix J n) a n) (measurableSet_tupleHigh J a)
    (measurableSet_gridGood (extendSuffix J n) (measurable_extendSuffix J n) a n)
  rw [← highPrefix_preimage X a J, ← gridGood_suffixTuple X J n a] at heq
  exact heq

def witnessEvent (X : ℕ → Ω → ℝ) (a : ℝ) (J n : ℕ) : Set Ω :=
  highPrefix X a J ∩ gridGood (fun i => X (J+i)) a n

theorem measurableSet_witnessEvent (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (a : ℝ) (J n : ℕ) : MeasurableSet (witnessEvent X a J n) := by
  unfold witnessEvent
  rw [highPrefix_preimage]
  have hp : Measurable (fun ω (i : (range J)) => X i ω) :=
    measurable_pi_lambda _ (fun i => hX i)
  exact (hp (measurableSet_tupleHigh J a)).inter
    (measurableSet_gridGood (fun i => X (J+i)) (fun i => hX (J+i)) a n)

omit [MeasurableSpace Ω] in
theorem witnessEvent_optimistic (X : ℕ → Ω → ℝ) {a : ℝ} (J n : ℕ) (ω : Ω)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hJ : 2 ≤ J)
    (hJ1 : 1 ≤ Real.log (J:ℝ)) (hJC : 200*slope a ≤ Real.log (J:ℝ))
    (hSupport : ∀ i, X i ω ∈ Set.Icc (0:ℝ) 1) (hW : ω ∈ witnessEvent X a J n) :
    Path.OwnClockOptimistic (Dual.variationalDivergence (fun i => X i ω)) a n := by
  exact checkedForcedPrefix (fun i => X i ω) J n ha hSupport hJ hJ1 hJC
    hW.1 ((gridGood_iff (fun i => X (J+i)) a n ω).1 hW.2)

-- A uniform positive bound with an explicit measurable event, so later
-- independent-stream intersections may use this witness event.
theorem checkedUniformWitness (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hMean : mean μ = a) :
    ∃ (J : ℕ) (p : ℝ≥0∞), 0 < p ∧ ∀ n,
      MeasurableSet (witnessEvent X a J n) ∧
      p ≤ P (witnessEvent X a J n) ∧
      witnessEvent X a J n ≤ᵐ[P]
        {ω | Path.OwnClockOptimistic
          (Dual.variationalDivergence (fun i => X i ω)) a n} := by
  obtain ⟨J,hJ,hJ1,hJC⟩ := checkedLargeInitialBlock a
  let p := (μ (Set.Ici a))^J * ENNReal.ofReal (1/2)
  have hp : 0 < p := by
    unfold p
    exact ENNReal.mul_pos_iff.2 ⟨ENNReal.pow_pos (checkedHighMass μ hUnit a hMean) J, by norm_num⟩
  refine ⟨J,p,hp,fun n => ⟨measurableSet_witnessEvent X hX a J n,?_,?_⟩⟩
  · have hshiftInd : iIndepFun (fun i => X (J+i)) P :=
      hInd.precomp (show Function.Injective (fun i : ℕ => J+i) by
        intro i j hij; change J+i = J+j at hij; exact Nat.add_left_cancel hij)
    have hg := checkedGridGoodProbability P μ (fun i => X (J+i)) (fun i => hX (J+i))
      hshiftInd (fun i => hLaw (J+i)) hUnit ha hMean n
    unfold witnessEvent
    rw [checkedHighGridIndependent P X hX hInd J n a,
      checkedHighPrefixMeasure P μ X hX hInd hLaw a J]
    exact mul_le_mul_left' hg _
  · filter_upwards [checkedStreamSupport P μ X hX hLaw hUnit] with ω hω
    intro hW
    exact witnessEvent_optimistic X J n ω ha hJ hJ1 hJC hω hW

theorem checkedOwnClockPositive (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hMean : mean μ = a) :
    ∃ p : ℝ, 0 < p ∧ ∀ n,
      p ≤ P.real {ω | Path.OwnClockOptimistic
        (Dual.variationalDivergence (fun i => X i ω)) a n} := by
  obtain ⟨J,p,hp,h⟩ := checkedUniformWitness P μ X hX hInd hLaw hUnit ha hMean
  have hpfin : p ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (h 0).2.1 (measure_lt_top P _))
  refine ⟨p.toReal, ENNReal.toReal_pos hp.ne' hpfin, ?_⟩
  intro n
  exact ENNReal.toReal_mono (measure_ne_top P _) ((h n).2.1.trans (measure_mono_ae (h n).2.2))

omit [MeasurableSpace Ω] in
theorem witnessEvent_streamPreimage (X : ℕ → Ω → ℝ) (a : ℝ) (J n : ℕ) :
    witnessEvent X a J n = (fun ω i => X i ω) ⁻¹'
      witnessEvent (fun i (reward : ℕ → ℝ) => reward i) a J n := by
  ext ω
  simp only [witnessEvent,Set.mem_inter_iff,Set.mem_preimage,highPrefix,
    Set.mem_setOf_eq,gridGood_iff]

theorem measurableSet_streamWitness (a : ℝ) (J n : ℕ) :
    MeasurableSet (witnessEvent (fun i (reward : ℕ → ℝ) => reward i) a J n) :=
  measurableSet_witnessEvent _ (fun i => measurable_pi_apply i) a J n

end FrontierRL.Generic318.Optimistic
namespace FrontierRL.Generic318.Upper

open MeasureTheory ProbabilityTheory Real Set Finset
open FrontierRL.Generic318.Dual

-- Sum the fixed-prefix positive-witness Hoeffding estimates over the
-- long prefixes. The initial count is ceil(A L) and the remaining offsets
-- form an ordinary geometric series, including when the prefix set is empty.
theorem checkedLongPrefix
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hLaw : ∀ i, Measure.map (X i) P = μ)
    (hUnit : unitLaw μ)
    {b δ s A L : ℝ} (hb : b < 1) (hδ : 0 < δ) (hgap : δ ≤ mean μ-b)
    (hA : 0 < A) (hL : 0 < L) (hcost : s ≤ 2*δ^2*A) (T : ℕ) :
    P {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ A*L < (k:ℝ) ∧
      ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k b r} ≤
      ENNReal.ofReal (Real.exp (-s*L)/(1-Real.exp (-(2*δ^2)))) := by
  let u := ⌈A*L⌉₊
  have huc : A*L ≤ (u:ℝ) := Nat.le_ceil _
  have hu : 0 < u := by
    have hh : 0 < (u:ℝ) := (mul_pos hA hL).trans_le huc
    exact_mod_cast hh
  let E : ℕ → Set Ω := fun j =>
    {ω | ∃ r ∈ Ico (0:ℝ) 1, 0 < prefixLogSum (fun i => X i ω) (u+j) b r}
  have hsub : {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ A*L < (k:ℝ) ∧
      ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k b r} ⊆
      ⋃ j ∈ Finset.range (T+1), E j := by
    intro ω hw
    obtain ⟨k,_,hkT,hk,r,hr,hcr⟩ := hw
    have huk : u ≤ k := Nat.ceil_le.mpr hk.le
    have hjT : k-u ≤ T := (Nat.sub_le _ _).trans hkT
    rw [Set.mem_iUnion]
    refine ⟨k-u, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjT), ?_⟩⟩
    change ∃ r ∈ Ico (0:ℝ) 1, 0 < prefixLogSum (fun i => X i ω) (u+(k-u)) b r
    rw [Nat.add_sub_of_le huk]
    exact ⟨r,hr,hL.trans hcr⟩
  let β := 2*δ^2
  have hβ : 0 < β := by dsimp [β]; positivity
  have hsq : δ^2 ≤ (mean μ-b)^2 := pow_le_pow_left₀ hδ.le hgap 2
  have hcostL : s*L ≤ β*(u:ℝ) := by
    calc
      s*L ≤ (β*A)*L := mul_le_mul_of_nonneg_right hcost hL.le
      _ = β*(A*L) := by ring
      _ ≤ β*(u:ℝ) := mul_le_mul_of_nonneg_left huc hβ.le
  have hbelow : b < mean μ := by linarith
  have hper : ∀ j ∈ Finset.range (T+1), P (E j) ≤
      ENNReal.ofReal (Real.exp (-s*L-β*(j:ℝ))) := by
    intro j _
    have hjpos : 0 < u+j := by omega
    have hh := Inferior.checkedIidPositiveWitnessTail P μ X hX hInd hLaw hUnit hjpos hb hbelow
    refine hh.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    calc
      -2*((u+j:ℕ):ℝ)*(mean μ-b)^2 ≤ -2*((u+j:ℕ):ℝ)*δ^2 :=
        mul_le_mul_of_nonpos_left hsq (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
      _ = -(β*(u:ℝ))-β*(j:ℝ) := by push_cast; dsimp [β]; ring
      _ ≤ -s*L-β*(j:ℝ) := by linarith
  calc
    P {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ A*L < (k:ℝ) ∧
        ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k b r}
        ≤ P (⋃ j ∈ Finset.range (T+1), E j) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range (T+1), P (E j) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (T+1), ENNReal.ofReal (Real.exp (-s*L-β*(j:ℝ))) :=
      Finset.sum_le_sum hper
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (T+1), Real.exp (-s*L-β*(j:ℝ))) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)
    _ ≤ ENNReal.ofReal (Real.exp (-s*L)/(1-Real.exp (-β))) :=
      ENNReal.ofReal_le_ofReal (Grid.expGridSum (fun _ hj => hj) hβ)
    _ = _ := rfl

end FrontierRL.Generic318.Upper
namespace FrontierRL.Generic318.Upper

open MeasureTheory ProbabilityTheory Real Set
open FrontierRL.Generic318.Path
open FrontierRL.Generic318.Dual

-- Finite upper bound at any window point meeting the two exploration
-- inequalities. This uses the concrete completed-clock policy and the
-- checked estimates for all three events.
theorem checkedFiniteUpperENN
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X Z : ℕ → Ω → ℝ) (h : Experiment P μ ν X Z)
    {s : ℝ} (hs : 1 < s) (hend : moment μ (mean ν) s 1 ≤ 1) :
    ∃ K L₀ : ℝ, 0 < K ∧ 0 < L₀ ∧
      ∀ (initial tie : Bool) (T : ℕ) (x : ℝ),
        2 ≤ x → 2 ≤ T →
        let L := exploration ⌊x⌋₊
        L₀ ≤ L →
        exploration T < (⌊x⌋₊:ℝ)/(128*L^2) →
        s*L ≤ (⌊x⌋₊:ℝ)/(2*L^2) →
        P (overplay X Z initial tie T x) ≤ ENNReal.ofReal (K*Real.exp (-s*L)) := by
  let a := mean ν
  have ha : 0 < a := h.pos
  have haμ : a < mean μ := h.gap
  have ha₁ : a < 1 := h.gap.trans h.lt
  let δ := (mean μ - a)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let A := (s+1)/(2*δ^2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hcost : s ≤ 2*δ^2*A := by
    calc
      s ≤ s+1 := by linarith
      _ = 2*δ^2*A := by dsimp [A]; field_simp
  obtain ⟨Ksmall,Lsmall,hKs,hLs,hsmall⟩ :=
    Small.checkedSmallLogCrossing P μ X h.leftMeas h.leftInd h.leftLaw h.leftUnit
      ha haμ hs hA hend
  let Klong := 1/(1-Real.exp (-(2*δ^2)))
  have hKl : 0 < Klong := one_div_pos.mpr
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))))
  let K := 1+Ksmall+Klong
  have hK : 0 < K := by dsimp [K]; positivity
  let L₀ := max Lsmall (max (Small.gainCap a) (1/δ))
  have hL₀ : 0 < L₀ := hLs.trans_le (le_max_left _ _)
  refine ⟨K,L₀,hK,hL₀,?_⟩
  intro initial tie T x hx hT
  dsimp only
  intro hL hbudget hcost2
  let u := ⌊x⌋₊
  let L := exploration u
  have hu : 2 ≤ u := Nat.le_floor (by exact_mod_cast hx)
  have hL' : L₀ ≤ L := hL
  have hLp := hL₀.trans_le hL'
  have hLs' : Lsmall ≤ L := (le_max_left _ _).trans hL'
  have hLB : Small.gainCap a ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
  have hLδ : 1/δ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL')
  let b := a+1/L
  obtain ⟨_,hb,hb₁,_⟩ := Small.perturbedTargetBounds ha ha₁ hLB
  have hb' : 0 < b := hb
  have hb₁' : b < 1 := hb₁
  have hrec : 1/L ≤ δ := by
    apply (div_le_iff₀ hLp).mpr
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hLδ
  have hgap : δ ≤ mean μ-b := by
    dsimp [b,δ]
    dsimp [δ] at hrec
    linarith
  let Einf : Set Ω := {ω | b ≤ index (variationalDivergence (fun i => Z i ω)) T u}
  let Esmall : Set Ω := {ω | ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ A*L ∧
    ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k b r}
  let Elong : Set Ω := {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ T ∧ A*L < (k:ℝ) ∧
    ∃ r ∈ Ico (0:ℝ) 1, L < prefixLogSum (fun i => X i ω) k b r}
  have hsupport := Small.aeSupportedCoordinates P μ X h.leftMeas h.leftLaw h.leftUnit
  have hsub : overplay X Z initial tie T x ≤ᵐ[P] ((Einf ∪ Esmall) ∪ Elong : Set Ω) := by
    filter_upwards [hsupport] with ω hw
    intro hcross
    have hpath := checkedExplicitUpper hw (runPolicy X Z initial tie ω)
      ⟨hb',hb₁'⟩ hx hT hcross
    rcases hpath with hlarge | ⟨k,hk,hkT,r,hr,hlevel⟩
    · exact Or.inl (Or.inl hlarge)
    · by_cases hshort : (k:ℝ) ≤ A*L
      · exact Or.inl (Or.inr ⟨k,hk,hshort,r,hr,hlevel⟩)
      · exact Or.inr ⟨k,hk,hkT,lt_of_not_ge hshort,r,hr,hlevel⟩
  have hinf : P Einf ≤ ENNReal.ofReal (Real.exp (-s*L)) := by
    have hi := Inferior.checkedIidInferiorIndexTail P ν Z h.rightMeas h.rightInd h.rightLaw
      h.rightUnit h.pos hLp hb₁ hu hbudget
    refine hi.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hh : s*L ≤ (u:ℝ)/(2*L^2) := hcost2
    calc
      -(u:ℝ)/(2*L^2) = -((u:ℝ)/(2*L^2)) := neg_div _ _
      _ ≤ -(s*L) := neg_le_neg hh
      _ = -s*L := by ring
  have hsm : P Esmall ≤ ENNReal.ofReal (Ksmall*Real.exp (-s*L)) :=
    hsmall L hLs'
  have hlo : P Elong ≤ ENNReal.ofReal (Klong*Real.exp (-s*L)) := by
    have hl := checkedLongPrefix P μ X h.leftMeas h.leftInd h.leftLaw h.leftUnit
      hb₁' hδ hgap hA hLp hcost T
    change P Elong ≤ ENNReal.ofReal (Real.exp (-s*L)/(1-Real.exp (-(2*δ^2)))) at hl
    rw [show Real.exp (-s*L)/(1-Real.exp (-(2*δ^2))) =
        Klong*Real.exp (-s*L) by dsimp [Klong]; ring] at hl
    exact hl
  change P (overplay X Z initial tie T x) ≤ ENNReal.ofReal (K*Real.exp (-s*L))
  have hE : 0 ≤ Real.exp (-s*L) := (Real.exp_pos _).le
  have hsmE : 0 ≤ Ksmall*Real.exp (-s*L) := mul_nonneg hKs.le hE
  have hloE : 0 ≤ Klong*Real.exp (-s*L) := mul_nonneg hKl.le hE
  calc
    P (overplay X Z initial tie T x) ≤ P ((Einf ∪ Esmall) ∪ Elong) :=
      measure_mono_ae hsub
    _ ≤ P (Einf ∪ Esmall) + P Elong := measure_union_le _ _
    _ ≤ P Einf + P Esmall + P Elong :=
      add_le_add_right (measure_union_le _ _) _
    _ ≤ ENNReal.ofReal (Real.exp (-s*L)) + ENNReal.ofReal (Ksmall*Real.exp (-s*L)) +
        ENNReal.ofReal (Klong*Real.exp (-s*L)) :=
      add_le_add (add_le_add hinf hsm) hlo
    _ = ENNReal.ofReal (K*Real.exp (-s*L)) := by
      rw [← ENNReal.ofReal_add hE hsmE, ← ENNReal.ofReal_add (add_nonneg hE hsmE) hloE]
      congr 1
      dsimp [K]
      ring

-- Real-valued finite upper bound for the frozen overplay event.
theorem checkedFiniteUpper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X Z : ℕ → Ω → ℝ) (h : Experiment P μ ν X Z)
    {s : ℝ} (hs : 1 < s) (hend : moment μ (mean ν) s 1 ≤ 1) :
    ∃ K L₀ : ℝ, 0 < K ∧ 0 < L₀ ∧
      ∀ (initial tie : Bool) (T : ℕ) (x : ℝ),
        2 ≤ x → 2 ≤ T →
        let L := exploration ⌊x⌋₊
        L₀ ≤ L →
        exploration T < (⌊x⌋₊:ℝ)/(128*L^2) →
        s*L ≤ (⌊x⌋₊:ℝ)/(2*L^2) →
        P.real (overplay X Z initial tie T x) ≤ K*Real.exp (-s*L) := by
  obtain ⟨K,L₀,hK,hL₀,hbound⟩ := checkedFiniteUpperENN P μ ν X Z h hs hend
  refine ⟨K,L₀,hK,hL₀,?_⟩
  intro initial tie T x hx hT
  dsimp only
  intro hL hbudget hcost
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hbound initial tie T x hx hT hL hbudget hcost)

end FrontierRL.Generic318.Upper
namespace FrontierRL.Generic318.Lower

open MeasureTheory ProbabilityTheory Finset
open FrontierRL.Generic318.Path
open FrontierRL.Generic318.Dual
open FrontierRL.Generic318.Crossing
open FrontierRL.Generic318.Optimistic
open FrontierRL.Generic318.Ville

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_endpoint (a : ℝ) : Measurable (Y a) := by
  unfold Y
  fun_prop

noncomputable def endpointFactor (X : ℕ → Ω → ℝ) (a : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  Y a (X i ω)

theorem checkedEndpointMean (P : Measure Ω) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ)
    (a : ℝ) (i : ℕ) :
    (∫ ω, endpointFactor X a i ω ∂P) = (1-mean μ)/(1-a) := by
  unfold endpointFactor
  rw [← integral_map (hX i).aemeasurable (measurable_endpoint a).aestronglyMeasurable,
    hLaw i]
  unfold Y mean
  rw [integral_div,integral_sub (integrable_const (1:ℝ)) (integrable_unitIdentity μ hUnit),
    integral_const]
  simp

-- The best-arm hit event is an explicit measurable set of the entire
-- best-arm stream.
noncomputable def streamHit (a b : ℝ) (m : ℕ) : Set (ℕ → ℝ) :=
  hit (fun i reward => Y a (reward i)) b m

theorem measurableSet_streamHit (a b : ℝ) (m : ℕ) : MeasurableSet (streamHit a b m) :=
  measurableSet_hit _ (fun i => (measurable_endpoint a).comp (measurable_pi_apply i)) b m

omit [MeasurableSpace Ω] in
theorem streamHit_preimage (X : ℕ → Ω → ℝ) (a b : ℝ) (m : ℕ) :
    hit (endpointFactor X a) b m = (fun ω i => X i ω) ⁻¹' streamHit a b m := by
  ext ω
  rfl

theorem checkedIntersectionMeasure (P : Measure Ω)
    (X Z : ℕ → Ω → ℝ)
    (hInd : IndepFun (fun ω i => X i ω) (fun ω i => Z i ω) P)
    (a b : ℝ) (m J n : ℕ) :
    P (hit (endpointFactor X a) b m ∩ witnessEvent Z a J n) =
      P (hit (endpointFactor X a) b m) * P (witnessEvent Z a J n) := by
  rw [streamHit_preimage X a b m, witnessEvent_streamPreimage Z a J n]
  exact hInd.measure_inter_preimage_eq_mul _ _ (measurableSet_streamHit a b m)
    (measurableSet_streamWitness a J n)

theorem checkedFiniteLower (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X Z : ℕ → Ω → ℝ) (h : Experiment P μ ν X Z)
    (s : ℝ) (hs : 1 < s) (hMoment : moment μ (mean ν) s 1 = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (initial tie : Bool) (T : ℕ) (x : ℝ) (m : ℕ),
      2 ≤ x → ⌊x⌋₊+1+m ≤ T →
      (Real.exp (exploration (⌊x⌋₊+1+m)+1))^(s-1) *
        ((1-mean μ)/(1-mean ν))^m ≤ 1/2 →
      K * Real.exp (-s * exploration (⌊x⌋₊+1+m)) ≤
        P.real (overplay X Z initial tie T x) := by
  let a := mean ν
  let H := 1/(1-a)
  let ρ := (1-mean μ)/(1-a)
  let w := endpointFactor X a
  have ha : a ∈ Set.Ioo (0:ℝ) 1 := ⟨h.pos,lt_trans h.gap h.lt⟩
  have hH : 0 < H := div_pos (by norm_num) (sub_pos.mpr ha.2)
  have hleft := checkedStreamSupport P μ X h.leftMeas h.leftLaw h.leftUnit
  have hw : ∀ i, Measurable (w i) := fun i => (measurable_endpoint a).comp (h.leftMeas i)
  have hwInd : iIndepFun w P := h.leftInd.comp (fun _ x => Y a x)
    (fun _ => measurable_endpoint a)
  have hB : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω ∧ w i ω ≤ H := by
    intro i
    filter_upwards [hleft] with ω hω
    change 0 ≤ (1-X i ω)/(1-a) ∧ (1-X i ω)/(1-a) ≤ 1/(1-a)
    exact ⟨div_nonneg (sub_nonneg.mpr (hω i).2) (sub_pos.mpr ha.2).le,
      div_le_div_of_nonneg_right (by linarith [(hω i).1]) (sub_pos.mpr ha.2).le⟩
  have hwMean : ∀ i, (∫ ω, w i ω ∂P) = ρ :=
    checkedEndpointMean P μ X h.leftMeas h.leftLaw h.leftUnit a
  obtain ⟨_,_,_,hmom⟩ := factorPowerData P μ X h.leftMeas h.leftInd h.leftLaw
    h.leftUnit a s 1 ha.1 ha.2 hs.le (by norm_num : (1:ℝ) ∈ Set.Icc 0 1)
  have hwMom : ∀ i, (∫ ω, w i ω ^ s ∂P) = 1 := by
    intro i
    simpa [w,endpointFactor,factorRand,factor,Y,a,hMoment] using hmom i
  obtain ⟨J,p,hp,hW⟩ := checkedUniformWitness P ν Z h.rightMeas h.rightInd h.rightLaw
    h.rightUnit ha (show mean ν = a by rfl)
  have hpfin : p ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hW 0).2.1 (measure_lt_top P _))
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpfin
  let K := p.toReal / (2*H^s*Real.exp s)
  have hHs : 0 < H^s := Real.rpow_pos_of_pos hH s
  have hden : 0 < 2*H^s*Real.exp s := by positivity
  refine ⟨K,div_pos hpReal hden,?_⟩
  intro initial tie T x m hx hnT hSmall
  let n := ⌊x⌋₊+1+m
  let b := Real.exp (exploration n+1)
  have hn2 : 2 ≤ n := by
    have hf : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    dsimp [n]
    omega
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (by
    linarith [checkedExplorationNonnegative hn2])
  have hbPos : 0 < b := lt_trans zero_lt_one hb
  have hSmall' : b^(s-1)*ρ^m ≤ 1/2 := hSmall
  have hcross := checkedLowerCrossingEach P w hw hwInd b s H ρ hb hs hH
    hB hwMom hwMean m hSmall'
  change 1 / (2*(H*b)^s) ≤ P.real (hit w b m) at hcross
  have hWreal : p.toReal ≤ P.real (witnessEvent Z a J n) :=
    ENNReal.toReal_mono (measure_ne_top P _) (hW n).2.1
  have hsub : (hit w b m ∩ witnessEvent Z a J n : Set Ω) ≤ᵐ[P]
      overplay X Z initial tie T x := by
    filter_upwards [hleft,(hW n).2.2] with ω hω hopt
    intro hmem
    obtain ⟨k,hk,hkm,hgt,_,_⟩ := checkedStopWitness w b s hb m ω hmem.1
    change x < ((runPolicy X Z initial tie ω).right T : ℝ)
    exact checkedLowerRealCrossing (runPolicy X Z initial tie ω)
      (checkedEndpointMajorant (fun i => X i ω) hω)
      (le_trans (by norm_num) hx) ha hk hkm
      (checkedStreamMonotone (fun i => X i ω) hω k) hnT hgt (hopt hmem.2)
  have hprod : P.real (hit w b m ∩ witnessEvent Z a J n) =
      P.real (hit w b m) * P.real (witnessEvent Z a J n) := by
    unfold Measure.real
    rw [checkedIntersectionMeasure P X Z h.streams a b m J n, ENNReal.toReal_mul]
  have hprob : (1/(2*(H*b)^s))*p.toReal ≤ P.real (overplay X Z initial tie T x) := by
    calc
      (1/(2*(H*b)^s))*p.toReal ≤
          P.real (hit w b m)*P.real (witnessEvent Z a J n) :=
        mul_le_mul hcross hWreal hpReal.le measureReal_nonneg
      _ = P.real (hit w b m ∩ witnessEvent Z a J n) := hprod.symm
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  have heq : K * Real.exp (-s*exploration n) =
      (1/(2*(H*b)^s))*p.toReal := by
    have hE : (H*b)^s = H^s * (Real.exp s) * Real.exp (s*exploration n) := by
      rw [Real.mul_rpow hH.le hbPos.le]
      dsimp [b]
      rw [← Real.exp_mul]
      have harg : (exploration n+1)*s = s+s*exploration n := by ring
      rw [harg,Real.exp_add]
      ring
    rw [hE]
    dsimp [K]
    rw [show -s*exploration n = -(s*exploration n) by ring, Real.exp_neg]
    field_simp [hHs.ne', (Real.exp_pos s).ne', (Real.exp_pos (s*exploration n)).ne']
  change K * Real.exp (-s*exploration n) ≤ _
  rw [heq]
  exact hprob

end FrontierRL.Generic318.Lower

namespace FrontierRL.Generic318.Window

open Set Real Filter Asymptotics

-- Divergence of the real threshold is uniform on the entire window.
theorem checkedWindowLarge {γ : ℝ} (hγ : 0 < γ) (R : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, R ≤ x := by
  have hnat : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun T : ℕ => Real.log (T:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hpow : Tendsto (fun T : ℕ => Real.log (T:ℝ) ^ (1+γ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1+γ by linarith)).comp hlog
  filter_upwards [hpow.eventually_ge_atTop R] with T hT x hx
  exact hT.trans (show Real.log (T:ℝ) ^ (1+γ) ≤ x from hx.1)

-- A sufficiently late window is nonempty, including its endpoints.
theorem checkedWindowNonempty {γ : ℝ} (hγ : γ < 1) :
    ∀ᶠ T : ℕ in atTop, (window γ T).Nonempty := by
  have hlittle := isLittleO_log_rpow_rpow_atTop (1+γ) (show (0:ℝ)<1 by norm_num)
  have hn : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (hlittle.comp_tendsto hn).bound (show 0 < 1-γ by linarith)
  filter_upwards [h, eventually_ge_atTop (2:ℕ)] with T hT htwo
  have hpos : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hln : 0 ≤ Real.log (T:ℝ) := Real.log_nonneg hpos.le
  have hs : 0 ≤ (T:ℝ) := Nat.cast_nonneg T
  change ‖Real.log (T:ℝ) ^ (1+γ)‖ ≤ (1-γ)*‖(T:ℝ) ^ (1:ℝ)‖ at hT
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hln _), Real.rpow_one, Real.norm_of_nonneg hs] at hT
  exact ⟨_,le_rfl,hT⟩

-- Eventual power domination of any fixed natural power of the log.
theorem checkedEventualLogBound (n : ℕ) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ n ≤ ε * x ^ β := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) hβ).bound hε
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hx hx1
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  exact hx

-- The floor of a late real threshold stays within a factor two.
theorem checkedFloorBounds {x : ℝ} (hx : 2 ≤ x) :
    2 ≤ ⌊x⌋₊ ∧ x/2 ≤ (⌊x⌋₊:ℝ) ∧ (⌊x⌋₊:ℝ) ≤ x := by
  have hfloor := Nat.floor_le (show 0 ≤ x by linarith)
  have hf := Nat.lt_floor_add_one x
  exact ⟨Nat.le_floor (by simpa using hx), by linarith, hfloor⟩

theorem checkedExplorationUpper {t : ℕ} (ht : 2 ≤ t) :
    exploration t ≤ 2*Real.log (t:ℝ) := by
  have hlog : 0 < Real.log (t:ℝ) := Real.log_pos (by exact_mod_cast (show 1<t by omega))
  have h := Real.log_le_sub_one_of_pos hlog
  unfold exploration
  linarith

theorem checkedFloorExplorationLarge {x L₀ : ℝ} (hL₀ : 0 < L₀)
    (hx : 2 ≤ x) (hlarge : 2*Real.exp (L₀+1) ≤ x) : L₀ ≤ exploration ⌊x⌋₊ := by
  have hu := (checkedFloorBounds hx).2.1
  have huExp : Real.exp (L₀+1) ≤ (⌊x⌋₊:ℝ) := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) huExp
  rw [Real.log_exp] at hlog
  have hloglog : 0 ≤ Real.log (Real.log (⌊x⌋₊:ℝ)) := Real.log_nonneg (by linarith)
  unfold exploration
  linarith

-- The window's left endpoint supplies the useful inverse-power bound.
theorem checkedWindowLogTBound {γ x : ℝ} (hγ : 0 < γ) {T : ℕ} (ht : 2 ≤ T)
    (hx : x ∈ window γ T) : Real.log (T:ℝ) ≤ x ^ (1/(1+γ)) := by
  have htReal : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hlog0 : 0 ≤ Real.log (T:ℝ) := Real.log_nonneg htReal.le
  have hp : 0 ≤ 1/(1+γ) := by positivity
  have hpw := Real.rpow_le_rpow (Real.rpow_nonneg hlog0 _) hx.1 hp
  rw [← Real.rpow_mul hlog0] at hpw
  have hh : (1+γ)*(1/(1+γ))=1 := by
    field_simp [show 1+γ ≠ 0 by linarith]
  simpa only [hh,Real.rpow_one] using hpw

-- The loss from replacing the real threshold by its floor has constant
-- factor at most 4^s in the exponential exploration bound.
theorem checkedFloorTailFactor {s x : ℝ} (hs : 0 ≤ s) (hx : 4 ≤ x) :
    Real.exp (-s*exploration ⌊x⌋₊) ≤ (4:ℝ)^s * (x*Real.log x)^(-s) := by
  let u := (⌊x⌋₊:ℝ)
  have hub := checkedFloorBounds (show 2 ≤ x by linarith)
  have huHalf : x/2 ≤ u := hub.2.1
  have hu : 1 < u := by linarith
  have hlogu : 0 < Real.log u := Real.log_pos hu
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have huSq : x ≤ u^2 := by nlinarith [mul_nonneg (show 0≤u by linarith) (show 0≤u-2 by linarith)]
  have hlogSquare := Real.log_le_log (show 0<x by linarith) huSq
  rw [Real.log_pow] at hlogSquare
  have hlogHalf : Real.log x/2 ≤ Real.log u := by norm_num at hlogSquare; linarith
  have hhalfprod := mul_le_mul huHalf hlogHalf (by positivity) (by linarith : 0 ≤ u)
  have hprod : x*Real.log x/4 ≤ u*Real.log u := by nlinarith
  have hprodpos : 0 < x*Real.log x/4 := by positivity
  have hrpow := Real.rpow_le_rpow_of_nonpos hprodpos hprod (neg_nonpos.mpr hs)
  have hExp : Real.exp (-s*exploration ⌊x⌋₊) = (u*Real.log u)^(-s) := by
    rw [Real.rpow_def_of_pos (mul_pos (by linarith : 0<u) hlogu),Real.log_mul (by linarith) hlogu.ne']
    change Real.exp (-s*(Real.log u+Real.log (Real.log u))) = _
    congr 1
    ring
  have hR : (x*Real.log x/4)^(-s) = (4:ℝ)^s*(x*Real.log x)^(-s) := by
    rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤4)]
    have h4 : (4:ℝ)^s ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    field_simp [h4]
  rw [hExp,←hR]
  exact hrpow

end FrontierRL.Generic318.Window
namespace FrontierRL.Generic318.Window

open Real Filter Set

-- All numerical prerequisites for the upper-regret-tail proof, uniformly
-- on the full real deviation window.
theorem checkedUpperWindow {γ s L₀ : ℝ} (hγ : 0 < γ)
    (hs : 1 < s) (hL₀ : 0 < L₀) :
    ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T,
      let u := ⌊x⌋₊
      let L := exploration u
      2 ≤ x ∧ 2 ≤ T ∧ L₀ ≤ L ∧
      exploration T < (u:ℝ)/(128*L^2) ∧
      s*L ≤ (u:ℝ)/(2*L^2) ∧
      Real.exp (-s*L) ≤ (4:ℝ)^s*(x*Real.log x)^(-s) := by
  let α : ℝ := 1/(1+γ)
  let β : ℝ := 1-α
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α < 1 := by
    dsimp [α]
    apply (div_lt_iff₀ (show 0<1+γ by linarith)).mpr
    linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hαβ : α+β=1 := by dsimp [β]; ring
  have hspos : 0 < s := by linarith
  obtain ⟨R₂,hR₂⟩ := eventually_atTop.mp
    (checkedEventualLogBound 2 hβ (show (0:ℝ)<1/4096 by norm_num))
  obtain ⟨R₃,hR₃⟩ := eventually_atTop.mp
    (checkedEventualLogBound 3 (show (0:ℝ)<1 by norm_num)
      (show 0 < 1/(64*s) by positivity))
  filter_upwards [checkedWindowLarge hγ (4:ℝ),
    checkedWindowLarge hγ (2*Real.exp (L₀+1)), checkedWindowLarge hγ R₂,
    checkedWindowLarge hγ R₃, eventually_ge_atTop (2:ℕ)] with T hfour hbig h2 h3 hT
  intro x hx
  dsimp only
  let u := ⌊x⌋₊
  let L := exploration u
  have hx4 : 4 ≤ x := hfour x hx
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hhalf := (checkedFloorBounds hx2).2.1
  have hu : 2 ≤ u := (checkedFloorBounds hx2).1
  have huReal : (0:ℝ) < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hub : (u:ℝ) ≤ x := (checkedFloorBounds hx2).2.2
  have hL : L₀ ≤ L := checkedFloorExplorationLarge hL₀ hx2 (hbig x hx)
  have hLpos : 0 < L := hL₀.trans_le hL
  have hLupper : L ≤ 2*Real.log x :=
    (checkedExplorationUpper hu).trans (mul_le_mul_of_nonneg_left (Real.log_le_log huReal hub) (by norm_num))
  have hlogT : Real.log (T:ℝ) ≤ x^α := checkedWindowLogTBound hγ hT hx
  have hf : exploration T ≤ 2*x^α :=
    (checkedExplorationUpper hT).trans (mul_le_mul_of_nonneg_left hlogT (by norm_num))
  have hxpow : 0 < x^α := Real.rpow_pos_of_pos hxpos _
  have hlogSq : Real.log x ^ 2 ≤ (1/4096:ℝ)*x^β := hR₂ x (h2 x hx)
  have hlogCube : Real.log x ^ 3 ≤ (1/(64*s))*x := by
    simpa only [Real.rpow_one] using hR₃ x (h3 x hx)
  have hpower : x^α*x^β=x := by rw [← Real.rpow_add hxpos,hαβ,Real.rpow_one]
  have hLsq : L^2 ≤ 4*(Real.log x)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hLupper) (show 0 ≤ 2*Real.log x+L by positivity)]
  have hsmallFirst : exploration T*(128*L^2) ≤ 1024*(x^α*(Real.log x)^2) := by
    calc
      exploration T*(128*L^2) ≤ (2*x^α)*(128*L^2) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
      _ ≤ (2*x^α)*(128*(4*(Real.log x)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLsq (by norm_num)) (by positivity)
      _ = _ := by ring
  have hxquarter : x/4 < (u:ℝ) := by linarith
  have hsmallSecond : 1024*(x^α*(Real.log x)^2) ≤ x/4 := by
    calc
      1024*(x^α*(Real.log x)^2) ≤ 1024*(x^α*((1/4096:ℝ)*x^β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogSq hxpow.le) (by norm_num)
      _ = (x^α*x^β)/4 := by ring
      _ = x/4 := by rw [hpower]
  have hsmall : exploration T < (u:ℝ)/(128*L^2) := by
    apply (lt_div_iff₀ (show 0 < 128*L^2 by positivity)).mpr
    exact hsmallFirst.trans_lt (hsmallSecond.trans_lt hxquarter)
  have hLcube : L^3 ≤ (2*Real.log x)^3 := by
    gcongr
  have hslFirst : s*L*(2*L^2) ≤ 16*s*(Real.log x)^3 := by
    calc
      s*L*(2*L^2) = (2*s)*L^3 := by ring
      _ ≤ (2*s)*(2*Real.log x)^3 := mul_le_mul_of_nonneg_left hLcube (by positivity)
      _ = _ := by ring
  have hslSecond : 16*s*(Real.log x)^3 ≤ x/4 := by
    calc
      16*s*(Real.log x)^3 ≤ 16*s*((1/(64*s))*x) :=
        mul_le_mul_of_nonneg_left hlogCube (by positivity)
      _ = x/4 := by field_simp [hspos.ne']; norm_num
  have hsl : s*L ≤ (u:ℝ)/(2*L^2) := by
    apply (le_div_iff₀ (show 0 < 2*L^2 by positivity)).mpr
    exact hslFirst.trans (hslSecond.trans hxquarter.le)
  exact ⟨hx2,hT,hL,hsmall,hsl,checkedFloorTailFactor hspos.le hx4⟩

-- The requested range 0<γ<1 additionally guarantees nonempty windows.
theorem checkedUpperWindowNonempty {γ s L₀ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (hs : 1 < s) (hL₀ : 0 < L₀) :
    ∀ᶠ T : ℕ in atTop, (window γ T).Nonempty ∧ ∀ x ∈ window γ T,
      let u := ⌊x⌋₊
      let L := exploration u
      2 ≤ x ∧ 2 ≤ T ∧ L₀ ≤ L ∧
      exploration T < (u:ℝ)/(128*L^2) ∧
      s*L ≤ (u:ℝ)/(2*L^2) ∧
      Real.exp (-s*L) ≤ (4:ℝ)^s*(x*Real.log x)^(-s) :=
  (checkedWindowNonempty hγ1).and (checkedUpperWindow hγ hs hL₀)

end FrontierRL.Generic318.Window
namespace FrontierRL.Generic318.LowerWindow

open Filter Real
open scoped Topology

-- Every real threshold in the prescribed growing window eventually exceeds any fixed constant.
theorem checkedWindowLarge {γ : ℝ} (hγ : 0 < γ) (A : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, A ≤ x := by
  have hlog : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 A)] with T hT
  intro x hx
  have h1 : 1 ≤ Real.log (T : ℝ) := (le_max_left _ _).trans hT
  have hA : A ≤ Real.log (T : ℝ) := (le_max_right _ _).trans hT
  have hp : Real.log (T : ℝ) ≤ Real.log (T : ℝ) ^ (1+γ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le h1 (show (1 : ℝ) ≤ 1+γ by linarith))
  exact hA.trans (hp.trans hx.1)

-- A logarithm is eventually below any positive linear function.
private theorem checkedLogSmall {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c*x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop (0 : ℝ)] with x h hx
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx] at h
  exact (le_abs_self _).trans h

-- The explicit extension of a crossing threshold by a linear number of extra samples.
theorem checkedLowerWindow {γ s ρ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hs : 1 < s) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T,
      2 ≤ x ∧ ∃ m : ℕ,
        let n : ℕ := ⌊x⌋₊ + 1 + m
        let b : ℝ := Real.exp (exploration n + 1)
        n ≤ T ∧ b^(s-1) * ρ^m ≤ 1/2 ∧
          (4 : ℝ)^(-s) * (x * Real.log x)^(-s) ≤ Real.exp (-s * exploration n) := by
  let a : ℝ := -Real.log ρ
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hρ hρ₁)
  let c : ℝ := γ*a/(16*(s-1))
  have hc : 0 < c := div_pos (mul_pos hγ ha) (mul_pos (by norm_num) (sub_pos.mpr hs))
  obtain ⟨A, hA⟩ := eventually_atTop.mp (checkedLogSmall hc)
  let B : ℝ := max A (max 2 (max (4/γ) (4*(s-1+Real.log 2)/(γ*a))))
  filter_upwards [checkedWindowLarge hγ B] with T hT
  intro x hx
  have hBx : B ≤ x := hT x hx
  have hxA : A ≤ x := (le_max_left _ _).trans hBx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hBx)
  have hxg : 4/γ ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBx))
  have hxbig : 4*(s-1+Real.log 2)/(γ*a) ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBx))
  have hxp : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hgl : 4 ≤ x*γ := (div_le_iff₀ hγ).1 hxg
  have hbig : 4*(s-1+Real.log 2) ≤ x*(γ*a) := (div_le_iff₀ (mul_pos hγ ha)).1 hxbig
  let m : ℕ := ⌈γ*x/2⌉₊
  let n : ℕ := ⌊x⌋₊ + 1 + m
  have hmlo : γ*x/2 ≤ (m:ℝ) := Nat.le_ceil _
  have hmhi : (m:ℝ) < γ*x/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxp.le
  have hfloorlt : x < (⌊x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
  have hnc : (n:ℝ) = (⌊x⌋₊ : ℝ) + 1 + (m:ℝ) := by simp only [n, Nat.cast_add, Nat.cast_one]
  have hnlo : x < (n:ℝ) := by rw [hnc]; linarith only [hfloorlt, Nat.cast_nonneg (α := ℝ) m]
  have hnhi : (n:ℝ) ≤ (1+γ)*x := by rw [hnc]; nlinarith only [hfloor, hmhi, hgl]
  have hn2 : (n:ℝ) ≤ 2*x := by
    have hgap := mul_nonneg (sub_nonneg.mpr hγ₁.le) hxp.le
    nlinarith only [hnhi, hgap]
  have hnp : 0 < (n:ℝ) := hxp.trans hnlo
  have hn1 : 1 < (n:ℝ) := hx1.trans hnlo
  have hTbound : (n:ℝ) ≤ (T:ℝ) := by
    have hxT : x ≤ (1-γ)*(T:ℝ) := hx.2
    have hmul := mul_le_mul_of_nonneg_left hxT (show 0 ≤ 1+γ by linarith)
    have hsq : 0 ≤ γ^2*(T:ℝ) := mul_nonneg (sq_nonneg γ) (Nat.cast_nonneg T)
    nlinarith only [hnhi, hmul, hsq]
  have hnT : n ≤ T := by exact_mod_cast hTbound
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos hn1
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogn : Real.log (n:ℝ) ≤ 2*Real.log x := by
    calc
      Real.log (n:ℝ) ≤ Real.log (2*x) := Real.log_le_log hnp hn2
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxp.ne'
      _ ≤ 2*Real.log x := by linarith
  have hlogexpl : exploration n ≤ 4*Real.log x := by
    unfold exploration
    linarith only [hlogn, Real.log_le_self hln.le]
  have hsmall : Real.log x ≤ c*x := hA x hxA
  have hcoeff : 4*(s-1)*c = γ*a/4 := by
    dsimp [c]
    field_simp [show s-1 ≠ 0 by linarith]
    ring
  have hterm : (s-1)*(exploration n+1) + (m:ℝ)*Real.log ρ ≤ -Real.log 2 := by
    have hupper := mul_le_mul_of_nonneg_left (show exploration n+1 ≤ 4*Real.log x+1 by linarith) (show 0 ≤ s-1 by linarith)
    have hsmall' := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4*(s-1) by linarith)
    have hmean := mul_le_mul_of_nonneg_right hmlo ha.le
    have hρlog : Real.log ρ = -a := by dsimp [a]; ring
    rw [hρlog]
    nlinarith only [hupper, hsmall', hmean, hbig, congrArg (fun t : ℝ => t*x) hcoeff]
  have hb : Real.exp (exploration n+1)^(s-1) * ρ^m ≤ 1/2 := by
    have hρpow : ρ^m = Real.exp (Real.log ρ * (m:ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ]
    rw [hρpow, ← Real.exp_mul, ← Real.exp_add]
    calc
      Real.exp ((exploration n+1)*(s-1) + Real.log ρ*(m:ℝ)) ≤ Real.exp (-Real.log 2) := by
        exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hterm)
      _ = 1/2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  have hnpow : ((n:ℝ)*Real.log (n:ℝ)) ≤ 4*(x*Real.log x) := by
    calc
      (n:ℝ)*Real.log (n:ℝ) ≤ (2*x)*(2*Real.log x) :=
        mul_le_mul hn2 hlogn hln.le (by positivity)
      _ = 4*(x*Real.log x) := by ring
  have hexp : Real.exp (exploration n) = (n:ℝ)*Real.log (n:ℝ) := by
    unfold exploration
    rw [Real.exp_add, Real.exp_log hnp, Real.exp_log hln]
  have hbound : (4 : ℝ)^(-s)*(x*Real.log x)^(-s) ≤ Real.exp (-s*exploration n) := by
    calc
      (4 : ℝ)^(-s)*(x*Real.log x)^(-s) = (4*(x*Real.log x))^(-s) :=
        (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hxp.le hlx.le)).symm
      _ ≤ (Real.exp (exploration n))^(-s) := by
        apply Real.rpow_le_rpow_of_exponent_nonpos (Real.exp_pos _) _ (by linarith)
        rw [hexp]
        exact hnpow
      _ = Real.exp (-s*exploration n) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        ring
  exact ⟨hx2,m,hnT,hb,hbound⟩

end FrontierRL.Generic318.LowerWindow
namespace FrontierRL.Generic318.Meas

open MeasureTheory Set Real Finset Filter Path Dual

variable {Ω : Type*} [MeasurableSpace Ω]

-- A strict crossing of a finite log sum has a rational witness, including
-- the zero weight where an interior approximation is unnecessary.
theorem checkedRationalWeight {k : ℕ} (values : Fin k → ℝ)
    (hx : ∀ i, values i ∈ Icc (0:ℝ) 1) {b r L : ℝ}
    (hb : b < 1) (hr : r ∈ Ico (0:ℝ) 1)
    (hcross : L < logSum values b r) :
    ∃ q : ℚ, (q:ℝ) ∈ Ico (0:ℝ) 1 ∧ L < logSum values b (q:ℝ) := by
  by_cases hzero : r = 0
  · subst r
    exact ⟨0, by norm_num, by simpa only [Rat.cast_zero] using hcross⟩
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hzero)
  have hc := checkedLogSumContinuity values b r (fun i =>
    (checkedFactorPositive hb hr (hx i)).ne')
  have he : ∀ᶠ t in nhds r, L < logSum values b t :=
    ContinuousAt.eventually_lt continuousAt_const hc hcross
  have hp : ∀ᶠ t in nhds r, 0 < t := eventually_gt_nhds hr0
  have hlt : ∀ᶠ t in nhds r, t < 1 := eventually_lt_nhds hr.2
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (he.and (hp.and hlt))
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show r-ε < r by linarith)
  have hdist : dist (q:ℝ) r < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hh := hball hdist
  exact ⟨q,⟨hh.2.1.le,hh.2.2⟩,hh.1⟩

theorem checkedMeasurableLogSum (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (k : ℕ) (b r : ℝ) : Measurable (fun ω => prefixLogSum (fun i => X i ω) k b r) := by
  have hm : ∀ i, Measurable (fun ω => Real.log (factor b r (X i ω))) := by
    intro i
    apply Real.measurable_log.comp
    unfold factor
    exact measurable_const.add (measurable_const.mul ((measurable_const.sub (hX i)).div_const _))
  unfold prefixLogSum
  exact Finset.measurable_sum _ (fun i _ => hm i)

-- Strict crossing of the count-scaled variational quantity is equivalent
-- to a countable union of log-sum inequalities, provided the tape is bounded.
theorem checkedScaledCrossingIff (reward : ℕ → ℝ)
    (hx : ∀ i, reward i ∈ Icc (0:ℝ) 1) {k : ℕ} (hk : 0 < k)
    {b L : ℝ} (hb : b ∈ Ico (0:ℝ) 1) :
    L < (k:ℝ)*variationalDivergence reward k b ↔
      ∃ q : ℚ, (q:ℝ) ∈ Ico (0:ℝ) 1 ∧ L < prefixLogSum reward k b (q:ℝ) := by
  constructor
  · intro h
    obtain ⟨r,hr,hw⟩ := checkedInteriorWitness hk (fun i : Fin k => hx i.val) hb h
    obtain ⟨q,hq,hqw⟩ := checkedRationalWeight (fun i : Fin k => reward i.val)
      (fun i => hx i.val) hb.2 hr hw
    exact ⟨q,hq, by simpa only [checkedPrefixLogSum] using hqw⟩
  · rintro ⟨q,hq,hqw⟩
    have hm := checkedInteriorMajorant hk (fun i : Fin k => hx i.val) hb hq
    rw [checkedPrefixLogSum] at hm
    exact hqw.trans_le hm

theorem checkedFeasibleLevelMeasurable (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hx : ∀ ω i, X i ω ∈ Icc (0:ℝ) 1) (k : ℕ) {b L : ℝ}
    (hb : b ∈ Ico (0:ℝ) 1) :
    MeasurableSet {ω | (k:ℝ)*variationalDivergence (fun i => X i ω) k b ≤ L} := by
  by_cases hz : k = 0
  · subst k
    simp only [Nat.cast_zero, zero_mul]
    exact MeasurableSet.const _
  have hk : 0 < k := Nat.pos_of_ne_zero hz
  let E : Set Ω := ⋃ q : ℚ, {ω | (q:ℝ) ∈ Ico (0:ℝ) 1 ∧
      L < prefixLogSum (fun i => X i ω) k b (q:ℝ)}
  have he : MeasurableSet E := by
    apply MeasurableSet.iUnion
    intro q
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
      (checkedMeasurableLogSum X hX k b (q:ℝ)))
  have hEq : {ω | (k:ℝ)*variationalDivergence (fun i => X i ω) k b ≤ L} = Eᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, E, Set.mem_compl_iff, Set.mem_iUnion]
    rw [← checkedScaledCrossingIff (fun i => X i ω) (hx ω) hk hb, not_lt]
  rw [hEq]
  exact he.compl

-- For a nonnegative level, the index exceeds it exactly when there is a
-- strictly larger rational feasible threshold. This uses monotonicity but
-- does not require attainment of the index supremum.
theorem checkedIndexRationalIff (reward : ℕ → ℝ)
    (hx : ∀ i, reward i ∈ Icc (0:ℝ) 1) (k : ℕ) {L a : ℝ} (ha : 0 ≤ a) :
    a < indexAt (variationalDivergence reward) L k ↔
      ∃ q : ℚ, a < (q:ℝ) ∧ (q:ℝ) ∈ Ioo (0:ℝ) 1 ∧
        (k:ℝ)*variationalDivergence reward k (q:ℝ) ≤ L := by
  constructor
  · intro hi
    obtain ⟨b,hb,hab⟩ := (lt_csSup_iff
      (feasibleBddAbove (variationalDivergence reward) k L)
      (feasibleNonempty (variationalDivergence reward) k L)).mp hi
    rcases hb with hzero | ⟨hb,hcost⟩
    · subst b
      linarith
    obtain ⟨q,haq,hqb⟩ := exists_rat_btwn hab
    have hq : (q:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt haq,hqb.trans hb.2⟩
    have hm := checkedStreamMonotone reward hx k hq hb hqb.le
    exact ⟨q,haq,hq,(mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)).trans hcost⟩
  · rintro ⟨q,haq,hq,hcost⟩
    exact haq.trans_le (checkedIndexFeasible hq hcost)

theorem checkedIndexMeasurable (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hx : ∀ ω i, X i ω ∈ Icc (0:ℝ) 1) (k : ℕ) (L : ℝ) :
    Measurable (fun ω => indexAt (variationalDivergence (fun i => X i ω)) L k) := by
  apply measurable_of_Ioi
  intro a
  by_cases ha : 0 ≤ a
  · let E : Set Ω := ⋃ q : ℚ, {ω | (a < (q:ℝ) ∧ (q:ℝ) ∈ Ioo (0:ℝ) 1) ∧
        (k:ℝ)*variationalDivergence (fun i => X i ω) k (q:ℝ) ≤ L}
    have he : MeasurableSet E := by
      apply MeasurableSet.iUnion
      intro q
      by_cases hq : a < (q:ℝ) ∧ (q:ℝ) ∈ Ioo (0:ℝ) 1
      · exact (MeasurableSet.const _).inter (checkedFeasibleLevelMeasurable X hX hx k
          ⟨hq.2.1.le,hq.2.2⟩)
      · have hEmpty : {ω | (a < (q:ℝ) ∧ (q:ℝ) ∈ Ioo (0:ℝ) 1) ∧
              (k:ℝ)*variationalDivergence (fun i => X i ω) k (q:ℝ) ≤ L} = (∅ : Set Ω) := by
          ext ω
          constructor
          · intro hw
            exact (hq hw.1).elim
          · intro hw
            exact hw.elim
        rw [hEmpty]
        exact MeasurableSet.empty
    have hEq : (fun ω => indexAt (variationalDivergence (fun i => X i ω)) L k) ⁻¹' Ioi a = E := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioi, E, Set.mem_iUnion, Set.mem_setOf_eq]
      simpa only [and_assoc] using checkedIndexRationalIff (fun i => X i ω) (hx ω) k ha
    rw [hEq]
    exact he
  · have hEq : (fun ω => indexAt (variationalDivergence (fun i => X i ω)) L k) ⁻¹' Ioi a = (Set.univ : Set Ω) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact (lt_of_not_ge ha).trans_le (le_csSup
        (feasibleBddAbove (variationalDivergence (fun i => X i ω)) k L) (Or.inl rfl))
    rw [hEq]
    exact MeasurableSet.univ

-- Selecting the count using the history is measurable since the count is
-- discrete and every fixed-count index is measurable.
theorem checkedAtCount (J : ℕ → Ω → ℝ) (hJ : ∀ k, Measurable (J k))
    (c : Ω → ℕ) (hc : Measurable c) : Measurable (fun ω => J (c ω) ω) := by
  have hj : Measurable (fun p : Ω × ℕ => J p.2 p.1) :=
    measurable_from_prod_countable_left hJ
  exact hj.comp (measurable_id.prodMk hc)

theorem checkedChooseMeasurable (tie : Bool) (f g : Ω → ℝ) (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {ω | chooseLeft tie (f ω) (g ω)} := by
  cases tie
  · simpa [chooseLeft] using measurableSet_lt hg hf
  · simpa [chooseLeft, le_iff_lt_or_eq] using measurableSet_le hg hf

theorem checkedAfterInitMeasurable (I J : Ω → ℕ → ℕ → ℝ)
    (hI : ∀ t k, Measurable (fun ω => I ω t k))
    (hJ : ∀ t k, Measurable (fun ω => J ω t k)) (tie : Bool) (n : ℕ) :
    Measurable (fun ω => afterInitCounts (I ω) (J ω) tie n) := by
  classical
  induction n with
  | zero => simpa only [afterInitCounts] using
      (measurable_const : Measurable (fun _ : Ω => ((1,1):ℕ × ℕ)))
  | succ n ih =>
      let c : Ω → ℕ × ℕ := fun ω => afterInitCounts (I ω) (J ω) tie n
      have hc : Measurable c := ih
      have hleft := checkedAtCount (fun k ω => I ω (n+2) k) (hI (n+2))
        (fun ω => (c ω).1) hc.fst
      have hright := checkedAtCount (fun k ω => J ω (n+2) k) (hJ (n+2))
        (fun ω => (c ω).2) hc.snd
      have hm := checkedChooseMeasurable tie _ _ hleft hright
      have hl : Measurable (fun ω => ((c ω).1+1,(c ω).2)) :=
        (hc.fst.add measurable_const).prodMk hc.snd
      have hr : Measurable (fun ω => ((c ω).1,(c ω).2+1)) :=
        hc.fst.prodMk (hc.snd.add measurable_const)
      letI : DecidablePred (fun ω => chooseLeft tie (I ω (n+2) (c ω).1) (J ω (n+2) (c ω).2)) :=
        fun _ => Classical.propDecidable _
      have hs : Measurable (fun ω => if chooseLeft tie (I ω (n+2) (c ω).1) (J ω (n+2) (c ω).2) then
          ((c ω).1+1,(c ω).2) else ((c ω).1,(c ω).2+1)) :=
        @Measurable.ite Ω (ℕ × ℕ) _ _ _ _ _ (fun _ => Classical.propDecidable _) hm hl hr
      simpa only [afterInitCounts, c] using hs

theorem checkedPolicyCountsMeasurable (I J : Ω → ℕ → ℕ → ℝ)
    (hI : ∀ t k, Measurable (fun ω => I ω t k))
    (hJ : ∀ t k, Measurable (fun ω => J ω t k)) (initial tie : Bool) (T : ℕ) :
    Measurable (fun ω => policyCounts (I ω) (J ω) initial tie T) := by
  unfold policyCounts
  split_ifs <;> first | exact measurable_const | exact checkedAfterInitMeasurable I J hI hJ tie _

theorem checkedBoundedPolicyMeasurable (X Z : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hZ : ∀ i, Measurable (Z i))
    (hx : ∀ ω i, X i ω ∈ Icc (0:ℝ) 1) (hz : ∀ ω i, Z i ω ∈ Icc (0:ℝ) 1)
    (initial tie : Bool) (T : ℕ) :
    Measurable (fun ω => (runPolicy X Z initial tie ω).right T) := by
  exact (checkedPolicyCountsMeasurable
    (fun ω => index (variationalDivergence (fun i => X i ω)))
    (fun ω => index (variationalDivergence (fun i => Z i ω)))
    (fun t k => checkedIndexMeasurable X hX hx k (exploration t))
    (fun t k => checkedIndexMeasurable Z hZ hz k (exploration t)) initial tie T).snd

-- Clipping gives a genuinely measurable bounded-stream execution even on
-- unsupported samples. On almost every sample no clipping occurs.
noncomputable def clip (v : ℝ) : ℝ := max 0 (min 1 v)

theorem checkedClipUnit (v : ℝ) : clip v ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem checkedClipEq {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : clip v = v := by
  simp [clip, min_eq_right hv.2, max_eq_right hv.1]

theorem checkedClipMeasurable : Measurable clip :=
  measurable_const.max (measurable_const.min measurable_id)

theorem checkedSupportedCoordinates (P : Measure Ω) (μ : Measure ℝ)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hLaw : ∀ i, Measure.map (X i) P = μ) (hUnit : unitLaw μ) :
    ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc (0:ℝ) 1 := by
  apply ae_all_iff.2
  intro i
  apply (ae_map_iff (hX i).aemeasurable measurableSet_Icc).1
  rwa [hLaw i]

theorem checkedOverplayNullMeasurable (P : Measure Ω) (μ ν : Measure ℝ)
    (X Z : ℕ → Ω → ℝ) (h : Experiment P μ ν X Z) (initial tie : Bool)
    (T : ℕ) (x : ℝ) : NullMeasurableSet (overplay X Z initial tie T x) P := by
  let X' : ℕ → Ω → ℝ := fun i ω => clip (X i ω)
  let Z' : ℕ → Ω → ℝ := fun i ω => clip (Z i ω)
  have hm := checkedBoundedPolicyMeasurable X' Z'
    (fun i => checkedClipMeasurable.comp (h.leftMeas i))
    (fun i => checkedClipMeasurable.comp (h.rightMeas i))
    (fun ω i => checkedClipUnit (X i ω)) (fun ω i => checkedClipUnit (Z i ω)) initial tie T
  have hc : Measurable (fun ω => ((runPolicy X' Z' initial tie ω).right T:ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hm
  have hE : MeasurableSet (overplay X' Z' initial tie T x) := measurableSet_lt measurable_const hc
  have heq : overplay X Z initial tie T x =ᵐ[P] overplay X' Z' initial tie T x := by
    filter_upwards [checkedSupportedCoordinates P μ X h.leftMeas h.leftLaw h.leftUnit,
      checkedSupportedCoordinates P ν Z h.rightMeas h.rightLaw h.rightUnit] with ω hx hz
    have hxeq : (fun i => X' i ω) = (fun i => X i ω) := funext fun i => checkedClipEq (hx i)
    have hzeq : (fun i => Z' i ω) = (fun i => Z i ω) := funext fun i => checkedClipEq (hz i)
    apply propext
    change (x < ((policyCounts (index (variationalDivergence (fun i => X i ω)))
      (index (variationalDivergence (fun i => Z i ω))) initial tie T).2:ℝ)) ↔
      (x < ((policyCounts (index (variationalDivergence (fun i => X' i ω)))
        (index (variationalDivergence (fun i => Z' i ω))) initial tie T).2:ℝ))
    rw [hxeq,hzeq]
  exact hE.nullMeasurableSet.congr heq.symm

end FrontierRL.Generic318.Meas
namespace FrontierRL.Generic318.Rate

open Filter MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Z : ℕ → Ω → ℝ} {γ s : ℝ}

-- A constant times the claimed scale suffices simultaneously for all thresholds,
-- either order for the first two pulls, and either fixed tie rule.
theorem checkedUpperRate (h : Experiment P μ ν X Z) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hs : 1 < s) (hend : moment μ (mean ν) s 1 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ T : ℕ in atTop, ∀ (initial tie : Bool), ∀ x ∈ window γ T,
        P.real (overplay X Z initial tie T x) ≤ C * (x * Real.log x)^(-s) := by
  obtain ⟨K, L₀, hK, hL₀, hfinite⟩ :=
    Upper.checkedFiniteUpper P μ ν X Z h hs hend
  refine ⟨K * (4 : ℝ)^s, by positivity, ?_⟩
  filter_upwards [Window.checkedUpperWindowNonempty hγ hγ₁ hs hL₀] with T hw
  intro initial tie x hx
  obtain ⟨hx₂, ht, hL, hb, he, hr⟩ := hw.2 x hx
  refine (hfinite initial tie T x hx₂ ht hL hb he).trans ?_
  rw [mul_assoc K]
  exact mul_le_mul_of_nonneg_left hr hK.le

-- The lower bound uses a dual moment equal to one and an earlier crossing.
-- The gap ensures that the geometric remainder decays at a fixed rate.
theorem checkedLowerRate (h : Experiment P μ ν X Z) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hs : 1 < s) (hend : moment μ (mean ν) s 1 = 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ T : ℕ in atTop, ∀ (initial tie : Bool), ∀ x ∈ window γ T,
        c * (x * Real.log x)^(-s) ≤ P.real (overplay X Z initial tie T x) := by
  obtain ⟨K, hK, hfinite⟩ := Lower.checkedFiniteLower P μ ν X Z h s hs hend
  have hd : 0 < 1 - mean ν := sub_pos.mpr (h.gap.trans h.lt)
  have hr : 0 < (1 - mean μ)/(1 - mean ν) := div_pos (sub_pos.mpr h.lt) hd
  have hr₁ : (1 - mean μ)/(1 - mean ν) < 1 :=
    (div_lt_one hd).mpr (sub_lt_sub_left h.gap 1)
  refine ⟨K * (4 : ℝ)^(-s), by positivity, ?_⟩
  filter_upwards [LowerWindow.checkedLowerWindow hγ hγ₁ hs hr hr₁] with T hw
  intro initial tie x hx
  obtain ⟨hx₂, m, ht, he, hb⟩ := hw x hx
  refine le_trans ?_ (hfinite initial tie T x m hx₂ ht he)
  rw [mul_assoc K]
  exact mul_le_mul_of_nonneg_left hb hK.le

-- When some optimal rewards fall below the inferior mean, the root determines
-- the entropy ratio and an exact two-sided rate on the full real window.
theorem checkedSharpRate (h : Experiment P μ ν X Z) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hbelow : μ (Set.Iio (mean ν)) ≠ 0) :
    ∃ s : ℝ, 1 < s ∧ moment μ (mean ν) s 1 = 1 ∧
      Identity.actualExponent μ (mean ν) = ENNReal.ofReal s ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ T : ℕ in atTop, ∀ (initial tie : Bool), ∀ x ∈ window γ T,
          c * (x * Real.log x)^(-s) ≤ P.real (overplay X Z initial tie T x) ∧
          P.real (overplay X Z initial tie T x) ≤ C * (x * Real.log x)^(-s) := by
  obtain ⟨s, ⟨hs, hm⟩, _⟩ := Root.checkedRoot μ h.leftUnit h.gap hbelow
  have hratio := Identity.checkedActualExponent μ h.leftUnit h.gap hs hm
  obtain ⟨c, hc, hl⟩ := checkedLowerRate h hγ hγ₁ hs hm
  obtain ⟨C, hC, hu⟩ := checkedUpperRate h hγ hγ₁ hs hm.le
  refine ⟨s, hs, hm, hratio, c, C, hc, hC, ?_⟩
  filter_upwards [hl, hu] with T htl htu
  exact fun i j x hx => ⟨htl i j x hx, htu i j x hx⟩

-- With no optimal rewards below the inferior mean, the entropy ratio is
-- infinite and each fixed polynomial upper bound holds uniformly.
theorem checkedAllPowers (h : Experiment P μ ν X Z) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hn : μ (Set.Iio (mean ν)) = 0) :
    Identity.actualExponent μ (mean ν) = ⊤ ∧
      ∀ s : ℝ, 1 < s → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ T : ℕ in atTop, ∀ (initial tie : Bool), ∀ x ∈ window γ T,
          P.real (overplay X Z initial tie T x) ≤ C * (x * Real.log x)^(-s) := by
  refine ⟨Identity.checkedActualExponentInfinite μ h.leftUnit h.gap hn, ?_⟩
  intro s hs
  exact checkedUpperRate h hγ hγ₁ hs (Root.checkedNoMass μ h.leftUnit h.gap hn hs.le).le

end FrontierRL.Generic318.Rate
namespace FrontierRL.Generic318.IndexKL

open MeasureTheory Real Set
open scoped ENNReal

-- At a nonempty empirical prefix, the finite log-sup oracle agrees with
-- actual KLinf at every target strictly below one.
theorem checkedPrefixKL (reward : ℕ → ℝ)
    (hv : ∀ i, reward i ∈ Icc (0:ℝ) 1) {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : b < 1) :
    Identity.actualKLinf (Identity.empiricalLaw (fun i : Fin k => reward i.val)) b =
      ENNReal.ofReal (Dual.variationalDivergence reward k b) :=
  Identity.checkedEmpiricalKLinf hk (fun i : Fin k => reward i.val) (fun i ↦ hv i.val) hb

-- The cumulative exploration budget is strictly positive at every
-- completed decision clock, including the first one at t=2.
theorem checkedExplorationPositive {t : ℕ} (ht : 2 ≤ t) :
    0 < exploration t := by
  have htR : (2:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (4:ℝ)/3)
  have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (3:ℝ)/2)
  norm_num at h₁ h₂
  have hsum : Real.log (2:ℝ) = Real.log ((4:ℝ)/3) + Real.log ((3:ℝ)/2) := by
    rw [← Real.log_mul (by norm_num : (4:ℝ)/3 ≠ 0) (by norm_num : (3:ℝ)/2 ≠ 0)]
    norm_num
  have hhalf : (1:ℝ)/2 < Real.log (t:ℝ) := by
    have hlog := Real.log_le_log (by norm_num : 0 < (2:ℝ)) htR
    linarith
  have hmul : 1 < (t:ℝ) * Real.log (t:ℝ) := by
    have htemp := mul_le_mul_of_nonneg_right htR (show 0 ≤ Real.log (t:ℝ) by linarith)
    linarith
  unfold exploration
  rw [← Real.log_mul (by linarith : (t:ℝ) ≠ 0)
    (by linarith : Real.log (t:ℝ) ≠ 0)]
  exact Real.log_pos hmul

-- The policy's variational index is exactly the frozen-question index using
-- actual KLinf on all probability laws on [0,1], including thresholds zero and one.
theorem checkedIndexAtActualKL (reward : ℕ → ℝ)
    (hv : ∀ i, reward i ∈ Icc (0:ℝ) 1) {k : ℕ} (hk : 0 < k)
    {budget : ℝ} (hbudget : 0 ≤ budget) :
    Path.indexAt (Dual.variationalDivergence reward) budget k =
      sSup {b ∈ Icc (0:ℝ) 1 |
        Identity.actualKLinf (Identity.empiricalLaw (fun i : Fin k => reward i.val)) b ≤
          ENNReal.ofReal (budget/(k:ℝ))} := by
  let q := Identity.empiricalLaw (fun i : Fin k => reward i.val)
  let K := Dual.variationalDivergence reward
  let S : Set ℝ := {b ∈ Icc (0:ℝ) 1 |
    Identity.actualKLinf q b ≤ ENNReal.ofReal (budget/(k:ℝ))}
  change Path.indexAt K budget k = sSup S
  letI : IsProbabilityMeasure q := Identity.empirical_probability hk _
  have hq := Identity.empirical_unitLaw (fun i : Fin k => reward i.val) (fun i ↦ hv i.val)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hbudgetR : 0 ≤ budget/(k:ℝ) := div_nonneg hbudget hkR.le
  have hmean0 : 0 ≤ mean q := by
    unfold mean
    apply integral_nonneg_of_ae
    exact hq.mono (fun _ hx ↦ hx.1)
  have hinterior (b : ℝ) (hb : b < 1) :
      Identity.actualKLinf q b ≤ ENNReal.ofReal (budget/(k:ℝ)) ↔
        (k:ℝ) * K k b ≤ budget := by
    change Identity.actualKLinf q b ≤ ENNReal.ofReal (budget/(k:ℝ)) ↔ _
    rw [checkedPrefixKL reward hv hk hb, ENNReal.ofReal_le_ofReal_iff hbudgetR]
    rw [mul_comm (k:ℝ), ← le_div_iff₀ hkR]
  have hmem0 : 0 ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [Identity.checkedActualKLinfZero q hq hmean0]
    exact zero_le _
  have hB : BddAbove S := ⟨1, fun _ hb ↦ hb.1.2⟩
  have hne : S.Nonempty := ⟨0, hmem0⟩
  have hsub : Path.feasible K k budget ⊆ S := by
    rintro b (hb | ⟨hb, hcost⟩)
    · rwa [hb]
    · exact ⟨⟨hb.1.le, hb.2.le⟩, (hinterior b hb.2).mpr hcost⟩
  apply le_antisymm
  · unfold Path.indexAt
    exact csSup_le_csSup hB (Path.feasibleNonempty K k budget) hsub
  · apply csSup_le hne
    rintro b ⟨hb, hcost⟩
    have hi0 : 0 ≤ Path.indexAt K budget k :=
      le_csSup (Path.feasibleBddAbove K k budget) (Or.inl rfl)
    by_cases hb0 : b = 0
    · rwa [hb0]
    by_cases hb1 : b = 1
    · subst b
      have hmean1 : mean q = 1 :=
        (Identity.checkedOneEndpointFeasible q hq _ ENNReal.ofReal_lt_top).mp hcost
      by_contra! hidx
      let b := (Path.indexAt K budget k + 1)/2
      have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨by unfold b; linarith, by unfold b; linarith⟩
      have hm : b ≤ mean q := by rw [hmean1]; exact hb'.2.le
      have hc : Identity.actualKLinf q b ≤ ENNReal.ofReal (budget/(k:ℝ)) := by
        rw [Identity.checkedActualKLinfZero q hq hm]
        exact zero_le _
      have hle := Path.checkedIndexFeasible hb' ((hinterior b hb'.2).mp hc)
      unfold b at hle
      linarith
    · exact Path.checkedIndexFeasible
        ⟨lt_of_le_of_ne hb.1 (fun h ↦ hb0 h.symm), lt_of_le_of_ne hb.2 hb1⟩
        ((hinterior b (lt_of_le_of_ne hb.2 hb1)).mp hcost)

theorem checkedIndexAtCompletedActualKL (reward : ℕ → ℝ)
    (hv : ∀ i, reward i ∈ Icc (0:ℝ) 1) {k t : ℕ} (hk : 0 < k) (ht : 2 ≤ t) :
    Path.index (Dual.variationalDivergence reward) t k =
      sSup {b ∈ Icc (0:ℝ) 1 |
        Identity.actualKLinf (Identity.empiricalLaw (fun i : Fin k => reward i.val)) b ≤
          ENNReal.ofReal (exploration t/(k:ℝ))} :=
  checkedIndexAtActualKL reward hv hk (checkedExplorationPositive ht).le

end FrontierRL.Generic318.IndexKL

namespace FrontierRL.Generic318.LogLimit

open Set Real Filter Asymptotics

-- Uniform divergence of thresholds in the window, independent of an
-- arbitrary auxiliary family of functions.
theorem checkedThresholdsLarge {γ : ℝ} (hγ : 0 < γ) (R : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, R ≤ x := by
  have hn : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun T : ℕ => Real.log (T:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hp : Tendsto (fun T : ℕ => Real.log (T:ℝ) ^ (1+γ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1+γ by linarith)).comp hl
  filter_upwards [hp.eventually_ge_atTop R] with T hT x hx
  exact hT.trans hx.1

-- Logarithm of the strictly positive candidate rate at an interior
-- real threshold x>1.
theorem checkedLogRate {c x : ℝ} (hc : 0 < c) (hx : 1 < x) (s : ℝ) :
    Real.log (c*(x*Real.log x)^(-s)) =
      Real.log c-s*(Real.log x+Real.log (Real.log x)) := by
  have hxpos : 0 < x := by linarith
  have hlpos := Real.log_pos hx
  have hrate := Real.rpow_pos_of_pos (mul_pos hxpos hlpos) (-s)
  rw [Real.log_mul hc.ne' hrate.ne', Real.log_rpow (mul_pos hxpos hlpos),
    Real.log_mul hxpos.ne' hlpos.ne']
  ring

-- Two-sided uniform polynomial-logarithmic bounds imply uniform finite
-- log-tail exponent convergence, also uniformly over the auxiliary index i.
-- Global nonnegativity of F is unnecessary because its eventual lower bound
-- already proves positivity at every threshold under consideration.
theorem checkedFiniteLogLimit {ι : Type*} (F : ι → ℕ → ℝ → ℝ)
    {γ s c C : ℝ} (hγ : 0 < γ) (hs : 1 < s) (hc : 0 < c) (hC : 0 < C)
    (hsandwich : ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, ∀ i : ι,
      c*(x*Real.log x)^(-s) ≤ F i T x ∧ F i T x ≤ C*(x*Real.log x)^(-s)) :
    ∀ ε > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, ∀ i : ι,
      0 < F i T x ∧ |Real.log (F i T x)/Real.log x+s| < ε := by
  intro ε hε
  have hspos : 0 < s := by linarith
  obtain ⟨Rc,hRc⟩ := eventually_atTop.mp
    ((Real.isLittleO_const_log_atTop (c := Real.log c)).bound (show 0 < ε/4 by positivity))
  obtain ⟨RC,hRC⟩ := eventually_atTop.mp
    ((Real.isLittleO_const_log_atTop (c := Real.log C)).bound (show 0 < ε/4 by positivity))
  obtain ⟨Rll,hRll⟩ := eventually_atTop.mp
    ((Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound
      (show 0 < ε/(4*s) by positivity))
  filter_upwards [hsandwich,checkedThresholdsLarge hγ Rc,checkedThresholdsLarge hγ RC,
    checkedThresholdsLarge hγ Rll,checkedThresholdsLarge hγ (Real.exp 1)] with T hT htc htC htl hte
  intro x hx i
  have hxe : Real.exp 1 ≤ x := hte x hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hxe
  have hlog1 : 1 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos _) hxe
    simpa only [Real.log_exp] using hh
  have hxone : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxe
  have hl : 0 < Real.log x := by linarith
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hcNorm := hRc x (htc x hx)
  change ‖Real.log c‖ ≤ (ε/4)*‖Real.log x‖ at hcNorm
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hl.le] at hcNorm
  have hcLower : -(ε/4)*Real.log x ≤ Real.log c := by linarith [neg_abs_le (Real.log c)]
  have hCNorm := hRC x (htC x hx)
  change ‖Real.log C‖ ≤ (ε/4)*‖Real.log x‖ at hCNorm
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hl.le] at hCNorm
  have hCUpper : Real.log C ≤ (ε/4)*Real.log x := (le_abs_self _).trans hCNorm
  have hllNorm := hRll x (htl x hx)
  change ‖Real.log (Real.log x)‖ ≤ (ε/(4*s))*‖Real.log x‖ at hllNorm
  rw [Real.norm_of_nonneg hll,Real.norm_of_nonneg hl.le] at hllNorm
  have hllSmall : s*Real.log (Real.log x) ≤ (ε/4)*Real.log x := by
    calc
      s*Real.log (Real.log x) ≤ s*((ε/(4*s))*Real.log x) :=
        mul_le_mul_of_nonneg_left hllNorm hspos.le
      _ = (ε/4)*Real.log x := by field_simp [hspos.ne']
  obtain ⟨hlo,hhi⟩ := hT x hx i
  have hrate := Real.rpow_pos_of_pos (mul_pos hxpos hl) (-s)
  have hF : 0 < F i T x := (mul_pos hc hrate).trans_le hlo
  have hLogLo := Real.log_le_log (mul_pos hc hrate) hlo
  have hLogHi := Real.log_le_log hF hhi
  rw [checkedLogRate hc hxone s] at hLogLo
  rw [checkedLogRate hC hxone s] at hLogHi
  refine ⟨hF,abs_lt.mpr ⟨?_,?_⟩⟩
  · have hh : (-ε-s) < Real.log (F i T x)/Real.log x := by
      apply (lt_div_iff₀ hl).mpr
      nlinarith [mul_pos hε hl]
    linarith
  · have hh : Real.log (F i T x)/Real.log x < ε-s := by
      apply (div_lt_iff₀ hl).mpr
      nlinarith [mul_nonneg hspos.le hll,mul_pos hε hl]
    linarith

-- Bounds at every finite exponent s>1 imply log-tail divergence to
-- minus infinity, expressed without a false real log(0) convention.
-- The quantification over the index i remains uniform.
theorem checkedInfiniteLogLimit {ι : Type*} (F : ι → ℕ → ℝ → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hF : ∀ i T x, 0 ≤ F i T x)
    (hupper : ∀ s : ℝ, 1 < s → ∃ C > (0:ℝ),
      ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, ∀ i : ι,
        F i T x ≤ C*(x*Real.log x)^(-s)) :
    ∀ B : ℝ, ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, ∀ i : ι,
      F i T x = 0 ∨ Real.log (F i T x)/Real.log x < B := by
  intro B
  let s := max (2:ℝ) (2-B)
  have hs : 1 < s := (show (1:ℝ)<2 by norm_num).trans_le (le_max_left _ _)
  have hspos : 0 < s := by linarith
  have hsB : 2-B ≤ s := le_max_right _ _
  obtain ⟨C,hC,hbound⟩ := hupper s hs
  obtain ⟨RC,hRC⟩ := eventually_atTop.mp
    ((Real.isLittleO_const_log_atTop (c := Real.log C)).bound (show (0:ℝ)<1 by norm_num))
  filter_upwards [hbound,checkedThresholdsLarge hγ RC,checkedThresholdsLarge hγ (Real.exp 1)] with T hT htC hte
  intro x hx i
  by_cases hz : F i T x = 0
  · exact Or.inl hz
  have hpos : 0 < F i T x := lt_of_le_of_ne (hF i T x) (by intro he; exact hz he.symm)
  have hxe : Real.exp 1 ≤ x := hte x hx
  have hxone : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxe
  have hlog1 : 1 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos _) hxe
    simpa only [Real.log_exp] using hh
  have hl : 0 < Real.log x := by linarith
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hCNorm := hRC x (htC x hx)
  change ‖Real.log C‖ ≤ 1*‖Real.log x‖ at hCNorm
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hl.le,one_mul] at hCNorm
  have hCUpper : Real.log C ≤ Real.log x := (le_abs_self _).trans hCNorm
  have hlog := Real.log_le_log hpos (hT x hx i)
  rw [checkedLogRate hC hxone s] at hlog
  have hratio : Real.log (F i T x)/Real.log x ≤ 1-s := by
    apply (div_le_iff₀ hl).mpr
    nlinarith [mul_nonneg hspos.le hll]
  exact Or.inr (hratio.trans_lt (by linarith))

end FrontierRL.Generic318.LogLimit

namespace FrontierRL.Generic318.Rate

open Filter Topology

-- Only thresholds above one matter eventually. Zero probability gives minus infinity.
noncomputable def logRatio (p x : ℝ) : EReal :=
  if p = 0 then ⊥ else ↑(Real.log p / Real.log x)

noncomputable def worst (F : ℕ → ℝ → ℝ) (γ : ℝ) (T : ℕ) : EReal :=
  ⨅ x ∈ window γ T, logRatio (F T x) x

theorem checkedFiniteLimit {F : ℕ → ℝ → ℝ} {γ s : ℝ} (hγ₁ : γ < 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T,
       0 < F T x ∧ |Real.log (F T x) / Real.log x + s| < ε) :
    Tendsto (worst F γ) atTop (𝓝 ((-s : ℝ) : EReal)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨z, hyz, hzs⟩ := EReal.exists_between_coe_real hy
    have hz : z < -s := EReal.coe_lt_coe_iff.mp hzs
    filter_upwards [h (-s - z) (sub_pos.mpr hz)] with T hT
    unfold worst
    refine hyz.trans_le (le_iInf fun x => le_iInf fun hx => ?_)
    obtain ⟨hp, hb⟩ := hT x hx
    rw [logRatio, if_neg hp.ne', EReal.coe_le_coe_iff]
    linarith [(abs_lt.mp hb).1]
  · intro y hy
    obtain ⟨z, hsz, hzy⟩ := EReal.exists_between_coe_real hy
    have hz : -s < z := EReal.coe_lt_coe_iff.mp hsz
    filter_upwards [h (z - -s) (sub_pos.mpr hz), Window.checkedWindowNonempty hγ₁]
      with T hT hn
    obtain ⟨x, hx⟩ := hn
    obtain ⟨hp, hb⟩ := hT x hx
    unfold worst
    refine lt_of_le_of_lt (iInf₂_le x hx) (lt_trans ?_ hzy)
    rw [logRatio, if_neg hp.ne', EReal.coe_lt_coe_iff]
    linarith [(abs_lt.mp hb).2]

theorem checkedInfiniteLimit {F : ℕ → ℝ → ℝ} {γ : ℝ} (hγ₁ : γ < 1)
    (h : ∀ B : ℝ, ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T,
       F T x = 0 ∨ Real.log (F T x) / Real.log x < B) :
    Tendsto (worst F γ) atTop (𝓝 ⊥) := by
  refine tendsto_order.mpr ⟨fun y hy => (not_lt_of_ge bot_le hy).elim, ?_⟩
  intro y hy
  obtain ⟨z, _, hzy⟩ := EReal.exists_between_coe_real hy
  filter_upwards [h z, Window.checkedWindowNonempty hγ₁] with T hT hn
  obtain ⟨x, hx⟩ := hn
  unfold worst
  refine lt_of_le_of_lt (iInf₂_le x hx) ?_
  unfold logRatio
  split_ifs with he
  · exact hy
  · exact (EReal.coe_lt_coe_iff.mpr ((hT x hx).resolve_left he)).trans hzy

end FrontierRL.Generic318.Rate
namespace FrontierRL.Generic318.Rate

open Filter Topology MeasureTheory
open scoped ENNReal

-- The limit of the infimum, in the extended reals, for the actual count process.
theorem checkedTailExponent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Z : ℕ → Ω → ℝ} (h : Experiment P μ ν X Z) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (initial tie : Bool) :
    Tendsto (worst (fun T x => P.real (overplay X Z initial tie T x)) γ) atTop
      (𝓝 (-(Identity.actualExponent μ (mean ν) : EReal))) := by
  let F := fun (i : Bool × Bool) (T : ℕ) (x : ℝ) => P.real (overplay X Z i.1 i.2 T x)
  by_cases hzero : μ (Set.Iio (mean ν)) = 0
  · obtain ⟨hratio, hu⟩ := checkedAllPowers h hγ hγ₁ hzero
    rw [hratio, EReal.coe_ennreal_top, EReal.neg_top]
    apply checkedInfiniteLimit hγ₁
    have hnonneg : ∀ i T x, 0 ≤ F i T x := fun _ _ _ => measureReal_nonneg
    have hup : ∀ s : ℝ, 1 < s → ∃ C > (0:ℝ),
        ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, ∀ i, F i T x ≤ C*(x*Real.log x)^(-s) := by
      intro s hs
      obtain ⟨C, hC, hb⟩ := hu s hs
      refine ⟨C, hC, ?_⟩
      filter_upwards [hb] with T ht
      exact fun x hx i => ht i.1 i.2 x hx
    intro B
    filter_upwards [LogLimit.checkedInfiniteLogLimit F hγ hnonneg hup B] with T ht
    exact fun x hx => ht x hx (initial,tie)
  · obtain ⟨s, hs, _, hratio, c, C, hc, hC, hb⟩ := checkedSharpRate h hγ hγ₁ hzero
    have hsp : 0 ≤ s := le_trans zero_le_one hs.le
    have hcoe : (ENNReal.ofReal s : EReal) = (s : EReal) := by
      simp only [EReal.coe_ennreal_ofReal, max_eq_left hsp]
    rw [hratio, hcoe, ← EReal.coe_neg]
    apply checkedFiniteLimit hγ₁
    have hsand : ∀ᶠ T : ℕ in atTop, ∀ x ∈ window γ T, ∀ i,
        c*(x*Real.log x)^(-s) ≤ F i T x ∧ F i T x ≤ C*(x*Real.log x)^(-s) := by
      filter_upwards [hb] with T ht
      exact fun x hx i => ht i.1 i.2 x hx
    intro ε hε
    filter_upwards [LogLimit.checkedFiniteLogLimit F hγ hs hc hC hsand ε hε] with T ht
    exact fun x hx => ht x hx (initial,tie)

end FrontierRL.Generic318.Rate
namespace FrontierRL.Generic318.Certificate

open MeasureTheory Filter Topology Identity
open scoped ENNReal

def klIdentity : Prop :=
  ∀ (q : Measure ℝ) [IsProbabilityMeasure q], unitLaw q → ∀ a : ℝ, a < 1 →
    actualKLinf q a = ENNReal.ofReal (Tilt.interiorLogSup q a)

theorem checkedKLIdentity : klIdentity :=
  fun q _ hq _ ha => checkedKLinfIdentity q hq ha

def empiricalIndex : Prop :=
  ∀ (reward : ℕ → ℝ), (∀ i, reward i ∈ Set.Icc (0:ℝ) 1) →
    ∀ k t : ℕ, 0 < k → 2 ≤ t →
      Path.index (Dual.variationalDivergence reward) t k =
        sSup {b ∈ Set.Icc (0:ℝ) 1 |
          actualKLinf (empiricalLaw (fun i : Fin k => reward i.val)) b ≤
            ENNReal.ofReal (exploration t/(k:ℝ))}

theorem checkedEmpiricalIndex : empiricalIndex :=
  fun r hr _ _ hk ht => IndexKL.checkedIndexAtCompletedActualKL r hr hk ht

def eventMeasurability : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (μ ν : Measure ℝ)
    (X Z : ℕ → Ω → ℝ), Experiment P μ ν X Z →
      ∀ (initial tie : Bool) (T : ℕ) (x : ℝ),
        NullMeasurableSet (overplay X Z initial tie T x) P

theorem checkedEventMeasurability : eventMeasurability :=
  fun _ _ P μ ν X Z => Meas.checkedOverplayNullMeasurable P μ ν X Z

def uniqueRoot : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], unitLaw μ →
    ∀ a : ℝ, a < mean μ → μ (Set.Iio a) ≠ 0 →
      ∃! s : ℝ, 1 < s ∧ moment μ a s 1 = 1

theorem checkedUniqueRoot : uniqueRoot :=
  fun μ _ hμ _ ha hp => Root.checkedRoot μ hμ ha hp

def sharpCountBounds : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X Z : ℕ → Ω → ℝ), Experiment P μ ν X Z → ∀ γ : ℝ, 0 < γ → γ < 1 →
    μ (Set.Iio (mean ν)) ≠ 0 →
      ∃ s : ℝ, 1 < s ∧ moment μ (mean ν) s 1 = 1 ∧
        actualExponent μ (mean ν) = ENNReal.ofReal s ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ T : ℕ in atTop, ∀ (initial tie : Bool), ∀ x ∈ window γ T,
            c * (x * Real.log x)^(-s) ≤ P.real (overplay X Z initial tie T x) ∧
            P.real (overplay X Z initial tie T x) ≤ C * (x * Real.log x)^(-s)

theorem checkedSharpCountBounds : sharpCountBounds :=
  fun _ _ _ _ _ _ _ _ _ _ h _ hγ hγ₁ => Rate.checkedSharpRate h hγ hγ₁

def superpolynomial : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X Z : ℕ → Ω → ℝ), Experiment P μ ν X Z → ∀ γ : ℝ, 0 < γ → γ < 1 →
    μ (Set.Iio (mean ν)) = 0 →
      actualExponent μ (mean ν) = ⊤ ∧
        ∀ s : ℝ, 1 < s → ∃ C : ℝ, 0 < C ∧
          ∀ᶠ T : ℕ in atTop, ∀ (initial tie : Bool), ∀ x ∈ window γ T,
            P.real (overplay X Z initial tie T x) ≤ C * (x * Real.log x)^(-s)

theorem checkedSuperpolynomial : superpolynomial :=
  fun _ _ _ _ _ _ _ _ _ _ h _ hγ hγ₁ => Rate.checkedAllPowers h hγ hγ₁

-- The order of operations is the infimum over real thresholds followed
-- by the limit over integer horizons. The limit may be minus infinity.
def exactRegretTail : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X Z : ℕ → Ω → ℝ), Experiment P μ ν X Z →
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ initial tie : Bool,
        Tendsto (fun T : ℕ => ⨅ x ∈ window γ T,
          Rate.logRatio (P.real (overplay X Z initial tie T x)) x) atTop
          (𝓝 (-(actualExponent μ (mean ν) : EReal)))

theorem checkedExactRegretTail : exactRegretTail :=
  fun _ _ _ _ _ _ _ _ _ _ h _ hγ hγ₁ => Rate.checkedTailExponent h hγ hγ₁

end FrontierRL.Generic318.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Generic318.Certificate.klIdentity := FrontierRL.Generic318.Certificate.checkedKLIdentity
#print axioms FrontierRL.Generic318.Certificate.checkedKLIdentity
example : FrontierRL.Generic318.Certificate.empiricalIndex := FrontierRL.Generic318.Certificate.checkedEmpiricalIndex
#print axioms FrontierRL.Generic318.Certificate.checkedEmpiricalIndex
example : FrontierRL.Generic318.Certificate.eventMeasurability := FrontierRL.Generic318.Certificate.checkedEventMeasurability
#print axioms FrontierRL.Generic318.Certificate.checkedEventMeasurability
example : FrontierRL.Generic318.Certificate.uniqueRoot := FrontierRL.Generic318.Certificate.checkedUniqueRoot
#print axioms FrontierRL.Generic318.Certificate.checkedUniqueRoot
example : FrontierRL.Generic318.Certificate.sharpCountBounds := FrontierRL.Generic318.Certificate.checkedSharpCountBounds
#print axioms FrontierRL.Generic318.Certificate.checkedSharpCountBounds
example : FrontierRL.Generic318.Certificate.superpolynomial := FrontierRL.Generic318.Certificate.checkedSuperpolynomial
#print axioms FrontierRL.Generic318.Certificate.checkedSuperpolynomial
example : FrontierRL.Generic318.Certificate.exactRegretTail := FrontierRL.Generic318.Certificate.checkedExactRegretTail
#print axioms FrontierRL.Generic318.Certificate.checkedExactRegretTail

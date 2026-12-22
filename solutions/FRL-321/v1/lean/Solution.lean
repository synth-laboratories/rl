import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false

namespace FrontierRL.MOTS321

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

abbrev RewardTape (K T : ℕ) := Fin K → Fin T → ℝ
abbrev ScoreTape (K T : ℕ) := Fin T → Fin K → ℝ

noncomputable def rewardLaw {K : ℕ} (mu : Fin K → ℝ) (T : ℕ) : Measure (RewardTape K T) :=
  Measure.pi (fun i : Fin K => Measure.pi (fun _ : Fin T => gaussianReal (mu i) 1))

noncomputable def scoreLaw (K T : ℕ) : Measure (ScoreTape K T) :=
  Measure.pi (fun _ : Fin T => Measure.pi (fun _ : Fin K => gaussianReal 0 1))

noncomputable def experimentLaw {K : ℕ} (mu : Fin K → ℝ) (T : ℕ) :
    Measure (RewardTape K T × ScoreTape K T) := (rewardLaw mu T).prod (scoreLaw K T)

instance rewardLaw_probability {K : ℕ} (mu : Fin K → ℝ) (T : ℕ) :
    IsProbabilityMeasure (rewardLaw mu T) := by unfold rewardLaw; infer_instance
instance scoreLaw_probability (K T : ℕ) : IsProbabilityMeasure (scoreLaw K T) := by
  unfold scoreLaw; infer_instance
instance experimentLaw_probability {K : ℕ} (mu : Fin K → ℝ) (T : ℕ) :
    IsProbabilityMeasure (experimentLaw mu T) := by unfold experimentLaw; infer_instance

noncomputable def budget (K T : ℕ) : ℝ := (T : ℝ) / (K : ℝ)
noncomputable def logPos (x : ℝ) : ℝ := max 0 (Real.log x)

def rewardAt {K T : ℕ} (r : RewardTape K T) (i : Fin K) (n : ℕ) : ℝ :=
  if h : n < T then r i ⟨n,h⟩ else 0

def scoreAt {K T : ℕ} (z : ScoreTape K T) (t : ℕ) (i : Fin K) : ℝ :=
  if h : t < T then z ⟨t,h⟩ i else 0

noncomputable def empirical {K T : ℕ} (r : RewardTape K T) (i : Fin K) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, rewardAt r i j) / (n : ℝ)

noncomputable def centeredSum {K T : ℕ} (mu : Fin K → ℝ) (r : RewardTape K T)
    (i : Fin K) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (rewardAt r i j - mu i)

noncomputable def cap {K T : ℕ} (r : RewardTape K T) (i : Fin K) (n : ℕ) : ℝ :=
  empirical r i n + Real.sqrt (4 / (n : ℝ) * logPos (budget K T / (n : ℝ)))

noncomputable def score {K T : ℕ} (r : RewardTape K T) (i : Fin K) (n : ℕ) (z : ℝ) : ℝ :=
  min (empirical r i n + z / Real.sqrt (n : ℝ)) (cap r i n)

noncomputable def gap {K : ℕ} (mu : Fin K → ℝ) (b i : Fin K) : ℝ := mu b - mu i

def uniqueBest {K : ℕ} (mu : Fin K → ℝ) (b : Fin K) : Prop :=
  ∀ i : Fin K, i ≠ b → mu i < mu b

namespace Policy

-- A smaller rank takes precedence when scores tie.
def wins {K : ℕ} (rank : Fin K ≃ Fin K) (v : Fin K → ℝ) (a : Fin K) : Prop :=
  ∀ j : Fin K, v j < v a ∨ (v j = v a ∧ rank a ≤ rank j)

noncomputable def select {K : ℕ} (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (v : Fin K → ℝ) : Fin K := by
  classical
  exact if h : ∃ a : Fin K, wins rank v a then Classical.choose h else ⟨0,hK⟩

noncomputable def stepAction {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (z : ScoreTape K T) (t : ℕ) (c : Fin K → ℕ) : Fin K :=
  if ht : t < K then init ⟨t,ht⟩
  else select hK rank (fun i => score r i (c i) (scoreAt z t i))

noncomputable def counts {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (z : ScoreTape K T) : ℕ → Fin K → ℕ
  | 0 => fun _ => 0
  | t+1 => fun i =>
      let c := counts hK init rank r z t
      c i + if i = stepAction hK init rank r z t c then 1 else 0

noncomputable def action {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (z : ScoreTape K T) (t : ℕ) : Fin K :=
  stepAction hK init rank r z t (counts hK init rank r z t)

noncomputable def selectedScore {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (z : ScoreTape K T) (t : ℕ) : ℝ :=
  let i := action hK init rank r z t
  score r i (counts hK init rank r z t i) (scoreAt z t i)

noncomputable def lowCount {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (z : ScoreTape K T) : ℕ :=
  ((Finset.Ico K T).filter (fun t => action hK init rank r z t ≠ b ∧
    selectedScore hK init rank r z t ≤ mu b - δ)).card

noncomputable def countMean {K : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) : ℝ :=
  ∫ ω : RewardTape K T × ScoreTape K T,
    (counts hK init rank ω.1 ω.2 T i : ℝ) ∂experimentLaw mu T

noncomputable def regret {K : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (T : ℕ) (b : Fin K) : ℝ :=
  ∑ i, gap mu b i * countMean hK init rank mu T i

end Policy
end FrontierRL.MOTS321
namespace FrontierRL.MOTS321

open MeasureTheory ProbabilityTheory Finset

noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic x)

noncomputable def w (x : ℝ) : ℝ := 1 / Phi x - 1

noncomputable def tilt {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ)
    (r : RewardTape K T) (n : ℕ) : ℝ :=
  (empirical r b n - (mu b - δ)) * Real.sqrt (n : ℝ)

noncomputable def totalCharge {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ)
    (r : RewardTape K T) : ℝ :=
  ∑ n ∈ Icc 1 T, w (tilt mu b δ r n)

def goodCap {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ)
    (r : RewardTape K T) : Prop :=
  ∀ n ∈ Icc 1 T, mu b - δ < cap r b n

noncomputable def roundLaw (K : ℕ) : Measure (Fin K → ℝ) :=
  Measure.pi (fun _ : Fin K => gaussianReal 0 1)

instance roundLaw_probability (K : ℕ) : IsProbabilityMeasure (roundLaw K) := by
  unfold roundLaw
  infer_instance

end FrontierRL.MOTS321
namespace FrontierRL.MOTS321.Policy

open Finset

variable {K T : ℕ}

theorem exists_winner (hK : 0 < K) (rank : Fin K ≃ Fin K) (v : Fin K → ℝ) :
    ∃ a : Fin K, wins rank v a := by
  classical
  obtain ⟨g, _, hg⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0,hK⟩,Finset.mem_univ _⟩
  let s : Finset (Fin K) := Finset.univ.filter (fun i => v i = v g)
  have hs : s.Nonempty := ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s rank hs
  have hva : v a = v g := (Finset.mem_filter.mp ha).2
  refine ⟨a,fun j => ?_⟩
  have hj : v j ≤ v a := by rw [hva]; exact hg j (Finset.mem_univ _)
  rcases lt_or_eq_of_le hj with hj | hj
  · exact Or.inl hj
  · exact Or.inr ⟨hj,hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans hva⟩)⟩

theorem select_wins (hK : 0 < K) (rank : Fin K ≃ Fin K) (v : Fin K → ℝ) :
    wins rank v (select hK rank v) := by
  classical
  have h := exists_winner hK rank v
  unfold select
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem wins_unique (rank : Fin K ≃ Fin K) (v : Fin K → ℝ) {a b : Fin K}
    (ha : wins rank v a) (hb : wins rank v b) : a = b := by
  rcases ha b with ha' | ⟨ha',har⟩
  · rcases hb a with hb' | ⟨hb',_⟩ <;> linarith
  · rcases hb a with hb' | ⟨_,hbr⟩
    · linarith
    · exact rank.injective (le_antisymm har hbr)

theorem select_eq_iff (hK : 0 < K) (rank : Fin K ≃ Fin K) (v : Fin K → ℝ) (a : Fin K) :
    select hK rank v = a ↔ wins rank v a := by
  constructor
  · intro ha; rw [← ha]; exact select_wins hK rank v
  · intro ha; exact wins_unique rank v (select_wins hK rank v) ha

theorem select_max (hK : 0 < K) (rank : Fin K ≃ Fin K) (v : Fin K → ℝ) (j : Fin K) :
    v j ≤ v (select hK rank v) := by
  rcases select_wins hK rank v j with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

theorem select_of_strict (hK : 0 < K) (rank : Fin K ≃ Fin K) (v : Fin K → ℝ)
    (a : Fin K) (h : ∀ j : Fin K, j ≠ a → v j < v a) : select hK rank v = a := by
  apply (select_eq_iff hK rank v a).2
  intro j
  by_cases hj : j = a
  · subst j; exact Or.inr ⟨rfl,le_rfl⟩
  · exact Or.inl (h j hj)

variable (hK : 0 < K) (init rank : Fin K ≃ Fin K) (r : RewardTape K T) (z : ScoreTape K T)

@[simp] theorem counts_zero (i : Fin K) : counts hK init rank r z 0 i = 0 := rfl

theorem counts_step (t : ℕ) (i : Fin K) :
    counts hK init rank r z (t+1) i = counts hK init rank r z t i +
      if i = action hK init rank r z t then 1 else 0 := rfl

theorem action_initial {t : ℕ} (ht : t < K) :
    action hK init rank r z t = init ⟨t,ht⟩ := by
  unfold action stepAction
  rw [dif_pos ht]

theorem action_adaptive {t : ℕ} (ht : K ≤ t) :
    action hK init rank r z t = select hK rank
      (fun i => score r i (counts hK init rank r z t i) (scoreAt z t i)) := by
  unfold action stepAction
  rw [dif_neg (not_lt_of_ge ht)]

theorem action_max {t : ℕ} (ht : K ≤ t) (j : Fin K) :
    score r j (counts hK init rank r z t j) (scoreAt z t j) ≤ selectedScore hK init rank r z t := by
  unfold selectedScore
  rw [action_adaptive hK init rank r z ht]
  simpa using (select_max hK rank (fun i => score r i (counts hK init rank r z t i) (scoreAt z t i)) j)

theorem action_of_strict {t : ℕ} (ht : K ≤ t) (a : Fin K)
    (h : ∀ j : Fin K, j ≠ a →
      score r j (counts hK init rank r z t j) (scoreAt z t j) <
      score r a (counts hK init rank r z t a) (scoreAt z t a)) :
    action hK init rank r z t = a := by
  rw [action_adaptive hK init rank r z ht]
  exact select_of_strict hK rank _ a h

theorem counts_sum (t : ℕ) : ∑ i, counts hK init rank r z t i = t := by
  induction t with
  | zero => simp
  | succ t ih =>
      simp only [counts_step, Finset.sum_add_distrib, ih]
      simp

theorem counts_le_clock (t : ℕ) (i : Fin K) : counts hK init rank r z t i ≤ t := by
  calc
    counts hK init rank r z t i ≤ ∑ j, counts hK init rank r z t j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = t := counts_sum hK init rank r z t

theorem counts_mono (i : Fin K) : Monotone (fun t => counts hK init rank r z t i) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [counts_step]
  omega

theorem counts_initial_prefix (t : ℕ) (ht : t ≤ K) (i : Fin K) :
    counts hK init rank r z t i = if (init.symm i).val < t then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      have ht' : t < K := by omega
      rw [counts_step, ih (by omega), action_initial hK init rank r z ht']
      have heq : i = init ⟨t,ht'⟩ ↔ (init.symm i).val = t := by
        constructor
        · intro h; rw [h]; simp
        · intro h; apply init.symm.injective; apply Fin.ext; simpa using h
      rw [if_congr heq rfl rfl]
      split_ifs <;> omega

theorem counts_after_init (i : Fin K) : counts hK init rank r z K i = 1 := by
  rw [counts_initial_prefix hK init rank r z K le_rfl i]
  simp

theorem counts_pos {t : ℕ} (ht : K ≤ t) (i : Fin K) : 0 < counts hK init rank r z t i := by
  have h := counts_mono hK init rank r z i ht
  change counts hK init rank r z K i ≤ counts hK init rank r z t i at h
  rw [counts_after_init] at h
  omega

theorem counts_selected_strict {s t : ℕ} (hst : s < t) (i : Fin K)
    (hs : action hK init rank r z s = i) :
    counts hK init rank r z s i < counts hK init rank r z t i := by
  have hm := counts_mono hK init rank r z i (Nat.succ_le_of_lt hst)
  change counts hK init rank r z (s+1) i ≤ counts hK init rank r z t i at hm
  rw [counts_step,hs,if_pos rfl] at hm
  omega

theorem counts_selected_injective (i : Fin K) :
    Set.InjOn (fun t => counts hK init rank r z t i)
      {t | action hK init rank r z t = i} := by
  intro s hs t ht heq
  rcases lt_trichotomy s t with h | rfl | h
  · exact (False.elim ((counts_selected_strict hK init rank r z h i hs).ne heq))
  · rfl
  · exact (False.elim ((counts_selected_strict hK init rank r z h i ht).ne heq.symm))

theorem counts_eq_sum (t : ℕ) (i : Fin K) :
    counts hK init rank r z t i = ∑ u ∈ Finset.range t,
      if i = action hK init rank r z u then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [counts_step,ih,Finset.sum_range_succ]

theorem lowCount_eq_sum (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) :
    lowCount hK init rank mu b δ r z = ∑ t ∈ Finset.Ico K T,
      if action hK init rank r z t ≠ b ∧
        selectedScore hK init rank r z t ≤ mu b - δ then 1 else 0 := by
  unfold lowCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem lowCount_le_clock (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) :
    lowCount hK init rank mu b δ r z ≤ T := by
  unfold lowCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem counts_initial_le {t : ℕ} (ht : K ≤ t) (i : Fin K) :
    1 ≤ counts hK init rank r z t i := Nat.succ_le_of_lt (counts_pos hK init rank r z ht i)

end FrontierRL.MOTS321.Policy
namespace FrontierRL.MOTS321.Policy

open MeasureTheory Set

variable {K T : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_at_index {ι : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {β : Type*} [MeasurableSpace β]
    (J : ι → Ω → β) (hJ : ∀ i, Measurable (J i))
    (c : Ω → ι) (hc : Measurable c) : Measurable (fun ω => J (c ω) ω) := by
  have hj : Measurable (fun p : Ω × ι => J p.2 p.1) :=
    measurable_from_prod_countable_left hJ
  exact hj.comp (measurable_id.prodMk hc)

theorem measurable_rewardAt (i : Fin K) (n : ℕ) :
    Measurable (fun r : RewardTape K T => rewardAt r i n) := by
  unfold rewardAt
  split_ifs with h
  · exact (measurable_pi_apply (⟨n,h⟩ : Fin T)).comp (measurable_pi_apply i)
  · exact measurable_const

theorem measurable_scoreAt (t : ℕ) (i : Fin K) :
    Measurable (fun z : ScoreTape K T => scoreAt z t i) := by
  unfold scoreAt
  split_ifs with h
  · exact (measurable_pi_apply i).comp (measurable_pi_apply (⟨t,h⟩ : Fin T))
  · exact measurable_const

theorem measurable_empirical (i : Fin K) (n : ℕ) :
    Measurable (fun r : RewardTape K T => empirical r i n) := by
  unfold empirical
  exact (Finset.measurable_sum _ (fun j _ => measurable_rewardAt i j)).div_const _

theorem measurable_centeredSum (mu : Fin K → ℝ) (i : Fin K) (n : ℕ) :
    Measurable (fun r : RewardTape K T => centeredSum mu r i n) := by
  unfold centeredSum
  exact Finset.measurable_sum _ (fun j _ => (measurable_rewardAt i j).sub_const _)

theorem measurable_cap (i : Fin K) (n : ℕ) :
    Measurable (fun r : RewardTape K T => cap r i n) := by
  unfold cap
  exact (measurable_empirical i n).add measurable_const

theorem measurable_score (r : Ω → RewardTape K T) (z : Ω → ℝ)
    (hr : Measurable r) (hz : Measurable z) (i : Fin K) (n : ℕ) :
    Measurable (fun ω => score (r ω) i n (z ω)) := by
  unfold score
  exact (((measurable_empirical i n).comp hr).add (hz.div_const _)).min
    ((measurable_cap i n).comp hr)

theorem measurable_select (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (v : Fin K → Ω → ℝ) (hv : ∀ i, Measurable (v i)) :
    Measurable (fun ω => select hK rank (fun i => v i ω)) := by
  apply measurable_to_countable'
  intro a
  have heq : (fun ω => select hK rank (fun i => v i ω)) ⁻¹' {a} =
      ⋂ j : Fin K, {ω | v j ω < v a ω ∨ (v j ω = v a ω ∧ rank a ≤ rank j)} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter,Set.mem_setOf_eq]
    exact select_eq_iff hK rank (fun i => v i ω) a
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  exact (measurableSet_lt (hv j) (hv a)).union
    ((measurableSet_eq_fun (hv j) (hv a)).inter (MeasurableSet.const _))

theorem measurable_stepAction (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : Ω → RewardTape K T) (z : Ω → ScoreTape K T) (hr : Measurable r) (hz : Measurable z)
    (t : ℕ) (c : Ω → Fin K → ℕ) (hc : ∀ i, Measurable (fun ω => c ω i)) :
    Measurable (fun ω => stepAction hK init rank (r ω) (z ω) t (c ω)) := by
  by_cases ht : t < K
  · simpa only [stepAction,dif_pos ht] using
      (measurable_const : Measurable (fun _ : Ω => init ⟨t,ht⟩))
  · simp only [stepAction,dif_neg ht]
    apply measurable_select
    intro i
    exact measurable_at_index (fun n ω => score (r ω) i n (scoreAt (z ω) t i))
      (fun n => measurable_score r (fun ω => scoreAt (z ω) t i) hr
        ((measurable_scoreAt t i).comp hz) i n) (fun ω => c ω i) (hc i)

theorem measurable_counts (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : Ω → RewardTape K T) (z : Ω → ScoreTape K T) (hr : Measurable r) (hz : Measurable z)
    (t : ℕ) (i : Fin K) : Measurable (fun ω => counts hK init rank (r ω) (z ω) t i) := by
  induction t generalizing i with
  | zero => simp only [counts_zero]; exact measurable_const
  | succ t ih =>
      have ha := measurable_stepAction hK init rank r z hr hz t
        (fun ω => counts hK init rank (r ω) (z ω) t) ih
      have hcond : MeasurableSet {ω | i = action hK init rank (r ω) (z ω) t} :=
        by
          have h := ha (measurableSet_singleton i)
          change MeasurableSet {ω | action hK init rank (r ω) (z ω) t = i} at h
          simpa [eq_comm] using h
      have hm : Measurable (fun ω => if i = action hK init rank (r ω) (z ω) t then 1 else (0:ℕ)) :=
        measurable_const.ite hcond measurable_const
      simpa only [counts_step] using (ih i).add hm

theorem measurable_action (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : Ω → RewardTape K T) (z : Ω → ScoreTape K T) (hr : Measurable r) (hz : Measurable z)
    (t : ℕ) : Measurable (fun ω => action hK init rank (r ω) (z ω) t) :=
  measurable_stepAction hK init rank r z hr hz t _ (measurable_counts hK init rank r z hr hz t)

theorem measurable_selectedScore (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : Ω → RewardTape K T) (z : Ω → ScoreTape K T) (hr : Measurable r) (hz : Measurable z)
    (t : ℕ) : Measurable (fun ω => selectedScore hK init rank (r ω) (z ω) t) := by
  unfold selectedScore
  refine measurable_at_index (fun i ω => score (r ω) i
    (counts hK init rank (r ω) (z ω) t i) (scoreAt (z ω) t i)) ?_ _
    (measurable_action hK init rank r z hr hz t)
  intro i
  exact measurable_at_index (fun n ω => score (r ω) i n (scoreAt (z ω) t i))
    (fun n => measurable_score r (fun ω => scoreAt (z ω) t i) hr
      ((measurable_scoreAt t i).comp hz) i n) _ (measurable_counts hK init rank r z hr hz t i)

theorem measurable_lowCount (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ)
    (r : Ω → RewardTape K T) (z : Ω → ScoreTape K T) (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun ω => lowCount hK init rank mu b δ (r ω) (z ω)) := by
  simp only [lowCount_eq_sum]
  apply Finset.measurable_sum
  intro t _
  have hact := measurable_action hK init rank r z hr hz t
  have hscore := measurable_selectedScore hK init rank r z hr hz t
  have hneq : MeasurableSet {ω | action hK init rank (r ω) (z ω) t ≠ b} :=
    (hact (measurableSet_singleton b)).compl
  have hle : MeasurableSet {ω | selectedScore hK init rank (r ω) (z ω) t ≤ mu b - δ} :=
    measurableSet_le hscore measurable_const
  exact measurable_const.ite (hneq.inter hle) measurable_const

theorem integrable_counts (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : Ω → RewardTape K T) (z : Ω → ScoreTape K T) (hr : Measurable r) (hz : Measurable z)
    (P : Measure Ω) [IsProbabilityMeasure P] (t : ℕ) (i : Fin K) :
    Integrable (fun ω => (counts hK init rank (r ω) (z ω) t i : ℝ)) P := by
  apply (integrable_const (μ := P) (t : ℝ)).mono'
  · exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_counts hK init rank r z hr hz t i)).aestronglyMeasurable
  · apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast counts_le_clock hK init rank (r ω) (z ω) t i

theorem integrable_lowCount (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ)
    (r : Ω → RewardTape K T) (z : Ω → ScoreTape K T) (hr : Measurable r) (hz : Measurable z)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable (fun ω => (lowCount hK init rank mu b δ (r ω) (z ω) : ℝ)) P := by
  apply (integrable_const (μ := P) (T : ℝ)).mono'
  · exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_lowCount hK init rank mu b δ r z hr hz)).aestronglyMeasurable
  · apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast lowCount_le_clock hK init rank (r ω) (z ω) mu b δ

theorem countMean_nonneg (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) : 0 ≤ countMean hK init rank mu T i := by
  apply integral_nonneg
  intro ω
  positivity

theorem countMean_le_clock (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) : countMean hK init rank mu T i ≤ T := by
  have hI := integrable_counts hK init rank (fun ω : RewardTape K T × ScoreTape K T => ω.1)
    (fun ω => ω.2) measurable_fst measurable_snd (experimentLaw mu T) T i
  have h := integral_mono hI (integrable_const (μ := experimentLaw mu T) (T:ℝ))
    (fun ω => Nat.cast_le.mpr (counts_le_clock hK init rank ω.1 ω.2 T i))
  simpa [countMean] using h

theorem countMean_sum (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (T : ℕ) : ∑ i, countMean hK init rank mu T i = T := by
  unfold countMean
  rw [← integral_finset_sum]
  · have heq : (fun ω : RewardTape K T × ScoreTape K T =>
        ∑ i : Fin K, (counts hK init rank ω.1 ω.2 T i : ℝ)) = fun _ => (T:ℝ) := by
      funext ω
      exact_mod_cast counts_sum hK init rank ω.1 ω.2 T
    rw [heq]
    simp
  · intro i _
    exact integrable_counts hK init rank _ _ measurable_fst measurable_snd (experimentLaw mu T) T i

end FrontierRL.MOTS321.Policy
namespace FrontierRL.MOTS321.Policy

open Set Finset

variable {K T : ℕ}

theorem empirical_congr_prefix (r r' : RewardTape K T) (i : Fin K) (n : ℕ)
    (h : ∀ j < n, rewardAt r i j = rewardAt r' i j) :
    empirical r i n = empirical r' i n := by
  unfold empirical
  congr 1
  exact Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.mp hj))

theorem score_congr_prefix (r r' : RewardTape K T) (i : Fin K) (n : ℕ)
    (z z' : ℝ) (hz : z = z') (h : ∀ j < n, rewardAt r i j = rewardAt r' i j) :
    score r i n z = score r' i n z' := by
  unfold score cap
  rw [empirical_congr_prefix r r' i n h,hz]

variable (hK : 0 < K) (init rank : Fin K ≃ Fin K)

theorem action_congr (r r' : RewardTape K T) (z z' : ScoreTape K T) (t : ℕ)
    (hc : counts hK init rank r z t = counts hK init rank r' z' t)
    (hr : ∀ i j, j < counts hK init rank r z t i → rewardAt r i j = rewardAt r' i j)
    (hz : ∀ i, scoreAt z t i = scoreAt z' t i) :
    action hK init rank r z t = action hK init rank r' z' t := by
  by_cases ht : t < K
  · rw [action_initial hK init rank r z ht,action_initial hK init rank r' z' ht]
  · have htk := Nat.le_of_not_gt ht
    rw [action_adaptive hK init rank r z htk,action_adaptive hK init rank r' z' htk,← hc]
    congr 1
    funext i
    exact score_congr_prefix r r' i _ _ _ (hz i) (hr i)

theorem counts_score_prefix (r : RewardTape K T) (z z' : ScoreTape K T) (t : ℕ)
    (h : ∀ u < t, ∀ i, scoreAt z u i = scoreAt z' u i) :
    counts hK init rank r z t = counts hK init rank r z' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hc := ih (fun u hu i => h u (by omega) i)
      have ha := action_congr hK init rank r r z z' t hc (fun _ _ _ => rfl)
        (h t (by omega))
      funext i
      rw [counts_step,counts_step,hc,ha]

theorem action_score_prefix (r : RewardTape K T) (z z' : ScoreTape K T) (t : ℕ)
    (h : ∀ u ≤ t, ∀ i, scoreAt z u i = scoreAt z' u i) :
    action hK init rank r z t = action hK init rank r z' t :=
  action_congr hK init rank r r z z' t
    (counts_score_prefix hK init rank r z z' t (fun u hu i => h u hu.le i))
    (fun _ _ _ => rfl) (h t le_rfl)

theorem counts_arm_prefix (r r' : RewardTape K T) (z : ScoreTape K T)
    (a : Fin K) (m t : ℕ)
    (hr : ∀ i j, i ≠ a ∨ j < m → rewardAt r i j = rewardAt r' i j)
    (ht : counts hK init rank r z t a ≤ m) :
    counts hK init rank r z t = counts hK init rank r' z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hp : counts hK init rank r z t a ≤ m :=
        (counts_mono hK init rank r z a (Nat.le_succ t)).trans ht
      have hc := ih hp
      have ha := action_congr hK init rank r r' z z t hc (fun i j hj => by
        by_cases hi : i = a
        · subst i; exact hr a j (Or.inr (hj.trans_le hp))
        · exact hr i j (Or.inl hi)) (fun _ => rfl)
      funext i
      rw [counts_step,counts_step,hc,ha]

theorem arm_count_event_congr (r r' : RewardTape K T) (z : ScoreTape K T)
    (a : Fin K) (m t : ℕ)
    (hr : ∀ i j, i ≠ a ∨ j < m → rewardAt r i j = rewardAt r' i j) :
    counts hK init rank r z t a ≤ m ↔ counts hK init rank r' z t a ≤ m := by
  constructor
  · intro ht
    rw [← counts_arm_prefix hK init rank r r' z a m t hr ht]
    exact ht
  · intro ht
    rw [← counts_arm_prefix hK init rank r' r z a m t (fun i j hj => (hr i j hj).symm) ht]
    exact ht

-- Change the unused suffix of one arm to zero. Equality of the event does not
-- depend on actually reaching every count of that arm before the horizon.
def cutTape (r : RewardTape K T) (a : Fin K) (m : ℕ) : RewardTape K T :=
  fun i j => if i = a ∧ m ≤ j.val then 0 else r i j

theorem cutTape_preserve (r : RewardTape K T) (a i : Fin K) (m j : ℕ)
    (h : i ≠ a ∨ j < m) : rewardAt r i j = rewardAt (cutTape r a m) i j := by
  unfold rewardAt
  split_ifs with hj
  · unfold cutTape
    split_ifs with hi
    · rcases h with h | h
      · exact False.elim (h hi.1)
      · exact False.elim (not_le_of_gt h hi.2)
    · rfl
  · rfl

theorem arm_count_event_cutTape (r : RewardTape K T) (z : ScoreTape K T) (a : Fin K) (m t : ℕ) :
    counts hK init rank r z t a ≤ m ↔
      counts hK init rank (cutTape r a m) z t a ≤ m :=
  arm_count_event_congr hK init rank r (cutTape r a m) z a m t (cutTape_preserve r a · m ·)

end FrontierRL.MOTS321.Policy
namespace FrontierRL.MOTS321.Policy

open Filter Topology

-- The score definition in Common.lean uses precisely α=4 and ρ=1.
-- Constants here depend on neither horizons, arm counts nor mean vectors.
def minimaxClaim : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ) (hK : 0 < K), 2 ≤ K → K ≤ T →
    ∀ (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K), uniqueBest mu b →
      regret hK init rank mu T b ≤
        C * (Real.sqrt ((K : ℝ) * (T : ℝ)) + ∑ i, gap mu b i)

-- A quantitative per-arm upper bound with threshold slack. Constants may
-- depend on the fixed instance and positive thresholds, never on T.
def countUpperClaim : Prop :=
  ∀ (K : ℕ) (hK : 0 < K), 2 ≤ K →
    ∀ (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K), uniqueBest mu b →
      ∀ i : Fin K, i ≠ b → ∀ δ ξ : ℝ, 0 < δ → 0 < ξ → δ + ξ < gap mu b i →
        ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, K ≤ T →
          countMean hK init rank mu T i ≤
            2 * Real.log (T : ℝ) / (gap mu b i - δ - ξ)^2 + C

-- Horizons below the initialization budget are irrelevant to limits at top.
def exactCountClaim : Prop :=
  ∀ (K : ℕ) (hK : 0 < K), 2 ≤ K →
    ∀ (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K), uniqueBest mu b →
      ∀ i : Fin K, i ≠ b →
        Tendsto (fun T : ℕ => countMean hK init rank mu T i / Real.log (T : ℝ))
          atTop (𝓝 (2 / (gap mu b i)^2))

def exactRegretClaim : Prop :=
  ∀ (K : ℕ) (hK : 0 < K), 2 ≤ K →
    ∀ (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K), uniqueBest mu b →
      Tendsto (fun T : ℕ => regret hK init rank mu T b / Real.log (T : ℝ))
        atTop (𝓝 (∑ i ∈ Finset.univ.filter (fun i => i ≠ b), 2 / gap mu b i))

end FrontierRL.MOTS321.Policy
namespace FrontierRL.MOTS321.Cdf

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

-- Strict positivity at every finite threshold, by equivalence to Lebesgue measure.
theorem phi_pos (x : ℝ) : 0 < Phi x := by
  unfold Phi Measure.real
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have hv := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) hz
  rw [Real.volume_Iic] at hv
  exact ENNReal.top_ne_zero hv

theorem phi_le_one (x : ℝ) : Phi x ≤ 1 := by
  unfold Phi
  simpa using (measureReal_mono (μ := gaussianReal 0 1) (subset_univ (Iic x)))

theorem phi_mono : Monotone Phi := by
  intro a b hab
  exact measureReal_mono (Iic_subset_Iic.mpr hab)

theorem measurable_phi : Measurable Phi := phi_mono.measurable

theorem w_nonneg (x : ℝ) : 0 ≤ w x := by
  unfold w
  apply sub_nonneg.mpr
  exact (le_div_iff₀ (phi_pos x)).mpr (by simpa using phi_le_one x)

theorem w_antitone : Antitone w := by
  intro a b hab
  unfold w
  exact sub_le_sub_right (one_div_le_one_div_of_le (phi_pos a) (phi_mono hab)) 1

theorem measurable_w : Measurable w := w_antitone.measurable

-- Reflection of the standard normal law gives its survival probability.
theorem survival_ge (x : ℝ) : (gaussianReal 0 1).real {z | -x ≤ z} = Phi x := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hm := map_measureReal_apply (μ := gaussianReal 0 1)
    (measurable_neg : Measurable (fun z : ℝ => -z)) (s := Iic x) measurableSet_Iic
  rw [hmap] at hm
  have hset : (fun z : ℝ => -z) ⁻¹' Iic x = {z | -x ≤ z} := by
    ext z
    simp only [mem_preimage, mem_Iic, mem_setOf_eq]
    constructor
    · intro hz
      linarith
    · intro hz
      linarith
  rw [hset] at hm
  exact hm.symm

theorem survival (x : ℝ) : (gaussianReal 0 1).real {z | -x < z} = Phi x := by
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
  have hm : gaussianReal 0 1 (Ioi (-x)) = gaussianReal 0 1 (Ici (-x)) :=
    measure_congr Ioi_ae_eq_Ici
  change (gaussianReal 0 1 (Ioi (-x))).toReal = Phi x
  rw [hm]
  exact survival_ge x

-- The Chernoff upper tail follows directly from the normal moment generating function.
theorem gaussian_tail_ge {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real {z | x ≤ z} ≤ Real.exp (-(x^2)/2) := by
  have h := measure_ge_le_exp_cgf (μ := gaussianReal 0 1) (X := fun z : ℝ => z)
    x hx (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) x)
  have hcgf : cgf (fun z : ℝ => z) (gaussianReal 0 1) x = x^2/2 := by
    rw [cgf_gaussianReal (μ := 0) (v := 1) (by simp)]
    simp
  rw [hcgf] at h
  convert h using 2
  ring

theorem gaussian_tail_gt {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real {z | x < z} ≤ Real.exp (-(x^2)/2) :=
  (measureReal_mono (μ := gaussianReal 0 1)
      (show {z : ℝ | x < z} ⊆ {z : ℝ | x ≤ z} from fun z h => (show x ≤ z from le_of_lt (show x < z from h)))).trans
    (gaussian_tail_ge hx)

theorem phi_zero : Phi 0 = 1 / 2 := by
  have h := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (s := Iic (0 : ℝ)) measurableSet_Iic
  change Phi 0 + (gaussianReal 0 1).real (Iic (0 : ℝ))ᶜ = _ at h
  rw [compl_Iic, measureReal_univ_eq_one] at h
  have hs : (gaussianReal 0 1).real (Ioi 0) = Phi 0 := by simpa using survival 0
  rw [hs] at h
  linarith

theorem phi_complement (x : ℝ) :
    1 - Phi x = (gaussianReal 0 1).real {z | x < z} := by
  have h := measureReal_compl (μ := gaussianReal 0 1) (s := Iic x) measurableSet_Iic
  rw [compl_Iic, measureReal_univ_eq_one] at h
  exact h.symm

theorem phi_reflection (x : ℝ) : 1 - Phi x = Phi (-x) := by
  rw [phi_complement]
  simpa only [neg_neg] using survival (-x)

theorem phi_lt_one (x : ℝ) : Phi x < 1 := by
  have hp := phi_pos (-x)
  rw [← phi_reflection x] at hp
  linarith

theorem gaussian_lower_tail_le {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real {z | z ≤ -x} ≤ Real.exp (-(x^2)/2) := by
  change Phi (-x) ≤ _
  rw [← survival_ge (-x), neg_neg]
  exact gaussian_tail_ge hx

theorem gaussian_lower_tail_lt {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real {z | z < -x} ≤ Real.exp (-(x^2)/2) :=
  (measureReal_mono (μ := gaussianReal 0 1)
      (show {z : ℝ | z < -x} ⊆ {z : ℝ | z ≤ -x} from
        fun z h => (show z ≤ -x from le_of_lt (show z < -x from h)))).trans
    (gaussian_lower_tail_le hx)

theorem w_mul_phi (x : ℝ) : w x * Phi x = 1 - Phi x := by
  unfold w
  field_simp [ne_of_gt (phi_pos x)]

theorem w_upper_nonneg {x : ℝ} (hx : 0 ≤ x) : w x ≤ 2 * Real.exp (-(x^2)/2) := by
  have hhalf : (1/2 : ℝ) ≤ Phi x := by rw [← phi_zero]; exact phi_mono hx
  have htail : 1 - Phi x ≤ Real.exp (-(x^2)/2) := by
    rw [phi_complement]
    exact gaussian_tail_gt hx
  calc
    w x = (1-Phi x)/Phi x := by unfold w; field_simp [ne_of_gt (phi_pos x)]
    _ ≤ (1-Phi x)/(1/2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (phi_le_one x)) (by norm_num) hhalf
    _ = 2*(1-Phi x) := by ring
    _ ≤ _ := by gcongr

private theorem normal_interval_lower {x : ℝ} (hx : 0 ≤ x) :
    let h := (1+x)⁻¹
    let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x*x+3)/2)
    c*h ≤ Phi (-x) := by
  dsimp only
  let h : ℝ := (1+x)⁻¹
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x*x+3)/2)
  have hp : 0 < 1+x := by positivity
  have hh : 0 < h := inv_pos.mpr hp
  have hh₁ : h ≤ 1 := by
    change (1+x)⁻¹ ≤ 1
    rw [inv_le_one_iff₀]
    right
    linarith
  have hxh : x*h ≤ 1 := by
    change x*(1+x)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have hsq : (x+h)^2 ≤ x*x+3 := by
    nlinarith [mul_le_mul_of_nonneg_left hh₁ hh.le]
  have hdens (z : ℝ) (hz : z ∈ Icc x (x+h)) : c ≤ gaussianPDFReal 0 1 z := by
    have hz₀ : 0 ≤ z := hx.trans hz.1
    have hzs : z^2 ≤ (x+h)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (add_nonneg hz₀ (add_nonneg hx hh.le))]
    unfold c gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    gcongr
    linarith
  have hmass : c*h ≤ (gaussianReal 0 1).real (Icc x (x+h)) := by
    have hmono := setIntegral_ge_of_const_le (μ := volume) (s := Icc x (x+h))
      (f := gaussianPDFReal 0 1) measurableSet_Icc (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      hdens (integrable_gaussianPDFReal 0 1).restrict
    rw [Real.volume_real_Icc_of_le (by linarith : x ≤ x+h), add_sub_cancel_left] at hmono
    have hnonneg : 0 ≤ ∫ z in Icc x (x+h), gaussianPDFReal 0 1 z :=
      integral_nonneg (gaussianPDFReal_nonneg 0 1)
    unfold Measure.real
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal hnonneg]
    exact hmono
  calc
    c*h ≤ (gaussianReal 0 1).real (Icc x (x+h)) := hmass
    _ ≤ (gaussianReal 0 1).real (Ici x) := measureReal_mono Icc_subset_Ici_self
    _ = Phi (-x) := by simpa only [neg_neg] using survival_ge (-x)

theorem w_upper_neg : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    w (-x) ≤ C * (1+x) * Real.exp (x^2/2) := by
  let C : ℝ := Real.sqrt (2*Real.pi) * Real.exp (3/2)
  have hs : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hC : 0 < C := mul_pos hs (Real.exp_pos _)
  refine ⟨C, hC, fun x hx => ?_⟩
  have hp : 0 < 1+x := by positivity
  let h : ℝ := (1+x)⁻¹
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x*x+3)/2)
  let D : ℝ := C * (1+x) * Real.exp (x^2/2)
  have hD : 0 ≤ D := by positivity
  have hl : c*h ≤ Phi (-x) := normal_interval_lower hx
  have hprod : D*(c*h) = 1 := by
    unfold D c h C
    rw [show -(x*x+3)/2 = -(x^2/2) + -(3/2) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_neg]
    field_simp
  calc
    w (-x) ≤ 1/Phi (-x) := by unfold w; linarith
    _ ≤ D := by
      apply (div_le_iff₀ (phi_pos _)).2
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hl hD

end FrontierRL.MOTS321.Cdf

namespace FrontierRL.MOTS321.Gaussian

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {K : ℕ}

-- Safe reward-tape reads are measurable, including their out-of-range default.
theorem checkedRewardAtMeasurable (T : ℕ) (i : Fin K) (n : ℕ) :
    Measurable (fun r : RewardTape K T => rewardAt r i n) := by
  by_cases h : n < T
  · simpa [rewardAt, h] using (measurable_pi_apply ⟨n,h⟩).comp
      (measurable_pi_apply i : Measurable (fun r : RewardTape K T => r i))
  · simp [rewardAt, h]

-- The finite centered reward sum is measurable on the actual tape.
theorem checkedCenteredMeasurable (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) (n : ℕ) :
    Measurable (fun r : RewardTape K T => centeredSum mu r i n) := by
  unfold centeredSum
  exact Finset.measurable_sum _ (fun j _ => (checkedRewardAtMeasurable T i j).sub measurable_const)

-- The entire centered row has independent standard Gaussian coordinates.
theorem checkedCenteredTapeLaw (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) :
    Measure.map (fun r : RewardTape K T => fun j : Fin T => r i j - mu i)
      (rewardLaw mu T) = Measure.pi (fun _ : Fin T => gaussianReal 0 1) := by
  have hm : Measurable (fun r : RewardTape K T => r i) := measurable_pi_apply i
  have hc : Measurable (fun x : Fin T → ℝ => fun j : Fin T => x j - mu i) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply j).sub measurable_const
  change Measure.map ((fun (x : Fin T → ℝ) (j : Fin T) => x j - mu i) ∘
    (fun r : RewardTape K T => r i)) (rewardLaw mu T) = _
  rw [← Measure.map_map hc hm]
  have hr : Measure.map (fun r : RewardTape K T => r i) (rewardLaw mu T) =
      Measure.pi (fun _ : Fin T => gaussianReal (mu i) 1) :=
    (measurePreserving_eval (μ := fun j : Fin K =>
      Measure.pi (fun _ : Fin T => gaussianReal (mu j) 1)) i).map_eq
  rw [hr, Measure.pi_map_pi (f := fun _ : Fin T => fun x : ℝ => x - mu i)]
  · congr 1
    funext j
    rw [gaussianReal_map_sub_const, sub_self]
  · intro j
    exact (measurable_id.sub measurable_const).aemeasurable

-- Marginals of the centered row are standard Gaussians.
theorem checkedCenteredMarginal (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) (j : Fin T) :
    Measure.map (fun r : RewardTape K T => r i j - mu i) (rewardLaw mu T) = gaussianReal 0 1 := by
  have hm : Measurable (fun r : RewardTape K T => fun j : Fin T => r i j - mu i) :=
    measurable_pi_lambda _ (fun j => ((measurable_pi_apply j).comp (measurable_pi_apply i)).sub measurable_const)
  change Measure.map ((fun x : Fin T → ℝ => x j) ∘
    (fun r : RewardTape K T => fun j : Fin T => r i j - mu i)) (rewardLaw mu T) = _
  rw [← Measure.map_map (measurable_pi_apply j) hm, checkedCenteredTapeLaw]
  exact (measurePreserving_eval (μ := fun _ : Fin T => gaussianReal 0 1) j).map_eq

-- Every centered coordinate of a row is measurable.
theorem checkedCenteredCoordinateMeasurable (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) (j : Fin T) :
    Measurable (fun r : RewardTape K T => r i j - mu i) :=
  ((measurable_pi_apply j).comp (measurable_pi_apply i)).sub measurable_const

-- Independence of the centered coordinates of a fixed arm.
theorem checkedCenteredIndep (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) :
    iIndepFun (fun (j : Fin T) (r : RewardTape K T) => r i j - mu i) (rewardLaw mu T) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j =>
    (checkedCenteredCoordinateMeasurable mu T i j).aemeasurable)).2
  rw [checkedCenteredTapeLaw]
  congr 1
  funext j
  rw [checkedCenteredMarginal]

-- A single centered reward's exact exponential moment, including integrability.
theorem checkedCoordinateExpMoment (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) (j : Fin T) (θ : ℝ) :
    Integrable (fun r : RewardTape K T => Real.exp (θ * (r i j - mu i))) (rewardLaw mu T) ∧
      (∫ r : RewardTape K T, Real.exp (θ * (r i j - mu i)) ∂rewardLaw mu T) = Real.exp (θ^2/2) := by
  have hm : mgf (fun r : RewardTape K T => r i j - mu i) (rewardLaw mu T) θ =
      Real.exp (θ^2/2) := by
    rw [mgf_gaussianReal (checkedCenteredMarginal mu T i j) θ]
    simp
  refine ⟨?_, hm⟩
  rw [← mgf_pos_iff, hm]
  exact Real.exp_pos _

private def prefixFin (T n : ℕ) : Finset (Fin T) := univ.filter (fun j => j.val < n)

private theorem prefixFin_zero (T : ℕ) : prefixFin T 0 = ∅ := by
  ext j
  simp [prefixFin]

private theorem prefixFin_succ {T n : ℕ} (hn : n < T) :
    prefixFin T (n+1) = insert ⟨n,hn⟩ (prefixFin T n) := by
  ext j
  simp only [prefixFin, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private theorem prefixFin_card {T n : ℕ} (hn : n ≤ T) : (prefixFin T n).card = n := by
  induction n with
  | zero => simp [prefixFin_zero]
  | succ n ih =>
    have hnt : n < T := by omega
    rw [prefixFin_succ hnt, card_insert_of_notMem, ih hnt.le]
    simp [prefixFin]

private theorem sum_prefixFin (mu : Fin K → ℝ) (T : ℕ) (i : Fin K)
    (r : RewardTape K T) (n : ℕ) (hn : n ≤ T) :
    centeredSum mu r i n = ∑ j ∈ prefixFin T n, (r i j - mu i) := by
  induction n with
  | zero => simp [centeredSum, prefixFin_zero]
  | succ n ih =>
    have hnt : n < T := by omega
    rw [centeredSum, sum_range_succ, prefixFin_succ hnt, sum_insert]
    · rw [← ih hnt.le]
      simp [centeredSum, rewardAt, hnt, add_comm]
    · simp [prefixFin]

-- Every in-range centered prefix has the exact Gaussian exponential moment.
theorem checkedPrefixExpMoment (mu : Fin K → ℝ) (T : ℕ) (i : Fin K)
    (n : ℕ) (hn : n ≤ T) (θ : ℝ) :
    Integrable (fun r : RewardTape K T => Real.exp (θ * centeredSum mu r i n)) (rewardLaw mu T) ∧
      (∫ r : RewardTape K T, Real.exp (θ * centeredSum mu r i n) ∂rewardLaw mu T) =
        Real.exp ((n:ℝ) * θ^2/2) := by
  have hX := checkedCenteredIndep mu T i
  have hm := checkedCenteredCoordinateMeasurable mu T i
  have hmgf := hX.mgf_sum (t := θ) hm (prefixFin T n)
  have hsum : (fun r : RewardTape K T => centeredSum mu r i n) =
      ∑ j ∈ prefixFin T n, (fun r : RewardTape K T => r i j - mu i) := by
    funext r
    rw [sum_prefixFin mu T i r n hn, Finset.sum_apply]
  rw [← hsum] at hmgf
  have hprod : (∏ j ∈ prefixFin T n,
      mgf (fun r : RewardTape K T => r i j - mu i) (rewardLaw mu T) θ) =
      Real.exp ((n:ℝ) * θ^2/2) := by
    simp_rw [mgf, (checkedCoordinateExpMoment mu T i _ θ).2]
    rw [prod_const, prefixFin_card hn, ← Real.exp_nat_mul]
    congr 1
    ring
  have heq := hmgf.trans hprod
  exact ⟨by rw [← mgf_pos_iff, heq]; exact Real.exp_pos _, heq⟩

-- Chernoff bound for every upper deviation of a nonempty centered prefix.
theorem checkedGaussianUpper (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) (n : ℕ)
    (hn : 0 < n) (hnT : n ≤ T) (u : ℝ) (hu : 0 ≤ u) :
    (rewardLaw mu T).real {r | u ≤ centeredSum mu r i n} ≤
      Real.exp (-(u^2/(2*(n:ℝ)))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let θ := u/(n:ℝ)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have h := checkedPrefixExpMoment mu T i n hnT θ
  calc
    _ ≤ Real.exp (-θ*u) * mgf (fun r => centeredSum mu r i n) (rewardLaw mu T) θ :=
      measure_ge_le_exp_mul_mgf u hθ h.1
    _ = _ := by
      rw [show mgf (fun r => centeredSum mu r i n) (rewardLaw mu T) θ = _ from h.2,
        ← Real.exp_add]
      congr 1
      dsimp [θ]
      field_simp; ring

-- Chernoff bound for every negative deviation of a nonempty centered prefix.
theorem checkedGaussianLower (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) (n : ℕ)
    (hn : 0 < n) (hnT : n ≤ T) (u : ℝ) (hu : 0 ≤ u) :
    (rewardLaw mu T).real {r | u ≤ -centeredSum mu r i n} ≤
      Real.exp (-(u^2/(2*(n:ℝ)))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let θ := -u/(n:ℝ)
  have hθ : θ ≤ 0 := by dsimp [θ]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hn'.le
  have h := checkedPrefixExpMoment mu T i n hnT θ
  have hset : {r : RewardTape K T | u ≤ -centeredSum mu r i n} =
      {r : RewardTape K T | centeredSum mu r i n ≤ -u} := by ext r; change (u ≤ -centeredSum mu r i n) ↔ (centeredSum mu r i n ≤ -u); constructor <;> intro h <;> linarith
  rw [hset]
  calc
    _ ≤ Real.exp (-θ*(-u)) * mgf (fun r => centeredSum mu r i n) (rewardLaw mu T) θ :=
      measure_le_le_exp_mul_mgf (-u) hθ h.1
    _ = _ := by
      rw [show mgf (fun r => centeredSum mu r i n) (rewardLaw mu T) θ = _ from h.2,
        ← Real.exp_add]
      congr 1
      dsimp [θ]
      field_simp; ring

section MaximalProduct

open Set
variable {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}

private noncomputable def prefixProduct (F : Fin D → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∏ j ∈ prefixFin D n, F j ω

private def firstCross (F : Fin D → Ω → ℝ≥0∞) (b : ℝ≥0∞) (n : ℕ) : Set Ω :=
  {ω | b ≤ prefixProduct F n ω ∧ ∀ k < n, prefixProduct F k ω < b}

private theorem productMeasurable (F : Fin D → Ω → ℝ≥0∞)
    (hF : ∀ j, Measurable (F j)) (s : Finset (Fin D)) :
    Measurable (fun ω => ∏ j ∈ s, F j ω) :=
  Finset.measurable_prod _ (fun i _ => hF i)

private theorem firstCrossMeasurable (F : Fin D → Ω → ℝ≥0∞)
    (hF : ∀ j, Measurable (F j)) (b : ℝ≥0∞) (n : ℕ) :
    MeasurableSet (firstCross F b n) := by
  have heq : firstCross F b n = {ω | b ≤ prefixProduct F n ω} ∩
      ⋂ k : ℕ, ⋂ (_ : k < n), {ω | prefixProduct F k ω < b} := by
    ext ω
    simp [firstCross]
  rw [heq]
  exact (measurableSet_le measurable_const (productMeasurable F hF _)).inter
    (MeasurableSet.iInter (fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (productMeasurable F hF _) measurable_const))

private def tupleLift {s : Finset (Fin D)} (j : Fin D) (v : s → ℝ≥0∞) : ℝ≥0∞ :=
  if h : j ∈ s then v ⟨j,h⟩ else 1

private theorem tupleLiftMeasurable {s : Finset (Fin D)} (j : Fin D) :
    Measurable (tupleLift (s := s) j) := by
  change Measurable (fun v : s → ℝ≥0∞ => if h : j ∈ s then v ⟨j,h⟩ else 1)
  by_cases hj : j ∈ s
  · simp only [dif_pos hj]
    exact measurable_pi_apply (⟨j,hj⟩ : s)
  · simp only [dif_neg hj]
    exact measurable_const

private theorem prefixFin_mono (D : ℕ) : Monotone (prefixFin D) := by
  intro n m hnm j hj
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans_le hnm⟩

omit [MeasurableSpace Ω] in
private theorem tupleProduct_eq (F : Fin D → Ω → ℝ≥0∞) {s t : Finset (Fin D)}
    (hst : t ⊆ s) (ω : Ω) :
    (∏ j ∈ t, tupleLift (s := s) j (fun j : s => F j ω)) = ∏ j ∈ t, F j ω := by
  apply Finset.prod_congr rfl
  intro j hj
  simp [tupleLift, hst hj]

omit [MeasurableSpace Ω] in
private theorem firstCrossLocal (F : Fin D → Ω → ℝ≥0∞) (b : ℝ≥0∞) (n : ℕ) (ω : Ω) :
    let s := prefixFin D n
    let v : s → ℝ≥0∞ := fun j => F j ω
    v ∈ firstCross (tupleLift (s := s)) b n ↔ ω ∈ firstCross F b n := by
  dsimp only
  have hp (k : ℕ) (hk : k ≤ n) :
      prefixProduct (tupleLift (s := prefixFin D n)) k (fun j : prefixFin D n => F j ω) =
        prefixProduct F k ω := tupleProduct_eq F (prefixFin_mono D hk) ω
  change (b ≤ prefixProduct (tupleLift (s := prefixFin D n)) n _ ∧ _) ↔ (b ≤ prefixProduct F n ω ∧ _)
  rw [hp n le_rfl]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun k hk => ?_⟩
    rw [← hp k hk.le]
    exact h₂ k hk
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁, fun k hk => ?_⟩
    rw [hp k hk.le]
    exact h₂ k hk

-- Stopping at a first-crossing event preserves the contribution in the terminal product.
private theorem firstCrossIntegral (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Fin D → Ω → ℝ≥0∞) (hF : ∀ j, Measurable (F j))
    (hI : iIndepFun F P) (hOne : ∀ j, ∫⁻ ω, F j ω ∂P = 1)
    (b : ℝ≥0∞) {n L : ℕ} (hnL : n ≤ L) :
    (∫⁻ ω, (firstCross F b n).indicator (prefixProduct F L) ω ∂P) =
      ∫⁻ ω, (firstCross F b n).indicator (prefixProduct F n) ω ∂P := by
  let s := prefixFin D n
  let t := prefixFin D L \ s
  let left : Ω → ℝ≥0∞ := (firstCross F b n).indicator (prefixProduct F n)
  let right : Ω → ℝ≥0∞ := fun ω => ∏ j ∈ t, F j ω
  have hl : Measurable left := (productMeasurable F hF _).indicator (firstCrossMeasurable F hF b n)
  have hr : Measurable right := productMeasurable F hF _
  have hright : (∫⁻ ω, right ω ∂P) = 1 := by
    change (∫⁻ ω, ∏ j ∈ t, F j ω ∂P) = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hI hF]
    simp only [hOne, prod_const_one]
  have hin : s ⊆ prefixFin D L := prefixFin_mono D hnL
  have hdis : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro j hj hjt
    exact (mem_sdiff.mp hjt).2 hj
  let gl : (s → ℝ≥0∞) → ℝ≥0∞ :=
    (firstCross (tupleLift (s := s)) b n).indicator (prefixProduct (tupleLift (s := s)) n)
  let gr : (t → ℝ≥0∞) → ℝ≥0∞ := fun v => ∏ j ∈ t, tupleLift (s := t) j v
  have hgl : Measurable gl := (productMeasurable _ tupleLiftMeasurable _).indicator
    (firstCrossMeasurable _ tupleLiftMeasurable b n)
  have hgr : Measurable gr := productMeasurable _ tupleLiftMeasurable _
  have hind := (hI.indepFun_finset s t hdis hF).comp hgl hgr
  have hleftEq : gl ∘ (fun ω (j : s) => F j ω) = left := by
    funext ω
    dsimp only [Function.comp_apply, gl, left]
    have hloc := firstCrossLocal F b n ω
    have hp : prefixProduct (tupleLift (s := s)) n (fun j : s => F j ω) = prefixProduct F n ω :=
      tupleProduct_eq F (Finset.Subset.rfl : prefixFin D n ⊆ s) ω
    by_cases hω : ω ∈ firstCross F b n
    · rw [Set.indicator_of_mem ((hloc).2 hω), Set.indicator_of_mem hω, hp]
    · rw [Set.indicator_of_notMem (fun h => hω ((hloc).1 h)), Set.indicator_of_notMem hω]
  have hrightEq : gr ∘ (fun ω (j : t) => F j ω) = right := by
    funext ω
    exact tupleProduct_eq F (Finset.Subset.rfl : t ⊆ t) ω
  rw [hleftEq, hrightEq] at hind
  have hpoint : (firstCross F b n).indicator (prefixProduct F L) = fun ω => left ω * right ω := by
    funext ω
    have hp : prefixProduct F L ω = prefixProduct F n ω * right ω := by
      unfold prefixProduct
      dsimp [right, t, s]
      rw [mul_comm, Finset.prod_sdiff hin]
    dsimp only [left]
    by_cases hω : ω ∈ firstCross F b n
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hp]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
  rw [hpoint]
  change (∫⁻ ω, (left * right) ω ∂P) = ∫⁻ ω, left ω ∂P
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hl hr hind, hright, mul_one]

-- A finite maximal inequality for products of independent nonnegative factors of mean one.
private theorem productMax (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Fin D → Ω → ℝ≥0∞) (hF : ∀ j, Measurable (F j))
    (hI : iIndepFun F P) (hOne : ∀ j, ∫⁻ ω, F j ω ∂P = 1)
    (b : ℝ≥0∞) (L : ℕ) :
    b * P {ω | ∃ n ≤ L, b ≤ prefixProduct F n ω} ≤ 1 := by
  let E := firstCross F b
  let s := range (L+1)
  have hcover : {ω | ∃ n ≤ L, b ≤ prefixProduct F n ω} ⊆ ⋃ n ∈ s, E n := by
    intro ω hω
    obtain ⟨n, hn, he⟩ := hω
    have h : ∃ k, b ≤ prefixProduct F k ω := ⟨n,he⟩
    have hfind : Nat.find h ≤ n := Nat.find_min' h he
    have hfindL : Nat.find h ≤ L := hfind.trans hn
    have hnE : ω ∈ E (Nat.find h) := by
      refine ⟨Nat.find_spec h, fun k hk => ?_⟩
      exact lt_of_not_ge (Nat.find_min h hk)
    exact mem_iUnion.mpr ⟨Nat.find h, mem_iUnion.mpr ⟨mem_range.mpr (by omega), hnE⟩⟩
  have hcharge (n : ℕ) (hn : n ∈ s) :
      b * P (E n) ≤ ∫⁻ ω, (E n).indicator (prefixProduct F L) ω ∂P := by
    have hnL : n ≤ L := by simpa [s, Nat.lt_succ_iff] using hn
    rw [firstCrossIntegral P F hF hI hOne b hnL]
    calc
      _ = ∫⁻ ω, (E n).indicator (fun _ => b) ω ∂P := by
        rw [lintegral_indicator (firstCrossMeasurable F hF b n), lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ E n
        · have hω' : ω ∈ firstCross F b n := hω
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω']
          exact hω.1
        · have hω' : ω ∉ firstCross F b n := hω
          rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
  have hdis (ω : Ω) {j k : ℕ} (hj : ω ∈ E j) (hk : ω ∈ E k) : j = k := by
    rcases lt_trichotomy j k with h | h | h
    · exact False.elim (not_lt_of_ge hj.1 (hk.2 j h))
    · exact h
    · exact False.elim (not_lt_of_ge hk.1 (hj.2 k h))
  have hpoint (ω : Ω) : ∑ n ∈ s, (E n).indicator (prefixProduct F L) ω ≤ prefixProduct F L ω := by
    by_cases hex : ∃ n ∈ s, ω ∈ E n
    · obtain ⟨n, hn, hω⟩ := hex
      rw [Finset.sum_eq_single_of_mem n hn]
      · simp [Set.indicator_of_mem hω]
      · intro k hk hkn
        apply Set.indicator_of_notMem
        intro hkω
        exact hkn (hdis ω hkω hω)
    · have hnone (n : ℕ) (hn : n ∈ s) : ω ∉ E n := fun hω => hex ⟨n,hn,hω⟩
      rw [Finset.sum_eq_zero (fun n hn => Set.indicator_of_notMem (hnone n hn) _)]
      exact zero_le _
  calc
    _ ≤ b * ∑ n ∈ s, P (E n) := by
      exact mul_le_mul_left' ((measure_mono hcover).trans (measure_biUnion_finset_le s E)) b
    _ = ∑ n ∈ s, b * P (E n) := Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ s, ∫⁻ ω, (E n).indicator (prefixProduct F L) ω ∂P :=
      Finset.sum_le_sum hcharge
    _ = ∫⁻ ω, ∑ n ∈ s, (E n).indicator (prefixProduct F L) ω ∂P := by
      symm
      exact lintegral_finset_sum _ (fun n _ => (productMeasurable F hF _).indicator
        (firstCrossMeasurable F hF b n))
    _ ≤ ∫⁻ ω, prefixProduct F L ω ∂P := lintegral_mono hpoint
    _ = 1 := by
      unfold prefixProduct
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hI hF]
      simp only [hOne, prod_const_one]

end MaximalProduct

-- Each normalized Gaussian exponential increment has nonnegative mean one.
private theorem checkedNormalizedMoment (mu : Fin K → ℝ) (T : ℕ) (i : Fin K)
    (j : Fin T) (θ : ℝ) :
    (∫⁻ r : RewardTape K T, ENNReal.ofReal (Real.exp (-θ * (r i j - mu i) - θ^2/2))
      ∂rewardLaw mu T) = 1 := by
  have h := checkedCoordinateExpMoment mu T i j (-θ)
  have hint : Integrable (fun r : RewardTape K T =>
      Real.exp (-θ * (r i j - mu i) - θ^2/2)) (rewardLaw mu T) := by
    simp_rw [Real.exp_sub]
    exact h.1.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Real.exp_nonneg _)]
  simp_rw [Real.exp_sub]
  rw [integral_div, h.2, neg_sq, div_self (Real.exp_ne_zero _), ENNReal.ofReal_one]

-- The event of crossing a negative-prefix threshold in the finite block is measurable.
theorem checkedGaussianMaxEventMeasurable (mu : Fin K → ℝ) (T : ℕ) (i : Fin K)
    (N : ℕ) (u : ℝ) :
    MeasurableSet {r : RewardTape K T |
      ∃ n ∈ Finset.Icc 1 (min N T), u ≤ -centeredSum mu r i n} := by
  have hset : {r : RewardTape K T | ∃ n ∈ Finset.Icc 1 (min N T),
      u ≤ -centeredSum mu r i n} =
      ⋃ n : ℕ, ⋃ (_ : n ∈ Finset.Icc 1 (min N T)),
        {r : RewardTape K T | u ≤ -centeredSum mu r i n} := by
    ext r
    simp
  rw [hset]
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (checkedCenteredMeasurable mu T i n).neg)

-- Sharp Gaussian one-sided maximal bound on all in-range sample prefixes.
-- The denominator uses the supplied block endpoint N, even if the finite tape is shorter.
theorem checkedGaussianMax (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) (N : ℕ)
    (hN : 0 < N) (u : ℝ) (hu : 0 ≤ u) :
    (rewardLaw mu T).real {r | ∃ n ∈ Finset.Icc 1 (min N T), u ≤ -centeredSum mu r i n} ≤
      Real.exp (-(u^2/(2*(N:ℝ)))) := by
  let θ := u / (N : ℝ)
  let L := min N T
  let b := Real.exp (u^2/(2*(N:ℝ)))
  let F := fun (j : Fin T) (r : RewardTape K T) =>
    ENNReal.ofReal (Real.exp (-θ * (r i j - mu i) - θ^2/2))
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hb : 0 < b := Real.exp_pos _
  have hF : ∀ j, Measurable (F j) := by
    intro j
    exact (((checkedCenteredCoordinateMeasurable mu T i j).const_mul (-θ)).sub
      measurable_const).exp.ennreal_ofReal
  have hI : iIndepFun F (rewardLaw mu T) := by
    exact (checkedCenteredIndep mu T i).comp
      (fun _ x => ENNReal.ofReal (Real.exp (-θ*x - θ^2/2)))
      (fun _ => by fun_prop)
  have hOne : ∀ j, ∫⁻ r : RewardTape K T, F j r ∂rewardLaw mu T = 1 :=
    fun j => checkedNormalizedMoment mu T i j θ
  have hprod (n : ℕ) (hn : n ≤ T) (r : RewardTape K T) :
      prefixProduct F n r = ENNReal.ofReal (Real.exp (-θ * centeredSum mu r i n - (n:ℝ)*θ^2/2)) := by
    unfold prefixProduct
    dsimp only [F]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
    congr 2
    rw [sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, prefixFin_card hn,
      ← sum_prefixFin mu T i r n hn]
    ring
  let E := {r : RewardTape K T | ∃ n ∈ Finset.Icc 1 L, u ≤ -centeredSum mu r i n}
  let G := {r : RewardTape K T | ∃ n ≤ L, ENNReal.ofReal b ≤ prefixProduct F n r}
  have hsub : E ⊆ G := by
    intro r hr
    obtain ⟨n, hn, hcross⟩ := hr
    have hnL := (Finset.mem_Icc.mp hn).2
    have hnN : n ≤ N := hnL.trans (min_le_left _ _)
    have hnT : n ≤ T := hnL.trans (min_le_right _ _)
    refine ⟨n, hnL, ?_⟩
    rw [hprod n hnT r]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hcross hθ
    have hnsq : (n:ℝ)*θ^2/2 ≤ (N:ℝ)*θ^2/2 := by
      gcongr
    have hid : θ*u - (N:ℝ)*θ^2/2 = u^2/(2*(N:ℝ)) := by
      dsimp [θ]
      field_simp
      ring
    linarith
  have hmax : ENNReal.ofReal b * rewardLaw mu T G ≤ 1 :=
    productMax (rewardLaw mu T) F hF hI hOne (ENNReal.ofReal b) L
  have hbound : ENNReal.ofReal b * rewardLaw mu T E ≤ 1 :=
    (mul_le_mul_left' (measure_mono hsub) (ENNReal.ofReal b)).trans hmax
  have hreal := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_one] at hreal
  change (rewardLaw mu T).real E ≤ _
  calc
    _ ≤ 1 / b := by
      rw [le_div_iff₀ hb, mul_comm]
      exact hreal
    _ = _ := by dsimp [b]; rw [Real.exp_neg, one_div]

end FrontierRL.MOTS321.Gaussian

namespace FrontierRL.MOTS321.Charge

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {K T : ℕ}

noncomputable def roundAction (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (c : Fin K → ℕ) (z : Fin K → ℝ) : Fin K :=
  Policy.select hK rank (fun i => score r i (c i) (z i))

noncomputable def roundLow (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (c : Fin K → ℕ) (b : Fin K) (q : ℝ) : Set (Fin K → ℝ) :=
  {z | roundAction hK rank r c z ≠ b ∧
    score r (roundAction hK rank r c z) (c (roundAction hK rank r c z))
      (z (roundAction hK rank r c z)) ≤ q}

def roundWin (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (c : Fin K → ℕ) (b : Fin K) : Set (Fin K → ℝ) :=
  {z | roundAction hK rank r c z = b}

theorem roundActionMeasurable (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (c : Fin K → ℕ) : Measurable (roundAction hK rank r c) := by
  unfold roundAction
  exact Policy.measurable_select hK rank _ (fun i => Policy.measurable_score (fun _ => r)
    (fun z : Fin K → ℝ => z i) measurable_const (measurable_pi_apply i) i (c i))

theorem roundLowMeasurable (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (c : Fin K → ℕ) (b : Fin K) (q : ℝ) :
    MeasurableSet (roundLow hK rank r c b q) := by
  unfold roundLow
  have hselect := roundActionMeasurable hK rank r c
  have hscore := Policy.measurable_at_index (fun i (z : Fin K → ℝ) => score r i (c i) (z i))
    (fun i => Policy.measurable_score (fun _ => r) (fun z : Fin K → ℝ => z i)
      measurable_const (measurable_pi_apply i) i (c i)) _ hselect
  exact (hselect (measurableSet_singleton b)).compl.inter (measurableSet_le hscore measurable_const)

theorem roundWinMeasurable (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (c : Fin K → ℕ) (b : Fin K) :
    MeasurableSet (roundWin hK rank r c b) :=
  (roundActionMeasurable hK rank r c) (measurableSet_singleton b)

theorem rectangleReal (S : Fin K → Set ℝ) :
    (roundLaw K).real (Set.univ.pi S) = ∏ i, (gaussianReal 0 1).real (S i) := by
  unfold roundLaw Measure.real
  rw [Measure.pi_pi, ENNReal.toReal_prod]

theorem highScoreSet (r : RewardTape K T) (b : Fin K) (n : ℕ) (q : ℝ)
    (hn : 0 < n) (hcap : q < cap r b n) :
    {z : ℝ | q < score r b n z} =
      {z : ℝ | -((empirical r b n - q) * Real.sqrt (n : ℝ)) < z} := by
  ext z
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  simp only [Set.mem_setOf_eq, score, lt_min_iff, hcap, and_true]
  constructor
  · intro h
    have h' : q - empirical r b n < z / Real.sqrt (n : ℝ) := by linarith
    have h'' := (lt_div_iff₀ hroot).mp h'
    linarith
  · intro h
    have h' : (q - empirical r b n) * Real.sqrt (n : ℝ) < z := by linarith
    have h'' := (lt_div_iff₀ hroot).mpr h'
    linarith

theorem checkedRoundComparisonWithCdf (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (c : Fin K → ℕ) (b : Fin K) (q : ℝ)
    (hn : 0 < c b) (hcap : q < cap r b (c b))
    (hphi : ∀ x, 0 < Phi x) (hw : ∀ x, 0 ≤ w x)
    (hsurvival : ∀ x, (gaussianReal 0 1).real {z : ℝ | -x < z} = Phi x) :
    (roundLaw K).real (roundLow hK rank r c b q) ≤
      w ((empirical r b (c b)-q) * Real.sqrt (c b : ℝ)) *
        (roundLaw K).real (roundWin hK rank r c b) := by
  classical
  let A : Fin K → Set ℝ := fun i => {z | score r i (c i) z ≤ q}
  let D : Set ℝ := {z | q < score r b (c b) z}
  let B : Fin K → Set ℝ := fun i => if i = b then D else A i
  let x : ℝ := (empirical r b (c b)-q) * Real.sqrt (c b : ℝ)
  let P := gaussianReal 0 1
  let rest : ℝ := ∏ i ∈ Finset.univ.erase b, P.real (A i)
  have hA : MeasurableSet (A b) := measurableSet_le
    (Policy.measurable_score (fun _ : ℝ => r) id measurable_const measurable_id b (c b)) measurable_const
  have hD : P.real D = Phi x := by
    dsimp [P,D,x]
    rw [highScoreSet r b (c b) q hn hcap, hsurvival]
  have hc : D = (A b)ᶜ := by ext z; simp [D,A,not_le]
  have hAb : P.real (A b) = 1 - Phi x := by
    rw [hc, measureReal_compl hA, measureReal_univ_eq_one] at hD
    linarith
  have hprodA : (roundLaw K).real (Set.univ.pi A) = rest * (1-Phi x) := by
    rw [rectangleReal, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b), hAb]
  have hprodB : (roundLaw K).real (Set.univ.pi B) = rest * Phi x := by
    rw [rectangleReal, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
    have heq : P.real (B b) = Phi x := by simpa [B] using hD
    rw [heq]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [B,P,Finset.ne_of_mem_erase hi]
  have hLow : roundLow hK rank r c b q ⊆ Set.univ.pi A := by
    intro z hz
    intro i _
    exact (Policy.select_max hK rank (fun j => score r j (c j) (z j)) i).trans hz.2
  have hWin : Set.univ.pi B ⊆ roundWin hK rank r c b := by
    intro z hz
    apply Policy.select_of_strict hK rank _ b
    intro j hj
    have hb : q < score r b (c b) (z b) := by simpa [B,D] using hz b (Set.mem_univ b)
    have hbj : score r j (c j) (z j) ≤ q := by simpa [B,A,hj] using hz j (Set.mem_univ j)
    exact lt_of_le_of_lt hbj hb
  have hmul : 1 - Phi x = w x * Phi x := by unfold w; field_simp [(hphi x).ne']
  calc
    _ ≤ (roundLaw K).real (Set.univ.pi A) := measureReal_mono hLow
    _ = rest * (1-Phi x) := hprodA
    _ = w x * (rest * Phi x) := by rw [hmul]; ring
    _ = w x * (roundLaw K).real (Set.univ.pi B) := by rw [hprodB]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hWin) (hw x)

theorem checkedRoundComparison (hK : 0 < K) (rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (c : Fin K → ℕ) (b : Fin K) (q : ℝ)
    (hn : 0 < c b) (hcap : q < cap r b (c b)) :
    (roundLaw K).real (roundLow hK rank r c b q) ≤
      w ((empirical r b (c b)-q) * Real.sqrt (c b : ℝ)) *
        (roundLaw K).real (roundWin hK rank r c b) :=
  checkedRoundComparisonWithCdf hK rank r c b q hn hcap Cdf.phi_pos Cdf.w_nonneg Cdf.survival

end FrontierRL.MOTS321.Charge

namespace FrontierRL.MOTS321.Charge

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {K T : ℕ}

abbrev CountState (K T : ℕ) := Fin K → Fin (T+1)

noncomputable def clockState (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : Fin T) (z : ScoreTape K T) : CountState K T :=
  fun i => ⟨Policy.counts hK init rank r z t i, Nat.lt_succ_of_le
    ((Policy.counts_le_clock hK init rank r z t i).trans t.isLt.le)⟩

theorem stateMeasurable (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : Fin T) : Measurable (clockState hK init rank r t) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_to_countable'
  intro j
  have hc := Policy.measurable_counts hK init rank (fun _ : ScoreTape K T => r) id
    measurable_const measurable_id (t : ℕ) i
  convert hc (measurableSet_singleton (j : ℕ)) using 1
  ext z
  exact Fin.ext_iff

theorem stateIndependentRow (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : Fin T) :
    IndepFun (clockState hK init rank r t) (fun z : ScoreTape K T => z t) (scoreLaw K T) := by
  classical
  let A : Finset (Fin T) := Finset.univ.erase t
  let B : Finset (Fin T) := {t}
  let restore : (A → Fin K → ℝ) → ScoreTape K T :=
    fun v i => if h : i ∈ A then v ⟨i,h⟩ else 0
  have hrestore : Measurable restore := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ A
    · simpa [restore,h] using (measurable_pi_apply (⟨i,h⟩ : A))
    · simp [restore,h]
  have hInd : iIndepFun (fun (i : Fin T) (z : ScoreTape K T) => z i) (scoreLaw K T) := by
    unfold scoreLaw
    exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hAB : Disjoint A B := by simp [A,B]
  have hind := hInd.indepFun_finset A B hAB (fun i => measurable_pi_apply i)
  have hright : t ∈ B := by simp [B]
  have hcomp := hind.comp ((stateMeasurable hK init rank r t).comp hrestore)
    (measurable_pi_apply (⟨t,hright⟩ : B))
  have hstate : clockState hK init rank r t =
      (fun z : ScoreTape K T => clockState hK init rank r t (restore (fun i : A => z i))) := by
    funext z i
    apply Fin.ext
    change Policy.counts hK init rank r z t i = Policy.counts hK init rank r
      (restore (fun j : A => z j)) t i
    refine congrFun (Policy.counts_score_prefix hK init rank r z _ t ?_) i
    intro u hu j
    have hut : u < T := lt_trans hu t.isLt
    have hne : (⟨u,hut⟩ : Fin T) ≠ t := by
      intro h
      exact (Nat.ne_of_lt hu) (congrArg Fin.val h)
    have hAmem : (⟨u,hut⟩ : Fin T) ∈ A := by simp [A,hne]
    simp [scoreAt,hut,restore,hAmem]
  rw [hstate]
  exact hcomp

theorem rowLaw (t : Fin T) (S : Set (Fin K → ℝ)) (hS : MeasurableSet S) :
    (scoreLaw K T).real ((fun z : ScoreTape K T => z t) ⁻¹' S) = (roundLaw K).real S := by
  have hmp : MeasurePreserving (fun z : ScoreTape K T => z t) (scoreLaw K T) (roundLaw K) := by
    unfold scoreLaw roundLaw
    exact measurePreserving_eval _ t
  rw [← map_measureReal_apply hmp.measurable hS, hmp.map_eq]

theorem cellFactor (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : Fin T) (s : CountState K T)
    (E : Set (Fin K → ℝ)) (hE : MeasurableSet E) :
    (scoreLaw K T).real {z | clockState hK init rank r t z = s ∧ z t ∈ E} =
      (scoreLaw K T).real {z | clockState hK init rank r t z = s} * (roundLaw K).real E := by
  have h := (stateIndependentRow hK init rank r t).measure_inter_preimage_eq_mul
    {s} E (measurableSet_singleton s) hE
  change (scoreLaw K T) {z | clockState hK init rank r t z = s ∧ z t ∈ E} =
    (scoreLaw K T) {z | clockState hK init rank r t z = s} *
      (scoreLaw K T) ((fun z : ScoreTape K T => z t) ⁻¹' E) at h
  unfold Measure.real
  rw [h, ENNReal.toReal_mul]
  congr 1
  exact rowLaw t E hE

end FrontierRL.MOTS321.Charge
namespace FrontierRL.MOTS321.Charge

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {K T : ℕ}

theorem statePartitionIntegral {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [Fintype D] [MeasurableSingletonClass D] (P : Measure Ω) [IsProbabilityMeasure P]
    (state : Ω → D) (hs : Measurable state) (E : Set Ω) (hE : MeasurableSet E)
    (f : D → ℝ) :
    ∫ z, E.indicator (fun z => f (state z)) z ∂P =
      ∑ d, f d * P.real {z | state z = d ∧ z ∈ E} := by
  classical
  let B : D → Set Ω := fun d => {z | state z = d ∧ z ∈ E}
  have hB (d : D) : MeasurableSet (B d) := (hs (measurableSet_singleton d)).inter hE
  have hpoint : (fun z => E.indicator (fun z => f (state z)) z) =
      fun z => ∑ d, (B d).indicator (fun _ => f d) z := by
    funext z
    by_cases h : z ∈ E
    · simp [B,Set.indicator_apply,h,eq_comm]
    · simp [B,h]
  rw [hpoint, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [integral_indicator (hB d), setIntegral_const, smul_eq_mul, mul_comm]
  · intro d _
    exact (integrable_const _).indicator (hB d)

theorem statePartitionIntegrable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [Fintype D] [MeasurableSingletonClass D] (P : Measure Ω) [IsProbabilityMeasure P]
    (state : Ω → D) (hs : Measurable state) (E : Set Ω) (hE : MeasurableSet E)
    (f : D → ℝ) : Integrable (fun z => E.indicator (fun z => f (state z)) z) P := by
  classical
  let B : D → Set Ω := fun d => {z | state z = d ∧ z ∈ E}
  have hpoint : (fun z => E.indicator (fun z => f (state z)) z) =
      fun z => ∑ d, (B d).indicator (fun _ => f d) z := by
    funext z
    by_cases h : z ∈ E
    · simp [B,Set.indicator_apply,h,eq_comm]
    · simp [B,h]
  rw [hpoint]
  exact integrable_finset_sum _ (fun d _ => (integrable_const _).indicator
    ((hs (measurableSet_singleton d)).inter hE))

def actualLow (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : ℕ) (b : Fin K) (q : ℝ) : Set (ScoreTape K T) :=
  {z | Policy.action hK init rank r z t ≠ b ∧ Policy.selectedScore hK init rank r z t ≤ q}

def actualWin (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : ℕ) (b : Fin K) : Set (ScoreTape K T) :=
  {z | Policy.action hK init rank r z t = b}

theorem actualLowMeasurable (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : ℕ) (b : Fin K) (q : ℝ) :
    MeasurableSet (actualLow hK init rank r t b q) := by
  have ha := Policy.measurable_action hK init rank (fun _ : ScoreTape K T => r) id
    measurable_const measurable_id t
  have hv := Policy.measurable_selectedScore hK init rank (fun _ : ScoreTape K T => r) id
    measurable_const measurable_id t
  exact (ha (measurableSet_singleton b)).compl.inter (measurableSet_le hv measurable_const)

theorem actualWinMeasurable (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : ℕ) (b : Fin K) :
    MeasurableSet (actualWin hK init rank r t b) :=
  (Policy.measurable_action hK init rank (fun _ : ScoreTape K T => r) id
    measurable_const measurable_id t) (measurableSet_singleton b)

theorem actualRound (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : Fin T) (ht : K ≤ (t : ℕ)) (z : ScoreTape K T)
    (s : CountState K T) (hs : clockState hK init rank r t z = s) :
    Policy.action hK init rank r z t = roundAction hK rank r (fun i => s i) (z t) := by
  rw [Policy.action_adaptive hK init rank r z ht]
  unfold roundAction
  congr 1
  funext i
  have hci := congrArg (fun f : CountState K T => (f i : ℕ)) hs
  change Policy.counts hK init rank r z t i = (s i : ℕ) at hci
  simp [hci,scoreAt,t.isLt]

theorem actualLowOnCell (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : Fin T) (ht : K ≤ (t : ℕ)) (s : CountState K T)
    (b : Fin K) (q : ℝ) :
    {z | clockState hK init rank r t z = s ∧ z ∈ actualLow hK init rank r t b q} =
      {z | clockState hK init rank r t z = s ∧ z t ∈ roundLow hK rank r (fun i => s i) b q} := by
  ext z
  simp only [Set.mem_setOf_eq]
  by_cases hs : clockState hK init rank r t z = s
  · simp only [hs,true_and,actualLow,roundLow,Set.mem_setOf_eq]
    have ha := actualRound hK init rank r t ht z s hs
    have hci (i : Fin K) := congrArg (fun f : CountState K T => (f i : ℕ)) hs
    change ∀ i, Policy.counts hK init rank r z t i = (s i : ℕ) at hci
    unfold Policy.selectedScore
    simp [ha,hci,scoreAt,t.isLt]
  · simp [hs]

theorem actualWinOnCell (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (t : Fin T) (ht : K ≤ (t : ℕ)) (s : CountState K T)
    (b : Fin K) :
    {z | clockState hK init rank r t z = s ∧ z ∈ actualWin hK init rank r t b} =
      {z | clockState hK init rank r t z = s ∧ z t ∈ roundWin hK rank r (fun i => s i) b} := by
  ext z
  simp only [Set.mem_setOf_eq]
  by_cases hs : clockState hK init rank r t z = s
  · simp [hs,actualWin,roundWin,actualRound hK init rank r t ht z s hs]
  · simp [hs]

theorem checkedPastComparison (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (hgood : goodCap mu b δ r)
    (t : Fin T) (ht : K ≤ (t : ℕ)) :
    (∫ z, (actualLow hK init rank r t b (mu b-δ)).indicator (fun _ => (1 : ℝ)) z ∂scoreLaw K T) ≤
      ∫ z, (actualWin hK init rank r t b).indicator
        (fun z => w (tilt mu b δ r (Policy.counts hK init rank r z t b))) z ∂scoreLaw K T := by
  classical
  let st := clockState hK init rank r t
  let L := actualLow hK init rank r t b (mu b-δ)
  let W := actualWin hK init rank r t b
  let f : CountState K T → ℝ := fun s => w (tilt mu b δ r (s b))
  have hL := statePartitionIntegral (scoreLaw K T) st (stateMeasurable hK init rank r t)
    L (actualLowMeasurable hK init rank r t b (mu b-δ)) (fun _ => 1)
  have hW := statePartitionIntegral (scoreLaw K T) st (stateMeasurable hK init rank r t)
    W (actualWinMeasurable hK init rank r t b) f
  change (∫ z, L.indicator (fun _ => (1 : ℝ)) z ∂scoreLaw K T) ≤
    ∫ z, W.indicator (fun z => f (st z)) z ∂scoreLaw K T
  rw [hL,hW]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : ∃ z, st z = s
  · obtain ⟨z,hz⟩ := hs
    have hc := congrArg (fun f : CountState K T => (f b : ℕ)) hz
    change Policy.counts hK init rank r z t b = (s b : ℕ) at hc
    have hpos : 0 < (s b : ℕ) := hc ▸ Policy.counts_pos hK init rank r z ht b
    have hmem : (s b : ℕ) ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr
      ⟨by omega, Nat.le_of_lt_succ (s b).isLt⟩
    have hstep := checkedRoundComparison hK rank r (fun i => s i) b (mu b-δ) hpos
      (hgood (s b) hmem)
    change (1 : ℝ) * (scoreLaw K T).real {z | st z = s ∧ z ∈ L} ≤
      f s * (scoreLaw K T).real {z | st z = s ∧ z ∈ W}
    dsimp only [st,L,W]
    rw [actualLowOnCell hK init rank r t ht, actualWinOnCell hK init rank r t ht,
      cellFactor hK init rank r t s _ (roundLowMeasurable hK rank r (fun i => s i) b (mu b-δ)),
      cellFactor hK init rank r t s _ (roundWinMeasurable hK rank r (fun i => s i) b), one_mul]
    calc
      _ ≤ (scoreLaw K T).real {z | clockState hK init rank r t z = s} *
          (f s * (roundLaw K).real (roundWin hK rank r (fun i => s i) b)) :=
        mul_le_mul_of_nonneg_left hstep measureReal_nonneg
      _ = _ := by ring
  · have hzero (E : Set (ScoreTape K T)) : {z | st z = s ∧ z ∈ E} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      exact fun h => hs ⟨z,h.1⟩
    rw [hzero L,hzero W,measureReal_empty,mul_zero,mul_zero]

end FrontierRL.MOTS321.Charge
namespace FrontierRL.MOTS321.Charge

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {K T : ℕ}

noncomputable def lowIndicator (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (t : ℕ)
    (z : ScoreTape K T) : ℝ :=
  (actualLow hK init rank r t b (mu b-δ)).indicator (fun _ => 1) z

noncomputable def winCharge (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (t : ℕ)
    (z : ScoreTape K T) : ℝ :=
  (actualWin hK init rank r t b).indicator
    (fun z => w (tilt mu b δ r (Policy.counts hK init rank r z t b))) z

theorem lowIndicatorIntegrable (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (t : ℕ) :
    Integrable (lowIndicator hK init rank mu b δ r t) (scoreLaw K T) :=
  (integrable_const _).indicator (actualLowMeasurable hK init rank r t b (mu b-δ))

theorem winChargeIntegrable (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (t : ℕ) (ht : t < T) :
    Integrable (winCharge hK init rank mu b δ r t) (scoreLaw K T) := by
  let t' : Fin T := ⟨t,ht⟩
  exact statePartitionIntegrable (scoreLaw K T) (clockState hK init rank r t')
    (stateMeasurable hK init rank r t') (actualWin hK init rank r t b)
    (actualWinMeasurable hK init rank r t b) (fun s => w (tilt mu b δ r (s b)))

theorem totalCharge_nonneg (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) :
    0 ≤ totalCharge mu b δ r := Finset.sum_nonneg (fun _ _ => Cdf.w_nonneg _)

theorem winCharge_sum_le (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (z : ScoreTape K T) :
    ∑ t ∈ Finset.Ico K T, winCharge hK init rank mu b δ r t z ≤ totalCharge mu b δ r := by
  classical
  let s := (Finset.Ico K T).filter (fun t => Policy.action hK init rank r z t = b)
  let n : ℕ → ℕ := fun t => Policy.counts hK init rank r z t b
  let v : ℕ → ℝ := fun j => w (tilt mu b δ r j)
  have hset : s.image n ⊆ Finset.Icc 1 T := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have ht' := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_Icc.mpr ⟨Policy.counts_initial_le hK init rank r z ht'.1 b,
      (Policy.counts_le_clock hK init rank r z t b).trans ht'.2.le⟩
  have hinj : Set.InjOn n (↑s : Set ℕ) := by
    apply (Policy.counts_selected_injective hK init rank r z b).mono
    intro t ht
    exact (Finset.mem_filter.mp ht).2
  calc
    _ = ∑ t ∈ s, v (n t) := by
      simp only [s,Finset.sum_filter,winCharge,actualWin,Set.indicator_apply,Set.mem_setOf_eq,n,v]
    _ = ∑ j ∈ s.image n, v j := (Finset.sum_image hinj).symm
    _ ≤ totalCharge mu b δ r := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hset (fun j _ _ => Cdf.w_nonneg _)

theorem lowIndicator_eq_count (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (z : ScoreTape K T) :
    (Policy.lowCount hK init rank mu b δ r z : ℝ) =
      ∑ t ∈ Finset.Ico K T, lowIndicator hK init rank mu b δ r t z := by
  classical
  rw [Policy.lowCount_eq_sum]
  push_cast
  simp [lowIndicator,actualLow,Set.indicator_apply]

theorem fixedTapeTrivial (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) :
    (∫ z, (Policy.lowCount hK init rank mu b δ r z : ℝ) ∂scoreLaw K T) ≤ (T : ℝ) := by
  have hL := Policy.integrable_lowCount hK init rank mu b δ (fun _ : ScoreTape K T => r) id
    measurable_const measurable_id (scoreLaw K T)
  calc
    _ ≤ ∫ _ : ScoreTape K T, (T : ℝ) ∂scoreLaw K T :=
      integral_mono hL (integrable_const _) (fun z => by
        change (Policy.lowCount hK init rank mu b δ r z : ℝ) ≤ (T : ℝ)
        exact_mod_cast (Policy.lowCount_le_clock hK init rank r z mu b δ))
    _ = T := by simp

theorem checkedFixedTapeCharge (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (r : RewardTape K T) (hgood : goodCap mu b δ r) :
    (∫ z, (Policy.lowCount hK init rank mu b δ r z : ℝ) ∂scoreLaw K T) ≤
      min (T : ℝ) (totalCharge mu b δ r) := by
  apply le_min (fixedTapeTrivial hK init rank mu b δ r)
  have hl (t : ℕ) : Integrable (lowIndicator hK init rank mu b δ r t) (scoreLaw K T) :=
    lowIndicatorIntegrable hK init rank mu b δ r t
  have hw (t : ℕ) (ht : t ∈ Finset.Ico K T) :
      Integrable (winCharge hK init rank mu b δ r t) (scoreLaw K T) :=
    winChargeIntegrable hK init rank mu b δ r t (Finset.mem_Ico.mp ht).2
  calc
    _ = ∑ t ∈ Finset.Ico K T, ∫ z, lowIndicator hK init rank mu b δ r t z ∂scoreLaw K T := by
      simp_rw [lowIndicator_eq_count]
      exact integral_finset_sum _ (fun t _ => hl t)
    _ ≤ ∑ t ∈ Finset.Ico K T, ∫ z, winCharge hK init rank mu b δ r t z ∂scoreLaw K T := by
      apply Finset.sum_le_sum
      intro t ht
      exact checkedPastComparison hK init rank mu b δ r hgood
        ⟨t,(Finset.mem_Ico.mp ht).2⟩ (Finset.mem_Ico.mp ht).1
    _ = ∫ z, ∑ t ∈ Finset.Ico K T, winCharge hK init rank mu b δ r t z ∂scoreLaw K T :=
      (integral_finset_sum _ hw).symm
    _ ≤ ∫ _ : ScoreTape K T, totalCharge mu b δ r ∂scoreLaw K T :=
      integral_mono (integrable_finset_sum _ hw) (integrable_const _)
        (winCharge_sum_le hK init rank mu b δ r)
    _ = totalCharge mu b δ r := by simp

theorem goodCapMeasurable (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) :
    MeasurableSet {r : RewardTape K T | goodCap mu b δ r} := by
  rw [show {r : RewardTape K T | goodCap mu b δ r} =
      ⋂ n ∈ Finset.Icc 1 T, {r | mu b-δ < cap r b n} by ext r; simp [goodCap]]
  exact Finset.measurableSet_biInter _ (fun n _ => measurableSet_lt measurable_const (Policy.measurable_cap b n))

theorem totalChargeMeasurable (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) :
    Measurable (fun r : RewardTape K T => totalCharge mu b δ r) := by
  unfold totalCharge
  refine Finset.measurable_sum _ (fun n _ => Cdf.measurable_w.comp ?_)
  unfold tilt
  exact ((Policy.measurable_empirical b n).sub measurable_const).mul measurable_const

theorem chargeTruncationIntegrable (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) :
    Integrable (fun r : RewardTape K T => min (T : ℝ) (totalCharge mu b δ r)) (rewardLaw mu T) := by
  apply (integrable_const (μ := rewardLaw mu T) (T : ℝ)).mono'
  · exact (measurable_const.min (totalChargeMeasurable mu b δ)).aestronglyMeasurable
  · apply ae_of_all
    intro r
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (Nat.cast_nonneg _) (totalCharge_nonneg mu b δ r))]
    exact min_le_left _ _

theorem checkedCharge (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (T : ℕ) :
    (∫ ω : RewardTape K T × ScoreTape K T,
      (Policy.lowCount hK init rank mu b δ ω.1 ω.2 : ℝ) ∂experimentLaw mu T) ≤
        (T : ℝ) * (rewardLaw mu T).real {r | ¬goodCap mu b δ r} +
          ∫ r, min (T : ℝ) (totalCharge mu b δ r) ∂rewardLaw mu T := by
  classical
  let F := fun ω : RewardTape K T × ScoreTape K T =>
    (Policy.lowCount hK init rank mu b δ ω.1 ω.2 : ℝ)
  let G : Set (RewardTape K T) := {r | ¬goodCap mu b δ r}
  let U := fun r : RewardTape K T => min (T : ℝ) (totalCharge mu b δ r)
  have hF : Integrable F ((rewardLaw mu T).prod (scoreLaw K T)) :=
    Policy.integrable_lowCount hK init rank mu b δ Prod.fst Prod.snd
      measurable_fst measurable_snd (experimentLaw mu T)
  have hG : MeasurableSet G := (goodCapMeasurable mu b δ).compl
  have hGi : Integrable (G.indicator fun _ => (T : ℝ)) (rewardLaw mu T) :=
    (integrable_const _).indicator hG
  have hU : Integrable U (rewardLaw mu T) := chargeTruncationIntegrable mu b δ
  have hbound (r : RewardTape K T) :
      (∫ z, F (r,z) ∂scoreLaw K T) ≤ G.indicator (fun _ => (T : ℝ)) r + U r := by
    by_cases hg : goodCap mu b δ r
    · have hnot : r ∉ G := by simpa [G] using hg
      rw [indicator_of_notMem hnot,zero_add]
      exact checkedFixedTapeCharge hK init rank mu b δ r hg
    · have hmem : r ∈ G := hg
      rw [indicator_of_mem hmem]
      exact (fixedTapeTrivial hK init rank mu b δ r).trans
        (le_add_of_nonneg_right (le_min (Nat.cast_nonneg _) (totalCharge_nonneg mu b δ r)))
  change (∫ ω, F ω ∂(rewardLaw mu T).prod (scoreLaw K T)) ≤
    (T : ℝ) * (rewardLaw mu T).real G + ∫ r, U r ∂rewardLaw mu T
  rw [integral_prod F hF]
  calc
    _ ≤ ∫ r, G.indicator (fun _ => (T : ℝ)) r + U r ∂rewardLaw mu T :=
      integral_mono hF.integral_prod_left (hGi.add hU) hbound
    _ = _ := by
      rw [integral_add hGi hU, integral_indicator hG, setIntegral_const, smul_eq_mul,mul_comm ((rewardLaw mu T).real G)]

end FrontierRL.MOTS321.Charge
namespace FrontierRL.MOTS321.Cap

open scoped BigOperators

-- Every fixed positive real power is dominated by an exponential with positive
-- uniform slack in the exponent.
private theorem powerExpEnvelope {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ u : ℝ, 0 ≤ u → u^p ≤ A * Real.exp (u/2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt p
  have hNpos : 0 < (N : ℝ) := hp.trans hN
  let a : ℝ := 2*(N:ℝ)
  let A : ℝ := 1+a^N
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by positivity
  refine ⟨A, hA, fun u hu => ?_⟩
  have hE : 1 ≤ Real.exp (u/2) := Real.one_le_exp (by positivity)
  by_cases hsmall : u ≤ 1
  · have hpow := Real.rpow_le_one hu hsmall hp.le
    have hA₁ : 1 ≤ A := by dsimp [A]; linarith [pow_nonneg ha.le N]
    exact hpow.trans (by simpa only [one_mul] using mul_le_mul hA₁ hE zero_le_one hA.le)
  · have hpow : u^p ≤ u^N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall) hN.le
    have hfrac : 0 ≤ u/a := div_nonneg hu ha.le
    have hbase : u/a ≤ Real.exp (u/a) := by linarith [Real.add_one_le_exp (u/a)]
    have hr : (u/a)^N ≤ Real.exp (u/2) := by
      calc
        _ ≤ (Real.exp (u/a))^N := pow_le_pow_left₀ hfrac hbase N
        _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp [a]
          field_simp
    calc
      u^p ≤ u^N := hpow
      _ = a^N * (u/a)^N := by
        rw [← mul_pow]
        congr 1
        field_simp
      _ ≤ a^N * Real.exp (u/2) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ A * Real.exp (u/2) := by gcongr; dsimp [A]; linarith

-- Finite geometric-grid exponential summation, uniformly over its length and
-- scale. The power is an arbitrary positive real number.
theorem checkedGeometric (r p : ℝ) (hr : 1 < r) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ), 0 < b → ∀ J : ℕ,
      (∑ j ∈ Finset.range J, (r^j)^p * Real.exp (-b*r^j)) ≤ C * b^(-p) := by
  obtain ⟨A, hA, hpoly⟩ := powerExpEnvelope hp
  let q : ℝ := r^p
  have hq : 1 < q := Real.one_lt_rpow hr hp
  have hqpos : 0 < q := zero_lt_one.trans hq
  let B : ℝ := (1+A)*(1+q*A)
  let D : ℝ := B/(q-1)
  have hB : 0 < B := by positivity
  have hD : 0 < D := div_pos hB (sub_pos.mpr hq)
  refine ⟨D, hD, fun b hb J => ?_⟩
  have hrpos : 0 < r := zero_lt_one.trans hr
  let u : ℕ → ℝ := fun j => b*r^j
  let t : ℕ → ℝ := fun j => (u j)^p
  have hu (j : ℕ) : 0 < u j := by dsimp [u]; positivity
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hstep (j : ℕ) : t (j+1) = q*t j := by
    dsimp [t, u, q]
    rw [pow_succ, ← mul_assoc, Real.mul_rpow (by positivity) hrpos.le]
    ring
  have hpt (j : ℕ) : t j * Real.exp (-(u j)) ≤
      D*((1+t j)⁻¹ - (1+t (j+1))⁻¹) := by
    let E := Real.exp (u j/2)
    have hEpos : 0 < E := Real.exp_pos _
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    have hte : t j ≤ A*E := hpoly (u j) (hu j).le
    have htq : q*t j ≤ q*A*E := by
      calc
        _ ≤ q*(A*E) := mul_le_mul_of_nonneg_left hte hqpos.le
        _ = _ := by ring
    have h₁ : 1+t j ≤ (1+A)*E := by rw [add_mul, one_mul]; linarith
    have h₂ : 1+q*t j ≤ (1+q*A)*E := by rw [add_mul, one_mul]; linarith
    have hmul : (1+t j)*(1+q*t j) ≤ B*Real.exp (u j) := by
      calc
        _ ≤ ((1+A)*E)*((1+q*A)*E) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
        _ = B*(E*E) := by dsimp [B]; ring
        _ = _ := by dsimp [E]; rw [← Real.exp_add]; congr 2; ring
    have hden : 0 < (1+t j)*(1+q*t j) := by positivity
    have hbound : Real.exp (-(u j))*((1+t j)*(1+q*t j)) ≤ B := by
      rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
      exact hmul
    calc
      t j * Real.exp (-(u j)) ≤ (B*t j)/((1+t j)*(1+q*t j)) := by
        apply (le_div_iff₀ hden).mpr
        calc
          _ = t j*(Real.exp (-(u j))*((1+t j)*(1+q*t j))) := by ring
          _ ≤ t j*B := mul_le_mul_of_nonneg_left hbound (ht j).le
          _ = _ := by ring
      _ = D*((1+t j)⁻¹ - (1+t (j+1))⁻¹) := by
        rw [hstep]
        dsimp [D]
        have h₃ : 1+t j ≠ 0 := by positivity
        have h₄ : 1+q*t j ≠ 0 := by positivity
        have h₄' : 1+t j*q ≠ 0 := by positivity
        field_simp [h₃, h₄, h₄', ne_of_gt (sub_pos.mpr hq)]
        ring_nf
  have hsum : (∑ j ∈ Finset.range J, t j * Real.exp (-(u j))) ≤ D := by
    calc
      _ ≤ ∑ j ∈ Finset.range J, D*((1+t j)⁻¹ - (1+t (j+1))⁻¹) :=
        Finset.sum_le_sum (fun j _ => hpt j)
      _ = D*((1+t 0)⁻¹ - (1+t J)⁻¹) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => (1+t j)⁻¹)]
      _ ≤ D*1 := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        have hfirst : (1+t 0)⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr (by linarith [ht 0]))
        have hlast : 0 ≤ (1+t J)⁻¹ := by positivity
        linarith
      _ = D := mul_one D
  have hbpow : 0 < b^p := Real.rpow_pos_of_pos hb _
  rw [Real.rpow_neg hb.le, ← div_eq_mul_inv, le_div_iff₀ hbpow]
  calc
    _ = ∑ j ∈ Finset.range J, t j * Real.exp (-(u j)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [t, u]
      rw [Real.mul_rpow hb.le (pow_nonneg hrpos.le _)]
      ring_nf
    _ ≤ D := hsum

end FrontierRL.MOTS321.Cap

namespace FrontierRL.MOTS321.Cap

open MeasureTheory ProbabilityTheory Finset

private theorem logPos_nonnegative (x : ℝ) : 0 ≤ logPos x := le_max_left _ _

private theorem logPos_order {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logPos x ≤ logPos y := max_le_max le_rfl (Real.log_le_log hx hxy)

private theorem centered_empirical_identity {K T : ℕ} (mu : Fin K → ℝ)
    (b : Fin K) (r : RewardTape K T) {n : ℕ} (hn : 0 < n) :
    centeredSum mu r b n = (n:ℝ) * (empirical r b n - mu b) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold centeredSum empirical
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

-- Lower crossing threshold for the entire count interval `[a,2a]`.
noncomputable def blockThreshold (m δ : ℝ) (a : ℕ) : ℝ :=
  (a:ℝ)*δ + Real.sqrt (4*(a:ℝ)*logPos (m/(2*(a:ℝ))))

private theorem blockThreshold_nonnegative {m δ : ℝ} {a : ℕ} (hδ : 0 ≤ δ) :
    0 ≤ blockThreshold m δ a := by unfold blockThreshold; positivity

-- A bad clipped confidence cap forces a centered-sum crossing uniformly in its dyadic block.
theorem checkedCapCrossing {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (r : RewardTape K T) {δ : ℝ} (hδ : 0 ≤ δ) (hm : 0 < budget K T)
    {a n : ℕ} (ha : 0 < a) (han : a ≤ n) (hn₂ : n ≤ 2*a)
    (hbad : cap r b n ≤ mu b - δ) :
    blockThreshold (budget K T) δ a ≤ -centeredSum mu r b n := by
  let m := budget K T
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hn : 0 < n := ha.trans_le han
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have han' : (a:ℝ) ≤ (n:ℝ) := by exact_mod_cast han
  have hn₂' : (n:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hn₂
  have hlog : logPos (m/(2*(a:ℝ))) ≤ logPos (m/(n:ℝ)) := by
    apply logPos_order (div_pos hm (by positivity))
    exact div_le_div_of_nonneg_left hm.le hn' hn₂'
  have hscale : (n:ℝ)*Real.sqrt (4/(n:ℝ)*logPos (m/(n:ℝ))) =
      Real.sqrt (4*(n:ℝ)*logPos (m/(n:ℝ))) := by
    calc
      _ = Real.sqrt ((n:ℝ)^2)*Real.sqrt (4/(n:ℝ)*logPos (m/(n:ℝ))) := by
        rw [Real.sqrt_sq hn'.le]
      _ = _ := by
        rw [← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        field_simp
  have hc := mul_le_mul_of_nonneg_left hbad hn'.le
  unfold cap at hc
  change (n:ℝ)*(empirical r b n + Real.sqrt (4/(n:ℝ)*logPos (m/(n:ℝ)))) ≤ _ at hc
  rw [mul_add, hscale] at hc
  have hfull : (n:ℝ)*δ + Real.sqrt (4*(n:ℝ)*logPos (m/(n:ℝ))) ≤
      -centeredSum mu r b n := by
    rw [centered_empirical_identity mu b r hn]
    linarith
  have hpart : blockThreshold m δ a ≤
      (n:ℝ)*δ + Real.sqrt (4*(n:ℝ)*logPos (m/(n:ℝ))) := by
    apply add_le_add (mul_le_mul_of_nonneg_right han' hδ)
    apply Real.sqrt_le_sqrt
    calc
      4*(a:ℝ)*logPos (m/(2*(a:ℝ))) ≤ 4*(n:ℝ)*logPos (m/(2*(a:ℝ))) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left han' (by norm_num))
          (logPos_nonnegative _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  exact hpart.trans hfull

-- Exact algebraic estimate for the crossing exponential at one block.
theorem checkedThresholdExp {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    (a : ℕ) (ha : 0 < a) :
    Real.exp (-((blockThreshold m δ a)^2/(2*((2*a:ℕ):ℝ)))) ≤
      (2*(a:ℝ)/m)*Real.exp (-(a:ℝ)*δ^2/4) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  let L := logPos (m/(2*(a:ℝ)))
  let s := Real.sqrt (4*(a:ℝ)*L)
  have hL : 0 ≤ L := logPos_nonnegative _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 4*(a:ℝ)*L := Real.sq_sqrt (by positivity)
  have hsq : (a:ℝ)^2*δ^2 + 4*(a:ℝ)*L ≤ ((a:ℝ)*δ+s)^2 := by
    nlinarith [mul_nonneg (mul_nonneg ha'.le hδ) hs]
  have hfrac : (a:ℝ)*δ^2/4 + L ≤ ((a:ℝ)*δ+s)^2/(4*(a:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*(a:ℝ))).mpr
    calc
      _ = (a:ℝ)^2*δ^2 + 4*(a:ℝ)*L := by ring
      _ ≤ _ := hsq
  have hlog : Real.exp (-L) ≤ (2*(a:ℝ)/m) := by
    have he : -L ≤ -Real.log (m/(2*(a:ℝ))) := neg_le_neg (le_max_right _ _)
    calc
      _ ≤ Real.exp (-Real.log (m/(2*(a:ℝ)))) := Real.exp_le_exp.mpr he
      _ = _ := by rw [Real.exp_neg, Real.exp_log (div_pos hm (by positivity)), inv_div]
  have hcast : 2*((2*a:ℕ):ℝ) = 4*(a:ℝ) := by push_cast; ring
  rw [hcast]
  change Real.exp (-(((a:ℝ)*δ+s)^2/(4*(a:ℝ)))) ≤ _
  calc
    _ ≤ Real.exp (-((a:ℝ)*δ^2/4 + L)) := Real.exp_le_exp.mpr (neg_le_neg hfrac)
    _ = Real.exp (-L)*Real.exp (-(a:ℝ)*δ^2/4) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hlog (Real.exp_nonneg _)

private theorem dyadic_cover {n T : ℕ} (hn : 0 < n) (hnT : n ≤ T) :
    ∃ j ∈ Finset.range (T+1), 2^j ≤ n ∧ n ≤ 2*2^j := by
  let j := Nat.log 2 n
  have hjlo : 2^j ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hjhi : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hji : j < 2^j := Nat.lt_pow_self (by decide)
  refine ⟨j, Finset.mem_range.mpr (by omega), hjlo, ?_⟩
  rw [pow_succ, Nat.mul_comm] at hjhi
  exact hjhi.le

-- Probability of any realized cap failure on the actual independent Gaussian tape.
theorem checkedCap : ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ), 2 ≤ K → K ≤ T →
    ∀ (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ), 0 < δ →
      (T:ℝ) * (rewardLaw mu T).real {r | ¬ goodCap mu b δ r} ≤ C * (K : ℝ) / δ^2 := by
  obtain ⟨D, hD, hgeom⟩ := checkedGeometric 2 1 (by norm_num) (by norm_num)
  refine ⟨8*D, by positivity, fun K T hK hKT mu b δ hδ => ?_⟩
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  let m := budget K T
  have hm : 0 < m := div_pos hT' hK'
  let F : ℕ → Set (RewardTape K T) := fun j =>
    {r | ∃ n ∈ Finset.Icc 1 (min (2*2^j) T),
      blockThreshold m δ (2^j) ≤ -centeredSum mu r b n}
  have hcover : {r | ¬ goodCap mu b δ r} ⊆ ⋃ j ∈ Finset.range (T+1), F j := by
    intro r hr
    change ¬ (∀ n ∈ Finset.Icc 1 T, mu b - δ < cap r b n) at hr
    push_neg at hr
    obtain ⟨n, hn, hbad⟩ := hr
    obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn
    have hnp : 0 < n := by omega
    obtain ⟨j, hj, ha, hn2⟩ := dyadic_cover hnp hnT
    apply Set.mem_iUnion.mpr
    refine ⟨j, Set.mem_iUnion.mpr ⟨hj, ?_⟩⟩
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_min hn2 hnT⟩, ?_⟩
    exact checkedCapCrossing mu b r hδ.le hm (by positivity) ha hn2 hbad
  have hF (j : ℕ) : (rewardLaw mu T).real (F j) ≤
      (2*(2:ℝ)^j/m)*Real.exp (-(2:ℝ)^j*δ^2/4) := by
    let a : ℕ := 2^j
    have ha : 0 < a := by dsimp [a]; positivity
    have hgauss := Gaussian.checkedGaussianMax mu T b (2*a) (by positivity)
      (blockThreshold m δ a) (blockThreshold_nonnegative hδ.le)
    calc
      _ ≤ Real.exp (-((blockThreshold m δ a)^2/(2*((2*a:ℕ):ℝ)))) := hgauss
      _ ≤ (2*(a:ℝ)/m)*Real.exp (-(a:ℝ)*δ^2/4) := checkedThresholdExp hm hδ.le a ha
      _ = _ := by simp [a]
  have hscale : 0 < δ^2/4 := by positivity
  have hsum := hgeom (δ^2/4) hscale (T+1)
  rw [Real.rpow_neg hscale.le, Real.rpow_one] at hsum
  simp only [Real.rpow_one] at hsum
  have hbound : (rewardLaw mu T).real {r | ¬ goodCap mu b δ r} ≤
      (2/m)*(D*(δ^2/4)⁻¹) := by
    calc
      _ ≤ (rewardLaw mu T).real (⋃ j ∈ Finset.range (T+1), F j) := measureReal_mono hcover
      _ ≤ ∑ j ∈ Finset.range (T+1), (rewardLaw mu T).real (F j) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range (T+1), (2*(2:ℝ)^j/m)*Real.exp (-(2:ℝ)^j*δ^2/4) :=
        Finset.sum_le_sum (fun j _ => hF j)
      _ = (2/m)*(∑ j ∈ Finset.range (T+1), (2:ℝ)^j*Real.exp (-(δ^2/4)*(2:ℝ)^j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have he : -(2:ℝ)^j*δ^2/4 = -(δ^2/4)*(2:ℝ)^j := by ring
        rw [he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  calc
    _ ≤ (T:ℝ)*((2/m)*(D*(δ^2/4)⁻¹)) := mul_le_mul_of_nonneg_left hbound hT'.le
    _ = (8*D)*(K:ℝ)/δ^2 := by dsimp [m, budget]; field_simp; ring

end FrontierRL.MOTS321.Cap

namespace FrontierRL.MOTS321.Moment

open MeasureTheory ProbabilityTheory
open scoped ENNReal

-- A discretized tail integral, with bins in the *square* of the random
-- variable, makes the strict separation of the two Gaussian exponents exact.
theorem checkedExpSquareMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Ω → ℝ)
    (hM : Measurable M) (hnonneg : ∀ ω, 0 ≤ M ω)
    (htail : ∀ u : ℝ, 0 < u → P.real {ω | u ≤ M ω} ≤ Real.exp (-(3/8:ℝ)*u^2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((35/96:ℝ)*(M ω)^2)) ∂P) ≤
      ENNReal.ofReal (Real.exp (35/96:ℝ) / (1 - Real.exp (-(1/96:ℝ)))) := by
  classical
  let b : ℕ → Set Ω := fun k => {ω | (k:ℝ) ≤ (M ω)^2 ∧ (M ω)^2 < (k:ℝ)+1}
  let a : ℕ → ℝ := fun k => Real.exp ((35/96:ℝ)*((k:ℝ)+1))
  let g : ℕ → Ω → ℝ≥0∞ := fun k => (b k).indicator (fun _ => ENNReal.ofReal (a k))
  have hb (k : ℕ) : MeasurableSet (b k) :=
    (measurableSet_le measurable_const (hM.pow_const 2)).inter
      (measurableSet_lt (hM.pow_const 2) measurable_const)
  have hg (k : ℕ) : Measurable (g k) := measurable_const.indicator (hb k)
  have hpoint (ω : Ω) :
      ENNReal.ofReal (Real.exp ((35/96:ℝ)*(M ω)^2)) ≤ ∑' k, g k ω := by
    let k := ⌊(M ω)^2⌋₊
    have hmem : ω ∈ b k :=
      ⟨Nat.floor_le (sq_nonneg _), Nat.lt_floor_add_one _⟩
    calc
      _ ≤ g k ω := by
        unfold g
        rw [Set.indicator_of_mem hmem]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hmem.2.le (by norm_num)
      _ ≤ _ := ENNReal.le_tsum k
  have hprob (k : ℕ) : P (b k) ≤ ENNReal.ofReal (Real.exp (-(3/8:ℝ)*(k:ℝ))) := by
    by_cases hk : k = 0
    · subst k
      have hm : P (b 0) ≤ P Set.univ := measure_mono (Set.subset_univ (b 0))
      simpa using hm
    · have hkpos : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hs : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.2 hkpos
      have hin : b k ⊆ {ω | Real.sqrt (k:ℝ) ≤ M ω} := by
        intro ω hω
        change Real.sqrt (k:ℝ) ≤ M ω
        have h := Real.sqrt_le_sqrt hω.1
        rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (hnonneg ω)] at h
      have ht := htail (Real.sqrt (k:ℝ)) hs
      rw [Real.sq_sqrt hkpos.le] at ht
      have hmass := ENNReal.ofReal_le_ofReal ht
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hmass
      exact (measure_mono hin).trans hmass
  have hterm (k : ℕ) : (∫⁻ ω, g k ω ∂P) ≤
      ENNReal.ofReal (Real.exp (35/96:ℝ) * Real.exp (-(1/96:ℝ))^k) := by
    rw [show g k = (b k).indicator (fun _ => ENNReal.ofReal (a k)) from rfl,
      lintegral_indicator (hb k), lintegral_const, Measure.restrict_apply_univ]
    calc
      _ ≤ ENNReal.ofReal (a k) * ENNReal.ofReal (Real.exp (-(3/8:ℝ)*(k:ℝ))) :=
        mul_le_mul_left' (hprob k) _
      _ = ENNReal.ofReal (a k * Real.exp (-(3/8:ℝ)*(k:ℝ))) :=
        (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
      _ = _ := by
        congr 1
        unfold a
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hr0 : 0 ≤ Real.exp (-(1/96:ℝ)) := Real.exp_nonneg _
  have hr1 : Real.exp (-(1/96:ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsumm : Summable (fun k : ℕ => Real.exp (35/96:ℝ) *
      Real.exp (-(1/96:ℝ))^k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  calc
    _ ≤ ∫⁻ ω, ∑' k, g k ω ∂P := lintegral_mono hpoint
    _ = ∑' k, ∫⁻ ω, g k ω ∂P := lintegral_tsum fun k => (hg k).aemeasurable
    _ ≤ ∑' k, ENNReal.ofReal (Real.exp (35/96:ℝ) * Real.exp (-(1/96:ℝ))^k) :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ, Real.exp (35/96:ℝ) * Real.exp (-(1/96:ℝ))^k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm).symm
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      congr 1

end FrontierRL.MOTS321.Moment
namespace FrontierRL.MOTS321.Moment

private theorem expRpow (x p : ℝ) : (Real.exp x)^p = Real.exp (x*p) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

-- The sum of the two constants absorbs the case distinction pointwise;
-- the integrability of the common Gaussian-square majorant is handled separately.
theorem checkedPointwiseTiltBound (W : ℝ → ℝ) {C₀ : ℝ} (hC : 0 < C₀)
    (hW : ∀ x, 0 ≤ W x) (hanti : Antitone W)
    (hplus : ∀ x : ℝ, 0 ≤ x → W x ≤ 2 * Real.exp (-x^2/2))
    (hminus : ∀ x : ℝ, 0 ≤ x → W (-x) ≤ C₀ * (1+x) * Real.exp (x^2/2))
    {η m : ℝ} (hη : 0 ≤ η) (hm : 0 ≤ m) :
    (W (η-m))^(2/3:ℝ) ≤
      ((2:ℝ)^(2/3:ℝ) + C₀^(2/3:ℝ)*Real.exp (16/3:ℝ)) *
        Real.exp (-η^2/384) * Real.exp ((35/96:ℝ)*m^2) := by
  let A : ℝ := (2:ℝ)^(2/3:ℝ)
  let B : ℝ := C₀^(2/3:ℝ) * Real.exp (16/3:ℝ)
  let E : ℝ := Real.exp (-η^2/384)
  let G : ℝ := Real.exp ((35/96:ℝ)*m^2)
  change (W (η-m))^(2/3:ℝ) ≤ (A+B) * E * G
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hG : 1 ≤ G := Real.one_le_exp (by positivity)
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  by_cases hsmall : m ≤ η/2
  · have hx : 0 ≤ η-m := by linarith
    have hsq : (η/2)^2 ≤ (η-m)^2 := by
      have hh : 0 ≤ η/2 := by positivity
      have hb : η/2 ≤ η-m := by linarith
      nlinarith only [mul_self_le_mul_self hh hb]
    calc
      _ ≤ (2 * Real.exp (-(η-m)^2/2))^(2/3:ℝ) :=
        Real.rpow_le_rpow (hW _) (hplus _ hx) (by norm_num)
      _ = A * Real.exp ((-(η-m)^2/2)*(2/3:ℝ)) := by
        unfold A
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.exp_nonneg _), expRpow]
      _ ≤ A * E := by
        apply mul_le_mul_of_nonneg_left _ hA
        apply Real.exp_le_exp.mpr
        nlinarith only [hsq, sq_nonneg η]
      _ ≤ (A+B) * E * G := by
        calc
          _ ≤ (A+B) * E := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hE
          _ = ((A+B)*E)*1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hG (mul_nonneg (add_nonneg hA hB) hE)
  · have hlarge : η/2 ≤ m := (lt_of_not_ge hsmall).le
    have hsq : (η/2)^2 ≤ m^2 := by
      have hh : 0 ≤ η/2 := by positivity
      nlinarith only [mul_self_le_mul_self hh hlarge]
    have hpoly : (1+m)^(2/3:ℝ) ≤ Real.exp ((2/3:ℝ)*m) := by
      have hpos : 0 < 1+m := by linarith
      rw [Real.rpow_def_of_pos hpos]
      apply Real.exp_le_exp.mpr
      have hlog := Real.log_le_sub_one_of_pos hpos
      linarith
    have hmon : W (η-m) ≤ W (-m) := hanti (by linarith)
    calc
      _ ≤ (C₀ * (1+m) * Real.exp (m^2/2))^(2/3:ℝ) :=
        Real.rpow_le_rpow (hW _) (hmon.trans (hminus _ hm)) (by norm_num)
      _ = C₀^(2/3:ℝ) * (1+m)^(2/3:ℝ) * Real.exp ((m^2/2)*(2/3:ℝ)) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ C₀*(1+m)) (Real.exp_nonneg _),
          Real.mul_rpow hC.le (by positivity : 0 ≤ 1+m), expRpow]
      _ ≤ C₀^(2/3:ℝ) * Real.exp ((2/3:ℝ)*m) * Real.exp ((m^2/2)*(2/3:ℝ)) := by
        gcongr
      _ = C₀^(2/3:ℝ) * Real.exp ((2/3:ℝ)*m+(m^2/2)*(2/3:ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
      _ ≤ C₀^(2/3:ℝ) * Real.exp (16/3+(17/48:ℝ)*m^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith only [sq_nonneg (m-16)]
      _ = B * Real.exp ((17/48:ℝ)*m^2) := by
        unfold B
        rw [Real.exp_add, mul_assoc]
      _ ≤ B * (E * G) := by
        apply mul_le_mul_of_nonneg_left _ hB
        unfold E G
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hsq]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hE) hG0

end FrontierRL.MOTS321.Moment
namespace FrontierRL.MOTS321.Moment

open MeasureTheory ProbabilityTheory
open scoped ENNReal

-- The constant is chosen before the probability space, its measure,
-- the random maximum and the tilt; thus it is uniform over all blocks.
theorem checkedTiltedBlockMoment : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : Ω → ℝ), Measurable M → (∀ ω, 0 ≤ M ω) →
      (∀ u : ℝ, 0 < u → P.real {ω | u ≤ M ω} ≤ Real.exp (-(3/8:ℝ)*u^2)) →
      ∀ η : ℝ, 0 ≤ η →
        (∫⁻ ω, ENNReal.ofReal ((w (η - M ω))^(2/3:ℝ)) ∂P) ≤
        ENNReal.ofReal (C * Real.exp (-η^2/384)) := by
  obtain ⟨C₀, hC₀, hminus⟩ := Cdf.w_upper_neg
  let B : ℝ := (2:ℝ)^(2/3:ℝ) + C₀^(2/3:ℝ) * Real.exp (16/3:ℝ)
  let Q : ℝ := Real.exp (35/96:ℝ) / (1 - Real.exp (-(1/96:ℝ)))
  have hB : 0 < B := by unfold B; positivity
  have hQ : 0 < Q := by
    unfold Q
    have hr : Real.exp (-(1/96:ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact div_pos (Real.exp_pos _) (sub_pos.mpr hr)
  refine ⟨B*Q, mul_pos hB hQ, ?_⟩
  intro Ω _ P _ M hM hnonneg htail η hη
  let E : ℝ := Real.exp (-η^2/384)
  let G : Ω → ℝ := fun ω => Real.exp ((35/96:ℝ)*(M ω)^2)
  have hE : 0 < E := Real.exp_pos _
  have hG : Measurable G :=
    (measurable_const.mul (hM.pow_const 2)).exp
  have hpoint (ω : Ω) :
      (w (η - M ω))^(2/3:ℝ) ≤ B * E * G ω :=
    checkedPointwiseTiltBound w hC₀ Cdf.w_nonneg Cdf.w_antitone
      (fun _ hx => Cdf.w_upper_nonneg hx) hminus hη (hnonneg ω)
  change (∫⁻ ω, ENNReal.ofReal ((w (η-M ω))^(2/3:ℝ)) ∂P) ≤
    ENNReal.ofReal (B*Q*E)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (B*E*G ω) ∂P :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpoint ω)
    _ = ENNReal.ofReal (B*E) * ∫⁻ ω, ENNReal.ofReal (G ω) ∂P := by
      simp_rw [ENNReal.ofReal_mul (mul_nonneg hB.le hE.le)]
      exact lintegral_const_mul _ hG.ennreal_ofReal
    _ ≤ ENNReal.ofReal (B*E) * ENNReal.ofReal Q :=
      mul_le_mul_left' (checkedExpSquareMoment P M hM hnonneg htail) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hB.le hE.le)]
      congr 1
      ring

end FrontierRL.MOTS321.Moment

namespace FrontierRL.MOTS321.Blocks

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable def block (T j : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 T).filter fun n =>
    (4/3:ℝ)^j ≤ (n:ℝ) ∧ (n:ℝ) < (4/3:ℝ)^(j+1)

theorem mem_block {T j n : ℕ} :
    n ∈ block T j ↔ n ∈ Icc 1 T ∧
      (4/3:ℝ)^j ≤ (n:ℝ) ∧ (n:ℝ) < (4/3:ℝ)^(j+1) := by
  classical
  simp [block]

noncomputable def blockMax {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (j : ℕ) (r : RewardTape K T) : ℝ :=
  (insert 0 (block T j)).sup' (by simp)
    (fun n => -centeredSum mu r b n / Real.sqrt (n:ℝ))

theorem checkedBlockMaxNonnegative {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (j : ℕ) (r : RewardTape K T) : 0 ≤ blockMax mu b j r := by
  have hz := Finset.le_sup' (s := insert 0 (block T j))
    (fun n => -centeredSum mu r b n / Real.sqrt (n:ℝ)) (b := 0) (by simp)
  simp only [Nat.cast_zero, Real.sqrt_zero, div_zero] at hz
  exact hz

theorem checkedBlockMaxMeasurable {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (j : ℕ) : Measurable (fun r : RewardTape K T => blockMax mu b j r) := by
  have hm := Finset.measurable_sup' (s := insert 0 (block T j)) (by simp)
    (f := fun n r => -centeredSum mu r b n / Real.sqrt (n:ℝ))
    (fun n _ => (Gaussian.checkedCenteredMeasurable mu T b n).neg.div_const _)
  have he : (fun r : RewardTape K T => blockMax mu b j r) =
       (insert 0 (block T j)).sup' (by simp)
         (fun n r => -centeredSum mu r b n / Real.sqrt (n:ℝ)) := by
    funext r
    rw [Finset.sup'_apply, blockMax]
  exact he.symm ▸ hm

theorem checkedBlockMaxDominates {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    {j n : ℕ} (hn : n ∈ block T j) (r : RewardTape K T) :
    -centeredSum mu r b n / Real.sqrt (n:ℝ) ≤ blockMax mu b j r := by
  exact Finset.le_sup' (fun m => -centeredSum mu r b m / Real.sqrt (m:ℝ))
    (Finset.mem_insert_of_mem hn)

theorem checkedBlockCard (T j : ℕ) : ((block T j).card : ℝ) ≤ 3 * (4/3:ℝ)^j := by
  let N := ⌊(4/3:ℝ)^(j+1)⌋₊
  have hsub : block T j ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hnt, _, hnu⟩ := mem_block.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnt).1, Nat.le_floor hnu.le⟩
  have hNc : ((block T j).card : ℝ) ≤ (N:ℝ) := by
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  calc
    _ ≤ (N:ℝ) := hNc
    _ ≤ (4/3:ℝ)^(j+1) := Nat.floor_le (by positivity)
    _ ≤ _ := by rw [pow_succ]; nlinarith [pow_nonneg (a := (4/3:ℝ)) (by norm_num) j]

theorem checkedBlockCover (T : ℕ) :
    ∃ J : ℕ, ∀ n ∈ Icc 1 T, ∃ j ∈ range J, n ∈ block T j := by
  classical
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (T:ℝ) (by norm_num : 1 < (4/3:ℝ))
  refine ⟨J, ?_⟩
  intro n hn
  have hnT : n ≤ T := (Finset.mem_Icc.mp hn).2
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hex : ∃ k : ℕ, (n:ℝ) < (4/3:ℝ)^k :=
    ⟨J, (show (n:ℝ) ≤ (T:ℝ) by exact_mod_cast hnT).trans_lt hJ⟩
  let k := Nat.find hex
  have hk : (n:ℝ) < (4/3:ℝ)^k := Nat.find_spec hex
  have hk0 : 0 < k := by
    by_contra! h0
    have hkz : k = 0 := Nat.eq_zero_of_le_zero h0
    rw [hkz, pow_zero] at hk
    linarith
  let j := k-1
  have hj : j+1 = k := by dsimp [j]; omega
  have hkJ : k ≤ J := Nat.find_min' hex
    ((show (n:ℝ) ≤ (T:ℝ) by exact_mod_cast hnT).trans_lt hJ)
  have hlower : (4/3:ℝ)^j ≤ (n:ℝ) := by
    apply le_of_not_gt
    exact Nat.find_min hex (show j < k by dsimp [j]; omega)
  refine ⟨j, Finset.mem_range.mpr (by omega), mem_block.mpr ⟨hn, hlower, ?_⟩⟩
  rwa [hj]

theorem checkedBlockMaxTail {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (j : ℕ) (u : ℝ) (hu : 0 < u) :
    (rewardLaw mu T).real {r | u ≤ blockMax mu b j r} ≤
      Real.exp (-(3/8:ℝ)*u^2) := by
  let a : ℝ := (4/3:ℝ)^j
  let N : ℕ := ⌊(4/3:ℝ)^(j+1)⌋₊
  have ha : 0 < a := by unfold a; positivity
  have hN : 0 < N := Nat.floor_pos.mpr (by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 4/3 by norm_num) (show 0 ≤ j+1 by omega)
    simpa only [pow_zero] using h)
  have hsub : {r : RewardTape K T | u ≤ blockMax mu b j r} ⊆
      {r | ∃ n ∈ Icc 1 (min N T), u * Real.sqrt a ≤ -centeredSum mu r b n} := by
    intro r hr
    change u ≤ blockMax mu b j r at hr
    obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup'
      (s := insert 0 (block T j)) (by simp)
      (fun n => -centeredSum mu r b n / Real.sqrt (n:ℝ))
    change blockMax mu b j r = -centeredSum mu r b n / Real.sqrt (n:ℝ) at hmax
    have hnz : n ≠ 0 := by
      intro hn0
      subst n
      simp [centeredSum] at hmax
      rw [hmax] at hr
      linarith
    have hnb : n ∈ block T j := (Finset.mem_insert.mp hn).resolve_left hnz
    obtain ⟨hnt, hna, hnu⟩ := mem_block.mp hnb
    have hn1 := (Finset.mem_Icc.mp hnt).1
    have hnT := (Finset.mem_Icc.mp hnt).2
    have hnN : n ≤ N := Nat.le_floor hnu.le
    have hnsq : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hnz)
    rw [hmax, le_div_iff₀ hnsq] at hr
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn1, le_min hnN hnT⟩, ?_⟩
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hna) hu.le).trans hr
  have hGaussian := Gaussian.checkedGaussianMax mu T b N hN
    (u * Real.sqrt a) (mul_nonneg hu.le (Real.sqrt_nonneg _))
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNle : (N:ℝ) ≤ (4/3:ℝ)*a := by
    calc
      _ ≤ (4/3:ℝ)^(j+1) := Nat.floor_le (by positivity)
      _ = _ := by rw [pow_succ]; unfold a; ring
  have hcoef : (3/8:ℝ) ≤ a/(2*(N:ℝ)) := (le_div_iff₀ (by positivity)).2
    (by nlinarith only [hNle])
  have hpow : -((u * Real.sqrt a)^2/(2*(N:ℝ))) ≤ -(3/8:ℝ)*u^2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
    have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
    linarith only [show u^2*a/(2*(N:ℝ)) = (a/(2*(N:ℝ)))*u^2 by ring, hmul]
  exact (measureReal_mono hsub).trans (hGaussian.trans (Real.exp_le_exp.mpr hpow))

end FrontierRL.MOTS321.Blocks
namespace FrontierRL.MOTS321.Blocks

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem checkedTiltIdentity {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) (r : RewardTape K T) {n : ℕ} (hn : 0 < n) :
    tilt mu b δ r n =
      centeredSum mu r b n / Real.sqrt (n:ℝ) + δ * Real.sqrt (n:ℝ) := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hroot : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnr
  have hs : (Real.sqrt (n:ℝ))^2 = (n:ℝ) := Real.sq_sqrt hnr.le
  unfold tilt empirical centeredSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hs, Real.sqrt_sq_eq_abs, abs_of_nonneg hroot.le]
  field_simp
  ring

theorem checkedTiltMeasurable {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) (n : ℕ) : Measurable (fun r : RewardTape K T => tilt mu b δ r n) := by
  unfold tilt empirical
  exact
    (((Finset.measurable_sum (Finset.range n)
      (fun j _ => Gaussian.checkedRewardAtMeasurable T b j)).div_const _).sub_const _).mul_const _

theorem checkedTotalChargeMeasurable {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) : Measurable (fun r : RewardTape K T => totalCharge mu b δ r) := by
  unfold totalCharge
  exact Finset.measurable_sum _ fun n _ =>
    Cdf.measurable_w.comp (checkedTiltMeasurable mu b δ n)

theorem checkedTotalChargeNonnegative {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) (r : RewardTape K T) : 0 ≤ totalCharge mu b δ r := by
  exact Finset.sum_nonneg fun n _ => Cdf.w_nonneg (tilt mu b δ r n)

noncomputable def blockCost {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ)
    (j : ℕ) (r : RewardTape K T) : ℝ :=
  (3*(4/3:ℝ)^j) * w (δ * Real.sqrt ((4/3:ℝ)^j) - blockMax mu b j r)

theorem checkedBlockCostNonnegative {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) (j : ℕ) (r : RewardTape K T) : 0 ≤ blockCost mu b δ j r :=
  mul_nonneg (by positivity) (Cdf.w_nonneg _)

theorem checkedBlockCostMeasurable {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) (j : ℕ) : Measurable (fun r : RewardTape K T => blockCost mu b δ j r) := by
  unfold blockCost
  exact measurable_const.mul (Cdf.measurable_w.comp
    (measurable_const.sub (checkedBlockMaxMeasurable mu b j)))

theorem checkedBlockCost {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) (hδ : 0 ≤ δ) (j : ℕ) (r : RewardTape K T) :
    (∑ n ∈ block T j, w (tilt mu b δ r n)) ≤ blockCost mu b δ j r := by
  let z : ℝ := δ * Real.sqrt ((4/3:ℝ)^j) - blockMax mu b j r
  have hnon := Cdf.w_nonneg z
  have hpoint (n : ℕ) (hn : n ∈ block T j) : w (tilt mu b δ r n) ≤ w z := by
    obtain ⟨hnt, hna, _⟩ := mem_block.mp hn
    have hn0 : 0 < n := (Finset.mem_Icc.mp hnt).1
    have hs := checkedBlockMaxDominates mu b hn r
    rw [neg_div] at hs
    have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hna) hδ
    apply Cdf.w_antitone
    rw [checkedTiltIdentity mu b δ r hn0]
    unfold z
    linarith
  calc
    _ ≤ ∑ _ ∈ block T j, w z := Finset.sum_le_sum hpoint
    _ = ((block T j).card : ℝ) * w z := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (checkedBlockCard T j) hnon

theorem checkedCoverCharge {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) (hδ : 0 ≤ δ) (J : ℕ)
    (hcover : ∀ n ∈ Icc 1 T, ∃ j ∈ range J, n ∈ block T j)
    (r : RewardTape K T) :
    totalCharge mu b δ r ≤ ∑ j ∈ range J, blockCost mu b δ j r := by
  classical
  let a : ℕ → ℝ := fun n => w (tilt mu b δ r n)
  unfold totalCharge
  change (∑ n ∈ Icc 1 T, a n) ≤ _
  calc
    _ ≤ ∑ n ∈ Icc 1 T, ∑ j ∈ range J, if n ∈ block T j then a n else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨j, hj, hnj⟩ := hcover n hn
      have hh := Finset.single_le_sum (s := range J)
        (f := fun i => if n ∈ block T i then a n else 0)
        (fun i _ => by
          change 0 ≤ (if n ∈ block T i then a n else 0)
          split <;> simp_all [a, Cdf.w_nonneg]) hj
      simpa only [if_pos hnj] using hh
    _ = ∑ j ∈ range J, ∑ n ∈ Icc 1 T, if n ∈ block T j then a n else 0 :=
      Finset.sum_comm
    _ = ∑ j ∈ range J, ∑ n ∈ block T j, a n := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, mem_block]
      tauto
    _ ≤ _ := Finset.sum_le_sum fun j _ => checkedBlockCost mu b δ hδ j r

-- For 0 < p ≤ 1 the pth power is subadditive on nonnegative reals.
theorem checkedRpowAdd {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    (a+b)^p ≤ a^p+b^p := by
  by_cases hs0 : a+b=0
  · have haz : a=0 := by linarith
    have hbz : b=0 := by linarith
    simp [haz, hbz, Real.zero_rpow hp.ne']
  let s := a+b
  have hs : 0 < s := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hs0)
  have hrat (v : ℝ) (hv : 0 ≤ v) (hvs : v ≤ s) : v/s ≤ (v/s)^p := by
    have hnon : 0 ≤ v/s := div_nonneg hv hs.le
    have hle : v/s ≤ 1 := (div_le_one₀ hs).2 hvs
    calc
      _ = (v/s)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hnon hle hp.le hp1
  have hsa : a ≤ s := le_add_of_nonneg_right hb
  have hsb : b ≤ s := le_add_of_nonneg_left ha
  have hsum : a/s+b/s=1 := by rw [← add_div]; exact div_self hs.ne'
  change s^p ≤ _
  calc
    _ = s^p*(a/s+b/s) := by rw [hsum, mul_one]
    _ ≤ s^p*((a/s)^p+(b/s)^p) :=
      mul_le_mul_of_nonneg_left (add_le_add (hrat a ha hsa) (hrat b hb hsb))
        (Real.rpow_nonneg hs.le _)
    _ = _ := by
      rw [mul_add, ← Real.mul_rpow hs.le (div_nonneg ha hs.le),
        ← Real.mul_rpow hs.le (div_nonneg hb hs.le)]
      have h1 : s*(a/s)=a := by field_simp
      have h2 : s*(b/s)=b := by field_simp
      rw [h1, h2]

theorem checkedRpowSum {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, v i)^p ≤ ∑ i ∈ s, (v i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hvi := hv i (Finset.mem_insert_self _ _)
    have hvs (j : ι) (hj : j ∈ s) := hv j (Finset.mem_insert_of_mem hj)
    exact (checkedRpowAdd hvi (Finset.sum_nonneg hvs) hp hp1).trans
      (add_le_add_left (ih hvs) _)

theorem checkedChargePower {K T : ℕ} (mu : Fin K → ℝ) (b : Fin K)
    (δ : ℝ) (hδ : 0 ≤ δ) (J : ℕ)
    (hcover : ∀ n ∈ Icc 1 T, ∃ j ∈ range J, n ∈ block T j)
    (r : RewardTape K T) :
    (totalCharge mu b δ r)^(2/3:ℝ) ≤
      ∑ j ∈ range J, (blockCost mu b δ j r)^(2/3:ℝ) := by
  exact (Real.rpow_le_rpow (checkedTotalChargeNonnegative mu b δ r)
      (checkedCoverCharge mu b δ hδ J hcover r) (by norm_num : (0:ℝ) ≤ 2/3)).trans
    (checkedRpowSum _ _ (fun j _ => checkedBlockCostNonnegative mu b δ j r)
      (by norm_num) (by norm_num))

end FrontierRL.MOTS321.Blocks
namespace FrontierRL.MOTS321.Blocks

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem checkedFractionalCharge : ∃ C : ℝ, 0 < C ∧
    ∀ (K T : ℕ), 2 ≤ K → K ≤ T →
      ∀ (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ), 0 < δ →
        (∫⁻ r : RewardTape K T,
          ENNReal.ofReal ((totalCharge mu b δ r)^(2/3:ℝ)) ∂rewardLaw mu T) ≤
        ENNReal.ofReal (C * δ^(-(4/3:ℝ))) := by
  obtain ⟨Cm, hCm, hmoment⟩ := Moment.checkedTiltedBlockMoment
  obtain ⟨Cg, hCg, hgeometric⟩ := Cap.checkedGeometric (4/3:ℝ) (2/3:ℝ) (by norm_num) (by norm_num)
  let A : ℝ := (3:ℝ)^(2/3:ℝ)*Cm
  let C : ℝ := A*Cg/(384:ℝ)^(-(2/3:ℝ))
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro K T _ _ mu b δ hδ
  obtain ⟨J, hcover⟩ := checkedBlockCover T
  let a : ℕ → ℝ := fun j => (4/3:ℝ)^j
  let level : ℝ := δ^2/384
  have hlevel : 0 < level := by unfold level; positivity
  have ha (j : ℕ) : 0 < a j := by unfold a; positivity
  have hterm (j : ℕ) :
      (∫⁻ r : RewardTape K T, ENNReal.ofReal ((blockCost mu b δ j r)^(2/3:ℝ)) ∂rewardLaw mu T) ≤
      ENNReal.ofReal (A * ((a j)^(2/3:ℝ)) * Real.exp (-level*a j)) := by
    let η := δ * Real.sqrt (a j)
    let M := fun r : RewardTape K T => blockMax mu b j r
    have hη : 0 ≤ η := by unfold η; positivity
    have hM : Measurable M := checkedBlockMaxMeasurable mu b j
    have hnon (r : RewardTape K T) : 0 ≤ M r := checkedBlockMaxNonnegative mu b j r
    have ht := hmoment (RewardTape K T) (rewardLaw mu T) M hM hnon
      (fun u hu => checkedBlockMaxTail mu b j u hu) η hη
    have hmeas : Measurable (fun r : RewardTape K T =>
        ENNReal.ofReal ((w (η-M r))^(2/3:ℝ))) :=
      ((Cdf.measurable_w.comp (measurable_const.sub hM)).pow_const _).ennreal_ofReal
    have he : -η^2/384 = -level*a j := by
      unfold η level
      rw [mul_pow, Real.sq_sqrt (ha j).le]
      ring
    calc
      _ = ENNReal.ofReal ((3*a j)^(2/3:ℝ)) *
          ∫⁻ r : RewardTape K T, ENNReal.ofReal ((w (η-M r))^(2/3:ℝ)) ∂rewardLaw mu T := by
        change (∫⁻ r, ENNReal.ofReal (((3*a j)*w (η-M r))^(2/3:ℝ)) ∂rewardLaw mu T) = _
        simp_rw [Real.mul_rpow (by positivity : 0 ≤ 3*a j) (Cdf.w_nonneg _),
          ENNReal.ofReal_mul (by positivity : 0 ≤ (3*a j)^(2/3:ℝ))]
        exact lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal ((3*a j)^(2/3:ℝ)) *
          ENNReal.ofReal (Cm * Real.exp (-η^2/384)) := mul_le_mul_left' ht _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (3*a j)^(2/3:ℝ)),
          Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (ha j).le, he]
        unfold A
        congr 1
        ring
  have hsum : ∑ j ∈ range J, A * (a j)^(2/3:ℝ) * Real.exp (-level*a j) ≤
      C * δ^(-(4/3:ℝ)) := by
    have hs := hgeometric level hlevel J
    change (∑ j ∈ range J, (a j)^(2/3:ℝ)*Real.exp (-level*a j)) ≤
      Cg*level^(-(2/3:ℝ)) at hs
    have hscale : level^(-(2/3:ℝ)) =
      δ^(-(4/3:ℝ))/(384:ℝ)^(-(2/3:ℝ)) := by
      unfold level
      rw [Real.div_rpow (sq_nonneg δ) (by norm_num : (0:ℝ) ≤ 384),
        ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
      norm_num
    calc
      _ = A * ∑ j ∈ range J, (a j)^(2/3:ℝ) * Real.exp (-level*a j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ A * (Cg*level^(-(2/3:ℝ))) := mul_le_mul_of_nonneg_left hs hA.le
      _ = _ := by rw [hscale]; unfold C; ring
  calc
    _ ≤ ∫⁻ r : RewardTape K T,
        ∑ j ∈ range J, ENNReal.ofReal ((blockCost mu b δ j r)^(2/3:ℝ)) ∂rewardLaw mu T := by
      apply lintegral_mono
      intro r
      change ENNReal.ofReal ((totalCharge mu b δ r)^(2/3:ℝ)) ≤
        ∑ j ∈ range J, ENNReal.ofReal ((blockCost mu b δ j r)^(2/3:ℝ))
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun j => (blockCost mu b δ j r)^(2/3:ℝ))
        (fun j _ => Real.rpow_nonneg (checkedBlockCostNonnegative mu b δ j r) _)]
      exact ENNReal.ofReal_le_ofReal (checkedChargePower mu b δ hδ.le J hcover r)
    _ = ∑ j ∈ range J, ∫⁻ r : RewardTape K T,
        ENNReal.ofReal ((blockCost mu b δ j r)^(2/3:ℝ)) ∂rewardLaw mu T :=
      lintegral_finset_sum _ fun j _ => ((checkedBlockCostMeasurable mu b δ j).pow_const _).ennreal_ofReal
    _ ≤ ∑ j ∈ range J,
        ENNReal.ofReal (A * (a j)^(2/3:ℝ) * Real.exp (-level*a j)) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = ENNReal.ofReal (∑ j ∈ range J, A * (a j)^(2/3:ℝ) * Real.exp (-level*a j)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

-- This conversion truncates the full charge once; it does not move min
-- outside the expectation or truncate each summand separately.
theorem checkedTruncatePointwise {T z : ℝ} (hT : 0 ≤ T) (hz : 0 ≤ z) :
    min T z ≤ T^(1/3:ℝ) * z^(2/3:ℝ) := by
  by_cases h : T ≤ z
  · rw [min_eq_left h]
    calc
      T = T^(1/3:ℝ) * T^(2/3:ℝ) := by
        rw [← Real.rpow_add' hT (by norm_num : (1/3:ℝ)+(2/3:ℝ) ≠ 0)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT h (by norm_num)) (Real.rpow_nonneg hT _)
  · rw [min_eq_right (le_of_not_ge h)]
    calc
      z = z^(1/3:ℝ) * z^(2/3:ℝ) := by
        rw [← Real.rpow_add' hz (by norm_num : (1/3:ℝ)+(2/3:ℝ) ≠ 0)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hz (le_of_not_ge h) (by norm_num)) (Real.rpow_nonneg hz _)

theorem checkedTruncate : ∃ C : ℝ, 0 < C ∧
    ∀ (K T : ℕ), 2 ≤ K → K ≤ T →
      ∀ (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ), 0 < δ →
        (∫ r : RewardTape K T, min (T:ℝ) (totalCharge mu b δ r) ∂rewardLaw mu T) ≤
        C * (T:ℝ)^(1/3:ℝ) * δ^(-(4/3:ℝ)) := by
  obtain ⟨C, hC, hcharge⟩ := checkedFractionalCharge
  refine ⟨C, hC, ?_⟩
  intro K T hK hT mu b δ hδ
  let P := rewardLaw mu T
  let z := fun r : RewardTape K T => totalCharge mu b δ r
  let B := (T:ℝ)^(1/3:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hz (r) : 0 ≤ z r := checkedTotalChargeNonnegative mu b δ r
  have hmz : Measurable z := checkedTotalChargeMeasurable mu b δ
  have hmeas : Measurable (fun r => min (T:ℝ) (z r)) := measurable_const.min hmz
  have hmin (r : RewardTape K T) : 0 ≤ min (T:ℝ) (z r) :=
    le_min (by positivity) (hz r)
  have hpoint (r : RewardTape K T) : min (T:ℝ) (z r) ≤ B * (z r)^(2/3:ℝ) :=
    checkedTruncatePointwise (by positivity) (hz r)
  have hlin :
      (∫⁻ r, ENNReal.ofReal (min (T:ℝ) (z r)) ∂P) ≤
        ENNReal.ofReal (C*B*δ^(-(4/3:ℝ))) := by
    calc
      _ ≤ ∫⁻ r, ENNReal.ofReal (B*(z r)^(2/3:ℝ)) ∂P :=
        lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hpoint r)
      _ = ENNReal.ofReal B * ∫⁻ r, ENNReal.ofReal ((z r)^(2/3:ℝ)) ∂P := by
        simp_rw [ENNReal.ofReal_mul hB]
        exact lintegral_const_mul _ (hmz.pow_const _).ennreal_ofReal
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (C*δ^(-(4/3:ℝ))) :=
        mul_le_mul_left' (hcharge K T hK hT mu b δ hδ) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hB]
        congr 1
        ring
  change (∫ r, min (T:ℝ) (z r) ∂P) ≤ C*B*δ^(-(4/3:ℝ))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hmin)
    hmeas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end FrontierRL.MOTS321.Blocks
namespace FrontierRL.MOTS321.Minimax

open MeasureTheory ProbabilityTheory Finset

-- The joint low-score count charge, with an absolute constant.
def lowBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ) (hK : 0<K), 2 ≤ K → K ≤ T →
  ∀ (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ), 0 < δ →
    (∫ ω : RewardTape K T × ScoreTape K T,
      (Policy.lowCount hK init rank mu b δ ω.1 ω.2 : ℝ) ∂experimentLaw mu T) ≤
        C * ((K:ℝ) / δ^2 + (T:ℝ)^(1/3:ℝ) * δ^(-(4/3):ℝ))

-- A gap is large on the natural minimax scale.
abbrev largeGap {K : ℕ} (T : ℕ) (mu : Fin K → ℝ) (b i : Fin K) : Prop :=
    1 ≤ gap mu b i * Real.sqrt (budget K T)

-- Count of high-score adaptive selections of an individual arm.
noncomputable def highCount {K T : ℕ} (hK : 0<K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b i : Fin K) (r : RewardTape K T) (z : ScoreTape K T) : ℕ :=
  ((Finset.Ico K T).filter fun t => Policy.action hK init rank r z t = i ∧
    mu b - gap mu b i / 2 < Policy.selectedScore hK init rank r z t).card

-- Total regret of low-score adaptive selections whose gap is large.
noncomputable def largeLow {K T : ℕ} (hK : 0<K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (r : RewardTape K T) (z : ScoreTape K T) : ℝ :=
  ∑ t ∈ Finset.Ico K T,
    if largeGap T mu b (Policy.action hK init rank r z t) ∧
      Policy.selectedScore hK init rank r z t ≤ mu b - gap mu b (Policy.action hK init rank r z t) / 2
    then gap mu b (Policy.action hK init rank r z t) else 0

-- The low large-gap contribution, with a constant independent of instance and horizon.
def largeLowClaim : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ) (hK : 0<K), 2 ≤ K → K ≤ T →
  ∀ (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K), uniqueBest mu b →
    (∫ ω : RewardTape K T × ScoreTape K T,
      largeLow hK init rank mu b ω.1 ω.2 ∂experimentLaw mu T) ≤
        C * Real.sqrt ((K:ℝ)*(T:ℝ))

end FrontierRL.MOTS321.Minimax
namespace FrontierRL.MOTS321.Minimax

open Finset

-- Bucket endpoints have ratio eight, so the smaller exponent yields a half-geometric sum.
noncomputable def bucket (y : ℝ) (j : ℕ) : ℝ := (8 : ℝ)^j / y

theorem bucket_pos {y : ℝ} (hy : 0 < y) (j : ℕ) : 0 < bucket y j := by
  unfold bucket
  positivity

theorem bucket_succ (y : ℝ) (j : ℕ) : bucket y (j+1) = 8 * bucket y j := by
  unfold bucket
  rw [pow_succ]
  ring

private theorem halfGeom (J : ℕ) : ∑ j ∈ range J, (1/2 : ℝ)^j ≤ 2 := by
  have h := geom_sum_mul (1/2 : ℝ) J
  have hp := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) J
  nlinarith

private theorem powerEightThird (j : ℕ) : ((8 : ℝ)^j)^(1/3:ℝ) = (2 : ℝ)^j := by
  have he : (8:ℝ) = (2:ℝ)^3 := by norm_num
  rw [he, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [← Real.rpow_natCast ((2:ℝ)^j) 3,
    ← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)^j)]
  norm_num

private theorem eighth_le_half (j : ℕ) : (1/8 : ℝ)^j ≤ (1/2 : ℝ)^j :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem bucket_term {k t y : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hy : 0 < y)
    (j : ℕ) :
    8 * bucket y j * (k / (bucket y j / 2)^2 + t^(1/3:ℝ) * (bucket y j / 2)^(-(4/3):ℝ)) ≤
      32 * (k*y + t^(1/3:ℝ) * y^(1/3:ℝ)) * (1/2 : ℝ)^j := by
  let d : ℝ := bucket y j / 2
  have hd : 0 < d := div_pos (bucket_pos hy j) (by norm_num)
  have hdEq : d = (8:ℝ)^j / (2*y) := by
    unfold d bucket
    ring
  have hbucket : bucket y j = 2*d := by dsimp [d]; ring
  have hfirst : 8 * bucket y j * (k/d^2) = 32 * k*y * (1/8:ℝ)^j := by
    rw [hbucket, hdEq, div_pow]
    have hx : (8 : ℝ)^j ≠ 0 := by positivity
    rw [div_pow]
    field_simp
    ring
  have hpow : d * d^(-(4/3):ℝ) = d^(-(1/3):ℝ) := by
    calc
      _ = d^(1:ℝ) * d^(-(4/3):ℝ) := by rw [Real.rpow_one]
      _ = d^(1 + -(4/3):ℝ) := (Real.rpow_add hd _ _).symm
      _ = _ := by norm_num
  have hthird : d^(-(1/3):ℝ) = (2:ℝ)^(1/3:ℝ) * y^(1/3:ℝ) * (1/2 : ℝ)^j := by
    rw [hdEq, Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
      powerEightThird, Real.mul_rpow (by norm_num) hy.le, inv_div, div_eq_mul_inv, div_pow]
    simp
  have htwo : (2:ℝ)^(1/3:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) (by norm_num : (1/3:ℝ) ≤ 1))
  have hsecond : 8 * bucket y j * (t^(1/3:ℝ) * d^(-(4/3):ℝ)) ≤
      32 * (t^(1/3:ℝ) * y^(1/3:ℝ)) * (1/2 : ℝ)^j := by
    rw [hbucket]
    calc
      _ = 16 * t^(1/3:ℝ) * (d * d^(-(4/3):ℝ)) := by ring
      _ = 16 * t^(1/3:ℝ) * ((2:ℝ)^(1/3:ℝ) * y^(1/3:ℝ) * (1/2 : ℝ)^j) := by rw [hpow,hthird]
      _ = (16 * t^(1/3:ℝ) * y^(1/3:ℝ) * (1/2 : ℝ)^j) * (2:ℝ)^(1/3:ℝ) := by ring
      _ ≤ (16 * t^(1/3:ℝ) * y^(1/3:ℝ) * (1/2 : ℝ)^j) * 2 :=
        mul_le_mul_of_nonneg_left htwo (by positivity)
      _ = _ := by ring
  change 8 * bucket y j * (k / d^2 + t^(1/3:ℝ) * d^(-(4/3):ℝ)) ≤ _
  rw [mul_add, hfirst]
  calc
    _ ≤ 32 * k*y * (1/2:ℝ)^j + 32 * (t^(1/3:ℝ) * y^(1/3:ℝ)) * (1/2 : ℝ)^j := by
      exact add_le_add (mul_le_mul_of_nonneg_left (eighth_le_half j) (by positivity)) hsecond
    _ = _ := by ring

-- The complete finite numerical sum is uniform in the number of gap buckets.
theorem bucket_sum {K T : ℕ} (hK : 0 < K) (hKT : K ≤ T) (J : ℕ) :
    let y := Real.sqrt (budget K T)
    ∑ j ∈ range J, 8 * bucket y j *
      ((K:ℝ) / (bucket y j / 2)^2 + (T:ℝ)^(1/3:ℝ) * (bucket y j / 2)^(-(4/3):ℝ)) ≤
      128 * Real.sqrt ((K:ℝ)*(T:ℝ)) := by
  dsimp only
  let y := Real.sqrt (budget K T)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have ht : 0 < (T:ℝ) := by exact_mod_cast (hK.trans_le hKT)
  have hy : 0 < y := by exact Real.sqrt_pos.2 (div_pos ht hk)
  have hk1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hy_le : y ≤ Real.sqrt (T:ℝ) := by
    apply Real.sqrt_le_sqrt
    unfold budget
    exact (div_le_iff₀ hk).2 (by nlinarith)
  have hprod : (K:ℝ) * y = Real.sqrt ((K:ℝ)*(T:ℝ)) := by
    dsimp [y]
    unfold budget
    rw [Real.sqrt_div ht.le, Real.sqrt_mul hk.le]
    have hs := Real.sq_sqrt hk.le
    have hsk : Real.sqrt (K:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    field_simp
    nlinarith
  have htp : (T:ℝ)^(1/3:ℝ) * y^(1/3:ℝ) ≤ Real.sqrt (T:ℝ) := by
    calc
      _ ≤ (T:ℝ)^(1/3:ℝ) * (Real.sqrt (T:ℝ))^(1/3:ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hy_le (by norm_num)) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        norm_num [Real.sqrt_eq_rpow]
  have htsqrt : Real.sqrt (T:ℝ) ≤ Real.sqrt ((K:ℝ)*(T:ℝ)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  calc
    _ ≤ ∑ j ∈ range J, 32 * ((K:ℝ)*y + (T:ℝ)^(1/3:ℝ) * y^(1/3:ℝ)) * (1/2:ℝ)^j :=
      Finset.sum_le_sum (fun j _ => bucket_term hk.le ht.le hy j)
    _ = 32 * ((K:ℝ)*y + (T:ℝ)^(1/3:ℝ) * y^(1/3:ℝ)) * ∑ j ∈ range J, (1/2:ℝ)^j :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 32 * ((K:ℝ)*y + (T:ℝ)^(1/3:ℝ) * y^(1/3:ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left (halfGeom J) (by positivity)
    _ ≤ _ := by rw [hprod]; linarith [htp.trans htsqrt]

end FrontierRL.MOTS321.Minimax
namespace FrontierRL.MOTS321.Minimax

open MeasureTheory Finset

private theorem gap_nonnegative {K : ℕ} {mu : Fin K → ℝ} {b : Fin K}
    (hb : uniqueBest mu b) (i : Fin K) : 0 ≤ gap mu b i := by
  by_cases hi : i = b
  · simp [gap, hi]
  · exact sub_nonneg.mpr (hb i hi).le

private theorem bucket_index {y g : ℝ} (hy : 0 < y) {J : ℕ}
    (hlarge : 1 ≤ g*y) (hcover : g < bucket y J) :
    ∃ j ∈ range J, bucket y j ≤ g ∧ g < 8*bucket y j := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hlarge (by norm_num : 1 < (8:ℝ))
  have hjJ : j < J := by
    by_contra! h
    have hpow : (8:ℝ)^J ≤ (8:ℝ)^j := pow_le_pow_right₀ (by norm_num) h
    have hcov' := (lt_div_iff₀ hy).mp hcover
    linarith
  refine ⟨j,mem_range.mpr hjJ,(div_le_iff₀ hy).2 hj,?_⟩
  rw [← bucket_succ]
  exact (lt_div_iff₀ hy).2 hj'

private theorem bucket_cover {K : ℕ} {mu : Fin K → ℝ} {b : Fin K} {y : ℝ}
    (hb : uniqueBest mu b) (hy : 0 < y) : ∃ J : ℕ, ∀ i, gap mu b i < bucket y J := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((∑ i, gap mu b i)*y) (by norm_num : 1 < (8:ℝ))
  refine ⟨J,?_⟩
  intro i
  apply (lt_div_iff₀ hy).2
  have hi : gap mu b i ≤ ∑ j, gap mu b j :=
    Finset.single_le_sum (fun j _ => gap_nonnegative hb j) (mem_univ i)
  exact (mul_le_mul_of_nonneg_right hi hy.le).trans_lt hJ

-- Pointwise grouping across all inferior arms at once, on the actual policy trace.
theorem bucket_path_bound {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (r : RewardTape K T) (z : ScoreTape K T)
    (hy : 0 < Real.sqrt (budget K T)) {J : ℕ}
    (hcover : ∀ i, gap mu b i < bucket (Real.sqrt (budget K T)) J) :
    largeLow hK init rank mu b r z ≤ ∑ j ∈ range J,
      8 * bucket (Real.sqrt (budget K T)) j *
      (Policy.lowCount hK init rank mu b (bucket (Real.sqrt (budget K T)) j / 2) r z : ℝ) := by
  classical
  let y := Real.sqrt (budget K T)
  unfold largeLow
  simp only [Policy.lowCount_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  let i := Policy.action hK init rank r z t
  let s := Policy.selectedScore hK init rank r z t
  change (if 1 ≤ gap mu b i*y ∧ s ≤ mu b - gap mu b i/2 then gap mu b i else 0) ≤
    ∑ j ∈ range J, 8*bucket y j * (if i ≠ b ∧ s ≤ mu b - bucket y j/2 then 1 else 0)
  by_cases h : 1 ≤ gap mu b i*y ∧ s ≤ mu b - gap mu b i/2
  · rw [if_pos h]
    have hin : i ≠ b := by
      intro hi
      have hh := h.1
      norm_num [gap,hi] at hh
    obtain ⟨j,hj,hleft,hright⟩ := bucket_index hy h.1 (hcover i)
    have hs : s ≤ mu b - bucket y j / 2 := by linarith [h.2]
    calc
      gap mu b i ≤ 8 * bucket y j := hright.le
      _ = 8 * bucket y j * (if i ≠ b ∧ s ≤ mu b - bucket y j/2 then 1 else 0) := by
        rw [if_pos ⟨hin,hs⟩,mul_one]
      _ ≤ _ := by
        apply Finset.single_le_sum _ hj
        intro l _
        split_ifs
        · simpa using (bucket_pos hy l).le
        · simp
  · rw [if_neg h]
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · simpa using (bucket_pos hy j).le
    · simp

private theorem largeLow_nonneg {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (hb : uniqueBest mu b)
    (r : RewardTape K T) (z : ScoreTape K T) : 0 ≤ largeLow hK init rank mu b r z := by
  classical
  unfold largeLow
  apply Finset.sum_nonneg
  intro t _
  split_ifs
  · exact gap_nonnegative hb _
  · exact le_rfl

private theorem measurable_largeLow {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) :
    Measurable (fun ω : RewardTape K T × ScoreTape K T => largeLow hK init rank mu b ω.1 ω.2) := by
  classical
  unfold largeLow
  apply Finset.measurable_sum
  intro t _
  have ha := Policy.measurable_action hK init rank
    (fun ω : RewardTape K T × ScoreTape K T => ω.1) (fun ω => ω.2) measurable_fst measurable_snd t
  have hg := (measurable_of_countable (gap mu b)).comp ha
  have hs := Policy.measurable_selectedScore hK init rank
    (fun ω : RewardTape K T × ScoreTape K T => ω.1) (fun ω => ω.2) measurable_fst measurable_snd t
  have hlarge : MeasurableSet {ω : RewardTape K T × ScoreTape K T |
      1 ≤ gap mu b (Policy.action hK init rank ω.1 ω.2 t) * Real.sqrt (budget K T)} :=
    measurableSet_le measurable_const (hg.mul_const _)
  have hsmall : MeasurableSet {ω : RewardTape K T × ScoreTape K T |
      Policy.selectedScore hK init rank ω.1 ω.2 t ≤ mu b - gap mu b (Policy.action hK init rank ω.1 ω.2 t) / 2} :=
    measurableSet_le hs (measurable_const.sub (hg.div_const _))
  exact hg.ite (hlarge.inter hsmall) measurable_const

-- Expectation of large-gap low choices is controlled by the sum of joint threshold charges.
theorem bucket_integral_bound {K T : ℕ} (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (hb : uniqueBest mu b)
    (hy : 0 < Real.sqrt (budget K T)) {J : ℕ}
    (hcover : ∀ i, gap mu b i < bucket (Real.sqrt (budget K T)) J) :
    (∫ ω : RewardTape K T × ScoreTape K T, largeLow hK init rank mu b ω.1 ω.2 ∂experimentLaw mu T) ≤
    ∑ j ∈ range J, 8 * bucket (Real.sqrt (budget K T)) j *
      ∫ ω : RewardTape K T × ScoreTape K T,
        (Policy.lowCount hK init rank mu b (bucket (Real.sqrt (budget K T)) j / 2) ω.1 ω.2 : ℝ)
          ∂experimentLaw mu T := by
  let y := Real.sqrt (budget K T)
  let P := experimentLaw mu T
  let F : ℕ → RewardTape K T × ScoreTape K T → ℝ := fun j ω =>
    8 * bucket y j * (Policy.lowCount hK init rank mu b (bucket y j/2) ω.1 ω.2 : ℝ)
  have hFi (j : ℕ) : Integrable (F j) P :=
    (Policy.integrable_lowCount hK init rank mu b (bucket y j/2)
      (fun ω : RewardTape K T × ScoreTape K T => ω.1) (fun ω => ω.2)
      measurable_fst measurable_snd P).const_mul _
  have hsum := integrable_finset_sum (range J) (fun j _ => hFi j)
  have hpath (ω : RewardTape K T × ScoreTape K T) : largeLow hK init rank mu b ω.1 ω.2 ≤
      ∑ j ∈ range J, F j ω :=
    bucket_path_bound hK init rank mu b ω.1 ω.2 hy hcover
  have hI : Integrable (fun ω : RewardTape K T × ScoreTape K T => largeLow hK init rank mu b ω.1 ω.2) P := by
    apply hsum.mono' (measurable_largeLow hK init rank mu b).aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_of_nonneg (largeLow_nonneg hK init rank mu b hb ω.1 ω.2)]
    exact hpath ω
  calc
    _ ≤ ∫ ω, ∑ j ∈ range J, F j ω ∂P := integral_mono hI hsum hpath
    _ = ∑ j ∈ range J, ∫ ω, F j ω ∂P := integral_finset_sum _ (fun j _ => hFi j)
    _ = _ := by apply Finset.sum_congr rfl; intro j _; exact integral_const_mul _ _

-- The exact immutable minimax interface is discharged from the joint low-count bound.
theorem checkedLargeLow : lowBound → largeLowClaim := by
  rintro ⟨C,hC,hbound⟩
  refine ⟨128*C, by positivity, ?_⟩
  intro K T hK hK2 hKT init rank mu b hb
  let y := Real.sqrt (budget K T)
  have hy : 0 < y := by
    apply Real.sqrt_pos.2
    exact div_pos (by exact_mod_cast hK.trans_le hKT) (by exact_mod_cast hK)
  obtain ⟨J,hcover⟩ := bucket_cover hb hy
  let D : ℕ → ℝ := fun j => (K:ℝ)/(bucket y j/2)^2 + (T:ℝ)^(1/3:ℝ) * (bucket y j/2)^(-(4/3):ℝ)
  calc
    _ ≤ ∑ j ∈ range J, 8*bucket y j *
        ∫ ω : RewardTape K T × ScoreTape K T,
          (Policy.lowCount hK init rank mu b (bucket y j / 2) ω.1 ω.2 : ℝ) ∂experimentLaw mu T :=
      bucket_integral_bound hK init rank mu b hb hy hcover
    _ ≤ ∑ j ∈ range J, 8*bucket y j * (C*D j) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (bucket_pos hy j).le)
      exact hbound K T hK hK2 hKT init rank mu b _ (div_pos (bucket_pos hy j) (by norm_num))
    _ = C * ∑ j ∈ range J, 8*bucket y j * D j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ C * (128 * Real.sqrt ((K:ℝ)*(T:ℝ))) :=
      mul_le_mul_of_nonneg_left (bucket_sum hK hKT J) hC.le
    _ = _ := by ring

end FrontierRL.MOTS321.Minimax
namespace FrontierRL.MOTS321.Minimax

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

variable {K T : ℕ}

private theorem centeredEq (mu : Fin K → ℝ) (r : RewardTape K T) (i : Fin K)
    {n : ℕ} (hn : 0 < n) : centeredSum mu r i n = (n:ℝ) * (empirical r i n - mu i) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold centeredSum empirical
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  field_simp

-- Once an arm has enough samples, a large-gap high score forces a reward prefix deviation.
private theorem capLargeDeviation (mu : Fin K → ℝ) (r : RewardTape K T) (b i : Fin K)
    {n : ℕ} (hn : 0 < n) (hm : 0 < budget K T) (hd : 0 < gap mu b i)
    (hlarge : largeGap T mu b i)
    (hcut : 128 * Real.sqrt (budget K T) / gap mu b i ≤ (n:ℝ))
    (z : ℝ) (hhigh : mu b - gap mu b i / 2 < score r i n z) :
    (n:ℝ) * gap mu b i / 4 ≤ centeredSum mu r i n := by
  let d := gap mu b i
  let m := budget K T
  let v := d * Real.sqrt m
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv : 1 ≤ v := hlarge
  have hvpos : 0 < v := by linarith
  have hsq : v^2 = m*d^2 := by
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt hm.le]
    ring
  have hnd : 128 * v ≤ (n:ℝ)*d^2 := by
    have h := (div_le_iff₀ hd).mp hcut
    have h' := mul_le_mul_of_nonneg_right h hd.le
    change 128 * Real.sqrt m * d ≤ (n:ℝ) * d * d at h'
    dsimp [v]
    nlinarith
  have hnsmall : 1 ≤ (n:ℝ)*d^2 := by linarith
  have hratio : m / (n:ℝ) ≤ m*d^2 := by
    apply (div_le_iff₀ hn').mpr
    calc
      m = m * 1 := by ring
      _ ≤ m * ((n:ℝ)*d^2) := mul_le_mul_of_nonneg_left hnsmall hm.le
      _ = _ := by ring
  have hlog : logPos (m/(n:ℝ)) ≤ 2*v := by
    unfold logPos
    apply max_le (by positivity)
    calc
      Real.log (m/(n:ℝ)) ≤ Real.log (m*d^2) := Real.log_le_log (by positivity) hratio
      _ = 2 * Real.log v := by rw [← hsq, Real.log_pow]; norm_num
      _ ≤ 2*v := by linarith [Real.log_le_sub_one_of_pos hvpos]
  have hroot : Real.sqrt (4/(n:ℝ) * logPos (m/(n:ℝ))) ≤ d/4 := by
    apply Real.sqrt_le_left (by positivity : 0 ≤ d/4) |>.2
    calc
      _ ≤ 4/(n:ℝ)*(2*v) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (d/4)^2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hn']
        nlinarith
  have hcap : mu b - d/2 < empirical r i n + d/4 := by
    exact hhigh.trans_le ((min_le_right _ _).trans (add_le_add_left hroot _))
  have herr : d/4 ≤ empirical r i n - mu i := by
    change mu b - (mu b - mu i)/2 < empirical r i n + (mu b - mu i)/4 at hcap
    change (mu b - mu i)/4 ≤ _
    linarith
  rw [centeredEq mu r i hn]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left herr hn'.le

-- The positive-prefix exponential sum is bounded by the reciprocal decay parameter.
private theorem expSumBound (x : ℝ) (hx : 0 < x) (T : ℕ) :
    ∑ n ∈ Finset.Icc 1 T, Real.exp (-(n:ℝ)*x) ≤ 1/x := by
  have hs (n : ℕ) : x * (∑ j ∈ Finset.Icc 1 n, Real.exp (-(j:ℝ)*x)) ≤
      1 - Real.exp (-(n:ℝ)*x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add]
      have hstep := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
        (Real.exp_nonneg (-(n+1:ℕ)*x))
      rw [← Real.exp_add] at hstep
      have heq : x + -(↑(n+1) : ℝ)*x = -(n:ℝ)*x := by push_cast; ring
      rw [heq] at hstep
      push_cast at *
      linarith
  apply (le_div_iff₀ hx).2
  rw [mul_comm]
  linarith [hs T, Real.exp_nonneg (-(T:ℝ)*x)]

private noncomputable def badPrefix (mu : Fin K → ℝ) (b i : Fin K) (r : RewardTape K T) : Finset ℕ :=
  (Finset.Icc 1 T).filter (fun n => (n:ℝ) * gap mu b i / 4 ≤ centeredSum mu r i n)

private theorem highCountPath (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b i : Fin K) (r : RewardTape K T) (z : ScoreTape K T)
    (hm : 0 < budget K T) (hd : 0 < gap mu b i) (hlarge : largeGap T mu b i) :
    highCount hK init rank mu b i r z ≤
      ⌈128 * Real.sqrt (budget K T) / gap mu b i⌉₊ + (badPrefix mu b i r).card := by
  let M := ⌈128 * Real.sqrt (budget K T) / gap mu b i⌉₊
  let s := (Finset.Ico K T).filter fun t => Policy.action hK init rank r z t = i ∧
    mu b - gap mu b i / 2 < Policy.selectedScore hK init rank r z t
  have hmaps : Set.MapsTo (fun t => Policy.counts hK init rank r z t i) (↑s : Set ℕ)
      (↑(Finset.range M ∪ badPrefix mu b i r) : Set ℕ) := by
    intro t ht
    have hmem := Finset.mem_filter.mp ht
    have hact := hmem.2.1
    have hscore := hmem.2.2
    have ht' := Finset.mem_Ico.mp hmem.1
    let n := Policy.counts hK init rank r z t i
    have hn : 0 < n := Policy.counts_pos hK init rank r z ht'.1 i
    have hnT : n ≤ T := (Policy.counts_le_clock hK init rank r z t i).trans ht'.2.le
    change n ∈ (Finset.range M ∪ badPrefix mu b i r)
    by_cases hsmall : n < M
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsmall)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hn,hnT⟩, ?_⟩
      have hcut : 128 * Real.sqrt (budget K T) / gap mu b i ≤ (n:ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (not_lt.mp hsmall))
      have hhigh : mu b - gap mu b i/2 < score r i n (scoreAt z t i) := by
        simpa [Policy.selectedScore, hact, n] using hscore
      exact capLargeDeviation mu r b i hn hm hd hlarge hcut _ hhigh
  have hinj : Set.InjOn (fun t => Policy.counts hK init rank r z t i) (↑s : Set ℕ) :=
    (Policy.counts_selected_injective hK init rank r z i).mono
      (fun _ ht => (Finset.mem_filter.mp ht).2.1)
  change s.card ≤ M + _
  calc
    _ ≤ (Finset.range M ∪ badPrefix mu b i r).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ (Finset.range M).card + (badPrefix mu b i r).card := Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_range]

private theorem highCountMeasurable (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b i : Fin K) :
    Measurable (fun ω : RewardTape K T × ScoreTape K T => highCount hK init rank mu b i ω.1 ω.2) := by
  unfold highCount
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.measurable_sum
  intro t _
  have ha := Policy.measurable_action hK init rank Prod.fst Prod.snd
    (measurable_fst : Measurable (Prod.fst : RewardTape K T × ScoreTape K T → _)) measurable_snd t
  have hs := Policy.measurable_selectedScore hK init rank Prod.fst Prod.snd
    (measurable_fst : Measurable (Prod.fst : RewardTape K T × ScoreTape K T → _)) measurable_snd t
  have hac : MeasurableSet {ω : RewardTape K T × ScoreTape K T |
      Policy.action hK init rank ω.1 ω.2 t = i} := ha (measurableSet_singleton i)
  exact measurable_const.ite (hac.inter
    (measurableSet_lt measurable_const hs)) measurable_const

-- High selections of one large-gap arm contribute at most its gap plus a universal scale.
theorem checkedHighBound (hK : 0<K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ)
    (b i : Fin K) (hT : K ≤ T) (hd : 0 < gap mu b i) (hlarge : largeGap T mu b i) :
    gap mu b i * (∫ ω : RewardTape K T × ScoreTape K T,
        (highCount hK init rank mu b i ω.1 ω.2 : ℝ) ∂experimentLaw mu T) ≤
      gap mu b i + 160 * Real.sqrt (budget K T) := by
  let d := gap mu b i
  let m := budget K T
  let M := ⌈128 * Real.sqrt m / d⌉₊
  let R := RewardTape K T × ScoreTape K T
  let P := experimentLaw mu T
  haveI : IsProbabilityMeasure P := experimentLaw_probability mu T
  have hTpos : 0 < T := hK.trans_le hT
  have hm : 0 < m := by dsimp [m, budget]; positivity
  let B (n : ℕ) : Set R := {ω | (n:ℝ)*d/4 ≤ centeredSum mu ω.1 i n}
  have hBm (n : ℕ) : MeasurableSet (B n) := measurableSet_le measurable_const
    ((Gaussian.checkedCenteredMeasurable mu T i n).comp measurable_fst)
  have hhighMeas : Measurable (fun ω : R => (highCount hK init rank mu b i ω.1 ω.2 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (highCountMeasurable hK init rank mu b i)
  have hhighInt : Integrable (fun ω : R => (highCount hK init rank mu b i ω.1 ω.2 : ℝ)) P := by
    apply (integrable_const (μ := P) (T:ℝ)).mono' hhighMeas.aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (show (Finset.Ico K T).card ≤ T by simp)
  have hbadEq (ω : R) : (badPrefix mu b i ω.1).card = ∑ n ∈ Finset.Icc 1 T,
      if ω ∈ B n then (1:ℕ) else 0 := by
    unfold badPrefix
    rw [Finset.card_filter]
    rfl
  let f (n : ℕ) := (B n).indicator (fun _ : R => (1:ℝ))
  have hf (n : ℕ) : Integrable (f n) P := (integrable_const (μ := P) (1:ℝ)).indicator (hBm n)
  have hsumI : Integrable (fun ω : R => ∑ n ∈ Finset.Icc 1 T, f n ω) P :=
    integrable_finset_sum _ (fun i _ => hf i)
  have hpath (ω : R) : (highCount hK init rank mu b i ω.1 ω.2 : ℝ) ≤
      (M:ℝ) + ∑ n ∈ Finset.Icc 1 T, f n ω := by
    have hn := highCountPath hK init rank mu b i ω.1 ω.2 hm hd hlarge
    rw [hbadEq ω] at hn
    have hcast : (↑(∑ n ∈ Finset.Icc 1 T, if ω ∈ B n then (1:ℕ) else 0) : ℝ) =
        ∑ n ∈ Finset.Icc 1 T, f n ω := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hω : ω ∈ B n <;> simp [f, hω]
    have hn' : (highCount hK init rank mu b i ω.1 ω.2 : ℝ) ≤ (M:ℝ) +
        (↑(∑ n ∈ Finset.Icc 1 T, if ω ∈ B n then (1:ℕ) else 0) : ℝ) := by exact_mod_cast hn
    rwa [hcast] at hn'
  have hcharge (n : ℕ) (hn : n ∈ Finset.Icc 1 T) :
      (∫ ω : R, f n ω ∂P) ≤ Real.exp (-(n:ℝ)*d^2/32) := by
    change (∫ ω : R, (B n).indicator (1 : R → ℝ) ω ∂P) ≤ _
    rw [integral_indicator_one (hBm n)]
    let C : Set (RewardTape K T) := {r | (n:ℝ)*d/4 ≤ centeredSum mu r i n}
    have hC : MeasurableSet C := measurableSet_le measurable_const
      (Gaussian.checkedCenteredMeasurable mu T i n)
    have hmap : Measure.map (Prod.fst : R → RewardTape K T) P = rewardLaw mu T := by
      dsimp only [P, experimentLaw]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have heq : P.real (B n) = (rewardLaw mu T).real C := by
      unfold Measure.real
      change (P (Prod.fst ⁻¹' C)).toReal = _
      rw [← Measure.map_apply measurable_fst hC, hmap]
    rw [heq]
    have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnT := (Finset.mem_Icc.mp hn).2
    calc
      _ ≤ Real.exp (-(((n:ℝ)*d/4)^2/(2*(n:ℝ)))) :=
        Gaussian.checkedGaussianUpper mu T i n hn' hnT _ (by positivity)
      _ = _ := by congr 1; field_simp; ring
  have hsumLe : ∑ n ∈ Finset.Icc 1 T, (∫ ω : R, f n ω ∂P) ≤ 32/d^2 := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 T, Real.exp (-(n:ℝ)*d^2/32) := Finset.sum_le_sum hcharge
      _ = ∑ n ∈ Finset.Icc 1 T, Real.exp (-(n:ℝ)*(d^2/32)) := by
        apply Finset.sum_congr rfl
        intro n _
        congr 1
        ring
      _ ≤ 1/(d^2/32) := expSumBound _ (by positivity) T
      _ = _ := by ring
  have hI : (∫ ω : R, (highCount hK init rank mu b i ω.1 ω.2 : ℝ) ∂P) ≤
      (M:ℝ) + 32/d^2 := by
    calc
      _ ≤ ∫ ω : R, (M:ℝ) + ∑ n ∈ Finset.Icc 1 T, f n ω ∂P :=
        integral_mono hhighInt ((integrable_const _).add hsumI) hpath
      _ = (M:ℝ) + ∑ n ∈ Finset.Icc 1 T, (∫ ω : R, f n ω ∂P) := by
        rw [integral_add (integrable_const _) hsumI, integral_const, integral_finset_sum _ (fun n _ => hf n)]
        simp
      _ ≤ _ := add_le_add_left hsumLe _
  have hceil : (M:ℝ) ≤ 128*Real.sqrt m/d+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 128*Real.sqrt m/d)).le
  have hδinv : 1/d ≤ Real.sqrt m := by
    apply (div_le_iff₀ hd).mpr
    simpa [mul_comm] using hlarge
  calc
    _ ≤ d * ((M:ℝ) + 32/d^2) := mul_le_mul_of_nonneg_left hI hd.le
    _ ≤ d * (128*Real.sqrt m/d + 1 + 32/d^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hceil _) hd.le
    _ = d + 128*Real.sqrt m + 32*(1/d) := by
      have hd' : d ≠ 0 := ne_of_gt hd
      field_simp [hd']
      ring
    _ ≤ d + 160*Real.sqrt m := by linarith

end FrontierRL.MOTS321.Minimax
namespace FrontierRL.MOTS321.Minimax

open Finset MeasureTheory Set

variable {K T : ℕ}

private theorem gapNonneg (mu : Fin K → ℝ) (b : Fin K) (hb : uniqueBest mu b) (i : Fin K) :
    0 ≤ gap mu b i := by
  by_cases hi : i = b
  · simp [gap, hi]
  · exact sub_nonneg.mpr (hb i hi).le

private theorem countsRegret (hK : 0<K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ)
    (b : Fin K) (r : RewardTape K T) (z : ScoreTape K T) (t : ℕ) (ht : K ≤ t) :
    (∑ i, gap mu b i * (Policy.counts hK init rank r z t i : ℝ)) =
      (∑ i, gap mu b i) + ∑ u ∈ Finset.Ico K t, gap mu b (Policy.action hK init rank r z u) := by
  induction t, ht using Nat.le_induction with
  | base => simp [Policy.counts_after_init]
  | succ t ht ih =>
    simp only [Policy.counts_step, Nat.cast_add, mul_add, Finset.sum_add_distrib, ih]
    rw [Finset.sum_Ico_succ_top ht]
    have heq : (∑ i, gap mu b i * (↑(if i = Policy.action hK init rank r z t then (1:ℕ) else 0) : ℝ)) =
        gap mu b (Policy.action hK init rank r z t) := by
      simp [apply_ite (fun n : ℕ => (n:ℝ)), mul_ite]
    rw [heq, add_assoc]

private noncomputable def chargeHigh (hK : 0<K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ)
    (b : Fin K) (r : RewardTape K T) (z : ScoreTape K T) (i : Fin K) (t : ℕ) : ℝ :=
  if Policy.action hK init rank r z t = i ∧
    mu b - gap mu b i / 2 < Policy.selectedScore hK init rank r z t then gap mu b i else 0

private theorem highCountEq (hK : 0<K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ)
    (b i : Fin K) (r : RewardTape K T) (z : ScoreTape K T) :
    (∑ t ∈ Finset.Ico K T, chargeHigh hK init rank mu b r z i t) =
      gap mu b i * (highCount hK init rank mu b i r z : ℝ) := by
  unfold highCount chargeHigh
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

private theorem scaleIdentities (hK : 0<K) (hTpos : 0<T) :
    (K:ℝ)*Real.sqrt (budget K T) = Real.sqrt ((K:ℝ)*(T:ℝ)) ∧
    (T:ℝ)/Real.sqrt (budget K T) = Real.sqrt ((K:ℝ)*(T:ℝ)) := by
  have hk : (0:ℝ)< K := by exact_mod_cast hK
  have ht : (0:ℝ)< T := by exact_mod_cast hTpos
  have hm : 0 < budget K T := by unfold budget; positivity
  have hroot : 0 < Real.sqrt (budget K T) := Real.sqrt_pos.2 hm
  have hprod : (K:ℝ) * (Real.sqrt (budget K T))^2 = T := by
    rw [Real.sq_sqrt hm.le]
    unfold budget
    field_simp
  have heq : (K:ℝ)*Real.sqrt (budget K T) = Real.sqrt ((K:ℝ)*(T:ℝ)) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [congrArg (fun x : ℝ => (K:ℝ)*x) hprod]
  refine ⟨heq, ?_⟩
  rw [← heq, div_eq_iff hroot.ne']
  nlinarith

private theorem pathBound (hK : 0<K) (hT : K≤T) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ)
    (b : Fin K) (hb : uniqueBest mu b) (r : RewardTape K T) (z : ScoreTape K T) :
    (∑ i, gap mu b i * (Policy.counts hK init rank r z T i : ℝ)) ≤
      (∑ i, gap mu b i) + Real.sqrt ((K:ℝ)*(T:ℝ)) +
      (∑ i ∈ Finset.univ.filter (largeGap T mu b),
       gap mu b i * (highCount hK init rank mu b i r z : ℝ)) +
         largeLow hK init rank mu b r z := by
  let A := Finset.univ.filter (largeGap T mu b)
  let H := chargeHigh hK init rank mu b r z
  let a := Policy.action hK init rank r z
  let sc := Policy.selectedScore hK init rank r z
  let L (t : ℕ) := if largeGap T mu b (a t) ∧ sc t ≤ mu b - gap mu b (a t)/2
      then gap mu b (a t) else 0
  let m := Real.sqrt (budget K T)
  have hTpos : 0<T := hK.trans_le hT
  have hm : 0 < m := by dsimp [m, budget]; positivity
  have hstep (t : ℕ) : gap mu b (a t) ≤ 1/m + (∑ i ∈ A, H i t) + L t := by
    have Hnn (i : Fin K) : 0 ≤ H i t := by dsimp [H, chargeHigh]; split_ifs <;> simp [gapNonneg mu b hb]
    have hsum : 0 ≤ ∑ i ∈ A, H i t := Finset.sum_nonneg (fun i _ => Hnn i)
    have hone : 0 ≤ 1/m := by positivity
    by_cases hlarge : largeGap T mu b (a t)
    · by_cases hlo : sc t ≤ mu b - gap mu b (a t)/2
      · dsimp only [L]
        rw [if_pos ⟨hlarge,hlo⟩]
        linarith
      · have haA : a t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlarge⟩
        have hsingle := Finset.single_le_sum (fun i (_ : i ∈ A) => Hnn i) haA
        have hH : H (a t) t = gap mu b (a t) := by
          dsimp only [H, chargeHigh, a, sc] at *
          rw [if_pos ⟨rfl,lt_of_not_ge hlo⟩]
        have hL : L t = 0 := by simp [L, hlo]
        rw [hH] at hsingle
        rw [hL]
        linarith
    · have hc : gap mu b (a t) ≤ 1/m := (le_div_iff₀ hm).mpr (le_of_lt (not_le.mp hlarge))
      have hL : L t = 0 := by simp [L, hlarge]
      rw [hL]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.Ico K T) (fun t _ => hstep t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at hsum
  have hc : (↑(Finset.Ico K T).card : ℝ) * (1/m) ≤ Real.sqrt ((K:ℝ)*(T:ℝ)) := by
    calc
      _ ≤ (T:ℝ) * (1/m) := mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.Ico K T).card ≤ T by simp)) (by positivity)
      _ = _ := by rw [mul_one_div]; exact (scaleIdentities hK hTpos).2
  have heq (i : Fin K) : ∑ t ∈ Finset.Ico K T, H i t = gap mu b i * (highCount hK init rank mu b i r z : ℝ) :=
    highCountEq hK init rank mu b i r z
  simp only [heq] at hsum
  change (∑ t ∈ Finset.Ico K T, gap mu b (a t)) ≤
    (↑(Finset.Ico K T).card : ℝ) * (1/m) +
      (∑ i ∈ A, gap mu b i * (highCount hK init rank mu b i r z : ℝ)) +
      largeLow hK init rank mu b r z at hsum
  rw [countsRegret hK init rank mu b r z T hT]
  change (∑ i, gap mu b i) + _ ≤ (∑ i, gap mu b i) + _ + (∑ i ∈ A, _) + _
  linarith

private theorem highCountIntegrable (hK : 0<K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b i : Fin K) : Integrable (fun ω : RewardTape K T × ScoreTape K T =>
      (highCount hK init rank mu b i ω.1 ω.2 : ℝ)) (experimentLaw mu T) := by
  apply (integrable_const (μ := experimentLaw mu T) (T:ℝ)).mono'
  · exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      (highCountMeasurable hK init rank mu b i)).aestronglyMeasurable
  · apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (show (Finset.Ico K T).card ≤ T by simp)

private theorem largeLowIntegrable (hK : 0<K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (hb : uniqueBest mu b) :
    Integrable (fun ω : RewardTape K T × ScoreTape K T => largeLow hK init rank mu b ω.1 ω.2)
      (experimentLaw mu T) := by
  let R := RewardTape K T × ScoreTape K T
  let P := experimentLaw mu T
  unfold largeLow
  apply integrable_finset_sum
  intro t _
  let a (ω : R) := Policy.action hK init rank ω.1 ω.2 t
  let g (ω : R) := gap mu b (a ω)
  let sc (ω : R) := Policy.selectedScore hK init rank ω.1 ω.2 t
  let c (ω : R) := largeGap T mu b (a ω) ∧ sc ω ≤ mu b - g ω/2
  have ha : Measurable a := Policy.measurable_action hK init rank _ _ measurable_fst measurable_snd t
  have hg : Measurable g := (measurable_of_countable (gap mu b)).comp ha
  have hsc : Measurable sc := Policy.measurable_selectedScore hK init rank _ _ measurable_fst measurable_snd t
  have hc : MeasurableSet {ω | c ω} := (measurableSet_le measurable_const (hg.mul_const _)).inter
    (measurableSet_le hsc (measurable_const.sub (hg.div_const _)))
  change Integrable (fun ω : R => if c ω then g ω else 0) P
  apply (integrable_const (μ := P) (∑ i, gap mu b i)).mono'
  · exact (hg.ite hc measurable_const).aestronglyMeasurable
  · apply ae_of_all
    intro ω
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (gapNonneg mu b hb _)]
      exact Finset.single_le_sum (fun i _ => gapNonneg mu b hb i) (Finset.mem_univ _)
    · simp only [norm_zero]
      exact Finset.sum_nonneg (fun i _ => gapNonneg mu b hb i)

-- The high-score and small-gap estimates close minimax once the large low-score estimate holds.
theorem checkedMinimaxFromLargeLow (hLow : largeLowClaim) : Policy.minimaxClaim := by
  obtain ⟨C, hC, hLow⟩ := hLow
  refine ⟨C+163, by positivity, ?_⟩
  intro K T hK hK2 hT init rank mu b hb
  let R := RewardTape K T × ScoreTape K T
  let P := experimentLaw mu T
  haveI : IsProbabilityMeasure P := experimentLaw_probability mu T
  let A := Finset.univ.filter (largeGap T mu b)
  let S := ∑ i, gap mu b i
  let B := Real.sqrt ((K:ℝ)*(T:ℝ))
  let m := Real.sqrt (budget K T)
  let Rg (ω : R) := ∑ i, gap mu b i * (Policy.counts hK init rank ω.1 ω.2 T i : ℝ)
  let H (i : Fin K) (ω : R) := gap mu b i * (highCount hK init rank mu b i ω.1 ω.2 : ℝ)
  let L (ω : R) := largeLow hK init rank mu b ω.1 ω.2
  have hTpos : 0<T := hK.trans_le hT
  have hm : 0 < m := by dsimp [m, budget]; positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => gapNonneg mu b hb i)
  have hKscale : (K:ℝ)*m = B := (scaleIdentities hK hTpos).1
  have hRgI (i : Fin K) : Integrable (fun ω : R => gap mu b i * (Policy.counts hK init rank ω.1 ω.2 T i : ℝ)) P :=
    (Policy.integrable_counts hK init rank _ _ measurable_fst measurable_snd P T i).const_mul _
  have hRg : Integrable Rg P := integrable_finset_sum _ (fun i _ => hRgI i)
  have hHi (i : Fin K) : Integrable (H i) P := (highCountIntegrable hK init rank mu b i).const_mul _
  have hH : Integrable (fun ω : R => ∑ i ∈ A, H i ω) P := integrable_finset_sum _ (fun i _ => hHi i)
  have hL : Integrable L P := largeLowIntegrable hK init rank mu b hb
  have hReg : Policy.regret hK init rank mu T b = ∫ ω : R, Rg ω ∂P := by
    unfold Policy.regret Policy.countMean
    unfold Rg
    rw [integral_finset_sum _ (fun i _ => hRgI i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
  have hsum : (∑ i ∈ A, ∫ ω : R, H i ω ∂P) ≤ S+160*B := by
    have haux (i : Fin K) (hi : i ∈ A) : (∫ ω : R, H i ω ∂P) ≤ gap mu b i + 160*m := by
      have hlarge := (Finset.mem_filter.mp hi).2
      have hd : 0 < gap mu b i := by
        by_contra! hd
        have hn := mul_nonpos_of_nonpos_of_nonneg hd hm.le
        change 1 ≤ gap mu b i * m at hlarge
        linarith
      unfold H
      rw [integral_const_mul]
      exact checkedHighBound hK init rank mu b i hT hd hlarge
    calc
      _ ≤ ∑ i ∈ A, (gap mu b i + 160*m) := Finset.sum_le_sum haux
      _ = (∑ i ∈ A, gap mu b i) + (A.card:ℝ)*(160*m) := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ S + (K:ℝ)*(160*m) := add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => gapNonneg mu b hb i))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show A.card ≤ K from (Finset.card_filter_le _ _).trans (by simp))) (by positivity))
      _ = S+160*B := by rw [← hKscale]; ring
  have hLowB : (∫ ω : R, L ω ∂P) ≤ C*B := hLow K T hK hK2 hT init rank mu b hb
  have hbound : Policy.regret hK init rank mu T b ≤ S+B+(S+160*B)+C*B := by
    rw [hReg]
    calc
      _ ≤ ∫ ω : R, S+B+(∑ i ∈ A, H i ω)+L ω ∂P :=
        integral_mono hRg (((integrable_const _).add hH).add hL)
          (fun ω => pathBound hK hT init rank mu b hb ω.1 ω.2)
      _ = S+B+(∑ i ∈ A, ∫ ω : R, H i ω ∂P)+(∫ ω : R, L ω ∂P) := by
        have hI : Integrable (fun ω : R => S+B+∑ i ∈ A, H i ω) P :=
          (integrable_const _).add hH
        have e1 := integral_add hI hL
        change (∫ ω : R, S+B+(∑ i ∈ A, H i ω)+L ω ∂P) =
          (∫ ω : R, S+B+(∑ i ∈ A, H i ω) ∂P)+(∫ ω : R, L ω ∂P) at e1
        rw [e1, integral_add (integrable_const _) hH,
          integral_finset_sum _ (fun i _ => hHi i), integral_const]
        simp
      _ ≤ _ := by linarith
  change Policy.regret hK init rank mu T b ≤ (C+163)*(B+S)
  nlinarith

end FrontierRL.MOTS321.Minimax
namespace FrontierRL.MOTS321.Minimax

-- The finite-law minimax regret conclusion follows from the uniform low-count estimate.
theorem checkedMinimax (hlow : lowBound) : Policy.minimaxClaim :=
  checkedMinimaxFromLargeLow (checkedLargeLow hlow)

end FrontierRL.MOTS321.Minimax
namespace FrontierRL.MOTS321.Fixed

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

-- Geometric majorant for the width-h negative-score intervals.
theorem linear_exp_bound {h : ℝ} (hh : 0 < h) (k : ℕ) :
    1 + ((k:ℝ) + 1)*h ≤ (1+h+2/h) * Real.exp ((k:ℝ)*h^2/2) := by
  let y := (k:ℝ)*h^2/2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have h₁ : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr hy
  have h₂ : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+h by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2/h by positivity)
  have he : (2/h)*y = (k:ℝ)*h := by dsimp [y]; field_simp
  rw [he] at h₄
  dsimp [y] at *
  nlinarith

noncomputable def negativeWeight (C h : ℝ) (k : ℕ) : ℝ :=
  C * (1+h+2/h) * Real.exp ((((k:ℝ)+1)*h)^2/2 + (k:ℝ)*h^2/2)

theorem negativeWeight_nonneg {C h : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (k : ℕ) :
    0 ≤ negativeWeight C h k := by unfold negativeWeight; positivity

theorem negativeWeight_tail {C h η : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (hη : 2*h ≤ η)
    (k : ℕ) : negativeWeight C h k * Real.exp (-(η+(k:ℝ)*h)^2/2) ≤
      (C*(1+h+2/h)*Real.exp (h^2/2)*Real.exp (-η^2/2)) *
        (Real.exp (-h^2/2))^k := by
  unfold negativeWeight
  rw [mul_assoc (C * (1+h+2/h)),← Real.exp_add,← Real.exp_nat_mul]
  rw [mul_assoc (C * (1+h+2/h)),mul_assoc (C * (1+h+2/h)),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hn := mul_nonneg hk (mul_nonneg hh.le (sub_nonneg.mpr hη))
  nlinarith

-- Auxiliary expectation bound stated for an arbitrary real statistic with a
-- one-sided standard Gaussian Chernoff bound, with the score-tail inequalities
-- as explicit hypotheses. Its application to actual Cdf.w discharges them.
theorem checkedShiftedFirstMoment (W : ℝ → ℝ)
    (hWpos : ∀ x, 0 ≤ x → W x ≤ 2 * Real.exp (-(x^2)/2))
    (C : ℝ) (hC : 0 < C)
    (hWneg : ∀ x, 0 ≤ x → W (-x) ≤ C * (1+x) * Real.exp (x^2/2))
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z)
    (htail : ∀ u : ℝ, 0 ≤ u → P.real {ω | u ≤ -Z ω} ≤ Real.exp (-(u^2)/2))
    (h η : ℝ) (hh : 0 < h) (hη : 2*h ≤ η) :
    (∫⁻ ω, ENNReal.ofReal (W (η+Z ω)) ∂P) ≤
      ENNReal.ofReal (4*Real.exp (-η^2/8) +
        C*(1+h+2/h)*Real.exp (h^2/2)/(1-Real.exp (-h^2/2))*Real.exp (-η^2/2)) := by
  have hη₀ : 0 ≤ η := by linarith
  let B (k : ℕ) : Set Ω := {ω | η+(k:ℝ)*h ≤ -Z ω}
  have hB (k : ℕ) : MeasurableSet (B k) := measurableSet_le measurable_const hZ.neg
  let A : Set Ω := {ω | η/2 ≤ -Z ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hZ.neg
  let term (k : ℕ) : Ω → ℝ≥0∞ := (B k).indicator
    (fun _ => ENNReal.ofReal (negativeWeight C h k))
  let middle : Ω → ℝ≥0∞ := A.indicator (fun _ => 2)
  let first : ℝ≥0∞ := ENNReal.ofReal (2*Real.exp (-η^2/8))
  have hdom (ω : Ω) : ENNReal.ofReal (W (η+Z ω)) ≤
      first + middle ω + ∑' k, term k ω := by
    by_cases hp : 0 ≤ η+Z ω
    · by_cases hg : η/2 ≤ η+Z ω
      · have h := hWpos (η+Z ω) hp
        have hex : Real.exp (-((η+Z ω)^2)/2) ≤ Real.exp (-η^2/8) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ η+Z ω+η/2 by linarith)]
        exact (ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left hex (by norm_num)))).trans
          (by dsimp [first]; exact (le_add_right le_rfl).trans (le_add_right le_rfl))
      · have hmem : ω ∈ A := by dsimp [A]; push_neg at hg; linarith
        have hw := hWpos (η+Z ω) hp
        have hex : Real.exp (-((η+Z ω)^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (η+Z ω)])
        have hW₂ : W (η+Z ω) ≤ 2 := hw.trans (by linarith)
        have h₂ : ENNReal.ofReal (W (η+Z ω)) ≤ 2 := by exact_mod_cast ENNReal.ofReal_le_ofReal hW₂
        have hh₂ : middle ω = 2 := Set.indicator_of_mem hmem _
        rw [hh₂]
        exact h₂.trans ((le_add_left le_rfl).trans (le_add_right le_rfl))
    · let y := -(η+Z ω)
      have hy : 0 < y := by dsimp [y]; linarith
      let k := ⌊y/h⌋₊
      have hfloor : (k:ℝ) ≤ y/h := Nat.floor_le (by positivity)
      have hceil : y/h < (k:ℝ)+1 := Nat.lt_floor_add_one _
      have hlow : (k:ℝ)*h ≤ y := (le_div_iff₀ hh).mp hfloor
      have hhigh : y < ((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp hceil
      have hmem : ω ∈ B k := by dsimp [B,y] at *; linarith
      have hneg := hWneg y hy.le
      have heq : -y = η+Z ω := by dsimp [y]; ring
      rw [heq] at hneg
      have hbound : W (η+Z ω) ≤ negativeWeight C h k := by
        unfold negativeWeight
        let x := ((k:ℝ)+1)*h
        have hx : 0 ≤ x := by dsimp [x]; positivity
        have hlin := linear_exp_bound hh k
        have hex : Real.exp (y^2/2) ≤ Real.exp (x^2/2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr hhigh.le) (show 0 ≤ x+y by linarith)]
        have h₁ : W (η+Z ω) ≤ C*(1+x)*Real.exp (x^2/2) := hneg.trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hhigh.le]) hC.le) hex
            (Real.exp_pos _).le (by positivity))
        refine h₁.trans ?_
        calc
          C*(1+x)*Real.exp (x^2/2) ≤
              C*((1+h+2/h)*Real.exp ((k:ℝ)*h^2/2))*Real.exp (x^2/2) := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hC.le)
                  (Real.exp_pos _).le
          _ = _ := by dsimp [x]; rw [Real.exp_add]; ring
      have ht : ENNReal.ofReal (W (η+Z ω)) ≤ term k ω := by
        rw [show term k ω = ENNReal.ofReal (negativeWeight C h k) from Set.indicator_of_mem hmem _]
        exact ENNReal.ofReal_le_ofReal hbound
      exact ht.trans ((ENNReal.le_tsum k).trans (le_add_left le_rfl))
  refine (lintegral_mono hdom).trans ?_
  have hm : Measurable middle := measurable_const.indicator hA
  have ht (k : ℕ) : Measurable (term k) := measurable_const.indicator (hB k)
  rw [lintegral_add_left (measurable_const.add hm),lintegral_add_left measurable_const,
    lintegral_const,measure_univ, mul_one,lintegral_tsum (fun k => (ht k).aemeasurable)]
  have hmiddle : ∫⁻ ω, middle ω ∂P ≤ ENNReal.ofReal (2*Real.exp (-η^2/8)) := by
    rw [show (∫⁻ ω, middle ω ∂P) = 2*P A from lintegral_indicator_const hA 2]
    rw [← ofReal_measureReal (μ := P) (s := A)]
    have ha := htail (η/2) (by positivity)
    have heq : -(η/2)^2/2 = -η^2/8 := by ring
    rw [heq] at ha
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hterms (k : ℕ) : ∫⁻ ω, term k ω ∂P ≤
      ENNReal.ofReal ((C*(1+h+2/h)*Real.exp (h^2/2)*Real.exp (-η^2/2)) *
        (Real.exp (-h^2/2))^k) := by
    rw [show (∫⁻ ω, term k ω ∂P) = ENNReal.ofReal (negativeWeight C h k)*P (B k)
      from lintegral_indicator_const (hB k) _]
    rw [← ofReal_measureReal (μ := P) (s := B k),← ENNReal.ofReal_mul (negativeWeight_nonneg hC.le hh k)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (htail _ (by positivity)) (negativeWeight_nonneg hC.le hh k)).trans ?_
    exact negativeWeight_tail hC.le hh hη k
  refine add_le_add (add_le_add_left hmiddle _) (ENNReal.tsum_le_tsum hterms) |>.trans ?_
  dsimp [first]
  have hq : Real.exp (-h^2/2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hh])
  have hq₀ : 0 ≤ Real.exp (-h^2/2) := (Real.exp_pos _).le
  let D := C*(1+h+2/h)*Real.exp (h^2/2)*Real.exp (-η^2/2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : Summable (fun k : ℕ => D * (Real.exp (-h^2/2))^k) :=
    (summable_geometric_of_lt_one hq₀ hq).mul_left D
  have heq : (∑' k : ℕ, D * (Real.exp (-h^2/2))^k) = D / (1-Real.exp (-h^2/2)) := by
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hD (pow_nonneg hq₀ k)) hs,heq]
  have hden : 0 < 1-Real.exp (-h^2/2) := sub_pos.mpr hq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (div_nonneg hD hden.le)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [D]
  ring_nf
  exact le_rfl

end FrontierRL.MOTS321.Fixed
namespace FrontierRL.MOTS321.Fixed

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {K : ℕ}

theorem empirical_centered {T : ℕ} (mu : Fin K → ℝ) (r : RewardTape K T)
    (i : Fin K) {n : ℕ} (hn : 0 < n) :
    empirical r i n - mu i = centeredSum mu r i n / (n:ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold empirical centeredSum
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem tilt_normalized {T : ℕ} (mu : Fin K → ℝ) (r : RewardTape K T)
    (i : Fin K) (δ : ℝ) {n : ℕ} (hn : 0 < n) :
    tilt mu i δ r n = δ*Real.sqrt (n:ℝ) + centeredSum mu r i n / Real.sqrt (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn'
  have hsq := Real.sq_sqrt hn'.le
  unfold tilt
  rw [show empirical r i n - (mu i - δ) = (empirical r i n - mu i) + δ by ring,
    empirical_centered mu r i hn,add_mul,add_comm]
  congr 1
  apply (eq_div_iff hs.ne').2
  rw [mul_assoc,← pow_two,hsq,div_mul_cancel₀ _ hn'.ne']

theorem normalized_lower (mu : Fin K → ℝ) (T : ℕ) (i : Fin K) (n : ℕ)
    (hn : 0 < n) (hnT : n ≤ T) (u : ℝ) (hu : 0 ≤ u) :
    (rewardLaw mu T).real {r | u ≤ -(centeredSum mu r i n / Real.sqrt (n:ℝ))} ≤
      Real.exp (-(u^2)/2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn'
  have hset : {r : RewardTape K T | u ≤ -(centeredSum mu r i n / Real.sqrt (n:ℝ))} =
      {r | u * Real.sqrt (n:ℝ) ≤ -centeredSum mu r i n} := by
    ext r
    simp [← neg_div,le_div_iff₀ hs]
  rw [hset]
  refine (Gaussian.checkedGaussianLower mu T i n hn hnT _ (mul_nonneg hu hs.le)).trans_eq ?_
  congr 1
  rw [mul_pow,Real.sq_sqrt hn'.le]
  field_simp

theorem measurable_tilt {T : ℕ} (mu : Fin K → ℝ) (i : Fin K) (δ : ℝ) (n : ℕ) :
    Measurable (fun r : RewardTape K T => tilt mu i δ r n) := by
  unfold tilt
  exact ((Policy.measurable_empirical i n).sub_const _).mul_const _

theorem totalCharge_nonneg {T : ℕ} (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ)
    (r : RewardTape K T) : 0 ≤ totalCharge mu b δ r := by
  unfold totalCharge
  exact Finset.sum_nonneg (fun n _ => Cdf.w_nonneg _)

theorem measurable_totalCharge {T : ℕ} (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) :
    Measurable (fun r : RewardTape K T => totalCharge mu b δ r) := by
  unfold totalCharge
  exact Finset.measurable_sum _ (fun n _ => Cdf.measurable_w.comp (measurable_tilt mu b δ n))

-- The constant may depend on δ only. The actual finite charge admits an
-- expectation bound uniform in the arm mean, number of arms and budget.
theorem checkedFirstMoment (δ : ℝ) (hδ : 0 < δ) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ (K T : ℕ) (mu : Fin K → ℝ) (b : Fin K),
      (∫⁻ r, ENNReal.ofReal (totalCharge mu b δ r) ∂rewardLaw mu T) ≤ ENNReal.ofReal Cδ := by
  obtain ⟨C,hC,hneg⟩ := Cdf.w_upper_neg
  let h := δ/2
  have hh : 0 < h := by dsimp [h]; positivity
  let A := 4+C*(1+h+2/h)*Real.exp (h^2/2)/(1-Real.exp (-h^2/2))
  have hden : 0 < 1-Real.exp (-h^2/2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    nlinarith [sq_pos_of_pos hh]))
  have hA : 0 < A := by dsimp [A]; positivity
  let q := Real.exp (-δ^2/8)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := by dsimp [q]; exact Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hδ])
  refine ⟨A/(1-q),div_pos hA (sub_pos.mpr hq₁),?_⟩
  intro K T mu b
  have hterm (n : ℕ) (hn : n ∈ Icc 1 T) :
      (∫⁻ r, ENNReal.ofReal (w (tilt mu b δ r n)) ∂rewardLaw mu T) ≤
        ENNReal.ofReal (A*q^n) := by
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnT := (Finset.mem_Icc.mp hn).2
    have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn₀
    have hs : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr hn₁
    let η := δ*Real.sqrt (n:ℝ)
    have hη : 2*h ≤ η := by dsimp [h,η]; nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hs)]
    have hηeq : η^2 = δ^2*(n:ℝ) := by
      dsimp [η]
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    have heq : q^n = Real.exp (-η^2/8) := by
      dsimp [q]
      rw [← Real.exp_nat_mul,hηeq]
      congr 1
      ring
    have H := checkedShiftedFirstMoment w (fun x hx => Cdf.w_upper_nonneg hx) C hC hneg
      (rewardLaw mu T) (fun r => centeredSum mu r b n / Real.sqrt (n:ℝ))
      ((Policy.measurable_centeredSum mu b n).div_const _) (normalized_lower mu T b n hn₀ hnT)
      h η hh hη
    simp_rw [tilt_normalized mu _ b δ hn₀]
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [heq]
    dsimp [A]
    rw [add_mul]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg η]
  unfold totalCharge
  have heq (r : RewardTape K T) : ENNReal.ofReal (∑ n ∈ Icc 1 T, w (tilt mu b δ r n)) =
      ∑ n ∈ Icc 1 T, ENNReal.ofReal (w (tilt mu b δ r n)) := by
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => Cdf.w_nonneg _)
  simp_rw [heq]
  rw [lintegral_finset_sum]
  · refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hA.le (pow_nonneg hq₀ _))]
    apply ENNReal.ofReal_le_ofReal
    have hs := (summable_geometric_of_lt_one hq₀ hq₁).mul_left A
    calc
      ∑ n ∈ Icc 1 T, A*q^n ≤ ∑' n : ℕ, A*q^n :=
        hs.sum_le_tsum _ (fun _ _ => mul_nonneg hA.le (pow_nonneg hq₀ _))
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq₁]; ring
  · intro n _
    exact ENNReal.measurable_ofReal.comp (Cdf.measurable_w.comp (measurable_tilt mu b δ n))

theorem integrable_totalCharge {T : ℕ} (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ)
    (hδ : 0 < δ) : Integrable (fun r => totalCharge mu b δ r) (rewardLaw mu T) := by
  obtain ⟨C,_,hC⟩ := checkedFirstMoment δ hδ
  refine ⟨(measurable_totalCharge mu b δ).aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  have heq (r : RewardTape K T) : ‖totalCharge mu b δ r‖ₑ =
      ENNReal.ofReal (totalCharge mu b δ r) := by
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (totalCharge_nonneg mu b δ r)]
  simp_rw [heq]
  exact (hC K T mu b).trans_lt ENNReal.ofReal_lt_top

theorem checkedFirstMomentReal (δ : ℝ) (hδ : 0 < δ) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ (K T : ℕ) (mu : Fin K → ℝ) (b : Fin K),
      (∫ r, totalCharge mu b δ r ∂rewardLaw mu T) ≤ Cδ := by
  obtain ⟨C,hCp,hC⟩ := checkedFirstMoment δ hδ
  refine ⟨C,hCp,?_⟩
  intro K T mu b
  have hI := integrable_totalCharge (T := T) mu b δ hδ
  have h := hC K T mu b
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (totalCharge_nonneg mu b δ))] at h
  exact (ENNReal.ofReal_le_ofReal_iff hCp.le).mp h

end FrontierRL.MOTS321.Fixed

namespace FrontierRL.MOTS321.Fixed

open MeasureTheory ProbabilityTheory Finset

variable {K T : ℕ}

noncomputable def cutoff (T : ℕ) (d : ℝ) : ℕ := ⌈2*Real.log (T:ℝ)/d^2⌉₊

noncomputable def badPrefixCount (mu : Fin K → ℝ) (i : Fin K) (ξ : ℝ)
    (r : RewardTape K T) : ℕ := ((Icc 1 T).filter (fun n => mu i+ξ < empirical r i n)).card

noncomputable def rareRound (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ)
    (r : RewardTape K T) (z : ScoreTape K T) (t : ℕ) : Prop :=
  let n := Policy.counts hK init rank r z t i
  0 < n ∧ cutoff T d ≤ n ∧ empirical r i n ≤ mu i+ξ ∧ q < score r i n (scoreAt z t i)

noncomputable def rareCount (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ)
    (r : RewardTape K T) (z : ScoreTape K T) : ℕ := by
  classical
  exact ((Ico K T).filter (rareRound hK init rank mu i ξ q d r z)).card

theorem counts_afterInit_sum (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (z : ScoreTape K T) (i : Fin K) (t : ℕ) (ht : K ≤ t) :
    Policy.counts hK init rank r z t i = 1 + ∑ u ∈ Finset.Ico K t,
      if i = Policy.action hK init rank r z u then 1 else 0 := by
  induction t, ht using Nat.le_induction with
  | base => simp [Policy.counts_after_init]
  | succ t ht ih => rw [Policy.counts_step,ih,Finset.sum_Ico_succ_top ht]; omega

theorem counts_afterInit_card (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (r : RewardTape K T) (z : ScoreTape K T) (i : Fin K) (hT : K ≤ T) :
    Policy.counts hK init rank r z T i = 1 + ((Ico K T).filter
      (fun t => Policy.action hK init rank r z t = i)).card := by
  rw [counts_afterInit_sum hK init rank r z i T hT,Finset.card_eq_sum_ones,Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by simp [eq_comm])

theorem checkedCountPath (hK : 0 < K) (hT : K ≤ T) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b i : Fin K) (hi : i ≠ b) (δ ξ d : ℝ)
    (r : RewardTape K T) (z : ScoreTape K T) :
    Policy.counts hK init rank r z T i ≤ 1 + Policy.lowCount hK init rank mu b δ r z +
      cutoff T d + badPrefixCount mu i ξ r + rareCount hK init rank mu i ξ (mu b - δ) d r z := by
  classical
  let S := (Ico K T).filter (fun t => Policy.action hK init rank r z t = i)
  let L := (Ico K T).filter (fun t => Policy.action hK init rank r z t ≠ b ∧
    Policy.selectedScore hK init rank r z t ≤ mu b - δ)
  let E := S.filter (fun t => Policy.counts hK init rank r z t i < cutoff T d)
  let B := S.filter (fun t => mu i+ξ < empirical r i (Policy.counts hK init rank r z t i))
  let R := (Ico K T).filter (rareRound hK init rank mu i ξ (mu b-δ) d r z)
  have hcover : S ⊆ L ∪ E ∪ B ∪ R := by
    intro t ht
    have ht₀ := (Finset.mem_filter.mp ht).1
    have hact : Policy.action hK init rank r z t = i := (Finset.mem_filter.mp ht).2
    have hclock := (Finset.mem_Ico.mp ht₀).1
    have hs : Policy.selectedScore hK init rank r z t = score r i
        (Policy.counts hK init rank r z t i) (scoreAt z t i) := by
      unfold Policy.selectedScore; rw [hact]
    by_cases hlo : Policy.selectedScore hK init rank r z t ≤ mu b - δ
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ht₀,hact.trans_ne hi,hlo⟩)))
    · by_cases hearly : Policy.counts hK init rank r z t i < cutoff T d
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht,hearly⟩)))
      · by_cases hbad : mu i+ξ < empirical r i (Policy.counts hK init rank r z t i)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,hbad⟩))
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht₀,?_⟩)
          exact ⟨Policy.counts_pos hK init rank r z hclock i,not_lt.mp hearly,
            not_lt.mp hbad,hs ▸ lt_of_not_ge hlo⟩
  let n := fun t => Policy.counts hK init rank r z t i
  have hInj : Set.InjOn n (↑S : Set ℕ) := by
    apply (Policy.counts_selected_injective hK init rank r z i).mono
    intro t ht
    exact (Finset.mem_filter.mp ht).2
  have hEsub : E.image n ⊆ Finset.Icc 1 (cutoff T d) := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have htS := (Finset.mem_filter.mp ht).1
    have htK := (Finset.mem_Ico.mp (Finset.mem_filter.mp htS).1).1
    exact Finset.mem_Icc.mpr ⟨Policy.counts_initial_le hK init rank r z htK i,
      (Finset.mem_filter.mp ht).2.le⟩
  have hE : E.card ≤ cutoff T d := by
    have hEinj : Set.InjOn n (↑E : Set ℕ) := hInj.mono (fun _ h => (Finset.mem_filter.mp h).1)
    rw [← Finset.card_image_of_injOn hEinj]
    exact (Finset.card_le_card hEsub).trans (by simp)
  have hBsub : B.image n ⊆ (Icc 1 T).filter (fun n => mu i+ξ < empirical r i n) := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have htS := (Finset.mem_filter.mp ht).1
    have hclock := Finset.mem_Ico.mp (Finset.mem_filter.mp htS).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Policy.counts_initial_le hK init rank r z hclock.1 i,
      (Policy.counts_le_clock hK init rank r z t i).trans hclock.2.le⟩,(Finset.mem_filter.mp ht).2⟩
  have hB : B.card ≤ badPrefixCount mu i ξ r := by
    have hBinj : Set.InjOn n (↑B : Set ℕ) := hInj.mono (fun _ h => (Finset.mem_filter.mp h).1)
    rw [← Finset.card_image_of_injOn hBinj]
    exact Finset.card_le_card hBsub
  have hS := Finset.card_le_card hcover
  have hLE := Finset.card_union_le L E
  have hLEB := Finset.card_union_le (L ∪ E) B
  have hLEBR := Finset.card_union_le (L ∪ E ∪ B) R
  rw [counts_afterInit_card hK init rank r z i hT]
  change 1 + S.card ≤ 1 + L.card + cutoff T d + badPrefixCount mu i ξ r + R.card
  omega

end FrontierRL.MOTS321.Fixed
namespace FrontierRL.MOTS321.Fixed

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {K T : ℕ}

theorem roundTail (i : Fin K) (x : ℝ) (hx : 0 ≤ x) :
    (roundLaw K).real {z | x ≤ z i} ≤ Real.exp (-x^2/2) := by
  have hm : MeasurePreserving (fun z : Fin K → ℝ => z i) (roundLaw K) (gaussianReal 0 1) := by
    unfold roundLaw
    exact measurePreserving_eval _ i
  have hc : (roundLaw K).real {z | x ≤ z i} = (gaussianReal 0 1).real (Ici x) := by
    change (roundLaw K).real ((fun z : Fin K → ℝ => z i) ⁻¹' Ici x) = _
    rw [← map_measureReal_apply hm.measurable measurableSet_Ici,hm.map_eq]
  rw [hc]
  exact Cdf.gaussian_tail_ge hx

-- Deterministic reward tape and count state; the count is selected before
-- the independent new Gaussian score. A high clipped score requires an even
-- higher raw noise when the empirical mean is within the prescribed margin.
noncomputable def rareRow (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ)
    (r : RewardTape K T) (n : ℕ) : Set (Fin K → ℝ) :=
  {z | 0 < n ∧ cutoff T d ≤ n ∧ empirical r i n ≤ mu i+ξ ∧ q < score r i n (z i)}

theorem rareRowMeasurable (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ)
    (r : RewardTape K T) (n : ℕ) : MeasurableSet (rareRow mu i ξ q d r n) := by
  unfold rareRow
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (Policy.measurable_score (fun _ : Fin K → ℝ => r)
      (fun z => z i) measurable_const (measurable_pi_apply i) i n))))

theorem checkedRareRow (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ)
    (r : RewardTape K T) (n : ℕ) (hT : 0 < T) (hd : 0 < d)
    (hgap : d = q - (mu i+ξ)) :
    (roundLaw K).real (rareRow mu i ξ q d r n) ≤ 1/(T:ℝ) := by
  classical
  by_cases hc : 0 < n ∧ cutoff T d ≤ n ∧ empirical r i n ≤ mu i+ξ
  · have hn := hc.1
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hs := Real.sqrt_pos.2 hn'
    have hsub : rareRow mu i ξ q d r n ⊆ {z | d*Real.sqrt (n:ℝ) ≤ z i} := by
      intro z hz
      have hscore : q < empirical r i n + z i / Real.sqrt (n:ℝ) :=
        hz.2.2.2.trans_le (min_le_left _ _)
      have hδ : d ≤ q-empirical r i n := by linarith [hc.2.2]
      have ht : q-empirical r i n < z i / Real.sqrt (n:ℝ) := by linarith
      exact (mul_lt_mul_of_pos_right (lt_of_le_of_lt hδ ht) hs).le.trans_eq
        (div_mul_cancel₀ _ hs.ne')
    have hbound := roundTail i (d*Real.sqrt (n:ℝ)) (by positivity)
    have hcut : 2*Real.log (T:ℝ)/d^2 ≤ (n:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hc.2.1)
    have hcut' : 2*Real.log (T:ℝ) ≤ (n:ℝ)*d^2 :=
      (div_le_iff₀ (sq_pos_of_pos hd)).mp hcut
    calc
      _ ≤ (roundLaw K).real {z | d*Real.sqrt (n:ℝ) ≤ z i} := measureReal_mono hsub
      _ ≤ Real.exp (-(d*Real.sqrt (n:ℝ))^2/2) := hbound
      _ ≤ Real.exp (-Real.log (T:ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_pow, Real.sq_sqrt hn'.le]
        linarith [hcut']
      _ = 1/(T:ℝ) := by
        rw [Real.exp_neg,Real.exp_log (by exact_mod_cast hT),one_div]
  · have he : rareRow mu i ξ q d r n = ∅ := by
      ext z
      constructor
      · intro hz; exact (hc ⟨hz.1,hz.2.1,hz.2.2.1⟩).elim
      · simp
    rw [he, measureReal_empty]
    positivity

theorem rareRoundMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (hK : 0 < K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ)
    (r : Ω → RewardTape K T) (z : Ω → ScoreTape K T) (hr : Measurable r) (hz : Measurable z)
    (t : ℕ) : MeasurableSet {ω | rareRound hK init rank mu i ξ q d (r ω) (z ω) t} := by
  unfold rareRound
  let n := fun ω => Policy.counts hK init rank (r ω) (z ω) t i
  have hn : Measurable n := Policy.measurable_counts hK init rank r z hr hz t i
  have hm : Measurable (fun ω => empirical (r ω) i (n ω)) :=
    Policy.measurable_at_index _ (fun j => (Policy.measurable_empirical i j).comp hr) n hn
  have hs : Measurable (fun ω => score (r ω) i (n ω) (scoreAt (z ω) t i)) :=
    Policy.measurable_at_index _ (fun j => Policy.measurable_score r _ hr
      ((Policy.measurable_scoreAt t i).comp hz) i j) n hn
  exact (measurableSet_lt measurable_const hn).inter ((measurableSet_le measurable_const hn).inter
    ((measurableSet_le hm measurable_const).inter (measurableSet_lt measurable_const hs)))

theorem checkedRareTape (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ) (r : RewardTape K T) (t : Fin T)
    (hd : 0 < d) (hgap : d = q - (mu i + ξ)) :
    (scoreLaw K T).real {z | rareRound hK init rank mu i ξ q d r z t} ≤ 1/(T:ℝ) := by
  classical
  let F (s : Charge.CountState K T) : Set (ScoreTape K T) :=
    {z | Charge.clockState hK init rank r t z = s ∧ z t ∈ rareRow mu i ξ q d r (s i).val}
  let G (s : Charge.CountState K T) : Set (ScoreTape K T) := {z | Charge.clockState hK init rank r t z = s}
  have hG (s : Charge.CountState K T) : MeasurableSet (G s) :=
    Charge.stateMeasurable hK init rank r t (measurableSet_singleton s)
  have hdis : Pairwise (fun s s' => Disjoint (G s) (G s')) := by
    intro s s' hne
    exact Set.disjoint_left.mpr (fun z hz hz' => hne (hz.symm.trans hz'))
  have hfull : (⋃ s, G s) = Set.univ := by
    ext z
    simp [G]
  have hsum : ∑ s, (scoreLaw K T).real (G s) = 1 := by
    rw [← measureReal_iUnion_fintype hdis hG, hfull, measureReal_univ_eq_one]
  have hEq : {z | rareRound hK init rank mu i ξ q d r z t} = ⋃ s, F s := by
    ext z
    constructor
    · intro hz
      refine Set.mem_iUnion.mpr ⟨Charge.clockState hK init rank r t z, rfl,?_⟩
      simpa [rareRound,rareRow,Charge.clockState,scoreAt,t.isLt] using hz
    · intro hz
      obtain ⟨s,hs,hrow⟩ := Set.mem_iUnion.mp hz
      subst s
      simpa [rareRound,rareRow,Charge.clockState,scoreAt,t.isLt] using hrow
  rw [hEq]
  calc
    _ ≤ ∑ s, (scoreLaw K T).real (F s) := measureReal_iUnion_fintype_le F
    _ = ∑ s, (scoreLaw K T).real (G s) * (roundLaw K).real (rareRow mu i ξ q d r (s i).val) := by
      apply Finset.sum_congr rfl
      intro s _
      exact Charge.cellFactor hK init rank r t s _ (rareRowMeasurable mu i ξ q d r _)
    _ ≤ ∑ s, (scoreLaw K T).real (G s) * (1/(T:ℝ)) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (checkedRareRow mu i ξ q d r _
        (Nat.zero_lt_of_lt t.isLt) hd hgap) measureReal_nonneg
    _ = 1/(T:ℝ) := by rw [← Finset.sum_mul,hsum,one_mul]

end FrontierRL.MOTS321.Fixed
namespace FrontierRL.MOTS321.Fixed

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {K T : ℕ}

theorem checkedRareRoundLaw (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ) (t : Fin T)
    (hd : 0 < d) (hgap : d = q - (mu i + ξ)) :
    (experimentLaw mu T).real {ω | rareRound hK init rank mu i ξ q d ω.1 ω.2 t} ≤ 1/(T:ℝ) := by
  let E : Set (RewardTape K T × ScoreTape K T) :=
    {ω | rareRound hK init rank mu i ξ q d ω.1 ω.2 t}
  have he : MeasurableSet E := rareRoundMeasurable hK init rank mu i ξ q d
    Prod.fst Prod.snd measurable_fst measurable_snd t
  have hb : (experimentLaw mu T) E ≤ ENNReal.ofReal (1/(T:ℝ)) := by
    unfold experimentLaw
    rw [Measure.prod_apply he]
    have hpoint (r : RewardTape K T) : (scoreLaw K T) (Prod.mk r ⁻¹' E) ≤
        ENNReal.ofReal (1/(T:ℝ)) := by
      rw [← ofReal_measureReal (μ := scoreLaw K T)]
      exact ENNReal.ofReal_le_ofReal (checkedRareTape hK init rank mu i ξ q d r t hd hgap)
    refine (lintegral_mono hpoint).trans ?_
    simp
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

open Classical in
theorem rareCount_eq_sum (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ) (r : RewardTape K T) (z : ScoreTape K T) :
    (rareCount hK init rank mu i ξ q d r z : ℝ) = ∑ t ∈ Finset.Ico K T,
      if rareRound hK init rank mu i ξ q d r z t then 1 else (0:ℝ) := by
  classical
  unfold rareCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

theorem checkedRareCountExpectation (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ) (hT : 0 < T)
    (hd : 0 < d) (hgap : d = q - (mu i + ξ)) :
    (∫ ω : RewardTape K T × ScoreTape K T, (rareCount hK init rank mu i ξ q d ω.1 ω.2 : ℝ)
      ∂experimentLaw mu T) ≤ 1 := by
  classical
  let X (t : ℕ) (ω : RewardTape K T × ScoreTape K T) : ℝ :=
    if rareRound hK init rank mu i ξ q d ω.1 ω.2 t then 1 else 0
  have hXm (t : ℕ) : Integrable (X t) (experimentLaw mu T) := by
    have hm := rareRoundMeasurable (T:=T) hK init rank mu i ξ q d Prod.fst Prod.snd
      measurable_fst measurable_snd t
    have hi := (integrable_const (μ := experimentLaw mu T) (1:ℝ)).indicator hm
    convert hi using 1
  simp_rw [rareCount_eq_sum]
  change (∫ ω, ∑ t ∈ Finset.Ico K T, X t ω ∂experimentLaw mu T) ≤ 1
  rw [integral_finset_sum _ (fun t _ => hXm t)]
  have hpoint (t : ℕ) (ht : t ∈ Finset.Ico K T) : (∫ ω, X t ω ∂experimentLaw mu T) ≤ 1/(T:ℝ) := by
    let E : Set (RewardTape K T × ScoreTape K T) :=
      {ω | rareRound hK init rank mu i ξ q d ω.1 ω.2 t}
    have he : MeasurableSet E := rareRoundMeasurable hK init rank mu i ξ q d
      Prod.fst Prod.snd measurable_fst measurable_snd t
    have hX : X t = E.indicator (fun _ => (1:ℝ)) := by funext ω; simp [X,E,Set.indicator]
    rw [hX, integral_indicator_const _ he, smul_eq_mul,mul_one]
    exact checkedRareRoundLaw hK init rank mu i ξ q d ⟨t,(Finset.mem_Ico.mp ht).2⟩ hd hgap
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : ((Finset.Ico K T).card:ℝ) ≤ T := by exact_mod_cast (show (Finset.Ico K T).card ≤ T by simp)
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (mul_one_div_cancel hT'.ne')

theorem badPrefixCount_eq_sum (mu : Fin K → ℝ) (i : Fin K) (ξ : ℝ) (r : RewardTape K T) :
    (badPrefixCount mu i ξ r : ℝ) = ∑ n ∈ Finset.Icc 1 T,
      if mu i+ξ < empirical r i n then 1 else (0:ℝ) := by
  unfold badPrefixCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem badPrefixMeasurable (mu : Fin K → ℝ) (i : Fin K) (ξ : ℝ) (n : ℕ) :
    MeasurableSet {ω : RewardTape K T × ScoreTape K T | mu i+ξ < empirical ω.1 i n} :=
  measurableSet_lt measurable_const ((Policy.measurable_empirical i n).comp measurable_fst)

theorem checkedBadPrefix (mu : Fin K → ℝ) (i : Fin K) (ξ : ℝ) (hξ : 0 < ξ) (n : ℕ)
    (hn : 0 < n) (hnT : n ≤ T) :
    (experimentLaw mu T).real {ω | mu i+ξ < empirical ω.1 i n} ≤
      Real.exp (-(n:ℝ)*ξ^2/2) := by
  let A : Set (RewardTape K T) := {r | mu i+ξ < empirical r i n}
  let B : Set (RewardTape K T) := {r | (n:ℝ)*ξ ≤ centeredSum mu r i n}
  have hsub : A ⊆ B := by
    intro r hr
    change mu i+ξ < empirical r i n at hr
    have h := empirical_centered mu r i hn
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
    have hlt : ξ < centeredSum mu r i n/(n:ℝ) := by linarith
    change (n:ℝ)*ξ ≤ centeredSum mu r i n
    exact le_of_lt (by simpa [mul_comm] using (lt_div_iff₀ hn₀).mp hlt)
  have hprod : {ω : RewardTape K T × ScoreTape K T | mu i+ξ < empirical ω.1 i n} = A ×ˢ Set.univ := by
    ext ω; simp [A]
  rw [hprod,experimentLaw,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  refine (measureReal_mono hsub).trans ((Gaussian.checkedGaussianUpper mu T i n hn hnT _ (by positivity)).trans_eq ?_)
  congr 1
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem checkedBadPrefixExpectation (mu : Fin K → ℝ) (i : Fin K) (ξ : ℝ) (hξ : 0 < ξ) :
    (∫ ω : RewardTape K T × ScoreTape K T, (badPrefixCount mu i ξ ω.1 : ℝ) ∂experimentLaw mu T) ≤
      1/(1-Real.exp (-ξ^2/2)) := by
  classical
  let X (n : ℕ) (ω : RewardTape K T × ScoreTape K T) : ℝ :=
    if mu i+ξ < empirical ω.1 i n then 1 else 0
  have hXm (n : ℕ) : Integrable (X n) (experimentLaw mu T) := by
    have hi := (integrable_const (μ := experimentLaw mu T) (1:ℝ)).indicator (badPrefixMeasurable mu i ξ n)
    convert hi using 1
  simp_rw [badPrefixCount_eq_sum]
  change (∫ ω, ∑ n ∈ Finset.Icc 1 T, X n ω ∂experimentLaw mu T) ≤ _
  rw [integral_finset_sum _ (fun n _ => hXm n)]
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 T) : (∫ ω, X n ω ∂experimentLaw mu T) ≤
      Real.exp (-(n:ℝ)*ξ^2/2) := by
    let E : Set (RewardTape K T × ScoreTape K T) := {ω | mu i+ξ < empirical ω.1 i n}
    have he : MeasurableSet E := badPrefixMeasurable mu i ξ n
    have hX : X n = E.indicator (fun _ => (1:ℝ)) := by funext ω; simp [X,E,Set.indicator]
    rw [hX,integral_indicator_const _ he,smul_eq_mul,mul_one]
    exact checkedBadPrefix mu i ξ hξ n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  let q := Real.exp (-ξ^2/2)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hξ])
  have heq (n : ℕ) : Real.exp (-(n:ℝ)*ξ^2/2) = q^n := by
    unfold q; rw [← Real.exp_nat_mul]; congr 1; ring
  refine (Finset.sum_le_sum hpoint).trans ?_
  simp_rw [heq]
  calc
    _ ≤ ∑' n : ℕ, q^n := (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _
      (fun _ _ => pow_nonneg hq₀ _)
    _ = (1-q)⁻¹ := tsum_geometric_of_lt_one hq₀ hq₁
    _ = _ := by simp [q,one_div]

end FrontierRL.MOTS321.Fixed
namespace FrontierRL.MOTS321.Fixed

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

variable {K T : ℕ}

theorem checkedFixedLowWithCap
    (hcap : ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ), 2 ≤ K → K ≤ T →
      ∀ (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ), 0 < δ →
      (T:ℝ) * (rewardLaw mu T).real {r | ¬goodCap mu b δ r} ≤ C * (K:ℝ) / δ^2)
    (hK : 0 < K) (hK₂ : 2 ≤ K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ T : ℕ, K ≤ T →
      (∫ ω : RewardTape K T × ScoreTape K T,
        (Policy.lowCount hK init rank mu b δ ω.1 ω.2 : ℝ) ∂experimentLaw mu T) ≤ Cδ := by
  obtain ⟨C_B,hCB,hB⟩ := hcap
  obtain ⟨C_H,hCH,hH⟩ := checkedFirstMomentReal δ hδ
  refine ⟨C_B*(K:ℝ)/δ^2+C_H,by positivity,?_⟩
  intro T hT
  have hi := Charge.chargeTruncationIntegrable (T:=T) mu b δ
  have hI := integrable_totalCharge (T:=T) mu b δ hδ
  have hm := integral_mono hi hI (fun r => min_le_right (T:ℝ) (totalCharge mu b δ r))
  exact (Charge.checkedCharge hK init rank mu b δ T).trans
    (add_le_add (hB K T hK₂ hT mu b δ hδ) (hm.trans (hH K T mu b)))

open Classical in
theorem rareCountIntegrable (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (mu : Fin K → ℝ) (i : Fin K) (ξ q d : ℝ) :
    Integrable (fun ω : RewardTape K T × ScoreTape K T =>
      (rareCount hK init rank mu i ξ q d ω.1 ω.2 : ℝ)) (experimentLaw mu T) := by
  simp_rw [rareCount_eq_sum]
  apply integrable_finset_sum
  intro t _
  let E : Set (RewardTape K T × ScoreTape K T) :=
    {ω | rareRound hK init rank mu i ξ q d ω.1 ω.2 t}
  have he : MeasurableSet E := rareRoundMeasurable hK init rank mu i ξ q d
    Prod.fst Prod.snd measurable_fst measurable_snd t
  convert (integrable_const (μ := experimentLaw mu T) (1:ℝ)).indicator he using 1

theorem badPrefixCountIntegrable (mu : Fin K → ℝ) (i : Fin K) (ξ : ℝ) :
    Integrable (fun ω : RewardTape K T × ScoreTape K T =>
      (badPrefixCount mu i ξ ω.1 : ℝ)) (experimentLaw mu T) := by
  simp_rw [badPrefixCount_eq_sum]
  apply integrable_finset_sum
  intro n _
  let E : Set (RewardTape K T × ScoreTape K T) := {ω | mu i+ξ < empirical ω.1 i n}
  have he : MeasurableSet E := badPrefixMeasurable mu i ξ n
  convert (integrable_const (μ := experimentLaw mu T) (1:ℝ)).indicator he using 1

theorem cutoff_le (T : ℕ) (hT : 0 < T) (d : ℝ) :
    (cutoff T d:ℝ) ≤ 2*Real.log (T:ℝ)/d^2 + 1 := by
  unfold cutoff
  have hT₁ : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  exact (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hT₁))
    (sq_nonneg d))).le

theorem checkedCountUpperWithCap
    (hcap : ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ), 2 ≤ K → K ≤ T →
      ∀ (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ), 0 < δ →
      (T:ℝ) * (rewardLaw mu T).real {r | ¬goodCap mu b δ r} ≤ C * (K:ℝ) / δ^2) :
    Policy.countUpperClaim := by
  intro K hK hK₂ init rank mu b hb i hi δ ξ hδ hξ hmargin
  let d := gap mu b i - δ - ξ
  have hd : 0 < d := by dsimp [d]; linarith
  have hgap : d = (mu b-δ) - (mu i+ξ) := by dsimp [d,gap]; ring
  obtain ⟨C,hC,hLow⟩ := checkedFixedLowWithCap hcap hK hK₂ init rank mu b δ hδ
  have hden : 0 < 1-Real.exp (-ξ^2/2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    nlinarith [sq_pos_of_pos hξ]))
  refine ⟨C+1/(1-Real.exp (-ξ^2/2))+3,by positivity,?_⟩
  intro T hT
  have hTp : 0 < T := by omega
  let X := fun ω : RewardTape K T × ScoreTape K T =>
    (Policy.counts hK init rank ω.1 ω.2 T i : ℝ)
  let L := fun ω : RewardTape K T × ScoreTape K T =>
    (Policy.lowCount hK init rank mu b δ ω.1 ω.2 : ℝ)
  let B := fun ω : RewardTape K T × ScoreTape K T =>
    (badPrefixCount mu i ξ ω.1 : ℝ)
  let R := fun ω : RewardTape K T × ScoreTape K T =>
    (rareCount hK init rank mu i ξ (mu b-δ) d ω.1 ω.2 : ℝ)
  let P := experimentLaw mu T
  have hX : Integrable X P := Policy.integrable_counts hK init rank Prod.fst Prod.snd
    measurable_fst measurable_snd P T i
  have hL : Integrable L P := Policy.integrable_lowCount hK init rank mu b δ Prod.fst Prod.snd
    measurable_fst measurable_snd P
  have hB : Integrable B P := badPrefixCountIntegrable mu i ξ
  have hR : Integrable R P := rareCountIntegrable hK init rank mu i ξ (mu b-δ) d
  have hconst : Integrable (fun _ : RewardTape K T × ScoreTape K T => (1:ℝ)+(cutoff T d:ℝ)) P :=
    integrable_const _
  have hp (ω : RewardTape K T × ScoreTape K T) :
      X ω ≤ (1:ℝ)+(cutoff T d:ℝ)+L ω+B ω+R ω := by
    have h := checkedCountPath hK hT init rank mu b i hi δ ξ d ω.1 ω.2
    dsimp [X,L,B,R]
    have hn : Policy.counts hK init rank ω.1 ω.2 T i ≤
        1 + cutoff T d + Policy.lowCount hK init rank mu b δ ω.1 ω.2 +
          badPrefixCount mu i ξ ω.1 + rareCount hK init rank mu i ξ (mu b-δ) d ω.1 ω.2 := by omega
    exact_mod_cast hn
  have him := integral_mono hX (((hconst.add hL).add hB).add hR) hp
  change (∫ ω, X ω ∂P) ≤ integral P ((fun _ => (1:ℝ)+(cutoff T d:ℝ)) + L + B + R) at him
  have hEq : integral P ((fun _ => (1:ℝ)+(cutoff T d:ℝ)) + L + B + R) =
      (1:ℝ)+(cutoff T d:ℝ)+(∫ ω, L ω ∂P)+(∫ ω, B ω ∂P)+(∫ ω, R ω ∂P) := by
    calc
      _ = (∫ ω, ((fun _ : RewardTape K T × ScoreTape K T => (1:ℝ)+(cutoff T d:ℝ))+L+B) ω ∂P) +
          ∫ ω, R ω ∂P := integral_add ((hconst.add hL).add hB) hR
      _ = ((∫ ω, ((fun _ : RewardTape K T × ScoreTape K T => (1:ℝ)+(cutoff T d:ℝ))+L) ω ∂P) +
          ∫ ω, B ω ∂P) + ∫ ω, R ω ∂P := by
        congr 1
        exact integral_add (hconst.add hL) hB
      _ = (((∫ _ : RewardTape K T × ScoreTape K T, (1:ℝ)+(cutoff T d:ℝ) ∂P) +
          ∫ ω, L ω ∂P) + ∫ ω, B ω ∂P) + ∫ ω, R ω ∂P := by
        congr 2
        exact integral_add hconst hL
      _ = _ := by simp
  rw [hEq] at him
  have h₁ := hLow T hT
  have h₂ := checkedBadPrefixExpectation (T:=T) mu i ξ hξ
  have h₃ := checkedRareCountExpectation (T:=T) hK init rank mu i ξ (mu b-δ) d hTp hd hgap
  have h₄ := cutoff_le T hTp d
  change (∫ ω, X ω ∂P) ≤ _
  calc
    _ ≤ 1 + (cutoff T d:ℝ) + (∫ ω, L ω ∂P) + (∫ ω, B ω ∂P) + ∫ ω, R ω ∂P := him
    _ ≤ 2*Real.log (T:ℝ)/d^2 + (C+1/(1-Real.exp (-ξ^2/2))+3) := by
      dsimp [L,B,R,P]
      linarith

end FrontierRL.MOTS321.Fixed

namespace FrontierRL.MOTS321.Lower

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

theorem pi_withDensity_real (μ : ι → Measure E) [∀ i, SigmaFinite (μ i)]
    (g : ι → E → ℝ) (hg : ∀ i, Integrable (g i) (μ i))
    (hn : ∀ i x, 0 ≤ g i x)
    [∀ i, SigmaFinite ((μ i).withDensity (fun x => ENNReal.ofReal (g i x)))] :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (g i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, g i (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  let G : (ι → E) → ℝ := fun x => ∏ i, (s i).indicator (g i) (x i)
  have hGi : ∀ i, Integrable ((s i).indicator (g i)) (μ i) :=
    fun i => (hg i).indicator (hs i)
  have hG : Integrable G (Measure.pi μ) := Integrable.fintype_prod hGi
  have hGn : ∀ x, 0 ≤ G x := fun x => Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun x _ => hn i x) _
  have hpoint : (fun x => (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, g i (y i))) x) =
      fun x => ENNReal.ofReal (G x) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · have hi : ∀ i, x i ∈ s i := fun i => hx i (Set.mem_univ i)
      simp [G, hx, hi]
    · have hi : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi, not_forall] using hx
      obtain ⟨i, hi⟩ := hi
      have hzero : G x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
      simp [hx, hzero]
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs), hpoint,
    ← ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ hGn)]
  change ENNReal.ofReal (∫ x, ∏ i, (s i).indicator (g i) (x i) ∂Measure.pi μ) = _
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal (hg i).restrict]
    · rw [integral_indicator (hs i)]
    · exact ae_of_all _ (hn i)
  · intro i _
    exact integral_nonneg (fun x => Set.indicator_nonneg (fun x _ => hn i x) _)

noncomputable def scalarWeight (u d x : ℝ) : ℝ := Real.exp (d*(x-u)-d^2/2)

theorem scalarWeight_nonneg (u d x : ℝ) : 0 ≤ scalarWeight u d x := Real.exp_nonneg _

theorem scalarWeight_measurable (u d : ℝ) : Measurable (scalarWeight u d) :=
  Real.measurable_exp.comp ((measurable_const.mul (measurable_id.sub_const u)).sub_const _)

theorem scalar_gaussian_shift (u d : ℝ) : gaussianReal (u+d) 1 =
    (gaussianReal u 1).withDensity (fun x => ENNReal.ofReal (scalarWeight u d x)) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num), gaussianReal_of_var_ne_zero _ (by norm_num),
    ← withDensity_mul volume (measurable_gaussianPDF _ _) (scalarWeight_measurable _ _).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply, gaussianPDF_def, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply congrArg ENNReal.ofReal
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, scalarWeight]
  rw [mul_assoc, ← Real.exp_add]
  have he : -(x-(u+d))^2/2 = -(x-u)^2/2+(d*(x-u)-d^2/2) := by ring
  rw [he]

theorem scalarWeight_integrable (u d : ℝ) : Integrable (scalarWeight u d) (gaussianReal u 1) := by
  have h : Integrable (fun _ : ℝ => (1 : ℝ))
      ((gaussianReal u 1).withDensity (fun x => ENNReal.ofReal (scalarWeight u d x))) := by
    rw [← scalar_gaussian_shift]
    exact integrable_const _
  rw [integrable_withDensity_iff_integrable_smul'
    (scalarWeight_measurable u d).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (scalarWeight_nonneg _ _ _), smul_eq_mul, mul_one] using h

end FrontierRL.MOTS321.Lower
namespace FrontierRL.MOTS321.Lower

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

variable {K T : ℕ}

noncomputable def prefixShift (a : Fin K) (m : ℕ) (d : ℝ) (i : Fin K) (j : Fin T) : ℝ :=
  if i = a ∧ j.val < m then d else 0

noncomputable def partialRewardLaw (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (d : ℝ) :
    Measure (RewardTape K T) :=
  Measure.pi (fun i : Fin K => Measure.pi (fun j : Fin T => gaussianReal (mu i + prefixShift a m d i j) 1))

instance partialRewardLaw_probability (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (d : ℝ) :
    IsProbabilityMeasure (partialRewardLaw mu T a m d) := by unfold partialRewardLaw; infer_instance

noncomputable def partialExperimentLaw (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (d : ℝ) :
    Measure (RewardTape K T × ScoreTape K T) := (partialRewardLaw mu T a m d).prod (scoreLaw K T)

instance partialExperimentLaw_probability (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (d : ℝ) :
    IsProbabilityMeasure (partialExperimentLaw mu T a m d) := by unfold partialExperimentLaw; infer_instance

noncomputable def tapeWeight (mu : Fin K → ℝ) (a : Fin K) (m : ℕ) (d : ℝ) (r : RewardTape K T) : ℝ :=
  ∏ i, ∏ j, scalarWeight (mu i) (prefixShift a m d i j) (r i j)

theorem tapeWeight_measurable (mu : Fin K → ℝ) (a : Fin K) (m : ℕ) (d : ℝ) :
    Measurable (tapeWeight (T:=T) mu a m d) := by
  unfold tapeWeight
  exact Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
    (scalarWeight_measurable _ _).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

theorem partialRewardLaw_density (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (d : ℝ) :
    partialRewardLaw mu T a m d = (rewardLaw mu T).withDensity
      (fun r => ENNReal.ofReal (tapeWeight mu a m d r)) := by
  let row μ : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T => gaussianReal μ 1)
  let g (i : Fin K) (j : Fin T) : ℝ → ℝ := scalarWeight (mu i) (prefixShift a m d i j)
  let G (i : Fin K) (v : Fin T → ℝ) := ∏ j, g i j (v j)
  have hrow (i : Fin K) : Measure.pi (fun j : Fin T => gaussianReal (mu i + prefixShift a m d i j) 1) =
      (row (mu i)).withDensity (fun v => ENNReal.ofReal (G i v)) := by
    haveI : ∀ j : Fin T, SigmaFinite ((gaussianReal (mu i) 1).withDensity
        (fun x => ENNReal.ofReal (g i j x))) := fun j => by
      change SigmaFinite ((gaussianReal (mu i) 1).withDensity
        (fun x => ENNReal.ofReal (scalarWeight (mu i) (prefixShift a m d i j) x)))
      rw [← scalar_gaussian_shift]
      infer_instance
    simp_rw [scalar_gaussian_shift]
    exact pi_withDensity_real (fun _ : Fin T => gaussianReal (mu i) 1) (g i)
      (fun _ => scalarWeight_integrable _ _) (fun _ _ => scalarWeight_nonneg _ _ _)
  have hG (i : Fin K) : Integrable (G i) (row (mu i)) :=
    Integrable.fintype_prod (fun j : Fin T => scalarWeight_integrable (mu i) (prefixShift a m d i j))
  have hGn (i : Fin K) (v : Fin T → ℝ) : 0 ≤ G i v :=
    Finset.prod_nonneg fun _ _ => scalarWeight_nonneg _ _ _
  haveI : ∀ i : Fin K, SigmaFinite (row (mu i)) := fun i => by dsimp [row]; infer_instance
  haveI : ∀ i : Fin K, SigmaFinite ((row (mu i)).withDensity (fun v => ENNReal.ofReal (G i v))) := fun i => by
    rw [← hrow i]
    infer_instance
  unfold partialRewardLaw rewardLaw
  simp_rw [hrow]
  exact pi_withDensity_real (fun i => row (mu i)) G hG hGn

noncomputable def logLikelihood (mu : Fin K → ℝ) (a : Fin K) (m : ℕ) (d : ℝ)
    (r : RewardTape K T) : ℝ := (m:ℝ)*d^2/2-d*centeredSum mu r a m

private def prefixIndices (T m : ℕ) : Finset (Fin T) := univ.filter (fun j => j.val < m)

private theorem prefix_zero (T : ℕ) : prefixIndices T 0 = ∅ := by ext j; simp [prefixIndices]

private theorem prefix_succ {T m : ℕ} (hm : m < T) :
    prefixIndices T (m+1) = insert ⟨m,hm⟩ (prefixIndices T m) := by
  ext j
  simp only [prefixIndices, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private theorem prefix_card {T m : ℕ} (hm : m ≤ T) : (prefixIndices T m).card = m := by
  induction m with
  | zero => simp [prefix_zero]
  | succ m ih =>
    have hmt : m < T := by omega
    rw [prefix_succ hmt, card_insert_of_notMem, ih hmt.le]
    simp [prefixIndices]

private theorem centeredSum_prefix (mu : Fin K → ℝ) (a : Fin K) (r : RewardTape K T)
    (m : ℕ) (hm : m ≤ T) : centeredSum mu r a m = ∑ j ∈ prefixIndices T m, (r a j-mu a) := by
  induction m with
  | zero => simp [centeredSum, prefix_zero]
  | succ m ih =>
    have hmt : m < T := by omega
    rw [centeredSum, sum_range_succ, prefix_succ hmt, sum_insert]
    · rw [← ih hmt.le]
      simp [centeredSum, rewardAt, hmt, add_comm]
    · simp [prefixIndices]

private theorem tapeWeight_eq (mu : Fin K → ℝ) (a : Fin K) (m : ℕ) (d : ℝ)
    (r : RewardTape K T) (hm : m ≤ T) :
    tapeWeight mu a m d r = Real.exp (-logLikelihood mu a m d r) := by
  unfold tapeWeight
  have hall (i : Fin K) (hi : i ≠ a) : ∏ j : Fin T,
      scalarWeight (mu i) (prefixShift a m d i j) (r i j) = 1 := by
    simp [prefixShift, hi, scalarWeight]
  rw [Finset.prod_eq_single a (fun i _ hi => hall i hi) (by simp)]
  have hterm (j : Fin T) : scalarWeight (mu a) (prefixShift a m d a j) (r a j) =
      if j.val < m then Real.exp (d*(r a j-mu a)-d^2/2) else 1 := by
    by_cases hj : j.val < m <;> simp [prefixShift, hj, scalarWeight]
  simp_rw [hterm]
  rw [← Finset.prod_filter, ← Real.exp_sum]
  congr 1
  change ∑ j ∈ prefixIndices T m, (d*(r a j-mu a)-d^2/2) = -logLikelihood mu a m d r
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, prefix_card hm,
    ← centeredSum_prefix mu a r m hm]
  unfold logLikelihood
  ring

theorem partialExperimentLaw_density (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ)
    (hm : m ≤ T) (d : ℝ) :
    partialExperimentLaw mu T a m d = (experimentLaw mu T).withDensity
      (fun ω => ENNReal.ofReal (Real.exp (-logLikelihood mu a m d ω.1))) := by
  unfold partialExperimentLaw experimentLaw
  rw [partialRewardLaw_density, prod_withDensity_left (tapeWeight_measurable _ _ _ _).ennreal_ofReal]
  congr 1
  funext ω
  rw [tapeWeight_eq mu a m d ω.1 hm]

end FrontierRL.MOTS321.Lower
namespace FrontierRL.MOTS321.Lower

open MeasureTheory ProbabilityTheory Finset Set Policy
open scoped ENNReal BigOperators

variable {K T : ℕ}

def alternative (mu : Fin K → ℝ) (a : Fin K) (d : ℝ) : Fin K → ℝ :=
  fun i => mu i + if i = a then d else 0

def cutCoordinate (a : Fin K) (m : ℕ) (i : Fin K) (j : Fin T) (x : ℝ) : ℝ :=
  if i = a ∧ m ≤ j.val then 0 else x

theorem cutCoordinate_measurable (a : Fin K) (m : ℕ) (i : Fin K) (j : Fin T) :
    Measurable (cutCoordinate a m i j) := by
  unfold cutCoordinate
  split
  · exact measurable_const
  · exact measurable_id

theorem cutTape_measurable (a : Fin K) (m : ℕ) :
    Measurable (fun r : RewardTape K T => cutTape r a m) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (cutCoordinate_measurable a m i j).comp
    ((measurable_pi_apply j).comp (measurable_pi_apply i))

private theorem cutTape_map_pi (P : Fin K → Fin T → Measure ℝ)
    [∀ i j, IsProbabilityMeasure (P i j)] (a : Fin K) (m : ℕ) :
    (Measure.pi (fun i => Measure.pi (P i))).map (fun r : RewardTape K T => cutTape r a m) =
      Measure.pi (fun i => Measure.pi (fun j => (P i j).map (cutCoordinate a m i j))) := by
  let f (i : Fin K) (v : Fin T → ℝ) : Fin T → ℝ := fun j => cutCoordinate a m i j (v j)
  have hf (i : Fin K) : Measurable (f i) :=
    measurable_pi_lambda _ fun j => (cutCoordinate_measurable a m i j).comp (measurable_pi_apply j)
  haveI : ∀ i : Fin K, SigmaFinite ((Measure.pi (P i)).map (f i)) := fun i => by
    letI := Measure.isProbabilityMeasure_map (hf i).aemeasurable (μ := Measure.pi (P i))
    infer_instance
  change (Measure.pi (fun i => Measure.pi (P i))).map (fun x i => f i (x i)) = _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  congr 1
  funext i
  haveI : ∀ j : Fin T, SigmaFinite ((P i j).map (cutCoordinate a m i j)) := fun j => by
    letI := Measure.isProbabilityMeasure_map (cutCoordinate_measurable a m i j).aemeasurable (μ := P i j)
    infer_instance
  exact Measure.pi_map_pi (fun j => (cutCoordinate_measurable a m i j).aemeasurable)

theorem cutTape_map_partial_eq (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (d : ℝ) :
    (partialRewardLaw mu T a m d).map (fun r => cutTape r a m) =
      (rewardLaw (alternative mu a d) T).map (fun r => cutTape r a m) := by
  unfold partialRewardLaw rewardLaw
  rw [cutTape_map_pi, cutTape_map_pi]
  congr 1
  funext i
  congr 1
  funext j
  by_cases h : i = a ∧ m ≤ j.val
  · have hg : cutCoordinate a m i j = fun _ => 0 := by
      funext x
      simp only [cutCoordinate, if_pos h]
    rw [hg, Measure.map_const, Measure.map_const]
    simp
  · have hg : cutCoordinate a m i j = id := by
      funext x
      simp only [cutCoordinate, if_neg h, id_eq]
    rw [hg, Measure.map_id, Measure.map_id]
    by_cases hi : i = a
    · have hj : j.val < m := Nat.lt_of_not_ge (fun hj => h ⟨hi,hj⟩)
      simp [prefixShift, alternative, hi, hj]
    · simp [prefixShift, alternative, hi]

noncomputable def lowEvent (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (a : Fin K) (m : ℕ) (T : ℕ) : Set (RewardTape K T × ScoreTape K T) :=
  {ω | counts hK init rank ω.1 ω.2 T a ≤ m}

theorem lowEvent_measurable (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (a : Fin K) (m T : ℕ) : MeasurableSet (lowEvent hK init rank a m T) :=
  measurableSet_le (measurable_counts hK init rank _ _ measurable_fst measurable_snd T a) measurable_const

theorem lowEvent_partial_eq (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (d : ℝ)
    (hK : 0 < K) (init rank : Fin K ≃ Fin K) :
    (partialExperimentLaw mu T a m d).real (lowEvent hK init rank a m T) =
      (experimentLaw (alternative mu a d) T).real (lowEvent hK init rank a m T) := by
  let c : RewardTape K T × ScoreTape K T → RewardTape K T × ScoreTape K T :=
    Prod.map (fun r => cutTape r a m) id
  have hc : Measurable c := (cutTape_measurable a m).prodMap measurable_id
  have heq : c ⁻¹' lowEvent hK init rank a m T = lowEvent hK init rank a m T := by
    ext ω
    exact (arm_count_event_cutTape hK init rank ω.1 ω.2 a m T).symm
  have hmap : (partialExperimentLaw mu T a m d).map c =
      (experimentLaw (alternative mu a d) T).map c := by
    unfold partialExperimentLaw experimentLaw c
    rw [← Measure.map_prod_map _ _ (cutTape_measurable a m) measurable_id,
      ← Measure.map_prod_map _ _ (cutTape_measurable a m) measurable_id,
      cutTape_map_partial_eq]
  have h := congrArg (fun μ => μ.real (lowEvent hK init rank a m T)) hmap
  simpa only [measureReal_def, Measure.map_apply hc (lowEvent_measurable hK init rank a m T), heq] using h

theorem partial_event_lower (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (hm : m ≤ T)
    (d u : ℝ) (F : Set (RewardTape K T × ScoreTape K T)) (hF : MeasurableSet F)
    (hbound : ∀ ω ∈ F, logLikelihood mu a m d ω.1 ≤ u) :
    Real.exp (-u) * (experimentLaw mu T).real F ≤
      (partialExperimentLaw mu T a m d).real F := by
  have hle : ENNReal.ofReal (Real.exp (-u)) * experimentLaw mu T F ≤
      partialExperimentLaw mu T a m d F := by
    rw [partialExperimentLaw_density mu T a m hm d, withDensity_apply _ hF, ← setLIntegral_const]
    apply lintegral_mono_ae
    apply (ae_restrict_iff' hF).mpr
    exact ae_of_all _ fun ω hw => ENNReal.ofReal_le_ofReal
      (Real.exp_monotone (neg_le_neg (hbound ω hw)))
  have hr := ENNReal.toReal_mono (measure_ne_top (partialExperimentLaw mu T a m d) F) hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), measureReal_def] using hr

theorem likelihood_local_lower (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (hm : m ≤ T)
    (d u : ℝ) (hK : 0 < K) (init rank : Fin K ≃ Fin K)
    (F : Set (RewardTape K T × ScoreTape K T)) (hF : MeasurableSet F)
    (hsub : F ⊆ lowEvent hK init rank a m T)
    (hbound : ∀ ω ∈ F, logLikelihood mu a m d ω.1 ≤ u) :
    Real.exp (-u) * (experimentLaw mu T).real F ≤
      (experimentLaw (alternative mu a d) T).real (lowEvent hK init rank a m T) := by
  calc
    _ ≤ (partialExperimentLaw mu T a m d).real F := partial_event_lower mu T a m hm d u F hF hbound
    _ ≤ (partialExperimentLaw mu T a m d).real (lowEvent hK init rank a m T) := measureReal_mono hsub
    _ = _ := lowEvent_partial_eq mu T a m d hK init rank

end FrontierRL.MOTS321.Lower

namespace FrontierRL.MOTS321.Lower

open MeasureTheory ProbabilityTheory Filter Topology Finset Set Policy
open scoped ENNReal BigOperators

private theorem logNat_top : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logNat_div_rpow_zero (k : ℝ) (hk : 0 < k) :
    Tendsto (fun T : ℕ => Real.log (T : ℝ) / (T : ℝ)^k) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hk).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

theorem logNat_div_zero : Tendsto (fun T : ℕ => Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using logNat_div_rpow_zero 1 zero_lt_one

theorem invLogNat_zero : Tendsto (fun T : ℕ => 1 / Real.log (T : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_inv_atTop_zero.comp logNat_top)

theorem gap_pos_of_best {K : ℕ} {mu : Fin K → ℝ} {b i : Fin K} (hb : uniqueBest mu b)
    (hi : i ≠ b) : 0 < gap mu b i := sub_pos.mpr (hb i hi)

theorem alternative_best {K : ℕ} {mu : Fin K → ℝ} {b a : Fin K} (hb : uniqueBest mu b)
    (d : ℝ) (hd : gap mu b a < d) : uniqueBest (alternative mu a d) a := by
  intro j hj
  have hmu : mu j ≤ mu b := by
    by_cases h : j = b
    · rw [h]
    · exact (hb j h).le
  simp [alternative, hj]
  unfold gap at hd
  linarith

theorem countUpper_eventually_log (upper : countUpperClaim) {K : ℕ} (hK : 0 < K)
    (hK2 : 2 ≤ K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b i : Fin K)
    (hb : uniqueBest mu b) (hi : i ≠ b) : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ T : ℕ in atTop, countMean hK init rank mu T i ≤ C * Real.log (T : ℝ) := by
  let g := gap mu b i
  have hg : 0 < g := gap_pos_of_best hb hi
  obtain ⟨C, hC, hupper⟩ := upper K hK hK2 init rank mu b hb i hi (g/4) (g/4)
    (by positivity) (by positivity) (by change g/4+g/4<g; linarith)
  let B : ℝ := 2/(g-g/4-g/4)^2
  have hB : 0 < B := by
    dsimp [B]
    have h : 0 < g-g/4-g/4 := by linarith
    positivity
  refine ⟨B+C, add_pos hB hC, ?_⟩
  filter_upwards [eventually_ge_atTop K, logNat_top.eventually_ge_atTop (1:ℝ)] with T hT hL
  have hu := hupper T hT
  have hrewrite : 2*Real.log (T : ℝ)/(gap mu b i - g/4-g/4)^2 = B * Real.log (T : ℝ) := by
    dsimp [B,g]; ring
  rw [hrewrite] at hu
  have hCL : C ≤ C * Real.log (T : ℝ) := by nlinarith
  linarith

theorem sumOther_eventually_log (upper : countUpperClaim) {K : ℕ} (hK : 0 < K)
    (hK2 : 2 ≤ K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K)
    (hb : uniqueBest mu b) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∑ i ∈ Finset.univ.erase b, countMean hK init rank mu T i ≤ C*Real.log (T : ℝ) := by
  classical
  let s := (Finset.univ : Finset (Fin K)).erase b
  have hex : ∀ i : Fin K, ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      i ∈ s → countMean hK init rank mu T i ≤ C*Real.log (T : ℝ) := by
    intro i
    by_cases hi : i = b
    · refine ⟨1, zero_lt_one, Eventually.of_forall fun T hmem => ?_⟩
      exact ((Finset.mem_erase.mp hmem).1 hi).elim
    · obtain ⟨C,hC,h⟩ := countUpper_eventually_log upper hK hK2 init rank mu b i hb hi
      exact ⟨C,hC,h.mono fun _ hu _ => hu⟩
  choose C hC hCev using hex
  have hsum : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨(∑ i ∈ s, C i)+1, by linarith, ?_⟩
  have hAll : ∀ᶠ T : ℕ in atTop, ∀ i : Fin K, i ∈ s →
      countMean hK init rank mu T i ≤ C i * Real.log (T : ℝ) := eventually_all.mpr hCev
  filter_upwards [hAll, logNat_top.eventually_ge_atTop 0] with T hT hL
  calc
    _ ≤ ∑ i ∈ s, C i*Real.log (T : ℝ) := Finset.sum_le_sum fun i hi => hT i hi
    _ = (∑ i ∈ s, C i)*Real.log (T : ℝ) := Finset.sum_mul _ _ _ |>.symm
    _ ≤ _ := by nlinarith

theorem mul_measure_le_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (hn : ∀ ω, 0 ≤ f ω)
    (S : Set Ω) (hS : MeasurableSet S) (z : ℝ) (hz : ∀ ω ∈ S, z ≤ f ω) :
    z * P.real S ≤ ∫ ω, f ω ∂P := by
  classical
  calc
    z * P.real S = ∫ ω, S.indicator (fun _ => z) ω ∂P := by
      rw [integral_indicator_const z hS, smul_eq_mul, mul_comm]
    _ ≤ _ := integral_mono ((integrable_const z).indicator hS) hf fun ω => by
      by_cases h : ω ∈ S
      · rw [Set.indicator_of_mem h]
        exact hz ω h
      · rw [Set.indicator_of_notMem h]
        exact hn ω

variable {K : ℕ}

theorem lowEvent_markov (hK : 0 < K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ)
    (T : ℕ) (a : Fin K) (m : ℕ) :
    ((T : ℝ)-m) * (experimentLaw mu T).real (lowEvent hK init rank a m T) ≤
      ∑ j ∈ Finset.univ.erase a, countMean hK init rank mu T j := by
  let f (ω : RewardTape K T × ScoreTape K T) : ℝ := (T:ℝ) - counts hK init rank ω.1 ω.2 T a
  have hInt : Integrable f (experimentLaw mu T) :=
    (integrable_const _).sub (integrable_counts hK init rank _ _ measurable_fst measurable_snd (experimentLaw mu T) T a)
  have hfn : ∀ ω, 0 ≤ f ω := fun ω => sub_nonneg.mpr (Nat.cast_le.mpr (counts_le_clock hK init rank ω.1 ω.2 T a))
  have hz : ∀ ω ∈ lowEvent hK init rank a m T, (T:ℝ)-m ≤ f ω := by
    intro ω hω
    change counts hK init rank ω.1 ω.2 T a ≤ m at hω
    exact sub_le_sub_left (Nat.cast_le.mpr hω) _
  have h := mul_measure_le_integral (experimentLaw mu T) hInt hfn _
    (lowEvent_measurable hK init rank a m T) _ hz
  have hsum := countMean_sum hK init rank mu T
  have hsum' := Finset.sum_erase_add (Finset.univ : Finset (Fin K))
    (fun j => countMean hK init rank mu T j) (Finset.mem_univ a)
  have hf : (∫ ω, f ω ∂experimentLaw mu T) = (T:ℝ)-countMean hK init rank mu T a := by
    unfold f countMean
    rw [integral_sub (integrable_const _) (integrable_counts hK init rank _ _ measurable_fst measurable_snd (experimentLaw mu T) T a)]
    simp
  rw [hf] at h
  linarith

theorem countMean_lower_tail (hK : 0 < K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ)
    (T : ℕ) (a : Fin K) (m : ℕ) :
    (m : ℝ) * (experimentLaw mu T).real ((lowEvent hK init rank a m T)ᶜ) ≤
      countMean hK init rank mu T a := by
  apply mul_measure_le_integral (experimentLaw mu T)
    (integrable_counts hK init rank _ _ measurable_fst measurable_snd (experimentLaw mu T) T a)
    (fun _ => Nat.cast_nonneg _) _ (lowEvent_measurable hK init rank a m T).compl
  intro ω hω
  change ¬ counts hK init rank ω.1 ω.2 T a ≤ m at hω
  exact Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hω))

end FrontierRL.MOTS321.Lower
namespace FrontierRL.MOTS321.Lower

open MeasureTheory ProbabilityTheory Filter Topology Finset Set Policy
open scoped ENNReal BigOperators

noncomputable def thresholdCount (c : ℝ) (T : ℕ) : ℕ := ⌊c*Real.log (T : ℝ)⌋₊

private theorem logNat_top' : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem thresholdFacts {c : ℝ} (hc : 0 < c) : ∀ᶠ T : ℕ in atTop,
    0 < T ∧ 0 < Real.log (T : ℝ) ∧ 0 < thresholdCount c T ∧
    thresholdCount c T ≤ T ∧ (thresholdCount c T : ℝ) ≤ c*Real.log (T : ℝ) ∧
    (thresholdCount c T : ℝ) ≤ (T : ℝ)/2 := by
  have hlog := logNat_top'.eventually_ge_atTop (max (1:ℝ) (1/c))
  have hsmall : ∀ᶠ T : ℕ in atTop, c*(Real.log (T : ℝ)/(T : ℝ)) < (1:ℝ)/2 :=
    (by
      have h : Tendsto (fun T : ℕ => c*(Real.log (T:ℝ)/(T:ℝ))) atTop (𝓝 0) := by
        simpa using logNat_div_zero.const_mul c
      exact h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  filter_upwards [eventually_ge_atTop (1:ℕ), hlog, hsmall] with T hT hL hs
  have hTr : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < Real.log (T:ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
  have hlarge : 1 ≤ c*Real.log (T:ℝ) := by
    have hu := (div_le_iff₀ hc).mp ((le_max_right (1:ℝ) (1/c)).trans hL)
    nlinarith
  have hm : (thresholdCount c T:ℝ) ≤ c*Real.log (T:ℝ) := Nat.floor_le (mul_nonneg hc.le hLpos.le)
  have hs' : c*Real.log (T:ℝ) < (T:ℝ)/2 := by
    rw [← mul_div_assoc] at hs
    have hh := (div_lt_iff₀ hTr).mp hs
    nlinarith
  have hmTreal : (thresholdCount c T:ℝ) ≤ (T:ℝ) := hm.trans (hs'.le.trans (by linarith))
  have hmT : thresholdCount c T ≤ T := Nat.cast_le.mp hmTreal
  exact ⟨by omega, hLpos, Nat.floor_pos.mpr hlarge, hmT, hm, hm.trans hs'.le⟩

theorem thresholdCount_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ => (thresholdCount c T:ℝ)/Real.log (T:ℝ)) atTop (𝓝 c) := by
  have hlower : Tendsto (fun T : ℕ => c-1/Real.log (T:ℝ)) atTop (𝓝 c) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub invLogNat_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [thresholdFacts hc] with T h
    have hfl : c*Real.log (T:ℝ) < (thresholdCount c T : ℝ)+1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ h.2.1]
    have hd : (1/Real.log (T:ℝ))*Real.log (T:ℝ) = 1 :=
      div_mul_cancel₀ _ h.2.1.ne'
    rw [sub_mul, hd]
    linarith
  · filter_upwards [thresholdFacts hc] with T h
    exact (div_le_iff₀ h.2.1).mpr h.2.2.2.2.1

variable {K : ℕ}

private theorem experiment_reward_event (mu : Fin K → ℝ) (T : ℕ) (S : Set (RewardTape K T)) :
    (experimentLaw mu T).real (Prod.fst ⁻¹' S) = (rewardLaw mu T).real S := by
  have hS : (Prod.fst ⁻¹' S : Set (RewardTape K T × ScoreTape K T)) = S ×ˢ Set.univ := by
    ext ω; simp
  rw [hS, experimentLaw, measureReal_prod_prod]
  simp

theorem logLikelihood_measurable (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ) (d : ℝ) :
    Measurable (logLikelihood (T:=T) mu a m d) := by
  unfold logLikelihood
  exact measurable_const.sub (measurable_const.mul (measurable_centeredSum mu a m))

theorem likelihood_exception_bound (mu : Fin K → ℝ) (T : ℕ) (a : Fin K) (m : ℕ)
    (hm : 0 < m) (hmT : m ≤ T) (d c κ : ℝ) (hd : 0 < d) (hc : 0 < c) (hκ : 0 < κ)
    (hL : 0 < Real.log (T:ℝ)) (hmcap : (m:ℝ) ≤ c*Real.log (T:ℝ))
    (hslack : c*d^2/2 ≤ 1-2*κ) :
    (experimentLaw mu T).real {ω | (1-κ)*Real.log (T:ℝ) < logLikelihood mu a m d ω.1} ≤
      Real.exp (-(κ^2/(2*d^2*c))*Real.log (T:ℝ)) := by
  let L := Real.log (T:ℝ)
  let u := κ*L/d
  let rate := κ^2/(2*d^2*c)
  have hu : 0 ≤ u := by dsimp [u,L]; positivity
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hmean : (m:ℝ)*d^2/2 ≤ (1-2*κ)*L := by
    calc
      _ ≤ (c*L)*d^2/2 := by gcongr
      _ = (c*d^2/2)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hslack hL.le
  have hsub : {ω : RewardTape K T × ScoreTape K T |
      (1-κ)*L < logLikelihood mu a m d ω.1} ⊆
      Prod.fst ⁻¹' {r | u ≤ -centeredSum mu r a m} := by
    intro ω hω
    change (1-κ)*L < logLikelihood mu a m d ω.1 at hω
    unfold logLikelihood at hω
    change κ*L/d ≤ -centeredSum mu ω.1 a m
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have hmeas : (experimentLaw mu T).real {ω | (1-κ)*L < logLikelihood mu a m d ω.1} ≤
      Real.exp (-(u^2/(2*(m:ℝ)))) := by
    calc
      _ ≤ (experimentLaw mu T).real (Prod.fst ⁻¹' {r | u ≤ -centeredSum mu r a m}) := measureReal_mono hsub
      _ = (rewardLaw mu T).real {r | u ≤ -centeredSum mu r a m} := experiment_reward_event mu T _
      _ ≤ _ := Gaussian.checkedGaussianLower mu T a m hm hmT u hu
  have hprod := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmcap (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg hrate.le hL.le)
  have heq : (rate*L)*(2*(c*L)) = u^2 := by
    dsimp [rate,u]
    field_simp
  have harg : rate*L ≤ u^2/(2*(m:ℝ)) := (le_div_iff₀ (by positivity)).mpr (hprod.trans_eq heq)
  exact hmeas.trans (Real.exp_le_exp.mpr (by linarith))

end FrontierRL.MOTS321.Lower
namespace FrontierRL.MOTS321.Lower

open MeasureTheory ProbabilityTheory Filter Topology Finset Set Policy
open scoped ENNReal BigOperators

variable {K : ℕ}

private theorem exp_log_decay (r : ℝ) (hr : 0 < r) :
    Tendsto (fun T : ℕ => Real.exp (-r * Real.log (T:ℝ))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun T : ℕ => Real.log (T:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hr hlog)
  simpa only [Function.comp_apply, neg_mul] using h

theorem lowEvent_probability_vanishes (upper : countUpperClaim) (hK : 0 < K)
    (hK2 : 2 ≤ K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b a : Fin K)
    (hb : uniqueBest mu b) (ha : a ≠ b) (d c : ℝ) (hd : gap mu b a < d)
    (hc : 0 < c) (hcd : c*d^2/2 < 1) :
    Tendsto (fun T : ℕ => (experimentLaw mu T).real
      (lowEvent hK init rank a (thresholdCount c T) T)) atTop (𝓝 0) := by
  let ν := alternative mu a d
  have hd0 : 0 < d := (gap_pos_of_best hb ha).trans hd
  have hν : uniqueBest ν a := alternative_best hb d hd
  obtain ⟨C,hC,hCev⟩ := sumOther_eventually_log upper hK hK2 init rank ν a hν
  let κ : ℝ := (1-c*d^2/2)/4
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hslack : c*d^2/2 ≤ 1-2*κ := by dsimp [κ]; linarith
  let rate : ℝ := κ^2/(2*d^2*c)
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hzero : Tendsto (fun T : ℕ => 2*C*(Real.log (T:ℝ)/(T:ℝ)^κ) +
      Real.exp (-rate*Real.log (T:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      ((logNat_div_rpow_zero κ hκ).const_mul (2*C)).add (exp_log_decay rate hrate)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [thresholdFacts hc, hCev] with T ht hCsum
    obtain ⟨hT,hL,hm,hmT,hmcap,hmhalf⟩ := ht
    let m := thresholdCount c T
    let L := Real.log (T:ℝ)
    let u := (1-κ)*L
    let E := lowEvent hK init rank a m T
    let F := E ∩ {ω : RewardTape K T × ScoreTape K T | logLikelihood mu a m d ω.1 ≤ u}
    let D := {ω : RewardTape K T × ScoreTape K T | u < logLikelihood mu a m d ω.1}
    let P := experimentLaw mu T
    let Q := experimentLaw ν T
    have hTr : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
    have hE : MeasurableSet E := lowEvent_measurable hK init rank a m T
    have hF : MeasurableSet F := hE.inter (measurableSet_le
      ((logLikelihood_measurable mu T a m d).comp measurable_fst) measurable_const)
    have hAlt : Q.real E ≤ 2*C*L/(T:ℝ) := by
      have hmark := lowEvent_markov hK init rank ν T a m
      change ((T:ℝ)-m)*Q.real E ≤ _ at hmark
      have hhalf : (T:ℝ)/2 ≤ (T:ℝ)-m := by dsimp [m]; linarith
      have hmul := mul_le_mul_of_nonneg_right hhalf (measureReal_nonneg (μ:=Q) (s:=E))
      apply (le_div_iff₀ hTr).mpr
      have hle := hmul.trans (hmark.trans hCsum)
      dsimp [L]
      linarith
    have hlocal : Real.exp (-u)*P.real F ≤ Q.real E :=
      likelihood_local_lower mu T a m hmT d u hK init rank F hF Set.inter_subset_left
        (fun _ hω => hω.2)
    have hfactor : Real.exp (-u)*(T:ℝ) = (T:ℝ)^κ := by
      calc
        _ = Real.exp (-u)*Real.exp L := by rw [Real.exp_log hTr]
        _ = Real.exp (-u+L) := (Real.exp_add _ _).symm
        _ = (T:ℝ)^κ := by
          rw [Real.rpow_def_of_pos hTr]
          congr 1
          dsimp [u,L]
          ring
    have hFprob : P.real F ≤ 2*C*(L/(T:ℝ)^κ) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hTr κ)).mpr
      rw [← hfactor]
      calc
        _ = (Real.exp (-u)*P.real F)*(T:ℝ) := by ring
        _ ≤ (2*C*L/(T:ℝ))*(T:ℝ) := mul_le_mul_of_nonneg_right (hlocal.trans hAlt) hTr.le
        _ = _ := div_mul_cancel₀ _ hTr.ne'
    have hDprob : P.real D ≤ Real.exp (-rate*L) :=
      likelihood_exception_bound mu T a m hm hmT d c κ hd0 hc hκ hL hmcap hslack
    have hsub : E ⊆ F ∪ D := by
      intro ω hω
      by_cases h : logLikelihood mu a m d ω.1 ≤ u
      · exact Or.inl ⟨hω,h⟩
      · exact Or.inr (lt_of_not_ge h)
    exact (measureReal_mono (μ:=P) hsub).trans
      ((measureReal_union_le F D).trans (add_le_add hFprob hDprob))

theorem lower_bound_eventually (upper : countUpperClaim) (hK : 0 < K) (hK2 : 2 ≤ K)
    (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b a : Fin K) (hb : uniqueBest mu b)
    (ha : a ≠ b) (d c : ℝ) (hd : gap mu b a < d) (hc : 0 < c) (hcd : c*d^2/2 < 1)
    (q : ℝ) (hq : q < c) : ∀ᶠ T : ℕ in atTop,
      q < countMean hK init rank mu T a / Real.log (T:ℝ) := by
  let p (T : ℕ) : ℝ := (experimentLaw mu T).real
      (lowEvent hK init rank a (thresholdCount c T) T)
  have hP : Tendsto p atTop (𝓝 0) :=
    lowEvent_probability_vanishes upper hK hK2 init rank mu b a hb ha d c hd hc hcd
  have hComplement : Tendsto (fun T => 1-p T) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hP
  have hproduct : Tendsto (fun T : ℕ =>
      ((thresholdCount c T:ℝ)/Real.log (T:ℝ))*(1-p T)) atTop (𝓝 c) := by
    simpa only [mul_one] using (thresholdCount_ratio hc).mul hComplement
  filter_upwards [hproduct.eventually (lt_mem_nhds hq), thresholdFacts hc] with T hg ht
  have hTail := countMean_lower_tail hK init rank mu T a (thresholdCount c T)
  have hcompl : (experimentLaw mu T).real ((lowEvent hK init rank a (thresholdCount c T) T)ᶜ) = 1-p T := by
    rw [measureReal_compl (lowEvent_measurable hK init rank a (thresholdCount c T) T)]
    simp [p]
  rw [hcompl] at hTail
  apply hg.trans_le
  apply (le_div_iff₀ ht.2.1).mpr
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ht.2.1.ne']
  exact hTail

end FrontierRL.MOTS321.Lower
namespace FrontierRL.MOTS321.Lower

open MeasureTheory ProbabilityTheory Filter Topology Finset Set Policy
open scoped ENNReal BigOperators

private noncomputable def slackSeq (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

private theorem slackSeq_pos (n : ℕ) : 0 < slackSeq n := by unfold slackSeq; positivity

private theorem slackSeq_zero : Tendsto slackSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem choose_upper_slack (g q : ℝ) (hg : 0 < g) (hq : 2/g^2 < q) :
    ∃ e : ℝ, 0 < e ∧ e+e<g ∧ 2/(g-e-e)^2<q := by
  have hgap : Tendsto (fun n : ℕ => g-slackSeq n-slackSeq n) atTop (𝓝 g) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub slackSeq_zero).sub slackSeq_zero
  have hlim : Tendsto (fun n : ℕ => 2/(g-slackSeq n-slackSeq n)^2) atTop (𝓝 (2/g^2)) :=
    tendsto_const_nhds.div (hgap.pow 2) (pow_ne_zero _ hg.ne')
  obtain ⟨n, hn₁,hn₂⟩ := ((slackSeq_zero.eventually (gt_mem_nhds (by positivity : 0 < g/2))).and
    (hlim.eventually (gt_mem_nhds hq))).exists
  exact ⟨slackSeq n, slackSeq_pos n, by linarith, hn₂⟩

private theorem choose_lower_slack (g c : ℝ) (hg : 0 < g) (hc : c < 2/g^2) :
    ∃ d : ℝ, g < d ∧ c*d^2/2<1 := by
  have hm : c*g^2 < 2 := (lt_div_iff₀ (by positivity)).mp hc
  have hgap : Tendsto (fun n : ℕ => g+slackSeq n) atTop (𝓝 g) := by
    simpa only [add_zero] using tendsto_const_nhds.add slackSeq_zero
  have hlim : Tendsto (fun n : ℕ => c*(g+slackSeq n)^2/2) atTop (𝓝 (c*g^2/2)) :=
    ((hgap.pow 2).const_mul c).div_const 2
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by linarith : c*g^2/2<1))).exists
  exact ⟨g+slackSeq n, lt_add_of_pos_right _ (slackSeq_pos n), hn⟩

theorem checkedExactCount : countUpperClaim → exactCountClaim := by
  intro upper K hK hK2 init rank mu b hb i hi
  let g := gap mu b i
  have hg : 0 < g := gap_pos_of_best hb hi
  apply tendsto_order.2
  constructor
  · intro q hq
    change q < 2/g^2 at hq
    let c := (max q 0+2/g^2)/2
    have htarget : 0 < 2/g^2 := by positivity
    have hmax : max q 0 < 2/g^2 := max_lt hq htarget
    have hc : 0 < c := by dsimp [c]; linarith [le_max_right q (0:ℝ)]
    have hcq : q < c := by dsimp [c]; linarith [le_max_left q (0:ℝ)]
    have hct : c < 2/g^2 := by dsimp [c]; linarith
    obtain ⟨d, hd, hcd⟩ := choose_lower_slack g c hg hct
    exact lower_bound_eventually upper hK hK2 init rank mu b i hb hi d c hd hc hcd q hcq
  · intro q hq
    change 2/g^2 < q at hq
    obtain ⟨e,he,heg,heq⟩ := choose_upper_slack g q hg hq
    obtain ⟨C,hC,hupper⟩ := upper K hK hK2 init rank mu b hb i hi e e he he heg
    let B := 2/(g-e-e)^2
    have hlim : Tendsto (fun T : ℕ => B+C/Real.log (T:ℝ)) atTop (𝓝 B) := by
      have h : Tendsto (fun T : ℕ => C*(1/Real.log (T:ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using invLogNat_zero.const_mul C
      simpa only [mul_one_div, add_zero] using tendsto_const_nhds.add h
    have hlog : ∀ᶠ T : ℕ in atTop, 0 < Real.log (T:ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    filter_upwards [hlim.eventually (gt_mem_nhds heq), hlog, eventually_ge_atTop K] with T hqT hL hT
    apply lt_of_le_of_lt _ hqT
    apply (div_le_iff₀ hL).mpr
    have hu := hupper T hT
    change countMean hK init rank mu T i ≤ 2*Real.log (T:ℝ)/(g-e-e)^2+C at hu
    rw [add_mul, div_mul_cancel₀ C hL.ne']
    have heq' : B*Real.log (T:ℝ) = 2*Real.log (T:ℝ)/(g-e-e)^2 := by dsimp [B]; ring
    rw [heq']
    exact hu

end FrontierRL.MOTS321.Lower
namespace FrontierRL.MOTS321.Conclusion

open MeasureTheory Filter Topology Finset Policy

theorem lowEstimate : Minimax.lowBound := by
  obtain ⟨A, ha, he⟩ := Cap.checkedCap
  obtain ⟨B, hb, hf⟩ := Blocks.checkedTruncate
  refine ⟨A+B, add_pos ha hb, ?_⟩
  intro K T hK hk ht init rank mu b δ hδ
  refine (Charge.checkedCharge hK init rank mu b δ T).trans ?_
  refine (add_le_add (he K T hk ht mu b δ hδ) (hf K T hk ht mu b δ hδ)).trans ?_
  rw [mul_div_assoc, mul_assoc B, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (by positivity))

theorem countsToRegret (hc : exactCountClaim) : exactRegretClaim := by
  intro K hK hk init rank mu b h
  let S := Finset.univ.filter (fun i : Fin K => i ≠ b)
  have hexp (T : ℕ) :
      regret hK init rank mu T b / Real.log (T:ℝ) =
        ∑ i ∈ S, gap mu b i * (countMean hK init rank mu T i / Real.log (T:ℝ)) := by
    rw [regret, Finset.sum_div]
    simp_rw [← mul_div_assoc]
    apply Eq.symm
    exact sum_subset (filter_subset _ _) (by
      intro i hi hn
      have : i = b := by simpa [S] using hn
      subst i
      simp [gap])
  simp_rw [hexp]
  apply tendsto_finset_sum
  intro i hi
  have hne : i ≠ b := (mem_filter.mp hi).2
  have hg : 0 < gap mu b i := sub_pos.mpr (h i hne)
  have he : gap mu b i * (2 / gap mu b i ^ 2) = 2 / gap mu b i := by
    field_simp
  rw [← he]
  exact tendsto_const_nhds.mul (hc K hK hk init rank mu b h i hne)

end FrontierRL.MOTS321.Conclusion
namespace FrontierRL.MOTS321.Certificate

open MeasureTheory Filter Topology Policy
open scoped ENNReal

def clipping : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ), 2 ≤ K → K ≤ T →
    ∀ (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ), 0 < δ →
      (T:ℝ) * (rewardLaw mu T).real {r | ¬ goodCap mu b δ r} ≤ C * (K : ℝ) / δ^2

theorem checkedClipping : clipping := Cap.checkedCap

def totalLowScore : Prop :=
  ∀ (K T : ℕ) (hK : 0<K) (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ)
    (b : Fin K) (δ : ℝ),
      (∫ ω : RewardTape K T × ScoreTape K T,
        (lowCount hK init rank mu b δ ω.1 ω.2 : ℝ) ∂experimentLaw mu T) ≤
        (T : ℝ) * (rewardLaw mu T).real {r | ¬goodCap mu b δ r} +
        ∫ r, min (T : ℝ) (totalCharge mu b δ r) ∂rewardLaw mu T

theorem checkedTotalLowScore : totalLowScore :=
  fun _ T hK init rank mu b δ => Charge.checkedCharge hK init rank mu b δ T

def fractionalMoment : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ), 2 ≤ K → K ≤ T →
    ∀ (mu : Fin K → ℝ) (b : Fin K) (δ : ℝ), 0 < δ →
      (∫⁻ r : RewardTape K T,
        ENNReal.ofReal ((totalCharge mu b δ r)^(2/3:ℝ)) ∂rewardLaw mu T) ≤
      ENNReal.ofReal (C * δ^(-(4/3:ℝ)))

theorem checkedFractionalMoment : fractionalMoment := Blocks.checkedFractionalCharge

def uniformCharge : Prop := Minimax.lowBound

theorem checkedUniformCharge : uniformCharge := Conclusion.lowEstimate

def largeGapCost : Prop := Minimax.largeLowClaim

theorem checkedLargeGapCost : largeGapCost :=
  Minimax.checkedLargeLow checkedUniformCharge

def worstCase : Prop := minimaxClaim

theorem checkedWorstCase : worstCase := Minimax.checkedMinimax checkedUniformCharge

def countUpper : Prop := countUpperClaim

theorem checkedCountUpper : countUpper :=
  Fixed.checkedCountUpperWithCap checkedClipping

def countLimit : Prop := exactCountClaim

theorem checkedCountLimit : countLimit := Lower.checkedExactCount checkedCountUpper

def regretLimit : Prop := exactRegretClaim

theorem checkedRegretLimit : regretLimit := Conclusion.countsToRegret checkedCountLimit

-- Both bounds use the same finite-tape policy, including the same cap and score variance.
def simultaneousOptimality : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ) (hK : 0 < K), 2 ≤ K → K ≤ T →
    ∀ (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K), uniqueBest mu b →
      regret hK init rank mu T b ≤
        C * (Real.sqrt ((K : ℝ) * (T : ℝ)) + ∑ i, gap mu b i)) ∧
  (∀ (K : ℕ) (hK : 0 < K), 2 ≤ K →
    ∀ (init rank : Fin K ≃ Fin K) (mu : Fin K → ℝ) (b : Fin K), uniqueBest mu b →
      Tendsto (fun T : ℕ => regret hK init rank mu T b / Real.log (T : ℝ))
        atTop (𝓝 (∑ i ∈ Finset.univ.filter (fun i => i ≠ b), 2 / gap mu b i)))

theorem checkedSimultaneousOptimality : simultaneousOptimality :=
  ⟨checkedWorstCase, checkedRegretLimit⟩

end FrontierRL.MOTS321.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.MOTS321.Certificate.clipping := FrontierRL.MOTS321.Certificate.checkedClipping
#print axioms FrontierRL.MOTS321.Certificate.checkedClipping
example : FrontierRL.MOTS321.Certificate.totalLowScore := FrontierRL.MOTS321.Certificate.checkedTotalLowScore
#print axioms FrontierRL.MOTS321.Certificate.checkedTotalLowScore
example : FrontierRL.MOTS321.Certificate.fractionalMoment := FrontierRL.MOTS321.Certificate.checkedFractionalMoment
#print axioms FrontierRL.MOTS321.Certificate.checkedFractionalMoment
example : FrontierRL.MOTS321.Certificate.uniformCharge := FrontierRL.MOTS321.Certificate.checkedUniformCharge
#print axioms FrontierRL.MOTS321.Certificate.checkedUniformCharge
example : FrontierRL.MOTS321.Certificate.largeGapCost := FrontierRL.MOTS321.Certificate.checkedLargeGapCost
#print axioms FrontierRL.MOTS321.Certificate.checkedLargeGapCost
example : FrontierRL.MOTS321.Certificate.worstCase := FrontierRL.MOTS321.Certificate.checkedWorstCase
#print axioms FrontierRL.MOTS321.Certificate.checkedWorstCase
example : FrontierRL.MOTS321.Certificate.countUpper := FrontierRL.MOTS321.Certificate.checkedCountUpper
#print axioms FrontierRL.MOTS321.Certificate.checkedCountUpper
example : FrontierRL.MOTS321.Certificate.countLimit := FrontierRL.MOTS321.Certificate.checkedCountLimit
#print axioms FrontierRL.MOTS321.Certificate.checkedCountLimit
example : FrontierRL.MOTS321.Certificate.regretLimit := FrontierRL.MOTS321.Certificate.checkedRegretLimit
#print axioms FrontierRL.MOTS321.Certificate.checkedRegretLimit
example : FrontierRL.MOTS321.Certificate.simultaneousOptimality := FrontierRL.MOTS321.Certificate.checkedSimultaneousOptimality
#print axioms FrontierRL.MOTS321.Certificate.checkedSimultaneousOptimality

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

set_option autoImplicit false

namespace FrontierRL.Maillard320

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def avg (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, x j) / (n:ℝ)

noncomputable def divergence (x y : ℝ) : ℝ :=
  x/y - 1 - Real.log (x/y)

noncomputable def weight (n : ℕ) (x y : ℝ) : ℝ :=
  Real.exp (-(n:ℝ) * divergence x (max x y))

noncomputable def chance (n m : ℕ) (x y : ℝ) : ℝ :=
  weight m y x / (weight n x y + weight m y x)

-- Count of arm two after one pull of each arm and then t adaptive pulls.
-- The left and right pre-generated streams use indices beginning at zero.
noncomputable def pulls (x z u : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
    let m := pulls x z u t
    let n := t+2-m
    if u t < chance n m (avg x n) (avg z m) then m+1 else m

noncomputable def hits (u : ℕ → ℝ) (β : ℝ) (T : ℕ) : ℕ :=
  ((Finset.Ico (T/2) (T-2)).filter fun j => u j < (T:ℝ)^(-β)).card

def Regular (x : ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ n : ℕ, 0 < x n) ∧ Tendsto (avg x) atTop (𝓝 a)

variable {Ω : Type*} [MeasurableSpace Ω]

structure Rewards (P : Measure Ω) (X : ℕ → Ω → ℝ) (a : ℝ) : Prop where
  meas : ∀ j, Measurable (X j)
  indep : iIndepFun X P
  law : ∀ j, Measure.map (X j) P = expMeasure (1/a)

structure Uniforms (P : Measure Ω) (U : ℕ → Ω → ℝ) : Prop where
  meas : ∀ j, Measurable (U j)
  indep : iIndepFun U P
  cdf : ∀ (j : ℕ) (r : ℝ), r ∈ Set.Icc (0:ℝ) 1 → P.real {ω | U j ω < r} = r

structure Experiment (P : Measure Ω) (X Z U : ℕ → Ω → ℝ) (a b : ℝ) : Prop where
  pos : 0 < b
  gap : b < a
  left : Rewards P X a
  right : Rewards P Z b
  coins : Uniforms P U
  independentRewards : IndepFun (fun ω i => X i ω) (fun ω i => Z i ω) P
  independentCoins : IndepFun (fun ω => ((fun i => X i ω), (fun i => Z i ω)))
    (fun ω i => U i ω) P

noncomputable def count (X Z U : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℕ :=
  pulls (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω) (T-2)

end FrontierRL.Maillard320
namespace FrontierRL.Maillard320.Strategy

open Filter Topology Real Finset

-- The directed exponential KL is strictly positive for distinct means.
theorem divergence_pos {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    0 < divergence b a := by
  have ha := hb.trans hab
  have hp := div_pos hb ha
  have hlt : b/a < 1 := (div_lt_one ha).mpr hab
  have hlog := Real.log_lt_sub_one_of_pos hp hlt.ne
  unfold divergence
  linarith

theorem divergence_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ divergence x y := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  unfold divergence
  linarith

theorem avg_pos {x : ℕ → ℝ} (hx : ∀ j, 0 < x j) {n : ℕ} (hn : 0 < n) :
    0 < avg x n := by
  unfold avg
  apply div_pos (Finset.sum_pos (fun j _ => hx j)
    (Finset.nonempty_range_iff.mpr hn.ne')) (by exact_mod_cast hn)

theorem weight_pos (n : ℕ) (x y : ℝ) : 0 < weight n x y :=
  Real.exp_pos _

theorem weight_le_one (n : ℕ) {x y : ℝ} (hx : 0 < x) :
    weight n x y ≤ 1 := by
  unfold weight
  apply Real.exp_le_one_iff.mpr
  have hdiv := divergence_nonneg hx (hx.trans_le (le_max_left x y))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hdiv

-- The chance of selecting arm two is at least half its raw weight.
theorem chance_lower (n m : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    weight m y x / 2 ≤ chance n m x y := by
  have hpos : 0 < weight n x y + weight m y x :=
    add_pos (weight_pos n x y) (weight_pos m y x)
  have htwo : weight n x y + weight m y x ≤ 2 := by
    linarith [weight_le_one n (y := y) hx, weight_le_one m (y := x) hy]
  unfold chance
  apply (le_div_iff₀ hpos).mpr
  calc
    weight m y x / 2 * (weight n x y + weight m y x) ≤
        weight m y x / 2 * 2 :=
      mul_le_mul_of_nonneg_left htwo (div_nonneg (weight_pos m y x).le (by norm_num))
    _ = _ := by ring

-- Both pull counts are positive at each adaptive decision.
theorem pulls_bounds (x z u : ℕ → ℝ) (t : ℕ) :
    1 ≤ pulls x z u t ∧ pulls x z u t ≤ t+1 := by
  induction t with
  | zero => simp [pulls]
  | succ t ih =>
    simp only [pulls]
    split <;> omega

theorem pulls_step_mono (x z u : ℕ → ℝ) (t : ℕ) :
    pulls x z u t ≤ pulls x z u (t+1) := by
  simp only [pulls]
  split <;> omega

theorem pulls_mono (x z u : ℕ → ℝ) : Monotone (pulls x z u) :=
  monotone_nat_of_le_succ (pulls_step_mono x z u)

theorem pulls_step_hit (x z u : ℕ → ℝ) (t : ℕ)
    (h : u t < chance (t+2-pulls x z u t) (pulls x z u t)
      (avg x (t+2-pulls x z u t)) (avg z (pulls x z u t))) :
    pulls x z u (t+1) = pulls x z u t + 1 := by
  simp only [pulls, if_pos h]

-- The logarithmic cost of a raw arm-two weight varies continuously
-- with the two positive empirical means.
theorem continuousAt_reverseD {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun p : ℝ × ℝ => divergence p.2 (max p.1 p.2)) (a,b) := by
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) :=
    continuous_fst.max continuous_snd
  have hden : 0 < max a b := ha.trans_le (le_max_left _ _)
  have hquot : ContinuousAt (fun p : ℝ × ℝ => p.2 / max p.1 p.2) (a,b) :=
    continuous_snd.continuousAt.div hmax.continuousAt hden.ne'
  have hlog := hquot.log (show b/max a b ≠ 0 from (div_pos hb hden).ne')
  unfold divergence
  exact (hquot.sub continuousAt_const).sub hlog

-- Simultaneously large counts give a deterministic upper cap on
-- the empirical divergence against the empirically best arm.
theorem regularLargeScore (x z : ℕ → ℝ) {a b c : ℝ}
    (hb : 0 < b) (hab : b < a) (hx : Regular x a) (hz : Regular z b)
    (hc : divergence b a < c) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      divergence (avg z m) (max (avg x n) (avg z m)) ≤ c := by
  have ha := hb.trans hab
  have hcont := continuousAt_reverseD ha hb
  have hlt : divergence b (max a b) < c := by
    simpa only [max_eq_left hab.le] using hc
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), divergence p.2 (max p.1 p.2) < c :=
    hcont.eventually_lt continuousAt_const hlt
  obtain ⟨ε,hε,hεbound⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨Nx,hNx⟩ := (Metric.tendsto_atTop.mp hx.2) ε hε
  obtain ⟨Nz,hNz⟩ := (Metric.tendsto_atTop.mp hz.2) ε hε
  refine ⟨max Nx Nz, ?_⟩
  intro n m hn hm
  have hdist : dist (avg x n, avg z m) (a,b) < ε := by
    rw [Prod.dist_eq]
    exact max_lt (hNx n ((le_max_left _ _).trans hn)) (hNz m ((le_max_right _ _).trans hm))
  exact (hεbound hdist).le

-- At small positive inferior counts, the cost exponent is bounded
-- uniformly once the optimal empirical mean has settled.
theorem regularSmallScore (x z : ℕ → ℝ) {a : ℝ}
    (ha : 0 < a) (hx : Regular x a) (hz : ∀ j, 0 < z j)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < m → m < M →
      (m:ℝ)*divergence (avg z m) (max (avg x n) (avg z m)) ≤ C := by
  let B : ℕ → ℝ := fun m =>
    max 0 ((m:ℝ)*divergence (avg z m) (max a (avg z m))+1)
  let C := ∑ m ∈ range M, B m
  have hB : ∀ m, 0 ≤ B m := fun _ => le_max_left _ _
  have hC : 0 ≤ C := Finset.sum_nonneg (fun m _ => hB m)
  refine ⟨C,hC,?_⟩
  have hper : ∀ m ∈ range M, ∀ᶠ n : ℕ in atTop,
      (m:ℝ)*divergence (avg z m) (max (avg x n) (avg z m)) ≤ B m := by
    intro m _
    by_cases hm : m = 0
    · subst m
      exact Eventually.of_forall (fun _ => by simp only [Nat.cast_zero, zero_mul]; exact hB 0)
    · have hzpos := avg_pos hz (Nat.pos_of_ne_zero hm)
      have hd := (continuousAt_reverseD ha hzpos).tendsto.comp
        (hx.2.prodMk_nhds tendsto_const_nhds)
      have hd' : Tendsto (fun n : ℕ => (m:ℝ)*divergence (avg z m)
          (max (avg x n) (avg z m))) atTop
          (𝓝 ((m:ℝ)*divergence (avg z m) (max a (avg z m)))) :=
        tendsto_const_nhds.mul hd
      have hlt : (m:ℝ)*divergence (avg z m) (max a (avg z m)) < B m :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact hd'.eventually_le_const hlt
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_all_finset (range M)).mpr hper)
  refine ⟨N,?_⟩
  intro n m hn _ hm
  exact (hN n hn m (mem_range.mpr hm)).trans
    (Finset.single_le_sum (fun j _ => hB j) (mem_range.mpr hm))

end FrontierRL.Maillard320.Strategy
namespace FrontierRL.Maillard320.Strategy

open Filter Topology Real Finset Asymptotics

-- Uniform count-dependent lower selection bound for all sufficiently
-- large horizons. The cutoff for the optimal count is path-dependent,
-- while q and the exponent beta are fixed before the reward arrays.
theorem checkedChanceEventually (x z : ℕ → ℝ) {a b q β : ℝ}
    (hb : 0 < b) (hab : b < a) (hx : Regular x a) (hz : Regular z b)
    (hq : 0 < q) (hβ : q*divergence b a < β) :
    ∃ N : ℕ, ∀ᶠ T : ℕ in atTop, ∀ n m : ℕ,
      N ≤ n → 0 < n → 0 < m → (m:ℝ) < q*Real.log (T:ℝ) →
      (T:ℝ)^(-β) ≤ chance n m (avg x n) (avg z m) := by
  have ha := hb.trans hab
  have hd := divergence_pos hb hab
  have hβpos : 0 < β := (mul_pos hq hd).trans hβ
  have hβq : divergence b a < β/q :=
    (lt_div_iff₀ hq).mpr (by simpa only [mul_comm] using hβ)
  let c := (divergence b a + β/q)/2
  have hc : divergence b a < c := by dsimp [c]; linarith
  have hcpos := hd.trans hc
  have hcq : c < β/q := by dsimp [c]; linarith
  have hqc : q*c < β := by simpa only [mul_comm] using (lt_div_iff₀ hq).mp hcq
  obtain ⟨M,hM⟩ := regularLargeScore x z hb hab hx hz hc
  obtain ⟨C,hC,Nsmall,hNsmall⟩ := regularSmallScore x z ha hx hz.1 M
  refine ⟨max M Nsmall,?_⟩
  have htend (γ : ℝ) (hγ : 0 < γ) : Tendsto (fun T : ℕ => (T:ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow : ∀ᶠ T : ℕ in atTop, 2 ≤ (T:ℝ)^(β-q*c) :=
    (htend _ (sub_pos.mpr hqc)).eventually_ge_atTop 2
  have hsmall : ∀ᶠ T : ℕ in atTop, (T:ℝ)^(-β) ≤ Real.exp (-C)/2 :=
    ((tendsto_rpow_neg_atTop hβpos).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ), hpow, hsmall] with T hT hp hs
  intro n m hn hnpos hmpos hm
  have hxpos := avg_pos hx.1 hnpos
  have hzpos := avg_pos hz.1 hmpos
  have hchance := chance_lower n m hxpos hzpos
  by_cases hlarge : M ≤ m
  · have hD := hM n m ((le_max_left _ _).trans hn) hlarge
    have hTc : 0 < (T:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hT)
    have heq : (T:ℝ)^(-β) * (T:ℝ)^(β-q*c) = Real.exp (-(q*c)*Real.log (T:ℝ)) := by
      rw [← Real.rpow_add hTc, show -β + (β-q*c) = -(q*c) by ring,
        Real.rpow_def_of_pos hTc]
      congr 1
      ring
    have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hTc.le (-β))
    rw [heq] at hmul
    have ht : (T:ℝ)^(-β) ≤ Real.exp (-(q*c)*Real.log (T:ℝ))/2 := by linarith
    have hmD : (m:ℝ)*divergence (avg z m) (max (avg x n) (avg z m)) ≤
        (q*c)*Real.log (T:ℝ) := by
      calc
        (m:ℝ)*divergence (avg z m) (max (avg x n) (avg z m)) ≤ (m:ℝ)*c :=
          mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg m)
        _ ≤ (q*Real.log (T:ℝ))*c := mul_le_mul_of_nonneg_right hm.le hcpos.le
        _ = _ := by ring
    refine ht.trans ((div_le_div_of_nonneg_right ?_ (by norm_num)).trans hchance)
    unfold weight
    apply Real.exp_le_exp.mpr
    rw [max_comm (avg z m) (avg x n)]
    linarith
  · have hD := hNsmall n m ((le_max_right _ _).trans hn) hmpos (lt_of_not_ge hlarge)
    refine hs.trans ((div_le_div_of_nonneg_right ?_ (by norm_num)).trans hchance)
    unfold weight
    apply Real.exp_le_exp.mpr
    rw [max_comm (avg z m) (avg x n)]
    linarith

-- The log-scale count threshold is eventually at most a quarter
-- of the horizon, for every fixed positive q.
theorem logCountEventually {q : ℝ} (hq : 0 < q) :
    ∀ᶠ T : ℕ in atTop, q*Real.log (T:ℝ) ≤ (T:ℝ)/4 := by
  have hsmall := Real.isLittleO_log_id_atTop.bound (show 0 < (1:ℝ)/(4*q) by positivity)
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall
  filter_upwards [h] with T ht
  change ‖Real.log (T:ℝ)‖ ≤ (1/(4*q))*‖(T:ℝ)‖ at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg T : 0 ≤ (T:ℝ))] at ht
  calc
    q*Real.log (T:ℝ) ≤ q*|Real.log (T:ℝ)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hq.le
    _ ≤ q*((1/(4*q))*(T:ℝ)) := mul_le_mul_of_nonneg_left ht hq.le
    _ = (T:ℝ)/4 := by field_simp

-- Each hit that forces one increment consumes one count in the final
-- prefix. This finite telescoping statement works for an arbitrary coin
-- sequence, with no distributional assumption.
theorem hits_le_pulls_of_force (x z u : ℕ → ℝ) (β : ℝ) (T : ℕ)
    (hforce : ∀ t ∈ Finset.Ico (T/2) (T-2), u t < (T:ℝ)^(-β) →
      pulls x z u (t+1) = pulls x z u t+1) :
    (hits u β T:ℝ) ≤ (pulls x z u (T-2):ℝ) := by
  let F := (Finset.Ico (T/2) (T-2)).filter (fun j => u j < (T:ℝ)^(-β))
  let p := pulls x z u
  have hsub : F ⊆ Finset.range (T-2) := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
  calc
    (hits u β T:ℝ) = ∑ j ∈ F, (1:ℝ) := by simp [hits,F]
    _ = ∑ j ∈ F, ((p (j+1):ℝ)-(p j:ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hh := Finset.mem_filter.mp hj
      change 1 = (pulls x z u (j+1):ℝ)-(pulls x z u j:ℝ)
      rw [hforce j hh.1 hh.2, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ ∑ j ∈ Finset.range (T-2), ((p (j+1):ℝ)-(p j:ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
        sub_nonneg.mpr (by exact_mod_cast (pulls_step_mono x z u j)))
    _ = (p (T-2):ℝ)-(p 0:ℝ) := Finset.sum_range_sub (fun j => (p j:ℝ)) _
    _ ≤ (pulls x z u (T-2):ℝ) := sub_le_self _ (Nat.cast_nonneg _)

-- The deterministic typical-count comparison. Every sufficiently late
-- small uniform forces an inferior pull while its count is below q log T.
-- All reward-path cutoffs are independent of the uniform sequence.
theorem checkedHitsToPulls (x z : ℕ → ℝ) {a b q β : ℝ}
    (hb : 0 < b) (hab : b < a) (hx : Regular x a) (hz : Regular z b)
    (hq : 0 < q) (hβ : q*divergence b a < β) (_hβ₁ : β < 1) :
    ∀ᶠ T : ℕ in atTop, ∀ u : ℕ → ℝ,
      q*Real.log (T:ℝ) ≤ (hits u β T:ℝ) →
      q*Real.log (T:ℝ) ≤ (pulls x z u (T-2):ℝ) := by
  obtain ⟨N,hN⟩ := checkedChanceEventually x z hb hab hx hz hq hβ
  filter_upwards [hN, logCountEventually hq, eventually_ge_atTop (4*N:ℕ)]
    with T hchance hlog hTN
  intro u hhit
  by_contra! hlow
  have hforce : ∀ t ∈ Finset.Ico (T/2) (T-2), u t < (T:ℝ)^(-β) →
      pulls x z u (t+1) = pulls x z u t+1 := by
    intro t ht hw
    let m := pulls x z u t
    let n := t+2-m
    have htb := Finset.mem_Ico.mp ht
    have hmpos : 0 < m := (pulls_bounds x z u t).1
    have hmb : m ≤ t+1 := (pulls_bounds x z u t).2
    have hnpos : 0 < n := by dsimp [n]; omega
    have hm : (m:ℝ) < q*Real.log (T:ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast (pulls_mono x z u htb.2.le)) hlow
    have htN : T ≤ 2*t+1 := by omega
    have htR : (T:ℝ) ≤ 2*(t:ℝ)+1 := by exact_mod_cast htN
    have hNR : 4*(N:ℝ) ≤ (T:ℝ) := by exact_mod_cast hTN
    have hnc : (n:ℝ) = (t:ℝ)+2-(m:ℝ) := by
      dsimp [n]
      rw [Nat.cast_sub (by omega : m ≤ t+2)]
      push_cast
      ring
    have hnN : N ≤ n := by
      have hh : (N:ℝ) ≤ (n:ℝ) := by linarith
      exact_mod_cast hh
    have hprob := hchance n m hnN hnpos hmpos hm
    exact pulls_step_hit x z u t (hw.trans_le hprob)
  exact (not_le_of_gt hlow) (hhit.trans (hits_le_pulls_of_force x z u β T hforce))

-- A beta can be chosen from q and the two true means alone.
theorem checkedExistsBeta (x z : ℕ → ℝ) {a b q : ℝ}
    (hb : 0 < b) (hab : b < a) (hx : Regular x a) (hz : Regular z b)
    (hq : 0 < q) (hqmax : q < 1/divergence b a) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ᶠ T : ℕ in atTop, ∀ u : ℕ → ℝ,
        q*Real.log (T:ℝ) ≤ (hits u β T:ℝ) →
        q*Real.log (T:ℝ) ≤ (pulls x z u (T-2):ℝ) := by
  have hd := divergence_pos hb hab
  have hqd : q*divergence b a < 1 := (lt_div_iff₀ hd).mp hqmax
  let β := (q*divergence b a+1)/2
  have hβ : q*divergence b a < β := by dsimp [β]; linarith
  have hβ₁ : β < 1 := by dsimp [β]; linarith
  exact ⟨β, (mul_pos hq hd).trans hβ,hβ₁,
    checkedHitsToPulls x z hb hab hx hz hq hβ hβ₁⟩

end FrontierRL.Maillard320.Strategy

namespace FrontierRL.Maillard320.Coins

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def coin (U : ℕ → Ω → ℝ) (r : ℝ) (i : ℕ) : Ω → ℝ :=
  Set.indicator {ω | U i ω < r} (fun _ => 1)

theorem measurable_coin {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (h : Uniforms P U) (r : ℝ) (i : ℕ) : Measurable (coin U r i) :=
  measurable_const.indicator (measurableSet_lt (h.meas i) measurable_const)

theorem memLp_coin {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h : Uniforms P U) (r : ℝ) (i : ℕ) :
    MemLp (coin U r i) 2 P :=
  memLp_indicator_const 2 (measurableSet_lt (h.meas i) measurable_const) 1
    (Or.inr (measure_ne_top P _))

theorem integral_coin {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (h : Uniforms P U) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    ∫ ω, coin U r i ω ∂P = r := by
  change (∫ ω, Set.indicator {ω | U i ω < r} (1 : Ω → ℝ) ω ∂P) = r
  rw [integral_indicator_one (measurableSet_lt (h.meas i) measurable_const)]
  exact h.cdf i r hr

theorem variance_coin_le {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h : Uniforms P U) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    variance (coin U r i) P ≤ r := by
  have hs : (coin U r i)^2 = coin U r i := by
    ext ω
    simp only [Pi.pow_apply, coin]
    by_cases hw : U i ω < r <;> simp [Set.indicator, hw]
  calc
    variance (coin U r i) P ≤ ∫ ω, ((coin U r i)^2) ω ∂P :=
      variance_le_expectation_sq (measurable_coin h r i).aestronglyMeasurable
    _ = r := by rw [hs, integral_coin h hr i]

theorem indep_coin {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (h : Uniforms P U) (r : ℝ) : iIndepFun (coin U r) P := by
  have hm : Measurable (Set.indicator (Set.Iio r) (fun _ : ℝ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Iio
  convert h.indep.comp (fun _ => Set.indicator (Set.Iio r) (fun _ : ℝ => (1 : ℝ)))
    (fun _ => hm) using 1

noncomputable def hitSum (U : ℕ → Ω → ℝ) (β : ℝ) (T : ℕ) : Ω → ℝ :=
  ∑ i ∈ Finset.Ico (T/2) (T-2), coin U ((T:ℝ)^(-β)) i

noncomputable def hitMean (β : ℝ) (T : ℕ) : ℝ :=
  ((Finset.Ico (T/2) (T-2)).card : ℝ) * (T:ℝ)^(-β)

omit [MeasurableSpace Ω] in
theorem hitSum_eq_hits (U : ℕ → Ω → ℝ) (β : ℝ) (T : ℕ) (ω : Ω) :
    hitSum U β T ω = (hits (fun i => U i ω) β T : ℝ) := by
  classical
  simp only [hitSum, Finset.sum_apply, coin, hits]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hh : U i ω < (T:ℝ)^(-β) <;> simp [Set.indicator, hh]

theorem checkedMeasurableHits {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (h : Uniforms P U) (β q : ℝ) (T : ℕ) :
    MeasurableSet {ω | q * Real.log (T:ℝ) ≤ (hits (fun i => U i ω) β T:ℝ)} := by
  simp_rw [← hitSum_eq_hits U β T]
  have hm : Measurable (hitSum U β T) := by
    unfold hitSum
    convert Finset.measurable_sum (Finset.Ico (T/2) (T-2))
      (fun i _ => measurable_coin h ((T:ℝ)^(-β)) i) using 1
    ext ω
    simp [Finset.sum_apply]
  exact measurableSet_le measurable_const hm

theorem hitSum_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h : Uniforms P U) (β : ℝ) (T : ℕ) :
    MemLp (hitSum U β T) 2 P := by
  unfold hitSum
  convert memLp_finset_sum (Finset.Ico (T/2) (T-2))
    (fun i _ => memLp_coin h ((T:ℝ)^(-β)) i) using 1
  ext ω
  simp [Finset.sum_apply]

theorem hitSum_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h : Uniforms P U) (β : ℝ) (T : ℕ)
    (hr : (T:ℝ)^(-β) ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, hitSum U β T ω ∂P = hitMean β T := by
  unfold hitSum hitMean
  simp only [Finset.sum_apply]
  rw [integral_finset_sum _ (fun i _ => (memLp_coin h _ i).integrable (by norm_num))]
  simp_rw [integral_coin h hr]
  simp

theorem hitSum_variance {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h : Uniforms P U) (β : ℝ) (T : ℕ)
    (hr : (T:ℝ)^(-β) ∈ Set.Icc (0 : ℝ) 1) :
    variance (hitSum U β T) P ≤ hitMean β T := by
  unfold hitSum hitMean
  rw [IndepFun.variance_sum (fun i _ => memLp_coin h _ i)]
  · exact (Finset.sum_le_sum (fun i _ => variance_coin_le h hr i)).trans_eq (by simp)
  · intro i hi j hj hij
    exact (indep_coin h _).indepFun hij

theorem hitMean_lower (β : ℝ) (T : ℕ) (hT : 8 ≤ T) :
    (T:ℝ)^(1-β)/4 ≤ hitMean β T := by
  have hTpos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hcard : T ≤ 4 * (Finset.Ico (T/2) (T-2)).card := by
    rw [Nat.card_Ico]
    omega
  have hcardR : (T:ℝ)/4 ≤ ((Finset.Ico (T/2) (T-2)).card : ℝ) := by
    have hcast : (T:ℝ) ≤ 4 * ((Finset.Ico (T/2) (T-2)).card : ℝ) := by exact_mod_cast hcard
    linarith
  have heq : (T:ℝ)^(1-β) = (T:ℝ) * (T:ℝ)^(-β) := by
    rw [sub_eq_add_neg, Real.rpow_add hTpos, Real.rpow_one]
  rw [heq, hitMean]
  have hp := Real.rpow_nonneg hTpos.le (-β)
  calc
    (T:ℝ) * (T:ℝ)^(-β) / 4 = ((T:ℝ)/4) * (T:ℝ)^(-β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardR hp

theorem hitMean_eventually_log (β q : ℝ) (hβ : β < 1) (hq : 0 < q) :
    ∀ᶠ T : ℕ in atTop, q * Real.log (T:ℝ) ≤ hitMean β T / 2 := by
  have hc : 0 < 1/(8*q) := by positivity
  have hLittle :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr hβ)).comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop)
  filter_upwards [hLittle.bound hc, eventually_ge_atTop (8 : ℕ)] with T hbound hT
  have hTpos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hlog : Real.log (T:ℝ) ≤ (1/(8*q)) * (T:ℝ)^(1-β) := by
    exact (le_abs_self _).trans (by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hTpos _)] using hbound)
  have hlog' : q * Real.log (T:ℝ) ≤ (T:ℝ)^(1-β)/8 := by
    calc
      _ ≤ q * ((1/(8*q)) * (T:ℝ)^(1-β)) := mul_le_mul_of_nonneg_left hlog hq.le
      _ = _ := by field_simp
  exact hlog'.trans (by linarith [hitMean_lower β T hT])

theorem hitFailure_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h : Uniforms P U) {β q : ℝ} (hβ0 : 0 < β)
    {T : ℕ} (hT : 8 ≤ T) (hlog : q * Real.log (T:ℝ) ≤ hitMean β T / 2) :
    P.real {ω | (hits (fun i => U i ω) β T:ℝ) < q * Real.log (T:ℝ)} ≤
      16 * (T:ℝ)^(-(1-β)) := by
  have hTpos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hT1 : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hr : (T:ℝ)^(-β) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hTpos.le _, Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)⟩
  have hmean : 0 < hitMean β T := (by positivity : 0 < (T:ℝ)^(1-β)/4).trans_le
    (hitMean_lower β T hT)
  have htail := meas_ge_le_variance_div_sq (hitSum_memLp h β T) (show 0 < hitMean β T / 2 by positivity)
  have htail' : P.real {ω | hitMean β T / 2 ≤
        |hitSum U β T ω - hitMean β T|} ≤
        variance (hitSum U β T) P / (hitMean β T / 2)^2 := by
    rw [hitSum_integral h β T hr] at htail
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    simpa only [Measure.real, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] using hh
  have hsubset : {ω | (hits (fun i => U i ω) β T:ℝ) < q * Real.log (T:ℝ)} ⊆
      {ω | hitMean β T / 2 ≤ |hitSum U β T ω - hitMean β T|} := by
    intro ω hw
    rw [Set.mem_setOf_eq, ← hitSum_eq_hits U β T] at hw
    rw [Set.mem_setOf_eq]
    have hw' : hitSum U β T ω < hitMean β T / 2 := hw.trans_le hlog
    rw [abs_of_neg (by linarith)]
    linarith
  calc
    _ ≤ P.real {ω | hitMean β T / 2 ≤ |hitSum U β T ω - hitMean β T|} :=
      measureReal_mono hsubset
    _ ≤ variance (hitSum U β T) P / (hitMean β T / 2)^2 := htail'
    _ ≤ hitMean β T / (hitMean β T / 2)^2 :=
      div_le_div_of_nonneg_right (hitSum_variance h β T hr) (sq_nonneg _)
    _ = 4 / hitMean β T := by field_simp; norm_num
    _ ≤ 4 / ((T:ℝ)^(1-β)/4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (hitMean_lower β T hT)
    _ = 16 * (T:ℝ)^(-(1-β)) := by rw [Real.rpow_neg hTpos.le]; ring

theorem checkedHitsTendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h : Uniforms P U) {β q : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q) :
    Tendsto (fun T : ℕ => P.real {ω |
      q * Real.log (T:ℝ) ≤ (hits (fun i => U i ω) β T:ℝ)}) atTop (𝓝 1) := by
  have hvanish := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop)
  have hlow : Tendsto (fun T : ℕ => 1 - 16 * (T:ℝ)^(-(1-β))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hvanish.const_mul 16)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (8 : ℕ), hitMean_eventually_log β q hβ1 hq] with T hT hlog
    have hc : P.real {ω | (hits (fun i => U i ω) β T:ℝ) < q * Real.log (T:ℝ)} =
        1 - P.real {ω | q * Real.log (T:ℝ) ≤ (hits (fun i => U i ω) β T:ℝ)} := by
      rw [show {ω | (hits (fun i => U i ω) β T:ℝ) < q * Real.log (T:ℝ)} =
          {ω | q * Real.log (T:ℝ) ≤ (hits (fun i => U i ω) β T:ℝ)}ᶜ by
            ext ω; simp,
        measureReal_compl (checkedMeasurableHits h β q T), measureReal_univ_eq_one]
    have hb := hitFailure_bound h hβ0 hT hlog
    rw [hc] at hb
    linarith
  · exact Eventually.of_forall fun T => by
      simpa using (measureReal_mono (μ := P) (Set.subset_univ
        {ω | q * Real.log (T:ℝ) ≤ (hits (fun i => U i ω) β T:ℝ)}))

theorem checkedMeasurablePrefix {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (h : Uniforms P U) (M : ℕ) (r : ℝ) :
    MeasurableSet {ω | ∀ i < M, U i ω < r} := by
  rw [show {ω | ∀ i < M, U i ω < r} =
    ⋂ i ∈ Finset.range M, {ω | U i ω < r} by ext ω; simp]
  exact Finset.measurableSet_biInter _ (fun i _ => measurableSet_lt (h.meas i) measurable_const)

theorem checkedHalfPrefix {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} (h : Uniforms P U) {M : ℕ} (hM : 1 ≤ M) :
    1/2 ≤ P.real {ω | ∀ i < M, U i ω < 1 - 1/(2*(M:ℝ))} := by
  let r : ℝ := 1 - 1/(2*(M:ℝ))
  have hMp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hdiv : 0 < 1/(2*(M:ℝ)) := by positivity
  have hdiv1 : 1/(2*(M:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hbad (i : ℕ) : P.real {ω | ¬ U i ω < r} = 1 - r := by
    rw [show {ω | ¬ U i ω < r} = {ω | U i ω < r}ᶜ by rfl,
      measureReal_compl (measurableSet_lt (h.meas i) measurable_const),
      measureReal_univ_eq_one, h.cdf i r hr]
  have hb : P.real (⋃ i ∈ Finset.range M, {ω | ¬ U i ω < r}) ≤ 1/2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range M, P.real {ω | ¬ U i ω < r} :=
        measureReal_biUnion_finset_le _ _
      _ = 1/2 := by
        simp_rw [hbad]
        simp [r]
        field_simp
  have hm := checkedMeasurablePrefix h M r
  have hc : (⋃ i ∈ Finset.range M, {ω | ¬ U i ω < r}) =
      {ω | ∀ i < M, U i ω < r}ᶜ := by
    ext ω
    simp
  rw [hc, measureReal_compl hm, measureReal_univ_eq_one] at hb
  change (1:ℝ)/2 ≤ P.real {ω | ∀ i < M, U i ω < r}
  linarith

end FrontierRL.Maillard320.Coins

namespace FrontierRL.Maillard320.Laws

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

-- The first moment of an exponential reward with rate `r`.
theorem checkedExpMoment {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, x ∂expMeasure r) = 1 / r := by
  change ∫ x : ℝ, x ∂volume.withDensity (exponentialPDF r) = 1 / r
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have hfun : (fun x : ℝ => (exponentialPDF r x).toReal • x) =
        (Ici (0 : ℝ)).indicator (fun x : ℝ => r * (x * Real.exp (-(r*x)))) := by
      funext x
      by_cases hx : 0 ≤ x
      · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), exponentialPDF_of_nonneg hx,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        ring
      · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx),
          exponentialPDF_of_neg (lt_of_not_ge hx)]
        simp
    rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
    have htwo : Real.Gamma (2 : ℝ) = 1 := by norm_num [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0)]
    have hI : (∫ t : ℝ in Ioi 0, t * Real.exp (-(r*t))) = (1/r)^2 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, htwo, mul_one] using h
    rw [hI]
    field_simp
  · exact (measurable_exponentialPDFReal r).ennreal_ofReal
  · exact ae_of_all _ (fun x => ENNReal.ofReal_lt_top)

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
variable {X : ℕ → Ω → ℝ} {a : ℝ}

-- The distribution function at every nonnegative threshold.
theorem checkedRewardCDF (ha : 0 < a) (h : Rewards P X a) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | X j ω ≤ t} = 1 - Real.exp (-(1/a * t)) := by
  haveI : IsProbabilityMeasure (expMeasure (1/a)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  change (P ((X j) ⁻¹' Iic t)).toReal = _
  rw [← Measure.map_apply (h.meas j) measurableSet_Iic, h.law j, ← measureReal_def,
    ← cdf_eq_real, cdf_expMeasure_eq (by positivity), if_pos ht]

-- A reward stream has positive entries almost surely.
theorem checkedPositive [IsProbabilityMeasure P] (ha : 0 < a) (h : Rewards P X a) :
    ∀ᵐ ω ∂P, ∀ j, 0 < X j ω := by
  rw [ae_all_iff]
  intro j
  have hz := checkedRewardCDF P ha h j (t := 0) le_rfl
  simp at hz
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
  rw [ae_iff]
  simpa only [not_lt] using hz.resolve_right (measure_ne_top _ _)

-- Every marginal reward is integrable and has its stated mean.
theorem checkedRewardMoment (ha : 0 < a) (h : Rewards P X a) (j : ℕ) :
    Integrable (X j) P ∧ (∫ ω, X j ω ∂P) = a := by
  have hmean : (∫ ω, X j ω ∂P) = a := by
    have hmap := integral_map (μ := P) (h.meas j).aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    rw [h.law j] at hmap
    rw [← hmap, checkedExpMoment (by positivity : 0 < 1/a)]
    field_simp
  refine ⟨?_, hmean⟩
  by_contra hbad
  rw [integral_undef hbad] at hmean
  linarith

-- Positivity and the strong law give the regularity of the entire stream.
theorem checkedRegular [IsProbabilityMeasure P] (ha : 0 < a) (h : Rewards P X a) :
    ∀ᵐ ω ∂P, Regular (fun i => X i ω) a := by
  have hi := (checkedRewardMoment P ha h 0).1
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := by
    intro i
    exact ⟨(h.meas i).aemeasurable, (h.meas 0).aemeasurable,
      (h.law i).trans (h.law 0).symm⟩
  have hsl := strong_law_ae_real X hi (fun _ _ hij => h.indep.indepFun hij) hident
  rw [(checkedRewardMoment P ha h 0).2] at hsl
  filter_upwards [checkedPositive P ha h, hsl] with ω hp hs
  exact ⟨hp, hs⟩

-- The same CDF for the interval with zero excluded.
theorem checkedShortCDF [IsProbabilityMeasure P] (ha : 0 < a) (h : Rewards P X a) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 0 < X j ω ∧ X j ω ≤ t} = 1 - Real.exp (-(1/a * t)) := by
  have hset : {ω | 0 < X j ω ∧ X j ω ≤ t} =
      {ω | X j ω ≤ t} \ {ω | X j ω ≤ 0} := by
    ext ω
    simp [and_comm, not_le]
  rw [hset, measureReal_diff]
  · rw [checkedRewardCDF P ha h j ht, checkedRewardCDF P ha h j le_rfl]
    simp
  · intro ω hω
    exact le_trans hω ht
  · exact measurableSet_Iic.preimage (h.meas j)

-- Quantitative positive probability of an initial reward of order `1/M`.
theorem checkedSmallReward [IsProbabilityMeasure P] (ha : 0 < a) (h : Rewards P X a) (d : ℝ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 1 ≤ M →
      c / (M : ℝ) ≤ P.real {ω | 0 < X 0 ω ∧ X 0 ω ≤ d/(M:ℝ)} := by
  refine ⟨(d/a) * Real.exp (-(d/a)), by positivity, ?_⟩
  intro M hM
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hmpos : 0 < (M : ℝ) := by linarith
  rw [checkedShortCDF P ha h 0 (by positivity)]
  let z := (d/a) / (M : ℝ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzle : z ≤ d/a := div_le_self (by positivity) hm
  have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_nonneg (-z))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hexp
  have hmul : z * Real.exp (-(d/a)) ≤ z * Real.exp (-z) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hzle)) hz
  have hbound : z * Real.exp (-z) ≤ 1 - Real.exp (-z) := by linarith
  calc
    _ = z * Real.exp (-(d/a)) := by dsimp [z]; ring
    _ ≤ 1 - Real.exp (-z) := hmul.trans hbound
    _ = _ := by dsimp [z]; congr 2; ring

end FrontierRL.Maillard320.Laws
namespace FrontierRL.Maillard320.Rare

open MeasureTheory ProbabilityTheory Filter Topology

theorem expNegD (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.exp (-divergence x y) = (x / y) * Real.exp (1 - x / y) := by
  have hr : 0 < x / y := div_pos hx hy
  rw [divergence]
  rw [show -(x / y - 1 - Real.log (x / y)) = Real.log (x / y) + (1 - x / y) by ring]
  rw [Real.exp_add, Real.exp_log hr]

theorem chanceAtLeast (x y z₀ : ℝ) (M m : ℕ) (hz₀ : 0 < z₀)
    (hM : 1 ≤ M) (hx : 0 < x) (hy : z₀ ≤ y)
    (hsmall : x ≤ (z₀ / (2 * Real.exp 1)) / (M : ℝ)) :
    1 - 1 / (2 * (M : ℝ)) ≤ chance 1 m x y := by
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMone : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hypos : 0 < y := lt_of_lt_of_le hz₀ hy
  have hexp : 1 ≤ Real.exp 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hratio : 0 < x / y := div_pos hx hypos
  have hxprod : x * (2 * Real.exp 1) * (M : ℝ) ≤ z₀ := by
    have h1 := (le_div_iff₀ hMp).mp hsmall
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).mp h1
    calc
      x * (2 * Real.exp 1) * (M : ℝ) = x * (M : ℝ) * (2 * Real.exp 1) := by ring
      _ ≤ z₀ := h2
  have hfactor : 1 ≤ 2 * Real.exp 1 * (M : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hMone (show 0 ≤ 2 * Real.exp 1 by positivity)]
  have hxy : x ≤ y := calc
    x = x * 1 := by ring
    _ ≤ x * (2 * Real.exp 1 * (M : ℝ)) := mul_le_mul_of_nonneg_left hfactor hx.le
    _ = x * (2 * Real.exp 1) * (M : ℝ) := by ring
    _ ≤ z₀ := hxprod
    _ ≤ y := hy
  have hweight : weight 1 x y ≤ 1 / (2 * (M : ℝ)) := by
    unfold weight
    rw [max_eq_right hxy, Nat.cast_one, neg_one_mul, expNegD x y hx hypos]
    have hexple : Real.exp (1 - x / y) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    calc
      x / y * Real.exp (1 - x / y) ≤ x / y * Real.exp 1 := mul_le_mul_of_nonneg_left hexple hratio.le
      _ = (x * Real.exp 1) / y := by ring
      _ ≤ 1 / (2 * (M : ℝ)) := by
        apply (div_le_div_iff₀ hypos (by positivity)).2
        nlinarith [hxprod, hy]
  have hw₂ : weight m y x = 1 := by
    unfold weight divergence
    rw [max_eq_left hxy, div_self hypos.ne']
    simp
  have hw₁ : 0 < weight 1 x y := Real.exp_pos _
  unfold chance
  rw [hw₂]
  calc
    1 - 1 / (2 * (M : ℝ)) ≤ 1 - weight 1 x y := by linarith
    _ ≤ 1 / (weight 1 x y + 1) := by
      apply (le_div_iff₀ (by positivity : 0 < weight 1 x y + 1)).2
      nlinarith [sq_nonneg (weight 1 x y)]

theorem pullsStep (x z u : ℕ → ℝ) (t : ℕ) :
    pulls x z u t ≤ pulls x z u (t + 1) := by
  rw [pulls]
  split <;> omega

theorem pullsMonotone (x z u : ℕ → ℝ) : Monotone (pulls x z u) :=
  monotone_nat_of_le_succ (pullsStep x z u)

theorem checkedRarePulls : ∀ z₀ : ℝ, 0 < z₀ → ∃ d : ℝ, 0 < d ∧
    ∀ (M : ℕ), 1 ≤ M → ∀ (x z u : ℕ → ℝ),
      0 < x 0 → x 0 ≤ d / (M : ℝ) →
      (∀ m : ℕ, 1 ≤ m → z₀ ≤ avg z m) →
      (∀ i : ℕ, i < M → u i < 1 - 1 / (2 * (M : ℝ))) →
      ∀ T : ℕ, M + 2 ≤ T → M ≤ pulls x z u (T - 2) := by
  intro z₀ hz₀
  refine ⟨z₀ / (2 * Real.exp 1), by positivity, ?_⟩
  intro M hM x z u hx hsmall hfloor hcoins T hT
  have hall : ∀ j ≤ M, pulls x z u j = j + 1 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hp := ih (by omega : j ≤ M)
      have hcount : j + 2 - (j + 1) = 1 := by omega
      have havg : avg x 1 = x 0 := by simp [avg]
      have hprob := chanceAtLeast (x 0) (avg z (j+1)) z₀ M (j+1) hz₀ hM hx
        (hfloor (j+1) (by omega)) hsmall
      have hcoin := lt_of_lt_of_le (hcoins j (by omega : j < M)) hprob
      rw [pulls, hp, hcount, havg, if_pos hcoin]
  calc
    M ≤ M + 1 := by omega
    _ = pulls x z u M := (hall M le_rfl).symm
    _ ≤ pulls x z u (T - 2) := pullsMonotone x z u (by omega)

end FrontierRL.Maillard320.Rare
namespace FrontierRL.Maillard320.Rare

open MeasureTheory ProbabilityTheory Filter Topology

theorem avgMeasurable (m : ℕ) : Measurable (fun x : ℕ → ℝ => avg x m) := by
  unfold avg
  exact (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)).div measurable_const

theorem checkedFloorMeasurable (z₀ : ℝ) :
    MeasurableSet {z : ℕ → ℝ | ∀ m : ℕ, 1 ≤ m → z₀ ≤ avg z m} := by
  rw [show {z : ℕ → ℝ | ∀ m : ℕ, 1 ≤ m → z₀ ≤ avg z m} =
      ⋂ n : ℕ, {z : ℕ → ℝ | z₀ ≤ avg z (n + 1)} by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h n; exact h (n+1) (by omega)
    · intro h m hm
      have h' := h (m-1)
      rwa [show m-1+1=m by omega] at h']
  exact MeasurableSet.iInter fun n => measurableSet_Ici.preimage (avgMeasurable (n+1))

theorem averagePositive (x : ℕ → ℝ) (hpos : ∀ n, 0 < x n)
    (m : ℕ) (hm : 1 ≤ m) : 0 < avg x m := by
  unfold avg
  refine div_pos (Finset.sum_pos (fun j _ => hpos j) ?_) (by exact_mod_cast (show 0 < m by omega))
  exact ⟨0, Finset.mem_range.mpr (by omega)⟩

theorem finiteAverageFloor (x : ℕ → ℝ) (hpos : ∀ n, 0 < x n) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N → c ≤ avg x m := by
  induction N with
  | zero => exact ⟨1, by norm_num, fun m hm hmN => by omega⟩
  | succ N ih =>
    obtain ⟨c, hc, hmin⟩ := ih
    have hn : 0 < avg x (N+1) := averagePositive x hpos (N+1) (by omega)
    refine ⟨min c (avg x (N+1)), lt_min hc hn, ?_⟩
    intro m hm hN
    by_cases hle : m ≤ N
    · exact (min_le_left _ _).trans (hmin m hm hle)
    · have hEq : m = N+1 := by omega
      rw [hEq]
      exact min_le_right _ _

theorem regularFloor (x : ℕ → ℝ) (b : ℝ) (hb : 0 < b) (hregular : Regular x b) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c ≤ avg x m := by
  obtain ⟨hpos, hconv⟩ := hregular
  have htail : ∀ᶠ m : ℕ in atTop, b/2 < avg x m :=
    (tendsto_order.1 hconv).1 (b/2) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  obtain ⟨c, hc, hmin⟩ := finiteAverageFloor x hpos N
  refine ⟨min c (b/2), lt_min hc (by linarith), ?_⟩
  intro m hm
  by_cases hle : m ≤ N
  · exact (min_le_left _ _).trans (hmin m hm hle)
  · exact (min_le_right _ _).trans (hN m (by omega)).le

theorem checkedPositiveFloor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hZ : ∀ j, Measurable (Z j))
    (hregular : ∀ᵐ ω ∂P, Regular (fun i => Z i ω) b) :
    ∃ z₀ : ℝ, 0 < z₀ ∧
      0 < P.real {ω | ∀ m : ℕ, 1 ≤ m → z₀ ≤ avg (fun i => Z i ω) m} := by
  let S : ℕ → Set Ω := fun n =>
    {ω | ∀ m : ℕ, 1 ≤ m → 1 / ((n : ℝ) + 1) ≤ avg (fun i => Z i ω) m}
  have hS : ∀ n, MeasurableSet (S n) := fun n =>
    (checkedFloorMeasurable (1 / ((n : ℝ)+1))).preimage (measurable_pi_lambda _ hZ)
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ n, S n := by
    filter_upwards [hregular] with ω hw
    obtain ⟨c, hc, hmin⟩ := regularFloor (fun i => Z i ω) b hb hw
    obtain ⟨n, hn⟩ := exists_nat_gt (1/c)
    have hprod : 1 < (n : ℝ) * c := (div_lt_iff₀ hc).mp hn
    have hsmall : 1 / ((n : ℝ)+1) ≤ c := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).2
      nlinarith
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    exact fun m hm => hsmall.trans (hmin m hm)
  have hfull : P (⋃ n, S n) = 1 := by
    rw [← measure_univ (μ := P)]
    exact (ae_mem_iff_measure_eq (MeasurableSet.iUnion hS).nullMeasurableSet).mp hcover
  have hmass : ∃ n, 0 < P.real (S n) := by
    by_contra! h
    have hzero : ∀ n, P (S n) = 0 := fun n =>
      (measureReal_eq_zero_iff (μ := P) (s := S n)).mp
        (le_antisymm (h n) measureReal_nonneg)
    have hUnion : P (⋃ n, S n) = 0 := measure_iUnion_null_iff.mpr hzero
    rw [hfull] at hUnion
    exact one_ne_zero hUnion
  obtain ⟨n, hn⟩ := hmass
  exact ⟨1 / ((n : ℝ)+1), by positivity, hn⟩

end FrontierRL.Maillard320.Rare
namespace FrontierRL.Maillard320.Rare

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

def initialTapeSet (d : ℝ) (M : ℕ) : Set (ℕ → ℝ) :=
  {x | 0 < x 0 ∧ x 0 ≤ d / (M : ℝ)}

def floorTapeSet (z₀ : ℝ) : Set (ℕ → ℝ) :=
  {z | ∀ m : ℕ, 1 ≤ m → z₀ ≤ avg z m}

def coinTapeSet (M : ℕ) : Set (ℕ → ℝ) :=
  {u | ∀ i : ℕ, i < M → u i < 1 - 1 / (2 * (M : ℝ))}

theorem initialTapeMeasurable (d : ℝ) (M : ℕ) : MeasurableSet (initialTapeSet d M) :=
  (measurableSet_Ioc.preimage (measurable_pi_apply (0 : ℕ)))

theorem coinTapeMeasurable (M : ℕ) : MeasurableSet (coinTapeSet M) := by
  rw [coinTapeSet, show {u : ℕ → ℝ | ∀ i : ℕ, i < M → u i < 1 - 1 / (2 * (M : ℝ))} =
    ⋂ i ∈ Finset.range M, {u | u i < 1 - 1 / (2 * (M : ℝ))} by ext u; simp]
  exact Finset.measurableSet_biInter _ (fun i _ => measurableSet_Iio.preimage (measurable_pi_apply i))

variable {Ω : Type*} [MeasurableSpace Ω]

theorem independentPreimagesReal {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} {f : Ω → A} {g : Ω → B} (h : IndepFun f g P)
    {S : Set A} {Q : Set B} (hS : MeasurableSet S) (hQ : MeasurableSet Q) :
    P.real (f ⁻¹' S ∩ g ⁻¹' Q) = P.real (f ⁻¹' S) * P.real (g ⁻¹' Q) := by
  unfold Measure.real
  rw [h.measure_inter_preimage_eq_mul S Q hS hQ, ENNReal.toReal_mul]

theorem independentRareEvents {P : Measure Ω} {X Z U : ℕ → Ω → ℝ} {a b : ℝ}
    (h : Experiment P X Z U a b) (d z₀ : ℝ) (M : ℕ) :
    P.real
        ((((fun ω i => X i ω) ⁻¹' initialTapeSet d M) ∩
          ((fun ω i => Z i ω) ⁻¹' floorTapeSet z₀)) ∩
          ((fun ω i => U i ω) ⁻¹' coinTapeSet M)) =
      P.real ((fun ω i => X i ω) ⁻¹' initialTapeSet d M) *
      P.real ((fun ω i => Z i ω) ⁻¹' floorTapeSet z₀) *
      P.real ((fun ω i => U i ω) ⁻¹' coinTapeSet M) := by
  have hA := initialTapeMeasurable d M
  have hB : MeasurableSet (floorTapeSet z₀) := checkedFloorMeasurable z₀
  have hC := coinTapeMeasurable M
  have hAB := independentPreimagesReal h.independentRewards hA hB
  have hABC := independentPreimagesReal h.independentCoins (hA.prod hB) hC
  change P.real
    ((((fun ω i => X i ω) ⁻¹' initialTapeSet d M) ∩
      ((fun ω i => Z i ω) ⁻¹' floorTapeSet z₀)) ∩
      ((fun ω i => U i ω) ⁻¹' coinTapeSet M)) =
    P.real (((fun ω i => X i ω) ⁻¹' initialTapeSet d M) ∩
      ((fun ω i => Z i ω) ⁻¹' floorTapeSet z₀)) *
      P.real ((fun ω i => U i ω) ⁻¹' coinTapeSet M) at hABC
  rw [hAB] at hABC
  exact hABC

theorem checkedRareProbabilityWithCoins (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ) (h : Experiment P X Z U a b)
    (hcoins : ∀ M : ℕ, 1 ≤ M →
      1/2 ≤ P.real {ω | ∀ i < M, U i ω < 1 - 1 / (2 * (M : ℝ))}) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M T : ℕ), 1 ≤ M → M + 2 ≤ T →
      c / (M : ℝ) ≤ P.real {ω | M ≤ count X Z U T ω} := by
  have ha : 0 < a := lt_trans h.pos h.gap
  obtain ⟨z₀, hz₀, hfloor⟩ := checkedPositiveFloor P Z b h.pos h.right.meas
    (Laws.checkedRegular P h.pos h.right)
  obtain ⟨d, hd, hpulls⟩ := checkedRarePulls z₀ hz₀
  obtain ⟨k, hk, hsmall⟩ := Laws.checkedSmallReward P ha h.left d hd
  let B : Set Ω := (fun ω i => Z i ω) ⁻¹' floorTapeSet z₀
  have hB : 0 < P.real B := hfloor
  refine ⟨k * P.real B * (1/2), by positivity, ?_⟩
  intro M T hM hT
  let A : Set Ω := (fun ω i => X i ω) ⁻¹' initialTapeSet d M
  let C : Set Ω := (fun ω i => U i ω) ⁻¹' coinTapeSet M
  have hA : k / (M : ℝ) ≤ P.real A := hsmall M hM
  have hC : 1/2 ≤ P.real C := hcoins M hM
  have hABC : P.real ((A ∩ B) ∩ C) = P.real A * P.real B * P.real C :=
    independentRareEvents h d z₀ M
  have hsub : (A ∩ B) ∩ C ⊆ {ω | M ≤ count X Z U T ω} := by
    intro ω hω
    have hLeft : 0 < X 0 ω ∧ X 0 ω ≤ d / (M : ℝ) := hω.1.1
    have hRight : ∀ m : ℕ, 1 ≤ m → z₀ ≤ avg (fun i => Z i ω) m := hω.1.2
    have hCoin : ∀ i : ℕ, i < M → U i ω < 1 - 1 / (2 * (M : ℝ)) := hω.2
    exact hpulls M hM (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω)
      hLeft.1 hLeft.2 hRight hCoin T hT
  calc
    (k * P.real B * (1/2)) / (M : ℝ) =
      (k / (M : ℝ)) * P.real B * (1/2) := by ring
    _ ≤ P.real A * P.real B * (1/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hB.le) (by norm_num)
    _ ≤ P.real A * P.real B * P.real C :=
      mul_le_mul_of_nonneg_left hC (mul_nonneg measureReal_nonneg hB.le)
    _ = P.real ((A ∩ B) ∩ C) := hABC.symm
    _ ≤ P.real {ω | M ≤ count X Z U T ω} := measureReal_mono hsub

theorem checkedRareProbability (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ) (h : Experiment P X Z U a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M T : ℕ), 1 ≤ M → M + 2 ≤ T →
      c / (M : ℝ) ≤ P.real {ω | M ≤ count X Z U T ω} :=
  checkedRareProbabilityWithCoins P X Z U a b h
    (fun _ hM => Coins.checkedHalfPrefix h.coins hM)

end FrontierRL.Maillard320.Rare
namespace FrontierRL.Maillard320.Chance

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

theorem chance_bounds (n m : ℕ) (x y : ℝ) :
    chance n m x y ∈ Set.Icc (0 : ℝ) 1 := by
  have hx : 0 < weight n x y := Real.exp_pos _
  have hy : 0 < weight m y x := Real.exp_pos _
  refine ⟨div_nonneg hy.le (add_pos hx hy).le, ?_⟩
  rw [chance, div_le_one (add_pos hx hy)]
  linarith

theorem measurable_avg (x : ℕ → Ω → ℝ) (hx : ∀ j, Measurable (x j)) (n : ℕ) :
    Measurable fun ω => avg (fun j => x j ω) n := by
  unfold avg
  exact (Finset.measurable_sum _ fun j _ => hx j).div_const _

theorem measurable_avg_count (x : ℕ → Ω → ℝ) (hx : ∀ j, Measurable (x j))
    (n : Ω → ℕ) (hn : Measurable n) : Measurable fun ω => avg (fun j => x j ω) (n ω) := by
  have h : Measurable fun p : Ω × ℕ => avg (fun j => x j p.1) p.2 :=
    measurable_from_prod_countable_left fun k => measurable_avg x hx k
  exact h.comp (measurable_id.prodMk hn)

theorem measurable_chance (n m : Ω → ℕ) (x y : Ω → ℝ)
    (hn : Measurable n) (hm : Measurable m) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun ω => chance (n ω) (m ω) (x ω) (y ω) := by
  have hnx : Measurable fun ω => (n ω : ℝ) := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hn
  have hmx : Measurable fun ω => (m ω : ℝ) := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hm
  unfold chance weight divergence
  fun_prop

theorem pulls_le (x z u : ℕ → ℝ) (t : ℕ) : pulls x z u t ≤ t + 1 := by
  induction t with
  | zero => simp [pulls]
  | succ t ih =>
    simp only [pulls]
    split <;> omega

theorem pulls_pos (x z u : ℕ → ℝ) (t : ℕ) : 1 ≤ pulls x z u t := by
  induction t with
  | zero => simp [pulls]
  | succ t ih =>
    simp only [pulls]
    split <;> omega

omit [MeasurableSpace Ω] in
theorem count_bounds (X Z U : ℕ → Ω → ℝ) (T : ℕ) (hT : 2 ≤ T) (ω : Ω) :
    1 ≤ count X Z U T ω ∧ count X Z U T ω ≤ T-1 := by
  have hlo := pulls_pos (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω) (T-2)
  have hhi := pulls_le (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω) (T-2)
  unfold count
  omega

omit [MeasurableSpace Ω] in
theorem count_le (X Z U : ℕ → Ω → ℝ) (T : ℕ) (hT : 2 ≤ T) (ω : Ω) :
    count X Z U T ω ≤ T := by
  have h := pulls_le (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω) (T-2)
  unfold count
  omega

theorem measurable_pulls (X Z U : ℕ → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hZ : ∀ j, Measurable (Z j))
    (hU : ∀ j, Measurable (U j)) (t : ℕ) :
    Measurable fun ω => pulls (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω) t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    let m := fun ω => pulls (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω) t
    let n := fun ω => t+2-m ω
    have hm : Measurable m := ih
    have hn : Measurable n := (measurable_of_countable (fun k : ℕ => t+2-k)).comp hm
    have hchance := measurable_chance n m _ _ hn hm
      (measurable_avg_count X hX n hn) (measurable_avg_count Z hZ m hm)
    have hevent := measurableSet_lt (hU t) hchance
    change Measurable fun ω => if U t ω < chance (n ω) (m ω)
      (avg (fun i => X i ω) (n ω)) (avg (fun i => Z i ω) (m ω)) then m ω+1 else m ω
    exact Measurable.ite hevent (hm.add_const 1) hm

theorem measurable_count (P : Measure Ω) (X Z U : ℕ → Ω → ℝ) (a b : ℝ)
    (E : Experiment P X Z U a b) (T : ℕ) : Measurable (count X Z U T) :=
  measurable_pulls X Z U E.left.meas E.right.meas E.coins.meas (T-2)

end FrontierRL.Maillard320.Chance
namespace FrontierRL.Maillard320.Chance

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev Prefix (t : ℕ) := (↥(Finset.range t)) → ℝ
abbrev Tapes := (ℕ → ℝ) × (ℕ → ℝ)
abbrev Past (t : ℕ) := Tapes × Prefix t

def tapesAt (X Z : ℕ → Ω → ℝ) (ω : Ω) : Tapes := (fun j => X j ω, fun j => Z j ω)

def prefixAt (U : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Prefix t := fun j => U j ω

def pastAt (X Z U : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Past t :=
  (tapesAt X Z ω, prefixAt U t ω)

noncomputable def extendPrefix {t : ℕ} (u : Prefix t) (j : ℕ) : ℝ :=
  if h : j ∈ Finset.range t then u ⟨j, h⟩ else 0

noncomputable def pastCount (t : ℕ) (p : Past t) : ℕ :=
  pulls p.1.1 p.1.2 (extendPrefix p.2) t

noncomputable def pastChance (t : ℕ) (p : Past t) : ℝ :=
  let m := pastCount t p
  let n := t + 2 - m
  chance n m (avg p.1.1 n) (avg p.1.2 m)

theorem measurable_tapesAt (X Z : ℕ → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hZ : ∀ j, Measurable (Z j)) :
    Measurable (tapesAt X Z) :=
  (measurable_pi_lambda _ hX).prodMk (measurable_pi_lambda _ hZ)

theorem measurable_prefixAt (U : ℕ → Ω → ℝ) (hU : ∀ j, Measurable (U j)) (t : ℕ) :
    Measurable (prefixAt U t) := measurable_pi_lambda _ fun j => hU j

theorem measurable_pastAt (X Z U : ℕ → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hZ : ∀ j, Measurable (Z j))
    (hU : ∀ j, Measurable (U j)) (t : ℕ) : Measurable (pastAt X Z U t) :=
  (measurable_tapesAt X Z hX hZ).prodMk (measurable_prefixAt U hU t)

theorem measurable_extendPrefix (t j : ℕ) : Measurable fun u : Prefix t => extendPrefix u j := by
  unfold extendPrefix
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_pastCount (t : ℕ) : Measurable (pastCount t) :=
  measurable_pulls (fun j (p : Past t) => p.1.1 j) (fun j (p : Past t) => p.1.2 j)
    (fun j (p : Past t) => extendPrefix p.2 j)
    (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
    (fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
    (fun j => (measurable_extendPrefix t j).comp measurable_snd) t

theorem measurable_pastChance (t : ℕ) : Measurable (pastChance t) := by
  let m := pastCount t
  let n := fun p : Past t => t + 2 - m p
  have hm : Measurable m := measurable_pastCount t
  have hn : Measurable n := (measurable_of_countable (fun k : ℕ => t+2-k)).comp hm
  exact measurable_chance n m _ _ hn hm
    (measurable_avg_count (fun j (p : Past t) => p.1.1 j)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)) n hn)
    (measurable_avg_count (fun j (p : Past t) => p.1.2 j)
      (fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)) m hm)

theorem pulls_prefix_eq (x z u v : ℕ → ℝ) (t : ℕ) (h : ∀ j < t, u j = v j) :
    pulls x z u t = pulls x z v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pulls]
    rw [ih (fun j hj => h j (Nat.lt.step hj)), h t (Nat.lt_succ_self t)]

omit [MeasurableSpace Ω] in
theorem pastCount_realizes (X Z U : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    pastCount t (pastAt X Z U t ω) = count X Z U (t+2) ω := by
  simp only [count, Nat.add_sub_cancel]
  unfold pastCount pastAt tapesAt prefixAt
  apply pulls_prefix_eq
  intro j hj
  simp [extendPrefix, Finset.mem_range, hj]

omit [MeasurableSpace Ω] in
theorem pastChance_realizes (X Z U : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    pastChance t (pastAt X Z U t ω) =
      let m := count X Z U (t+2) ω
      let n := t+2-m
      chance n m (avg (fun j => X j ω) n) (avg (fun j => Z j ω) m) := by
  unfold pastChance
  rw [pastCount_realizes]
  rfl

omit [MeasurableSpace Ω] in
theorem count_increases_iff (X Z U : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    count X Z U (t+2) ω < count X Z U (t+3) ω ↔
      U t ω < pastChance t (pastAt X Z U t ω) := by
  rw [pastChance_realizes]
  simp only [count, Nat.add_sub_cancel, show t+3-2 = t+1 by omega, pulls]
  split <;> rename_i h <;> simp_all

theorem prefix_indep_next (P : Measure Ω) (U : ℕ → Ω → ℝ) (E : Uniforms P U) (t : ℕ) :
    IndepFun (prefixAt U t) (U t) P := by
  have hdis : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
  have h := iIndepFun.indepFun_finset (Finset.range t) {t} hdis E.indep E.meas
  exact h.comp measurable_id (measurable_pi_apply (⟨t, by simp⟩ : ↥({t} : Finset ℕ)))

end FrontierRL.Maillard320.Chance
namespace FrontierRL.Maillard320.Chance

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

theorem past_indep_next (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ) (E : Experiment P X Z U a b) (t : ℕ) :
    IndepFun (pastAt X Z U t) (U t) P := by
  have htapes := measurable_tapesAt X Z E.left.meas E.right.meas
  have hprefix := measurable_prefixAt U E.coins.meas t
  have hnext := E.coins.meas t
  have hpast := measurable_pastAt X Z U E.left.meas E.right.meas E.coins.meas t
  have hp : Measurable (fun u : ℕ → ℝ => (fun j : ↥(Finset.range t) => u j) : (ℕ → ℝ) → Prefix t) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (j : ℕ)
  have hreward_prefix : IndepFun (tapesAt X Z) (prefixAt U t) P :=
    E.independentCoins.comp measurable_id hp
  have hreward_pair : IndepFun (tapesAt X Z) (fun ω => (prefixAt U t ω, U t ω)) P :=
    E.independentCoins.comp measurable_id (hp.prodMk (measurable_pi_apply t))
  have hprefix_next := prefix_indep_next P U E.coins t
  have h₁ := (indepFun_iff_map_prod_eq_prod_map_map htapes.aemeasurable hprefix.aemeasurable).mp hreward_prefix
  have h₂ := (indepFun_iff_map_prod_eq_prod_map_map htapes.aemeasurable
    (hprefix.prodMk hnext).aemeasurable).mp hreward_pair
  have h₃ := (indepFun_iff_map_prod_eq_prod_map_map hprefix.aemeasurable hnext.aemeasurable).mp hprefix_next
  apply (indepFun_iff_map_prod_eq_prod_map_map hpast.aemeasurable hnext.aemeasurable).mpr
  let e : (Past t × ℝ) ≃ᵐ (Tapes × Prefix t × ℝ) := MeasurableEquiv.prodAssoc
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable (hpast.prodMk hnext)]
  change P.map (fun ω => (tapesAt X Z ω, (prefixAt U t ω, U t ω))) =
    Measure.map MeasurableEquiv.prodAssoc ((P.map (fun ω => (tapesAt X Z ω, prefixAt U t ω))).prod (P.map (U t)))
  rw [h₁, Measure.prodAssoc_prod, h₂, h₃]

end FrontierRL.Maillard320.Chance

namespace FrontierRL.Maillard320.Chance

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable {α : Type*} [MeasurableSpace α]

theorem integrated_uniform_choice (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → α) (u : Ω → ℝ) (q : α → ℝ)
    (hf : Measurable f) (hu : Measurable u) (hq : Measurable q)
    (hIndep : IndepFun f u P) (hbound : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1)
    (hU : ∀ r ∈ Set.Icc (0 : ℝ) 1, P.real {ω | u ω < r} = r)
    (B : Set α) (hB : MeasurableSet B) :
    P.real (f ⁻¹' B ∩ {ω | u ω < q (f ω)}) = ∫ ω in f ⁻¹' B, q (f ω) ∂P := by
  let μ := P.map f
  let ν := P.map u
  let S : Set (α × ℝ) := {p | p.1 ∈ B ∧ p.2 < q p.1}
  have hS : MeasurableSet S := (measurable_fst hB).inter
    (measurableSet_lt measurable_snd (hq.comp measurable_fst))
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hf.aemeasurable
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hu.aemeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hu.aemeasurable).mp hIndep
  calc
    P.real (f ⁻¹' B ∩ {ω | u ω < q (f ω)})
        = (P.map (fun ω => (f ω, u ω))).real S := by
          rw [measureReal_def, measureReal_def, Measure.map_apply (hf.prodMk hu) hS]
          rfl
    _ = (μ.prod ν).real S := by rw [hmap]
    _ = ((∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ)).toReal := by
          rw [measureReal_def, Measure.prod_apply hS]
    _ = ∫ x, (ν (Prod.mk x ⁻¹' S)).toReal ∂μ := by
          symm
          exact integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
            (Filter.Eventually.of_forall fun x => measure_lt_top ν _)
    _ = ∫ x, B.indicator q x ∂μ := by
          apply integral_congr_ae
          refine Filter.Eventually.of_forall fun x => ?_
          change (ν (Prod.mk x ⁻¹' S)).toReal = B.indicator q x
          by_cases hx : x ∈ B
          · have heq : Prod.mk x ⁻¹' S = {v | v < q x} := by
              ext v
              simp [S, hx]
            rw [heq, Set.indicator_of_mem hx]
            change (P.map u).real {v | v < q x} = q x
            have hm : MeasurableSet {v : ℝ | v < q x} := measurableSet_Iio
            rw [measureReal_def, Measure.map_apply hu hm]
            exact hU (q x) (hbound x)
          · have heq : Prod.mk x ⁻¹' S = ∅ := by
              ext v
              simp [S, hx]
            rw [heq, measure_empty, ENNReal.toReal_zero, Set.indicator_of_notMem hx]
    _ = ∫ ω, B.indicator q (f ω) ∂P :=
      integral_map hf.aemeasurable ((hq.indicator hB).aestronglyMeasurable)
    _ = ∫ ω in f ⁻¹' B, q (f ω) ∂P := by
      rw [← integral_indicator (hf hB)]
      congr 1

theorem count_choice_integrated (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ) (E : Experiment P X Z U a b)
    (t : ℕ) (B : Set (Past t)) (hB : MeasurableSet B) :
    P.real (pastAt X Z U t ⁻¹' B ∩
      {ω | count X Z U (t+2) ω < count X Z U (t+3) ω}) =
    ∫ ω in pastAt X Z U t ⁻¹' B,
      let m := count X Z U (t+2) ω
      let n := t+2-m
      chance n m (avg (fun j => X j ω) n) (avg (fun j => Z j ω) m) ∂P := by
  have h := integrated_uniform_choice P (pastAt X Z U t) (U t) (pastChance t)
    (measurable_pastAt X Z U E.left.meas E.right.meas E.coins.meas t) (E.coins.meas t)
    (measurable_pastChance t) (past_indep_next P X Z U a b E t)
    (fun p => chance_bounds _ _ _ _) (E.coins.cdf t) B hB
  have heq : {ω | count X Z U (t+2) ω < count X Z U (t+3) ω} =
    {ω | U t ω < pastChance t (pastAt X Z U t ω)} := by
    ext ω
    exact count_increases_iff X Z U t ω
  rw [heq, h]
  congr 1
  ext ω
  exact pastChance_realizes X Z U t ω

end FrontierRL.Maillard320.Chance

namespace FrontierRL.Maillard320.Combine

open MeasureTheory ProbabilityTheory Filter Topology Finset

-- The low-zone base and the unit charges beyond the cutoff fit under a single count.
theorem checkedPointwiseSplit {u : ℝ} {a b n : ℕ} (hua : u ≤ (a : ℝ)) :
    (if u ≤ (n : ℝ) then u else 0) +
      ∑ k ∈ Ico a b, (if k + 1 ≤ n then (1 : ℝ) else 0) ≤ (n : ℝ) := by
  classical
  by_cases han : a ≤ n
  · have hbase : (if u ≤ (n : ℝ) then u else 0) ≤ (a : ℝ) := by
      split_ifs
      · exact hua
      · positivity
    have hsub : ((Ico a b).filter fun k => k + 1 ≤ n) ⊆ Ico a n := by
      intro k hk
      obtain ⟨hk, hkn⟩ := mem_filter.mp hk
      exact mem_Ico.mpr ⟨(mem_Ico.mp hk).1, by omega⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hsum : ∑ k ∈ Ico a b, (if k + 1 ≤ n then (1 : ℝ) else 0) ≤
        ((n-a : ℕ) : ℝ) := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    rw [Nat.cast_sub han] at hsum
    linarith
  · have hsum : ∑ k ∈ Ico a b, (if k + 1 ≤ n then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hka := (mem_Ico.mp hk).1
      rw [if_neg (by omega)]
    rw [hsum, add_zero]
    split_ifs with h
    · exact h
    · positivity

variable {Ω : Type*} [MeasurableSpace Ω]

-- Integrating the disjoint low-zone base and high-zone tail charges.
theorem checkedFiniteSplit (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℕ) (hY : Measurable Y) {T a b : ℕ} (hbd : ∀ ω, Y ω ≤ T)
    {u : ℝ} (hua : u ≤ (a : ℝ)) :
    u * P.real {ω | u ≤ (Y ω : ℝ)} +
      ∑ k ∈ Ico a b, P.real {ω | k + 1 ≤ Y ω} ≤
      ∫ ω, (Y ω : ℝ) ∂P := by
  classical
  have hYr : Measurable (fun ω => (Y ω : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hY
  let L : Ω → ℝ := {ω | u ≤ (Y ω : ℝ)}.indicator (fun _ => u)
  let U : ℕ → Ω → ℝ := fun k =>
    {ω | k + 1 ≤ Y ω}.indicator (fun _ => 1)
  have hLm : MeasurableSet {ω | u ≤ (Y ω : ℝ)} :=
    measurableSet_le measurable_const hYr
  have hUm (k : ℕ) : MeasurableSet {ω | k + 1 ≤ Y ω} :=
    measurableSet_le measurable_const hY
  have hLi : Integrable L P := (integrable_const u).indicator hLm
  have hUi (k : ℕ) : Integrable (U k) P := (integrable_const (1 : ℝ)).indicator (hUm k)
  have hYi : Integrable (fun ω => (Y ω : ℝ)) P := by
    apply (integrable_const (T : ℝ)).mono' hYr.aestronglyMeasurable
    exact ae_of_all P (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact_mod_cast hbd ω)
  have hSi := integrable_finset_sum (Ico a b) (fun k _ => hUi k)
  have hmon := integral_mono (hLi.add hSi) hYi (fun ω => by
    dsimp [L, U]
    simpa only [Set.indicator, Set.mem_setOf_eq] using
      (checkedPointwiseSplit (b:=b) (n:=Y ω) hua))
  change (∫ ω, L ω + ∑ k ∈ Ico a b, U k ω ∂P) ≤ _ at hmon
  rw [integral_add hLi hSi, integral_finset_sum _ (fun k _ => hUi k)] at hmon
  have hLval : ∫ ω, L ω ∂P = u * P.real {ω | u ≤ (Y ω : ℝ)} := by
    dsimp [L]
    rw [integral_indicator_const u hLm]
    simp [smul_eq_mul, mul_comm]
  have hUval (k : ℕ) : ∫ ω, U k ω ∂P = P.real {ω | k + 1 ≤ Y ω} := by
    dsimp [U]
    rw [integral_indicator_const (1 : ℝ) (hUm k)]
    simp [smul_eq_mul]
  simpa only [hLval, hUval] using hmon

-- A shifted reciprocal sum dominates a telescoping log difference.
theorem checkedHarmonic (a b : ℕ) (hab : a ≤ b) :
    Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1) ≤
      ∑ k ∈ Ico a b, 1 / ((k : ℝ) + 1) := by
  calc
    _ = ∑ k ∈ Ico a b,
      (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1)) :=
        (sum_Ico_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) hab).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [← Real.log_div hk2.ne' hk1.ne']
      calc
        Real.log ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ≤
            (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
        _ = 1 / ((k : ℝ) + 1) := by
          push_cast
          field_simp
          ring

end FrontierRL.Maillard320.Combine
namespace FrontierRL.Maillard320.Combine

open MeasureTheory ProbabilityTheory Filter Topology Finset

-- The logarithmic cutoff lies below the square root at late horizons.
theorem checkedLateCutoff {q : ℝ} (hq : 0 < q) :
    ∀ᶠ T : ℕ in atTop,
      ((⌈q * Real.log (T : ℝ)⌉₊ : ℕ) : ℝ) + 1 ≤ (T : ℝ) ^ (1 / 2 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show 0 < (1 / 2 : ℝ) by norm_num)).bound
    (show 0 < 1 / (2 * q) by positivity)
  have hsmallNat := tendsto_natCast_atTop_atTop (R := ℝ) hsmall
  filter_upwards [hsmallNat, eventually_ge_atTop (16 : ℕ)] with T hs hT
  have hT16 : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
  change ‖Real.log (T : ℝ) ^ (1 : ℝ)‖ ≤
    1 / (2 * q) * ‖(T : ℝ) ^ (1 / 2 : ℝ)‖ at hs
  rw [Real.rpow_one, Real.norm_of_nonneg hlog,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hs
  have hqlog : q * Real.log (T : ℝ) ≤ (T : ℝ) ^ (1 / 2 : ℝ) / 2 := by
    calc
      q * Real.log (T : ℝ) ≤ q * (1 / (2 * q) * (T : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hs hq.le
      _ = _ := by field_simp [hq.ne']
  have hpow : (4 : ℝ) ≤ (T : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hq.le hlog)
  linarith

-- The harmonic tail above the logarithmic cutoff contains at least a quarter log T.
theorem checkedLateHarmonic {q : ℝ} (hq : 0 < q) :
    ∀ᶠ T : ℕ in atTop,
      let a := ⌈q * Real.log (T : ℝ)⌉₊
      a ≤ T-2 ∧ Real.log (T : ℝ) / 4 ≤ ∑ k ∈ Ico a (T-2), 1 / ((k : ℝ) + 1) := by
  filter_upwards [checkedLateCutoff hq, eventually_ge_atTop (16 : ℕ)] with T hcut hT
  dsimp only
  let a := ⌈q * Real.log (T : ℝ)⌉₊
  have hT16 : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : 0 < (T : ℝ) := by linarith
  have hhalf : (T : ℝ) ^ (1 / 2 : ℝ) ≤ (T : ℝ) / 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have haReal : (a : ℝ) + 1 ≤ (T : ℝ) / 2 := le_trans hcut hhalf
  have haReal' : ((a + 2 : ℕ) : ℝ) ≤ (T : ℝ) := by push_cast; linarith
  have ha' : a + 2 ≤ T := by exact_mod_cast haReal'
  have ha : a ≤ T - 2 := by omega
  have hlogA : Real.log ((a : ℝ) + 1) ≤ Real.log (T : ℝ) / 2 := by
    calc
      _ ≤ Real.log ((T : ℝ) ^ (1 / 2 : ℝ)) :=
        Real.log_le_log (by positivity) hcut
      _ = _ := by rw [Real.log_rpow hTpos]; ring
  have hlogT : Real.log (T : ℝ) - Real.log 2 ≤
      Real.log (((T - 2 : ℕ) : ℝ) + 1) := by
    rw [← Real.log_div hTpos.ne' (by norm_num)]
    apply Real.log_le_log (by positivity)
    rw [Nat.cast_sub (show 2 ≤ T by omega)]
    push_cast
    linarith
  have hlog16 : 4 * Real.log (2 : ℝ) ≤ Real.log (T : ℝ) := by
    have hmono := Real.log_le_log (show (0 : ℝ) < 16 by norm_num) hT16
    have h16 : Real.log (16 : ℝ) = 4 * Real.log (2 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rwa [h16] at hmono
  refine ⟨ha, ?_⟩
  have hsum := checkedHarmonic a (T-2) ha
  linarith

end FrontierRL.Maillard320.Combine
namespace FrontierRL.Maillard320.Combine

open MeasureTheory ProbabilityTheory Filter Topology Finset

variable {Ω : Type*} [MeasurableSpace Ω]

-- A logarithmic core in probability and reciprocal tails force an increased
-- mean logarithmic rate. Both contributions are from one bounded count.
theorem checkedTwoZone (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℕ) (hY : ∀ T, Measurable (Y T))
    (hbounded : ∀ T : ℕ, 2 ≤ T → ∀ ω, Y T ω ≤ T)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (htail : ∀ M T : ℕ, 1 ≤ M → M+2 ≤ T →
      c / (M : ℝ) ≤ P.real {ω | M ≤ Y T ω})
    (hcore : ∀ q : ℝ, 0 < q → q < d →
      Tendsto (fun T : ℕ => P.real {ω | q * Real.log (T : ℝ) ≤ (Y T ω : ℝ)})
        atTop (𝓝 1)) :
    ∃ δ > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      (d+δ) * Real.log (T : ℝ) ≤ ∫ ω, (Y T ω : ℝ) ∂P := by
  let q : ℝ := d - min (d/2) (c/16)
  have hq : 0 < q := by
    dsimp [q]
    have h := min_le_left (d/2) (c/16)
    linarith
  have hqd : q < d := by
    dsimp [q]
    have h := lt_min (show 0 < d/2 by positivity) (show 0 < c/16 by positivity)
    linarith
  have hqge : d - c/16 ≤ q := by
    dsimp [q]
    have h := min_le_right (d/2) (c/16)
    linarith
  have hprob : ∀ᶠ T : ℕ in atTop,
      1 - c/(16*q) < P.real {ω | q * Real.log (T : ℝ) ≤ (Y T ω : ℝ)} := by
    have hlim := hcore q hq hqd
    have hlt : 1 - c/(16*q) < 1 := by
      have h := div_pos hc (show 0 < 16*q by positivity)
      linarith
    exact hlim.eventually (Ioi_mem_nhds hlt)
  refine ⟨c/8, by positivity, ?_⟩
  filter_upwards [hprob, checkedLateHarmonic hq, eventually_ge_atTop (16:ℕ)] with T hp hh hT
  dsimp only at hh
  let L := Real.log (T : ℝ)
  let a := ⌈q * L⌉₊
  have hlog : 0 ≤ L := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ T by omega))
  have hsplit := checkedFiniteSplit P (Y T) (hY T) (T:=T) (a:=a) (b:=T-2)
    (hbounded T (by omega)) (u:=q*L) (Nat.le_ceil (q*L))
  have hbase : (q-c/16)*L ≤
      (q*L) * P.real {ω | q*L ≤ (Y T ω : ℝ)} := by
    have hpq : q-c/16 ≤ q * P.real {ω | q*L ≤ (Y T ω : ℝ)} := by
      calc
        q-c/16 = q * (1-c/(16*q)) := by field_simp [hq.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hp.le hq.le
    calc
      _ ≤ (q * P.real {ω | q*L ≤ (Y T ω : ℝ)}) * L :=
        mul_le_mul_of_nonneg_right hpq hlog
      _ = _ := by ring
  have htailSum : c * (L/4) ≤ ∑ k ∈ Ico a (T-2), P.real {ω | k+1 ≤ Y T ω} := by
    calc
      c * (L/4) ≤ c * (∑ k ∈ Ico a (T-2), 1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hh.2 hc.le
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hk' := (mem_Ico.mp hk).2
        have h := htail (k+1) T (by omega) (by omega)
        push_cast at h
        simpa only [mul_one_div] using h
  have hqL := mul_le_mul_of_nonneg_right hqge hlog
  change (d+c/8)*L ≤ ∫ ω, (Y T ω : ℝ) ∂P
  linarith

end FrontierRL.Maillard320.Combine
namespace FrontierRL.Maillard320.Typical

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

-- A sequence of almost-sure eventual implications transfers asymptotic probability one.
theorem checkedEventuallyTransfer (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (hB : ∀ n, MeasurableSet (B n))
    (hlim : Tendsto (fun n => P.real (A n)) atTop (𝓝 1))
    (himp : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n → ω ∈ B n) :
    Tendsto (fun n => P.real (B n)) atTop (𝓝 1) := by
  let badTail (n : ℕ) : Set Ω := ⋃ k : ℕ, ⋃ (_ : n ≤ k), A k \ B k
  have hmeas : ∀ n, MeasurableSet (badTail n) := by
    intro n
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (hA k).diff (hB k)
  have hanti : Antitone badTail := by
    intro n m hnm ω hω
    rcases mem_iUnion.mp hω with ⟨k, hk⟩
    rcases mem_iUnion.mp hk with ⟨hmk, hb⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hnm.trans hmk, hb⟩⟩
  have hzero : P (⋂ n, badTail n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp himp)
    intro ω hω hp
    obtain ⟨N, hN⟩ := eventually_atTop.mp hp
    rcases mem_iUnion.mp (mem_iInter.mp hω N) with ⟨k, hk⟩
    rcases mem_iUnion.mp hk with ⟨hNk, hb⟩
    exact hb.2 (hN k hNk hb.1)
  have htail : Tendsto (fun n => P (badTail n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (μ := P) (fun n => (hmeas n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hzero] at ht
    exact ht
  have hreal : Tendsto (fun n => P.real (badTail n)) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ⊤ by simp)).comp htail
  have hlower : Tendsto (fun n => P.real (A n) - P.real (badTail n)) atTop (𝓝 1) := by
    simpa using hlim.sub hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
  · intro n
    have hdiff : (A n \ B n) ⊆ badTail n := by
      intro ω hω
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hω⟩⟩
    have hsub : P.real (A n) - P.real (B n) ≤ P.real (badTail n) :=
      (le_measureReal_diff (μ := P) (s₁ := A n) (s₂ := B n)).trans (measureReal_mono hdiff)
    linarith
  · intro n
    exact measureReal_le_one

-- Positivity of the information divergence between distinct means.
theorem checkedPositiveDiv {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    0 < divergence b a := by
  have ha := hb.trans hab
  have hr : 0 < b/a := by positivity
  have hr' : b/a < 1 := (div_lt_iff₀ ha).2 (by simpa using hab)
  unfold divergence
  linarith [Real.log_lt_sub_one_of_pos hr (ne_of_lt hr')]

-- The empirical mean is measurable even at a measurable random integer index.
theorem checkedMeasurableAvg (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (N : Ω → ℕ) (hN : Measurable N) :
    Measurable (fun ω => avg (fun i => X i ω) (N ω)) := by
  have hmean : Measurable (fun p : Ω × ℕ => avg (fun i => X i p.1) p.2) := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun ω => (∑ j ∈ Finset.range n, X j ω) / (n : ℝ))
    exact (Finset.measurable_sum (Finset.range n) fun i _ => hX i).div_const _
  exact hmean.comp (measurable_id.prodMk hN)

-- Every finite count from the actual chosen-arm recursion is measurable.
theorem checkedMeasurablePulls (X Z U : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hZ : ∀ n, Measurable (Z n))
    (hU : ∀ n, Measurable (U n)) (t : ℕ) :
    Measurable (fun ω => pulls (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω) t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    let m : Ω → ℕ := fun ω => pulls (fun i => X i ω) (fun i => Z i ω) (fun i => U i ω) t
    let n : Ω → ℕ := fun ω => t + 2 - m ω
    have hm : Measurable m := ih
    have hn : Measurable n := (measurable_of_countable (fun (j : ℕ) => t + 2 - j)).comp hm
    have hmc : Measurable (fun ω => (m ω : ℝ)) :=
      (measurable_of_countable (fun (j : ℕ) => (j : ℝ))).comp hm
    have hnc : Measurable (fun ω => (n ω : ℝ)) :=
      (measurable_of_countable (fun (j : ℕ) => (j : ℝ))).comp hn
    let x : Ω → ℝ := fun ω => avg (fun i => X i ω) (n ω)
    let z : Ω → ℝ := fun ω => avg (fun i => Z i ω) (m ω)
    have hx : Measurable x := checkedMeasurableAvg X hX n hn
    have hz : Measurable z := checkedMeasurableAvg Z hZ m hm
    have hc : Measurable (fun ω => chance (n ω) (m ω) (x ω) (z ω)) := by
      unfold chance weight divergence
      fun_prop
    have hnext : Measurable (fun ω => if U t ω < chance (n ω) (m ω) (x ω) (z ω)
        then m ω + 1 else m ω) :=
      Measurable.ite (measurableSet_lt (hU t) hc) (hm.add measurable_const) hm
    exact hnext

-- The measurable count of uniforms below a fixed threshold in a finite index set.
theorem checkedMeasurableHits (U : ℕ → Ω → ℝ) (hU : ∀ n, Measurable (U n))
    (β : ℝ) (T : ℕ) :
    Measurable (fun ω => hits (fun i => U i ω) β T) := by
  have haux : ∀ s : Finset ℕ,
      Measurable (fun ω => (s.filter fun j => U j ω < (T:ℝ)^(-β)).card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hite : Measurable (fun ω => if U i ω < (T:ℝ)^(-β) then
            (s.filter fun j => U j ω < (T:ℝ)^(-β)).card + 1
          else (s.filter fun j => U j ω < (T:ℝ)^(-β)).card) :=
        Measurable.ite (measurableSet_lt (hU i) measurable_const) (ih.add measurable_const) ih
      convert hite using 1
      funext ω
      rw [Finset.filter_insert]
      by_cases htest : U i ω < (T:ℝ)^(-β)
      · simp only [if_pos htest]
        exact Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_filter.mp hm).1)
      · simp [htest]
  exact haux _

-- Transfer from the deterministic strategy guarantee and the coin hit limit.
theorem checkedTypical (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) {a b q : ℝ} (h : Experiment P X Z U a b)
    (hq : 0 < q) (hqd : q < 1 / divergence b a)
    (hstrategy : ∀ x z : ℕ → ℝ, Regular x a → Regular z b →
      ∀ β ∈ Ioo (0 : ℝ) 1, q * divergence b a < β →
      ∀ᶠ T : ℕ in atTop, ∀ u : ℕ → ℝ,
        q * Real.log (T:ℝ) ≤ (hits u β T : ℝ) →
        q * Real.log (T:ℝ) ≤ (pulls x z u (T-2) : ℝ))
    (hcoins : ∀ β ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun T : ℕ => P.real {ω | q * Real.log (T:ℝ) ≤
        (hits (fun i => U i ω) β T : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun T : ℕ => P.real {ω | q * Real.log (T:ℝ) ≤
      (count X Z U T ω : ℝ)}) atTop (𝓝 1) := by
  have hd := checkedPositiveDiv h.pos h.gap
  have ha := h.pos.trans h.gap
  let β := (q * divergence b a + 1) / 2
  have hqprod : q * divergence b a < 1 := (lt_div_iff₀ hd).mp hqd
  have hβ : β ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [β]; positivity
    · dsimp [β]; linarith
  have hqβ : q * divergence b a < β := by dsimp [β]; linarith
  let A (T : ℕ) : Set Ω := {ω | q * Real.log (T : ℝ) ≤ (hits (fun i => U i ω) β T : ℝ)}
  let B (T : ℕ) : Set Ω := {ω | q * Real.log (T : ℝ) ≤ (count X Z U T ω : ℝ)}
  have hAm : ∀ T, MeasurableSet (A T) := by
    intro T
    exact measurableSet_le measurable_const
      ((measurable_of_countable (fun (j : ℕ) => (j : ℝ))).comp
        (checkedMeasurableHits U h.coins.meas β T))
  have hBm : ∀ T, MeasurableSet (B T) := by
    intro T
    exact measurableSet_le measurable_const
      ((measurable_of_countable (fun (j : ℕ) => (j : ℝ))).comp
        (checkedMeasurablePulls X Z U h.left.meas h.right.meas h.coins.meas (T-2)))
  have himp : ∀ᵐ ω ∂P, ∀ᶠ T in atTop, ω ∈ A T → ω ∈ B T := by
    filter_upwards [Laws.checkedRegular P ha h.left, Laws.checkedRegular P h.pos h.right]
      with ω hx hz
    filter_upwards [hstrategy (fun i => X i ω) (fun i => Z i ω) hx hz β hβ hqβ]
      with T hT
    exact hT (fun i => U i ω)
  exact checkedEventuallyTransfer P A B hAm hBm (hcoins β hβ) himp

end FrontierRL.Maillard320.Typical

namespace FrontierRL.Maillard320.Existence

open MeasureTheory ProbabilityTheory

abbrev Stream := ℕ → ℝ
abbrev Sample := (Stream × Stream) × Stream

noncomputable def streamMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure Stream :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (streamMeasure ν) := by
  unfold streamMeasure
  infer_instance

noncomputable def uniformMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0:ℝ) 1)

instance : IsProbabilityMeasure uniformMeasure := by
  constructor
  simp [uniformMeasure, Real.volume_Icc]

lemma uniformMeasure_lt (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    uniformMeasure.real (Set.Iio r) = r := by
  have hset : Set.Iio r ∩ Set.Icc (0:ℝ) 1 = Set.Ico 0 r := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · intro h
      exact ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, h.2.le.trans hr.2⟩
  unfold uniformMeasure Measure.real
  rw [Measure.restrict_apply measurableSet_Iio, hset, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hr.1]

lemma stream_eval_map (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : ℕ) :
    (streamMeasure ν).map (fun s : Stream => s j) = ν := by
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).map_eq

lemma stream_pullback {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : Ω → Stream) (hf : Measurable f) (hlaw : P.map f = streamMeasure ν) :
    (∀ j, Measurable (fun ω => f ω j)) ∧
      iIndepFun (fun j ω => f ω j) P ∧
      (∀ j, P.map (fun ω => f ω j) = ν) := by
  have hmeas (j : ℕ) : Measurable (fun ω => f ω j) := (measurable_pi_apply j).comp hf
  have hcoord (j : ℕ) : P.map (fun ω => f ω j) = ν := by
    change P.map ((fun s : Stream => s j) ∘ f) = ν
    rw [← Measure.map_map (measurable_pi_apply j) hf, hlaw, stream_eval_map]
  refine ⟨hmeas, ?_, hcoord⟩
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).2
  simpa only [hcoord] using hlaw

-- Construct the reward and randomization streams on the same product space.
theorem checkedExistsExperimentOnProduct (a b : ℝ) (hb : 0 < b) (hab : b < a) :
    ∃ P : Measure Sample, IsProbabilityMeasure P ∧
      ∃ X Z U : ℕ → Sample → ℝ, Experiment P X Z U a b := by
  have ha : 0 < a := hb.trans hab
  letI : IsProbabilityMeasure (expMeasure (1/a)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr ha)
  letI : IsProbabilityMeasure (expMeasure (1/b)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hb)
  let A := streamMeasure (expMeasure (1/a))
  let B := streamMeasure (expMeasure (1/b))
  let C := streamMeasure uniformMeasure
  let P : Measure Sample := (A.prod B).prod C
  haveI : IsProbabilityMeasure A := by dsimp [A]; infer_instance
  haveI : IsProbabilityMeasure B := by dsimp [B]; infer_instance
  haveI : IsProbabilityMeasure C := by dsimp [C]; infer_instance
  haveI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let f : Sample → Stream := fun ω => ω.1.1
  let g : Sample → Stream := fun ω => ω.1.2
  let h : Sample → Stream := fun ω => ω.2
  have hf : Measurable f := measurable_fst.comp measurable_fst
  have hg : Measurable g := measurable_snd.comp measurable_fst
  have hh : Measurable h := measurable_snd
  have hA : P.map f = A := by
    change P.map (Prod.fst ∘ Prod.fst) = A
    rw [← Measure.map_map measurable_fst measurable_fst]
    simp only [P, Measure.map_fst_prod, measure_univ, one_smul]
  have hB : P.map g = B := by
    change P.map (Prod.snd ∘ Prod.fst) = B
    rw [← Measure.map_map measurable_snd measurable_fst]
    simp only [P, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
  have hC : P.map h = C := by
    change P.map Prod.snd = C
    simp only [P, Measure.map_snd_prod, measure_univ, one_smul]
  obtain ⟨hmA, hiA, hcA⟩ := stream_pullback P (expMeasure (1/a)) f hf hA
  obtain ⟨hmB, hiB, hcB⟩ := stream_pullback P (expMeasure (1/b)) g hg hB
  obtain ⟨hmC, hiC, hcC⟩ := stream_pullback P uniformMeasure h hh hC
  refine ⟨P, inferInstance, fun j ω => f ω j, fun j ω => g ω j,
    fun j ω => h ω j, ?_⟩
  refine ⟨hb, hab, ⟨hmA, hiA, hcA⟩, ⟨hmB, hiB, hcB⟩,
    ⟨hmC, hiC, ?_⟩, ?_, ?_⟩
  · intro j r hr
    change P.real ((fun ω => h ω j) ⁻¹' Set.Iio r) = r
    rw [← map_measureReal_apply (hmC j) measurableSet_Iio, hcC j]
    exact uniformMeasure_lt r hr
  · change IndepFun f g P
    apply (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).2
    change P.map Prod.fst = (P.map f).prod (P.map g)
    rw [hA, hB]
    simp only [P, Measure.map_fst_prod, measure_univ, one_smul]
  · change IndepFun Prod.fst Prod.snd P
    exact indepFun_prod (μ := A.prod B) (ν := C) measurable_id measurable_id

-- The underlying measurable type is also available as an existential witness.
theorem checkedExistsExperiment (a b : ℝ) (hb : 0 < b) (hab : b < a) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ),
      @IsProbabilityMeasure Ω mΩ P ∧
      ∃ X Z U : ℕ → Ω → ℝ, @Experiment Ω mΩ P X Z U a b := by
  obtain ⟨P, hP, X, Z, U, he⟩ := checkedExistsExperimentOnProduct a b hb hab
  exact ⟨Sample, inferInstance, P, hP, X, Z, U, he⟩

end FrontierRL.Maillard320.Existence

namespace FrontierRL.Maillard320.Conclusion

open Filter MeasureTheory Topology

variable {Ω : Type*} [MeasurableSpace Ω]

-- Expected cumulative gap after each arm has been sampled once and the remaining rounds
-- use the full-count rule. The left arm has the larger mean.
noncomputable def regret (P : Measure Ω) (X Z U : ℕ → Ω → ℝ) (a b : ℝ) (T : ℕ) : ℝ :=
  ∫ ω, (a - b) * (count X Z U T ω : ℝ) ∂P

noncomputable def ratio (P : Measure Ω) (X Z U : ℕ → Ω → ℝ) (a b : ℝ) (T : ℕ) : EReal :=
  ((regret P X Z U a b T / Real.log (T : ℝ) : ℝ) : EReal)

theorem core (P : Measure Ω) [IsProbabilityMeasure P] (X Z U : ℕ → Ω → ℝ)
    (a b : ℝ) (h : Experiment P X Z U a b) (q : ℝ) (hq : 0 < q)
    (hqd : q < 1 / divergence b a) :
    Tendsto (fun T : ℕ => P.real {ω | q * Real.log (T:ℝ) ≤
      (count X Z U T ω : ℝ)}) atTop (𝓝 1) :=
  Typical.checkedTypical P X Z U h hq hqd
    (fun x z hx hz _ hβ hgap =>
      Strategy.checkedHitsToPulls x z h.pos h.gap hx hz hq hgap hβ.2)
    (fun _ hβ => Coins.checkedHitsTendsto h.coins hβ.1 hβ.2 hq)

theorem countBound (P : Measure Ω) [IsProbabilityMeasure P] (X Z U : ℕ → Ω → ℝ)
    (a b : ℝ) (h : Experiment P X Z U a b) :
    ∃ δ > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      (1 / divergence b a + δ) * Real.log (T : ℝ) ≤ ∫ ω, (count X Z U T ω : ℝ) ∂P := by
  obtain ⟨c, hc, htail⟩ := Rare.checkedRareProbability P X Z U a b h
  have hd := Typical.checkedPositiveDiv h.pos h.gap
  exact Combine.checkedTwoZone P (count X Z U) (Chance.measurable_count P X Z U a b h)
    (Chance.count_le X Z U) hc (one_div_pos.mpr hd) htail (core P X Z U a b h)

theorem regretBound (P : Measure Ω) [IsProbabilityMeasure P] (X Z U : ℕ → Ω → ℝ)
    (a b : ℝ) (h : Experiment P X Z U a b) :
    ∃ ε > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      (a - b) / divergence b a + ε ≤ regret P X Z U a b T / Real.log (T : ℝ) := by
  have hg := sub_pos.mpr h.gap
  obtain ⟨δ, hδ, hl⟩ := countBound P X Z U a b h
  refine ⟨(a-b)*δ, mul_pos hg hδ, ?_⟩
  filter_upwards [hl, eventually_ge_atTop 2] with T hT h2
  have hlog : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  rw [le_div_iff₀ hlog, regret, integral_const_mul]
  calc
    _ = (a-b) * ((1 / divergence b a + δ) * Real.log (T:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT hg.le

theorem strictLower (P : Measure Ω) [IsProbabilityMeasure P] (X Z U : ℕ → Ω → ℝ)
    (a b : ℝ) (h : Experiment P X Z U a b) :
    (((a-b) / divergence b a : ℝ) : EReal) < liminf (ratio P X Z U a b) atTop := by
  obtain ⟨ε,hε,hev⟩ := regretBound P X Z U a b h
  refine lt_of_lt_of_le (b := (((a-b) / divergence b a + ε : ℝ) : EReal))
    (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)) ?_
  exact le_liminf_of_le (h := hev.mono fun _ hT => EReal.coe_le_coe_iff.mpr hT)

theorem violation (P : Measure Ω) [IsProbabilityMeasure P] (X Z U : ℕ → Ω → ℝ)
    (a b : ℝ) (h : Experiment P X Z U a b) :
    (((a-b) / divergence b a : ℝ) : EReal) < limsup (ratio P X Z U a b) atTop :=
  (strictLower P X Z U a b h).trans_le (liminf_le_limsup)

end FrontierRL.Maillard320.Conclusion
namespace FrontierRL.Maillard320.Certificate

open MeasureTheory Filter Topology Chance Conclusion

def existence : Prop :=
  ∀ a b : ℝ, 0 < b → b < a →
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ),
      @IsProbabilityMeasure Ω mΩ P ∧
      ∃ X Z U : ℕ → Ω → ℝ, @Experiment Ω mΩ P X Z U a b

theorem checkedExistence : existence := Existence.checkedExistsExperiment

def actualCount : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ), Experiment P X Z U a b →
    ∀ T : ℕ, 2 ≤ T → Measurable (count X Z U T) ∧
    (∀ ω, 1 ≤ count X Z U T ω ∧ count X Z U T ω ≤ T-1) ∧
    Integrable (fun ω => (a-b) * (count X Z U T ω : ℝ)) P

theorem checkedActualCount : actualCount := by
  intro Ω _ P _ X Z U a b h T hT
  have hm := measurable_count P X Z U a b h T
  refine ⟨hm, count_bounds X Z U T hT, Integrable.const_mul ?_ _⟩
  have hc : Measurable (fun ω => (count X Z U T ω : ℝ)) :=
    (measurable_of_countable (f := fun n : ℕ => (n:ℝ))).comp hm
  apply (integrable_const (μ := P) (T:ℝ)).mono' hc.aestronglyMeasurable
  refine Filter.Eventually.of_forall (fun ω => ?_)
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast count_le X Z U T hT ω

def selectionLaw : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ), Experiment P X Z U a b →
    ∀ (t : ℕ) (B : Set (Past t)), MeasurableSet B →
      P.real (pastAt X Z U t ⁻¹' B ∩
        {ω | count X Z U (t+2) ω < count X Z U (t+3) ω}) =
      ∫ ω in pastAt X Z U t ⁻¹' B,
        let m := count X Z U (t+2) ω
        let n := t+2-m
        chance n m (avg (fun j => X j ω) n) (avg (fun j => Z j ω) m) ∂P

theorem checkedSelectionLaw : selectionLaw :=
  fun _ _ P _ => count_choice_integrated P

def longRuns : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ), Experiment P X Z U a b →
    ∃ c : ℝ, 0 < c ∧ ∀ (M T : ℕ), 1 ≤ M → M + 2 ≤ T →
      c / (M : ℝ) ≤ P.real {ω | M ≤ count X Z U T ω}

theorem checkedLongRuns : longRuns :=
  fun _ _ P _ => Rare.checkedRareProbability P

def typicalRuns : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ), Experiment P X Z U a b →
    ∀ q : ℝ, 0 < q → q < 1 / divergence b a →
      Tendsto (fun T : ℕ => P.real {ω | q * Real.log (T:ℝ) ≤
        (count X Z U T ω : ℝ)}) atTop (𝓝 1)

theorem checkedTypicalRuns : typicalRuns :=
  fun _ _ P _ => core P

def eventualExcess : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ), Experiment P X Z U a b →
    ∃ ε > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      (a - b) / divergence b a + ε ≤ regret P X Z U a b T / Real.log (T : ℝ)

theorem checkedEventualExcess : eventualExcess :=
  fun _ _ P _ => regretBound P

def lowerLimit : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ), Experiment P X Z U a b →
    (((a-b) / divergence b a : ℝ) : EReal) < liminf (ratio P X Z U a b) atTop

theorem checkedLowerLimit : lowerLimit :=
  fun _ _ P _ => strictLower P

def negativeAnswer : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z U : ℕ → Ω → ℝ) (a b : ℝ), Experiment P X Z U a b →
    (((a-b) / divergence b a : ℝ) : EReal) < limsup (ratio P X Z U a b) atTop

theorem checkedNegativeAnswer : negativeAnswer :=
  fun _ _ P _ => violation P

def counterexamples : Prop :=
  ∀ a b : ℝ, 0 < b → b < a →
    ∃ P : Measure Existence.Sample, IsProbabilityMeasure P ∧
      ∃ X Z U : ℕ → Existence.Sample → ℝ, Experiment P X Z U a b ∧
      (((a-b) / divergence b a : ℝ) : EReal) < limsup (ratio P X Z U a b) atTop

theorem checkedCounterexamples : counterexamples := by
  intro a b hb hab
  obtain ⟨P, hp, X, Z, U, he⟩ := Existence.checkedExistsExperimentOnProduct a b hb hab
  exact ⟨P, hp, X, Z, U, he, violation P X Z U a b he⟩

end FrontierRL.Maillard320.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Maillard320.Certificate.existence := FrontierRL.Maillard320.Certificate.checkedExistence
#print axioms FrontierRL.Maillard320.Certificate.checkedExistence
example : FrontierRL.Maillard320.Certificate.actualCount := FrontierRL.Maillard320.Certificate.checkedActualCount
#print axioms FrontierRL.Maillard320.Certificate.checkedActualCount
example : FrontierRL.Maillard320.Certificate.selectionLaw := FrontierRL.Maillard320.Certificate.checkedSelectionLaw
#print axioms FrontierRL.Maillard320.Certificate.checkedSelectionLaw
example : FrontierRL.Maillard320.Certificate.longRuns := FrontierRL.Maillard320.Certificate.checkedLongRuns
#print axioms FrontierRL.Maillard320.Certificate.checkedLongRuns
example : FrontierRL.Maillard320.Certificate.typicalRuns := FrontierRL.Maillard320.Certificate.checkedTypicalRuns
#print axioms FrontierRL.Maillard320.Certificate.checkedTypicalRuns
example : FrontierRL.Maillard320.Certificate.eventualExcess := FrontierRL.Maillard320.Certificate.checkedEventualExcess
#print axioms FrontierRL.Maillard320.Certificate.checkedEventualExcess
example : FrontierRL.Maillard320.Certificate.lowerLimit := FrontierRL.Maillard320.Certificate.checkedLowerLimit
#print axioms FrontierRL.Maillard320.Certificate.checkedLowerLimit
example : FrontierRL.Maillard320.Certificate.negativeAnswer := FrontierRL.Maillard320.Certificate.checkedNegativeAnswer
#print axioms FrontierRL.Maillard320.Certificate.checkedNegativeAnswer
example : FrontierRL.Maillard320.Certificate.counterexamples := FrontierRL.Maillard320.Certificate.checkedCounterexamples
#print axioms FrontierRL.Maillard320.Certificate.checkedCounterexamples

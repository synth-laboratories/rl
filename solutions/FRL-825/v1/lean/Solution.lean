import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# Tabular PPO with a learned TD critic

Rare-action likelihood ratios and drift signs, the scalar cutoff, exploration
clocks and the finite inequalities behind the actor and critic arguments.
All probabilities, steps and returns in these comparisons are real.
-/

open Finset Filter Topology

namespace ClosedLoop

noncomputable section

def den (p u : ℝ) := 1 + p * (Real.exp u - 1)

def ratio (p u : ℝ) := Real.exp u / den p u

def score (p u : ℝ) := Real.exp u * (1-p) / den p u ^ 2

def cap (l r h : ℝ) := if 0 ≤ h then h*r else -h*l

def move (l r h p u : ℝ) :=
  if cap l r h < h*(ratio p u - 1) then u else u + h*score p u

def jump (l r h p : ℝ) := move l r h p (h*(1-p))

def free (h : ℝ) := h + h * Real.exp h

def limitJump (l r h : ℝ) :=
  if cap l r h < h*(Real.exp h - 1) then h else free h

def ratio_derivative_stmt : Prop :=
  ∀ p u : ℝ, 0 ≤ p → p ≤ 1 →
    HasDerivAt (ratio p) (score p u) u

theorem ratio_derivative : ratio_derivative_stmt := by
  intro p u hp hp'
  have hd : den p u ≠ 0 := by
    unfold den
    rcases eq_or_lt_of_le hp with h | h
    · simp [← h]
    · have := mul_pos h (Real.exp_pos u)
      nlinarith
  have hd' : HasDerivAt (den p) (p*Real.exp u) u := by
    exact ((((Real.hasDerivAt_exp u).sub_const 1).const_mul p).const_add 1)
  have ht := (Real.hasDerivAt_exp u).div hd' hd
  have hq : Real.exp u * den p u - Real.exp u * (p * Real.exp u) =
      Real.exp u * (1-p) := by unfold den; ring
  rw [hq] at ht
  exact ht

def signed_clip_stmt : Prop :=
  ∀ l r h z : ℝ, (cap l r h < h*(z-1)) ↔
    (0 < h ∧ 1+r < z) ∨ (h < 0 ∧ z < 1-l)

theorem signed_clip : signed_clip_stmt := by
  intro l r h z
  unfold cap
  rcases lt_trichotomy h 0 with hn | h0 | hp
  · rw [if_neg (not_le.mpr hn)]
    simp only [not_lt.mpr hn.le, false_and, hn, true_and, false_or]
    constructor
    · intro he
      by_contra! ha
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr ha)]
    · intro ha
      nlinarith [mul_neg_of_neg_of_pos hn (sub_pos.mpr ha)]
  · simp [h0]
  · rw [if_pos hp.le]
    simp only [not_lt.mpr hp.le, false_and, hp, true_and, or_false]
    rw [mul_lt_mul_iff_right₀ hp]
    constructor <;> intro ha <;> linarith

def two_pass_limit_stmt : Prop :=
  ∀ l r h : ℝ, cap l r h ≠ h*(Real.exp h-1) →
    Tendsto (jump l r h) (𝓝 0) (𝓝 (limitJump l r h))

theorem two_pass_limit : two_pass_limit_stmt := by
  intro l r h hne
  have hx : Tendsto (fun p : ℝ => h*(1-p)) (𝓝 0) (𝓝 h) := by
    simpa using (tendsto_const_nhds (x := h)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ))))
  have hd : Tendsto (fun p : ℝ => den p (h*(1-p))) (𝓝 0) (𝓝 1) := by
    simpa [den] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).mul (hx.rexp.sub_const 1))
  have hr : Tendsto (fun p : ℝ => ratio p (h*(1-p))) (𝓝 0) (𝓝 (Real.exp h)) := by
    simpa [ratio] using hx.rexp.div hd one_ne_zero
  have hz := (hr.sub_const 1).const_mul h
  unfold jump move limitJump
  rcases lt_or_gt_of_ne hne with hc | hc
  · rw [if_pos hc]
    apply hx.congr'
    filter_upwards [tendsto_const_nhds.eventually_lt hz hc] with p hp
    exact (if_pos hp).symm
  · rw [if_neg (not_lt.mpr hc.le)]
    have hs : Tendsto (fun p : ℝ => score p (h*(1-p))) (𝓝 0) (𝓝 (Real.exp h)) := by
      simpa [score] using (hx.rexp.mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ))))).div
        (hd.pow 2) (by norm_num)
    apply (hx.add (hs.const_mul h)).congr'
    filter_upwards [hz.eventually_lt tendsto_const_nhds hc] with p hp
    exact (if_neg (not_lt.mpr hp.le)).symm

def win : ℝ := 1/2

def loss : ℝ := 1/20

def clip (h : ℝ) := limitJump (1/5) (1/5) h

def blend (q a b : ℝ) := q*a+(1-q)*b

def left (g : ℝ → ℝ) (q : ℝ) := blend q (g win) (g (-loss))

def right (g : ℝ → ℝ) (q : ℝ) := blend q (g (-win)) (g loss)

lemma win_bounds :
    3/2 < Real.exp win ∧ Real.exp win < 2 ∧
    1/2 < Real.exp (-win) ∧ Real.exp (-win) < 4/5 := by
  have ha := Real.add_one_lt_exp (show win ≠ 0 by norm_num [win])
  have hb := Real.exp_bound_div_one_sub_of_interval'
    (show 0 < win by norm_num [win]) (show win < 1 by norm_num [win])
  have hc := Real.add_one_lt_exp (show -win ≠ 0 by norm_num [win])
  have hd := Real.exp_pos (-win)
  have he : Real.exp win * Real.exp (-win) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold win at *
  norm_num at hb
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith [mul_lt_mul_of_pos_right ha hd]

lemma loss_bounds :
    1 < Real.exp loss ∧ Real.exp loss < 20/19 ∧
    19/20 < Real.exp (-loss) ∧ Real.exp (-loss) < 1 := by
  have ha := Real.add_one_lt_exp (show loss ≠ 0 by norm_num [loss])
  have hb := Real.exp_bound_div_one_sub_of_interval'
    (show 0 < loss by norm_num [loss]) (show loss < 1 by norm_num [loss])
  have hc := Real.add_one_lt_exp (show -loss ≠ 0 by norm_num [loss])
  have hd : Real.exp (-loss) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (by norm_num [loss])
  rw [Real.exp_zero] at hd
  unfold loss at *
  refine ⟨by linarith, ?_, by linarith, hd⟩
  norm_num at hb
  exact hb

def rare_branches_stmt : Prop :=
  clip win = win ∧ clip (-win) = -win ∧ clip loss = free loss ∧
  clip (-loss) = free (-loss) ∧
  ∀ h ∈ ({win, -win, loss, -loss} : Finset ℝ),
    Tendsto (jump (1/5) (1/5) h) (𝓝 0) (𝓝 (clip h))

theorem rare_branches : rare_branches_stmt := by
  obtain ⟨ha, _, _, hd⟩ := win_bounds
  obtain ⟨_, hb, hc, _⟩ := loss_bounds
  have hw : cap (1/5) (1/5) win < win*(Real.exp win-1) := by
    norm_num [cap, win] at *
    linarith
  have hw' : cap (1/5) (1/5) (-win) < -win*(Real.exp (-win)-1) := by
    norm_num [cap, win] at *
    linarith
  have hl : loss*(Real.exp loss-1) < cap (1/5) (1/5) loss := by
    norm_num [cap, loss] at *
    linarith
  have hl' : -loss*(Real.exp (-loss)-1) < cap (1/5) (1/5) (-loss) := by
    norm_num [cap, loss] at *
    linarith
  refine ⟨if_pos hw, if_pos hw', if_neg (not_lt.mpr hl.le), if_neg (not_lt.mpr hl'.le), ?_⟩
  intro h hh
  apply two_pass_limit
  simp only [mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact hw.ne
  · exact hw'.ne
  · exact hl.ne'
  · exact hl'.ne'

/-- The true mean, the clipped pair, then the unclipped pair. -/
def wrong_corner_stmt : Prop :=
  left id (1/8) = 3/160 ∧ right id (1/8) = -(3/160) ∧
  left clip (1/8) < 0 ∧ 0 < right clip (1/8) ∧
  0 < left free (1/8) ∧ right free (1/8) < 0

theorem wrong_corner : wrong_corner_stmt := by
  obtain ⟨hw, hw', hl, hl', _⟩ := rare_branches
  obtain ⟨ha, _, hb, _⟩ := win_bounds
  obtain ⟨hc, hd, he, hf⟩ := loss_bounds
  unfold wrong_corner_stmt left right blend
  rw [hw, hw', hl, hl']
  unfold free loss win at *
  norm_num
  constructor <;> first | linarith | constructor <;> first | linarith | constructor <;> linarith

def swing_corner_stmt : Prop :=
  0 < left id (1/6) ∧ 0 < left clip (1/6) ∧ 0 < right clip (1/6)

theorem swing_corner : swing_corner_stmt := by
  obtain ⟨hw, hw', hl, hl', _⟩ := rare_branches
  obtain ⟨ha, _, _, hb⟩ := loss_bounds
  unfold swing_corner_stmt left right blend
  rw [hw, hw', hl, hl']
  unfold free loss win at *
  norm_num
  constructor <;> linarith

def critical_mass_stmt : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 0 < left id q ∧
    left clip q = 0 ∧ 0 < right clip q

theorem critical_mass : critical_mass_stmt := by
  obtain ⟨hw, hw', hl, hl', _⟩ := rare_branches
  obtain ⟨ha, _, hc, hb⟩ := loss_bounds
  let z := Real.exp (-loss)
  let q := (1+z)/(11+z)
  have hz : 19/20 < z := hc
  have hz' : z < 1 := hb
  have hp : 0 < 11 + z := by linarith
  have hq : 0 < q := div_pos (by linarith) hp
  have hu : q < 1 := (div_lt_one hp).mpr (by linarith)
  have hmul : q * (11+z) = 1+z := div_mul_cancel₀ _ hp.ne'
  refine ⟨q, hq, hu, ?_, ?_, ?_⟩
  · unfold left blend
    simp only [id, win, loss]
    nlinarith [mul_lt_mul_of_pos_right hz' hq]
  · unfold left blend
    rw [hw, hl']
    change q*(1/2)+(1-q)*(-(1/20)+ -(1/20)*z) = 0
    linarith
  · unfold right blend
    rw [hw', hl]
    have hh : 0 < (1-q)*(Real.exp loss-z) := mul_pos (by linarith) (by linarith)
    change 0 < q*(-(1/2))+(1-q)*(1/20 + 1/20*Real.exp loss)
    linarith

def two_attractors_stmt : Prop :=
  let h : ℝ := 1/5
  let q : ℝ := 11/20
  let j := limitJump (1/2) (1/10)
  blend q h (-h) = 1/50 ∧ blend q (j h) (j (-h)) < 0 ∧ blend q (j (-h)) (j h) < 0

theorem two_attractors : two_attractors_stmt := by
  have hp := Real.add_one_lt_exp (show (1:ℝ)/5 ≠ 0 by norm_num)
  have hn := Real.add_one_lt_exp (show -((1:ℝ)/5) ≠ 0 by norm_num)
  have h1 : cap (1/2) (1/10) (1/5) < (1/5)*(Real.exp (1/5)-1) := by
    norm_num [cap]
    linarith
  have h2 : -((1:ℝ)/5)*(Real.exp (-(1/5))-1) < cap (1/2) (1/10) (-(1/5)) := by
    norm_num [cap] at *
    linarith
  simp only [two_attractors_stmt, blend, limitJump, if_pos h1, if_neg (not_lt.mpr h2.le), free]
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

/-! ## The general positive-advantage cutoff -/

def coeff : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => coeff n x + Real.exp (x * coeff n x)

def ascend (n : ℕ) (x : ℝ) := x * coeff n x

def halted (T h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if T < halted T h n then halted T h n
      else halted T h n + h * Real.exp (halted T h n)

lemma ascend_step (n : ℕ) (h : ℝ) :
    ascend (n+1) h = ascend n h + h * Real.exp (ascend n h) := by
  simp only [ascend, coeff, mul_add]

lemma coeff_pos (n : ℕ) (h : ℝ) : 0 ≤ coeff n h := by
  induction n with
  | zero => simp [coeff]
  | succ n ih => rw [coeff]; exact add_nonneg ih (Real.exp_pos _).le

lemma coeff_monotone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    coeff n x ≤ coeff n y := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff, coeff]
    exact add_le_add ih (Real.exp_le_exp.mpr
      (mul_le_mul hxy ih (coeff_pos n x) (hx.trans hxy)))

lemma coeff_big {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (n : ℝ) ≤ coeff n x := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff, Nat.cast_succ]
    exact add_le_add ih (Real.one_le_exp_iff.mpr (mul_nonneg hx (coeff_pos n x)))

lemma coeff_cont (n : ℕ) : Continuous (coeff n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add ((continuous_id.mul ih).rexp)

lemma ascend_cont (n : ℕ) : Continuous (ascend n) := continuous_id.mul (coeff_cont n)

lemma ascend_strict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) {n : ℕ} (hn : 0 < n) :
    ascend n x < ascend n y := by
  have hc : 0 < coeff n x := lt_of_lt_of_le (by exact_mod_cast hn) (coeff_big hx n)
  exact (mul_lt_mul_of_pos_right hxy hc).trans_le
    (mul_le_mul_of_nonneg_left (coeff_monotone hx hxy.le n) (hx.trans hxy.le))

def unique_cutoff_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℝ, 0 < T →
    ∃! h : ℝ, 0 < h ∧ ascend n h = T

theorem unique_cutoff : unique_cutoff_stmt := by
  intro n hn T ht
  have hle : T ≤ ascend n T := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact le_mul_of_one_le_right ht.le (h1.trans (coeff_big ht.le n))
  have hx : T ∈ Set.Icc (ascend n 0) (ascend n T) := ⟨by simpa [ascend] using ht.le, hle⟩
  obtain ⟨x, h0, he⟩ := intermediate_value_Icc ht.le (ascend_cont n).continuousOn hx
  have hp := lt_of_le_of_ne h0.1 (fun h => by rw [← h] at he; simp [ascend, ht.ne] at he)
  refine ⟨x, ⟨hp, he⟩, ?_⟩
  intro y hy
  exact le_antisymm
    (le_of_not_gt (fun h => (ascend_strict hp.le h hn).ne (he.trans hy.2.symm)))
    (le_of_not_gt (fun h => (ascend_strict hy.1.le h hn).ne (hy.2.trans he.symm)))

lemma halt_structure (T h : ℝ) (n : ℕ) :
    halted T h n = ascend n h ∨
    ∃ j : ℕ, j < n ∧ T < ascend j h ∧ halted T h n = ascend j h := by
  induction n with
  | zero => left; simp [ascend, coeff, halted]
  | succ n ih =>
    rw [halted]
    rcases ih with he | ⟨j, hj, ht, he⟩
    · rw [he]
      split
      next ht => exact Or.inr ⟨n, Nat.lt_succ_self n, ht, rfl⟩
      next => exact Or.inl (ascend_step n h).symm
    · rw [he, if_pos ht]
      exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, ht, rfl⟩

lemma halt_at_most {T h : ℝ} (hh : 0 < h) (n : ℕ) : halted T h n ≤ ascend n h := by
  induction n with
  | zero => simp [ascend, coeff, halted]
  | succ n ih =>
    rw [halted, ascend_step]
    split
    · exact ih.trans (le_add_of_nonneg_right (by positivity))
    · exact add_le_add ih (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ih) hh.le)

lemma halt_crossed (T h : ℝ) {j n : ℕ} (hj : j ≤ n) (ht : T < ascend j h)
    (hh : 0 < h) : halted T h n ≤ ascend j h := by
  have he : T < halted T h j := by
    rcases halt_structure T h j with he | ⟨_, _, ht', he⟩
    · rwa [he]
    · rwa [he]
  have hz : halted T h n = halted T h j := by
    induction n, hj using Nat.le_induction with
    | base => rfl
    | succ n _ ih => rw [halted, ih, if_pos he]
  rw [hz]
  exact halt_at_most hh j

/-- A strict inequality in the test on roots is essential at a tie. -/
def positive_cutoff_stmt : Prop :=
  ∀ (K : ℕ) (T b : ℝ), 0 < T →
    ((∀ h : ℝ, 0 < h → h ≤ b → (K : ℝ) * h ≤ halted T h K) ↔
    ∀ j : ℕ, 0 < j → j < K → ∀ t : ℝ, 0 < t → ascend j t = T →
      T < K*t → b ≤ t)

theorem positive_cutoff : positive_cutoff_stmt := by
  intro K T b ht
  constructor
  · intro hs j hj hjk t hp he hl
    by_contra! hb
    have hv : ∀ᶠ x in 𝓝[>] t, ascend j x < K*x :=
      ((ascend_cont j).continuousAt.eventually_lt
        (continuous_const.mul continuous_id).continuousAt (by simpa [he] using hl)).filter_mono
          nhdsWithin_le_nhds
    have hu : ∀ᶠ x in 𝓝[>] t, x ∈ Set.Ioo t b := Ioo_mem_nhdsGT hb
    obtain ⟨x, hx, h1, h2⟩ := (hv.and hu).exists
    have htt : T < ascend j x := he ▸ ascend_strict hp.le h1 hj
    have ha := hs x (hp.trans h1) h2.le
    exact hx.not_ge (ha.trans (halt_crossed T x hjk.le htt (hp.trans h1)))
  · intro hs h hp hb
    rcases halt_structure T h K with he | ⟨j, hj, hT, he⟩
    · rw [he, mul_comm]
      exact mul_le_mul_of_nonneg_left (coeff_big hp.le K) hp.le
    rw [he]
    have hj' : 0 < j := Nat.pos_of_ne_zero (fun hz => by
      rw [hz] at hT
      simp [ascend, coeff, not_lt.mpr ht.le] at hT)
    obtain ⟨t, ⟨ht', he'⟩, _⟩ := unique_cutoff j hj' T ht
    have hth : t < h := by
      by_contra! hn
      have ha : ascend j h ≤ ascend j t :=
        mul_le_mul hn (coeff_monotone hp.le hn j) (coeff_pos j h) ht'.le
      linarith
    have hk : (K : ℝ)*t ≤ T := le_of_not_gt (fun hv =>
      hth.not_ge (hb.trans (hs j hj' hj t ht' he' hv)))
    rw [← he', ascend, mul_comm (K : ℝ)] at hk
    rw [mul_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_left (((mul_le_mul_iff_right₀ ht').mp hk).trans
      (coeff_monotone ht'.le hth.le j)) hp.le

def down (L h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if L < down L h n then down L h n
      else down L h n + h*Real.exp (-down L h n)

def scaleDown : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, h => scaleDown n h + Real.exp (-(h*scaleDown n h))

lemma down_nonnegative {h : ℝ} (hp : 0 ≤ h) (L : ℝ) (n : ℕ) :
    0 ≤ down L h n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [down]
    split
    · exact ih
    · exact add_nonneg ih (by positivity)

lemma down_growth {h : ℝ} (hp : 0 ≤ h) (L : ℝ) (n : ℕ) :
    down L h (n+1) ≤ down L h n + h := by
  rw [down]
  split
  · exact le_add_of_nonneg_right hp
  · exact add_le_add_left (mul_le_of_le_one_right hp
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (down_nonnegative hp L n)))) _

def negative_bound_stmt : Prop :=
  ∀ (L h : ℝ) (n : ℕ), 0 < h → 0 ≤ L →
    down L h n ≤ n*h ∧
    (2 ≤ n → down L h n + h*(1-Real.exp (-h)) ≤ n*h)

theorem negative_bound : negative_bound_stmt := by
  intro L h n hh hl
  constructor
  · induction n with
    | zero => simp [down]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (down_growth hh.le L n).trans (add_le_add_right ih _)
  intro hn
  induction n, hn using Nat.le_induction with
  | base =>
    have he : down L h 1 = h := by simp [down, not_lt.mpr hl]
    rw [down, he]
    split
    · norm_num
      nlinarith [mul_pos hh (Real.exp_pos (-h))]
    · norm_num
      linarith
  | succ n _ ih =>
    have ha := down_growth hh.le L n
    rw [Nat.cast_succ, add_mul]
    linarith

lemma continuous_scaleDown (n : ℕ) : Continuous (scaleDown n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add ((continuous_id.mul ih).neg.rexp)

lemma scaleDown_zero (n : ℕ) : scaleDown n 0 = (n : ℝ) := by
  induction n with
  | zero => simp [scaleDown]
  | succ n ih => simp [scaleDown, ih]

lemma small_down (K : ℕ) {L h : ℝ} (hh : 0 < h) (hl : 0 < L) (hs : K*h < L) :
    down L h K = h*scaleDown K h := by
  induction K with
  | zero => simp [down, scaleDown]
  | succ n ih =>
    have hz : (n:ℝ)*h < L := by rw [Nat.cast_succ, add_mul] at hs; linarith
    have ht := ((negative_bound L h n hh hl.le).1.trans hz.le)
    rw [down, if_neg (not_lt.mpr ht), ih hz, scaleDown, mul_add]

lemma small_up (K : ℕ) {T h : ℝ} (hh : 0 < h) (ht : K*h < T) :
    K*h ≤ halted T h K := by
  rcases halt_structure T h K with he | ⟨j, _, hj, he⟩
  · rw [he, mul_comm]; exact mul_le_mul_of_nonneg_left (coeff_big hh.le K) hh.le
  · rw [he]; exact (ht.trans hj).le

lemma halted_nonneg {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (n : ℕ) :
    0 ≤ halted T h n := by
  rcases halt_structure T h n with he | ⟨_, _, hj, he⟩
  · rw [he]; exact mul_nonneg hh (coeff_pos n h)
  · rw [he]; exact (ht.trans hj).le

/-- Finite positive probabilities with both drift signs reversed. -/
def Reversal (K : ℕ) (T L b : ℝ) : Prop :=
  ∃ h z q : ℝ, 0 < h ∧ 0 < z ∧ h+z ≤ b ∧ 0 < q ∧ q < 1 ∧
    0 < blend q h (-z) ∧
    blend q (halted T h K) (-down L z K) < 0 ∧
    0 < blend q (-down L h K) (halted T z K)

lemma drift_mixture {K : ℕ} {T L b h : ℝ} (hk : 2 ≤ K) (ht : 0 < T) (hl : 0 < L)
    (hp : 0 < h) (hb : h < b) (hu : halted T h K < K*h) :
    Reversal K T L b := by
  have hv : ∀ᶠ z in 𝓝 (0:ℝ), halted T h K < h*scaleDown K z :=
    continuousAt_const.eventually_lt
      (continuous_const.mul (continuous_scaleDown K)).continuousAt (by
        simpa [scaleDown_zero, mul_comm] using hu)
  have hl' : ∀ᶠ z in 𝓝 (0:ℝ), (K:ℝ)*z < L :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using hl)
  have ht' : ∀ᶠ z in 𝓝 (0:ℝ), (K:ℝ)*z < T :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using ht)
  have hs : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Set.Ioo (0:ℝ) (b-h) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hb)
  obtain ⟨z, ⟨hz, hb'⟩, hu', hzL, hzT⟩ :=
    (hs.and ((hv.and (hl'.and ht')).filter_mono nhdsWithin_le_nhds)).exists
  have hw : z*halted T h K < h*down L z K := by
    rw [small_down K hz hl hzL]
    linarith [mul_lt_mul_of_pos_left hu' hz]
  have hd : down L h K < K*h := by
    have hlt : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith [(negative_bound L h K hp hl.le).2 hk,
      mul_pos hp (sub_pos.mpr hlt)]
  have hw' : z*down L h K < h*halted T z K := by
    have hu2 := small_up K hz hzT
    linarith [mul_lt_mul_of_pos_left hd hz, mul_le_mul_of_nonneg_left hu2 hp.le]
  let q := z/(h+z)
  have hq : 0 < q := div_pos hz (by positivity)
  have hq' : q < 1 := (div_lt_one (by positivity : 0 < h+z)).mpr (by linarith)
  have hqz : q*(h+z) = z := div_mul_cancel₀ _ (by positivity)
  have hx : blend q (halted T h K) (-down L z K) < 0 := by
    apply (mul_lt_mul_iff_left₀ (show 0 < h+z by positivity)).mp
    rw [zero_mul]
    unfold blend
    linear_combination hw + (halted T h K + down L z K) * hqz
  have hy : 0 < blend q (-down L h K) (halted T z K) := by
    apply (mul_pos_iff_of_pos_right (show 0 < h + z by positivity)).mp
    unfold blend
    linear_combination hw' + (down L h K + halted T z K) * hqz
  have hc (u v : ℝ) : Continuous (fun x : ℝ => blend x u v) :=
    (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hm : ∀ᶠ t in 𝓝 q, blend t (halted T h K) (-down L z K) < 0 :=
    (hc _ _).continuousAt.eventually_lt continuousAt_const hx
  have hn : ∀ᶠ t in 𝓝 q, 0 < blend t (-down L h K) (halted T z K) :=
    continuousAt_const.eventually_lt (hc _ _).continuousAt hy
  have ho : ∀ᶠ t in 𝓝[>] q, t ∈ Set.Ioo q 1 := Ioo_mem_nhdsGT hq'
  obtain ⟨t, ⟨hqt, ht1⟩, hx', hy'⟩ :=
    (ho.and ((hm.and hn).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨h, z, t, hp, hz, by linarith, hq.trans hqt, ht1, ?_, hx', hy'⟩
  unfold blend
  linarith [mul_lt_mul_of_pos_right hqt (show 0 < h+z by positivity)]

/-- Exact threshold for a two-point law and a deterministic opponent, in the
limiting recursion with active equality. The probability argument and the
general random-baseline reduction are separate. -/
def reversal_iff_stmt : Prop :=
  ∀ (K : ℕ) (T L b : ℝ), 2 ≤ K → 0 < T → 0 < L →
    (Reversal K T L b ↔
      ∃ j : ℕ, 0 < j ∧ j < K ∧ ∃ t : ℝ, 0 < t ∧ ascend j t = T ∧ T < K*t ∧ t < b)

theorem reversal_iff : reversal_iff_stmt := by
  intro K T L b hk ht hl
  constructor
  · rintro ⟨h, z, q, hp, hz, hb, hq, hu, ha, hm, _⟩
    by_contra! hbad
    have hg : ∀ j : ℕ, 0 < j → j < K → ∀ t : ℝ,
        0 < t → ascend j t = T → T < K*t → b ≤ t := by
      intro j hj hj' t h1 h2 h3
      exact hbad j hj hj' t h1 h2 h3
    have hx := (positive_cutoff K T b ht).mpr hg h hp (by linarith)
    have hy := (negative_bound L z K hz hl.le).1
    have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    unfold blend at ha hm
    linarith [mul_le_mul_of_nonneg_left hx hq.le,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu.le), mul_pos hK ha]
  · rintro ⟨j, hj, hjk, t, hp, he, hu, hb⟩
    obtain ⟨d, hd, hd'⟩ := exists_between hb
    have hh : ¬(∀ h : ℝ, 0 < h → h ≤ d → (K : ℝ)*h ≤ halted T h K) := by
      intro hg
      exact hd.not_ge ((positive_cutoff K T d ht).mp hg j hj hjk t hp he hu)
    push Not at hh
    obtain ⟨h, hh, hh', hw⟩ := hh
    exact drift_mixture hk ht hl hh (hh'.trans_lt hd') hw

def two_epochs_iff_stmt : Prop :=
  ∀ T L b : ℝ, 0 < T → 0 < L → (Reversal 2 T L b ↔ T < b)

theorem two_epochs_iff : two_epochs_iff_stmt := by
  intro T L b ht hl
  rw [reversal_iff 2 T L b le_rfl ht hl]
  constructor
  · rintro ⟨j, hj, hj', t, _, he, _, hb⟩
    have : j = 1 := by omega
    simp [this, ascend, coeff] at he
    exact he ▸ hb
  · intro hb
    refine ⟨1, by decide, by decide, T, ht, ?_, ?_, hb⟩
    · simp [ascend, coeff]
    · norm_num
      linarith

/-- At the maximum possible advantage, common nonnegative advantages
contribute no positive correction. This is the finite-p comparison. -/
def finite_ratio_stmt : Prop :=
  ∀ p u v : ℝ, 0 < p → p ≤ 1/2 → u ≤ v → 0 < v →
    ratio p u < Real.exp v ∧ 0 ≤ score p u ∧ score p u ≤ Real.exp v

theorem finite_ratio : finite_ratio_stmt := by
  intro p u v hp hp' huv hv
  have he := Real.exp_pos u
  have he' : 1 < Real.exp v := Real.one_lt_exp_iff.mpr hv
  have hd : 0 < den p u := by unfold den; nlinarith
  have hs : 0 ≤ score p u :=
    div_nonneg (mul_nonneg he.le (by linarith)) (sq_nonneg _)
  have hmono := Real.exp_le_exp.mpr huv
  refine ⟨?_, hs, ?_⟩
  · rw [ratio, div_lt_iff₀ hd]
    by_cases h : Real.exp u ≤ 1
    · have ha : Real.exp u ≤ den p u := by
        unfold den
        nlinarith [mul_nonneg (show 0 ≤ 1-p by linarith) (sub_nonneg.mpr h)]
      exact ha.trans_lt (by nlinarith)
    · have ha : 1 < den p u := lt_add_of_pos_right _ (mul_pos hp (by linarith))
      exact hmono.trans_lt (by nlinarith)
  · rw [score, div_le_iff₀ (pow_pos hd 2)]
    by_cases h : Real.exp u ≤ 1
    · have ha : (1+Real.exp u)/2 ≤ den p u := by
        unfold den
        nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h)]
      have hb : Real.exp u ≤ den p u ^ 2 := by
        nlinarith [sq_nonneg (Real.exp u-1),
          mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ den p u+(1+Real.exp u)/2 by positivity)]
      nlinarith [mul_pos he hp, mul_nonneg (sub_nonneg.mpr he'.le) (sq_nonneg (den p u))]
    · have ha : 1 < den p u := lt_add_of_pos_right _ (mul_pos hp (by linarith))
      have hb : 1 ≤ den p u ^ 2 := by nlinarith
      nlinarith [mul_pos he hp, mul_le_mul_of_nonneg_left hb (Real.exp_pos v).le]

def repeated_moves_stmt : Prop :=
  ∀ (h : ℝ) (K : ℕ), 2 ≤ K → h ≠ 0 → (K : ℝ)*h < ascend K h

theorem repeated_moves : repeated_moves_stmt := by
  intro h K hk hn
  have aux (n : ℕ) : h < h*Real.exp (ascend (n+1) h) := by
    have hc : 0 < coeff (n+1) h := by
      rw [coeff]
      exact add_pos_of_nonneg_of_pos (coeff_pos _ _) (Real.exp_pos _)
    rcases lt_or_gt_of_ne hn with hh | hh
    · have ha : ascend (n+1) h < 0 := mul_neg_of_neg_of_pos hh hc
      nlinarith [mul_neg_of_neg_of_pos hh (sub_pos.mpr (Real.exp_lt_one_iff.mpr ha))]
    · have ha : 0 < ascend (n+1) h := mul_pos hh hc
      nlinarith [mul_pos hh (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha))]
  induction K, hk using Nat.le_induction with
  | base =>
    have hx := aux 0
    have he : ascend 1 h = h := by simp [ascend, coeff]
    rw [ascend_step 1, he]
    rw [he] at hx
    norm_num
    linarith
  | succ n h2 ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [ascend_step, Nat.cast_succ, add_mul, one_mul]
    exact add_lt_add ih (by rw [hm]; exact aux m)

/-! ## Pathwise exploration in a softmax row -/

abbrev Stream := ℕ → ℝ

def pref (d : Stream) (n : ℕ) := ∑ j ∈ range n, d j

lemma pref_step (d : Stream) (n : ℕ) : pref d (n+1) = pref d n + d n := sum_range_succ d n

lemma pref_nn {d : Stream} (hd : ∀ n, 0 ≤ d n) (n : ℕ) : 0 ≤ pref d n :=
  sum_nonneg fun j _ => hd j

lemma pref_mono {d : Stream} (hd : ∀ n, 0 ≤ d n) : Monotone (pref d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pref_step]
  exact le_add_of_nonneg_right (hd n)

/-- Actual logits, drift-only logits, and the state step divided by the
normalizer. The time index can start after a finite initial prefix. -/
structure Row (I : Type) [Fintype I] where
  theta : ℕ → I → ℝ
  y : ℕ → I → ℝ
  u : Stream
  un : ∀ n, 0 ≤ u n
  B : ℝ
  big : 1 ≤ B
  shift : ∀ n i, |theta n i - y n i| ≤ B
  start : ∀ i, Real.exp (-y 0 i) ≤ B
  total : ∀ n, (∑ i, y n i) ≤ B
  small : ∀ n i, |y (n+1) i - y n i| ≤ 1/2
  drift : ∀ n i, |y (n+1) i - y n i| ≤ B*(Real.exp (theta n i)*u n)

variable {I : Type} [Fintype I]

def count (R : Row I) (i : I) (n : ℕ) := Real.exp (R.theta n i)*R.u n

def step (R : Row I) (n : ℕ) := (∑ i, Real.exp (R.theta n i))*R.u n

def diameter (R : Row I) := R.B + 2*R.B*Real.exp R.B

lemma bp (R : Row I) : 0 < R.B := lt_of_lt_of_le zero_lt_one R.big

lemma dp (R : Row I) : 0 < diameter R :=
  add_pos (bp R) (mul_pos (mul_pos (by norm_num) (bp R)) (Real.exp_pos _))

lemma count_nn (R : Row I) (i : I) (n : ℕ) : 0 ≤ count R i n :=
  mul_nonneg (Real.exp_pos _).le (R.un n)

def normalized_clock_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (R : Row J) (i : J) (n : ℕ),
    count R i n = step R n * (Real.exp (R.theta n i)/(∑ j, Real.exp (R.theta n j)))

theorem normalized_clock : normalized_clock_stmt := by
  intro J _ R i n
  have hs : 0 < ∑ j, Real.exp (R.theta n j) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨i, mem_univ i⟩
  unfold step count
  field_simp

lemma shift_upper (R : Row I) (n : ℕ) (i : I) :
    Real.exp (-R.y n i) * count R i n ≤ Real.exp R.B * R.u n := by
  rw [count, ← mul_assoc, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (abs_le.mp (R.shift n i)).2) (R.un n)

lemma shift_lower (R : Row I) (n : ℕ) (i : I) :
    R.u n ≤ Real.exp R.B * Real.exp (-R.y n i) * count R i n := by
  rw [count, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact le_mul_of_one_le_left (R.un n) (Real.one_le_exp (by
    linarith [(abs_le.mp (R.shift n i)).1]))

lemma exp_half (z : ℝ) (hz : z ≤ 1/2) : Real.exp z - 1 ≤ 2*|z| := by
  rcases le_total z 0 with ha|ha
  · linarith [Real.exp_le_one_iff.mpr ha, abs_nonneg z]
  · have he := Real.exp_bound_div_one_sub_of_interval ha (by linarith)
    have h0 : 0 < 1-z := by linarith
    rw [abs_of_nonneg ha]
    have hu : 1/(1-z) ≤ 1+2*z := (div_le_iff₀ h0).mpr (by nlinarith)
    linarith

def inverse_bound_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (R : Row J) (i : J) (n : ℕ),
    Real.exp (-R.y n i) ≤ diameter R * (1 + pref R.u n)

theorem inverse_bound : inverse_bound_stmt := by
  intro J _ R i n
  induction n with
  | zero =>
    have hb := bp R
    have hh := R.start i
    simp only [pref, range_zero, sum_empty, add_zero, mul_one, diameter]
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    let z := R.y n i - R.y (n+1) i
    have hz : |z| ≤ 1/2 := by rw [abs_sub_comm]; exact R.small n i
    have hf : |z| ≤ R.B * count R i n := by rw [abs_sub_comm]; exact R.drift n i
    have hb := bp R
    have ha := exp_half z ((le_abs_self z).trans hz)
    have he : Real.exp (-R.y (n+1) i) =
        Real.exp (-R.y n i) + Real.exp (-R.y n i) * (Real.exp z - 1) := by
      rw [mul_sub, ← Real.exp_add, show -R.y n i + z = -R.y (n+1) i by unfold z; ring]
      ring
    rw [pref_step, he, ← add_assoc, mul_add (diameter R)]
    apply add_le_add ih
    calc
      _ ≤ Real.exp (-R.y n i) * (2*(R.B*count R i n)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 2*R.B*(Real.exp (-R.y n i)*count R i n) := by ring
      _ ≤ 2*R.B*(Real.exp R.B*R.u n) :=
        mul_le_mul_of_nonneg_left (shift_upper R n i) (by positivity)
      _ ≤ diameter R * R.u n := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) (R.un n)

lemma log_incr {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) :
    Real.log (x+z) - Real.log x ≤ z/x := by
  rw [← Real.log_div (by positivity) hx.ne']
  have hu := Real.log_le_sub_one_of_pos (show 0 < (x+z)/x by positivity)
  have he : (x+z)/x-1 = z/x := by field_simp; ring
  rwa [he] at hu

def action_log_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (R : Row J) (i : J) (n : ℕ),
    Real.log (1+pref R.u n) ≤ Real.exp R.B * diameter R * pref (count R i) n

theorem action_log : action_log_stmt := by
  intro J _ R i n
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have hr := dp R
    have hu := pref_nn R.un n
    have hx : 0 < 1 + pref R.u n := by positivity
    have h1 := log_incr hx (R.un n)
    have h2 : R.u n/(1+pref R.u n) ≤
        Real.exp R.B * diameter R * count R i n := by
      apply (div_le_iff₀ hx).mpr
      refine (shift_lower R n i).trans ?_
      have hw := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inverse_bound R i n) (Real.exp_pos R.B).le)
        (count_nn R i n)
      linarith
    rw [pref_step, pref_step, ← add_assoc, mul_add]
    linarith

def crowd (R : Row I) : ℝ :=
  (Fintype.card I : ℝ)*Real.exp (2*R.B+(Fintype.card I : ℝ)*Real.log (diameter R))

lemma crowd_nn (R : Row I) : 0 ≤ crowd R := by unfold crowd; positivity

lemma logit_max (R : Row I) (i : I) (n : ℕ) :
    R.theta n i ≤ 2*R.B + (Fintype.card I : ℝ)*
      (Real.log (diameter R)+Real.log (1+pref R.u n)) := by
  classical
  let b := Real.log (diameter R)+Real.log (1+pref R.u n)
  have hu := pref_nn R.un n
  have hb : 0 ≤ b := by
    have h0 := bp R
    have hd : 1 ≤ diameter R := R.big.trans (le_add_of_nonneg_right (by positivity))
    exact add_nonneg (Real.log_nonneg hd) (Real.log_nonneg (by linarith))
  have hd := dp R
  have hh (j : I) : -R.y n j ≤ b := by
    unfold b
    rw [← Real.log_mul hd.ne' (by positivity)]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (inverse_bound R j n)
  have hs : ∑ j ∈ univ.erase i, -R.y n j ≤ (Fintype.card I : ℝ)*b := by
    have h := (univ.erase i).sum_le_card_nsmul (fun j => -R.y n j) b (fun j _ => hh j)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show (univ.erase i).card ≤ Fintype.card I by simp)) hb)
  rw [sum_neg_distrib] at hs
  have he := add_sum_erase univ (R.y n) (mem_univ i)
  change R.theta n i ≤ 2*R.B+(Fintype.card I : ℝ)*b
  linarith [(abs_le.mp (R.shift n i)).2, R.total n]

def state_log_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (R : Row J) (n : ℕ),
    Real.log (1+pref (step R) n) ≤ Real.log (1+crowd R) +
      ((Fintype.card J : ℝ)+1)*Real.log (1+pref R.u n)

theorem state_log : state_log_stmt := by
  intro J _ R n
  let m : ℝ := Fintype.card J
  let d := Real.log (1+pref R.u n)
  have hu := pref_nn R.un n
  have hd : 0 ≤ d := Real.log_nonneg (by linarith)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hbig : 1 ≤ Real.exp ((m+1)*d) := Real.one_le_exp (by positivity)
  have hq (k : ℕ) (hk : k ∈ range n) :
      step R k ≤ crowd R * Real.exp (m*d) * R.u k := by
    apply mul_le_mul_of_nonneg_right _ (R.un k)
    let a := 2*R.B+m*Real.log (diameter R)
    have hv : Real.log (1+pref R.u k) ≤ d :=
      Real.log_le_log (by linarith [pref_nn R.un k]) (add_le_add_left
        (pref_mono R.un (mem_range.mp hk).le) _)
    have h (i : J) : Real.exp (R.theta k i) ≤ Real.exp (a+m*d) := by
      apply Real.exp_le_exp.mpr
      have hh := logit_max R i k
      unfold a m at *
      linarith [mul_le_mul_of_nonneg_left hv hm]
    have hs := univ.sum_le_card_nsmul (fun i => Real.exp (R.theta k i))
      (Real.exp (a+m*d)) (fun i _ => h i)
    rw [nsmul_eq_mul, card_univ, Real.exp_add, ← mul_assoc] at hs
    exact hs
  have htotal : pref (step R) n ≤ crowd R * Real.exp (m*d) * pref R.u n := by
    unfold pref
    rw [mul_sum]
    exact sum_le_sum hq
  have hst : 0 ≤ pref (step R) n := pref_nn (d := step R)
    (fun k => mul_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (R.un k)) n
  have hc := crowd_nn R
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [Real.exp_add, Real.exp_log (by positivity)]
  change 1 + pref (step R) n ≤ (1+crowd R) * Real.exp ((m+1)*d)
  rw [add_mul 1, one_mul]
  apply add_le_add hbig
  rw [add_mul m, one_mul, Real.exp_add, ← mul_assoc]
  have he : Real.exp d = 1+pref R.u n := Real.exp_log (by positivity)
  rw [he]
  exact htotal.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

def exploration_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (R : Row J) (i : J),
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ n, Real.log (1+pref (step R) n) ≤ A+C*pref (count R i) n

theorem exploration : exploration_stmt := by
  intro J _ R i
  have h := dp R
  refine ⟨Real.log (1+crowd R), ((Fintype.card J : ℝ)+1) *
    (Real.exp R.B*diameter R), Real.log_nonneg (by linarith [crowd_nn R]), by positivity, ?_⟩
  intro n
  rw [mul_assoc ((_ : ℝ)+1)]
  exact (state_log R n).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (action_log R i n) (by positivity)) _)

lemma log_forces {a v : Stream} {c d : ℝ}
    (hd : 0 < d) (ha : Tendsto a atTop atTop)
    (h : ∀ n, Real.log (1+a n) ≤ c+d*v n) :
    Tendsto v atTop atTop := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 ha)
  rw [tendsto_atTop]
  intro b
  filter_upwards [ht.eventually_ge_atTop (c+d*b)] with n hn
  change c+d*b ≤ Real.log (1+a n) at hn
  exact (mul_le_mul_iff_right₀ hd).mp (by linarith [h n])

def all_actions_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (R : Row J), Tendsto (pref (step R)) atTop atTop →
    Tendsto (pref R.u) atTop atTop ∧ ∀ i : J, Tendsto (pref (count R i)) atTop atTop

theorem all_actions : all_actions_stmt := by
  intro J _ R hh
  constructor
  · apply log_forces (v := pref R.u) (c := Real.log (1+crowd R))
      (d := (Fintype.card J : ℝ)+1) (by positivity) hh
    intro n
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+pref R.u n by
      linarith [pref_nn R.un n])
    exact (state_log R n).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _)
  · intro i
    obtain ⟨a,b,_,hb,h⟩ := exploration R i
    exact log_forces hb hh h

/-- A genuinely superior action cannot retain a positive gap forever. -/
def persistent_gain_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (R : Row J) (i : J) (c : ℝ), 0 < c →
    Tendsto (pref (step R)) atTop atTop →
    ¬ (∀ᶠ n in atTop, c * count R i n ≤ R.y (n+1) i - R.y n i)

theorem persistent_gain : persistent_gain_stmt := by
  intro J _ R i c hc ht ha
  obtain ⟨N, hn⟩ := eventually_atTop.mp ha
  let w n := Real.exp (-R.y n i)
  let D := Real.exp R.B * Real.exp (1/2)
  have hd : 0 < D := by unfold D; positivity
  have hstep (n : ℕ) (h : N ≤ n) : c*R.u n ≤ D*(w n - w (n+1)) := by
    let z := R.y (n+1) i - R.y n i
    have hz : z ≤ 1/2 := (le_abs_self z).trans (R.small n i)
    have hw : w n = Real.exp z * w (n+1) := by
      unfold w
      rw [← Real.exp_add]
      congr 1
      unfold z
      ring
    have h1 : w n ≤ Real.exp (1/2) * w (n+1) := by
      rw [hw]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le
    have h2 : c*count R i n * w (n+1) ≤ w n - w (n+1) := by
      rw [hw]
      have h3 : c*count R i n + 1 ≤ Real.exp z :=
        (add_le_add_right (hn n h) 1).trans (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ w (n+1) from (Real.exp_pos _).le)]
    calc
      _ ≤ c * (Real.exp R.B * w n * count R i n) :=
        mul_le_mul_of_nonneg_left (shift_lower R n i) hc.le
      _ ≤ c * (Real.exp R.B * (Real.exp (1/2)*w (n+1)) * count R i n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (count_nn R i n)) hc.le
      _ = D*(c*count R i n*w (n+1)) := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hd.le
  let A := c*pref R.u N + D*w N
  have hu (n : ℕ) (h : N ≤ n) : c*pref R.u n + D*w n ≤ A := by
    induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => rw [pref_step]; linarith [hstep n h]
  have hv := ((all_actions R ht).1.const_mul_atTop hc).eventually_gt_atTop A
  obtain ⟨n, h1, h2⟩ := (hv.and (eventually_ge_atTop N)).exists
  exact h1.not_ge ((le_add_of_nonneg_right (mul_nonneg hd.le
    (show 0 ≤ w n from (Real.exp_pos _).le))).trans (hu n h2))

/-- A deterministic convergence lemma for the scalar value process.
The telescoping error need only have a limit. -/
def no_recrossing_stmt : Prop :=
  ∀ (v e : Stream) (d C : ℝ) (q : Finset ℝ), q.Nonempty →
    (∀ n, |v n| ≤ C) → Tendsto e atTop (𝓝 d) →
    Tendsto (fun n => v (n+1) - v n) atTop (𝓝 0) →
    (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      (∀ y ∈ q, r ≤ |v n-y|) → v n-e n ≤ v (n+1)-e (n+1)) →
    ∃ z, Tendsto v atTop (𝓝 z)

theorem no_recrossing : no_recrossing_stmt := by
  intro v e d C q hq hb he hv hg
  have hu : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (hb n)).2)
  have hl : IsBoundedUnder (· ≥ ·) atTop v :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (abs_le.mp (hb n)).1)
  let a := liminf v atTop
  let b := limsup v atTop
  have hab : a ≤ b := liminf_le_limsup hu hl
  rcases eq_or_lt_of_le hab with h | h
  · exact ⟨b, tendsto_of_liminf_eq_limsup h rfl hu hl⟩
  obtain ⟨x, ⟨ha, hb'⟩, hx⟩ := (Set.Ioo_infinite h).exists_notMem_finset q
  obtain ⟨z, hz, hz'⟩ := q.exists_min_image (fun t => |x-t|) hq
  have hz0 : 0 < |x-z| := abs_pos.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction))
  let r := min (x-a) (min (b-x) |x-z|) / 4
  have hr : 0 < r := div_pos (lt_min (sub_pos.mpr ha)
    (lt_min (sub_pos.mpr hb') hz0)) (by norm_num)
  have hs : 4*r ≤ x-a ∧ 4*r ≤ b-x ∧ 4*r ≤ |x-z| := by
    have h1 : 4*r ≤ min (x-a) (min (b-x) |x-z|) := by unfold r; linarith
    simpa only [le_min_iff] using h1
  have hw := (Metric.tendsto_nhds.mp he r hr).and
    ((Metric.tendsto_nhds.mp hv r hr).and (hg r hr))
  simp only [Real.dist_eq, sub_zero] at hw
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw
  have hu' : ∃ᶠ n in atTop, x+r < v n :=
    frequently_lt_of_lt_limsup hl.isCoboundedUnder_le (by change x+r < b; linarith)
  obtain ⟨m, hm, hmn⟩ := (hu'.and_eventually (eventually_ge_atTop N)).exists
  have hkeep (n : ℕ) (hn : m ≤ n) : x ≤ v n-e n+d := by
    induction n, hn using Nat.le_induction with
    | base => linarith [(abs_lt.mp (hN m hmn).1).2]
    | succ n hn ih =>
      obtain ⟨h1, h2, h3⟩ := hN n (hmn.trans hn)
      by_cases hh : x+2*r ≤ v n
      · linarith [(abs_lt.mp h2).1,
          (abs_lt.mp (hN (n+1) (by omega)).1).2]
      · have hgap (t : ℝ) (hy : t ∈ q) : r ≤ |v n-t| := by
          by_contra! hh'
          have hmin := (hs.2.2.trans (hz' t hy))
          have ha' := abs_lt.mp h1
          have hb'' := abs_lt.mp hh'
          exact hmin.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
        linarith [h3 hgap]
  have hl' : ∃ᶠ n in atTop, v n < x-r :=
    frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge (by change a < x-r; linarith)
  obtain ⟨k, hk, hkm⟩ := (hl'.and_eventually (eventually_ge_atTop m)).exists
  linarith [hkeep k hkm, (abs_lt.mp (hN k (hmn.trans hkm)).1).1]

/-! ## Row selection from the two stochastic-approximation expansions -/

def policy (R : Row I) (n : ℕ) (i : I) :=
  Real.exp (R.theta n i)/(∑ j, Real.exp (R.theta n j))

def value (R : Row I) (q : I → ℝ) (n : ℕ) :=
  ∑ i, policy R n i * q i

def energy (R : Row I) (q : I → ℝ) (n : ℕ) :=
  ∑ i, (policy R n i * (q i-value R q n))^2

lemma pol_nonnegative (R : Row I) (n : ℕ) (i : I) : 0 ≤ policy R n i := by
  unfold policy
  exact div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma pol_sum [Nonempty I] (R : Row I) (n : ℕ) : ∑ i, policy R n i = 1 := by
  have hn : 0 < ∑ i, Real.exp (R.theta n i) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  unfold policy
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hn.ne']

lemma term_gap [Nonempty I] (R : Row I) (q : I → ℝ) (n : ℕ)
    (a : ℝ) (ha : ∀ i, q i ≤ a) (i : I) :
    policy R n i * (a-q i) ≤ a-value R q n := by
  have hs := single_le_sum (s := univ) (f := fun j => policy R n j * (a-q j))
    (fun j _ => mul_nonneg (pol_nonnegative R n j) (sub_nonneg.mpr (ha j))) (mem_univ i)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, pol_sum R, one_mul] at hs
  simpa only [value, mul_sub] using hs

def policy_energy_stmt : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (R : Row J) (q : J → ℝ) (r : ℝ) (n : ℕ),
    0 < r → (∀ i, r ≤ |value R q n-q i|) →
    (r/(Fintype.card J : ℝ))^2 ≤ energy R q n

theorem policy_energy : policy_energy_stmt := by
  intro J _ _ R q r n hr h
  have hp : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hx : ∃ i, 1/(Fintype.card J : ℝ) ≤ policy R n i := by
    by_contra! he
    have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => he i)
    rw [pol_sum, sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hp.ne'] at hh
    exact lt_irrefl _ hh
  obtain ⟨i, hi⟩ := hx
  have ht : r/(Fintype.card J : ℝ) ≤ |policy R n i*(q i-value R q n)| := by
    rw [abs_mul, abs_of_nonneg (pol_nonnegative R n i), abs_sub_comm]
    convert mul_le_mul hi (h i) hr.le (pol_nonnegative R n i) using 1
    ring
  have hh : (r/(Fintype.card J : ℝ))^2 ≤ (policy R n i*(q i-value R q n))^2 := by
    rw [← sq_abs (policy R n i*(q i-value R q n))]
    exact pow_le_pow_left₀ (by positivity) ht 2
  exact hh.trans (single_le_sum (s := univ)
    (f := fun i => (policy R n i*(q i-value R q n))^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

/-- Remainders can tend to zero arbitrarily slowly. The martingale
argument supplies these data. -/
structure Expansion (R : Row I) (q : I → ℝ) where
  c : ℝ
  cp : 0 < c
  err : Stream
  e0 : Tendsto err atTop (𝓝 0)
  noise : Stream
  lim : ℝ
  tail : Tendsto noise atTop (𝓝 lim)
  small : Tendsto (fun n => value R q (n+1)-value R q n) atTop (𝓝 0)
  actor : ∀ n i, c * count R i n * (q i-value R q n-err n) ≤ R.y (n+1) i-R.y n i
  gain : ∀ n, c * step R n * (energy R q n - err n) ≤
    (value R q (n+1)-noise (n+1))-(value R q n-noise n)

lemma value_has_limit [Nonempty I] (R : Row I) (q : I → ℝ) (E : Expansion R q) :
    ∃ z, Tendsto (value R q) atTop (𝓝 z) := by
  classical
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i => |q i|) univ_nonempty
  apply no_recrossing (value R q) E.noise E.lim |q j| (univ.image q)
    (univ_nonempty.image q) _ E.tail E.small
  · intro r hr
    have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have h1 : 0 < (r/(Fintype.card I : ℝ))^2 := by positivity
    filter_upwards [E.e0.eventually (gt_mem_nhds h1)] with n hn
    intro hg
    have ha := policy_energy R q r n hr (fun i => hg (q i) (mem_image_of_mem _ (mem_univ i)))
    have hb : 0 ≤ step R n := mul_nonneg
      (sum_nonneg (fun i _ => (Real.exp_pos _).le)) (R.un n)
    exact sub_nonneg.mp ((mul_nonneg (mul_nonneg E.cp.le hb)
      (sub_nonneg.mpr (le_trans (le_of_lt hn) ha))).trans (E.gain n))
  · intro n
    have h := abs_sum_le_sum_abs (s := univ) (f := fun i => policy R n i * q i)
    apply h.trans
    calc
      _ ≤ ∑ i, policy R n i * |q j| := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (pol_nonnegative R n i)]
        exact mul_le_mul_of_nonneg_left (hj i hi) (pol_nonnegative R n i)
      _ = _ := by rw [← sum_mul, pol_sum, one_mul]

def optimal_row_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (R : Row J) (q : J → ℝ), Expansion R q →
    Tendsto (pref (step R)) atTop atTop →
    ∀ i : J, (∀ j, q j ≤ q i) →
      Tendsto (value R q) atTop (𝓝 (q i)) ∧
      ∀ j, q j < q i → Tendsto (fun n => policy R n j) atTop (𝓝 0)

theorem optimal_row : optimal_row_stmt := by
  intro J _ R q E ht i hi
  letI : Nonempty J := ⟨i⟩
  obtain ⟨z, hz⟩ := value_has_limit R q E
  have hu : z ≤ q i := le_of_tendsto hz (Eventually.of_forall (fun n => by
    have hh := term_gap R q n (q i) hi i
    simpa using hh))
  have he : z = q i := by
    apply le_antisymm hu
    by_contra! h
    let d := (q i-z)/2
    have hd : 0 < d := by unfold d; linarith
    apply persistent_gain R i (E.c*d) (mul_pos E.cp hd) ht
    have ha : z+0 < q i-d := by unfold d; linarith
    filter_upwards [(hz.add E.e0).eventually (gt_mem_nhds ha)] with n hn
    change value R q n + E.err n < q i - d at hn
    have hle := mul_le_mul_of_nonneg_left
      (show d ≤ q i-value R q n-E.err n by linarith)
      (mul_nonneg E.cp.le (count_nn R i n))
    linarith [E.actor n i]
  rw [he] at hz
  refine ⟨hz, ?_⟩
  intro j hj
  have hh : Tendsto (fun n => (q i-value R q n)/(q i-q j)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := q i)).sub hz).div_const (q i-q j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => pol_nonnegative R n j)
    (fun n => (le_div_iff₀ (sub_pos.mpr hj)).mpr (term_gap R q n (q i) hi j))

/-! ## Down the chain and onto the critic clock -/

def weighted (r t : Stream) (n : ℕ) :=
  ∑ j ∈ range n, r j * (t (j+1)-t j)

def logIter : ℕ → Stream → Stream
  | 0, a => a
  | n+1, a => fun j => Real.log (1+logIter n a j)

/-- A reachability edge supplies at least a constant fraction of the
selected action's cumulative time to the next state. -/
inductive Reach (A : Stream) : ℕ → Stream → Prop where
  | start (T : Stream) (p : ℝ) (hp : 0 < p)
      (hn : ∀ n, 0 ≤ T n) (ht : ∀ n, p*A n ≤ T n) : Reach A 0 T
  | next {J : Type} [Fintype J] (R : Row J) (i : J) (p : ℝ)
      (T : Stream) (k : ℕ) (hp : 0 < p)
      (prior : Reach A k (pref (step R)))
      (ht : ∀ n, p*pref (count R i) n ≤ T n) : Reach A (k+1) T

lemma iter_nn {A : Stream} (ha : ∀ n, 0 ≤ A n) (k n : ℕ) : 0 ≤ logIter k A n := by
  induction k with
  | zero => exact ha n
  | succ k ih =>
    rw [logIter]
    exact Real.log_nonneg (by linarith)

def path_clock_stmt : Prop :=
  ∀ A T : Stream, (∀ n, 0 ≤ A n) → ∀ k : ℕ, Reach A k T →
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ n, logIter k A n ≤ B+C*T n

theorem path_clock : path_clock_stmt := by
  intro A T ha k reach
  induction reach with
  | start t p hp _ ht =>
    refine ⟨0, 1/p, le_rfl, by positivity, ?_⟩
    intro n
    rw [logIter, zero_add, one_div, inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
    exact ht n
  | next R i p T k hp _ ht ih =>
    obtain ⟨B,C,hb,hc,h⟩ := ih
    obtain ⟨a,b,ha',hb',he⟩ := exploration R i
    refine ⟨Real.log (1+B+C)+a, b/p, add_nonneg (Real.log_nonneg (by linarith))
      ha', by positivity, ?_⟩
    intro n
    have hs : 0 ≤ pref (step R) n := pref_nn
      (d := step R) (fun j => mul_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (R.un j)) n
    have hu : b*pref (count R i) n ≤ b/p*T n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left (ht n) hb'.le]
    rw [logIter]
    calc
      _ ≤ Real.log ((1+B+C)*(1+pref (step R) n)) :=
        Real.log_le_log (by linarith [iter_nn ha k n]) (by nlinarith [h n])
      _ = Real.log (1+B+C) + Real.log (1+pref (step R) n) :=
        Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := by linarith [he n]

def abel_floor_stmt : Prop :=
  ∀ r v : Stream, Antitone r → (∀ n, 0 ≤ r n) → (∀ n, 0 ≤ v n) →
    ∀ n, r n * v n ≤ weighted r v n + r 0 * v 0

theorem abel_floor : abel_floor_stmt := by
  intro r v hr _ hv n
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (hr (Nat.le_succ n)) (hv (n+1))
    unfold weighted at *
    rw [sum_range_succ]
    linarith

def critic_clock_stmt : Prop :=
  ∀ (r A T : Stream) (k : ℕ), Antitone r → (∀ n, 0 ≤ r n) →
    (∀ n, 0 ≤ A n) → Reach A k T →
    Tendsto (weighted r (logIter k A)) atTop atTop →
    Tendsto (weighted r T) atTop atTop

theorem critic_clock : critic_clock_stmt := by
  intro r A T k hr hp ha h ht
  obtain ⟨B,C,_,hc,hf⟩ := path_clock A T ha k h
  let v : Stream := fun n => B+C*T n-logIter k A n
  have hv (n : ℕ) : 0 ≤ v n := sub_nonneg.mpr (hf n)
  have hi (n : ℕ) : weighted r v n = C*weighted r T n - weighted r (logIter k A) n := by
    unfold weighted v
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [tendsto_atTop]
  intro b
  filter_upwards [ht.eventually_ge_atTop (C*b+r 0*v 0)] with n hn
  have ha' := abel_floor r v hr hp hv n
  rw [hi] at ha'
  exact (mul_le_mul_iff_right₀ hc).mp (by
    linarith [mul_nonneg (hp n) (hv n)])

def moment_transfer_stmt : Prop :=
  ∀ r u v : Stream, Antitone r → (∀ n, 0 ≤ r n) →
    ∀ B C : ℝ, (∀ n, v n ≤ B+C*u n) →
    ∀ n, weighted r v n ≤ C*weighted r u n + r 0*(B+C*u 0-v 0)

theorem moment_transfer : moment_transfer_stmt := by
  intro r u v hr hp B C h n
  let f : Stream := fun j => B+C*u j-v j
  have h0 (j) : 0 ≤ f j := sub_nonneg.mpr (h j)
  have hab := abel_floor r f hr hp h0 n
  have hw : weighted r f n = C*weighted r u n - weighted r v n := by
    unfold weighted f
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro
    intro
    ring
  rw [hw] at hab
  change _ ≤ _ + r 0*f 0
  linarith [mul_nonneg (hp n) (h0 n)]

lemma averaging {x target b : Stream} {v : ℝ} (ht : Tendsto target atTop (𝓝 v))
    (hb : ∀ n, 0 ≤ b n ∧ b n ≤ 1)
    (hdiv : Tendsto (pref b) atTop atTop)
    (ha : ∀ n, x (n+1) = (1-b n)*x n + b n*target n) :
    Tendsto x atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  have hstep (n : ℕ) (hn : N ≤ n) :
      |x (n+1)-v| ≤ (1-b n)*|x n-v|+b n*(ε/2) := by
    have he : |target n-v| < ε/2 := by simpa [Real.dist_eq] using hN n hn
    have hc : 0 ≤ 1-b n := sub_nonneg.mpr (hb n).2
    rw [ha, show (1-b n)*x n+b n*target n-v =
      (1-b n)*(x n-v)+b n*(target n-v) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (hb n).1]
    exact add_le_add_left (mul_le_mul_of_nonneg_left he.le (hb n).1) _
  have hex : ∃ n, N ≤ n ∧ |x n-v| < ε := by
    by_contra! h
    have hsum (n) (hn : N ≤ n) :
        |x n-v|+ε/2*pref b n ≤ |x N-v|+ε/2*pref b N := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        rw [pref_step]
        linarith [hstep n hn, mul_le_mul_of_nonneg_left (h n hn) (hb n).1]
    have ht' := hdiv.const_mul_atTop (by positivity : 0 < ε/2)
    obtain ⟨n, h1, h2⟩ := ((ht'.eventually_gt_atTop
      (|x N-v|+ε/2*pref b N)).and (eventually_ge_atTop N)).exists
    linarith [hsum n h2, abs_nonneg (x n-v)]
  obtain ⟨m,hm,hlt⟩ := hex
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Real.dist_eq]
  induction n, hn using Nat.le_induction with
  | base => exact hlt
  | succ n hn ih =>
    have hz : 0 ≤ 1-b n := sub_nonneg.mpr (hb n).2
    have hu := mul_le_mul_of_nonneg_left (le_max_left |x n-v| (ε/2)) hz
    have hv := mul_le_mul_of_nonneg_left (le_max_right |x n-v| (ε/2)) (hb n).1
    have hl : max |x n-v| (ε/2) < ε := max_lt ih (by linarith)
    linarith [hstep n (hm.trans hn)]

def critic_tracking_stmt : Prop :=
  ∀ (w t b M : Stream) (v z : ℝ), Tendsto t atTop (𝓝 v) →
    Tendsto M atTop (𝓝 z) → (∀ n, 0 ≤ b n ∧ b n ≤ 1) →
    Tendsto (pref b) atTop atTop →
    (∀ n, w (n+1) = (1-b n)*w n + b n*t n + (M (n+1)-M n)) →
    Tendsto w atTop (𝓝 v)

theorem critic_tracking : critic_tracking_stmt := by
  intro w t b M v z ht hm hb hd h
  have hx : Tendsto (fun n => w n+(z-M n)) atTop (𝓝 v) := by
    apply averaging (target := fun n => t n+(z-M n)) _ hb hd
    · intro n
      rw [h]
      ring
    · simpa using ht.add ((tendsto_const_nhds (x := z)).sub hm)
  have hu := hx.sub ((tendsto_const_nhds (x := z)).sub hm)
  simpa using hu

def path_tracking_stmt : Prop :=
  ∀ (A T r w t M : Stream) (k : ℕ) (v z : ℝ),
    Antitone r → (∀ n, 0 ≤ r n) → (∀ n, 0 ≤ A n) → Reach A k T →
    Tendsto (weighted r (logIter k A)) atTop atTop →
    Tendsto t atTop (𝓝 v) → Tendsto M atTop (𝓝 z) →
    let b := fun n => r n*(T (n+1)-T n)
    (∀ n, 0 ≤ b n ∧ b n ≤ 1) →
    (∀ n, w (n+1) = (1-b n)*w n + b n*t n + (M (n+1)-M n)) →
      Tendsto w atTop (𝓝 v)

theorem path_tracking : path_tracking_stmt := by
  intro A T r w t M k v z hr hp ha hreach hd ht hm b hb hw
  exact critic_tracking w t b M v z ht hm hb (critic_clock r A T k hr hp ha hreach hd) hw

/-! ## A rare chain when the critic is too slow -/

def logistic (z : ℝ) := Real.exp z/(1+Real.exp z)

structure ChainRow where
  x : Stream
  y : Stream
  a : Stream
  c : ℝ
  cp : 0 < c
  start : y 0 = 0
  steps : ∀ n, 0 ≤ a n ∧ a n ≤ 1
  perturb : ∀ n, |x n-y n| ≤ 1
  drift : ∀ n, c*a n*logistic (x n)*(1-logistic (x n)) ≤ y n-y (n+1)

def sparse (R : ChainRow) := R.c / (Real.exp 1 * (1+Real.exp 1)^2)

lemma sparse_pos (R : ChainRow) : 0 < sparse R :=
  div_pos R.cp (by positivity)

lemma prob_range (x : ℝ) : 0 ≤ logistic x ∧ logistic x ≤ 1 :=
  ⟨by unfold logistic; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

lemma chain_nonpos (R : ChainRow) (n : ℕ) : R.y n ≤ 0 := by
  induction n with
  | zero => exact R.start.le
  | succ n ih =>
    have h := R.drift n
    have hn := mul_nonneg (mul_nonneg (mul_nonneg R.cp.le (R.steps n).1)
      (prob_range (R.x n)).1) (sub_nonneg.mpr (prob_range (R.x n)).2)
    linarith

lemma binary_cancellation (x y : ℝ) (hy : y ≤ 0) (h : |x-y| ≤ 1) :
    1/(Real.exp 1*(1+Real.exp 1)^2) ≤
      Real.exp (-y)*logistic x*(1-logistic x) := by
  have hx := Real.exp_le_exp.mpr (show x ≤ 1 by linarith [(abs_le.mp h).2])
  have h1 : 1 ≤ Real.exp (x-y)*Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.one_le_exp
    linarith [(abs_le.mp h).1]
  have hz : Real.exp (-y)*logistic x*(1-logistic x) =
      Real.exp (x-y)/(1+Real.exp x)^2 := by
    rw [sub_eq_add_neg x y, Real.exp_add]
    unfold logistic
    field_simp
    ring
  rw [hz, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (1+Real.exp 1)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) h1

def chain_inverse_stmt : Prop :=
  ∀ (R : ChainRow) (n : ℕ),
    1+sparse R*pref R.a n ≤ Real.exp (-R.y n)

theorem chain_inverse : chain_inverse_stmt := by
  intro R n
  induction n with
  | zero => simp [R.start, pref]
  | succ n ih =>
    have hm := binary_cancellation (R.x n) (R.y n) (chain_nonpos R n) (R.perturb n)
    have h1 : sparse R*R.a n ≤ Real.exp (-R.y n)*(R.y n-R.y (n+1)) := by
      calc
        _ = R.c*R.a n*(1/(Real.exp 1*(1+Real.exp 1)^2)) := by unfold sparse; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hm (mul_nonneg R.cp.le (R.steps n).1)).trans (by
          linarith [mul_le_mul_of_nonneg_left (R.drift n) (Real.exp_pos (-R.y n)).le])
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (R.y n-R.y (n+1)))
      (Real.exp_pos (-R.y n)).le
    rw [← Real.exp_add, show -R.y n + (R.y n-R.y (n+1)) = -R.y (n+1) by ring] at h2
    rw [pref_step]
    linarith

def ceilingP (R : ChainRow) := Real.exp 1*(1+1/sparse R)

def rare_bound_stmt : Prop :=
  ∀ (R : ChainRow) (n : ℕ),
    logistic (R.x n) * (1+pref R.a n) ≤ ceilingP R

theorem rare_bound : rare_bound_stmt := by
  intro R n
  have hc := sparse_pos R
  have h1 := chain_inverse R n
  have ha : 0 ≤ pref R.a n := pref_nn (d := R.a) (fun k => (R.steps k).1) n
  have h2 : 1+pref R.a n ≤ Real.exp (-R.y n)*(1+1/sparse R) := by
    have h3 : pref R.a n ≤ Real.exp (-R.y n)/sparse R :=
      (le_div_iff₀ hc).mpr (by linarith)
    rw [mul_add, mul_one, mul_one_div]
    nlinarith
  have h3 : logistic (R.x n) ≤ Real.exp (R.x n) :=
    div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (R.x n)])
  refine (mul_le_mul h3 h2 (by linarith) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (R.perturb n)).2)
    (by positivity)

lemma lower_log_step {x z : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z/x ≤ 2*(Real.log (x+z)-Real.log x) := by
  have hp : 0 < x := by linarith
  have hq : 0 < x+z := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h
  have ha : x/(x+z)-1 = -(z/(x+z)) := by field_simp; ring
  rw [ha] at h
  have hb : z/x ≤ 2 * (z/(x+z)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
    nlinarith
  linarith

def childTime (R : ChainRow) := pref (fun n => R.a n * logistic (R.x n))

def child_ceiling_stmt : Prop :=
  ∀ (R : ChainRow) (n : ℕ),
    childTime R n ≤ 2*ceilingP R * Real.log (1+pref R.a n)

theorem child_ceiling : child_ceiling_stmt := by
  intro R n
  have h0 := sparse_pos R
  have hc : 0 < ceilingP R := by unfold ceilingP; positivity
  unfold childTime
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have ha : 0 ≤ pref R.a n := pref_nn (d := R.a) (fun k => (R.steps k).1) n
    have hb : R.a n * logistic (R.x n) ≤ ceilingP R * (R.a n/(1+pref R.a n)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (rare_bound R n) (R.steps n).1]
    have hh := lower_log_step (show 1 ≤ 1+pref R.a n by linarith) (R.steps n).1 (R.steps n).2
    rw [pref_step, pref_step, ← add_assoc 1]
    linarith [mul_le_mul_of_nonneg_left hh hc.le]

def slow_critic_stmt : Prop :=
  ∀ (R : ChainRow) (r : Stream), Antitone r → (∀ n, 0 ≤ r n) →
    ∀ n, weighted r (childTime R) n ≤
      2*ceilingP R * weighted r (logIter 1 (pref R.a)) n

theorem slow_critic : slow_critic_stmt := by
  intro R r hr hp n
  have h := moment_transfer r (logIter 1 (pref R.a)) (childTime R) hr hp 0
    (2*ceilingP R) (fun j => by rw [zero_add]; exact child_ceiling R j) n
  simpa [logIter, pref, childTime] using h

def root_abandoned_stmt : Prop :=
  ∀ R : ChainRow, Tendsto (pref R.a) atTop atTop →
    Tendsto (fun n => logistic (R.x n)) atTop (𝓝 0)

theorem root_abandoned : root_abandoned_stmt := by
  intro R ht
  rw [Metric.tendsto_nhds]
  intro ε h
  filter_upwards [ht.eventually_gt_atTop (ceilingP R/ε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_range _).1]
  by_contra! hx
  have hh : 0 ≤ pref R.a n := pref_nn (d := R.a) (fun k => (R.steps k).1) n
  linarith [rare_bound R n, (div_lt_iff₀ h).mp hn, mul_le_mul_of_nonneg_right hx hh]

/-- The empirical final-state update weight can differ from its predictable counterpart. -/
def unreached_target_stmt : Prop :=
  ∀ (R : ChainRow) (r b w : Stream) (U F δ : ℝ), Antitone r → (∀ n, 0 ≤ r n) →
    (∀ n, 0 ≤ b n ∧ b n ≤ 1) → w 0 = 0 →
    (∀ n, w (n+1) = w n + b n*(1-w n)) →
    (∀ n, pref b n ≤ weighted r (childTime R) n + F) →
    (∀ n, weighted r (logIter 1 (pref R.a)) n ≤ U) →
    2*ceilingP R*U+F < δ → ∀ n, w n < δ

theorem unreached_target : unreached_target_stmt := by
  intro R r b w U F δ hr hp hb h0 hw hf hu hd n
  have he (k : ℕ) : 0 ≤ w k ∧ w k ≤ pref b k := by
    induction k with
    | zero => simp [pref, h0]
    | succ k ih =>
      rw [hw, pref_step]
      obtain ⟨hl,hh⟩ := hb k
      constructor <;> nlinarith
  have hh := sparse_pos R
  have hx : 0 < 2*ceilingP R := by unfold ceilingP; positivity
  linarith [(he n).2, hf n, slow_critic R r hr hp n, mul_le_mul_of_nonneg_left (hu n) hx.le]

def chain_cost_stmt : Prop :=
  ∀ γ l δ : ℝ, 0 < γ → 0 ≤ l → l < 1 → 0 ≤ δ → δ < 1 →
    ∃ k : ℝ, 0 < k ∧ k < γ ∧
      ∀ t w : ℝ, 0 ≤ t → t ≤ l → w ≤ δ → γ*((1-t)*w+t)-k < 0

theorem chain_cost : chain_cost_stmt := by
  intro γ l δ hg h0 hl hd hu
  have hh : γ*((1-l)*δ+l) < γ := by
    have h1 := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)
    nlinarith [mul_pos hg h1]
  obtain ⟨k, hk, hk'⟩ := exists_between hh
  have hn : 0 ≤ γ*((1-l)*δ+l) :=
    mul_nonneg hg.le (add_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) hd) h0)
  refine ⟨k, hn.trans_lt hk, hk', ?_⟩
  intro t w _ ht hw
  have h1 : (1-t)*w+t ≤ (1-l)*δ+l := by
    nlinarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (ht.trans hl.le)),
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu.le)]
  linarith [mul_le_mul_of_nonneg_left h1 hg.le]

/-! ## Drift estimates for the critical and attractive corners -/

/-- Strong concavity matters when the first-order mean is zero. -/
def log_curvature_stmt : Prop :=
  ∀ z : ℝ, |z| ≤ 1/2 → Real.log (1-z) ≤ -z-z^2/8

theorem log_curvature : log_curvature_stmt := by
  intro z hz
  obtain ⟨ha, hb⟩ := abs_le.mp hz
  have hp : 0 < 1-z := by linarith
  have hx : 0 < Real.sqrt (1-z) := Real.sqrt_pos.mpr hp
  have h1 := Real.sq_sqrt hp.le
  have hh : Real.sqrt (1-z) ≤ 3/2 := by nlinarith
  have he : z^2 ≤ 8*(1-Real.sqrt (1-z))^2 := by
    have hv : z = (1-Real.sqrt (1-z))*(1+Real.sqrt (1-z)) := by nlinarith
    calc
      _ = ((1-Real.sqrt (1-z))*(1+Real.sqrt (1-z)))^2 :=
        congrArg (fun x : ℝ => x^2) hv
      _ ≤ _ := by
        rw [mul_pow, mul_comm (8:ℝ)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h2 : Real.log (1-z) = 2*Real.log (Real.sqrt (1-z)) := by
    simpa [h1] using Real.log_pow (Real.sqrt (1-z)) 2
  linarith [Real.log_le_sub_one_of_pos hx]

def inverse_curvature_stmt : Prop :=
  ∀ z : ℝ, |z| ≤ 1/2 → 1/(1-z) ≤ 1+z+2*z^2

theorem inverse_curvature : inverse_curvature_stmt := by
  intro z hz
  have hu := (abs_le.mp hz).2
  apply (div_le_iff₀ (by linarith : 0 < 1-z)).mpr
  linarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1-2*z by linarith)]

/-- Truncated blocks use displacement divided by distance to the boundary.
Contributions outside the truncation have to be controlled separately. -/
def critical_block_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (p z : J → ℝ) (v : ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, |z i| ≤ 1/2) →
    v ≤ ∑ i, p i * (z i)^2 → -v/16 ≤ ∑ i, p i*z i →
    (∑ i, p i * Real.log (1-z i)) ≤ -v/16

theorem critical_block : critical_block_stmt := by
  intro J _ p z v hp hz hv hd
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (log_curvature _ (hz i)) (hp i))
  have he (i : J) : p i*(-z i-z i^2/8) = -(p i*z i) - (1/8)*(p i*z i^2) := by ring
  simp only [he, sum_sub_distrib, sum_neg_distrib, ← mul_sum] at h
  linarith

def attractive_block_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (p z : J → ℝ) (v : ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, |z i| ≤ 1/2) →
    (∑ i, p i*(z i)^2) ≤ v/4 → (∑ i, p i*z i) ≤ -v →
    (∑ i, p i * (1/(1-z i)-1)) ≤ -v/2

theorem attractive_block : attractive_block_stmt := by
  intro J _ p z v hp hz hv hd
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (inverse_curvature _ (hz i)) 1) (hp i))
  have he (i : J) : p i*((1+z i+2*z i^2)-1) = p i*z i + 2*(p i*z i^2) := by ring
  simp only [he, sum_add_distrib, ← mul_sum] at h
  linarith

/-! ## A stopped process with state-dependent finite support -/

structure Kernel (X : Type) where
  succs : X → Finset X
  prob : X → X → ℝ
  nonneg : ∀ x y, y ∈ succs x → 0 ≤ prob x y
  norm : ∀ x, ∑ y ∈ succs x, prob x y = 1

variable {X : Type}

def avg (P : Kernel X) (f : X → ℝ) (x : X) :=
  ∑ y ∈ P.succs x, P.prob x y * f y

def walk (P : Kernel X) : ℕ → (X → ℝ) → X → ℝ
  | 0, f => f
  | n+1, f => avg P (walk P n f)

lemma avg_mono (P : Kernel X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (x : X) :
    avg P f x ≤ avg P g x :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j) (P.nonneg x j hj)

lemma walk_mono (P : Kernel X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) :
    ∀ x, walk P n f x ≤ walk P n g x := by
  induction n with
  | zero => exact h
  | succ n ih => exact avg_mono P ih

lemma walk_pos (P : Kernel X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (n : ℕ) :
    ∀ x, 0 ≤ walk P n f x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    exact sum_nonneg (s := P.succs x) fun y hy => mul_nonneg (P.nonneg x y hy) (ih y)

lemma walk_avg (P : Kernel X) (f : X → ℝ) (n : ℕ) :
    walk P n (avg P f) = walk P (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih]; rfl

lemma walk_decreasing (P : Kernel X) (f : X → ℝ) (h : ∀ x, avg P f x ≤ f x)
    (n : ℕ) (x : X) : walk P (n+1) f x ≤ walk P n f x := by
  rw [← walk_avg]
  exact walk_mono P h n x

lemma potential_bound (P : Kernel X) (f : X → ℝ) (h : ∀ x, avg P f x ≤ f x)
    (n : ℕ) (x : X) : walk P n f x ≤ f x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (walk_decreasing P f h n x).trans ih

lemma walk_mix (P : Kernel X) (f g : X → ℝ) (c : ℝ) (n : ℕ) (x : X) :
    walk P n (fun y => f y+c*g y) x = walk P n f x+c*walk P n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walk, avg, ih, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro _ _
    ring

/-- For the indicator of an absorbing exit set, this bounds the probability
of exit by every finite observation time. -/
def trap_probability_stmt : Prop :=
  ∀ {S : Type} (P : Kernel S) (exit V : S → ℝ),
    (∀ x, exit x ≤ V x) → (∀ x, avg P V x ≤ V x) →
      ∀ n x, walk P n exit x ≤ V x

theorem trap_probability : trap_probability_stmt := by
  intro S P exit V he hv n x
  exact (walk_mono P he n x).trans (potential_bound P V hv n x)

/-- A finite upper estimate for survival at a nonattracting endpoint.
A is the indicator of survival in the stopped process. For each positive
t the drift controls survival outside the set where t*V is already large. -/
def survival_bound_stmt : Prop :=
  ∀ {S : Type} (P : Kernel S) (A V : S → ℝ) (t c : ℝ), 0 < t → 0 < c →
    (∀ x, 0 ≤ V x) → (∀ x, avg P A x ≤ A x) → (∀ x, avg P V x ≤ V x) →
    (∀ x, avg P V x + c*A x ≤ V x + (c*t)*V x) →
    ∀ (n : ℕ) (x : S), n*c*walk P n A x ≤ V x + n*c*t*V x

theorem survival_bound : survival_bound_stmt := by
  intro S P A V t c ht hc hv ha hh hd n x
  suffices walk P n V x + n*c*walk P n A x ≤ V x + n*c*t*V x by
    linarith [walk_pos P hv n x]
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have h1 := walk_mono P hd n x
    rw [walk_mix, walk_mix, walk_avg] at h1
    have h2 := mul_le_mul_of_nonneg_left (potential_bound P V hh n x)
      (mul_pos hc ht).le
    have h3 := mul_le_mul_of_nonneg_left (walk_decreasing P A ha n x)
      (show 0 ≤ ((n:ℝ)+1)*c by positivity)
    rw [Nat.cast_succ]
    linarith

def critical_exit_stmt : Prop :=
  ∀ {S : Type} (P : Kernel S) (A V : S → ℝ), (∀ x, 0 ≤ A x) →
    (∀ x, 0 ≤ V x) → (∀ x, avg P A x ≤ A x) → (∀ x, avg P V x ≤ V x) →
    (∀ t : ℝ, 0 < t → ∃ c : ℝ, 0 < c ∧
      ∀ x, avg P V x + c*A x ≤ V x + (c*t)*V x) →
    ∀ x, Tendsto (fun n => walk P n A x) atTop (𝓝 0)

theorem critical_exit : critical_exit_stmt := by
  intro S P A V hn hv ha hh hd x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/(2*(V x+1))
  have hp : 0 ≤ V x := hv x
  have ht : 0 < t := by unfold t; positivity
  have he : t*V x < ε/2 := by
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨c,hc,h⟩ := hd t ht
  have hc' : 0 < c*(ε/2) := by positivity
  have hu : Tendsto (fun n : ℕ => (n:ℝ)*(c*(ε/2))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc'
  filter_upwards [hu.eventually_gt_atTop (V x)] with n hh'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (walk_pos P hn n x)]
  by_contra! hbad
  have h1 := survival_bound P A V t c ht hc hv ha hh h n x
  have h2 : 0 ≤ (n:ℝ)*c := by positivity
  linarith [mul_le_mul_of_nonneg_left he.le h2, mul_le_mul_of_nonneg_left hbad h2]

/-! ## The triangular potential -/

def zero_baseline_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (p q : J → ℝ) (b : ℝ) (i : J),
    (∑ j, p j) = 1 →
    p i * (q i-b) - p i * (∑ j, p j * (q j-b)) =
      p i * (q i-∑ j, p j*q j)

theorem zero_baseline : zero_baseline_stmt := by
  intro J _ p q b i h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, h, one_mul]
  ring

/-- Future-state propagation and its size in the old visitation measure.
The g and b entries can be a gradient norm and signed bias projection. -/
structure Field (J : Type) [Fintype J] where
  d : J → ℝ
  W : J → ℝ
  P : J → J → ℝ
  g : J → ℝ
  e : J → ℝ
  b : J → ℝ
  u : J → ℝ
  D : J → ℝ
  r : ℝ
  M : ℝ
  C : ℝ
  L : ℝ
  tau : ℝ
  dn : ∀ i, 0 ≤ d i
  weight : ∀ i, 1 ≤ W i
  prob : ∀ i j, 0 ≤ P i j
  visits : ∀ i j, d i*P i j ≤ d j
  layer : ∀ i j, 0 < P i j → L*W i ≤ W j
  rp : 0 < r
  cp : 0 < C
  lp : 0 < L
  small : r ≤ tau
  big : tau ≤ M
  align : ∀ i, 2*r*W i ≤ D i ∧ D i ≤ 2*M*W i
  bias : ∀ i, b i^2+u i^2 ≤ C * ∑ j, P i j * e j^2

def targetError (F : Field I) := ∑ i, F.W i * F.d i * F.e i^2

def leakage (F : Field I) := ∑ i, F.W i * F.d i * (F.b i^2 + F.u i^2)

def potentialDrift (F : Field I) := ∑ i, F.d i *
  (F.D i * (F.g i^2 + F.g i*F.b i) + 2*F.tau*F.W i * (F.e i^2-F.e i*F.u i))

def tracked (F : Field I) := ∑ i, F.d i*(F.g i^2 + F.e i^2)

lemma wn (F : Field I) (i : I) : 0 ≤ F.W i := zero_le_one.trans (F.weight i)

lemma mn (F : Field I) : 0 ≤ F.M := F.rp.le.trans (F.small.trans F.big)

lemma pair_le (F : Field I) (i j : I) :
    F.L * (F.W i*F.d i) * F.P i j ≤ F.W j * F.d j := by
  rcases eq_or_lt_of_le (F.prob i j) with h|h
  · rw [← h, mul_zero]
    exact mul_nonneg (wn F j) (F.dn j)
  · rw [← mul_assoc, mul_assoc (F.L*F.W i)]
    exact mul_le_mul (F.layer i j h) (F.visits i j)
      (mul_nonneg (F.dn i) h.le) (wn F j)

def future_error_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (F : Field J),
    F.L * leakage F ≤ (Fintype.card J : ℝ) * F.C * targetError F

theorem future_error : future_error_stmt := by
  intro J _ F
  have hs (i : J) :
      F.L * (F.W i * F.d i * (F.b i^2 + F.u i^2)) ≤ F.C * targetError F := by
    rw [← mul_assoc]
    have h := mul_le_mul_of_nonneg_left (F.bias i)
      (mul_nonneg F.lp.le (mul_nonneg (wn F i) (F.dn i)))
    refine h.trans ?_
    rw [mul_left_comm _ F.C]
    apply mul_le_mul_of_nonneg_left _ F.cp.le
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pair_le F i j) (sq_nonneg _)
  unfold leakage
  rw [mul_sum]
  have h := sum_le_sum (s := univ) fun i _ => hs i
  rwa [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc] at h

lemma row_potential (F : Field I) (i : I) :
    F.W i * F.d i * (F.r*(F.g i^2+F.e i^2)-F.M*(F.b i^2+F.u i^2)) ≤
    F.d i * (F.D i * (F.g i^2 + F.g i*F.b i) + 2*F.tau*F.W i * (F.e i^2-F.e i*F.u i)) := by
  rw [mul_comm (F.W i), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (F.dn i)
  have hr := F.rp
  have hw := wn F i
  have hd := F.align i
  have hd' := (show 0 ≤ 2*F.r*F.W i by positivity).trans hd.1
  have ht := F.rp.le.trans F.small
  have h1 := mul_nonneg hd' (sq_nonneg (F.g i+F.b i))
  have h2 := mul_nonneg (mul_nonneg ht hw) (sq_nonneg (F.e i-F.u i))
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hd.1 (sq_nonneg (F.g i)),
    mul_le_mul_of_nonneg_right hd.2 (sq_nonneg (F.b i)),
    mul_le_mul_of_nonneg_right F.small (mul_nonneg hw (sq_nonneg (F.e i))),
    mul_le_mul_of_nonneg_right F.big (mul_nonneg hw (sq_nonneg (F.u i)))]

def triangular_drift_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (F : Field J),
    2*F.M*F.C*(Fintype.card J : ℝ) ≤ F.r*F.L →
    F.r/2 * tracked F ≤ potentialDrift F

theorem triangular_drift : triangular_drift_stmt := by
  intro J _ F h
  have hm := mn F
  have hx : 0 ≤ targetError F :=
    sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (wn F i) (F.dn i)) (sq_nonneg _))
  have h1 : 2*F.M*leakage F ≤ F.r*targetError F := by
    apply (mul_le_mul_iff_right₀ F.lp).mp
    linarith only [mul_le_mul_of_nonneg_left (future_error F) (show 0 ≤ 2*F.M by positivity),
      mul_le_mul_of_nonneg_right h hx]
  have hs (i : J) : F.r/2*(F.d i*(F.g i^2+F.e i^2)) +
      F.r/2*(F.W i*F.d i*F.e i^2) - F.M*(F.W i*F.d i*(F.b i^2+F.u i^2)) ≤
      F.d i * (F.D i * (F.g i^2 + F.g i*F.b i) + 2*F.tau*F.W i * (F.e i^2-F.e i*F.u i)) := by
    have hd := F.dn i
    have hr := F.rp
    have hw := F.weight i
    have hq := mul_nonneg (sub_nonneg.mpr hw)
      (show 0 ≤ F.r*F.d i*(F.g i^2 + F.e i^2) by positivity)
    linarith only [row_potential F i, hq,
      mul_nonneg (wn F i) (show 0 ≤ F.r*F.d i*F.g i^2 by positivity)]
  have ht := sum_le_sum (s := univ) (fun i _ => hs i)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at ht
  change F.r/2*tracked F + F.r/2*targetError F - F.M*leakage F ≤ potentialDrift F at ht
  linarith

def ratio_envelope_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (p u : J → ℝ) (D : ℝ),
    (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 → (∀ j, |u j| ≤ D) →
    ∀ i, let r := Real.exp (u i) / ∑ j, p j * Real.exp (u j)
         Real.exp (-2*D) ≤ r ∧ r ≤ Real.exp (2*D)

theorem ratio_envelope : ratio_envelope_stmt := by
  intro J _ p u D hp hm hu i
  have h1 : Real.exp (-D) ≤ ∑ j, p j*Real.exp (u j) := by
    have h := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hu j)).1) (hp j)
    rwa [← sum_mul, hm, one_mul] at h
  have h2 : (∑ j, p j*Real.exp (u j)) ≤ Real.exp D := by
    have h := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hu j)).2) (hp j)
    rwa [← sum_mul, hm, one_mul] at h
  have h3 := (Real.exp_pos _).trans_le h1
  constructor
  · apply (le_div_iff₀ h3).mpr
    apply (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hu i)).1])
  · apply (div_le_iff₀ h3).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hu i)).2])

def off_diagonal_stmt : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (x : J → ℝ), (∑ i, x i) = 0 →
    (∑ i, ∑ j ∈ univ.erase i, x i*x j) = -(∑ i, (x i)^2)

theorem off_diagonal : off_diagonal_stmt := by
  intro J _ _ x hx
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum]
  have h := add_sum_erase univ x hi
  rw [hx] at h
  have he : ∑ j ∈ univ.erase i, x j = -x i := by linarith
  rw [he]
  ring

def prefix_bound_stmt : Prop :=
  ∀ (x : Stream) (A B : ℝ) (m : ℕ), 0 ≤ A → 0 ≤ B → 0 < m →
    (∀ n, n ≤ m → x n ≤ A + B/m * pref x n) →
    ∀ n, n ≤ m → x n ≤ A*Real.exp B

theorem prefix_bound : prefix_bound_stmt := by
  intro x A B m ha hb hm h n hn
  have h0 : (0:ℝ) < m := by exact_mod_cast hm
  have hp : 0 ≤ B/m := by positivity
  have hs (j : ℕ) (hj : j ≤ m) :
      A + B/m * pref x j ≤ A*Real.exp (j*(B/m)) := by
    induction j with
    | zero => simp [pref]
    | succ j ih =>
      have h1 := h j (by omega)
      have h2 := ih (by omega)
      rw [pref_step, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
      have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (B/m))
        (show 0 ≤ A*Real.exp (j*(B/m)) by positivity)
      linarith [mul_le_mul_of_nonneg_left (h1.trans h2) hp]
  apply ((h n hn).trans (hs n hn)).trans
  apply mul_le_mul_of_nonneg_left _ ha
  apply Real.exp_le_exp.mpr
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hp
  rwa [mul_div_cancel₀ _ h0.ne'] at ht

/-- Generic rate, after conditioning and averaging the one-batch
inequality. B counts independent fresh episodes, m is the number of batches. -/
def stationarity_stmt : Prop :=
  ∀ (Z Phi : Stream) (a b B D r Q : ℝ) (m : ℕ),
    0 < m → 0 < a → 0 < r → 0 ≤ b → 0 < B → 0 ≤ Q →
    4*Q*(a+b) ≤ r → Phi m - Phi 0 ≤ D →
    (∀ n, n < m → 0 ≤ Z n ∧ a*(r/2)*Z n-Q*a*(a+b)*(Z n+1/B) ≤ Phi (n+1)-Phi n) →
    pref Z m / m ≤ 4*D/(m*a*r)+4*Q*(a+b)/(r*B)

theorem stationarity : stationarity_stmt := by
  intro Z Phi a b B D r Q m hm ha hr _ hb _ hs hd h
  have h1 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hx (j) (hj : j ∈ range m) :
      a*(r/4)*Z j-Q*a*(a+b)/B ≤ Phi (j+1)-Phi j := by
    obtain ⟨hz,hx⟩ := h j (mem_range.mp hj)
    rw [mul_add (Q*a*(a+b)), mul_one_div] at hx
    linarith [mul_le_mul_of_nonneg_right hs (mul_nonneg ha.le hz)]
  have he := sum_le_sum hx
  rw [sum_range_sub, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at he
  have hu := he.trans hd
  unfold pref
  field_simp
  field_simp at hu
  linarith

def hit_price_stmt : Prop :=
  ∀ x : ℝ, HasDerivAt (fun z => Real.exp z - Real.exp (-z) + 2*z)
    (1/(logistic x*(1-logistic x))) x

theorem hit_price : hit_price_stmt := by
  intro x
  have hd := ((Real.hasDerivAt_exp x).sub
    (((hasDerivAt_id' x).neg).exp)).add ((hasDerivAt_id' x).const_mul 2)
  convert hd using 1
  unfold logistic
  simp only [Pi.neg_apply]
  rw [Real.exp_neg]
  have hh : 1-Real.exp x/(1+Real.exp x) = 1/(1+Real.exp x) := by
    field_simp
    ring
  rw [hh]
  field_simp
  ring

/-! ## A concrete strict-gap instance of the path hypotheses -/

def level (n : ℕ) := Real.log ((n:ℝ)+1)/2

def splitLogit (n : ℕ) (i : Bool) := if i then level n else -level n

def normStep (n : ℕ) := Real.exp (-level n)

lemma level_up (n : ℕ) :
    1/((n:ℝ)+2) ≤ 2*(level (n+1)-level n) ∧
    2*(level (n+1)-level n) ≤ 1/((n:ℝ)+1) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/(n+2) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    show ((n:ℝ)+1)/(n+2)-1 = -(1/(n+2)) by field_simp; ring] at h1
  have h2 := log_incr (show 0 < (n:ℝ)+1 by positivity) zero_le_one
  unfold level
  rw [Nat.cast_succ, show (n:ℝ)+1+1 = n+2 by ring] at *
  constructor <;> linarith

lemma literal_counts (n : ℕ) :
    Real.exp (splitLogit n true)*normStep n = 1 ∧
    Real.exp (splitLogit n false)*normStep n = 1/((n:ℝ)+1) := by
  simp only [splitLogit, if_true, Bool.false_eq_true, if_false, normStep, ← Real.exp_add]
  rw [add_neg_cancel, Real.exp_zero, ← neg_add, Real.exp_neg, level,
    show Real.log ((n:ℝ)+1)/2+Real.log (n+1) / 2 = Real.log (n+1) by ring,
    Real.exp_log (by positivity), one_div]
  exact ⟨rfl,rfl⟩

def explicitRow : Row Bool where
  theta := splitLogit
  y := splitLogit
  u := normStep
  un := fun _ => (Real.exp_pos _).le
  B := 1
  big := le_rfl
  shift := by simp
  start := by simp [splitLogit, level]
  total := by
    intro n
    simp [splitLogit]
  small := by
    intro n i
    have hh := level_up n
    have hl : 0 < 1/((n:ℝ)+2) := by positivity
    have hu : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    cases i <;> simp only [splitLogit, Bool.false_eq_true, if_false, if_true, abs_le] <;>
      constructor <;> linarith
  drift := by
    intro n i
    have hh := level_up n
    have hl : 0 < 1/((n:ℝ)+2) := by positivity
    have hu : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    cases i
    · rw [(literal_counts n).2, one_mul]
      simp only [splitLogit, Bool.false_eq_true, if_false, abs_le]
      constructor <;> linarith
    · rw [(literal_counts n).1, one_mul]
      simp only [splitLogit, if_true, abs_le]
      constructor <;> linarith

def rewards (i : Bool) : ℝ := if i then 1 else 0

lemma explicit_times (n : ℕ) :
    count explicitRow true n = 1 ∧ count explicitRow false n = 1/((n:ℝ)+1) ∧
    step explicitRow n = ((n:ℝ)+2)/(n+1) := by
  refine ⟨(literal_counts n).1, (literal_counts n).2, ?_⟩
  change (∑ i : Bool, Real.exp (splitLogit n i))*normStep n = _
  rw [Fintype.sum_bool, add_mul, (literal_counts n).1, (literal_counts n).2]
  field_simp
  ring

lemma explicit_value (n : ℕ) :
    policy explicitRow n false = 1/((n:ℝ)+2) ∧
    policy explicitRow n true = ((n:ℝ)+1)/(n+2) ∧
    value explicitRow rewards n = 1-1/((n:ℝ)+2) := by
  have h (i : Bool) : count explicitRow i n = step explicitRow n * policy explicitRow n i :=
    normalized_clock explicitRow i n
  have hs : 0 < step explicitRow n := by rw [(explicit_times n).2.2]; positivity
  have ha : policy explicitRow n false = 1/((n:ℝ)+2) := by
    apply (mul_left_cancel₀ hs.ne')
    rw [← h, (explicit_times n).2.1, (explicit_times n).2.2]
    field_simp
  have hb : policy explicitRow n true = ((n:ℝ)+1)/(n+2) := by
    apply (mul_left_cancel₀ hs.ne')
    rw [← h, (explicit_times n).1, (explicit_times n).2.2]
    field_simp
  refine ⟨ha,hb,?_⟩
  simp only [value, Fintype.sum_bool, rewards, if_true, Bool.false_eq_true, if_false, ha, hb,
    mul_zero, mul_one, add_zero]
  field_simp
  ring

lemma vanish : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_atTop_add_const_right atTop 2
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop

def explicitExpansion : Expansion explicitRow rewards where
  c := 1/2
  cp := by norm_num
  err := fun n => 1/((n:ℝ)+2)
  e0 := vanish
  noise := fun _ => 0
  lim := 0
  tail := tendsto_const_nhds
  small := by
    have hv : Tendsto (value explicitRow rewards) atTop (𝓝 1) := by
      simp_rw [show value explicitRow rewards =
        (fun n : ℕ => 1-1/((n:ℝ)+2)) from funext fun n => (explicit_value n).2.2]
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub vanish
    simpa [Function.comp_def] using (hv.comp (tendsto_add_atTop_nat 1)).sub hv
  actor := by
    intro n i
    have hh := level_up n
    have hp : 0 < 1/((n:ℝ)+2) := by positivity
    rw [(explicit_value n).2.2]
    change 1/2 * count explicitRow i n * (rewards i - _ - _) ≤
      splitLogit (n+1) i - splitLogit n i
    cases i
    · rw [(explicit_times n).2.1]
      simp only [splitLogit, rewards, Bool.false_eq_true, if_false]
      linarith
    · rw [(explicit_times n).1]
      simp only [splitLogit, rewards, if_true]
      linarith
  gain := by
    intro n
    let p : ℝ := 1/((n:ℝ)+2)
    have hp : 0 < p := by unfold p; positivity
    have hh : p ≤ 1/2 := by
      unfold p
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht : policy explicitRow n true = 1-p := by
      have hx := pol_sum explicitRow n
      rw [Fintype.sum_bool, (explicit_value n).1] at hx
      unfold p
      linarith
    have he : energy explicitRow rewards n ≤ p := by
      have hv : value explicitRow rewards n = 1-p := (explicit_value n).2.2
      have hf : policy explicitRow n false = p := (explicit_value n).1
      simp only [energy, Fintype.sum_bool, rewards, if_true, Bool.false_eq_true, if_false,
        hv, hf, ht]
      have hl : (1-p)^2 ≤ 1 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg p), mul_le_mul_of_nonneg_left hh hp.le]
    have hpos : 0 < step explicitRow n := by rw [(explicit_times n).2.2]; positivity
    apply le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he))
    rw [(explicit_value n).2.2, (explicit_value (n+1)).2.2, Nat.cast_succ]
    have hz : 1/((n:ℝ)+1+2) ≤ 1/(n+2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

def strict_instance_stmt : Prop :=
  Nonempty (Expansion explicitRow rewards) ∧
  Tendsto (pref (step explicitRow)) atTop atTop ∧
  Tendsto (value explicitRow rewards) atTop (𝓝 1) ∧
  Tendsto (fun n => policy explicitRow n false) atTop (𝓝 0)

theorem strict_instance : strict_instance_stmt := by
  have ht : Tendsto (pref (step explicitRow)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    have hs (k) : 1 ≤ step explicitRow k := by
      rw [(explicit_times k).2.2, le_div_iff₀ (by positivity)]
      linarith
    have h := sum_le_sum (s := range n) (fun k _ => hs k)
    simpa [pref] using h
  have hb : ∀ j, rewards j ≤ rewards true := by intro j; cases j <;> simp [rewards]
  have h := optimal_row explicitRow rewards explicitExpansion ht true hb
  exact ⟨⟨explicitExpansion⟩, ht, h.1, h.2 false (by simp [rewards])⟩

end

end ClosedLoop

-- Public statement comparisons and dependency reports.
example : ClosedLoop.ratio_derivative_stmt := ClosedLoop.ratio_derivative
#print axioms ClosedLoop.ratio_derivative
example : ClosedLoop.signed_clip_stmt := ClosedLoop.signed_clip
#print axioms ClosedLoop.signed_clip
example : ClosedLoop.two_pass_limit_stmt := ClosedLoop.two_pass_limit
#print axioms ClosedLoop.two_pass_limit
example : ClosedLoop.rare_branches_stmt := ClosedLoop.rare_branches
#print axioms ClosedLoop.rare_branches
example : ClosedLoop.wrong_corner_stmt := ClosedLoop.wrong_corner
#print axioms ClosedLoop.wrong_corner
example : ClosedLoop.swing_corner_stmt := ClosedLoop.swing_corner
#print axioms ClosedLoop.swing_corner
example : ClosedLoop.critical_mass_stmt := ClosedLoop.critical_mass
#print axioms ClosedLoop.critical_mass
example : ClosedLoop.two_attractors_stmt := ClosedLoop.two_attractors
#print axioms ClosedLoop.two_attractors
example : ClosedLoop.unique_cutoff_stmt := ClosedLoop.unique_cutoff
#print axioms ClosedLoop.unique_cutoff
example : ClosedLoop.positive_cutoff_stmt := ClosedLoop.positive_cutoff
#print axioms ClosedLoop.positive_cutoff
example : ClosedLoop.negative_bound_stmt := ClosedLoop.negative_bound
#print axioms ClosedLoop.negative_bound
example : ClosedLoop.reversal_iff_stmt := ClosedLoop.reversal_iff
#print axioms ClosedLoop.reversal_iff
example : ClosedLoop.two_epochs_iff_stmt := ClosedLoop.two_epochs_iff
#print axioms ClosedLoop.two_epochs_iff
example : ClosedLoop.finite_ratio_stmt := ClosedLoop.finite_ratio
#print axioms ClosedLoop.finite_ratio
example : ClosedLoop.repeated_moves_stmt := ClosedLoop.repeated_moves
#print axioms ClosedLoop.repeated_moves
example : ClosedLoop.normalized_clock_stmt := ClosedLoop.normalized_clock
#print axioms ClosedLoop.normalized_clock
example : ClosedLoop.inverse_bound_stmt := ClosedLoop.inverse_bound
#print axioms ClosedLoop.inverse_bound
example : ClosedLoop.action_log_stmt := ClosedLoop.action_log
#print axioms ClosedLoop.action_log
example : ClosedLoop.state_log_stmt := ClosedLoop.state_log
#print axioms ClosedLoop.state_log
example : ClosedLoop.exploration_stmt := ClosedLoop.exploration
#print axioms ClosedLoop.exploration
example : ClosedLoop.all_actions_stmt := ClosedLoop.all_actions
#print axioms ClosedLoop.all_actions
example : ClosedLoop.persistent_gain_stmt := ClosedLoop.persistent_gain
#print axioms ClosedLoop.persistent_gain
example : ClosedLoop.no_recrossing_stmt := ClosedLoop.no_recrossing
#print axioms ClosedLoop.no_recrossing
example : ClosedLoop.policy_energy_stmt := ClosedLoop.policy_energy
#print axioms ClosedLoop.policy_energy
example : ClosedLoop.optimal_row_stmt := ClosedLoop.optimal_row
#print axioms ClosedLoop.optimal_row
example : ClosedLoop.path_clock_stmt := ClosedLoop.path_clock
#print axioms ClosedLoop.path_clock
example : ClosedLoop.abel_floor_stmt := ClosedLoop.abel_floor
#print axioms ClosedLoop.abel_floor
example : ClosedLoop.critic_clock_stmt := ClosedLoop.critic_clock
#print axioms ClosedLoop.critic_clock
example : ClosedLoop.moment_transfer_stmt := ClosedLoop.moment_transfer
#print axioms ClosedLoop.moment_transfer
example : ClosedLoop.critic_tracking_stmt := ClosedLoop.critic_tracking
#print axioms ClosedLoop.critic_tracking
example : ClosedLoop.path_tracking_stmt := ClosedLoop.path_tracking
#print axioms ClosedLoop.path_tracking
example : ClosedLoop.chain_inverse_stmt := ClosedLoop.chain_inverse
#print axioms ClosedLoop.chain_inverse
example : ClosedLoop.rare_bound_stmt := ClosedLoop.rare_bound
#print axioms ClosedLoop.rare_bound
example : ClosedLoop.child_ceiling_stmt := ClosedLoop.child_ceiling
#print axioms ClosedLoop.child_ceiling
example : ClosedLoop.slow_critic_stmt := ClosedLoop.slow_critic
#print axioms ClosedLoop.slow_critic
example : ClosedLoop.root_abandoned_stmt := ClosedLoop.root_abandoned
#print axioms ClosedLoop.root_abandoned
example : ClosedLoop.unreached_target_stmt := ClosedLoop.unreached_target
#print axioms ClosedLoop.unreached_target
example : ClosedLoop.chain_cost_stmt := ClosedLoop.chain_cost
#print axioms ClosedLoop.chain_cost
example : ClosedLoop.log_curvature_stmt := ClosedLoop.log_curvature
#print axioms ClosedLoop.log_curvature
example : ClosedLoop.inverse_curvature_stmt := ClosedLoop.inverse_curvature
#print axioms ClosedLoop.inverse_curvature
example : ClosedLoop.critical_block_stmt := ClosedLoop.critical_block
#print axioms ClosedLoop.critical_block
example : ClosedLoop.attractive_block_stmt := ClosedLoop.attractive_block
#print axioms ClosedLoop.attractive_block
example : ClosedLoop.trap_probability_stmt := ClosedLoop.trap_probability
#print axioms ClosedLoop.trap_probability
example : ClosedLoop.survival_bound_stmt := ClosedLoop.survival_bound
#print axioms ClosedLoop.survival_bound
example : ClosedLoop.critical_exit_stmt := ClosedLoop.critical_exit
#print axioms ClosedLoop.critical_exit
example : ClosedLoop.zero_baseline_stmt := ClosedLoop.zero_baseline
#print axioms ClosedLoop.zero_baseline
example : ClosedLoop.future_error_stmt := ClosedLoop.future_error
#print axioms ClosedLoop.future_error
example : ClosedLoop.triangular_drift_stmt := ClosedLoop.triangular_drift
#print axioms ClosedLoop.triangular_drift
example : ClosedLoop.ratio_envelope_stmt := ClosedLoop.ratio_envelope
#print axioms ClosedLoop.ratio_envelope
example : ClosedLoop.off_diagonal_stmt := ClosedLoop.off_diagonal
#print axioms ClosedLoop.off_diagonal
example : ClosedLoop.prefix_bound_stmt := ClosedLoop.prefix_bound
#print axioms ClosedLoop.prefix_bound
example : ClosedLoop.stationarity_stmt := ClosedLoop.stationarity
#print axioms ClosedLoop.stationarity
example : ClosedLoop.hit_price_stmt := ClosedLoop.hit_price
#print axioms ClosedLoop.hit_price
example : ClosedLoop.strict_instance_stmt := ClosedLoop.strict_instance
#print axioms ClosedLoop.strict_instance

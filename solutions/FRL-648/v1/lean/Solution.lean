import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite lower bound for plain information-directed sampling

Action zero has mean one half, action one has mean zero. Fix both
streams of observations in advance. Near the end, if the count of
action one is small, its information is so much greater that the
optimizer must give it appreciable mass. The final experiment is a
binary recursion. The two streams need only satisfy a prefix bound
on a specified fraction of the initial population.
-/

namespace DirectSampling
noncomputable section
open Finset

/-! ## Comparing two ratios without differentiating the objective -/

structure Edge where
  base : ℝ
  cost : ℝ
  info : ℝ
  gain : ℝ

def score (e : Edge) (p : ℝ) : ℝ := e.base + p * e.cost
def news (e : Edge) (p : ℝ) : ℝ := e.info + p * e.gain
def ratio (e : Edge) (p : ℝ) : ℝ := score e p ^ 2 / news e p

def unit (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

def minimizes (e : Edge) (p : ℝ) : Prop :=
  unit p ∧ ∀ q : ℝ, unit q → ratio e p ≤ ratio e q

def margin (e : Edge) (q : ℝ) : ℝ :=
  (e.base - q * e.cost) * e.gain - 2 * e.cost * e.info

def comparison_stmt : Prop :=
  ∀ (e : Edge) (p q : ℝ),
    score e p ^ 2 * news e q - score e q ^ 2 * news e p =
    (q-p) * (score e q * margin e q + (q-p) * e.cost^2 * news e q)

theorem comparison : comparison_stmt := by
  intro e p q
  unfold score news margin
  ring

def news_pos_stmt : Prop :=
  ∀ {e : Edge} {p : ℝ}, 0 < e.info → 0 ≤ e.gain → 0 ≤ p → 0 < news e p

theorem news_pos : news_pos_stmt := by
  intro e p hu hv hp
  exact add_pos_of_pos_of_nonneg hu (mul_nonneg hp hv)

def score_pos_stmt : Prop :=
  ∀ {e : Edge} {p : ℝ}, 0 < e.base → 0 ≤ e.base + e.cost →
    0 ≤ p → p < 1 → 0 < score e p

theorem score_pos : score_pos_stmt := by
  intro e p ha hb hp h
  have h₁ := mul_pos (sub_pos.mpr h) ha
  have h₂ := mul_nonneg hp hb
  unfold score
  linarith only [h₁,h₂]

def strict_drop_stmt : Prop :=
  ∀ {e : Edge} {p q : ℝ},
    0 < news e p → 0 < news e q → 0 < score e q →
    p < q → 0 < margin e q → ratio e q < ratio e p

theorem strict_drop : strict_drop_stmt := by
  intro e p q hp hq hs h hm
  unfold ratio
  apply (div_lt_div_iff₀ hq hp).mpr
  apply sub_pos.mp
  rw [comparison]
  have hqp := sub_pos.mpr h
  exact mul_pos hqp (add_pos_of_pos_of_nonneg (mul_pos hs hm)
    (mul_nonneg (mul_nonneg hqp.le (sq_nonneg _)) hq.le))

def excluded_stmt : Prop :=
  ∀ {e : Edge} {p q : ℝ},
    minimizes e p → 0 < e.info → 0 ≤ e.gain → unit q →
    0 < score e q → 0 < margin e q → q ≤ p

theorem excluded : excluded_stmt := by
  intro e p q hm hu hv hq hs hd
  exact le_of_not_gt fun hp => (strict_drop (news_pos hu hv hm.1.1)
    (news_pos hu hv hq.1) hs hp hd).not_ge (hm.2 q hq)

def stationary_min_stmt : Prop :=
  ∀ {e : Edge} {q : ℝ}, 0 < e.info → 0 ≤ e.gain → unit q →
    margin e q = 0 → minimizes e q

theorem stationary_min : stationary_min_stmt := by
  intro e q hu hv hq h
  have ht := news_pos hu hv hq.1
  refine ⟨hq,?_⟩
  intro p hp
  apply (div_le_div_iff₀ ht (news_pos hu hv hp.1)).mpr
  apply sub_nonneg.mp
  rw [comparison,h,mul_zero,zero_add]
  have he : (q-p)*((q-p)*e.cost^2 * news e q) =
      ((q-p)*e.cost)^2 * news e q := by ring
  rw [he]
  exact mul_nonneg (sq_nonneg _) ht.le

def floor_unit_stmt : Prop :=
  ∀ {h : ℝ}, 0 < h → h ≤ 1 → unit (h/20) ∧ h/20 < 1

theorem floor_unit : floor_unit_stmt := by
  intro h hp hu
  exact ⟨⟨by positivity,by linarith⟩,by linarith⟩

def charge_cap_stmt : Prop :=
  ∀ {a b h : ℝ}, 0 < h → h ≤ 1 → h ≤ a → b ≤ 14+a → h*b ≤ 15*a

theorem charge_cap : charge_cap_stmt := by
  intro a b h hp hu ha hb
  have hv := mul_le_mul_of_nonneg_left hb hp.le
  have hw := mul_le_mul_of_nonneg_right hu (hp.le.trans ha)
  linarith only [ha,hv,hw]

def correction_cap_stmt : Prop :=
  ∀ {a b u v h : ℝ}, 0 ≤ a → 0 < u → 0 < v → h*b ≤ 15*a →
    160*u ≤ h*v → 160*b*u ≤ 15*a*v

theorem correction_cap : correction_cap_stmt := by
  intro a b u v h ha hu hv he hc
  rcases le_total b 0 with hb|hb
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hb) hu.le) (by positivity)
  · have h₁ := mul_le_mul_of_nonneg_left hc hb
    have h₂ := mul_le_mul_of_nonneg_right he hv.le
    linarith only [h₁,h₂]

def margin_pos_stmt : Prop :=
  ∀ {e : Edge} {h : ℝ}, 0 < h → h ≤ 1 → h ≤ e.base → e.cost ≤ 14+e.base →
    0 < e.info → 0 < e.gain → 160*e.info ≤ h*e.gain → 0 < margin e (h/20)

theorem margin_pos : margin_pos_stmt := by
  intro e h hp hu ha hb hi hv hd
  have he := charge_cap hp hu ha hb
  have ht := correction_cap (hp.le.trans ha) hi hv he hd
  have hs := mul_le_mul_of_nonneg_right he hv.le
  have hx := mul_pos (hp.trans_le ha) hv
  unfold margin
  linarith only [ht,hs,hx]

def probability_floor_stmt : Prop :=
  ∀ {e : Edge} {p h : ℝ}, 0 < h → h ≤ 1 → h ≤ e.base → 0 ≤ e.base + e.cost →
    e.cost ≤ 14+e.base → 0 < e.info → 0 < e.gain → 160*e.info ≤ h*e.gain →
    minimizes e p → h/20 ≤ p

theorem probability_floor : probability_floor_stmt := by
  intro e p h hp hu ha hn hb hi hv hd hm
  obtain ⟨hq,hq'⟩ := floor_unit hp hu
  have hs := score_pos (hp.trans_le ha) hn hq.1 hq'
  exact excluded hm hi hv.le hq hs (margin_pos hp hu ha hb hi hv hd)

def info_contrast_stmt : Prop :=
  ∀ {n h u w : ℝ}, 0 < n → 0 < h → h ≤ 1 → 0 < u →
    n*u ≤ 3 → 512 ≤ n*h*w → 0 < w-u ∧ 160*u ≤ h*(w-u)

theorem info_contrast : info_contrast_stmt := by
  intro n h u w hn hp hu hi he hl
  have hm := mul_le_mul_of_nonneg_left hu (mul_pos hn hi).le
  have hs : 160*u ≤ h*(w-u) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [he,hl,hm]
  refine ⟨?_,hs⟩
  by_contra ho
  have ha := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt ho)
  linarith only [hi,hs,ha]

/-! ## The scale and the last block of rounds -/

def density (n : ℝ) := Real.sqrt (Real.log n) / Real.sqrt n
def scale (n : ℝ) := Real.sqrt (n * Real.log n)
def threshold (n : ℝ) := scale n / 2048

def scale_identity_stmt : Prop :=
  ∀ {n : ℝ}, 0 < n → n * density n = scale n

theorem scale_identity : scale_identity_stmt := by
  intro n hn
  have hs := Real.sqrt_pos.2 hn
  unfold density scale
  rw [Real.sqrt_mul hn.le, ← mul_div_assoc,div_eq_iff hs.ne']
  rw [mul_right_comm (Real.sqrt n) _ (Real.sqrt n),Real.mul_self_sqrt hn.le]

def density_range_stmt : Prop :=
  ∀ {n : ℝ}, 1 < n → 0 < density n ∧ density n ≤ 1

theorem density_range : density_range_stmt := by
  intro n hn
  have hp : 0 < n := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  unfold density
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (Real.sqrt_pos.2 hp)).mpr
  rw [one_mul]
  exact Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one))

def log_scale_stmt : Prop :=
  ∀ {n : ℝ}, 2^20 ≤ n → 10 ≤ Real.log n

theorem log_scale : log_scale_stmt := by
  intro n hn
  have ha := Real.log_le_log (by norm_num : (0:ℝ) < 2^20) hn
  rw [Real.log_pow] at ha
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at ha hb
  linarith only [ha,hb]

def scale_large_stmt : Prop :=
  ∀ {n : ℝ}, 2^20 ≤ n → 2048 ≤ scale n

theorem scale_large : scale_large_stmt := by
  intro n hn
  have hp : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hl := log_scale hn
  have h : (2048:ℝ)^2 ≤ n * Real.log n := by
    linarith only [hn,mul_le_mul_of_nonneg_left hl hp.le]
  unfold scale
  exact (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2048)).symm.trans_le (Real.sqrt_le_sqrt h)

def threshold_upper_stmt : Prop :=
  ∀ {n : ℝ}, 1 < n → threshold n ≤ n/2048

theorem threshold_upper : threshold_upper_stmt := by
  intro n hn
  have hp := zero_lt_one.trans hn
  unfold threshold
  rw [← scale_identity hp]
  have h := mul_le_mul_of_nonneg_left (density_range hn).2 hp.le
  linarith only [h]

def Late (n t x : ℝ) : Prop :=
  2^20 ≤ n ∧ n/2 ≤ t ∧ t ≤ n ∧ 0 ≤ x ∧ x < threshold n

def time_bounds_stmt : Prop :=
  ∀ {n t x : ℝ}, Late n t x → 1 < n ∧ 1 < t ∧ n ≤ t^2

theorem time_bounds : time_bounds_stmt := by
  rintro n t x ⟨hn,ht,_,_,_⟩
  have h₀ : (4:ℝ) ≤ n := le_trans (by norm_num) hn
  have h₁ : 2 ≤ t := by linarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ t by linarith)
  exact ⟨by linarith,by linarith,by nlinarith only [h₂,ht]⟩

def count_bounds_stmt : Prop :=
  ∀ {n t x : ℝ}, Late n t x →
    1 ≤ t-x ∧ n/3 ≤ t-x ∧ t-x ≤ n ∧ 1 ≤ x+1 ∧ x+1 ≤ scale n/1024

theorem count_bounds : count_bounds_stmt := by
  intro n t x h
  have hn := (time_bounds h).1
  have hu := threshold_upper hn
  have hs := scale_large h.1
  obtain ⟨hn',ht,hv,hx,hy⟩ := h
  have hl : 4 ≤ n := (show (4:ℝ) ≤ 2^20 by norm_num).trans hn'
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  unfold threshold at hy
  linarith only [hy,hs]

def clock_log_stmt : Prop :=
  ∀ {n t x : ℝ}, Late n t x → Real.log n ≤ 4 * Real.log t

theorem clock_log : clock_log_stmt := by
  intro n t x h
  obtain ⟨hn,ht,he⟩ := time_bounds h
  have hlog := Real.log_le_log (zero_lt_one.trans hn) he
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith only [hlog,Real.log_pos ht]

/-! ## Log information and the regularized estimates -/

def information (a : ℝ) := Real.log (1+1/a)

def information_pos_stmt : Prop :=
  ∀ {a : ℝ}, 0 < a → 0 < information a

theorem information_pos : information_pos_stmt := by
  intro a ha
  exact Real.log_pos (lt_add_of_pos_right _ (by positivity))

def information_upper_stmt : Prop :=
  ∀ {a : ℝ}, 0 < a → information a ≤ 1/a

theorem information_upper : information_upper_stmt := by
  intro a ha
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+1/a)
  unfold information
  linarith only [h]

def information_lower_stmt : Prop :=
  ∀ {a : ℝ}, 1 ≤ a → 1/(2*a) ≤ information a

theorem information_lower : information_lower_stmt := by
  intro a ha
  have hp := zero_lt_one.trans_le ha
  have he : 0 < 1+1/a := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos he)
  rw [le_sub_comm,← one_div,div_le_iff₀ he]
  field_simp
  linarith

def common_information_stmt : Prop :=
  ∀ {n t x : ℝ}, Late n t x →
    0 < information (t-x) ∧ n*information (t-x) ≤ 3

theorem common_information : common_information_stmt := by
  intro n t x h
  have hc := count_bounds h
  have hn := zero_lt_one.trans (time_bounds h).1
  have hp := zero_lt_one.trans_le hc.1
  refine ⟨information_pos hp,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (information_upper hp) hn.le) ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
  linarith only [hc.2.1]

def scarce_information_stmt : Prop :=
  ∀ {n t x : ℝ}, Late n t x →
    512 ≤ n*density n * information (x+1)

theorem scarce_information : scarce_information_stmt := by
  intro n t x h
  have hc := count_bounds h
  have hn := zero_lt_one.trans (time_bounds h).1
  have he := hc.2.2.2.1
  have hp := zero_lt_one.trans_le he
  rw [scale_identity hn]
  have hs : 0 ≤ scale n := Real.sqrt_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (information_lower he) hs)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [hc.2.2.2.2]

def contrast_stmt : Prop :=
  ∀ {n t x : ℝ}, Late n t x →
    0 < information (x+1) - information (t-x) ∧
    160*information (t-x) ≤ density n * (information (x+1) - information (t-x))

theorem contrast : contrast_stmt := by
  intro n t x h
  have hn := (time_bounds h).1
  obtain ⟨hp,hu⟩ := density_range hn
  obtain ⟨he,hb⟩ := common_information h
  exact info_contrast (zero_lt_one.trans hn) hp hu he hb (scarce_information h)

def radius (t x : ℝ) :=
  1 + Real.sqrt (4 * Real.log t + Real.log ((t-x)*(x+1)))

def width (t x c : ℝ) := radius t x / Real.sqrt c

def radius_bound_stmt : Prop :=
  ∀ {n t x : ℝ}, Late n t x → Real.sqrt (Real.log n) ≤ radius t x

theorem radius_bound : radius_bound_stmt := by
  intro n t x h
  have hc := count_bounds h
  have hd := one_le_mul_of_one_le_of_one_le hc.1 hc.2.2.2.1
  have hl := Real.log_nonneg hd
  have he := clock_log h
  unfold radius
  exact le_trans (Real.sqrt_le_sqrt (he.trans (le_add_of_nonneg_right hl)))
    (le_add_of_nonneg_left zero_le_one)

def width_nonneg_stmt : Prop :=
  ∀ (t x c : ℝ), 0 ≤ width t x c

theorem width_nonneg : width_nonneg_stmt := by
  intro t x c
  unfold width radius
  positivity

def width_bound_stmt : Prop :=
  ∀ {n t x : ℝ}, Late n t x → density n ≤ width t x (t-x)

theorem width_bound : width_bound_stmt := by
  intro n t x h
  have hc := count_bounds h
  have hp := zero_lt_one.trans_le hc.1
  unfold density width
  calc
    _ ≤ Real.sqrt (Real.log n) / Real.sqrt (t-x) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hp)
        (Real.sqrt_le_sqrt hc.2.2.1)
    _ ≤ _ := div_le_div_of_nonneg_right (radius_bound h) (Real.sqrt_nonneg _)

structure Estimates where
  first : ℝ → ℝ → ℝ
  second : ℝ → ℝ → ℝ

def upper (F : Estimates) (t x : ℝ) :=
  max (F.first t x + width t x (t-x)) (F.second t x + width t x (x+1))

def firstGap (F : Estimates) (ρ t x : ℝ) :=
  upper F t x - F.first t x + ρ * width t x (t-x)

def secondGap (F : Estimates) (ρ t x : ℝ) :=
  upper F t x - F.second t x + ρ * width t x (x+1)

def objective (F : Estimates) (ρ t x : ℝ) : Edge where
  base := firstGap F ρ t x
  cost := secondGap F ρ t x - firstGap F ρ t x
  info := information (t-x)
  gain := information (x+1) - information (t-x)

def first_lower_stmt : Prop :=
  ∀ {n t x ρ : ℝ} (F : Estimates), Late n t x → unit ρ →
    density n ≤ firstGap F ρ t x

theorem first_lower : first_lower_stmt := by
  intro n t x ρ F h hr
  refine le_trans (width_bound h) ?_
  have hu : F.first t x + width t x (t-x) ≤ upper F t x := le_max_left _ _
  unfold firstGap
  linarith only [hu,mul_nonneg hr.1 (width_nonneg t x (t-x))]

def second_nonneg_stmt : Prop :=
  ∀ (F : Estimates) {ρ : ℝ}, unit ρ → ∀ t x, 0 ≤ secondGap F ρ t x

theorem second_nonneg : second_nonneg_stmt := by
  intro F ρ hr t x
  have hu : F.second t x + width t x (x+1) ≤ upper F t x := le_max_right _ _
  have he := width_nonneg t x (x+1)
  unfold secondGap
  linarith only [hu,he,mul_nonneg hr.1 he]

def scores_apart_stmt : Prop :=
  ∀ (F : Estimates) {ρ t x : ℝ}, unit ρ → F.first t x - F.second t x ≤ 7 →
    secondGap F ρ t x - firstGap F ρ t x ≤ 14 + firstGap F ρ t x

theorem scores_apart : scores_apart_stmt := by
  intro F ρ t x hr hm
  have hu : F.second t x + width t x (x+1) ≤ upper F t x := le_max_right _ _
  have ha := mul_nonneg hr.1 (width_nonneg t x (t-x))
  have hb := mul_le_mul_of_nonneg_right hr.2 (width_nonneg t x (x+1))
  unfold secondGap firstGap
  linarith only [hu,ha,hb,hm]

def scarce_play_stmt : Prop :=
  ∀ {n t x ρ p : ℝ} (F : Estimates), Late n t x → unit ρ →
    F.first t x - F.second t x ≤ 7 → minimizes (objective F ρ t x) p →
    density n/20 ≤ p

theorem scarce_play : scarce_play_stmt := by
  intro n t x ρ p F h hr hm hp
  have he := density_range (time_bounds h).1
  have hc := contrast h
  refine probability_floor (e := objective F ρ t x) he.1 he.2
    (first_lower F h hr) ?_ (scores_apart F hr hm)
    (common_information h).1 hc.1 hc.2 hp
  change 0 ≤ firstGap F ρ t x + (secondGap F ρ t x - firstGap F ρ t x)
  linarith only [second_nonneg F hr t x]

abbrev ProbRule := ℝ → ℝ → ℝ

def policy (F : Estimates) (ρ n : ℝ) (π : ProbRule) : Prop :=
  (∀ t x, unit (π t x)) ∧
  ∀ t x, Late n t x → minimizes (objective F ρ t x) (π t x)

def lowRate (n : ℝ) (π : ProbRule) : Prop :=
  (∀ t x, unit (π t x)) ∧ ∀ t x, Late n t x → density n/20 ≤ π t x

def induced_rate_stmt : Prop :=
  ∀ {ρ n : ℝ} {F : Estimates} {π : ProbRule}, unit ρ → policy F ρ n π →
    (∀ t x, Late n t x → F.first t x - F.second t x ≤ 7) → lowRate n π

theorem induced_rate : induced_rate_stmt := by
  intro ρ n F π hr hp hm
  exact ⟨hp.1,fun t x h => scarce_play F h hr (hm t x h) (hp.2 t x h)⟩

/-! ## Conditional lower tail on fixed observation streams -/

def mixture (p a b : ℝ) := (1-p)*a+p*b

def mix_mono_stmt : Prop :=
  ∀ {p a b c d : ℝ}, unit p → a ≤ c → b ≤ d → mixture p a b ≤ mixture p c d

theorem mix_mono : mix_mono_stmt := by
  intro p a b c d hp ha hb
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hb hp.1)

def mix_same_stmt : Prop :=
  ∀ p a : ℝ, mixture p a a = a

theorem mix_same : mix_same_stmt := by
  intro p a
  unfold mixture
  ring

def mix_unit_stmt : Prop :=
  ∀ {p a b : ℝ}, unit p → unit a → unit b → unit (mixture p a b)

theorem mix_unit : mix_unit_stmt := by
  intro p a b hp ha hb
  exact ⟨(mix_same p 0).symm.trans_le (mix_mono hp ha.1 hb.1),
    (mix_mono hp ha.2 hb.2).trans_eq (mix_same p 1)⟩

def miss (n : ℝ) (π : ProbRule) : ℕ → ℝ → ℝ
  | 0,x => if x < threshold n then 1 else 0
  | k+1,x => mixture (π (n-k) x) (miss n π k x) (miss n π k (x+1))

def miss_range_stmt : Prop :=
  ∀ {n : ℝ} {π : ProbRule}, (∀ t x, unit (π t x)) → ∀ k x, unit (miss n π k x)

theorem miss_range : miss_range_stmt := by
  intro n π hp k
  induction k with
  | zero =>
    intro x
    rw [miss]
    split <;> constructor <;> norm_num
  | succ k ih =>
    intro x
    rw [miss]
    exact mix_unit (hp _ _) (ih x) (ih (x+1))

def past_target_stmt : Prop :=
  ∀ {n : ℝ} (π : ProbRule) (k : ℕ) (x : ℝ), threshold n ≤ x → miss n π k x = 0

theorem past_target : past_target_stmt := by
  intro n π k
  induction k with
  | zero =>
    intro x hx
    rw [miss, if_neg hx.not_gt]
  | succ k ih =>
    intro x hx
    rw [miss,ih x hx,ih (x+1) (by linarith),mix_same]

def exponential_ratio_stmt : Prop :=
  Real.exp (-1) ≤ 1/2

theorem exponential_ratio : exponential_ratio_stmt := by
  unfold exponential_ratio_stmt
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [Real.add_one_le_exp 1])

def exponential_step_stmt : Prop :=
  ∀ {h p : ℝ} (u : ℝ), unit p → h/20 ≤ p →
    mixture p (Real.exp u) (Real.exp (u-1)) ≤ Real.exp (u-h/40)

theorem exponential_step : exponential_step_stmt := by
  intro h p u hp hq
  have a := mul_le_mul_of_nonneg_left exponential_ratio hp.1
  have b := Real.add_one_le_exp (-(h/40))
  have c : (1-p)+p*Real.exp (-1) ≤ Real.exp (-(h/40)) := by
    linarith only [a,b,hq]
  unfold mixture
  rw [sub_eq_add_neg u 1,Real.exp_add,sub_eq_add_neg u (h/40),Real.exp_add]
  calc
    _ = Real.exp u * ((1-p)+p*Real.exp (-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (Real.exp_pos _).le

def miss_exp_stmt : Prop :=
  ∀ {n : ℝ} {π : ProbRule}, 2^20 ≤ n → lowRate n π →
    ∀ (k : ℕ) (x : ℝ), (k : ℝ) ≤ n/2+1 → 0 ≤ x →
    miss n π k x ≤ Real.exp (threshold n - x - k * density n / 40)

theorem miss_exp : miss_exp_stmt := by
  intro n π hn hr k
  induction k with
  | zero =>
    intro x _ _
    rw [miss,Nat.cast_zero,zero_mul,zero_div,sub_zero]
    split
    · rename_i h
      exact Real.one_le_exp (sub_nonneg.mpr h.le)
    · exact (Real.exp_pos _).le
  | succ k ih =>
    intro x ht hx
    rw [Nat.cast_succ] at ht ⊢
    by_cases he : x < threshold n
    · have hk : 0 ≤ (k : ℝ) := by positivity
      have hl : Late n (n-k) x := ⟨hn,by linarith,by linarith,hx,he⟩
      have hs := hr.2 _ _ hl
      have hu := hr.1 (n-k) x
      have ht' : (k : ℝ) ≤ n/2+1 := by linarith
      rw [miss]
      refine (mix_mono hu (ih x ht' hx) (ih (x+1) ht' (by linarith))).trans ?_
      rw [show threshold n - (x+1) - k * density n / 40 =
          threshold n - x - k * density n / 40 - 1 by ring,
        show threshold n - x - (k+1) * density n / 40 =
          threshold n - x - k * density n / 40 - density n / 40 by ring]
      exact exponential_step _ hu hs
    · rw [past_target π _ x (le_of_not_gt he)]
      exact (Real.exp_pos _).le

def tail (n : ℝ) := Real.exp (-(scale n)/320)

def exponent_bound_stmt : Prop :=
  ∀ {n x : ℝ} {k : ℕ}, 2^20 ≤ n → 0 ≤ x → n/2 ≤ (k : ℝ) →
    threshold n - x - k*density n / 40 ≤ -(scale n)/320

theorem exponent_bound : exponent_bound_stmt := by
  intro n x k hn hx hk
  have h₁ := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2^20) hn
  have h₂ := (density_range h₁).1
  have h₃ := mul_le_mul_of_nonneg_right hk h₂.le
  have h₄ := scale_identity (zero_lt_one.trans h₁)
  have h₅ := scale_large hn
  unfold threshold
  linarith only [hx,h₃,h₄,h₅]

def final_block_stmt : Prop :=
  ∀ {n x : ℝ} {π : ProbRule} {k : ℕ}, 2^20 ≤ n → 0 ≤ x →
    n/2 ≤ (k : ℝ) → (k : ℝ) ≤ n/2+1 → lowRate n π →
    miss n π k x ≤ tail n

theorem final_block : final_block_stmt := by
  intro n x π k hn hx hk hl hr
  exact (miss_exp hn hr k x hl hx).trans
    (Real.exp_le_exp.mpr (exponent_bound hn hx hk))

def initial_block_stmt : Prop :=
  ∀ {n : ℝ} {π : ProbRule} {k : ℕ},
    (∀ t x, unit (π t x)) → (∀ x, 0 ≤ x → miss n π k x ≤ tail n) →
    ∀ (j : ℕ) (x : ℝ), 0 ≤ x → miss n π (k+j) x ≤ tail n

theorem initial_block : initial_block_stmt := by
  intro n π k hp h j
  induction j with
  | zero => exact h
  | succ j ih =>
    intro x hx
    rw [Nat.add_succ,miss]
    exact (mix_mono (hp _ _) (ih x hx) (ih (x+1) (by linarith))).trans_eq
      (mix_same _ _)

def block_length_stmt : Prop :=
  ∀ n : ℕ, (n:ℝ)/2 ≤ (↑(n - n/2) : ℝ) ∧ (↑(n-n/2):ℝ) ≤ (n:ℝ)/2+1

theorem block_length : block_length_stmt := by
  intro n
  have ha : n ≤ 2*(n-n/2) := by omega
  have hb : 2*(n-n/2) ≤ n+2 := by omega
  have hc : (n:ℝ) ≤ 2*(↑(n-n/2):ℝ) := by exact_mod_cast ha
  have hd : 2*(↑(n-n/2):ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hb
  constructor <;> linarith only [hc,hd]

def full_experiment_stmt : Prop :=
  ∀ {n : ℕ} {π : ProbRule}, 2^20 ≤ (n:ℝ) → lowRate n π → miss n π n 0 ≤ tail n

theorem full_experiment : full_experiment_stmt := by
  intro n π hn hr
  have h (x : ℝ) (hx : 0 ≤ x) := final_block hn hx (block_length n).1 (block_length n).2 hr
  have e := initial_block hr.1 h (n/2) 0 le_rfl
  rwa [Nat.sub_add_cancel (Nat.div_le_self n 2)] at e

/-! ## Ridges computed from prefix averages

A tape records the average noise at each positive prefix length.
Values at zero and between integer counts can always be set to zero.
-/

structure Tape where
  left : ℝ → ℝ
  right : ℝ → ℝ

def balanced (T : Tape) : Prop :=
  (∀ k, 0 ≤ k → |T.left k| ≤ 3) ∧ (∀ k, 0 ≤ k → |T.right k| ≤ 3)

def ridge (m y : ℝ) := m * y / (1+m)

def estimates (T : Tape) : Estimates where
  first := fun t x => ridge (t-x-1) (1/2 + T.left (t-x-1))
  second := fun _ x => ridge x (T.right x)

def ridge_above_stmt : Prop :=
  ∀ {m y c : ℝ}, 0 ≤ m → 0 ≤ c → y ≤ c → ridge m y ≤ c

theorem ridge_above : ridge_above_stmt := by
  intro m y c hm hc hy
  apply (div_le_iff₀ (by positivity : 0 < 1+m)).mpr
  linarith only [hc,mul_le_mul_of_nonneg_left hy hm]

def ridge_below_stmt : Prop :=
  ∀ {m y c : ℝ}, 0 ≤ m → c ≤ 0 → c ≤ y → c ≤ ridge m y

theorem ridge_below : ridge_below_stmt := by
  intro m y c hm hc hy
  apply (le_div_iff₀ (by positivity : 0 < 1+m)).mpr
  linarith only [hc,mul_le_mul_of_nonneg_left hy hm]

def estimate_bound_stmt : Prop :=
  ∀ {n t x : ℝ} {T : Tape}, balanced T → Late n t x →
    (estimates T).first t x - (estimates T).second t x ≤ 7

theorem estimate_bound : estimate_bound_stmt := by
  intro n t x T hb h
  have hp := sub_nonneg.mpr (count_bounds h).1
  have hx := h.2.2.2.1
  have he := (abs_le.mp (hb.1 _ hp)).2
  have hf := (abs_le.mp (hb.2 _ hx)).1
  have ha : (estimates T).first t x ≤ 7/2 :=
    ridge_above hp (by norm_num) (by linarith only [he])
  have hc : -3 ≤ (estimates T).second t x := ridge_below hx (by norm_num) hf
  linarith only [ha,hc]

def conditioned_stmt : Prop :=
  ∀ {n : ℕ} {T : Tape} {ρ : ℝ} {π : ProbRule},
    2^20 ≤ (n:ℝ) → unit ρ → balanced T → policy (estimates T) ρ n π →
    miss n π n 0 ≤ tail n

theorem conditioned : conditioned_stmt := by
  intro n T ρ π hn hr hb hp
  apply full_experiment hn
  exact induced_rate hr hp fun _ _ h => estimate_bound hb h

def zeroTape : Tape := ⟨fun _ => 0,fun _ => 0⟩

def balanced_zero_stmt : Prop := balanced zeroTape

theorem balanced_zero : balanced_zero_stmt := by
  constructor <;> intro _ _ <;> norm_num [zeroTape]

def at_both_edges_stmt : Prop :=
  balanced ⟨fun _ => 3,fun _ => -3⟩ ∧ balanced ⟨fun _ => -3,fun _ => 3⟩

theorem at_both_edges : at_both_edges_stmt := by
  unfold at_both_edges_stmt balanced
  norm_num

/-! ## Existence of a sampling rule

The late, low-count conditions are jointly satisfiable. The proof
also supplies an optimizer for every such round and every stream.
-/

def ratio_continuous_stmt : Prop :=
  ∀ (e : Edge), 0 < e.info → 0 ≤ e.gain → ContinuousOn (ratio e) (Set.Icc 0 1)

theorem ratio_continuous : ratio_continuous_stmt := by
  intro e hu hv
  have a : Continuous (score e) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have b : Continuous (news e) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact (a.pow 2).continuousOn.div b.continuousOn
    fun _ hp => (news_pos hu hv hp.1).ne'

def optimizer_exists_stmt : Prop :=
  ∀ (e : Edge), 0 < e.info → 0 ≤ e.gain → ∃ p, minimizes e p

theorem optimizer_exists : optimizer_exists_stmt := by
  intro e hu hv
  have h : (Set.Icc (0:ℝ) 1).Nonempty := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨p,hp,hm⟩ := isCompact_Icc.exists_isMinOn h (ratio_continuous e hu hv)
  exact ⟨p,hp,fun _ hq => hm hq⟩

def rule_exists_stmt : Prop :=
  ∀ (F : Estimates) (ρ n : ℝ), ∃ π, policy F ρ n π

theorem rule_exists : rule_exists_stmt := by
  intro F ρ n
  have h (t x : ℝ) : ∃ p, unit p ∧ (Late n t x → minimizes (objective F ρ t x) p) := by
    by_cases hi : Late n t x
    · obtain ⟨p,hp⟩ := optimizer_exists (objective F ρ t x)
        (common_information hi).1 (contrast hi).1.le
      exact ⟨p,hp.1,fun _ => hp⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,fun hx => (hi hx).elim⟩
  let π : ProbRule := fun t x => Classical.choose (h t x)
  exact ⟨π,fun t x => (Classical.choose_spec (h t x)).1,
    fun t x => (Classical.choose_spec (h t x)).2⟩

def late_at_zero_stmt : Prop :=
  ∀ {n : ℝ}, 2^20 ≤ n → Late n n 0

theorem late_at_zero : late_at_zero_stmt := by
  intro n hn
  have ha := scale_large hn
  have hb : 0 < n := lt_of_lt_of_le (by norm_num) hn
  exact ⟨hn,by linarith,le_rfl,le_rfl,by unfold threshold; linarith only [ha]⟩

def forced_nonzero_stmt : Prop :=
  ∀ {n : ℝ} (T : Tape) {ρ : ℝ}, 2^20 ≤ n → unit ρ → balanced T →
    ∃ π, policy (estimates T) ρ n π ∧ 0 < π n 0

theorem forced_nonzero : forced_nonzero_stmt := by
  intro n T ρ hn hr hb
  obtain ⟨π,hp⟩ := rule_exists (estimates T) ρ n
  have h := late_at_zero hn
  have he := scarce_play _ h hr (estimate_bound hb h) (hp.2 _ _ h)
  have hd := (density_range (time_bounds h).1).1
  exact ⟨π,hp,lt_of_lt_of_le (by positivity) he⟩

/-! ## An initial distribution over histories and streams -/

structure Population (m : ℕ) where
  weight : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

variable {m : ℕ}

def expect (P : Population m) (f : Fin m → ℝ) := ∑ i, P.weight i * f i

def expect_mono_stmt : Prop :=
  ∀ {m} (P : Population m) {f g : Fin m → ℝ},
    (∀ i, f i ≤ g i) → expect P f ≤ expect P g

theorem expect_mono : expect_mono_stmt := by
  intro m P f g h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

def expect_plus_stmt : Prop :=
  ∀ {m} (P : Population m) (f : Fin m → ℝ) (c : ℝ),
    expect P (fun i => f i + c) = expect P f + c

theorem expect_plus : expect_plus_stmt := by
  intro m P f c
  unfold expect
  simp only [mul_add,sum_add_distrib]
  rw [← sum_mul, P.total,one_mul]

def expect_const_minus_stmt : Prop :=
  ∀ {m} (P : Population m) (c : ℝ) (f : Fin m → ℝ),
    expect P (fun i => c - f i) = c - expect P f

theorem expect_const_minus : expect_const_minus_stmt := by
  intro m P c f
  unfold expect
  simp only [mul_sub,sum_sub_distrib]
  rw [← sum_mul, P.total,one_mul]

open scoped Classical

def outside (T : Tape) : ℝ := if balanced T then 0 else 1

def failure_allowance_stmt : Prop :=
  ∀ {n : ℕ} {T : Tape} {ρ : ℝ} {π : ProbRule}, 2^20 ≤ (n:ℝ) →
    unit ρ → policy (estimates T) ρ n π → miss n π n 0 ≤ outside T + tail n

theorem failure_allowance : failure_allowance_stmt := by
  intro n T ρ π hn hr hp
  unfold outside
  split
  · rename_i hb
    rw [zero_add]
    exact conditioned hn hr hb hp
  · exact (miss_range hp.1 n 0).2.trans (le_add_of_nonneg_right (Real.exp_pos _).le)

def budget : ℝ := 4 / (Real.exp (9/2) - 1)

def separation_stmt : Prop :=
  ∀ {m} (n : ℕ) (ρ : ℝ) (P : Population m) (T : Fin m → Tape)
    (π : Fin m → ProbRule), 2^20 ≤ (n:ℝ) → unit ρ →
    (∀ i, policy (estimates (T i)) ρ n (π i)) →
    expect P (fun i => outside (T i)) ≤ budget →
      1 - budget - tail n ≤ expect P (fun i => 1 - miss n (π i) n 0)

theorem separation : separation_stmt := by
  intro m n ρ P T π hn hr hp hb
  have h := expect_mono P (f := fun i => miss n (π i) n 0)
    (g := fun i => outside (T i)+tail n) fun i => failure_allowance hn hr (hp i)
  rw [expect_plus P (fun i => outside (T i))] at h
  rw [expect_const_minus]
  linarith only [h,hb]

def budget_bound_stmt : Prop := budget ≤ 1/16

theorem budget_bound : budget_bound_stmt := by
  unfold budget_bound_stmt budget
  have h : (65:ℝ) ≤ Real.exp (9/2) := by
    rw [show (9:ℝ)/2 = ((36:ℕ):ℝ) * (1/8) by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (65:ℝ) ≤ (1/8+1)^36)
      (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1/8)) 36)
  apply (div_le_iff₀ (by linarith : 0 < Real.exp (9/2)-1)).mpr
  linarith only [h]

/-! ## From a terminal count to expected regret -/

def terminalCost (x : ℝ) : ℝ := x/2

def successful_stmt : Prop :=
  ∀ (n x : ℝ), threshold n ≤ x ↔ scale n/4096 ≤ terminalCost x

theorem successful : successful_stmt := by
  intro n x
  unfold threshold terminalCost
  constructor <;> intro h <;> linarith only [h]

def tail_bound_stmt : Prop :=
  ∀ {n : ℝ}, 2^20 ≤ n → tail n ≤ 1/4

theorem tail_bound : tail_bound_stmt := by
  intro n hn
  have hs := scale_large hn
  have he := Real.add_one_le_exp (scale n / 320)
  unfold tail
  rw [neg_div,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hs,he])

def success_lower_stmt : Prop :=
  ∀ {n : ℝ}, 2^20 ≤ n → 1/2 ≤ 1 - budget - tail n

theorem success_lower : success_lower_stmt := by
  intro n hn
  have he : budget ≤ 1/16 := budget_bound
  linarith only [he,tail_bound hn]

def loss (n : ℝ) (π : ProbRule) : ℕ → ℝ → ℝ
  | 0,x => terminalCost x
  | k+1,x => mixture (π (n-k) x) (loss n π k x) (loss n π k (x+1))

def mix_complement_stmt : Prop :=
  ∀ p a b c : ℝ,
    mixture p (c*(1-a)) (c*(1-b)) = c * (1 - mixture p a b)

theorem mix_complement : mix_complement_stmt := by
  intro p a b c
  unfold mixture
  ring

def loss_bound_stmt : Prop :=
  ∀ {n : ℝ} {π : ProbRule}, (∀ t x, unit (π t x)) →
    ∀ (k : ℕ) x, 0 ≤ x → scale n/4096 * (1-miss n π k x) ≤ loss n π k x

theorem loss_bound : loss_bound_stmt := by
  intro n π hp k
  induction k with
  | zero =>
    intro x hx
    rw [loss,miss]
    split
    · rw [sub_self,mul_zero]
      exact div_nonneg hx (by norm_num)
    · rename_i h
      rw [sub_zero,mul_one]
      exact (successful n x).mp (le_of_not_gt h)
  | succ k ih =>
    intro x hx
    rw [loss,miss,← mix_complement]
    exact mix_mono (hp _ _) (ih x hx) (ih (x+1) (by linarith))

def expect_scale_stmt : Prop :=
  ∀ {m} (P : Population m) (f : Fin m → ℝ) (c : ℝ),
    expect P (fun i => c*f i) = c * expect P f

theorem expect_scale : expect_scale_stmt := by
  intro m P f c
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def regret_lower_stmt : Prop :=
  ∀ {m} (n : ℕ) (ρ : ℝ) (P : Population m) (T : Fin m → Tape)
    (π : Fin m → ProbRule), 2^20 ≤ (n:ℝ) → unit ρ →
    (∀ i, policy (estimates (T i)) ρ n (π i)) →
    expect P (fun i => outside (T i)) ≤ budget →
      scale n/8192 ≤ expect P (fun i => loss n (π i) n 0)

theorem regret_lower : regret_lower_stmt := by
  intro m n ρ P T π hn hr hp hb
  have he := (success_lower hn).trans (separation n ρ P T π hn hr hp hb)
  have hf := expect_mono P (f := fun i => scale n/4096 * (1-miss n (π i) n 0))
    (g := fun i => loss n (π i) n 0) fun i => loss_bound (hp i).1 n 0 le_rfl
  rw [expect_scale] at hf
  refine le_trans ?_ hf
  have hs : 0 ≤ scale n := Real.sqrt_nonneg _
  linarith only [mul_le_mul_of_nonneg_left he hs]

def log_vs_root_stmt : Prop :=
  ∀ {n : ℝ}, 0 < n → Real.log n ≤ 2 * Real.sqrt n

theorem log_vs_root : log_vs_root_stmt := by
  intro n hn
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn)
  rw [Real.log_sqrt hn.le] at h
  linarith only [h]

def beats_log_stmt : Prop :=
  ∀ {n c : ℝ}, 1 < n → (2*(8192*c)^2)^2 < n →
    c * Real.log n < scale n / 8192

theorem beats_log : beats_log_stmt := by
  intro n c hn hc
  have hp := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have ha : 2*(8192*c)^2 < Real.sqrt n :=
    (Real.sqrt_sq (by positivity : 0 ≤ 2*(8192*c)^2)).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) hc)
  have hb := mul_lt_mul_of_pos_right ha (Real.sqrt_pos.2 hp)
  rw [Real.mul_self_sqrt hp.le] at hb
  have hd : (8192*c)^2 * Real.log n < n := by
    linarith only [hb,mul_le_mul_of_nonneg_left (log_vs_root hp) (sq_nonneg (8192*c))]
  have he := mul_lt_mul_of_pos_right hd hl
  have hf : scale n ^ 2 = n * Real.log n := Real.sq_sqrt (mul_nonneg hp.le hl.le)
  by_contra h
  have hg : scale n ≤ 8192*c*Real.log n := by linarith only [le_of_not_gt h]
  have hm := mul_self_le_mul_self (show 0 ≤ scale n from Real.sqrt_nonneg _) hg
  linarith only [he,hf,hm]

def large_horizon_stmt : Prop :=
  ∀ (c : ℝ) (N : ℕ), ∃ n : ℕ, N < n ∧ 2^20 ≤ (n:ℝ) ∧
    c * Real.log n < scale n / 8192

theorem large_horizon : large_horizon_stmt := by
  intro c N
  obtain ⟨n,h⟩ := exists_nat_gt (max (N:ℝ) (max (2^20) ((2*(8192*c)^2)^2)))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp h
  obtain ⟨hc,hd⟩ := max_lt_iff.mp hb
  have he : N < n := by exact_mod_cast ha
  exact ⟨n,he,hc.le,beats_log (lt_trans (by norm_num) hc) hd⟩

def no_log_bound_stmt : Prop :=
  ∀ (c : ℝ) (N : ℕ), ∃ n : ℕ, N < n ∧ 2^20 ≤ (n:ℝ) ∧
    ∀ {m} (ρ : ℝ) (P : Population m) (T : Fin m → Tape) (π : Fin m → ProbRule),
    unit ρ → (∀ i, policy (estimates (T i)) ρ n (π i)) →
    expect P (fun i => outside (T i)) ≤ budget →
      c * Real.log n < expect P (fun i => loss n (π i) n 0)

theorem no_log_bound : no_log_bound_stmt := by
  intro c N
  obtain ⟨n,hn,ht,hl⟩ := large_horizon c N
  refine ⟨n,hn,ht,?_⟩
  intro m ρ P T π hr hp hb
  exact hl.trans_le (regret_lower n ρ P T π ht hr hp hb)

def tapes_exist_stmt : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), unit ρ → 2^20 ≤ (n:ℝ) →
    ∃ (T : Tape) (π : ProbRule), balanced T ∧ policy (estimates T) ρ n π ∧
      0 < π n 0 ∧ miss n π n 0 ≤ tail n

theorem tapes_exist : tapes_exist_stmt := by
  intro n ρ hr hn
  obtain ⟨π,hp,hq⟩ := forced_nonzero zeroTape hn hr balanced_zero
  exact ⟨zeroTape,π,balanced_zero,hp,hq,conditioned hn hr balanced_zero hp⟩

/-! ## The score-ratio test for a large common offset -/

def cap (a : ℝ) := min 1 a

def cap_positive_stmt : Prop :=
  ∀ {a : ℝ}, 0 < a → 0 < cap a

theorem cap_positive : cap_positive_stmt := by
  intro a ha
  exact lt_min zero_lt_one ha

def cap_ratio_stmt : Prop :=
  ∀ {a b q : ℝ}, 1 ≤ q → b ≤ q*a → cap b ≤ q*cap a

theorem cap_ratio : cap_ratio_stmt := by
  intro a b q hq he
  rcases le_total 1 a with ha|ha
  · unfold cap
    rw [min_eq_left ha, mul_one]
    exact (min_le_left _ _).trans hq
  · unfold cap
    rw [min_eq_right ha]
    exact (min_le_right _ _).trans he

def offset_margin_stmt : Prop :=
  ∀ {e : Edge}, 0 < e.info → 0 < e.base →
    2*e.cost ≤ e.base → 2*e.info < e.gain → 0 < margin e 1

theorem offset_margin : offset_margin_stmt := by
  intro e hu ha hb hv
  have he := mul_lt_mul_of_pos_left hv ha
  have hf := mul_le_mul_of_nonneg_right hb hu.le
  have hg := mul_le_mul_of_nonneg_right hb (show 0 ≤ e.gain by linarith only [hu,hv])
  unfold margin
  linarith only [he,hf,hg]

def extreme_decision_stmt : Prop :=
  ∀ {e : Edge} {p : ℝ}, 0 < e.info → 0 < e.base → 0 < e.base+e.cost →
    2*e.cost ≤ e.base → 2*e.info < e.gain → minimizes e p → p = 1

theorem extreme_decision : extreme_decision_stmt := by
  intro e p hu ha hc hb hv hp
  have hg : 0 ≤ e.gain := by linarith only [hu,hv]
  have hs : 0 < score e 1 := by simpa only [score,one_mul] using hc
  exact le_antisymm hp.1.2 (excluded hp hu hg ⟨zero_le_one,le_rfl⟩ hs
    (offset_margin hu ha hb hv))

def two (a b u v : ℝ) : Edge := ⟨a,b-a,u,v-u⟩

def large_ratio_stmt : Prop :=
  ∀ {a b u v p : ℝ}, 0 < a → 0 < b → b ≤ (3/2)*a →
    0 < u → 3*u < v → minimizes (two a b u v) p → p = 1

theorem large_ratio : large_ratio_stmt := by
  intro a b u v p ha hb h hu hv hp
  exact extreme_decision (e := two a b u v) hu ha
    (by change 0 < a + (b-a); linarith only [hb])
    (by change 2*(b-a) ≤ a; linarith only [h])
    (by change 2*u < v-u; linarith only [hv]) hp

def raw_scores_stmt : Prop :=
  ∀ {m w a : ℝ}, 0 < w → 64*w ≤ a → |m| ≤ 10*w →
    0 < a-m ∧ 0 < a+m ∧ a+m ≤ (3/2)*(a-m)

theorem raw_scores : raw_scores_stmt := by
  intro m w a hw ha hm
  obtain ⟨hl,hu⟩ := abs_le.mp hm
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hu,hw,ha]

def raw_forces_stmt : Prop :=
  ∀ {m w a u v p : ℝ}, 0 < w → 64*w ≤ a → |m| ≤ 10*w →
    0 < u → 3*u < v → minimizes (two (a-m) (a+m) u v) p → p = 1

theorem raw_forces : raw_forces_stmt := by
  intro m w a u v p hw ha hm hu hv hp
  obtain ⟨hl,hr,hb⟩ := raw_scores hw ha hm
  exact large_ratio hl hr hb hu hv hp

def clipped_forces_stmt : Prop :=
  ∀ {m w a u v p : ℝ}, 0 < w → 64*w ≤ a → |m| ≤ 10*w →
    0 < u → 3*u < v → minimizes (two (cap (a-m)) (cap (a+m)) u v) p → p = 1

theorem clipped_forces : clipped_forces_stmt := by
  intro m w a u v p hw ha hm hu hv hp
  obtain ⟨hl,hr,hb⟩ := raw_scores hw ha hm
  exact large_ratio (cap_positive hl) (cap_positive hr) (cap_ratio (by norm_num) hb) hu hv hp

def both_below_stmt : Prop :=
  ∃ w a m : ℝ, 0 < w ∧ 64*w ≤ a ∧ |m| ≤ 10*w ∧
    0 < a-m ∧ a+m < 1 ∧ cap (a-m) < cap (a+m)

theorem both_below : both_below_stmt := by
  refine ⟨1/100,64/100,1/10,?_⟩
  norm_num [cap]

end

end DirectSampling

-- Public statement comparisons and dependency reports.
example : DirectSampling.comparison_stmt := DirectSampling.comparison
#print axioms DirectSampling.comparison
example : DirectSampling.news_pos_stmt := DirectSampling.news_pos
#print axioms DirectSampling.news_pos
example : DirectSampling.score_pos_stmt := DirectSampling.score_pos
#print axioms DirectSampling.score_pos
example : DirectSampling.strict_drop_stmt := DirectSampling.strict_drop
#print axioms DirectSampling.strict_drop
example : DirectSampling.excluded_stmt := DirectSampling.excluded
#print axioms DirectSampling.excluded
example : DirectSampling.stationary_min_stmt := DirectSampling.stationary_min
#print axioms DirectSampling.stationary_min
example : DirectSampling.floor_unit_stmt := DirectSampling.floor_unit
#print axioms DirectSampling.floor_unit
example : DirectSampling.charge_cap_stmt := DirectSampling.charge_cap
#print axioms DirectSampling.charge_cap
example : DirectSampling.correction_cap_stmt := DirectSampling.correction_cap
#print axioms DirectSampling.correction_cap
example : DirectSampling.margin_pos_stmt := DirectSampling.margin_pos
#print axioms DirectSampling.margin_pos
example : DirectSampling.probability_floor_stmt := DirectSampling.probability_floor
#print axioms DirectSampling.probability_floor
example : DirectSampling.info_contrast_stmt := DirectSampling.info_contrast
#print axioms DirectSampling.info_contrast
example : DirectSampling.scale_identity_stmt := DirectSampling.scale_identity
#print axioms DirectSampling.scale_identity
example : DirectSampling.density_range_stmt := DirectSampling.density_range
#print axioms DirectSampling.density_range
example : DirectSampling.log_scale_stmt := DirectSampling.log_scale
#print axioms DirectSampling.log_scale
example : DirectSampling.scale_large_stmt := DirectSampling.scale_large
#print axioms DirectSampling.scale_large
example : DirectSampling.threshold_upper_stmt := DirectSampling.threshold_upper
#print axioms DirectSampling.threshold_upper
example : DirectSampling.time_bounds_stmt := DirectSampling.time_bounds
#print axioms DirectSampling.time_bounds
example : DirectSampling.count_bounds_stmt := DirectSampling.count_bounds
#print axioms DirectSampling.count_bounds
example : DirectSampling.clock_log_stmt := DirectSampling.clock_log
#print axioms DirectSampling.clock_log
example : DirectSampling.information_pos_stmt := DirectSampling.information_pos
#print axioms DirectSampling.information_pos
example : DirectSampling.information_upper_stmt := DirectSampling.information_upper
#print axioms DirectSampling.information_upper
example : DirectSampling.information_lower_stmt := DirectSampling.information_lower
#print axioms DirectSampling.information_lower
example : DirectSampling.common_information_stmt := DirectSampling.common_information
#print axioms DirectSampling.common_information
example : DirectSampling.scarce_information_stmt := DirectSampling.scarce_information
#print axioms DirectSampling.scarce_information
example : DirectSampling.contrast_stmt := DirectSampling.contrast
#print axioms DirectSampling.contrast
example : DirectSampling.radius_bound_stmt := DirectSampling.radius_bound
#print axioms DirectSampling.radius_bound
example : DirectSampling.width_nonneg_stmt := DirectSampling.width_nonneg
#print axioms DirectSampling.width_nonneg
example : DirectSampling.width_bound_stmt := DirectSampling.width_bound
#print axioms DirectSampling.width_bound
example : DirectSampling.first_lower_stmt := DirectSampling.first_lower
#print axioms DirectSampling.first_lower
example : DirectSampling.second_nonneg_stmt := DirectSampling.second_nonneg
#print axioms DirectSampling.second_nonneg
example : DirectSampling.scores_apart_stmt := DirectSampling.scores_apart
#print axioms DirectSampling.scores_apart
example : DirectSampling.scarce_play_stmt := DirectSampling.scarce_play
#print axioms DirectSampling.scarce_play
example : DirectSampling.induced_rate_stmt := DirectSampling.induced_rate
#print axioms DirectSampling.induced_rate
example : DirectSampling.mix_mono_stmt := DirectSampling.mix_mono
#print axioms DirectSampling.mix_mono
example : DirectSampling.mix_same_stmt := DirectSampling.mix_same
#print axioms DirectSampling.mix_same
example : DirectSampling.mix_unit_stmt := DirectSampling.mix_unit
#print axioms DirectSampling.mix_unit
example : DirectSampling.miss_range_stmt := DirectSampling.miss_range
#print axioms DirectSampling.miss_range
example : DirectSampling.past_target_stmt := DirectSampling.past_target
#print axioms DirectSampling.past_target
example : DirectSampling.exponential_ratio_stmt := DirectSampling.exponential_ratio
#print axioms DirectSampling.exponential_ratio
example : DirectSampling.exponential_step_stmt := DirectSampling.exponential_step
#print axioms DirectSampling.exponential_step
example : DirectSampling.miss_exp_stmt := DirectSampling.miss_exp
#print axioms DirectSampling.miss_exp
example : DirectSampling.exponent_bound_stmt := DirectSampling.exponent_bound
#print axioms DirectSampling.exponent_bound
example : DirectSampling.final_block_stmt := DirectSampling.final_block
#print axioms DirectSampling.final_block
example : DirectSampling.initial_block_stmt := DirectSampling.initial_block
#print axioms DirectSampling.initial_block
example : DirectSampling.block_length_stmt := DirectSampling.block_length
#print axioms DirectSampling.block_length
example : DirectSampling.full_experiment_stmt := DirectSampling.full_experiment
#print axioms DirectSampling.full_experiment
example : DirectSampling.ridge_above_stmt := DirectSampling.ridge_above
#print axioms DirectSampling.ridge_above
example : DirectSampling.ridge_below_stmt := DirectSampling.ridge_below
#print axioms DirectSampling.ridge_below
example : DirectSampling.estimate_bound_stmt := DirectSampling.estimate_bound
#print axioms DirectSampling.estimate_bound
example : DirectSampling.conditioned_stmt := DirectSampling.conditioned
#print axioms DirectSampling.conditioned
example : DirectSampling.balanced_zero_stmt := DirectSampling.balanced_zero
#print axioms DirectSampling.balanced_zero
example : DirectSampling.at_both_edges_stmt := DirectSampling.at_both_edges
#print axioms DirectSampling.at_both_edges
example : DirectSampling.ratio_continuous_stmt := DirectSampling.ratio_continuous
#print axioms DirectSampling.ratio_continuous
example : DirectSampling.optimizer_exists_stmt := DirectSampling.optimizer_exists
#print axioms DirectSampling.optimizer_exists
example : DirectSampling.rule_exists_stmt := DirectSampling.rule_exists
#print axioms DirectSampling.rule_exists
example : DirectSampling.late_at_zero_stmt := DirectSampling.late_at_zero
#print axioms DirectSampling.late_at_zero
example : DirectSampling.forced_nonzero_stmt := DirectSampling.forced_nonzero
#print axioms DirectSampling.forced_nonzero
example : DirectSampling.expect_mono_stmt := DirectSampling.expect_mono
#print axioms DirectSampling.expect_mono
example : DirectSampling.expect_plus_stmt := DirectSampling.expect_plus
#print axioms DirectSampling.expect_plus
example : DirectSampling.expect_const_minus_stmt := DirectSampling.expect_const_minus
#print axioms DirectSampling.expect_const_minus
example : DirectSampling.failure_allowance_stmt := DirectSampling.failure_allowance
#print axioms DirectSampling.failure_allowance
example : DirectSampling.separation_stmt := DirectSampling.separation
#print axioms DirectSampling.separation
example : DirectSampling.budget_bound_stmt := DirectSampling.budget_bound
#print axioms DirectSampling.budget_bound
example : DirectSampling.successful_stmt := DirectSampling.successful
#print axioms DirectSampling.successful
example : DirectSampling.tail_bound_stmt := DirectSampling.tail_bound
#print axioms DirectSampling.tail_bound
example : DirectSampling.success_lower_stmt := DirectSampling.success_lower
#print axioms DirectSampling.success_lower
example : DirectSampling.mix_complement_stmt := DirectSampling.mix_complement
#print axioms DirectSampling.mix_complement
example : DirectSampling.loss_bound_stmt := DirectSampling.loss_bound
#print axioms DirectSampling.loss_bound
example : DirectSampling.expect_scale_stmt := DirectSampling.expect_scale
#print axioms DirectSampling.expect_scale
example : DirectSampling.regret_lower_stmt := DirectSampling.regret_lower
#print axioms DirectSampling.regret_lower
example : DirectSampling.log_vs_root_stmt := DirectSampling.log_vs_root
#print axioms DirectSampling.log_vs_root
example : DirectSampling.beats_log_stmt := DirectSampling.beats_log
#print axioms DirectSampling.beats_log
example : DirectSampling.large_horizon_stmt := DirectSampling.large_horizon
#print axioms DirectSampling.large_horizon
example : DirectSampling.no_log_bound_stmt := DirectSampling.no_log_bound
#print axioms DirectSampling.no_log_bound
example : DirectSampling.tapes_exist_stmt := DirectSampling.tapes_exist
#print axioms DirectSampling.tapes_exist
example : DirectSampling.cap_positive_stmt := DirectSampling.cap_positive
#print axioms DirectSampling.cap_positive
example : DirectSampling.cap_ratio_stmt := DirectSampling.cap_ratio
#print axioms DirectSampling.cap_ratio
example : DirectSampling.offset_margin_stmt := DirectSampling.offset_margin
#print axioms DirectSampling.offset_margin
example : DirectSampling.extreme_decision_stmt := DirectSampling.extreme_decision
#print axioms DirectSampling.extreme_decision
example : DirectSampling.large_ratio_stmt := DirectSampling.large_ratio
#print axioms DirectSampling.large_ratio
example : DirectSampling.raw_scores_stmt := DirectSampling.raw_scores
#print axioms DirectSampling.raw_scores
example : DirectSampling.raw_forces_stmt := DirectSampling.raw_forces
#print axioms DirectSampling.raw_forces
example : DirectSampling.clipped_forces_stmt := DirectSampling.clipped_forces
#print axioms DirectSampling.clipped_forces
example : DirectSampling.both_below_stmt := DirectSampling.both_below
#print axioms DirectSampling.both_below

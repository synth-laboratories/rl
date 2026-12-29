import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two suggestions and the privacy experiment

The state is the weight of the first suggestion. The expected loss below is
regret to this suggestion, with rewards normalized to lie in [-1,1].
A comparison uses a fair sign to choose the suggestion and multiplies the
rounded response by that sign. Hiding the current label makes the transition
independent of its scalar input. The table comparison uses two deterministic
reward rows of opposite signs and a sequence of neighboring replacements.
-/

open Finset
namespace JointTape
noncomputable section

def inside (p : ℝ) : Prop := 0 < p ∧ p < 1
def stepSize (e : ℝ) : Prop := 0 < e ∧ e ≤ 1
def played (e p : ℝ) : ℝ := (1-e)*p + e/2
def rate (e p : ℝ) : ℝ := 2 * min (played e p) (1 - played e p)
def jump (e p : ℝ) : ℝ := e / (2 * rate e p)
def mix (q u v : ℝ) : ℝ := q*u + (1-q)*v

def played_flip_stmt : Prop := ∀ e p, played e (1-p) = 1 - played e p

theorem played_flip : played_flip_stmt := by
  intro e p
  unfold played
  ring

def inside_flip_stmt : Prop := ∀ {p}, inside p → inside (1-p)

theorem inside_flip : inside_flip_stmt := by
  rintro p ⟨hp, hq⟩
  constructor <;> linarith

def rate_flip_stmt : Prop := ∀ e p, rate e (1-p) = rate e p

theorem rate_flip : rate_flip_stmt := by
  intro e p
  unfold rate
  rw [played_flip, sub_sub_cancel, min_comm]

def rate_range_stmt : Prop :=
  ∀ {e p}, stepSize e → inside p → e ≤ rate e p ∧ rate e p ≤ 1

theorem rate_range : rate_range_stmt := by
  rintro e p ⟨_, h⟩ ⟨hp, hq⟩
  have a := mul_nonneg (sub_nonneg.mpr h) hp.le
  have b := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq.le)
  unfold rate played
  rcases le_total ((1-e)*p+e/2) (1-((1-e)*p+e/2)) with l | l
  · rw [min_eq_left l]
    constructor <;> linarith
  · rw [min_eq_right l]
    constructor <;> linarith

def rate_pos_stmt : Prop :=
  ∀ {e p}, stepSize e → inside p → 0 < rate e p

theorem rate_pos : rate_pos_stmt := by
  intro e p he hp
  exact he.1.trans_le (rate_range he hp).1

def bounded_jump_stmt : Prop :=
  ∀ {e p}, stepSize e → inside p → 0 ≤ jump e p ∧ jump e p ≤ 1/2

theorem bounded_jump : bounded_jump_stmt := by
  intro e p he hp
  have hr := rate_pos he hp
  unfold jump
  constructor
  · exact div_nonneg he.1.le (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < 2*rate e p)).2
    linarith only [(rate_range he hp).1]

def rate_variance_stmt : Prop :=
  ∀ {e p}, stepSize e → inside p → p*(1-p) ≤ rate e p

theorem rate_variance : rate_variance_stmt := by
  rintro e p ⟨h, h'⟩ ⟨hp,hp'⟩
  have var0 := mul_nonneg hp.le (sub_nonneg.mpr hp'.le)
  have a : 0 ≤ e * (2 - e) := mul_nonneg h.le (by linarith)
  unfold rate played
  rcases le_total ((1-e)*p+e/2) (1-((1-e)*p+e/2)) with l | l
  · rw [min_eq_left l]
    linarith only [a, var0, sq_nonneg (p - e/2)]
  · rw [min_eq_right l]
    linarith only [a, var0, sq_nonneg (1-p-e/2)]

def normal (p h : ℝ) : ℝ :=
  p / (1-(1-p)*h) + (1-p)/(1+p*h)

def update (p h : ℝ) : ℝ :=
  p / (1-(1-p)*h) / normal p h

def legal (h : ℝ) : Prop := -(1/2) ≤ h ∧ h ≤ 1/2

def den_bounds_stmt : Prop :=
  ∀ {p h}, inside p → legal h →
    1/2 ≤ 1-(1-p)*h ∧ 1/2 ≤ 1+p*h

theorem den_bounds : den_bounds_stmt := by
  rintro p h ⟨hp, hq⟩ ⟨hl, hh⟩
  constructor
  · linarith only [hp, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq.le)]
  · linarith only [hq, mul_le_mul_of_nonneg_left hl hp.le]

def normal_pos_stmt : Prop :=
  ∀ {p h}, inside p → legal h → 0 < normal p h

theorem normal_pos : normal_pos_stmt := by
  intro p h hp hh
  obtain ⟨a, b⟩ := den_bounds hp hh
  exact add_pos (div_pos hp.1 (by linarith)) (div_pos (sub_pos.mpr hp.2) (by linarith))

def next_inside_stmt : Prop :=
  ∀ {p h}, inside p → legal h → inside (update p h)

theorem next_inside : next_inside_stmt := by
  intro p h hp hh
  obtain ⟨a, b⟩ := den_bounds hp hh
  have hz := normal_pos hp hh
  unfold update
  constructor
  · exact div_pos (div_pos hp.1 (by linarith)) hz
  · apply (div_lt_one hz).2
    exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hp.2) (by linarith))

def normal_flip_stmt : Prop :=
  ∀ p h, normal (1-p) (-h) = normal p h

theorem normal_flip : normal_flip_stmt := by
  intro p h
  unfold normal
  rw [sub_sub_cancel, mul_neg, sub_neg_eq_add, mul_neg, ← sub_eq_add_neg, add_comm]

def next_flip_stmt : Prop :=
  ∀ {p h}, inside p → legal h → update (1-p) (-h) = 1-update p h

theorem next_flip : next_flip_stmt := by
  intro p h hp hh
  have hz := normal_pos hp hh
  unfold update
  rw [normal_flip, sub_sub_cancel, mul_neg, sub_neg_eq_add]
  apply eq_sub_iff_add_eq.mpr
  rw [← add_div, add_comm]
  exact div_self hz.ne'

def next_zero_stmt : Prop := ∀ p, update p 0 = p

theorem next_zero : next_zero_stmt := by
  intro p
  simp [update, normal, show p + (1-p) = 1 by ring]

def normal_identity_stmt : Prop :=
  ∀ {p h}, inside p → legal h →
    normal p h = 1 + p*(1-p)*h^2 / ((1-(1-p)*h)*(1+p*h))

theorem normal_identity : normal_identity_stmt := by
  intro p h hp hh
  obtain ⟨a, b⟩ := den_bounds hp hh
  have x : 0 < 1-(1-p)*h := by linarith
  have y : 0 < 1+p*h := by linarith
  unfold normal
  field_simp
  ring

def log_normal_stmt : Prop :=
  ∀ {p h}, inside p → legal h → Real.log (normal p h) ≤ 4*p*(1-p)*h^2

theorem log_normal : log_normal_stmt := by
  intro p h hp hh
  apply (Real.log_le_sub_one_of_pos (normal_pos hp hh)).trans
  rw [normal_identity hp hh, add_sub_cancel_left]
  obtain ⟨a, b⟩ := den_bounds hp hh
  have den : 1/4 ≤ (1-(1-p)*h)*(1+p*h) := by
    calc
      (1:ℝ)/4 = (1/2)*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul a b (by norm_num) (by linarith)
  have pos : 0 ≤ p*(1-p)*h^2 :=
    mul_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)) (sq_nonneg h)
  apply (div_le_iff₀ (by linarith : 0 < (1-(1-p)*h)*(1+p*h))).2
  linarith only [mul_le_mul_of_nonneg_left den pos]

def drift_stmt : Prop :=
  ∀ {p h}, inside p → legal h →
    (1-p)*h - 4*p*(1-p)*h^2 ≤ Real.log (update p h) - Real.log p

theorem drift : drift_stmt := by
  intro p h hp hh
  have d : 0 < 1-(1-p)*h := by linarith only [(den_bounds hp hh).1]
  unfold update
  rw [Real.log_div (div_pos hp.1 d).ne' (normal_pos hp hh).ne',
    Real.log_div hp.1.ne' d.ne']
  linarith only [Real.log_le_sub_one_of_pos d, log_normal hp hh]

def opposite_drift_stmt : Prop :=
  ∀ {p h}, inside p → legal h →
    -p*h - 4*p*(1-p)*h^2 ≤ Real.log (1-update p h) - Real.log (1-p)

theorem opposite_drift : opposite_drift_stmt := by
  intro p h hp hh
  have hm : legal (-h) := by
    obtain ⟨a,b⟩ := hh
    constructor <;> linarith
  rw [← next_flip hp hh]
  linarith only [drift (inside_flip hp) hm]

def coins (e p t : ℝ) (f : ℝ → ℝ) : ℝ :=
  mix (rate e p) (mix t (f (update p (jump e p))) (f (update p (-jump e p)))) (f p)

def prob (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1

def mix_le_stmt : Prop :=
  ∀ {t a b c d}, prob t → a ≤ c → b ≤ d → mix t a b ≤ mix t c d

theorem mix_le : mix_le_stmt := by
  intro t a b c d ht ha hb
  exact add_le_add (mul_le_mul_of_nonneg_left ha ht.1)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2))

def legal_both_stmt : Prop :=
  ∀ {e p}, stepSize e → inside p → legal (jump e p) ∧ legal (-jump e p)

theorem legal_both : legal_both_stmt := by
  intro e p he hp
  obtain ⟨a,b⟩ := bounded_jump he hp
  unfold legal
  constructor <;> constructor <;> linarith

def coins_mono_stmt : Prop :=
  ∀ {e p t : ℝ} {f g : ℝ → ℝ}, stepSize e → inside p → prob t →
    (∀ x, inside x → f x ≤ g x) → coins e p t f ≤ coins e p t g

theorem coins_mono : coins_mono_stmt := by
  intro e p t f g he hp ht h
  obtain ⟨a,b⟩ := legal_both he hp
  exact mix_le ⟨(rate_pos he hp).le, (rate_range he hp).2⟩
    (mix_le ht (h _ (next_inside hp a)) (h _ (next_inside hp b))) (h p hp)

def coins_linear_stmt : Prop :=
  ∀ (e p t a b : ℝ) (f : ℝ → ℝ),
    coins e p t (fun x => a + b*f x) = a + b*coins e p t f

theorem coins_linear : coins_linear_stmt := by
  intro e p t a b f
  unfold coins mix
  ring

def chance (g : ℝ) : ℝ := (1+g)/2
def signed (g : ℝ) : Prop := -1 ≤ g ∧ g ≤ 1

def chance_prob_stmt : Prop := ∀ {g}, signed g → prob (chance g)

theorem chance_prob : chance_prob_stmt := by
  rintro g ⟨a,b⟩
  unfold chance
  constructor <;> linarith

def jump_mean_stmt : Prop :=
  ∀ {e p}, stepSize e → inside p → ∀ g,
    rate e p * mix (chance g) (jump e p) (-jump e p) = e*g/2

theorem jump_mean : jump_mean_stmt := by
  intro e p he hp g
  have hr := rate_pos he hp
  unfold jump mix chance
  field_simp
  ring

def jump_cost_stmt : Prop :=
  ∀ {e p}, stepSize e → inside p →
    rate e p * (4*p*(1-p)*(jump e p)^2) ≤ e^2

theorem jump_cost : jump_cost_stmt := by
  intro e p he hp
  have hr := rate_pos he hp
  calc
    _ = e^2 * (p*(1-p)) / rate e p := by
      unfold jump
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ hr).2 (mul_le_mul_of_nonneg_left
      (rate_variance he hp) (sq_nonneg e))

def smoothing_stmt : Prop :=
  ∀ {e p g}, stepSize e → inside p → signed g → (p-played e p)*g ≤ e

theorem smoothing : smoothing_stmt := by
  rintro e p g ⟨he,_⟩ ⟨hp,hq⟩ ⟨ha,hb⟩
  have h : (p-1/2)*g ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hb hp.le,
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq.le)]
  unfold played
  linarith only [mul_le_mul_of_nonneg_left h he.le]

def conditional_log_stmt : Prop :=
  ∀ {p h t}, inside p → legal h → legal (-h) → prob t →
    Real.log p + (1-p)*mix t h (-h) - 4*p*(1-p)*h^2 ≤
      mix t (Real.log (update p h)) (Real.log (update p (-h)))

theorem conditional_log : conditional_log_stmt := by
  intro p h t hp hh hm ht
  have a := drift hp hh
  have b := drift hp hm
  have h1 := mul_le_mul_of_nonneg_left a ht.1
  have h2 := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ht.2)
  unfold mix
  linarith only [h1, h2]

def expected_log_stmt : Prop :=
  ∀ {e p g}, stepSize e → inside p → signed g →
    Real.log p + (1-p)*(e*g/2) - e^2 ≤ coins e p (chance g) Real.log

theorem expected_log : expected_log_stmt := by
  intro e p g he hp hg
  obtain ⟨a,b⟩ := legal_both he hp
  have h := mul_le_mul_of_nonneg_left
    (conditional_log hp a b (chance_prob hg)) (rate_pos he hp).le
  have hj := congrArg (fun v : ℝ => (1-p)*v) (jump_mean he hp g)
  dsimp only at hj
  unfold coins
  unfold mix at h hj ⊢
  linarith only [h, hj, jump_cost he hp]

def gap (e p g : ℝ) : ℝ := 2*(1-played e p)*g

def pay_one_stmt : Prop :=
  ∀ {e p g}, stepSize e → inside p → signed g →
    e*gap e p g ≤ 8*e^2 + 4*coins e p (chance g) Real.log - 4*Real.log p

theorem pay_one : pay_one_stmt := by
  intro e p g he hp hg
  have h := mul_le_mul_of_nonneg_left (smoothing he hp hg) he.1.le
  unfold gap
  linarith only [expected_log he hp hg, h, sq_nonneg e]

def regret (e : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | g :: gs, p => gap e p g + coins e p (chance g) (regret e gs)

def admissible (gs : List ℝ) : Prop := ∀ g ∈ gs, signed g

def horizon_stmt : Prop :=
  ∀ {e}, stepSize e → ∀ (gs : List ℝ), admissible gs → ∀ p, inside p →
    e * regret e gs p ≤ 8*e^2*(gs.length:ℝ) - 4*Real.log p

theorem horizon : horizon_stmt := by
  intro e he gs
  induction gs with
  | nil =>
    intro _ p hp
    simp only [regret, List.length_nil, Nat.cast_zero, mul_zero]
    linarith only [Real.log_nonpos hp.1.le hp.2.le]
  | cons g gs ih =>
    intro h p hp
    have hg := h g (by simp)
    have ht : admissible gs := by
      intro t hs
      exact h t (List.mem_cons_of_mem g hs)
    have a : ∀ x, inside x →
        0 + e*regret e gs x ≤ 8*e^2*(gs.length:ℝ) + (-4)*Real.log x := by
      intro x hx
      linarith only [ih ht x hx]
    have hc := coins_mono (f := fun x => 0 + e * regret e gs x)
      (g := fun x => 8*e^2*(gs.length:ℝ) + (-4)*Real.log x)
      he hp (chance_prob hg) a
    rw [coins_linear, coins_linear] at hc
    rw [regret, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [hc, pay_one he hp hg]

def start_inside_stmt : Prop := inside (1/2)

theorem start_inside : start_inside_stmt := by
  unfold start_inside_stmt inside
  norm_num

def half_log_stmt : Prop := -(Real.log (1/2)) ≤ 1

theorem half_log : half_log_stmt := by
  unfold half_log_stmt
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1/2 by norm_num)
  norm_num at h
  linarith

def normalized_stmt : Prop :=
  ∀ {e}, stepSize e → ∀ (gs : List ℝ), admissible gs →
    e*regret e gs (1/2) ≤ 8*e^2*(gs.length:ℝ)+4

theorem normalized : normalized_stmt := by
  intro e he gs hg
  have h : -(Real.log (1/2)) ≤ 1 := half_log
  linarith only [horizon he gs hg _ start_inside, h]

def step_choice_stmt : Prop :=
  ∀ {s : ℝ}, 1 ≤ s → stepSize (1/s)

theorem step_choice : step_choice_stmt := by
  intro s hs
  constructor
  · exact one_div_pos.mpr (by linarith)
  · exact (div_le_iff₀ (by linarith : 0 < s)).2 (by linarith)

def regret_root_stmt : Prop :=
  ∀ {s : ℝ}, 1 ≤ s → ∀ (gs : List ℝ), admissible gs → (gs.length:ℝ) ≤ s^2 →
    regret (1/s) gs (1/2) ≤ 12*s

theorem regret_root : regret_root_stmt := by
  intro s hs gs hg hl
  have h := normalized (step_choice hs) gs hg
  have ht : 0 < s := by linarith
  have h' : (1/s)^2 * (gs.length:ℝ) ≤ 1 := by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by positivity : 0 < s^2)).2 (by linarith)
  have hb : (1/s) * regret (1/s) gs (1/2) ≤ 12 := by
    linarith only [h,h']
  rw [div_mul_eq_mul_div, one_mul] at hb
  exact (div_le_iff₀ ht).mp hb

def reflection_stmt : Prop :=
  ∀ {e p}, stepSize e → inside p → ∀ g (f : ℝ → ℝ),
    coins e (1-p) (chance (-g)) (fun x => f (1-x)) = coins e p (chance g) f

theorem reflection : reflection_stmt := by
  intro e p he hp g f
  obtain ⟨a,b⟩ := legal_both he hp
  have hr : jump e (1-p) = jump e p := by
    unfold jump
    rw [rate_flip]
  have hf : update (1-p) (jump e p) = 1-update p (-jump e p) := by
    simpa only [neg_neg] using next_flip hp b
  unfold coins
  rw [rate_flip, hr, hf, next_flip hp a]
  simp only [sub_sub_cancel]
  unfold mix chance
  ring

def compare_loss_stmt : Prop :=
  ∀ e p g, gap e (1-p) (-g) = gap e p g - 2*g

theorem compare_loss : compare_loss_stmt := by
  intro e p g
  unfold gap
  rw [played_flip]
  ring

/-! ## The experiment with a hidden label -/

structure Row where
  high : ℕ
  low : ℕ
  positive : ℝ

def action (e p : ℝ) (x : Row) : ℕ :=
  if played e p ≤ 1-played e p then x.low else x.high

def trial (e p : ℝ) (x : Row) (f : ℕ → ℝ → ℝ) : ℝ :=
  mix (1/2)
    (mix x.positive (f x.high (update p (jump e p))) (f x.high (update p (-jump e p))))
    (mix x.positive (f x.low (update p (-jump e p))) (f x.low (update p (jump e p))))

def kernel (e p : ℝ) (x : Row) (f : ℕ → ℝ → ℝ) : ℝ :=
  mix (rate e p) (trial e p x f) (f (action e p x) p)

def hidden_kernel_stmt : Prop :=
  ∀ (e p : ℝ) (x : Row) (f : ℝ → ℝ),
    kernel e p x (fun _ => f) = coins e p (1/2) f

theorem hidden_kernel : hidden_kernel_stmt := by
  intro e p x f
  unfold kernel trial coins mix
  ring

def kernel_const_stmt : Prop :=
  ∀ (e p : ℝ) (x : Row) (c : ℝ), kernel e p x (fun _ _ => c) = c

theorem kernel_const : kernel_const_stmt := by
  intro e p x c
  unfold kernel trial mix
  ring

def marginal_stmt : Prop :=
  ∀ (e p : ℝ) (x : Row) (f : ℕ → ℝ),
    kernel e p x (fun k _ => f k) = mix (played e p) (f x.high) (f x.low)

theorem marginal : marginal_stmt := by
  intro e p x f
  unfold kernel trial rate action mix
  by_cases h : played e p ≤ 1-played e p
  · rw [if_pos h, min_eq_left h]
    ring
  · rw [if_neg h, min_eq_right (le_of_not_ge h)]
    ring

def readTape (e : ℝ) : List Row → ℝ → (List ℕ → ℝ) → ℝ
  | [], _, f => f []
  | x :: xs, p, f => kernel e p x (fun k y => readTape e xs y (fun ks => f (k :: ks)))

def mask (e : ℝ) (x : Row) (tail : List Row) :
    List Row → ℝ → (List ℕ → ℝ) → ℝ
  | [], p, f => kernel e p x (fun _ y => readTape e tail y f)
  | w :: ws, p, f => kernel e p w (fun k y =>
      mask e x tail ws y (fun ks => f (k :: ks)))

def joint_zero_stmt : Prop :=
  ∀ (e : ℝ) (x z : Row) (tail prior : List Row) (p : ℝ) (f : List ℕ → ℝ),
    mask e x tail prior p f = mask e z tail prior p f

theorem joint_zero : joint_zero_stmt := by
  intro e x z tail prior
  induction prior with
  | nil =>
    intro p f
    exact (hidden_kernel e p x (fun y => readTape e tail y f)).trans
      (hidden_kernel e p z (fun y => readTape e tail y f)).symm
  | cons w ws ih =>
    intro p f
    simp only [mask, ih]

def twoRows (e p a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  let plus := f (update p (jump e p))
  let minus := f (update p (-jump e p))
  mix (rate e p)
    (mix (1/2) (mix a plus minus) (mix b minus plus))
    (f p)

def stochastic_step_stmt : Prop :=
  ∀ (e p a b : ℝ) (f : ℝ → ℝ),
    twoRows e p a b f = coins e p (chance (a-b)) f

theorem stochastic_step : stochastic_step_stmt := by
  intro e p a b f
  unfold twoRows coins chance mix
  ring

def mean_regret_stmt : Prop :=
  ∀ e p a b : ℝ, (2*a-1) - mix (played e p) (2*a-1) (2*b-1) = gap e p (a-b)

theorem mean_regret : mean_regret_stmt := by
  intro e p a b
  unfold mix gap
  ring

def rate_gap_stmt : Prop :=
  ∀ {a b}, prob a → prob b → signed (a-b)

theorem rate_gap : rate_gap_stmt := by
  rintro a b ⟨ha, ha'⟩ ⟨hb,hb'⟩
  constructor <;> linarith

def responses (e : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (a,b) :: xs, p => (2*a-1) - mix (played e p) (2*a-1) (2*b-1) +
      twoRows e p a b (responses e xs)

def gaps (xs : List (ℝ × ℝ)) : List ℝ := xs.map (fun x => x.1-x.2)

def responses_reduce_stmt : Prop :=
  ∀ e xs, responses e xs = regret e (gaps xs)

theorem responses_reduce : responses_reduce_stmt := by
  intro e xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    funext p
    rw [responses, mean_regret, stochastic_step, ih]
    rfl

def valid (xs : List (ℝ × ℝ)) : Prop :=
  ∀ x ∈ xs, prob x.1 ∧ prob x.2

def valid_gaps_stmt : Prop := ∀ {xs}, valid xs → admissible (gaps xs)

theorem valid_gaps : valid_gaps_stmt := by
  intro xs hx g hg
  obtain ⟨x,h, rfl⟩ := List.mem_map.mp hg
  exact rate_gap (hx x h).1 (hx x h).2

def policy_bound_stmt : Prop :=
  ∀ {s : ℝ}, 1 ≤ s → ∀ xs, valid xs → (xs.length:ℝ) ≤ s^2 →
    responses (1/s) xs (1/2) ≤ 12*s

theorem policy_bound : policy_bound_stmt := by
  intro s hs xs hx hl
  rw [responses_reduce]
  exact regret_root hs _ (valid_gaps hx) (by simpa only [gaps, List.length_map] using hl)

def switched (xs : List (ℝ × ℝ)) : List (ℝ × ℝ) := xs.map Prod.swap

def switch_cost_stmt : Prop :=
  ∀ {e}, stepSize e → ∀ xs, valid xs → ∀ p, inside p →
    responses e (switched xs) (1-p) =
    responses e xs p - 2*(gaps xs).sum

theorem switch_cost : switch_cost_stmt := by
  intro e he xs
  induction xs with
  | nil =>
    intro _ p _
    simp [switched, responses, gaps]
  | cons x xs ih =>
    intro hv p hp
    obtain ⟨a,b⟩ := x
    have ht : valid xs := fun z hz => hv z (List.mem_cons_of_mem _ hz)
    have hw : ∀ y, inside y →
        responses e (switched xs) y = -2*(gaps xs).sum + 1*responses e xs (1-y) := by
      intro y hy
      have t := ih ht (1-y) (inside_flip hy)
      rw [sub_sub_cancel] at t
      linarith only [t]
    have hg := hv (a,b) (by simp)
    have ht' := chance_prob (rate_gap hg.2 hg.1)
    let f := responses e (switched xs)
    let g := fun y => -2*(gaps xs).sum + 1*responses e xs (1-y)
    have hco : coins e (1-p) (chance (b-a)) f = coins e (1-p) (chance (b-a)) g := by
      exact le_antisymm
        (coins_mono he (inside_flip hp) ht' (fun y hy => (hw y hy).le))
        (coins_mono he (inside_flip hp) ht' (fun y hy => (hw y hy).ge))
    change responses e ((b,a) :: switched xs) (1-p) = _
    dsimp only [f, g] at hco
    rw [responses, responses, mean_regret, mean_regret, stochastic_step, stochastic_step, hco]
    rw [show b-a = -(a-b) by ring, compare_loss]
    rw [coins_linear e (1-p) (chance (-(a-b))) _ _ (fun y => responses e xs (1-y))]
    rw [reflection he hp (a-b) (responses e xs)]
    simp only [gaps, List.map_cons, List.sum_cons]
    ring

def valid_swap_stmt : Prop := ∀ {xs}, valid xs → valid (switched xs)

theorem valid_swap : valid_swap_stmt := by
  intro xs hv y hy
  obtain ⟨x, h, rfl⟩ := List.mem_map.mp hy
  exact ⟨(hv x h).2, (hv x h).1⟩

def both_policies_stmt : Prop :=
  ∀ {s : ℝ}, 1 ≤ s → ∀ xs, valid xs → (xs.length:ℝ) ≤ s^2 →
    max (responses (1/s) xs (1/2))
      (responses (1/s) xs (1/2) - 2*(gaps xs).sum) ≤ 12*s

theorem both_policies : both_policies_stmt := by
  intro s hs xs hv hl
  refine max_le (policy_bound hs xs hv hl) ?_
  rw [← switch_cost (step_choice hs) xs hv _ start_inside]
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  exact policy_bound hs _ (valid_swap hv) (by simpa only [switched, List.length_map] using hl)

/-!
The sequence a j is a probability of playing the positive arm.
The index j counts the number of earlier rows replaced. The privacy
factor b is multiplicative and d is the probability slack per row.
-/

def neighbor (b d : ℝ) (a : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i ≤ n, prob (a i)) ∧ ∀ i < n, a (i+1) ≤ b*a i + d

def factor_pos_stmt : Prop :=
  ∀ {b : ℝ}, 1 ≤ b → ∀ n : ℕ, 1 ≤ b^n

theorem factor_pos : factor_pos_stmt := by
  intro b h n
  exact one_le_pow₀ h

def chain_stmt : Prop :=
  ∀ {b d : ℝ} {a : ℕ → ℝ} {n : ℕ}, 1 ≤ b → 0 ≤ d → neighbor b d a n →
    a n ≤ b^n * (a 0 + n*d)

theorem chain : chain_stmt := by
  intro b d a n hb hd
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have ht : neighbor b d a n :=
      ⟨fun i hi => h.1 i (Nat.le_succ_of_le hi),
        fun i hi => h.2 i (Nat.lt_succ_of_lt hi)⟩
    have x := mul_le_mul_of_nonneg_left (ih ht) (show 0 ≤ b by linarith)
    have y := mul_le_mul_of_nonneg_right (factor_pos hb (n+1)) hd
    rw [pow_succ] at y ⊢
    rw [Nat.cast_succ]
    linarith only [x, y, h.2 n (Nat.lt_succ_self n)]

def per_round_stmt : Prop :=
  ∀ {b d : ℝ} {a : ℕ → ℝ} {n : ℕ}, 1 ≤ b → 0 ≤ d → neighbor b d a n →
    b^n ≤ 4 → (n:ℝ)*d ≤ 1/8 → 1/8 ≤ (1-a n) + a 0

theorem per_round : per_round_stmt := by
  intro b d a n hb hd h hf hl
  have z := (h.1 0 (Nat.zero_le _)).1
  have y := mul_le_mul_of_nonneg_right hf
    (show 0 ≤ a 0 + (n:ℝ)*d by positivity)
  linarith only [chain hb hd h, (h.1 n le_rfl).2, y, hl]

def costs (n : ℕ) (p : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ((1-p i i) + p i 0)

def histories (n : ℕ) (b d : ℝ) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < n, neighbor b d (p i) i

def table_lower_stmt : Prop :=
  ∀ (n : ℕ) (b d : ℝ) (p : ℕ → ℕ → ℝ), 1 ≤ b → 0 ≤ d → b^n ≤ 4 →
    (n:ℝ)*d ≤ 1/8 → histories n b d p → (n:ℝ)/8 ≤ costs n p

theorem table_lower : table_lower_stmt := by
  intro n b d p hb hd hf hl hc
  have h : ∀ i ∈ range n, (1:ℝ)/8 ≤ (1-p i i) + p i 0 := by
    intro i hi
    have hi' := mem_range.mp hi
    apply per_round hb hd (hc i hi')
    · exact (pow_le_pow_right₀ hb hi'.le).trans hf
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi'.le) hd).trans hl
  have z := Finset.sum_le_sum h
  simp only [sum_const, card_range, nsmul_eq_mul] at z
  unfold costs
  linarith only [z]

def no_slack_stmt : Prop :=
  ∀ {a : ℕ → ℝ} {n}, neighbor 1 0 a n → 1 ≤ (1-a n) + a 0

theorem no_slack : no_slack_stmt := by
  intro a n h
  have ht := chain le_rfl le_rfl h
  simp only [one_pow, mul_zero, add_zero, one_mul] at ht
  linarith only [ht]

def table_zero_stmt : Prop :=
  ∀ (n : ℕ) (p : ℕ → ℕ → ℝ), histories n 1 0 p → (n:ℝ) ≤ costs n p

theorem table_zero : table_zero_stmt := by
  intro n p hc
  have h : ∀ i ∈ range n, (1:ℝ) ≤ (1-p i i) + p i 0 :=
    fun i hi => no_slack (hc i (mem_range.mp hi))
  unfold costs
  simpa using Finset.sum_le_sum h

def flat (t : ℕ) (_i _j : ℕ) : ℝ := 1/((t:ℝ)+1)

def flat_legal_stmt : Prop := ∀ t n : ℕ, histories n 1 0 (flat t)

theorem flat_legal : flat_legal_stmt := by
  intro t n i _
  constructor
  · intro j _
    unfold prob flat
    constructor
    · positivity
    · exact (div_le_iff₀ (by positivity : (0:ℝ) < (t:ℝ)+1)).2 (by simp)
  · intro j _
    simp [flat]

def two_experiments_stmt : Prop :=
  (∀ (e : ℝ) (x z : Row) (tail prior : List Row) (p : ℝ) (f : List ℕ → ℝ),
    mask e x tail prior p f = mask e z tail prior p f) ∧
  (∀ {s : ℝ}, 1 ≤ s → ∀ xs, valid xs → (xs.length:ℝ) ≤ s^2 →
    max (responses (1/s) xs (1/2))
      (responses (1/s) xs (1/2) - 2*(gaps xs).sum) ≤ 12*s) ∧
  (∀ (n : ℕ) (b d : ℝ) (p : ℕ → ℕ → ℝ), 1 ≤ b → 0 ≤ d → b^n ≤ 4 →
    (n:ℝ)*d ≤ 1/8 → histories n b d p → (n:ℝ)/8 ≤ costs n p)

theorem two_experiments : two_experiments_stmt := by
  exact ⟨joint_zero, both_policies, table_lower⟩

def flat_tight_stmt : Prop :=
  ∀ t n : ℕ, histories n 1 0 (flat t) ∧ costs n (flat t) = (n:ℝ)

theorem flat_tight : flat_tight_stmt := by
  intro t n
  refine ⟨flat_legal t n, ?_⟩
  simp [costs, flat]

/-! ## The reference experiment and its quadratic test -/

def closeEvent (p q d : ℝ) : Prop := p ≤ q + d ∧ q ≤ p + d

def fixed_reference_stmt : Prop :=
  ∀ {p q r d : ℝ}, closeEvent p r (d/2) → closeEvent q r (d/2) →
    closeEvent p q d

theorem fixed_reference : fixed_reference_stmt := by
  rintro p q r d ⟨h1,h2⟩ ⟨h3,h4⟩
  constructor <;> linarith

def replacement_stmt : Prop :=
  ∀ {p q u v r d : ℝ},
    0 ≤ p-u → p-u ≤ d/2 → 0 ≤ r-u → r-u ≤ d/2 →
    0 ≤ q-v → q-v ≤ d/2 → 0 ≤ r-v → r-v ≤ d/2 → closeEvent p q d

theorem replacement : replacement_stmt := by
  intro p q u v r d hp hp' hu hu' hq hq' hv hv'
  apply fixed_reference (r := r)
  · constructor <;> linarith
  · constructor <;> linarith

def direction_fee_stmt : Prop :=
  ∀ {z : ℝ}, 0 ≤ z → z - 8 ≤ z^2 / (8+z)

theorem direction_fee : direction_fee_stmt := by
  intro z hz
  apply (le_div_iff₀ (by linarith : 0 < 8+z)).2
  nlinarith

def center_stmt : Prop :=
  ∀ {p r a b : ℝ}, mix p (a-mix p a b) (b-mix p a b) * r = 0

theorem center : center_stmt := by
  intro p r a b
  unfold mix
  ring

def contrast_stmt : Prop :=
  ∀ p a b : ℝ, mix p ((a-mix p a b)*a) ((b-mix p a b)*b) =
    p*(1-p)*(a-b)^2

theorem contrast : contrast_stmt := by
  intro p a b
  unfold mix
  ring

def squared_contrast_stmt : Prop :=
  ∀ p a b : ℝ, mix p ((a-mix p a b)^2) ((b-mix p a b)^2) =
    p*(1-p)*(a-b)^2

theorem squared_contrast : squared_contrast_stmt := by
  intro p a b
  unfold mix
  ring

def detectable_stmt : Prop :=
  ∀ {u m diag cross err t : ℝ},
    0 ≤ t → u-8 ≤ m → diag ≤ u/8 → -(m/4)-t ≤ cross → -t ≤ err →
    m-diag+cross+err ≤ t → u ≤ 10+5*t

theorem detectable : detectable_stmt := by
  intro u m diag cross err t ht a b c d f
  linarith

/-! ## The loss on the missed positions -/

def few (hit : Finset ℕ) (n : ℕ) : Prop := hit.card ≤ n

def missed_stmt : Prop :=
  ∀ (good hit : Finset ℕ) (n : ℕ), few hit n →
    good.card ≤ (good \ hit).card + n

theorem missed : missed_stmt := by
  intro good hit n h
  have hsub : good ⊆ good \ hit ∪ hit := by
    intro i hi
    by_cases a : i ∈ hit
    · exact mem_union.mpr (Or.inr a)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hi,a⟩))
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) h))

def missed_cost_stmt : Prop :=
  ∀ (good hit : Finset ℕ) (n : ℕ), few hit n → ∀ {v : ℝ}, 0 ≤ v →
    ∀ f : ℕ → ℝ, (∀ i ∈ good \ hit, v ≤ f i) →
      ((good.card:ℝ) - n) * v ≤ ∑ i ∈ good \ hit, f i

theorem missed_cost : missed_cost_stmt := by
  intro good hit n hh v hv f hf
  have h : (good.card:ℝ) ≤ ((good \ hit).card:ℝ) + n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (missed good hit n hh)
  calc
    _ ≤ ((good \ hit).card:ℝ) * v := mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add.mpr h) hv
    _ = ∑ _i ∈ good \ hit, v := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hf

def transfer_event_stmt : Prop :=
  ∀ (n : ℕ) (p q : ℕ → ℝ) (s : Finset ℕ),
    s ⊆ range n → (∀ i ∈ range n, 0 ≤ q i) →
    (∀ i ∈ s, 98/100*p i ≤ q i) →
    98/100 ≤ ∑ i ∈ s, p i → 95/100 ≤ ∑ i ∈ range n, q i

theorem transfer_event : transfer_event_stmt := by
  intro n p q s hs hq h hp
  have ht := sum_le_sum h
  rw [← mul_sum] at ht
  have hx := sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hq i hi)
  linarith only [hp,ht,hx]

/-! ## The capped weight in the private design -/

def weight (a u z : ℝ) : ℝ := min 1 (min (a/u) (a/(z*u^2)))

def weight_positive_stmt : Prop :=
  ∀ {a u z : ℝ}, 0 < a → 0 < u → 0 < z → 0 < weight a u z

theorem weight_positive : weight_positive_stmt := by
  intro a u z ha hu hz
  unfold weight
  positivity

def caps_stmt : Prop :=
  ∀ {a u z : ℝ}, 0 < u → 0 < z →
    weight a u z ≤ 1 ∧ weight a u z * u ≤ a ∧ weight a u z * (z*u^2) ≤ a

theorem caps : caps_stmt := by
  intro a u z hu hz
  have h : weight a u z ≤ min (a/u) (a/(z*u^2)) := min_le_right _ _
  exact ⟨min_le_left _ _, (le_div_iff₀ hu).mp (h.trans (min_le_left _ _)),
    (le_div_iff₀ (by positivity : 0 < z*u^2)).mp (h.trans (min_le_right _ _))⟩

def charge_stmt : Prop :=
  ∀ {a u z : ℝ}, 0 < u → 0 < z →
    weight a u z * u^2 = min (u^2) (min (a*u) (a/z))

theorem charge : charge_stmt := by
  intro a u z hu hz
  unfold weight
  have hh : 0 ≤ u^2 := sq_nonneg _
  have hu1 : a/u * u^2 = a*u := by field_simp
  have hu2 : a/(z*u^2) * u^2 = a/z := by field_simp
  have dist : ∀ x y : ℝ, min x y * u^2 = min (x*u^2) (y*u^2) := by
    intro x y
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h hh)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h hh)]
  rw [dist, dist, one_mul, hu1, hu2]

def capped_interval_stmt : Prop :=
  ∀ {a u z v : ℝ}, 0 < a → 0 < u → 0 < z → 0 ≤ v → v^2 ≤ 2*u^2 →
    z*weight a u z*v^2 ≤ 2*a ∧ weight a u z*v ≤ 2*a

theorem capped_interval : capped_interval_stmt := by
  intro a u z v ha hu hz hv h
  have hw := weight_positive ha hu hz
  obtain ⟨_,hc,hd⟩ := caps (a := a) hu hz
  have hv' : v ≤ 2*u := by nlinarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h (mul_pos hz hw).le, hd]
  · linarith only [mul_le_mul_of_nonneg_left hv' hw.le, hc]

def asymmetric_noise_stmt : Prop :=
  ∀ {a u z v s : ℝ}, 0 < a → 0 < u → 0 < z → 0 ≤ v →
    v^2 ≤ 2*u^2 → s^2 ≤ z^2*v^2+1 → weight a u z * v * s ≤ 4*a

theorem asymmetric_noise : asymmetric_noise_stmt := by
  intro a u z v s ha hu hz hv h hs
  obtain ⟨hl,hr⟩ := capped_interval ha hu hz hv h
  have h0 : s ≤ z*v+1 := by
    have hx := mul_nonneg hz.le hv
    by_contra! hk
    have hm := mul_pos (show 0 < s-(z*v+1) by linarith)
      (show 0 < s+(z*v+1) by linarith)
    linarith only [hm, hs, hx]
  have h1 := mul_le_mul_of_nonneg_left h0
    (mul_nonneg (weight_positive ha hu hz).le hv)
  linarith only [hl,hr,h1]

def leverage_stmt : Prop :=
  ∀ {a u z t : ℝ}, 0 ≤ a → 0 < u → 0 < z → 0 ≤ t → t ≤ u →
    min (t^2) (min (a*t) (a/z)) ≤ weight a u z * u^2

theorem leverage : leverage_stmt := by
  intro a u z t ha hu hz ht he
  rw [charge hu hz]
  exact min_le_min (by nlinarith) (min_le_min (mul_le_mul_of_nonneg_left he ha) le_rfl)

def budget_stmt : Prop :=
  ∀ {a z t C : ℝ} {n : ℕ} {u : ℕ → ℝ},
    0 ≤ a → 0 < z → 0 ≤ t → (∀ i < n, 0 < u i ∧ t ≤ u i) →
    (∑ i ∈ range n, weight a (u i) z * (u i)^2) ≤ C →
      n * min (t^2) (min (a*t) (a/z)) ≤ C

theorem budget : budget_stmt := by
  intro a z t C n u ha hz ht h hc
  have w : ∀ i ∈ range n, min (t^2) (min (a*t) (a/z)) ≤
      weight a (u i) z * (u i)^2 := by
    intro i hi
    exact leverage ha (h i (mem_range.mp hi)).1 hz ht (h i (mem_range.mp hi)).2
  have hh := (sum_le_sum w).trans hc
  simpa only [sum_const, card_range, nsmul_eq_mul] using hh

def log_charge_stmt : Prop :=
  ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → x/2 ≤ Real.log (1+x)

theorem log_charge : log_charge_stmt := by
  intro x hx hy
  have h : 0 < 1+x := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos h)
  rw [le_sub_comm, inv_eq_one_div]
  apply (div_le_iff₀ h).mpr
  nlinarith

def contraction_stmt : Prop :=
  ∀ {n : ℕ} {cost : ℕ → ℝ} {t : ℝ},
    (∀ i < n, cost (i+1) ≤ cost i/2 + t) →
    cost n ≤ (cost 0 - 2*t)*(1/2)^n + 2*t

theorem contraction : contraction_stmt := by
  intro n cost t
  induction n with
  | zero =>
    intro _
    rw [pow_zero]
    linarith
  | succ n ih =>
    intro h
    have a := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [pow_succ]
    linarith only [a, h n (Nat.lt_succ_self n)]

end

end JointTape

-- Public statement comparisons and dependency reports.
example : JointTape.played_flip_stmt := JointTape.played_flip
#print axioms JointTape.played_flip
example : JointTape.inside_flip_stmt := JointTape.inside_flip
#print axioms JointTape.inside_flip
example : JointTape.rate_flip_stmt := JointTape.rate_flip
#print axioms JointTape.rate_flip
example : JointTape.rate_range_stmt := JointTape.rate_range
#print axioms JointTape.rate_range
example : JointTape.rate_pos_stmt := JointTape.rate_pos
#print axioms JointTape.rate_pos
example : JointTape.bounded_jump_stmt := JointTape.bounded_jump
#print axioms JointTape.bounded_jump
example : JointTape.rate_variance_stmt := JointTape.rate_variance
#print axioms JointTape.rate_variance
example : JointTape.den_bounds_stmt := JointTape.den_bounds
#print axioms JointTape.den_bounds
example : JointTape.normal_pos_stmt := JointTape.normal_pos
#print axioms JointTape.normal_pos
example : JointTape.next_inside_stmt := JointTape.next_inside
#print axioms JointTape.next_inside
example : JointTape.normal_flip_stmt := JointTape.normal_flip
#print axioms JointTape.normal_flip
example : JointTape.next_flip_stmt := JointTape.next_flip
#print axioms JointTape.next_flip
example : JointTape.next_zero_stmt := JointTape.next_zero
#print axioms JointTape.next_zero
example : JointTape.normal_identity_stmt := JointTape.normal_identity
#print axioms JointTape.normal_identity
example : JointTape.log_normal_stmt := JointTape.log_normal
#print axioms JointTape.log_normal
example : JointTape.drift_stmt := JointTape.drift
#print axioms JointTape.drift
example : JointTape.opposite_drift_stmt := JointTape.opposite_drift
#print axioms JointTape.opposite_drift
example : JointTape.mix_le_stmt := JointTape.mix_le
#print axioms JointTape.mix_le
example : JointTape.legal_both_stmt := JointTape.legal_both
#print axioms JointTape.legal_both
example : JointTape.coins_mono_stmt := JointTape.coins_mono
#print axioms JointTape.coins_mono
example : JointTape.coins_linear_stmt := JointTape.coins_linear
#print axioms JointTape.coins_linear
example : JointTape.chance_prob_stmt := JointTape.chance_prob
#print axioms JointTape.chance_prob
example : JointTape.jump_mean_stmt := JointTape.jump_mean
#print axioms JointTape.jump_mean
example : JointTape.jump_cost_stmt := JointTape.jump_cost
#print axioms JointTape.jump_cost
example : JointTape.smoothing_stmt := JointTape.smoothing
#print axioms JointTape.smoothing
example : JointTape.conditional_log_stmt := JointTape.conditional_log
#print axioms JointTape.conditional_log
example : JointTape.expected_log_stmt := JointTape.expected_log
#print axioms JointTape.expected_log
example : JointTape.pay_one_stmt := JointTape.pay_one
#print axioms JointTape.pay_one
example : JointTape.horizon_stmt := JointTape.horizon
#print axioms JointTape.horizon
example : JointTape.start_inside_stmt := JointTape.start_inside
#print axioms JointTape.start_inside
example : JointTape.half_log_stmt := JointTape.half_log
#print axioms JointTape.half_log
example : JointTape.normalized_stmt := JointTape.normalized
#print axioms JointTape.normalized
example : JointTape.step_choice_stmt := JointTape.step_choice
#print axioms JointTape.step_choice
example : JointTape.regret_root_stmt := JointTape.regret_root
#print axioms JointTape.regret_root
example : JointTape.reflection_stmt := JointTape.reflection
#print axioms JointTape.reflection
example : JointTape.compare_loss_stmt := JointTape.compare_loss
#print axioms JointTape.compare_loss
example : JointTape.hidden_kernel_stmt := JointTape.hidden_kernel
#print axioms JointTape.hidden_kernel
example : JointTape.kernel_const_stmt := JointTape.kernel_const
#print axioms JointTape.kernel_const
example : JointTape.marginal_stmt := JointTape.marginal
#print axioms JointTape.marginal
example : JointTape.joint_zero_stmt := JointTape.joint_zero
#print axioms JointTape.joint_zero
example : JointTape.stochastic_step_stmt := JointTape.stochastic_step
#print axioms JointTape.stochastic_step
example : JointTape.mean_regret_stmt := JointTape.mean_regret
#print axioms JointTape.mean_regret
example : JointTape.rate_gap_stmt := JointTape.rate_gap
#print axioms JointTape.rate_gap
example : JointTape.responses_reduce_stmt := JointTape.responses_reduce
#print axioms JointTape.responses_reduce
example : JointTape.valid_gaps_stmt := JointTape.valid_gaps
#print axioms JointTape.valid_gaps
example : JointTape.policy_bound_stmt := JointTape.policy_bound
#print axioms JointTape.policy_bound
example : JointTape.switch_cost_stmt := JointTape.switch_cost
#print axioms JointTape.switch_cost
example : JointTape.valid_swap_stmt := JointTape.valid_swap
#print axioms JointTape.valid_swap
example : JointTape.both_policies_stmt := JointTape.both_policies
#print axioms JointTape.both_policies
example : JointTape.factor_pos_stmt := JointTape.factor_pos
#print axioms JointTape.factor_pos
example : JointTape.chain_stmt := JointTape.chain
#print axioms JointTape.chain
example : JointTape.per_round_stmt := JointTape.per_round
#print axioms JointTape.per_round
example : JointTape.table_lower_stmt := JointTape.table_lower
#print axioms JointTape.table_lower
example : JointTape.no_slack_stmt := JointTape.no_slack
#print axioms JointTape.no_slack
example : JointTape.table_zero_stmt := JointTape.table_zero
#print axioms JointTape.table_zero
example : JointTape.flat_legal_stmt := JointTape.flat_legal
#print axioms JointTape.flat_legal
example : JointTape.two_experiments_stmt := JointTape.two_experiments
#print axioms JointTape.two_experiments
example : JointTape.flat_tight_stmt := JointTape.flat_tight
#print axioms JointTape.flat_tight
example : JointTape.fixed_reference_stmt := JointTape.fixed_reference
#print axioms JointTape.fixed_reference
example : JointTape.replacement_stmt := JointTape.replacement
#print axioms JointTape.replacement
example : JointTape.direction_fee_stmt := JointTape.direction_fee
#print axioms JointTape.direction_fee
example : JointTape.center_stmt := JointTape.center
#print axioms JointTape.center
example : JointTape.contrast_stmt := JointTape.contrast
#print axioms JointTape.contrast
example : JointTape.squared_contrast_stmt := JointTape.squared_contrast
#print axioms JointTape.squared_contrast
example : JointTape.detectable_stmt := JointTape.detectable
#print axioms JointTape.detectable
example : JointTape.missed_stmt := JointTape.missed
#print axioms JointTape.missed
example : JointTape.missed_cost_stmt := JointTape.missed_cost
#print axioms JointTape.missed_cost
example : JointTape.transfer_event_stmt := JointTape.transfer_event
#print axioms JointTape.transfer_event
example : JointTape.weight_positive_stmt := JointTape.weight_positive
#print axioms JointTape.weight_positive
example : JointTape.caps_stmt := JointTape.caps
#print axioms JointTape.caps
example : JointTape.charge_stmt := JointTape.charge
#print axioms JointTape.charge
example : JointTape.capped_interval_stmt := JointTape.capped_interval
#print axioms JointTape.capped_interval
example : JointTape.asymmetric_noise_stmt := JointTape.asymmetric_noise
#print axioms JointTape.asymmetric_noise
example : JointTape.leverage_stmt := JointTape.leverage
#print axioms JointTape.leverage
example : JointTape.budget_stmt := JointTape.budget
#print axioms JointTape.budget
example : JointTape.log_charge_stmt := JointTape.log_charge
#print axioms JointTape.log_charge
example : JointTape.contraction_stmt := JointTape.contraction
#print axioms JointTape.contraction

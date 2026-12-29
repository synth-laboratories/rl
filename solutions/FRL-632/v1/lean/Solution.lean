import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safe exploration with two price certificates

A point carries a policy's cost excess, reward and upper quote for the excess.
Values include all internal policy coins. A lottery is evaluated before its
component is drawn. A book keeps the two endpoints and their saved points.
The lower point is ignored until it has a positive quote.
-/

open Finset
namespace SafePrices
noncomputable section

structure Point where
  cost : ℝ
  reward : ℝ
  quote : ℝ

structure Book where
  low : ℝ
  high : ℝ
  left : Point
  right : Point

def Saved (V z : ℝ) (p : Point) : Prop :=
  p.cost ≤ p.quote ∧ V + z * p.quote ≤ p.reward

def Width (b : Book) := b.high - b.low
def Mid (b : Book) := (b.low + b.high) / 2

structure Valid (V M : ℝ) (b : Book) : Prop where
  base : 0 ≤ b.low
  order : b.low ≤ b.high
  cap : b.high ≤ M
  lower : (b.low = 0 ∧ b.left.quote = 0) ∨
    (0 < b.left.quote ∧ Saved V b.low b.left)
  upper : b.right.quote < 0 ∧ Saved V b.high b.right

def Empty : Point := ⟨0, 0, 0⟩

def start (M g c r : ℝ) : Book := ⟨0, M, Empty, ⟨c, r, -g⟩⟩

def margin_stmt : Prop :=
  ∀ {ζ c g w : ℝ}, c = -ζ → c ≤ -g → -g ≤ c + 2 * w → w ≤ g →
  g ≤ ζ ∧ ζ ≤ 3 * g

theorem margin : margin_stmt := by
  intro ζ c g w he hc hu hw
  constructor <;> linarith

def margin_passes_stmt : Prop :=
  ∀ {ζ c u w : ℝ}, c = -ζ → u ≤ c + 2 * w → 3 * w ≤ ζ → w ≤ -u

theorem margin_passes : margin_passes_stmt := by
  intro ζ c u w he hu hw
  linarith

def price_cap_stmt : Prop :=
  ∀ {H ζ g : ℝ}, 0 < H → 0 < g → 0 < ζ → ζ ≤ 3 * g →
  H / g ≤ 3 * H / ζ

theorem price_cap : price_cap_stmt := by
  intro H ζ g hh hg hz h
  rw [div_le_div_iff₀ hg hz]
  linarith [mul_le_mul_of_nonneg_left h hh.le]

def initial_account_stmt : Prop :=
  ∀ {V H g c r : ℝ}, 0 ≤ H → V ≤ H → 0 < g → c ≤ -g → 0 ≤ r →
    Valid V (H/g) (start (H/g) g c r)

theorem initial_account : initial_account_stmt := by
  intro V H g c r hh hv hg hc hr
  refine ⟨le_rfl, div_nonneg hh hg.le, le_rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
  refine ⟨neg_neg_of_pos hg, hc, ?_⟩
  change V + H / g * -g ≤ r
  rw [mul_neg, div_mul_cancel₀ _ hg.ne']
  linarith

def geometry_stmt : Prop :=
  ∀ {V M : ℝ} {b : Book}, Valid V M b →
    0 ≤ Width b ∧ 0 ≤ Mid b ∧ Mid b ≤ M ∧ 0 ≤ M

theorem geometry : geometry_stmt := by
  intro V M b hb
  unfold Width Mid
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hb.base, hb.order, hb.cap]

def F (z : ℝ) (p : Point) : ℝ := p.reward - z * p.cost
def gap (b : Book) (U : ℝ) (p : Point) := U - F (Mid b) p

structure Accurate (V : ℝ) (b : Book) (p : Point) (U R w : ℝ) : Prop where
  upper : V ≤ U
  price : F (Mid b) p ≤ U
  cost : p.cost ≤ p.quote
  over : p.quote ≤ p.cost + 2 * w
  reward : R ≤ p.reward
  under : p.reward ≤ R + 2 * w

def Test (b : Book) (p : Point) (U R : ℝ) : Prop :=
  U + Mid b * p.quote - Width b / 4 * |p.quote| ≤ R

def keepLeft (b : Book) (p : Point) : Book :=
  ⟨b.low + Width b / 4, b.high, p, b.right⟩

def keepRight (b : Book) (p : Point) : Book :=
  ⟨b.low, b.high - Width b / 4, b.left, p⟩

def accurate_sign_stmt : Prop :=
  ∀ {V U R w : ℝ} {b : Book} {p : Point}, Accurate V b p U R w →
    0 ≤ w ∧ 0 ≤ gap b U p

theorem accurate_sign : accurate_sign_stmt := by
  intro V U R w b p ha
  exact ⟨by linarith [ha.reward, ha.under], sub_nonneg.mpr ha.price⟩

def left_quote_stmt : Prop :=
  ∀ {b : Book} {p : Point}, 0 < p.quote →
    Mid b * p.quote - Width b / 4 * |p.quote| = (keepLeft b p).low * p.quote

theorem left_quote : left_quote_stmt := by
  intro b p hp
  rw [abs_of_pos hp]
  dsimp only [Mid, keepLeft, Width]
  ring

def right_quote_stmt : Prop :=
  ∀ {b : Book} {p : Point}, p.quote < 0 →
    Mid b * p.quote - Width b / 4 * |p.quote| = (keepRight b p).high * p.quote

theorem right_quote : right_quote_stmt := by
  intro b p hp
  rw [abs_of_neg hp]
  dsimp only [Mid, keepRight, Width]
  ring

def save_left_stmt : Prop :=
  ∀ {V M U R w : ℝ} {b : Book} {p : Point},
    Valid V M b → Accurate V b p U R w → Test b p U R → 0 < p.quote →
    Valid V M (keepLeft b p) ∧ Width (keepLeft b p) = 3/4 * Width b

theorem save_left : save_left_stmt := by
  intro V M U R w b p hb ha ht hp
  have hr : V + (keepLeft b p).low * p.quote ≤ p.reward := by
    rw [← left_quote (b := b) hp]
    unfold Test at ht
    linarith only [ha.upper, ha.reward, ht]
  constructor
  · refine ⟨?_, ?_, hb.cap, Or.inr ⟨hp, ha.cost, hr⟩, hb.upper⟩
    · dsimp only [keepLeft, Width]
      linarith [hb.base, hb.order]
    · dsimp only [keepLeft, Width]
      linarith [hb.order]
  · dsimp only [keepLeft, Width]
    ring

def save_right_stmt : Prop :=
  ∀ {V M U R w : ℝ} {b : Book} {p : Point},
    Valid V M b → Accurate V b p U R w → Test b p U R → p.quote < 0 →
    Valid V M (keepRight b p) ∧ Width (keepRight b p) = 3/4 * Width b

theorem save_right : save_right_stmt := by
  intro V M U R w b p hb ha ht hp
  have hr : V + (keepRight b p).high * p.quote ≤ p.reward := by
    rw [← right_quote (b := b) hp]
    unfold Test at ht
    linarith only [ha.upper, ha.reward, ht]
  constructor
  · refine ⟨hb.base, ?_, ?_, hb.lower, hp, ha.cost, hr⟩
    · dsimp only [keepRight, Width]
      linarith [hb.order]
    · dsimp only [keepRight, Width]
      linarith [hb.order, hb.cap]
  · dsimp only [keepRight, Width]
    ring

def save_zero_stmt : Prop :=
  ∀ {V U R w : ℝ} {b : Book} {p : Point},
    Accurate V b p U R w → Test b p U R → p.quote = 0 →
    p.cost ≤ 0 ∧ V ≤ p.reward

theorem save_zero : save_zero_stmt := by
  intro V U R w b p ha ht hp
  unfold Test at ht
  rw [hp, abs_zero, mul_zero, mul_zero, sub_zero, add_zero] at ht
  exact ⟨ha.cost.trans_eq hp, ha.upper.trans (ht.trans ha.reward)⟩

/-! ## Paired execution -/

def mix (a x y : ℝ) := a*x + (1-a)*y
def weight (u v : ℝ) := -v / (u-v)
def Across (u v : ℝ) : Prop := (0 < u ∧ v < 0) ∨ (u ≤ 0 ∧ 0 < v)

def opposite_ne_stmt : Prop := ∀ {u v}, Across u v → u-v ≠ 0

theorem opposite_ne : opposite_ne_stmt := by
  rintro u v (⟨h, g⟩ | ⟨h, g⟩) <;> linarith

def probability_stmt : Prop :=
  ∀ {u v}, Across u v → 0 < weight u v ∧ weight u v ≤ 1

theorem probability : probability_stmt := by
  intro u v hh
  unfold weight
  rcases hh with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hp : 0 < u - v := by linarith
    exact ⟨div_pos (neg_pos.mpr hv) hp, (div_le_iff₀ hp).mpr (by linarith)⟩
  · have hn : u - v < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos hv) hn,
      (div_le_iff_of_neg hn).mpr (by linarith)⟩

def balance_stmt : Prop :=
  ∀ {u v}, Across u v → mix (weight u v) u v = 0

theorem balance : balance_stmt := by
  intro u v hh
  have hm : weight u v * (u-v) = -v := div_mul_cancel₀ _ (opposite_ne hh)
  unfold mix
  linarith only [hm]

def mix_order_stmt : Prop :=
  ∀ {a x y X Y : ℝ}, 0 ≤ a → a ≤ 1 → x ≤ X → y ≤ Y → mix a x y ≤ mix a X Y

theorem mix_order : mix_order_stmt := by
  intro a x y X Y ha hb hx hy
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb))

def mix_constant_stmt : Prop := ∀ a c, mix a c c = c

theorem mix_constant : mix_constant_stmt := by
  intro a c
  unfold mix
  ring

def pair_safe_stmt : Prop :=
  ∀ {p q : Point}, Across p.quote q.quote → p.cost ≤ p.quote → q.cost ≤ q.quote →
    mix (weight p.quote q.quote) p.cost q.cost ≤ 0

theorem pair_safe : pair_safe_stmt := by
  intro p q ho hp hq
  obtain ⟨ha,hb⟩ := probability ho
  exact (mix_order ha.le hb hp hq).trans_eq (balance ho)

def pair_charge_stmt : Prop :=
  ∀ {V U R w z : ℝ} {b : Book} {p q : Point},
    Accurate V b p U R w → Saved V z q → Across p.quote q.quote →
    V - mix (weight p.quote q.quote) p.reward q.reward ≤
      weight p.quote q.quote * (gap b U p + (z-Mid b)*p.quote + Mid b*(p.quote-p.cost))

theorem pair_charge : pair_charge_stmt := by
  intro V U R w z b p q ha hs ho
  let a := weight p.quote q.quote
  have hn : 0 ≤ a := (probability ho).1.le
  have hm : a ≤ 1 := (probability ho).2
  have h := mul_le_mul_of_nonneg_left ha.upper hn
  have h' := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hm)
  have hc : z * mix a p.quote q.quote = 0 := by
    unfold a
    rw [balance ho, mul_zero]
  change V - mix a p.reward q.reward ≤
    a * (gap b U p + (z-Mid b)*p.quote + Mid b*(p.quote-p.cost))
  unfold mix at hc ⊢
  unfold gap F
  linarith only [h, h', hc]

def contribution (b : Book) (p : Point) (U z : ℝ) :=
  gap b U p + (z - Mid b) * p.quote + Mid b * (p.quote - p.cost)

def charge (b : Book) (p : Point) (U M w : ℝ) :=
  3 * gap b U p + 6 * (1+M) * w

def quote_error_stmt : Prop :=
  ∀ {V M U R w : ℝ} {b : Book} {p : Point},
    Valid V M b → Accurate V b p U R w →
    Mid b * (p.quote - p.cost) ≤ 2 * M * w

theorem quote_error : quote_error_stmt := by
  intro V M U R w b p hb ha
  have h := geometry hb
  have hw := (accurate_sign ha).1
  have hc := mul_le_mul_of_nonneg_left ha.over h.2.1
  linarith only [hc, mul_le_mul_of_nonneg_right h.2.2.1 hw]

def failure_stmt : Prop :=
  ∀ {V M U R w : ℝ} {b : Book} {p : Point}, Valid V M b → Accurate V b p U R w →
    ¬ Test b p U R → Width b / 4 * |p.quote| < gap b U p + 2 * (1+M) * w

theorem failure : failure_stmt := by
  intro V M U R w b p hb ha hn
  unfold Test at hn
  have hf := lt_of_not_ge hn
  have he := quote_error hb ha
  unfold gap F
  linarith only [hf, he, ha.under]

def endpoint_error_stmt : Prop :=
  ∀ {V M z u : ℝ} {b : Book}, Valid V M b → (z = b.low ∨ z = b.high) →
    (z - Mid b) * u ≤ Width b / 2 * |u|

theorem endpoint_error : endpoint_error_stmt := by
  intro V M z u b hb hz
  have hw : 0 ≤ Width b / 2 := div_nonneg (geometry hb).1 (by norm_num)
  rcases hz with rfl | rfl
  · rw [show b.low - Mid b = -(Width b/2) by unfold Width Mid; ring,
      neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs u) hw
  · rw [show b.high - Mid b = Width b/2 by unfold Width Mid; ring]
    exact mul_le_mul_of_nonneg_left (le_abs_self u) hw

def failed_charge_stmt : Prop :=
  ∀ {V M U R w z : ℝ} {b : Book} {p : Point},
    Valid V M b → Accurate V b p U R w → (z = b.low ∨ z = b.high) →
    ¬ Test b p U R → contribution b p U z ≤ charge b p U M w

theorem failed_charge : failed_charge_stmt := by
  intro V M U R w z b p hb ha hz hn
  unfold contribution charge
  have hd := endpoint_error (u := p.quote) hb hz
  linarith only [hd, quote_error hb ha, failure hb ha hn, (accurate_sign ha).1]

def narrow_charge_stmt : Prop :=
  ∀ {V M U R w z H ε : ℝ} {b : Book} {p : Point},
    Valid V M b → Accurate V b p U R w → (z = b.low ∨ z = b.high) →
    |p.quote| ≤ H → Width b ≤ ε →
    contribution b p U z ≤ charge b p U M w + ε * H / 2

theorem narrow_charge : narrow_charge_stmt := by
  intro V M U R w z H ε b p hb ha hz hp he
  have hw := (geometry hb).1
  have hm := (geometry hb).2.2.2
  have hu := (accurate_sign ha).1
  have hd := endpoint_error (u := p.quote) hb hz
  have hs := mul_le_mul he hp (abs_nonneg _) (hw.trans he)
  unfold contribution charge
  linarith only [hd, hs, quote_error hb ha, hu, mul_nonneg hm hu, (accurate_sign ha).2]

/-! A ticket records the probability of training and the two actual
conditional values of the deployed policy, before private randomization. -/

structure Ticket where
  prob : ℝ
  cost : ℝ
  reward : ℝ

def joined (p q : Point) : Ticket :=
  let a := weight p.quote q.quote
  ⟨a, mix a p.cost q.cost, mix a p.reward q.reward⟩

def issue (b : Book) (p : Point) : Ticket :=
  if 0 < p.quote then joined p b.right
  else if 0 < b.left.quote then joined p b.left
  else ⟨1, p.cost, p.reward⟩

def Pays (V B t : ℝ) (x : Ticket) : Prop :=
  0 < x.prob ∧ x.prob ≤ 1 ∧ x.cost ≤ 0 ∧ V - x.reward ≤ x.prob * B + t

def authorized (b : Book) (p : Point) (U R ε : ℝ) : Prop :=
  Width b ≤ ε ∨ ¬ Test b p U R

def scaled_charge_stmt : Prop :=
  ∀ {V M U R w z H ε a : ℝ} {b : Book} {p : Point},
    Valid V M b → Accurate V b p U R w → (z = b.low ∨ z = b.high) →
    |p.quote| ≤ H → 0 ≤ ε → authorized b p U R ε → 0 ≤ a → a ≤ 1 →
    a * contribution b p U z ≤ a * charge b p U M w + ε * H / 2

theorem scaled_charge : scaled_charge_stmt := by
  intro V M U R w z H ε a b p hb ha hz hp he hgo h₁ h₂
  have ht : 0 ≤ ε * H / 2 :=
    div_nonneg (mul_nonneg he ((abs_nonneg _).trans hp)) (by norm_num)
  rcases hgo with hn | hf
  · have h := mul_le_mul_of_nonneg_left (narrow_charge hb ha hz hp hn) h₁
    linarith only [h, mul_le_mul_of_nonneg_right h₂ ht]
  · exact (mul_le_mul_of_nonneg_left (failed_charge hb ha hz hf) h₁).trans
      (le_add_of_nonneg_right ht)

def joined_guarantee_stmt : Prop :=
  ∀ {V M U R w z H ε : ℝ} {b : Book} {p q : Point},
    Valid V M b → Accurate V b p U R w → |p.quote| ≤ H →
    0 ≤ ε → authorized b p U R ε → (z = b.low ∨ z = b.high) →
    Saved V z q → Across p.quote q.quote →
    Pays V (charge b p U M w) (ε * H / 2) (joined p q)

theorem joined_guarantee : joined_guarantee_stmt := by
  intro V M U R w z H ε b p q hb ha hp he hgo hz hs ho
  obtain ⟨h₁,h₂⟩ := probability ho
  refine ⟨h₁,h₂,pair_safe ho ha.cost hs.1,?_⟩
  exact (pair_charge ha hs ho).trans (scaled_charge hb ha hz hp he hgo h₁.le h₂)

def alone_charge_stmt : Prop :=
  ∀ {V U R w : ℝ} {b : Book} {p : Point}, Accurate V b p U R w → b.low = 0 →
    V - p.reward ≤ contribution b p U b.low

theorem alone_charge : alone_charge_stmt := by
  intro V U R w b p ha hl
  unfold contribution gap F
  rw [hl]
  linarith only [ha.upper]

/-- Both endpoints and the missing-left case, including conservative
upper estimates of cost and the small-width stopping rule. -/
def episode_guarantee_stmt : Prop :=
  ∀ {V M U R w H ε : ℝ} {b : Book} {p : Point},
    Valid V M b → Accurate V b p U R w → |p.quote| ≤ H →
    0 ≤ ε → authorized b p U R ε →
    Pays V (charge b p U M w) (ε * H / 2) (issue b p)

theorem episode_guarantee : episode_guarantee_stmt := by
  intro V M U R w H ε b p hb ha hp he hgo
  unfold issue
  split
  · rename_i hu
    exact joined_guarantee hb ha hp he hgo (Or.inr rfl)
      hb.upper.2 (Or.inl ⟨hu, hb.upper.1⟩)
  · rename_i hu
    have hn := le_of_not_gt hu
    split
    · rename_i hl
      rcases hb.lower with h | h
      · exact (ne_of_gt hl h.2).elim
      · exact joined_guarantee hb ha hp he hgo (Or.inl rfl)
          h.2 (Or.inr ⟨hn, hl⟩)
    · rename_i hl
      have hz : b.low = 0 := hb.lower.elim And.left (fun h => (hl h.1).elim)
      have hs := scaled_charge (a := 1) (z := b.low) hb ha (Or.inl rfl) hp he hgo
        zero_le_one le_rfl
      rw [one_mul] at hs
      exact ⟨zero_lt_one, le_rfl, ha.cost.trans hn, (alone_charge ha hz).trans hs⟩

/-! ## Computable upper bound from past calls -/

abbrev Vec (n : ℕ) := Fin n → ℝ

def tally {n} (x : Vec n) := ∑ i, x i

def empirical {n} (x : Vec n) := tally x / n

def observed_bound {n} (x : Vec n) (M H b t : ℝ) :=
  min ((1+M)*H) (empirical x + b + t)

def scalar_return_stmt : Prop :=
  ∀ {z b H R C : ℝ}, 0 ≤ z →
    (1+z) * ((R+z*(H-C))/(1+z)) - z*(H-b) = R - z*(C-b)

theorem scalar_return : scalar_return_stmt := by
  intro z b H R C hz
  rw [mul_div_cancel₀ _ (by linarith : (1:ℝ)+z ≠ 0)]
  ring

def price_relaxation_stmt : Prop :=
  ∀ {z V R D : ℝ}, 0 ≤ z → D ≤ 0 → R - z*D ≤ V → R ≤ V

theorem price_relaxation : price_relaxation_stmt := by
  intro z V R D hz hd h
  linarith only [h, mul_nonpos_of_nonneg_of_nonpos hz hd]

def prefix_mean_stmt : Prop :=
  ∀ {n} {x : Vec n} {t b : ℝ}, 0 < n → (∀ i, x i ≤ t) →
    tally (fun i => t-x i) ≤ (n:ℝ)*b → t-b ≤ empirical x ∧ empirical x ≤ t

theorem prefix_mean : prefix_mean_stmt := by
  intro n x t b hn hu hr
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : ∑ _ : Fin n, t = (n:ℝ)*t := by simp
  have hl : ∑ i, x i ≤ ∑ _ : Fin n, t := sum_le_sum fun i _ => hu i
  unfold empirical tally
  unfold tally at hr
  rw [sum_sub_distrib, ht] at hr
  rw [ht] at hl
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [hl, hr]

def bound_valid_stmt : Prop :=
  ∀ {n} {x y : Vec n} {V Vp M H b t : ℝ}, 0 < n →
    V ≤ Vp → Vp ≤ (1+M)*H → (∀ i, x i ≤ Vp) →
    tally (fun i => Vp - x i) ≤ (n:ℝ)*b → |empirical y - empirical x| ≤ t →
    V ≤ observed_bound y M H b t ∧
    Vp ≤ observed_bound y M H b t ∧ observed_bound y M H b t - Vp ≤ b + 2*t

theorem bound_valid : bound_valid_stmt := by
  intro n x y V Vp M H b t hn hv hu hx hr he
  have h := prefix_mean hn hx hr
  have hf := abs_le.mp he
  have hz : Vp ≤ observed_bound y M H b t := le_min hu (by linarith [h.1,hf.1])
  refine ⟨hv.trans hz, hz, ?_⟩
  unfold observed_bound
  linarith only [min_le_right ((1+M)*H) (empirical y+b+t), h.2, hf.2]

def cumulative_gap_stmt : Prop :=
  ∀ {n} {x y c : Vec n} {t b : ℝ},
    (∀ i, y i - t ≤ c i) → tally (fun i => t - x i) ≤ b →
    tally (fun i => y i - x i) ≤ b + tally c

theorem cumulative_gap : cumulative_gap_stmt := by
  intro n x y c t b hu hr
  calc
    _ ≤ ∑ i, ((t-x i)+c i) := by
      refine sum_le_sum fun i _ => ?_
      linarith [hu i]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add hr le_rfl

/-! ## Selection can depend on all previously revealed coins -/

inductive Plan where
  | halt
  | trial (prob amount : ℝ) (take skip : Plan)

def billed : Plan → ℝ
  | .halt => 0
  | .trial a c l r => a*c + mix a (billed l) (billed r)

def received : Plan → ℝ
  | .halt => 0
  | .trial a c l r => mix a (c + received l) (received r)

def squareCost : Plan → ℝ
  | .halt => 0
  | .trial a c l r => a*(1-a)*c^2 + mix a (squareCost l) (squareCost r)

def second : Plan → ℝ → ℝ
  | .halt, t => t^2
  | .trial a c l r, t => mix a (second l (t+(1-a)*c)) (second r (t-a*c))

def exact_transfer_stmt : Prop := ∀ p, billed p = received p

theorem exact_transfer : exact_transfer_stmt := by
  intro p
  induction p with
  | halt => rfl
  | trial a c l r hl hr =>
    rw [billed, received, hl, hr]
    unfold mix
    ring

def centered_second_stmt : Prop := ∀ p t, second p t = t^2 + squareCost p

theorem centered_second : centered_second_stmt := by
  intro p
  induction p with
  | halt =>
    intro t
    simp [second, squareCost]
  | trial a c l r hl hr =>
    intro t
    rw [second, squareCost, hl, hr]
    unfold mix
    ring

inductive Limited (B : ℝ) : ℕ → Plan → Prop where
  | halt (n : ℕ) : Limited B n .halt
  | trial {n a c l r} : 0 ≤ a → a ≤ 1 → |c| ≤ B →
    Limited B n l → Limited B n r → Limited B (n+1) (.trial a c l r)

def branch_square_stmt : Prop :=
  ∀ {a c B : ℝ}, 0 ≤ a → a ≤ 1 → |c| ≤ B → a*(1-a)*c^2 ≤ B^2/4

theorem branch_square : branch_square_stmt := by
  intro a c B ha hb hc
  have hh : c^2 ≤ B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hm : a*(1-a) ≤ 1/4 := by nlinarith [sq_nonneg (a-1/2)]
  have h := mul_le_mul_of_nonneg_left hh (mul_nonneg ha (sub_nonneg.mpr hb))
  linarith only [h, mul_le_mul_of_nonneg_right hm (sq_nonneg B)]

def finite_noise_stmt : Prop :=
  ∀ {n : ℕ} {p : Plan} {B : ℝ}, Limited B n p → second p 0 ≤ n*B^2/4

theorem finite_noise : finite_noise_stmt := by
  intro n p B h
  rw [centered_second, zero_pow (by decide : 2 ≠ 0), zero_add]
  induction h with
  | halt n =>
    unfold squareCost
    positivity
  | @trial n a c l r ha hb hc hl hr il ir =>
    have ho := mix_order ha hb il ir
    rw [mix_constant] at ho
    rw [squareCost, Nat.cast_add, Nat.cast_one]
    linarith only [ho, branch_square ha hb hc]

def positive_sum_stmt : Prop :=
  ∀ {n} {x : Fin n → Ticket}, (∀ i, (x i).cost ≤ 0) →
    ∑ i, max (x i).cost 0 = 0

theorem positive_sum : positive_sum_stmt := by
  intro n x h
  exact sum_eq_zero fun i _ => max_eq_right (h i)

def total_regret_stmt : Prop :=
  ∀ {n} {x : Fin n → Ticket} {C I : Vec n} {V ε B : ℝ},
    (∀ i, Pays V (C i) ε (x i)) →
    tally (fun i => ((x i).prob - I i)*C i) ≤ B →
    (∑ i, max (x i).cost 0) = 0 ∧
    tally (fun i => V - (x i).reward) ≤ tally (fun i => I i*C i) + B + n*ε

theorem total_regret : total_regret_stmt := by
  intro n x C I V ε B h he
  refine ⟨positive_sum (fun i => (h i).2.2.1), ?_⟩
  calc
    _ ≤ ∑ i, (I i*C i + ((x i).prob - I i)*C i + ε) := by
      refine sum_le_sum fun i _ => ?_
      linarith only [(h i).2.2.2]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
        Fintype.card_fin]
      exact add_le_add (add_le_add le_rfl he) le_rfl

/-! ## State and time only

An array is indexed by state and then by the private label sampled at
this step. A split law is allowed at a column of zero mass. -/

abbrev Joint (s d : ℕ) := Fin s → Vec d
def massDiff {n} (x y : Vec n) := ∑ i, |x i - y i|
def jointDiff {s d} (x y : Joint s d) := ∑ j, massDiff (x j) (y j)
def marginal {s d} (x : Joint s d) : Vec s := fun j => ∑ i, x j i
def splitMass {s d} (B : Joint s d) (p : Vec s) : Joint s d :=
  fun j i => B j i * p j

structure Kernel {s d} (B : Joint s d) : Prop where
  nn : ∀ j i, 0 ≤ B j i
  total : ∀ j, ∑ i, B j i = 1

def triangle_stmt : Prop :=
  ∀ {n} (x y z : Vec n), massDiff x z ≤ massDiff x y + massDiff y z

theorem triangle : triangle_stmt := by
  intro n x y z
  unfold massDiff
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [show x i - z i = x i - y i + (y i - z i) by ring]
  exact abs_add_le _ _

def joint_triangle_stmt : Prop :=
  ∀ {s d} (x y z : Joint s d), jointDiff x z ≤ jointDiff x y + jointDiff y z

theorem joint_triangle : joint_triangle_stmt := by
  intro s d x y z
  unfold jointDiff
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => triangle _ (y i) _

def marginal_contract_stmt : Prop :=
  ∀ {s d} (x y : Joint s d), massDiff (marginal x) (marginal y) ≤ jointDiff x y

theorem marginal_contract : marginal_contract_stmt := by
  intro s d x y
  refine sum_le_sum fun j _ => ?_
  change |(∑ i, x j i) - ∑ i, y j i| ≤ ∑ i, |x j i - y j i|
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

def split_row_stmt : Prop :=
  ∀ {d} {b : Vec d}, (∀ i, 0 ≤ b i) → (∑ i, b i) = 1 → ∀ p q : ℝ,
    massDiff (fun i => b i * p) (fun i => b i * q) = |p - q|

theorem split_row : split_row_stmt := by
  intro d b hn hb p q
  unfold massDiff
  calc
    _ = ∑ i, b i * |p - q| := by
      refine sum_congr rfl fun i _ => ?_
      change |b i * p - b i * q| = _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hn i)]
    _ = _ := by rw [← sum_mul, hb, one_mul]

def split_isometry_stmt : Prop :=
  ∀ {s d} {B : Joint s d}, Kernel B → ∀ p q,
    jointDiff (splitMass B p) (splitMass B q) = massDiff p q

theorem split_isometry : split_isometry_stmt := by
  intro s d B hb p q
  exact sum_congr rfl fun j _ => split_row (hb.nn j) (hb.total j) (p j) (q j)

def normalization_stmt : Prop :=
  ∀ {s d} {B y : Joint s d}, Kernel B → splitMass B (marginal y) = y →
    ∀ p, jointDiff (splitMass B p) y = massDiff p (marginal y)

theorem normalization : normalization_stmt := by
  intro s d B y hb hy p
  have h := split_isometry hb p (marginal y)
  rw [hy] at h
  exact h

def divide {d} (y fallback : Vec d) : Vec d :=
  if 0 < tally y then fun i => y i / tally y else fallback

def zero_mass_stmt : Prop :=
  ∀ {d} {y : Vec d}, (∀ i, 0 ≤ y i) → ¬ 0 < tally y → ∀ i, y i = 0

theorem zero_mass : zero_mass_stmt := by
  intro d y hy hn i
  have h : y i ≤ tally y := single_le_sum (f := y) (fun j _ => hy j) (mem_univ i)
  exact le_antisymm (h.trans (le_of_not_gt hn)) (hy i)

def divide_complete_stmt : Prop :=
  ∀ {d} {y fallback : Vec d}, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ fallback i) →
    tally fallback = 1 →
    (∀ i, 0 ≤ divide y fallback i) ∧ tally (divide y fallback) = 1 ∧
    ∀ i, divide y fallback i * tally y = y i

theorem divide_complete : divide_complete_stmt := by
  intro d y fallback hy hf ht
  by_cases hp : 0 < tally y
  · rw [divide, if_pos hp]
    refine ⟨fun i => div_nonneg (hy i) hp.le, ?_, fun i => div_mul_cancel₀ _ hp.ne'⟩
    change ∑ i, y i / tally y = 1
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  · rw [divide, if_neg hp]
    refine ⟨hf, ht, ?_⟩
    have hz : tally y = 0 := le_antisymm (le_of_not_gt hp) (sum_nonneg (fun j _ => hy j))
    intro i
    rw [hz, mul_zero, zero_mass hy hp]

def policy {s d} (y : Joint s d) (v : Vec d) : Joint s d := fun j => divide (y j) v

def policy_correct_stmt : Prop :=
  ∀ {s d} {y : Joint s d} {v : Vec d},
    (∀ j i, 0 ≤ y j i) → (∀ i, 0 ≤ v i) → tally v = 1 →
    Kernel (policy y v) ∧ splitMass (policy y v) (marginal y) = y

theorem policy_correct : policy_correct_stmt := by
  intro s d y v hy hv ht
  have h := fun j => divide_complete (hy j) hv ht
  refine ⟨⟨fun j => (h j).1, fun j => (h j).2.1⟩, ?_⟩
  funext j i
  exact (h j).2.2 i

def action_error_stmt : Prop :=
  ∀ {s d} {B y : Joint s d}, Kernel B → splitMass B (marginal y) = y →
    ∀ (x : Joint s d) (p : Vec s),
    jointDiff (splitMass B p) x ≤ 2 * jointDiff y x + massDiff p (marginal x)

theorem action_error : action_error_stmt := by
  intro s d B y hb hy x p
  have h₁ := joint_triangle (splitMass B p) y x
  rw [normalization hb hy p] at h₁
  have h₂ := triangle p (marginal x) (marginal y)
  have hf : massDiff (marginal x) (marginal y) = massDiff (marginal y) (marginal x) := by
    exact sum_congr rfl fun _ _ => abs_sub_comm _ _
  rw [hf] at h₂
  linarith only [h₁, h₂, marginal_contract y x]

def through {s t} (P : Joint s t) (x : Vec s) : Vec t := fun j => ∑ i, x i * P i j

def propagate_stmt : Prop :=
  ∀ {s t} {P : Joint s t}, Kernel P → ∀ x y,
    massDiff (through P x) (through P y) ≤ massDiff x y

theorem propagate : propagate_stmt := by
  intro s t P h x y
  calc
    _ ≤ ∑ j, ∑ i, |x i - y i| * P i j := by
      refine sum_le_sum fun j _ => ?_
      change |(∑ i, x i * P i j) - ∑ i, y i * P i j| ≤ _
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i _ => ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (h.nn i j)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, h.total, mul_one]

def carry {s d t} (P : Fin d → Joint s t) (x : Joint s d) : Joint t d :=
  fun j i => through (P i) (fun k => x k i) j

def transpose_cost_stmt : Prop :=
  ∀ {s d} (x y : Joint s d), jointDiff x y =
    ∑ i, massDiff (fun j => x j i) (fun j => y j i)

theorem transpose_cost : transpose_cost_stmt := by
  intro s d x y
  unfold jointDiff massDiff
  exact sum_comm

def carry_contract_stmt : Prop :=
  ∀ {s d t} {P : Fin d → Joint s t}, (∀ i, Kernel (P i)) →
    ∀ x y, jointDiff (carry P x) (carry P y) ≤ jointDiff x y

theorem carry_contract : carry_contract_stmt := by
  intro s d t P hp x y
  rw [transpose_cost, transpose_cost x y]
  exact sum_le_sum fun i _ => propagate (hp i) (fun j => x j i) (fun j => y j i)

def refresh_step_stmt : Prop :=
  ∀ {s d t} {P : Fin d → Joint s t} {B y : Joint s d} {new : Joint t d}
    {m : Vec s} {e : ℝ},
    (∀ i, Kernel (P i)) → Kernel B → splitMass B (marginal y) = y →
    massDiff m (marginal y) ≤ e →
    jointDiff new (carry P (splitMass B m)) ≤ e →
    ∀ x, jointDiff new (carry P x) ≤ jointDiff y x + 2*e

theorem refresh_step : refresh_step_stmt := by
  intro s d t P B y fresh m e hp hb hy hm he x
  have h := joint_triangle fresh (carry P (splitMass B m)) (carry P x)
  have ht := carry_contract hp (splitMass B m) x
  have hj := joint_triangle (splitMass B m) y x
  rw [normalization hb hy m] at hj
  linarith only [h, ht, hj, hm, he]

def prefix_refresh_stmt : Prop :=
  ∀ {s d} {P : ℕ → Fin d → Joint s s} {B x y : ℕ → Joint s d}
    {m : ℕ → Vec s} {e : ℝ} {H : ℕ},
    jointDiff (y 0) (x 0) ≤ e →
    (∀ h, h < H → ∀ i, Kernel (P h i)) →
    (∀ h, h < H → Kernel (B h)) →
    (∀ h, h < H → splitMass (B h) (marginal (y h)) = y h) →
    (∀ h, h < H → massDiff (m h) (marginal (y h)) ≤ e) →
    (∀ h, h < H → jointDiff (y (h+1)) (carry (P h) (splitMass (B h) (m h))) ≤ e) →
    (∀ h, h < H → x (h+1) = carry (P h) (x h)) →
    ∀ n, n ≤ H → jointDiff (y n) (x n) ≤ (2*(n:ℝ)+1)*e

theorem prefix_refresh : prefix_refresh_stmt := by
  intro s d P B x y m e H h₀ hp hb hy hm he hx n hn
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    have h : n < H := hn
    have step := refresh_step (hp n h) (hb n h) (hy n h) (hm n h) (he n h) (x n)
    rw [hx n h, Nat.cast_succ]
    linarith only [step, ih h.le]

def rollout_error_stmt : Prop :=
  ∀ {s d} {P : ℕ → Fin d → Joint s s} {B x y : ℕ → Joint s d}
    {m : ℕ → Vec s} {D : ℝ} {H : ℕ}, m 0 = marginal (x 0) →
    (∀ h, h < H → ∀ i, Kernel (P h i)) →
    (∀ h, h < H → Kernel (B h)) →
    (∀ h, h < H → splitMass (B h) (marginal (y h)) = y h) →
    (∀ h, h < H → jointDiff (y h) (x h) ≤ D) →
    (∀ h, h < H → x (h+1) = carry (P h) (x h)) →
    (∀ h, h < H → m (h+1) = marginal (carry (P h) (splitMass (B h) (m h)))) →
    ∀ n, n ≤ H → massDiff (m n) (marginal (x n)) ≤ 2*(n:ℝ)*D

theorem rollout_error : rollout_error_stmt := by
  intro s d P B x y m D H h₀ hp hb hy hd hx hm n hn
  induction n with
  | zero => simp [massDiff, h₀]
  | succ n ih =>
    have h : n < H := hn
    rw [hm n h, hx n h, Nat.cast_succ]
    apply (marginal_contract _ _).trans
    apply (carry_contract (hp n h) _ _).trans
    apply (action_error (hb n h) (hy n h) _ _).trans
    linarith only [hd n h, ih h.le]

def reward {n} (p r : Vec n) := ∑ i, p i * r i

def signal_control_stmt : Prop :=
  ∀ {n} (x y r : Vec n), (∀ i, |r i| ≤ 1) →
    |reward x r - reward y r| ≤ massDiff x y

theorem signal_control : signal_control_stmt := by
  intro n x y r hr
  unfold reward massDiff
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hr i)

def reserve_safe_stmt : Prop :=
  ∀ {d c g D H r : ℝ}, d ≤ 0 → c ≤ -(g/2) → 0 ≤ r → r ≤ 1 →
    12 * H^2 * D ≤ r*g → ∀ {actual : ℝ},
      |actual - mix r c d| ≤ 6 * H^2 * D → actual ≤ 0

theorem reserve_safe : reserve_safe_stmt := by
  intro d c g D H r hd hc hr hh he actual ha
  have h₁ := mul_le_mul_of_nonneg_left hc hr
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) hd
  have h := (abs_le.mp ha).2
  unfold mix at h
  linarith only [h,he,h₁,h₂]

def reserve_margin_stmt : Prop :=
  ∀ {g H t : ℝ}, 0 < g → g ≤ H → 0 ≤ t → t*H ≤ g/12 →
    mix (3*t) H (-g) ≤ -(g/2)

theorem reserve_margin : reserve_margin_stmt := by
  intro g H t hg hh ht h
  unfold mix
  linarith only [h, mul_le_mul_of_nonneg_left hh ht]

def geometric_blend_stmt : Prop :=
  ∀ {x y t t' : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ t → t ≤ t' → t' ≤ 2*t →
    t' ≤ 1 → mix t' y x ≤ 2 * mix t y x

theorem geometric_blend : geometric_blend_stmt := by
  intro x y t u hx hy ht ho hu hv
  have h : 1-u ≤ 2*(1-t) := by linarith
  unfold mix
  linarith only [mul_le_mul_of_nonneg_right hu hy, mul_le_mul_of_nonneg_right h hx]

def positive_floor_stmt : Prop :=
  ∀ {p f r : ℝ}, 0 ≤ p → 0 < f → r ≤ 1/4 →
    0 < (1-r)*p+f ∧ p < 2*((1-r)*p+f)

theorem positive_floor : positive_floor_stmt := by
  intro p f r hp hf hr
  constructor <;> linarith only [hp, hf, mul_le_mul_of_nonneg_right hr hp]

def move_fraction (p q w : ℝ) := (2*w - p)/(q-p)

def move_target_stmt : Prop :=
  ∀ {p q w : ℝ}, 0 ≤ p → p < 2*w → 2*w < q →
    0 < move_fraction p q w ∧ move_fraction p q w < 1 ∧
    mix (move_fraction p q w) q p = 2*w ∧ move_fraction p q w * q ≤ 2*w

theorem move_target : move_target_stmt := by
  intro p q w hp hl hr
  have hn : 0 < q-p := sub_pos.mpr (hl.trans hr)
  have hi : 0 < move_fraction p q w := div_pos (sub_pos.mpr hl) hn
  have hu : move_fraction p q w < 1 := (div_lt_iff₀ hn).mpr (by linarith)
  have h : move_fraction p q w * (q-p) = 2*w - p := div_mul_cancel₀ _ hn.ne'
  refine ⟨hi, hu, ?_, ?_⟩
  · unfold mix
    linarith only [h]
  · linarith only [h, mul_le_mul_of_nonneg_right hu.le hp]

def move_growth_stmt : Prop :=
  ∀ {w f r : ℝ}, 0 ≤ w → 0 ≤ f → r ≤ 1/4 →
    3*w/2 ≤ (1-r)*(2*w)+f

theorem move_growth : move_growth_stmt := by
  intro w f r hw hf hr
  linarith only [mul_le_mul_of_nonneg_right hr hw, hf]

def move_regret_stmt : Prop :=
  ∀ {A B G c t s p q : ℝ},
    A ≤ 3*p*G + c → B ≤ 3*q*G + q*t → 0 ≤ s → s ≤ 1 → 0 ≤ c → 0 ≤ t →
    ∀ {w : ℝ}, s*q ≤ 2*w →
    mix s B A ≤ 3*mix s q p*G + c + 2*w*t

theorem move_regret : move_regret_stmt := by
  intro A B G c t s p q hA hB hs hl hc ht w hw
  have h := mix_order hs hl hB hA
  unfold mix at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_right hw ht, mul_nonneg hs hc]

/-! ## Finite lower-bound accounting -/

def terminal_cost (q g t b w : ℝ) :=
  (q/2-g)*b + q*(1/2+t)*w + q/2*(1-b-w)

def terminal_excess_stmt : Prop :=
  ∀ q g t b w, terminal_cost q g t b w - q/2 = q*t*w-g*b

theorem terminal_excess : terminal_excess_stmt := by
  intro q g t b w
  unfold terminal_cost
  ring

def safe_forces_payment_stmt : Prop :=
  ∀ {q g t b w : ℝ}, terminal_cost q g t b w ≤ q/2 → q*t*w ≤ g*b

theorem safe_forces_payment : safe_forces_payment_stmt := by
  intro q g t b w hs
  linarith only [hs, terminal_excess q g t b w]

def total_payment_stmt : Prop :=
  ∀ {n} {q g t : ℝ} {b w : Vec n},
    (∀ i, terminal_cost q g t (b i) (w i) ≤ q/2) →
    q*t*tally w ≤ g*tally b

theorem total_payment : total_payment_stmt := by
  intro n q g t b w hs
  unfold tally
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun i _ => safe_forces_payment (hs i)

def probability_floor_stmt : Prop :=
  ∀ {n} {p x : Vec n} {K : ℝ}, (∀ i, 0 ≤ p i) → tally p = 1 →
    0 < K → (∀ i, x i ≤ K) → K/3 ≤ reward p x →
    7/27 ≤ tally (fun i => if K/10 ≤ x i then p i else 0)

theorem probability_floor : probability_floor_stmt := by
  intro n p x K hp ht hk hx hm
  let f : Vec n := fun i => if K/10 ≤ x i then p i else 0
  have point (i : Fin n) : p i * x i ≤ (K/10) * p i + (9*K/10) * f i := by
    dsimp only [f]
    split
    · linarith only [mul_le_mul_of_nonneg_left (hx i) (hp i)]
    · rename_i hl
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hl) (hp i)]
  have h : reward p x ≤ ∑ i, ((K/10) * p i + (9*K/10) * f i) :=
    sum_le_sum fun i _ => point i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  change ∑ i, p i = 1 at ht
  rw [ht] at h
  change 7/27 ≤ ∑ i, f i
  apply le_of_mul_le_mul_left _ hk
  linarith only [hm,h]

def joint_floor_stmt : Prop :=
  ∀ {n} {p : Vec n} {A B : Fin n → Prop} [DecidablePred A] [DecidablePred B],
    (∀ i, 0 ≤ p i) → 7/27 ≤ tally (fun i => if A i then p i else 0) →
    tally (fun i => if B i then 0 else p i) ≤ 1/16 →
    1/8 ≤ tally (fun i => if A i ∧ B i then p i else 0)

theorem joint_floor : joint_floor_stmt := by
  intro n p A B da db hp ha hb
  have h : tally (fun i => if A i then p i else 0) ≤
      tally (fun i => if A i ∧ B i then p i else 0) +
      tally (fun i => if B i then 0 else p i) := by
    unfold tally
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases u : A i <;> by_cases v : B i <;> simp [u,v,hp i]
  linarith only [h, ha, hb]

def inverse_margin_stmt : Prop :=
  ∀ {K q g t C W : ℝ}, 0 < q → 0 < g → 0 ≤ t →
    K/10 ≤ C+W → q*t*W ≤ g*C → q*K/10 * (q*t/(g+q*t)) ≤ q*C

theorem inverse_margin : inverse_margin_stmt := by
  intro K q g t C W hq hg ht hc hw
  have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg hq.le ht)
  have hd : 0 < g+q*t := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hm hq.le, mul_le_mul_of_nonneg_left hw hq.le]

def tight_mix_stmt : Prop :=
  ∀ {q g t : ℝ}, 0 < q → 0 < g → 0 < t →
    let b := q*t/(g+q*t)
    0 < b ∧ b < 1 ∧ terminal_cost q g t b (1-b) = q/2

theorem tight_mix : tight_mix_stmt := by
  intro q g t hq hg ht
  have hd : 0 < g+q*t := by positivity
  have h := div_mul_cancel₀ (q*t) hd.ne'
  refine ⟨div_pos (mul_pos hq ht) hd, (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
  rw [← sub_eq_zero, terminal_excess]
  linarith only [h]

/-! ## Two runs of the decision rule

With one step, a zero-cost, zero-reward baseline, and a budget of 1/2,
the second action costs and earns 3/4. The optimal feasible reward
is 1/2. The price-one scalar objective is indifferent between the two. -/

def simpleBook := start 2 (1/2) (-(1/2)) 0
def simpleOffer : Point := ⟨1/4, 3/4, 1/4⟩

def example_optimum_stmt : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → mix a simpleOffer.cost simpleBook.right.cost ≤ 0 →
    mix a simpleOffer.reward simpleBook.right.reward ≤ 1/2

theorem example_optimum : example_optimum_stmt := by
  intro a _ _ hc
  dsimp only [mix, simpleOffer, simpleBook, start] at hc ⊢
  linarith

def initial_book_stmt : Prop := Valid (1/2) 2 simpleBook

theorem initial_book : initial_book_stmt := by
  have h := initial_account (V := 1/2) (H := 1) (g := 1/2) (c := -(1/2)) (r := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1:ℝ)/(1/2) = 2 by norm_num] at h
  exact h

def positive_training_stmt : Prop :=
  let p := simpleOffer
  let b := simpleBook
  Accurate (1/2) b p (1/2) 0 (1/2) ∧ authorized b p (1/2) 0 0 ∧
    Pays (1/2) (charge b p (1/2) 2 (1/2)) 0 (issue b p) ∧
    (issue b p).prob = 2/3 ∧ (issue b p).cost = 0 ∧ (issue b p).reward = 1/2

theorem positive_training : positive_training_stmt := by
  have ha : Accurate (1/2) simpleBook simpleOffer (1/2) 0 (1/2) := by
    constructor <;> norm_num [simpleBook, simpleOffer, start, F, Mid]
  have ht : authorized simpleBook simpleOffer (1/2) 0 0 := by
    right
    norm_num [Test, simpleBook, start, simpleOffer, Mid, Width, abs_of_pos]
  have h := episode_guarantee (ε := 0) (H := 1) initial_book ha
    (by norm_num [simpleOffer, abs_of_pos]) le_rfl ht
  rw [zero_mul, zero_div] at h
  refine ⟨ha, ht, h, ?_⟩
  norm_num [issue, joined, weight, mix, simpleOffer, simpleBook, start]

def positive_retention_stmt : Prop :=
  Accurate (1/2) simpleBook simpleOffer (1/2) (3/4) 0 ∧
    Test simpleBook simpleOffer (1/2) (3/4) ∧
    Valid (1/2) 2 (keepLeft simpleBook simpleOffer) ∧
    Width (keepLeft simpleBook simpleOffer) = 3/2

theorem positive_retention : positive_retention_stmt := by
  have ha : Accurate (1/2) simpleBook simpleOffer (1/2) (3/4) 0 := by
    constructor <;> norm_num [simpleBook, simpleOffer, start, F, Mid]
  have ht : Test simpleBook simpleOffer (1/2) (3/4) := by
    norm_num [Test, simpleBook, start, simpleOffer, Mid, Width, abs_of_pos]
  obtain ⟨hb, hw⟩ := save_left initial_book ha ht (by norm_num [simpleOffer])
  refine ⟨ha, ht, hb, hw.trans ?_⟩
  norm_num [Width, simpleBook, start]

/-! ## Paying only once for each preceding stage, including a partial last stage -/

def previous_stage_stmt : Prop :=
  ∀ {x y g q : ℝ} {t : ℕ} {d : Vec t}, 0 < t →
    (∀ i, 0 ≤ d i) → |x-g| ≤ y → g ≤ q →
    g ≤ min q (x + empirical d + y) ∧
    min q (x + empirical d + y) - g ≤ empirical d + 2*y

theorem previous_stage : previous_stage_stmt := by
  intro x y g q t d ht hd hx hg
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have h : 0 ≤ empirical d := div_nonneg (sum_nonneg fun i _ => hd i) hp.le
  refine ⟨le_min hg ?_, ?_⟩
  · linarith only [(abs_le.mp hx).1, h]
  · linarith only [(abs_le.mp hx).2, min_le_right q (x + empirical d + y)]

def partial_stage_stmt : Prop :=
  ∀ {t n : ℕ} {y ρ x g : ℝ} {d : Vec t} {z : Vec n}, 0 < t →
    (n:ℝ) ≤ ρ*t → 0 ≤ y → 0 ≤ tally d → |x-g| ≤ y →
    (∀ i, z i ≤ x + empirical d + y) →
    tally (fun i => z i - g) ≤ 2*ρ*t*y + ρ*tally d

theorem partial_stage : partial_stage_stmt := by
  intro t n y ρ x g d z ht hn hy hd hx hz
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have hu : 0 ≤ empirical d := div_nonneg hd hp.le
  have hm : (t:ℝ) * empirical d = tally d := mul_div_cancel₀ _ hp.ne'
  calc
    _ ≤ ∑ _i : Fin n, (2*y + empirical d) := by
      refine sum_le_sum fun i _ => ?_
      linarith only [hz i, (abs_le.mp hx).2]
    _ = (n:ℝ)*(2*y + empirical d) := by simp [mul_add]
    _ ≤ ρ*t*(2*y + empirical d) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [mul_add, mul_assoc ρ _ (empirical d), hm]; ring

def stage_ratio_stmt : Prop :=
  ∀ {t J k : ℝ}, 0 < J → J ≤ t → t/J ≤ k → k ≤ t/J + 1 →
    (1+1/J)*t ≤ t+k ∧ t+k ≤ (1+2/J)*t

theorem stage_ratio : stage_ratio_stmt := by
  intro t J k hj ht hlo hhi
  have h : 1 ≤ t/J := (le_div_iff₀ hj).mpr (by linarith)
  have h' : (1/J)*t = t/J := by ring
  have h'' : (2/J)*t = 2*(t/J) := by ring
  constructor <;> linarith

def layers_stmt : Prop :=
  ∀ {D E b : ℕ → ℝ} {ρ : ℝ} {J : ℕ}, 0 ≤ ρ →
    (∀ h, h < J → D h + E h ≤ b h + ρ*D (h+1)) →
    ∀ n : ℕ, n ≤ J → D 0 + ∑ h ∈ range n, ρ^h * E h ≤
      (∑ h ∈ range n, ρ^h * b h) + ρ^n * D n

theorem layers : layers_stmt := by
  intro D E b ρ J hr hd n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : n < J := hn
    rw [sum_range_succ, sum_range_succ, pow_succ]
    linarith only [ih hh.le, mul_le_mul_of_nonneg_left (hd n hh) (pow_nonneg hr n)]

def layer_budget_stmt : Prop :=
  ∀ {D E b : ℕ → ℝ} {ρ : ℝ} {J : ℕ}, 1 ≤ ρ → D J = 0 →
    (∀ h, h < J → 0 ≤ E h) → (∀ h, h < J → 0 ≤ b h) →
    (∀ h, h < J → D h + E h ≤ b h + ρ*D (h+1)) →
    D 0 + ∑ h ∈ range J, E h ≤ ρ^J * ∑ h ∈ range J, b h

theorem layer_budget : layer_budget_stmt := by
  intro D E b ρ J hr hj he hb hd
  have h := layers (zero_le_one.trans hr) hd J le_rfl
  rw [hj, mul_zero, add_zero] at h
  have hl : ∑ i ∈ range J, E i ≤ ∑ i ∈ range J, ρ^i * E i :=
    sum_le_sum fun i hi =>
      le_mul_of_one_le_left (he i (mem_range.mp hi)) (one_le_pow₀ hr)
  have hh : ∑ i ∈ range J, ρ^i * b i ≤ ρ^J * ∑ i ∈ range J, b i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hr (mem_range.mp hi).le) (hb i (mem_range.mp hi))
  linarith only [h, hl, hh]

def marked_training_stmt : Prop :=
  ∀ {D E X Y : ℕ → ℝ} {ρ c t : ℝ} {J : ℕ},
    1 ≤ ρ → D J = 0 → 0 ≤ c → 0 ≤ t →
    (∀ h, h < J → 0 ≤ E h) →
    (∀ h, h < J → |X h - D h - E h| ≤ t) →
    (∀ h, h < J → |Y h - D (h+1)| ≤ t) →
    (∀ h, h < J → X h ≤ c + ρ * Y h) →
    D 0 + ∑ h ∈ range J, E h ≤ ρ^J * (J*(c + (1+ρ)*t))

theorem marked_training : marked_training_stmt := by
  intro D E X Y ρ c t J hr hj hc ht he hx hy hz
  let b : ℕ → ℝ := fun _ => c + (1+ρ)*t
  have hp : 0 ≤ ρ := zero_le_one.trans hr
  have hb : ∀ h, h < J → 0 ≤ b h := by
    intro h _
    unfold b
    positivity
  have hl : ∀ h, h < J → D h + E h ≤ b h + ρ*D (h+1) := by
    intro h hh
    unfold b
    linarith only [(abs_le.mp (hx h hh)).1, hz h hh,
      mul_le_mul_of_nonneg_left (abs_le.mp (hy h hh)).2 hp]
  simpa [b, mul_add] using layer_budget hr hj he hb hl

/-! ## Dispersion of adaptive targets

The two samples may be dependent. No entry of the second sample is
required to be fixed before observing the first. -/

def centered {n} (x : Vec n) : Vec n := fun i => x i - empirical x
def energy {n} (x : Vec n) : ℝ := ∑ i, x i ^ 2
def Spread {n} (x : Vec n) (s : ℝ) := 0 ≤ s ∧ energy (centered x) = n*s^2

def centered_tally_stmt : Prop :=
  ∀ {n} (x : Vec n), 0 < n → tally (centered x) = 0

theorem centered_tally : centered_tally_stmt := by
  intro n x hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (n:ℝ)*empirical x = tally x := mul_div_cancel₀ _ hp.ne'
  change (∑ i, (x i - empirical x)) = 0
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, h]
  exact sub_self _

def projection_stmt : Prop :=
  ∀ {n} (x : Vec n), 0 < n →
    energy x = energy (centered x) + n * (empirical x)^2

theorem projection : projection_stmt := by
  intro n x hn
  calc
    _ = ∑ i, ((centered x i)^2 + (2*empirical x) * centered x i + (empirical x)^2) := by
      refine sum_congr rfl fun i _ => ?_
      unfold centered
      ring
    _ = _ := by
      have h := centered_tally x hn
      unfold tally at h
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h, mul_zero, add_zero,
        sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      rfl

def center_delta_stmt : Prop :=
  ∀ {n} (x y : Vec n), centered (fun i => y i - x i) =
    fun i => centered y i - centered x i

theorem center_delta : center_delta_stmt := by
  intro n x y
  funext i
  unfold centered empirical tally
  rw [sum_sub_distrib, sub_div]
  ring

def energy_difference_stmt : Prop :=
  ∀ {n} {x y : Vec n} {r s : ℝ}, 0 ≤ r → 0 ≤ s →
    energy x = n*r^2 → energy y = n*s^2 →
    n*(s-r)^2 ≤ energy (fun i => y i - x i)

theorem energy_difference : energy_difference_stmt := by
  intro n x y r s hr hs hx hy
  unfold energy at hx hy
  have hcs := sum_mul_sq_le_sq_mul_sq univ x y
  rw [hx, hy] at hcs
  have hu : ∑ i, x i*y i ≤ (n:ℝ)*r*s := by
    have hp : 0 ≤ (n:ℝ)*r*s := by positivity
    nlinarith only [hcs, hp]
  have hd : energy (fun i => y i - x i) =
      (∑ i, y i^2) + (∑ i, x i^2) - 2 * (∑ i, x i*y i) := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hd, hx, hy]
  linarith only [hu]

def empirical_shift_stmt : Prop :=
  ∀ {n} {x y : Vec n} {r s J : ℝ}, 0 < n → Spread x r → Spread y s →
    (∀ i, 0 ≤ y i - x i) → (∀ i, y i - x i ≤ J) →
    (s-r)^2 ≤ J * empirical (fun i => y i - x i)

theorem empirical_shift : empirical_shift_stmt := by
  intro n x y r s J hn hx hy hl hu
  let d : Vec n := fun i => y i - x i
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := energy_difference hx.1 hy.1 hx.2 hy.2
  have h₀ : (n:ℝ)*(s-r)^2 ≤ energy (centered d) := by
    unfold d
    rw [center_delta]
    exact he
  have h₁ : energy (centered d) ≤ energy d := by
    rw [projection d hn]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : energy d ≤ J * tally d := by
    unfold energy tally
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hu i) (hl i)
  have hm : (n:ℝ)*empirical d = tally d := mul_div_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ hp
  change (n:ℝ)*(s-r)^2 ≤ (n:ℝ)*(J*empirical d)
  rw [mul_left_comm, hm]
  exact h₀.trans (h₁.trans h₂)

def young_shift_stmt : Prop :=
  ∀ {x y z : ℝ}, 0 ≤ y → 0 ≤ z → x^2 ≤ y*z → 6*x ≤ y + 9*z

theorem young_shift : young_shift_stmt := by
  intro x y z hy hz h
  have hs : (6*x)^2 ≤ (y+9*z)^2 := by linarith only [h, sq_nonneg (y-9*z)]
  have hp : 0 ≤ y+9*z := by positivity
  nlinarith only [hs, hp]

def estimate (x s J u : ℝ) := x + 6*u*s + 45*J*u^2

def estimate_interval_stmt : Prop :=
  ∀ {x d r s J u μ : ℝ}, 1 ≤ J → 0 ≤ d →
    |x-μ| ≤ 6*u*r + 36*J*u^2 → (s-r)^2 ≤ J*d →
    μ ≤ estimate (x+d) s J u ∧
    estimate (x+d) s J u - μ ≤ (1+1/J)*d + 12*u*r + 90*J^2*u^2

theorem estimate_interval : estimate_interval_stmt := by
  intro x d r s J u μ hj hd h hs
  have hp : 0 < J := lt_of_lt_of_le zero_lt_one hj
  have ha : (u*(r-s))^2 ≤ d*(J*u^2) := by
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg u)]
  have hb : (u*(s-r))^2 ≤ (d/J)*(J^2*u^2) := by
    rw [show d/J*(J^2*u^2) = d*(J*u^2) by field_simp]
    linarith only [ha]
  have hl := young_shift hd (show 0 ≤ J*u^2 by positivity) ha
  have hu := young_shift (div_nonneg hd hp.le) (show 0 ≤ J^2*u^2 by positivity) hb
  have hj' : J*u^2 ≤ J^2*u^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hj]) (sq_nonneg u)
  unfold estimate
  constructor
  · linarith only [hl, (abs_le.mp h).1]
  · rw [add_mul, one_mul, show 1/J*d = d/J by ring]
    linarith only [hu, (abs_le.mp h).2, hj']

def adaptive_bonus_stmt : Prop :=
  ∀ {n} {x y : Vec n} {r s J u μ q : ℝ}, 0 < n → 1 ≤ J →
    Spread x r → Spread y s → (∀ i, 0 ≤ y i - x i) →
    (∀ i, y i - x i ≤ J) → μ ≤ q →
    |empirical x-μ| ≤ 6*u*r + 36*J*u^2 →
    μ ≤ min q (estimate (empirical y) s J u) ∧
    min q (estimate (empirical y) s J u) - μ ≤
      (1+1/J)*empirical (fun i => y i - x i) + 12*u*r + 90*J^2*u^2

theorem adaptive_bonus : adaptive_bonus_stmt := by
  intro n x y r s J u μ q hn hj hx hy hl hu hq h
  let d := empirical (fun i => y i - x i)
  have hd : 0 ≤ d := div_nonneg (sum_nonneg fun i _ => hl i) (by positivity)
  have hm : empirical x + d = empirical y := by
    unfold d empirical tally
    rw [sum_sub_distrib, sub_div]
    ring
  have he := estimate_interval hj hd h (empirical_shift hn hx hy hl hu)
  rw [hm] at he
  exact ⟨le_min hq he.1, (sub_le_sub_right (min_le_right q _) μ).trans he.2⟩

def square_account_stmt : Prop :=
  ∀ {x v μ J : ℝ}, μ ≤ v → v ≤ J →
    (x-μ)^2 ≤ x^2 - v^2 + 2*J*(v-μ) + 2*μ*(μ-x)

theorem square_account : square_account_stmt := by
  intro x v μ J hμ hv
  have h : (v+μ)*(v-μ) ≤ (2*J)*(v-μ) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hμ)
  linarith only [h]

/-! ## Testing the hidden good action -/

def binary_information_stmt : Prop :=
  ∀ t : ℝ, (1/2+t-1/2)^2 / (1/2) + (1/2-t-1/2)^2 / (1/2) = 4*t^2

theorem binary_information : binary_information_stmt := by
  intro t
  ring

def binary_KL_stmt : Prop :=
  ∀ {t : ℝ}, 0 ≤ t → t ≤ 1/16 →
    (1/2+t)*Real.log ((1/2+t)/(1/2)) + (1/2-t)*Real.log ((1/2-t)/(1/2)) ≤ 4*t^2

theorem binary_KL : binary_KL_stmt := by
  intro t ht hh
  have hal (x : ℝ) (hx : 0 < x) : x*Real.log (x/(1/2)) ≤ x*(x/(1/2)-1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hx.le
  linarith only [hal (1/2+t) (by linarith), hal (1/2-t) (by linarith)]

def testing_sum_stmt : Prop :=
  ∀ {B} {p a v : Vec B} {K n t : ℝ},
    2 ≤ (B:ℝ) → 0 ≤ K → 0 < n → 256*t^2*K ≤ n*B →
    tally p ≤ K → (∀ i, n*(v i)^2 ≤ 2*t^2*p i) →
    (∀ i, a i ≤ p i + K*v i) → tally a ≤ 2*K*B/3

theorem testing_sum : testing_sum_stmt := by
  intro B p a v K n t hb hk hn ht hp hv ha
  have h : n*energy v ≤ (2*t^2)*tally p := by
    unfold energy tally
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun i _ => hv i
  have he : energy v ≤ (B:ℝ)/128 := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h, ht, mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*t^2 by positivity)]
  have hc : (tally v)^2 ≤ (B:ℝ)*energy v := by
    simpa [tally, energy] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin B => (1:ℝ)) v
  have ht' : tally v ≤ (B:ℝ)/6 := by
    have hl := mul_le_mul_of_nonneg_left he (show 0 ≤ (B:ℝ) by positivity)
    have hu : (tally v)^2 ≤ ((B:ℝ)/6)^2 := by
      linarith only [hc, hl, sq_nonneg (B:ℝ)]
    nlinarith only [hu, hb]
  have hu : tally a ≤ tally p + K*tally v := by
    unfold tally
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => ha i
  linarith only [hu, hp, mul_le_mul_of_nonneg_left ht' hk,
    mul_le_mul_of_nonneg_left hb hk]

def context_payment_stmt : Prop :=
  ∀ {B} {p a v : Vec B} {K n t C W : ℝ},
    2 ≤ (B:ℝ) → 0 ≤ K → 0 < n → 256*t^2*K ≤ n*B →
    tally p ≤ K → (∀ i, n*(v i)^2 ≤ 2*t^2*p i) →
    (∀ i, a i ≤ p i + K*v i) → (C+W)*B + tally a = K*B → K/3 ≤ C+W

theorem context_payment : context_payment_stmt := by
  intro B p a v K n t C W hb hk hn ht hp hv ha hm
  have h := testing_sum hb hk hn ht hp hv ha
  apply le_of_mul_le_mul_right _ (show 0 < (B:ℝ) by linarith)
  linarith only [h, hm]

/-! ## One step of the multi-budget extension -/

def allocation {n} (a : Vec n) := 1 / (1 + tally a)
def combined {n} (a : Vec n) (x : ℝ) (y : Vec n) :=
  allocation a * (x + reward a y)

def archive_weights_stmt : Prop :=
  ∀ {n} {a : Vec n}, (∀ i, 0 ≤ a i) →
    0 < allocation a ∧ allocation a ≤ 1 ∧
    allocation a + tally (fun i => allocation a * a i) = 1

theorem archive_weights : archive_weights_stmt := by
  intro n a ha
  have h : 0 ≤ tally a := sum_nonneg fun i _ => ha i
  have hp : 0 < 1+tally a := by linarith
  have hm : allocation a * (1+tally a) = 1 := div_mul_cancel₀ 1 hp.ne'
  refine ⟨div_pos zero_lt_one hp, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  rw [show tally (fun i => allocation a * a i) = allocation a*tally a by
    unfold tally; rw [mul_sum]]
  linarith only [hm]

def archive_cost_stmt : Prop :=
  ∀ {n m} {a : Vec n} {c u : Vec m} {C U : Joint m n},
    (∀ i, 0 ≤ a i) → (∀ j, c j ≤ u j) → (∀ j i, C j i ≤ U j i) →
    (∀ j, reward a (U j) ≤ -u j) → ∀ j, combined a (c j) (C j) ≤ 0

theorem archive_cost : archive_cost_stmt := by
  intro n m a c u C U ha hc hu h j
  have hi : reward a (C j) ≤ reward a (U j) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu j i) (ha i)
  exact mul_nonpos_of_nonneg_of_nonpos (archive_weights ha).1.le
    (by linarith only [h j, hi, hc j])

def archive_charge_stmt : Prop :=
  ∀ {n} {a f r : Vec n} {V R s D : ℝ}, (∀ i, 0 ≤ a i) →
    (∀ i, V+f i ≤ r i) → -s-D ≤ reward a f →
    V - combined a R r ≤ allocation a * (V-R+s+D)

theorem archive_charge : archive_charge_stmt := by
  intro n a f r V R s D ha hr hf
  have h : tally a * V + reward a f ≤ reward a r := by
    unfold reward tally
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hr i) (ha i)
  have hm : allocation a * (1+tally a) = 1 :=
    div_mul_cancel₀ _ (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (show 0 ≤ tally a from sum_nonneg fun i _ => ha i)))
  have hp := (archive_weights ha).1.le
  unfold combined
  linarith only [mul_le_mul_of_nonneg_left h hp, mul_le_mul_of_nonneg_left hf hp,
    congrArg (fun x => x * V) hm]

def archive_failure_stmt : Prop :=
  ∀ {g w D e m X : ℝ}, 0 < m → D/(2*m) < g+2*w → e ≤ 2*w →
    X ≤ g+e+D → X ≤ (1+2*m)*g + (2+4*m)*w

theorem archive_failure : archive_failure_stmt := by
  intro g w D e m X hm h he hx
  have hd := (div_lt_iff₀ (show 0 < 2*m by positivity)).mp h
  linarith only [he, hx, hd]

end

end SafePrices

-- Public statement comparisons and dependency reports.
example : SafePrices.margin_stmt := SafePrices.margin
#print axioms SafePrices.margin
example : SafePrices.margin_passes_stmt := SafePrices.margin_passes
#print axioms SafePrices.margin_passes
example : SafePrices.price_cap_stmt := SafePrices.price_cap
#print axioms SafePrices.price_cap
example : SafePrices.initial_account_stmt := SafePrices.initial_account
#print axioms SafePrices.initial_account
example : SafePrices.geometry_stmt := SafePrices.geometry
#print axioms SafePrices.geometry
example : SafePrices.accurate_sign_stmt := SafePrices.accurate_sign
#print axioms SafePrices.accurate_sign
example : SafePrices.left_quote_stmt := SafePrices.left_quote
#print axioms SafePrices.left_quote
example : SafePrices.right_quote_stmt := SafePrices.right_quote
#print axioms SafePrices.right_quote
example : SafePrices.save_left_stmt := SafePrices.save_left
#print axioms SafePrices.save_left
example : SafePrices.save_right_stmt := SafePrices.save_right
#print axioms SafePrices.save_right
example : SafePrices.save_zero_stmt := SafePrices.save_zero
#print axioms SafePrices.save_zero
example : SafePrices.opposite_ne_stmt := SafePrices.opposite_ne
#print axioms SafePrices.opposite_ne
example : SafePrices.probability_stmt := SafePrices.probability
#print axioms SafePrices.probability
example : SafePrices.balance_stmt := SafePrices.balance
#print axioms SafePrices.balance
example : SafePrices.mix_order_stmt := SafePrices.mix_order
#print axioms SafePrices.mix_order
example : SafePrices.mix_constant_stmt := SafePrices.mix_constant
#print axioms SafePrices.mix_constant
example : SafePrices.pair_safe_stmt := SafePrices.pair_safe
#print axioms SafePrices.pair_safe
example : SafePrices.pair_charge_stmt := SafePrices.pair_charge
#print axioms SafePrices.pair_charge
example : SafePrices.quote_error_stmt := SafePrices.quote_error
#print axioms SafePrices.quote_error
example : SafePrices.failure_stmt := SafePrices.failure
#print axioms SafePrices.failure
example : SafePrices.endpoint_error_stmt := SafePrices.endpoint_error
#print axioms SafePrices.endpoint_error
example : SafePrices.failed_charge_stmt := SafePrices.failed_charge
#print axioms SafePrices.failed_charge
example : SafePrices.narrow_charge_stmt := SafePrices.narrow_charge
#print axioms SafePrices.narrow_charge
example : SafePrices.scaled_charge_stmt := SafePrices.scaled_charge
#print axioms SafePrices.scaled_charge
example : SafePrices.joined_guarantee_stmt := SafePrices.joined_guarantee
#print axioms SafePrices.joined_guarantee
example : SafePrices.alone_charge_stmt := SafePrices.alone_charge
#print axioms SafePrices.alone_charge
example : SafePrices.episode_guarantee_stmt := SafePrices.episode_guarantee
#print axioms SafePrices.episode_guarantee
example : SafePrices.scalar_return_stmt := SafePrices.scalar_return
#print axioms SafePrices.scalar_return
example : SafePrices.price_relaxation_stmt := SafePrices.price_relaxation
#print axioms SafePrices.price_relaxation
example : SafePrices.prefix_mean_stmt := SafePrices.prefix_mean
#print axioms SafePrices.prefix_mean
example : SafePrices.bound_valid_stmt := SafePrices.bound_valid
#print axioms SafePrices.bound_valid
example : SafePrices.cumulative_gap_stmt := SafePrices.cumulative_gap
#print axioms SafePrices.cumulative_gap
example : SafePrices.exact_transfer_stmt := SafePrices.exact_transfer
#print axioms SafePrices.exact_transfer
example : SafePrices.centered_second_stmt := SafePrices.centered_second
#print axioms SafePrices.centered_second
example : SafePrices.branch_square_stmt := SafePrices.branch_square
#print axioms SafePrices.branch_square
example : SafePrices.finite_noise_stmt := SafePrices.finite_noise
#print axioms SafePrices.finite_noise
example : SafePrices.positive_sum_stmt := SafePrices.positive_sum
#print axioms SafePrices.positive_sum
example : SafePrices.total_regret_stmt := SafePrices.total_regret
#print axioms SafePrices.total_regret
example : SafePrices.triangle_stmt := SafePrices.triangle
#print axioms SafePrices.triangle
example : SafePrices.joint_triangle_stmt := SafePrices.joint_triangle
#print axioms SafePrices.joint_triangle
example : SafePrices.marginal_contract_stmt := SafePrices.marginal_contract
#print axioms SafePrices.marginal_contract
example : SafePrices.split_row_stmt := SafePrices.split_row
#print axioms SafePrices.split_row
example : SafePrices.split_isometry_stmt := SafePrices.split_isometry
#print axioms SafePrices.split_isometry
example : SafePrices.normalization_stmt := SafePrices.normalization
#print axioms SafePrices.normalization
example : SafePrices.zero_mass_stmt := SafePrices.zero_mass
#print axioms SafePrices.zero_mass
example : SafePrices.divide_complete_stmt := SafePrices.divide_complete
#print axioms SafePrices.divide_complete
example : SafePrices.policy_correct_stmt := SafePrices.policy_correct
#print axioms SafePrices.policy_correct
example : SafePrices.action_error_stmt := SafePrices.action_error
#print axioms SafePrices.action_error
example : SafePrices.propagate_stmt := SafePrices.propagate
#print axioms SafePrices.propagate
example : SafePrices.transpose_cost_stmt := SafePrices.transpose_cost
#print axioms SafePrices.transpose_cost
example : SafePrices.carry_contract_stmt := SafePrices.carry_contract
#print axioms SafePrices.carry_contract
example : SafePrices.refresh_step_stmt := SafePrices.refresh_step
#print axioms SafePrices.refresh_step
example : SafePrices.prefix_refresh_stmt := SafePrices.prefix_refresh
#print axioms SafePrices.prefix_refresh
example : SafePrices.rollout_error_stmt := SafePrices.rollout_error
#print axioms SafePrices.rollout_error
example : SafePrices.signal_control_stmt := SafePrices.signal_control
#print axioms SafePrices.signal_control
example : SafePrices.reserve_safe_stmt := SafePrices.reserve_safe
#print axioms SafePrices.reserve_safe
example : SafePrices.reserve_margin_stmt := SafePrices.reserve_margin
#print axioms SafePrices.reserve_margin
example : SafePrices.geometric_blend_stmt := SafePrices.geometric_blend
#print axioms SafePrices.geometric_blend
example : SafePrices.positive_floor_stmt := SafePrices.positive_floor
#print axioms SafePrices.positive_floor
example : SafePrices.move_target_stmt := SafePrices.move_target
#print axioms SafePrices.move_target
example : SafePrices.move_growth_stmt := SafePrices.move_growth
#print axioms SafePrices.move_growth
example : SafePrices.move_regret_stmt := SafePrices.move_regret
#print axioms SafePrices.move_regret
example : SafePrices.terminal_excess_stmt := SafePrices.terminal_excess
#print axioms SafePrices.terminal_excess
example : SafePrices.safe_forces_payment_stmt := SafePrices.safe_forces_payment
#print axioms SafePrices.safe_forces_payment
example : SafePrices.total_payment_stmt := SafePrices.total_payment
#print axioms SafePrices.total_payment
example : SafePrices.probability_floor_stmt := SafePrices.probability_floor
#print axioms SafePrices.probability_floor
example : SafePrices.joint_floor_stmt := SafePrices.joint_floor
#print axioms SafePrices.joint_floor
example : SafePrices.inverse_margin_stmt := SafePrices.inverse_margin
#print axioms SafePrices.inverse_margin
example : SafePrices.tight_mix_stmt := SafePrices.tight_mix
#print axioms SafePrices.tight_mix
example : SafePrices.example_optimum_stmt := SafePrices.example_optimum
#print axioms SafePrices.example_optimum
example : SafePrices.initial_book_stmt := SafePrices.initial_book
#print axioms SafePrices.initial_book
example : SafePrices.positive_training_stmt := SafePrices.positive_training
#print axioms SafePrices.positive_training
example : SafePrices.positive_retention_stmt := SafePrices.positive_retention
#print axioms SafePrices.positive_retention
example : SafePrices.previous_stage_stmt := SafePrices.previous_stage
#print axioms SafePrices.previous_stage
example : SafePrices.partial_stage_stmt := SafePrices.partial_stage
#print axioms SafePrices.partial_stage
example : SafePrices.stage_ratio_stmt := SafePrices.stage_ratio
#print axioms SafePrices.stage_ratio
example : SafePrices.layers_stmt := SafePrices.layers
#print axioms SafePrices.layers
example : SafePrices.layer_budget_stmt := SafePrices.layer_budget
#print axioms SafePrices.layer_budget
example : SafePrices.marked_training_stmt := SafePrices.marked_training
#print axioms SafePrices.marked_training
example : SafePrices.centered_tally_stmt := SafePrices.centered_tally
#print axioms SafePrices.centered_tally
example : SafePrices.projection_stmt := SafePrices.projection
#print axioms SafePrices.projection
example : SafePrices.center_delta_stmt := SafePrices.center_delta
#print axioms SafePrices.center_delta
example : SafePrices.energy_difference_stmt := SafePrices.energy_difference
#print axioms SafePrices.energy_difference
example : SafePrices.empirical_shift_stmt := SafePrices.empirical_shift
#print axioms SafePrices.empirical_shift
example : SafePrices.young_shift_stmt := SafePrices.young_shift
#print axioms SafePrices.young_shift
example : SafePrices.estimate_interval_stmt := SafePrices.estimate_interval
#print axioms SafePrices.estimate_interval
example : SafePrices.adaptive_bonus_stmt := SafePrices.adaptive_bonus
#print axioms SafePrices.adaptive_bonus
example : SafePrices.square_account_stmt := SafePrices.square_account
#print axioms SafePrices.square_account
example : SafePrices.binary_information_stmt := SafePrices.binary_information
#print axioms SafePrices.binary_information
example : SafePrices.binary_KL_stmt := SafePrices.binary_KL
#print axioms SafePrices.binary_KL
example : SafePrices.testing_sum_stmt := SafePrices.testing_sum
#print axioms SafePrices.testing_sum
example : SafePrices.context_payment_stmt := SafePrices.context_payment
#print axioms SafePrices.context_payment
example : SafePrices.archive_weights_stmt := SafePrices.archive_weights
#print axioms SafePrices.archive_weights
example : SafePrices.archive_cost_stmt := SafePrices.archive_cost
#print axioms SafePrices.archive_cost
example : SafePrices.archive_charge_stmt := SafePrices.archive_charge
#print axioms SafePrices.archive_charge
example : SafePrices.archive_failure_stmt := SafePrices.archive_failure
#print axioms SafePrices.archive_failure

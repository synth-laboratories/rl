import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
# Paying for side observations in a feedback graph

The finite experiment below lets both free readings and paid readings
depend on the entire outcome.  Orthogonality is required of the capped
coin likelihoods, never of the actions chosen by the learner.
-/

open Finset Filter Topology

namespace SideObservation
noncomputable section

/-! ## Finite averaging and a square-function estimate -/

def av {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ w, p w * f w

def av_mono_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] {p : Ω → ℝ}, (∀ w, 0 ≤ p w) →
    ∀ {f g : Ω → ℝ}, (∀ w, f w ≤ g w) → av p f ≤ av p g

theorem av_mono : av_mono_stmt := by
  intro Ω inst p hp f g h
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (hp w)

def av_pos_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] {p f : Ω → ℝ},
    (∀ w, 0 ≤ p w) → (∀ w, 0 ≤ f w) → 0 ≤ av p f

theorem av_pos : av_pos_stmt := by
  intro Ω inst p f hp hf
  exact sum_nonneg fun w _ => mul_nonneg (hp w) (hf w)

def av_add_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] (p f g : Ω → ℝ),
    av p (fun w => f w + g w) = av p f + av p g

theorem av_add : av_add_stmt := by
  intro Ω inst p f g
  simp only [av, mul_add, sum_add_distrib]

def av_sub_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] (p f g : Ω → ℝ),
    av p (fun w => f w - g w) = av p f - av p g

theorem av_sub : av_sub_stmt := by
  intro Ω inst p f g
  simp only [av, mul_sub, sum_sub_distrib]

def av_scale_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (c : ℝ) (f : Ω → ℝ),
    av p (fun w => c * f w) = c * av p f

theorem av_scale : av_scale_stmt := by
  intro Ω inst p c f
  unfold av
  rw [mul_sum]
  exact sum_congr rfl fun w _ => mul_left_comm _ _ _

def av_const_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] {p : Ω → ℝ}, (∑ w, p w) = 1 →
    ∀ c : ℝ, av p (fun _ => c) = c

theorem av_const : av_const_stmt := by
  intro Ω inst p hp c
  rw [av, ← sum_mul, hp, one_mul]

def av_sum_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω] (p : Ω → ℝ)
    (f : I → Ω → ℝ), av p (fun w => ∑ i, f i w) = ∑ i, av p (f i)

theorem av_sum : av_sum_stmt := by
  intro I Ω ii io p f
  simp only [av, mul_sum]
  rw [sum_comm]

def av_sq_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p : Ω → ℝ} {Z : I → Ω → ℝ},
    (∀ i j, i ≠ j → av p (fun w => Z i w * Z j w) = 0) →
    ∀ b : I → ℝ, av p (fun w => (∑ i, b i * Z i w)^2) =
      ∑ i, (b i)^2 * av p (fun w => Z i w ^ 2)

theorem av_sq : av_sq_stmt := by
  intro I Ω ii io p Z ho b
  classical
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [av_sum p (fun i w => ∑ j, b i * Z i w * (b j * Z j w))]
  refine sum_congr rfl fun i _ => ?_
  rw [av_sum p (fun j w => b i * Z i w * (b j * Z j w))]
  rw [sum_eq_single i]
  · rw [← av_scale]
    exact congrArg (av p) (funext fun w => by ring)
  · intro j _ hj
    change av p (fun w => b i * Z i w * (b j * Z j w)) = _
    have e : av p (fun w => b i * Z i w * (b j * Z j w)) =
        b i * b j * av p (fun w => Z i w * Z j w) := by
      rw [← av_scale]
      exact congrArg (av p) (funext fun w => by ring)
    rw [e, ho i j (Ne.symm hj), mul_zero]
  · simp

def fluct {Ω : Type} [Fintype Ω] (p y : Ω → ℝ) := av p (fun w => (y w - 1)^2)

def raw_charge {I Ω : Type} [Fintype I] [Fintype Ω] (p : Ω → ℝ)
    (Y : I → Ω → ℝ) (d u : I → ℝ) (x : Ω → ℝ) :=
  av p (fun w => x w * ∑ i, u i * d i * Y i w)

def young_event_stmt : Prop := ∀ {x z t : ℝ}, 0 ≤ x → x ≤ 1 → 0 < t →
    x * z ≤ t * x + z^2 / t

theorem young_event : young_event_stmt := by
  intro x z t hx hu ht
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  have v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hx) (sq_nonneg t)
  nlinarith [sq_nonneg (t*x - z), sq_nonneg z]

def row_price_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p x : Ω → ℝ} {Y : I → Ω → ℝ} {u d : I → ℝ} {c h : ℝ},
    (∀ w, 0 ≤ p w) →
    (∀ i j, i ≠ j → av p (fun w => (Y i w - 1)*(Y j w - 1)) = 0) →
    (∀ w, 0 ≤ x w) → (∀ w, x w ≤ 1) → 0 < c → 1 ≤ h →
    (∑ i, u i * d i) ≤ c →
    raw_charge p Y d u x ≤ 2*h*c * av p x +
      (∑ i, u i ^ 2 / c * (d i ^ 2 * fluct p (Y i))) / h

theorem row_price : row_price_stmt := by
  intro I Ω ii io p x Y u d c h hp ho hx hx' hc hh hmass
  let Z := fun w => ∑ i, (u i * d i) * (Y i w - 1)
  have hZ : av p (fun w => Z w ^ 2) = ∑ i, (u i * d i)^2 * fluct p (Y i) :=
    av_sq (p := p) (Z := fun i w => Y i w - 1) ho (fun i => u i * d i)
  have hh' : 0 < h := by linarith
  calc
    _ ≤ av p (fun w => 2*h*c * x w + (h*c)⁻¹ * (Z w)^2) := by
      apply av_mono hp
      intro w
      have e : Z w = (∑ i, u i * d i * Y i w) - ∑ i, u i * d i := by
        simp only [Z, mul_sub, mul_one, sum_sub_distrib]
      have bound := young_event (z := Z w) (hx w) (hx' w) (mul_pos hh' hc)
      have mass : (∑ i, u i * d i) ≤ h*c := hmass.trans (le_mul_of_one_le_left hc.le hh)
      rw [show (∑ i, u i * d i * Y i w) = Z w + ∑ i, u i * d i by linarith]
      rw [div_eq_inv_mul] at bound
      linarith only [bound, mul_le_mul_of_nonneg_left mass (hx w)]
    _ = _ := by
      rw [av_add, av_scale, av_scale, hZ]
      congr 1
      rw [mul_sum, sum_div]
      exact sum_congr rfl fun i _ => by field_simp

/-- One index for each pair consisting of a row and a reading level.
    A possibly history-dependent reading is represented by x. -/
structure Readings (I R Ω : Type) where
  cost : R → ℝ
  mask : R → I → ℝ
  useRow : R → Ω → ℝ

def Readings.cover {I R Ω : Type} [Fintype R] (D : Readings I R Ω) (i : I) (w : Ω) :=
  ∑ j, D.useRow j w * D.mask j i

structure Admissible {I R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    (p : Ω → ℝ) (d r : I → ℝ) (B h T : ℝ) (D : Readings I R Ω) : Prop where
  cost : ∀ j, 0 < D.cost j
  mask : ∀ j i, 0 ≤ D.mask j i
  nonneg : ∀ j w, 0 ≤ D.useRow j w
  unit : ∀ j w, D.useRow j w ≤ 1
  load : ∀ j, (∑ i, D.mask j i * d i) ≤ D.cost j
  budget : (∑ j, D.cost j * av p (D.useRow j)) ≤ 2*T
  overlap : ∀ i, (∑ j, D.mask j i ^ 2 / D.cost j) ≤ 2*h*B*r i

def bill_stmt : Prop := ∀ {I R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    (D : Readings I R Ω) (p : Ω → ℝ) (Y : I → Ω → ℝ) (d : I → ℝ),
    (∑ i, d i * av p (fun w => Y i w * D.cover i w)) =
    ∑ j, raw_charge p Y d (D.mask j) (D.useRow j)

theorem bill : bill_stmt := by
  intro I R Ω ii ir io D p Y d
  simp only [raw_charge, Readings.cover, av, mul_sum]
  calc
    _ = ∑ w, ∑ i, ∑ j, d i * (p w * (Y i w * (D.useRow j w * D.mask j i))) := sum_comm
    _ = ∑ w, ∑ j, ∑ i, p w * (D.useRow j w * (D.mask j i * d i * Y i w)) := by
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = _ := sum_comm

def sum_price_stmt : Prop := ∀ {I R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    {D : Readings I R Ω} {p : Ω → ℝ} {Y : I → Ω → ℝ} {d r : I → ℝ} {B h T : ℝ},
    Admissible p d r B h T D → (∀ w, 0 ≤ p w) →
    (∀ i j, i ≠ j → av p (fun w => (Y i w - 1)*(Y j w - 1)) = 0) →
    (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ r i) → (∀ i, d i * fluct p (Y i) ≤ 1/256) →
    0 ≤ B → 1 ≤ h →
    (∑ i, d i * av p (fun w => Y i w * D.cover i w)) ≤
      4*h*T + B*(∑ i, d i * r i)/128

theorem sum_price : sum_price_stmt := by
  intro I R Ω ii ir io D p Y d r B h T a hp ho hd hr hv hB hh
  have hh' : 0 < h := by linarith
  rw [bill]
  apply le_trans (sum_le_sum (s := univ) (fun j _ =>
    row_price hp ho (a.nonneg j) (a.unit j) (a.cost j) hh (a.load j)))
  rw [sum_add_distrib]
  apply add_le_add
  · simp_rw [mul_assoc (2*h)]
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left a.budget (show 0 ≤ 2*h by positivity)]
  · rw [← sum_div, sum_comm, div_le_iff₀ hh']
    simp_rw [← sum_mul]
    rw [mul_sum, sum_div, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hvi : 0 ≤ fluct p (Y i) := av_pos hp fun _ => sq_nonneg _
    apply le_trans (mul_le_mul_of_nonneg_right (a.overlap i) (by positivity))
    have k := mul_le_mul_of_nonneg_left (hv i)
      (show 0 ≤ 2*h*B*r i*d i from mul_nonneg
        (mul_nonneg (by positivity) (hr i)) (hd i))
    linarith only [k]

/-! ## Clipping only the likelihoods used to charge long exposures -/

def clipped (d y : ℝ) : ℝ := min y (32/d)

def clip_cost_stmt : Prop := ∀ {d y : ℝ}, 0 < d → d * clipped d y ≤ 32

theorem clip_cost : clip_cost_stmt := by
  intro d y hd
  rw [mul_comm, ← le_div_iff₀ hd]
  exact min_le_right _ _

def above_clip_stmt : Prop := ∀ {d : ℝ}, 0 < d → ∀ y,
    y - clipped d y ≤ d/32 * y^2

theorem above_clip : above_clip_stmt := by
  intro d hd y
  unfold clipped
  by_cases e : y ≤ 32/d
  · rw [min_eq_left e, sub_self]
    positivity
  rw [min_eq_right (not_le.mp e).le]
  have t : 32 ≤ y * d := ((div_lt_iff₀ hd).mp (not_le.mp e)).le
  have hy : 0 ≤ y := le_trans (by positivity) (not_le.mp e).le
  nlinarith [mul_le_mul_of_nonneg_left t hy, show (0:ℝ) < 32/d by positivity]

def excess_clip_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] {p Y : Ω → ℝ} {d : ℝ},
    (∀ w, 0 ≤ p w) → (∑ w, p w) = 1 → av p Y = 1 →
    0 < d → d ≤ 1 → d * fluct p Y ≤ 1/256 →
    av p (fun w => Y w - clipped d (Y w)) ≤ 1/16

theorem excess_clip : excess_clip_stmt := by
  intro Ω io p Y d hp hn hY hd hu hv
  have e : av p (fun w => Y w ^ 2) = fluct p Y + 1 := by
    have eq : (fun w => Y w^2) = fun w => ((Y w-1)^2 + 2*Y w) - 1 :=
      funext fun w => by ring
    rw [eq, av_sub, av_add, av_scale, av_const hn, hY]
    unfold fluct
    ring
  apply le_trans (av_mono hp (f := fun w => Y w - clipped d (Y w))
    (fun w => above_clip hd (Y w)))
  rw [av_scale, e]
  linarith

def play_price_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p : Ω → ℝ} {Y X : I → Ω → ℝ} {w : I → ℝ},
    (∀ o, 0 ≤ p o) → (∑ o, p o) = 1 → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
    (∀ i, w i * fluct p (Y i) ≤ 1/64) →
    (∀ i o, 0 ≤ X i o) → (∀ o, (∑ i, X i o) ≤ 1) →
    (∑ i, w i * av p (fun o => Y i o * X i o)) ≤
      17/16 + (∑ i, w i)/16

theorem play_price : play_price_stmt := by
  intro I Ω ii io p Y X w hp hn hw hu hv hx hs
  have one : ∀ i o, X i o ≤ 1 := fun i o =>
    (single_le_sum (f := fun j => X j o) (fun j _ => hx j o) (mem_univ i)).trans (hs o)
  have mass : (∑ i, av p (X i)) ≤ 1 := by
    rw [← av_sum p X, ← av_const hn 1]
    exact av_mono hp hs
  calc
    _ ≤ ∑ i, ((17/16) * av p (X i) + w i/16) := by
      refine sum_le_sum fun i _ => ?_
      apply le_trans (b := av p (fun o => 17/16 * X i o + 4*w i^2*(Y i o-1)^2))
      · rw [← av_scale]
        apply av_mono hp
        intro o
        have t := mul_le_mul_of_nonneg_right (hu i) (hx i o)
        have v := mul_le_mul_of_nonneg_right (one i o) (hx i o)
        linarith only [t, v, sq_nonneg (8*w i*(Y i o - 1)-X i o)]
      rw [av_add, av_scale, av_scale]
      have t := mul_le_mul_of_nonneg_left (hv i) (hw i)
      unfold fluct at t
      linarith only [t]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div]
      linarith

def couple_stmt : Prop := ∀ {x t y d r B v m : ℝ}, 0 ≤ x → t ≤ 1 →
    0 ≤ y → 0 < d → 0 ≤ r → 0 < B → 0 ≤ v → 0 ≤ m →
    (t = x ∨ B*r ≤ 2*(v+m)) →
    d*r * (y*t) ≤ d*r * (y*x) + d*r * (y - clipped d y) +
      (2/B) * (d * (y*v) + d * (clipped d y*m))

theorem couple : couple_stmt := by
  intro x t y d r B v m hx ht hy hd hr hB hv hm e
  have hc : 0 ≤ clipped d y := le_min hy (by positivity)
  have hu : clipped d y ≤ y := min_le_left _ _
  rcases e with eq | hit
  · subst t
    have h0 := mul_nonneg (show 0 ≤ d*r by positivity) (sub_nonneg.mpr hu)
    have h1 : 0 ≤ (2/B) * (d * (y*v) + d * (clipped d y*m)) := by positivity
    linarith
  have h1 : d*r*(clipped d y) ≤ (2/B) * (d * (y*v) + d * (clipped d y*m)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hB]
    linarith only [mul_le_mul_of_nonneg_left hit (mul_nonneg hd.le hc),
      mul_le_mul_of_nonneg_left hu (mul_nonneg hd.le hv)]
  have h2 := mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg hd.le hr) hy)
  have h3 : 0 ≤ d*r*(y*x) := by positivity
  linarith only [h1, h2, h3]

def target_bill_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] {p Y x t v m : Ω → ℝ}
    {d r B : ℝ}, (∀ w, 0 ≤ p w) → (∑ w, p w) = 1 →
    (∀ w, 0 ≤ Y w) → av p Y = 1 → 0 < d → d ≤ 1 → 0 ≤ r →
    d * fluct p Y ≤ 1/256 → 0 < B → (∀ w, 0 ≤ x w) → (∀ w, t w ≤ 1) →
    (∀ w, 0 ≤ v w) → (∀ w, 0 ≤ m w) →
    (∀ w, t w = x w ∨ B*r ≤ 2*(v w + m w)) →
    d*r * av p (fun w => Y w * t w) ≤
      d*r * av p (fun w => Y w * x w) + (d*r)/16 +
      (2/B) * (d * av p (fun w => Y w * v w) +
        d * av p (fun w => clipped d (Y w) * m w))

theorem target_bill : target_bill_stmt := by
  intro Ω io p Y x t v m d r B hp hn hy hY hd hu hr hv hB hx ht hV hm e
  have q := av_mono hp (fun w => couple (hx w) (ht w) (hy w) hd hr hB (hV w) (hm w) (e w))
  rw [av_scale, av_add, av_add, av_scale, av_scale, av_scale, av_add, av_scale, av_scale] at q
  have a := excess_clip hp hn hY hd hu hv
  linarith only [q, mul_le_mul_of_nonneg_left a (mul_nonneg hd.le hr)]

def budget_finish_stmt : Prop := ∀ {h T B W P C M : ℝ}, 4 ≤ W → 0 < B →
    16384*h*T ≤ 24*B*W → P ≤ 17/16 + W/16 →
    C ≤ 4*h*T + B*W/128 → M ≤ 66*h*T →
    P + W/16 + (2/B) * (C + M) ≤ 5*W/8

theorem budget_finish : budget_finish_stmt := by
  intro h T B W P C M hw hb scale p c m
  rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ hb]
  linarith only [scale, c, m, mul_le_mul_of_nonneg_left p hb.le,
    mul_le_mul_of_nonneg_left hw hb.le, hb]

/-! ## A uniform testing converse

Here B is the observation scale 1/(1024 δ²).  A target i has null play
fraction X i.  Multiplication by Y i changes the first capped readings.
The coupled fraction under the full alternative may be different only
if enough readings were used.  This clause is imposed path by path.
-/

structure Test (I R Ω : Type) where
  p : Ω → ℝ
  Y : I → Ω → ℝ
  d : I → ℝ
  r : I → ℝ
  X : I → Ω → ℝ
  full : I → Ω → ℝ
  extra : I → Ω → ℝ
  rows : Readings I R Ω

def Test.weight {I R Ω : Type} (F : Test I R Ω) (i : I) := F.d i * F.r i

def Test.total {I R Ω : Type} [Fintype I] (F : Test I R Ω) := ∑ i, F.weight i

def Test.remainder {I R Ω : Type} [Fintype I] [Fintype Ω] (F : Test I R Ω) :=
  ∑ i, F.d i * av F.p (fun w => clipped (F.d i) (F.Y i w) * F.extra i w)

def Test.share {I R Ω : Type} [Fintype Ω] (F : Test I R Ω) (i : I) :=
  av F.p (fun w => F.Y i w * F.full i w)

structure Valid {I R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    (F : Test I R Ω) (B h T : ℝ) : Prop where
  pos : ∀ w, 0 ≤ F.p w
  norm : (∑ w, F.p w) = 1
  y : ∀ i w, 0 ≤ F.Y i w
  ymean : ∀ i, av F.p (F.Y i) = 1
  orth : ∀ i j, i ≠ j → av F.p (fun w => (F.Y i w - 1)*(F.Y j w - 1)) = 0
  price : ∀ i, 0 < F.d i
  price_cap : ∀ i, F.d i ≤ 1
  slope : ∀ i, 0 ≤ F.r i
  prior : ∀ i, F.weight i ≤ 1
  var : ∀ i, F.d i * fluct F.p (F.Y i) ≤ 1/256
  small : ∀ i, F.weight i * fluct F.p (F.Y i) ≤ 1/64
  null_nonneg : ∀ i w, 0 ≤ F.X i w
  null_budget : ∀ w, (∑ i, F.X i w) ≤ 1
  share_bounds : ∀ i w, F.full i w ∈ Set.Icc (0 : ℝ) 1
  more : ∀ i w, 0 ≤ F.extra i w
  same : ∀ i w, F.full i w = F.X i w ∨
    B * F.r i ≤ 2 * (F.rows.cover i w + F.extra i w)
  rows : Admissible F.p F.d F.r B h T F.rows
  height : 1 ≤ h
  scale : 0 < B
  total : 4 ≤ F.total
  fit : 16384*h*T ≤ 24*B*F.total

def likelihood_budget_stmt : Prop := ∀ {I R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    {F : Test I R Ω} {B h T : ℝ}, Valid F B h T → F.remainder ≤ 66*h*T →
    (∑ i, F.weight i * F.share i) ≤ 5 * F.total / 8

theorem likelihood_budget : likelihood_budget_stmt := by
  intro I R Ω ii ir io F B h T a m
  have p := play_price a.pos a.norm
    (fun i => mul_nonneg (a.price i).le (a.slope i)) a.prior a.small a.null_nonneg a.null_budget
  have c := sum_price a.rows a.pos a.orth (fun i => (a.price i).le) a.slope
    a.var a.scale.le a.height
  have free : ∀ i w, 0 ≤ F.rows.cover i w :=
    fun i w => sum_nonneg fun j _ => mul_nonneg (a.rows.nonneg j w) (a.rows.mask j i)
  have step := fun i => target_bill a.pos a.norm (a.y i) (a.ymean i) (a.price i)
    (a.price_cap i) (a.slope i) (a.var i) a.scale (a.null_nonneg i)
    (fun w => (a.share_bounds i w).2) (free i) (a.more i) (a.same i)
  apply le_trans (sum_le_sum (s := univ) (fun i _ => step i))
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum, sum_add_distrib]
  exact budget_finish a.total a.scale a.fit p c m

def difficult_action_stmt : Prop := ∀ {I R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    {F : Test I R Ω} {B h T : ℝ}, Valid F B h T → F.remainder ≤ 66*h*T →
    ∃ i, F.share i ≤ 5/8

theorem difficult_action : difficult_action_stmt := by
  intro I R Ω ii ir io F B h T a m
  have pos : ∀ i, 0 ≤ F.weight i := fun i => mul_nonneg (a.price i).le (a.slope i)
  have w : 0 < ∑ i, F.weight i := lt_of_lt_of_le (by norm_num) a.total
  have active : ∃ i, 0 < F.weight i := by
    by_contra! z
    exact (not_le.mpr w) (sum_nonpos fun i _ => z i)
  obtain ⟨i, hwi⟩ := active
  by_contra! hz
  have t : (∑ i, F.weight i * (5/8)) < ∑ i, F.weight i * F.share i :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hz j).le (pos j))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left (hz i) hwi⟩
  rw [← sum_mul] at t
  have q := likelihood_budget a m
  unfold Test.total at q
  linarith

/-! ## Paying for selectable sensors -/

structure Sensors (I S Ω : Type) where
  mask : S → I → ℝ
  count : S → Ω → ℝ

def Sensors.seen {I S Ω : Type} [Fintype S] (A : Sensors I S Ω) (i : I) (w : Ω) :=
  ∑ s, A.count s w * A.mask s i

def Sensors.paid {I S Ω : Type} [Fintype S] (A : Sensors I S Ω) (w : Ω) :=
  ∑ s, A.count s w

def Sensors.load {I S R Ω : Type} [Fintype I] (A : Sensors I S Ω)
    (F : Test I R Ω) (s : S) (w : Ω) :=
  ∑ i, (A.mask s i * F.d i) * clipped (F.d i) (F.Y i w)

structure External {I S R Ω : Type} [Fintype S] [Fintype Ω]
    (A : Sensors I S Ω) (F : Test I R Ω) (L T : ℝ) : Prop where
  price : 1 ≤ L
  horizon : 0 ≤ T
  mask : ∀ s i, 0 ≤ A.mask s i
  unit : ∀ s i, A.mask s i ≤ 1
  count : ∀ s w, 0 ≤ A.count s w
  cap : ∀ w, A.paid w ≤ T
  mean : L * av F.p A.paid ≤ T
  covered : ∀ i w, F.extra i w ≤ A.seen i w

def aggregate_stmt : Prop := ∀ {I S R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    [Fintype S] {A : Sensors I S Ω} {F : Test I R Ω} {L B h T : ℝ} {U : Ω → ℝ},
    Valid F B h T → External A F L T →
    (∀ s w, A.load F s w ≤ U w) →
    F.remainder ≤ av F.p (fun w => U w * A.paid w)

theorem aggregate : aggregate_stmt := by
  intro I S R Ω ii ir io iS A F L B h T U v e hu
  unfold Test.remainder
  conv_lhs =>
    arg 2
    ext i
    rw [← av_scale]
  rw [← av_sum F.p (fun i w => F.d i * (clipped (F.d i) (F.Y i w) * F.extra i w))]
  apply av_mono v.pos
  intro w
  calc
    _ ≤ ∑ i, F.d i * (clipped (F.d i) (F.Y i w) * A.seen i w) := by
      refine sum_le_sum fun i _ => ?_
      have t : 0 ≤ clipped (F.d i) (F.Y i w) :=
        le_min (v.y i w) (div_nonneg (by norm_num) (v.price i).le)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e.covered i w) t) (v.price i).le
    _ = ∑ s, A.load F s w * A.count s w := by
      simp only [Sensors.load, Sensors.seen, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [Sensors.paid, mul_sum]
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hu s w) (e.count s w)

def marking_stmt : Prop := ∀ {I S R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    [Fintype S] {A : Sensors I S Ω} {F : Test I R Ω} {L B h T : ℝ},
    Valid F B h T → External A F L T →
    (∀ s, (∑ i, A.mask s i) ≤ h*L) → F.remainder ≤ 66*h*T

theorem marking : marking_stmt := by
  intro I S R Ω ii ir io iS A F L B h T v e marked
  have hh : 0 < h := lt_of_lt_of_le (by norm_num) v.height
  apply le_trans (aggregate (U := fun _ => 32*h*L) v e ?_)
  · rw [av_scale]
    linarith only [mul_le_mul_of_nonneg_left e.mean hh.le,
      mul_nonneg hh.le e.horizon]
  intro s w
  calc
    _ ≤ ∑ i, 32 * A.mask s i := by
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (clip_cost (y := F.Y i w) (v.price i))
        (e.mask s i)]
    _ ≤ _ := by rw [← mul_sum]; linarith only [marked s]

def exp_chord_stmt : Prop := ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → ∀ t : ℝ,
    Real.exp (u*t) ≤ 1 + u * (Real.exp t - 1)

theorem exp_chord : exp_chord_stmt := by
  intro u hu hu' t
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ 0) hu (sub_nonneg.mpr hu')
    (show u + (1-u) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  linarith

def exp_small_stmt : Prop := ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → Real.exp x ≤ 1 + 2*x

theorem exp_small : exp_small_stmt := by
  intro x hx hu
  have e : Real.exp 1 ≤ 3 := by
    have t := Real.exp_bound_div_one_sub_of_interval (x := 1/8) (by norm_num) (by norm_num)
    have s := pow_le_pow_left₀ (Real.exp_pos _).le t 8
    rw [← Real.exp_nat_mul] at s
    norm_num at s
    linarith
  have h := exp_chord hx hu 1
  rw [mul_one] at h
  nlinarith

def Factors {I Ω : Type} [Fintype I] [Fintype Ω] (p : Ω → ℝ) (Y : I → Ω → ℝ) :=
  ∀ g : I → ℝ → ℝ, av p (fun w => ∏ i, g i (Y i w)) =
    ∏ i, av p (fun w => g i (Y i w))

def clipped_mgf_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] {p Y : Ω → ℝ} {u d : ℝ},
    (∀ w, 0 ≤ p w) → (∑ w, p w) = 1 → (∀ w, 0 ≤ Y w) → av p Y = 1 →
    0 ≤ u → u ≤ 1 → 0 < d →
    av p (fun w => Real.exp (u*d*clipped d (Y w)/32)) ≤ Real.exp (u*d/16)

theorem clipped_mgf : clipped_mgf_stmt := by
  intro Ω io p Y u d hp hn hy hY hu hv hd
  calc
    _ ≤ av p (fun w => 1 + (u*d/16) * Y w) := by
      apply av_mono hp
      intro w
      have h : 0 ≤ clipped d (Y w) := le_min (hy w) (by positivity)
      apply le_trans (exp_small (by positivity) ?_)
      · have t : clipped d (Y w) ≤ Y w := min_le_left _ _
        linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg hu hd.le)]
      · linarith only [mul_le_mul_of_nonneg_left (clip_cost (y := Y w) hd) hu, hv]
    _ ≤ _ := by
      rw [av_add, av_const hn, av_scale, hY]
      linarith only [Real.add_one_le_exp (u*d/16)]

def row_mgf_stmt : Prop := ∀ {I S R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    [Fintype S] {A : Sensors I S Ω} {F : Test I R Ω} {L B h T : ℝ},
    Valid F B h T → External A F L T → Factors F.p F.Y →
    ∀ s, (∑ i, A.mask s i * F.d i) ≤ L →
    av F.p (fun w => Real.exp (A.load F s w / 32)) ≤ Real.exp (L/16)

theorem row_mgf : row_mgf_stmt := by
  intro I S R Ω ii ir io iS A F L B h T v e ind s hm
  simp only [Sensors.load, sum_div, Real.exp_sum]
  rw [ind (fun i y => Real.exp (A.mask s i * F.d i * clipped (F.d i) y / 32))]
  apply le_trans (b := Real.exp ((∑ i, A.mask s i * F.d i)/16))
  · rw [sum_div, Real.exp_sum]
    exact prod_le_prod (fun i _ => av_pos v.pos fun w => (Real.exp_pos _).le)
      fun i _ => clipped_mgf v.pos v.norm (v.y i) (v.ymean i) (e.mask s i) (e.unit s i) (v.price i)
  exact Real.exp_le_exp.mpr (by linarith)

def mgf_tail_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] {p f : Ω → ℝ} {h L : ℝ},
    1 ≤ h → 1 ≤ L → av p (fun w => Real.exp (f w / 32)) ≤ Real.exp (L/16) →
    av p (fun w => Real.exp ((f w - 34*h*L)/32)) ≤ Real.exp (-(h*L))

theorem mgf_tail : mgf_tail_stmt := by
  intro Ω io p f h L hh hl hf
  have eq : (fun w => Real.exp ((f w - 34*h*L)/32)) =
      fun w => Real.exp (-(34*h*L)/32) * Real.exp (f w / 32) := by
    funext w
    rw [← Real.exp_add]
    congr 1
    ring
  rw [eq, av_scale]
  apply le_trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

def arbitrary_sensors_stmt : Prop := ∀ {I S R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    [Fintype S] {A : Sensors I S Ω} {F : Test I R Ω} {L B h T : ℝ},
    Valid F B h T → External A F L T → Factors F.p F.Y →
    (∀ s, (∑ i, A.mask s i * F.d i) ≤ L) →
    (Fintype.card S : ℝ) ≤ Real.exp (h*L) → F.remainder ≤ 66*h*T

theorem arbitrary_sensors : arbitrary_sensors_stmt := by
  intro I S R Ω ii ir io iS A F L B h T v e ind hm size
  let z := fun s w => Real.exp ((A.load F s w - 34*h*L)/32)
  let Z := fun w => ∑ s, z s w
  have zpos : ∀ s w, 0 ≤ z s w := fun s w => (Real.exp_pos _).le
  have m : av F.p Z ≤ 1 := by
    unfold Z
    rw [av_sum F.p z]
    apply le_trans (sum_le_sum (s := univ) (fun s _ =>
      mgf_tail (f := A.load F s) v.height e.price (row_mgf v e ind s (hm s))))
    rw [sum_const, card_univ, nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right size (Real.exp_pos _).le)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hh : 0 ≤ h := le_trans zero_le_one v.height
  have ht := e.horizon
  apply le_trans (aggregate (U := fun w => 34*h*L + 32*Z w) v e ?_)
  · apply le_trans (b := av F.p (fun w => (34*h*L) * A.paid w + (32*T) * Z w))
    · apply av_mono v.pos
      intro w
      have t : 0 ≤ Z w := sum_nonneg fun s _ => zpos s w
      linarith only [mul_le_mul_of_nonneg_left (e.cap w) t]
    rw [av_add, av_scale, av_scale]
    linarith only [mul_le_mul_of_nonneg_left e.mean hh,
      mul_le_mul_of_nonneg_left m ht, mul_le_mul_of_nonneg_right v.height ht]
  intro s w
  have l : z s w ≤ Z w := single_le_sum (f := fun j => z j w) (fun j _ => zpos j w) (mem_univ s)
  unfold z at l
  linarith only [l, Real.add_one_le_exp ((A.load F s w - 34*h*L)/32)]

/-- The transfer applies both to wide rows and to the marked coordinates
    left after assigning low multiplicity readings to the square bound. -/
def minimax_transfer_stmt : Prop := ∀ {I S R Ω : Type} [Fintype I] [Fintype R] [Fintype Ω]
    [Fintype S] {A : Sensors I S Ω} {F : Test I R Ω} {L B h T : ℝ},
    Valid F B h T → External A F L T →
    ((∀ s, (∑ i, A.mask s i) ≤ h*L) ∨
     (Factors F.p F.Y ∧ (∀ s, (∑ i, A.mask s i * F.d i) ≤ L) ∧
      (Fintype.card S : ℝ) ≤ Real.exp (h*L))) →
    ∃ i, T / (16384 * L * Real.sqrt h) ≤
      1 / (4096 * L * Real.sqrt h) * (T - T * F.share i)

theorem minimax_transfer : minimax_transfer_stmt := by
  intro I S R Ω ii ir io iS A F L B h T v e alt
  have q : F.remainder ≤ 66*h*T := by
    rcases alt with marked | ⟨ind, hm, size⟩
    · exact marking v e marked
    · exact arbitrary_sensors v e ind hm size
  obtain ⟨i, hi⟩ := difficult_action v q
  refine ⟨i, ?_⟩
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) e.price
  have hh : 0 < h := lt_of_lt_of_le (by norm_num) v.height
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hi e.horizon, e.horizon]

/-! ## Independent finite prefixes of the null coin streams -/

abbrev Tape (n : ℕ) := Fin n → Bool

def fair (n : ℕ) (_ : Tape n) : ℝ := (1/2 : ℝ)^n

def tilt (δ : ℝ) (b : Bool) : ℝ := if b then 1 - 2*δ else 1 + 2*δ

def likelihood (δ : ℝ) {n : ℕ} (x : Tape n) := ∏ k, tilt δ (x k)

def fair_product_stmt : Prop := ∀ (n : ℕ) (f : Bool → ℝ),
    av (fair n) (fun x => ∏ k, f (x k)) = ((f true + f false)/2)^n

theorem fair_product : fair_product_stmt := by
  intro n f
  have e := Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => f b)
  simp only [Fintype.sum_bool, prod_const, card_univ, Fintype.card_fin] at e
  unfold av fair
  rw [← mul_sum, ← e, ← mul_pow]
  congr 1
  ring

def fair_mass_stmt : Prop := ∀ n, (∑ x, fair n x) = 1

theorem fair_mass : fair_mass_stmt := by
  intro n
  have e := fair_product n (fun _ => 1)
  norm_num [av] at e
  exact e

def fair_mean_stmt : Prop := ∀ (n : ℕ) (δ : ℝ), av (fair n) (likelihood δ) = 1

theorem fair_mean : fair_mean_stmt := by
  intro n δ
  change av (fair n) (fun x => ∏ k, tilt δ (x k)) = _
  rw [fair_product, show (tilt δ true + tilt δ false)/2 = 1 by simp [tilt], one_pow]

def fair_second_stmt : Prop := ∀ (n : ℕ) (δ : ℝ),
    av (fair n) (fun x => likelihood δ x ^ 2) = (1 + 4*δ^2)^n

theorem fair_second : fair_second_stmt := by
  intro n δ
  simp only [likelihood, ← prod_pow]
  rw [fair_product n (fun b => tilt δ b ^ 2)]
  congr 1
  simp [tilt]
  ring

def fair_positive_stmt : Prop := ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1/2 →
    ∀ {n : ℕ} (x : Tape n), 0 ≤ likelihood δ x

theorem fair_positive : fair_positive_stmt := by
  intro δ hd hu n x
  apply prod_nonneg
  intro k _
  unfold tilt
  split <;> linarith

def CoinLaw {I Ω : Type} [Fintype I] [Fintype Ω] (p : Ω → ℝ)
    (n : I → ℕ) (bits : (i : I) → Ω → Tape (n i)) :=
  ∀ g : (i : I) → Tape (n i) → ℝ, av p (fun w => ∏ i, g i (bits i w)) =
    ∏ i, av (fair (n i)) (g i)

/-- A concrete realization, allowing arbitrary independent finite additional randomness. -/
def coin_product_stmt : Prop := ∀ {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (n : I → ℕ) (q : E → ℝ), (∑ w, q w) = 1 →
    CoinLaw (fun w : ((i : I) → Tape (n i)) × E =>
      q w.2 * ∏ i, fair (n i) (w.1 i)) n (fun i w => w.1 i)

theorem coin_product : coin_product_stmt := by
  intro I E ii di ie n q hq g
  unfold av
  rw [Fintype.sum_prod_type, Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← sum_mul, hq, one_mul, prod_mul_distrib]

def coin_marginal_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p : Ω → ℝ} {n : I → ℕ} {bits : (i : I) → Ω → Tape (n i)},
    CoinLaw p n bits → ∀ (i : I) (g : Tape (n i) → ℝ),
    av p (fun w => g (bits i w)) = av (fair (n i)) g

theorem coin_marginal : coin_marginal_stmt := by
  intro I Ω ii io p n bits law i g
  classical
  let t : (j : I) → Tape (n j) → ℝ := fun j x => if e : j = i then g (e ▸ x) else 1
  have hit : ∀ x, t i x = g x := by simp [t]
  have miss : ∀ j, j ≠ i → ∀ x, t j x = 1 := by
    intro j ne x
    simp [t, ne]
  have e : (fun w => ∏ j, t j (bits j w)) = (fun w => g (bits i w)) := by
    funext w
    rw [prod_eq_single i]
    · exact hit _
    · exact fun j _ ne => miss j ne _
    · simp
  rw [← e, law t, prod_eq_single i]
  · rw [show t i = g from funext hit]
  · intro j _ ne
    rw [show t j = _ from funext (miss j ne), av_const (fair_mass _)]
  · simp

def coin_density {I Ω : Type} {n : I → ℕ} (δ : ℝ)
    (bits : (i : I) → Ω → Tape (n i)) (i : I) (w : Ω) := likelihood δ (bits i w)

def coin_factors_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p : Ω → ℝ} {n : I → ℕ} {bits : (i : I) → Ω → Tape (n i)},
    CoinLaw p n bits → ∀ δ, Factors p (coin_density δ bits)

theorem coin_factors : coin_factors_stmt := by
  intro I Ω ii io p n bits law δ g
  unfold coin_density
  rw [law (fun i x => g i (likelihood δ x))]
  exact prod_congr rfl fun i _ => (coin_marginal law i (fun x => g i (likelihood δ x))).symm

def independent_centered_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p : Ω → ℝ} {Y : I → Ω → ℝ},
    Factors p Y → (∑ w, p w) = 1 → (∀ i, av p (Y i) = 1) →
    ∀ i j, i ≠ j → av p (fun w => (Y i w - 1)*(Y j w - 1)) = 0

theorem independent_centered : independent_centered_stmt := by
  intro I Ω ii io p Y ind norm hm i j ne
  classical
  let g := fun (k : I) (x : ℝ) => (if k = i then x-1 else 1)*(if k = j then x-1 else 1)
  have e : (fun w => ∏ k, g k (Y k w)) = (fun w => (Y i w - 1)*(Y j w - 1)) := by
    funext w
    simp only [g, prod_mul_distrib]
    rw [Fintype.prod_ite_eq' i (fun k => Y k w-1), Fintype.prod_ite_eq' j (fun k => Y k w-1)]
  rw [← e, ind g]
  apply prod_eq_zero (mem_univ i)
  simp only [g, if_true, if_neg ne, mul_one]
  rw [av_sub, av_const norm, hm, sub_self]

def coin_mean_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p : Ω → ℝ} {n : I → ℕ} {bits : (i : I) → Ω → Tape (n i)},
    CoinLaw p n bits → ∀ δ i, av p (coin_density δ bits i) = 1

theorem coin_mean : coin_mean_stmt := by
  intro I Ω ii io p n bits law δ i
  exact (coin_marginal law i (likelihood δ)).trans (fair_mean (n i) δ)

def coin_variance_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p : Ω → ℝ} {n : I → ℕ} {bits : (i : I) → Ω → Tape (n i)},
    CoinLaw p n bits → (∑ w, p w) = 1 → ∀ δ i,
    fluct p (coin_density δ bits i) = (1 + 4*δ^2)^(n i) - 1

theorem coin_variance : coin_variance_stmt := by
  intro I Ω ii io p n bits law norm δ i
  let Y := coin_density δ bits i
  have s : av p (fun w => Y w ^ 2) = (1+4*δ^2)^(n i) :=
    (coin_marginal law i (fun x => likelihood δ x ^ 2)).trans (fair_second _ _)
  have m : av p Y = 1 := coin_mean law δ i
  have e : (fun w => (Y w - 1)^2) = fun w => (Y w^2 - 2*Y w) + 1 :=
    funext fun w => by ring
  unfold fluct
  rw [e, av_add, av_sub, av_scale, av_const norm, m, s]
  ring

/-! ## The price per observation and the integral cutoff -/

def rate (d : ℝ) := Real.log (1+1/d)
def entropy (d : ℝ) := (1+d)*Real.log (1+d) - d*Real.log d

def price_pos_stmt : Prop := ∀ {d : ℝ}, 0 < d → 0 < rate d

theorem price_pos : price_pos_stmt := by
  intro d hd
  exact Real.log_pos (lt_add_of_pos_right 1 (by positivity))

def price_bounds_stmt : Prop := ∀ {d : ℝ}, 0 < d → 1/(1+d) ≤ rate d ∧ d * rate d ≤ 1

theorem price_bounds : price_bounds_stmt := by
  intro d hd
  have t : 0 < 1+1/d := by positivity
  unfold rate
  constructor
  · have k := Real.log_le_sub_one_of_pos (inv_pos.mpr t)
    rw [Real.log_inv] at k
    have e : 1/(1+d) = 1-(1+1/d)⁻¹ := by field_simp; ring
    linarith only [e,k]
  rw [mul_comm, ← le_div_iff₀ hd]
  linarith only [Real.log_le_sub_one_of_pos t]

def price_half_stmt : Prop := ∀ {d : ℝ}, 0 < d → d ≤ 1 → 1/2 ≤ rate d

theorem price_half : price_half_stmt := by
  intro d hd hu
  apply le_trans _ (price_bounds hd).1
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

def entropy_decomposition_stmt : Prop := ∀ {d : ℝ}, 0 < d →
    entropy d = Real.log (1+d) + d * rate d

theorem entropy_decomposition : entropy_decomposition_stmt := by
  intro d hd
  unfold entropy rate
  rw [show 1+1/d = (1+d)/d by field_simp; ring,
    Real.log_div (by positivity) hd.ne']
  ring

def comparable_price_stmt : Prop := ∀ {d : ℝ}, 0 < d → d ≤ 1 →
    d * rate d ≤ entropy d ∧ entropy d ≤ 3 * (d * rate d)

theorem comparable_price : comparable_price_stmt := by
  intro d hd hu
  rw [entropy_decomposition hd]
  have h1 := Real.log_pos (show 1 < 1+d by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1+d by positivity)
  constructor
  · linarith
  linarith only [h2, mul_le_mul_of_nonneg_left (price_half hd hu) hd.le]

def prefix_cap (B d : ℝ) := ⌊B * rate d⌋₊

def cap_interval_stmt : Prop := ∀ {B d : ℝ}, 4 ≤ B → 0 < d → d ≤ 1 →
    B * rate d ≤ 2*(prefix_cap B d : ℝ) ∧ (prefix_cap B d : ℝ) ≤ B*rate d

theorem cap_interval : cap_interval_stmt := by
  intro B d hB hd hu
  have p : 2 ≤ B * rate d := by nlinarith [price_half hd hu]
  exact ⟨by unfold prefix_cap; linarith only [p,Nat.lt_floor_add_one (B*rate d)],
    Nat.floor_le (by linarith)⟩

def half_growth_stmt : Prop := ∀ {d : ℝ}, 0 < d →
    d * rate d * (Real.exp (rate d/2) - 1) ≤ 2

theorem half_growth : half_growth_stmt := by
  intro d hd
  let z := Real.exp (rate d/2) - 1
  have l : rate d ≤ 2*z := by unfold z; linarith only [Real.add_one_le_exp (rate d/2)]
  have hz : 0 ≤ z := by linarith only [l, price_pos hd]
  have e : Real.exp (rate d/2) * Real.exp (rate d/2) = 1+1/d := by
    rw [← Real.exp_add, add_halves, rate, Real.exp_log (by positivity)]
  have e' : z*z ≤ 1/d := by
    have t : z+1 = Real.exp (rate d/2) := by unfold z; ring
    rw [← t] at e
    nlinarith
  change d * rate d * z ≤ 2
  linarith only [mul_le_mul_of_nonneg_left l (mul_nonneg hd.le hz),
    (le_div_iff₀ hd).mp e']

def prefix_moments_stmt : Prop := ∀ {δ B d : ℝ}, 0 < d → d ≤ 1 →
    4 ≤ B → B*δ^2 = 1/1024 →
    let u := (1+4*δ^2)^(prefix_cap B d) - 1
    d*u ≤ 1/256 ∧ d*rate d*u ≤ 1/64

theorem prefix_moments : prefix_moments_stmt := by
  intro δ B d hd hu hb he
  let n := prefix_cap B d
  have p := price_pos hd
  have cut : (n:ℝ) ≤ B * rate d := (cap_interval hb hd hu).2
  have v : (1+4*δ^2)^n ≤ Real.exp (1/256 * rate d) := by
    have g : 1+4*δ^2 ≤ Real.exp (4*δ^2) := by linarith only [Real.add_one_le_exp (4*δ^2)]
    apply le_trans (pow_le_pow_left₀ (by positivity) g n)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right cut (sq_nonneg δ),
      congrArg (fun x => x * rate d) he]
  have f := exp_chord (u := 1/256) (by norm_num) (by norm_num) (rate d)
  have e : Real.exp (rate d) = 1+1/d := Real.exp_log (by positivity)
  rw [e] at f
  constructor
  · change d * ((1+4*δ^2)^n-1) ≤ 1/256
    have j : (1+4*δ^2)^n-1 ≤ (1/256)/d := by
      rw [show (1/256)/d = (1/256)*(1/d) by ring]
      linarith only [v,f]
    rw [mul_comm, ← le_div_iff₀ hd]
    exact j
  have f2 := exp_chord (u := 1/128) (by norm_num) (by norm_num) (rate d/2)
  rw [show 1/128 * (rate d/2) = 1/256*rate d by ring] at f2
  have j : (1+4*δ^2)^n-1 ≤ 1/128 * (Real.exp (rate d/2)-1) := by linarith only [f2,v]
  change d*rate d * ((1+4*δ^2)^n-1) ≤ 1/64
  linarith only [mul_le_mul_of_nonneg_left j (mul_pos hd p).le, half_growth hd]

def noise (h L : ℝ) := 1/(4096*L*Real.sqrt h)
def scale (h L : ℝ) := 16384*h*L^2

def calibration_stmt : Prop := ∀ {h L : ℝ}, 1 ≤ h → 1 ≤ L →
    4 ≤ scale h L ∧ 0 < noise h L ∧ noise h L ≤ 1/2 ∧
    scale h L * noise h L ^ 2 = 1/1024

theorem calibration : calibration_stmt := by
  intro h L hh hl
  have h' : 0 < h := by linarith
  have l' : 0 < L := by linarith
  unfold scale noise
  refine ⟨?_, by positivity, ?_, ?_⟩
  · have v : 1 ≤ L^2 := by nlinarith
    nlinarith [one_le_mul_of_one_le_of_one_le hh v]
  · apply one_div_le_one_div_of_le (by norm_num)
    have t := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_one] at t
    nlinarith [one_le_mul_of_one_le_of_one_le hl t]
  · rw [div_pow, mul_pow, Real.sq_sqrt h'.le]
    field_simp
    norm_num

/-! ## Turn play counts into layers

Level k of a row is requested according to the final count.
Within that row we need only columns whose cap exceeds k.
-/

def levels (N m : ℕ) (k : Fin N) : ℝ := if k.val < m then 1 else 0

def level_sum_stmt : Prop := ∀ N m, (∑ k, levels N m k) = (min N m : ℕ)

theorem level_sum : level_sum_stmt := by
  intro N m
  unfold levels
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then (1:ℝ) else 0), sum_boole]
  have e : (range N).filter (fun i => i < m) = range (min N m) := by
    ext i
    simp
  rw [e, card_range]

def level_meet_stmt : Prop := ∀ {N M : ℕ}, M ≤ N → ∀ n,
    (∑ k, levels N M k * levels N n k) = (min M n : ℕ)

theorem level_meet : level_meet_stmt := by
  intro N M le n
  have t : ∀ k, levels N M k * levels N n k = levels N (min M n) k := by
    intro k
    simp only [levels, lt_min_iff]
    split_ifs <;> simp_all
  simp_rw [t]
  rw [level_sum, min_eq_right (le_trans (min_le_left M n) le)]

structure Visits (I J Ω : Type) where
  charge : J → ℝ
  sees : J → I → ℝ
  count : J → Ω → ℕ

def Visits.layers {I J Ω : Type} (V : Visits I J Ω) (N : ℕ) (n : I → ℕ) :
    Readings I (J × Fin N) Ω where
  cost j := V.charge j.1
  mask j i := V.sees j.1 i * levels N (n i) j.2
  useRow j w := levels N (V.count j.1 w) j.2

def Visits.visits {I J Ω : Type} [Fintype J] (V : Visits I J Ω) (i : I) (w : Ω) :=
  ∑ j, V.sees j i * (V.count j w : ℝ)

structure Feasible {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
    (V : Visits I J Ω) (p : Ω → ℝ) (d : I → ℝ) (N : ℕ) (h : ℝ) : Prop where
  charge : ∀ j, 0 < V.charge j
  binary : ∀ j i, V.sees j i = 0 ∨ V.sees j i = 1
  bounded : ∀ j w, V.count j w ≤ N
  row : ∀ j, (∑ i, V.sees j i * d i) ≤ V.charge j
  budget : (∑ j, V.charge j * av p (fun w => (V.count j w : ℝ))) ≤ 2*N
  column : ∀ i, (∑ j, V.sees j i / V.charge j) ≤ 1 + h

def layer_budget_stmt : Prop := ∀ {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
    {V : Visits I J Ω} {p : Ω → ℝ} {d : I → ℝ} {N : ℕ} {h : ℝ},
    Feasible V p d N h → ∀ n,
    let D := V.layers N n
    (∑ j, D.cost j * av p (D.useRow j)) ≤ 2*N

theorem layer_budget : layer_budget_stmt := by
  intro I J Ω ii ij io V p d N h f n
  dsimp only [Visits.layers]
  rw [Fintype.sum_prod_type]
  apply le_trans _ f.budget
  refine sum_le_sum fun j _ => ?_
  dsimp only
  rw [← mul_sum, ← av_sum p (fun k w => levels N (V.count j w) k)]
  have e : (fun w => ∑ k, levels N (V.count j w) k) = fun w => (V.count j w : ℝ) := by
    funext w
    rw [level_sum, min_eq_right (f.bounded j w)]
  rw [e]

def layer_overlap_stmt : Prop := ∀ {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
    {V : Visits I J Ω} {p : Ω → ℝ} {d : I → ℝ} {N : ℕ} {h : ℝ},
    Feasible V p d N h → ∀ n i,
    let D := V.layers N n
    (∑ j, D.mask j i ^2 / D.cost j) ≤ (1+h) * (n i:ℝ)

theorem layer_overlap : layer_overlap_stmt := by
  intro I J Ω ii ij io V p d N h f n i
  dsimp only [Visits.layers]
  rw [Fintype.sum_prod_type]
  apply le_trans _ (mul_le_mul_of_nonneg_right (f.column i) (Nat.cast_nonneg (n i)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  dsimp only
  have eq : ∀ k, (V.sees j i * levels N (n i) k)^2 / V.charge j =
      V.sees j i / V.charge j * levels N (n i) k := by
    intro k
    rcases f.binary j i with e | e <;> rw [e] <;> unfold levels <;> split <;> simp
  simp_rw [eq]
  rw [← mul_sum, level_sum]
  have sn : 0 ≤ V.sees j i := by rcases f.binary j i with e | e <;> simp [e]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _))
    (div_nonneg sn (f.charge j).le)

def layer_feasible_stmt : Prop := ∀ {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
    {V : Visits I J Ω} {p : Ω → ℝ} {d : I → ℝ} {N : ℕ} {h B : ℝ},
    Feasible V p d N h → 1 ≤ h → 4 ≤ B → (∀ i, 0 < d i) → (∀ i, d i ≤ 1) →
    Admissible p d (fun i => rate (d i)) B h N
      (V.layers N (fun i => prefix_cap B (d i)))

theorem layer_feasible : layer_feasible_stmt := by
  intro I J Ω ii ij io V p d N h B f hh hb hd hu
  refine ⟨fun j => f.charge j.1, ?_, ?_, ?_, ?_, layer_budget f _, ?_⟩
  · intro j i
    dsimp only [Visits.layers]
    rcases f.binary j.1 i with e | e <;> rw [e] <;> unfold levels <;> split <;> norm_num
  · intro j w
    dsimp only [Visits.layers, levels]
    split <;> norm_num
  · intro j w
    dsimp only [Visits.layers, levels]
    split <;> norm_num
  · intro j
    apply le_trans _ (f.row j.1)
    refine sum_le_sum fun i _ => ?_
    dsimp only [Visits.layers]
    have z : 0 ≤ V.sees j.1 i := by rcases f.binary j.1 i with e | e <;> simp [e]
    unfold levels
    split <;> simp [mul_nonneg z (hd i).le]
  intro i
  apply le_trans (layer_overlap f (fun j => prefix_cap B (d j)) i)
  have hi := (cap_interval hb (hd i) (hu i)).2
  have h1 : 1+h ≤ 2*h := by linarith
  rw [mul_assoc (2*h)]
  exact mul_le_mul h1 hi (Nat.cast_nonneg _) (by linarith)

def layer_identity_stmt : Prop := ∀ {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
    {V : Visits I J Ω} {p : Ω → ℝ} {d : I → ℝ} {N : ℕ} {h : ℝ},
    Feasible V p d N h → ∀ n i w,
    (V.layers N n).cover i w =
    ∑ j, V.sees j i * (min (V.count j w) (n i) : ℕ)

theorem layer_identity : layer_identity_stmt := by
  intro I J Ω ii ij io V p d N h f n i w
  unfold Readings.cover
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [Visits.layers]
  rw [← level_meet (f.bounded j w) (n i), mul_sum]
  exact sum_congr rfl fun k _ => by ring

def layer_hit_stmt : Prop := ∀ {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]
    {V : Visits I J Ω} {p : Ω → ℝ} {d : I → ℝ} {N : ℕ} {h : ℝ},
    Feasible V p d N h → ∀ n i w (m : ℝ), 0 ≤ m →
    (n i : ℕ) ≤ V.visits i w + m →
    (n i : ℕ) ≤ (V.layers N n).cover i w + m

theorem layer_hit : layer_hit_stmt := by
  intro I J Ω ii ij io V p d N h f n i w m hm hit
  rw [layer_identity f]
  by_cases large : ∃ j, V.sees j i = 1 ∧ n i ≤ V.count j w
  · obtain ⟨j, hj, e⟩ := large
    have g := single_le_sum (f := fun k => V.sees k i * (min (V.count k w) (n i) : ℕ))
      (fun k _ => mul_nonneg (show 0 ≤ V.sees k i by
        rcases f.binary k i with t | t <;> simp [t]) (Nat.cast_nonneg _)) (mem_univ j)
    dsimp only at g
    rw [hj, one_mul, min_eq_right e] at g
    linarith
  push Not at large
  apply le_trans hit
  apply add_le_add_right
  unfold Visits.visits
  refine sum_le_sum fun j _ => ?_
  rcases f.binary j i with e | e
  · simp [e]
  rw [min_eq_left (large j e).le]

def scale_fit_stmt : Prop := ∀ {I : Type} [Fintype I] {d : I → ℝ} {h L T : ℝ},
    (∀ i, 0 < d i) → (∀ i, d i ≤ 1) → 1 ≤ h →
    T ≤ 8*L^2*(∑ i, entropy (d i)) →
    16384*h*T ≤ 24*scale h L*(∑ i, d i * rate (d i))

theorem scale_fit : scale_fit_stmt := by
  intro I ii d h L T hd hu hh ht
  have e := sum_le_sum (s := univ) fun i _ => (comparable_price (hd i) (hu i)).2
  rw [← mul_sum] at e
  have hh' : 0 ≤ h := by linarith
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left ht hh',
    mul_le_mul_of_nonneg_left e (show 0 ≤ h*L^2 by positivity)]

/-- A sampled bandit experiment at the expensive-action scale. The inputs
    give the actual counts, null and coupled play fractions, and prefixes of
    the fair observation streams. They do not include a likelihood bound. -/
structure Experiment (I J S Ω : Type) where
  N : ℕ
  h : ℝ
  L : ℝ
  price : I → ℝ
  prob : Ω → ℝ
  base : I → Ω → ℝ
  changed : I → Ω → ℝ
  visits : Visits I J Ω
  sensors : Sensors I S Ω
  bits : (i : I) → Ω → Tape (prefix_cap (scale h L) (price i))

def Experiment.n {I J S Ω : Type} (D : Experiment I J S Ω) (i : I) :=
  prefix_cap (scale D.h D.L) (D.price i)

def Experiment.lr {I J S Ω : Type} (D : Experiment I J S Ω) :=
  coin_density (noise D.h D.L) D.bits

def Experiment.view {I J S Ω : Type} [Fintype S] (D : Experiment I J S Ω) :
    Test I (J × Fin D.N) Ω :=
  ⟨D.prob, D.lr, D.price, fun i => rate (D.price i), D.base, D.changed,
    D.sensors.seen, D.visits.layers D.N D.n⟩

structure Sampling {I J S Ω : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype Ω]
    (D : Experiment I J S Ω) : Prop where
  price : 1 ≤ D.L
  height : 1 ≤ D.h
  dpos : ∀ i, 0 < D.price i
  unit : ∀ i, D.price i ≤ 1
  mass : 4 ≤ ∑ i, D.price i * rate (D.price i)
  size : (D.N : ℝ) ≤ 8 * D.L^2 * (∑ i, entropy (D.price i))
  positive : ∀ w, 0 ≤ D.prob w
  norm : (∑ w, D.prob w) = 1
  coins : CoinLaw D.prob D.n D.bits
  free : Feasible D.visits D.prob D.price D.N D.h
  paid : External D.sensors D.view D.L D.N
  base : ∀ i w, 0 ≤ D.base i w
  played : ∀ w, (∑ i, D.base i w) ≤ 1
  changed : ∀ i w, D.changed i w ∈ Set.Icc (0:ℝ) 1
  coupling : ∀ i w, D.changed i w = D.base i w ∨
    (D.n i : ℝ) ≤ D.visits.visits i w + D.sensors.seen i w

def sampled_valid_stmt : Prop := ∀ {I J S Ω : Type} [Fintype I] [Fintype J] [Fintype S]
    [Fintype Ω] {D : Experiment I J S Ω}, Sampling D →
    Valid D.view (scale D.h D.L) D.h D.N

theorem sampled_valid : sampled_valid_stmt := by
  intro I J S Ω ii ij iS io D e
  obtain ⟨sb, rp, ru, sc⟩ := calibration e.height e.price
  have ph : ∀ i, av D.prob (D.lr i) = 1 := coin_mean e.coins _
  have m : ∀ i, D.price i * fluct D.prob (D.lr i) ≤ 1/256 ∧
      D.price i * rate (D.price i) * fluct D.prob (D.lr i) ≤ 1/64 := by
    intro i
    have t : fluct D.prob (D.lr i) =
        (1+4*(noise D.h D.L)^2)^(D.n i)-1 := coin_variance e.coins e.norm _ _
    rw [t]
    exact prefix_moments (e.dpos i) (e.unit i) sb sc
  have more : ∀ i w, 0 ≤ D.sensors.seen i w := fun i w =>
    sum_nonneg fun s _ => mul_nonneg (e.paid.count s w) (e.paid.mask s i)
  refine ⟨e.positive, e.norm, fun i w => fair_positive rp.le ru (D.bits i w), ph,
    independent_centered (coin_factors e.coins _) e.norm ph, e.dpos, e.unit,
    fun i => (price_pos (e.dpos i)).le, fun i => (price_bounds (e.dpos i)).2,
    fun i => (m i).1, fun i => (m i).2, e.base, e.played, e.changed, more, ?_,
    layer_feasible e.free e.height sb e.dpos e.unit, e.height, by linarith, e.mass,
    scale_fit e.dpos e.unit e.height e.size⟩
  intro i w
  rcases e.coupling i w with same | reached
  · exact Or.inl same
  right
  exact le_trans (cap_interval sb (e.dpos i) (e.unit i)).1
    (mul_le_mul_of_nonneg_left (layer_hit e.free D.n i w _ (more i w) reached) (by norm_num))

def paid_observation_lower_stmt : Prop := ∀ {I J S Ω : Type} [Fintype I] [Fintype J]
    [Fintype S] [Fintype Ω] {D : Experiment I J S Ω}, Sampling D →
    ((∀ s, (∑ i, D.sensors.mask s i) ≤ D.h * D.L) ∨
      ((∀ s, (∑ i, D.sensors.mask s i * D.price i) ≤ D.L) ∧
        (Fintype.card S : ℝ) ≤ Real.exp (D.h * D.L))) →
    ∃ i, (D.N : ℝ) / (16384 * D.L * Real.sqrt D.h) ≤
      noise D.h D.L * (D.N - (D.N : ℝ) * av D.prob (fun w => D.lr i w * D.changed i w))

theorem paid_observation_lower : paid_observation_lower_stmt := by
  intro I J S Ω ii ij iS io D e alt
  apply minimax_transfer (sampled_valid e) e.paid
  exact alt.imp_right fun t => ⟨coin_factors e.coins _, t⟩

/-! ## Curvature of a common regularizer for both kinds of information -/

def reg (b x : ℝ) := -entropy (x/b)
def grad (b x : ℝ) := -(rate (x/b) / b)

def entropy_continuous_stmt : Prop := Continuous entropy

theorem entropy_continuous : entropy_continuous_stmt := by
  exact (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
    Real.continuous_mul_log

def entropy_deriv_stmt : Prop := ∀ {x : ℝ}, 0 < x → HasDerivAt entropy (rate x) x

theorem entropy_deriv : entropy_deriv_stmt := by
  intro x hx
  have t := hasDerivAt_id' x
  have h := (hasDerivAt_const x (1:ℝ)).add t
  have u := (h.mul (h.log (by dsimp; positivity))).sub (t.mul (t.log hx.ne'))
  convert u using 1
  simp only [Pi.add_apply, zero_add, one_mul]
  unfold rate
  rw [show 1+1/x = (1+x)/x by field_simp; ring, Real.log_div (by positivity) hx.ne']
  field_simp
  ring

def reg_continuous_stmt : Prop := ∀ b, Continuous (reg b)

theorem reg_continuous : reg_continuous_stmt := by
  intro b
  exact (entropy_continuous.comp (continuous_id.div_const b)).neg

def reg_deriv_stmt : Prop := ∀ {b x : ℝ}, 0 < b → 0 < x →
    HasDerivAt (reg b) (grad b x) x

theorem reg_deriv : reg_deriv_stmt := by
  intro b x hb hx
  have t := (entropy_deriv (div_pos hx hb)).comp x ((hasDerivAt_id' x).div_const b)
  convert t.neg using 1
  unfold grad
  ring

def log_increment_stmt : Prop := ∀ {s t : ℝ}, 0 < s → 0 < t →
    1 - t/s ≤ Real.log s - Real.log t

theorem log_increment : log_increment_stmt := by
  intro s t hs ht
  have e := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at e
  linarith

def grad_gap_stmt : Prop := ∀ {b x p : ℝ}, 0 < b → 0 < x → x ≤ p →
    (p-x)/(p*(p+b)) ≤ grad b p - grad b x

theorem grad_gap : grad_gap_stmt := by
  intro b x p hb hx le
  have hp := lt_of_lt_of_le hx le
  have t : rate (x/b) - rate (p/b) ≥ b*(p-x)/(p*(x+b)) := by
    have e : b*(p-x)/(p*(x+b)) = 1 - (1+1/(p/b))/(1+1/(x/b)) := by
      field_simp
      ring
    rw [e]
    exact log_increment (by positivity) (by positivity)
  have h := div_le_div_of_nonneg_left
    (show 0 ≤ b*(p-x) from mul_nonneg hb.le (sub_nonneg.mpr le))
    (show 0 < p*(x+b) by positivity) (mul_le_mul_of_nonneg_left (add_le_add_right le b) hp.le)
  unfold grad
  rw [show -(rate (p/b)/b) - -(rate (x/b)/b) = (rate (x/b)-rate (p/b))/b by ring,
    le_div_iff₀ hb]
  rw [show (p-x)/(p*(p+b))*b = b*(p-x)/(p*(p+b)) by ring]
  exact h.trans t

def divergence (b p x : ℝ) := reg b x - reg b p - grad b p * (x-p)

def bend (b p x : ℝ) := divergence b p x - (x-p)^2 / (2*(p*(p+b)))

def divergence_cont_stmt : Prop := ∀ (b p : ℝ), Continuous (divergence b p)

theorem divergence_cont : divergence_cont_stmt := by
  intro b p
  exact ((reg_continuous b).sub continuous_const).sub
    (continuous_const.mul (continuous_id.sub continuous_const))

def divergence_deriv_stmt : Prop := ∀ {b x : ℝ}, 0 < b → 0 < x → ∀ p,
    HasDerivAt (divergence b p) (grad b x - grad b p) x

theorem divergence_deriv : divergence_deriv_stmt := by
  intro b x hb hx p
  have h := ((reg_deriv hb hx).sub_const (reg b p)).sub
    (((hasDerivAt_id' x).sub_const p).const_mul (grad b p))
  simpa only [mul_one] using h

def bend_deriv_stmt : Prop := ∀ {b x : ℝ}, 0 < b → 0 < x → ∀ p,
    HasDerivAt (bend b p) (grad b x - grad b p - (x-p)/(p*(p+b))) x

theorem bend_deriv : bend_deriv_stmt := by
  intro b x hb hx p
  have t := ((((hasDerivAt_id' x).sub_const p).pow 2).div_const (2*(p*(p+b))))
  convert (divergence_deriv hb hx p).sub t using 1
  norm_num
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

def decreased_stmt : Prop := ∀ {b x p : ℝ}, 0 < b → 0 < p → 0 ≤ x → x ≤ p →
    (x-p)^2 / (2*(p*(p+b))) ≤ divergence b p x

theorem decreased : decreased_stmt := by
  intro b x p hb hp hx hxp
  have interior_pos : ∀ y ∈ interior (Set.Icc x p), 0 < y ∧ y < p := by
    rw [interior_Icc]
    exact fun _ h => ⟨lt_of_le_of_lt hx h.1, h.2⟩
  have c : Continuous (bend b p) :=
    (divergence_cont b p).sub (((continuous_id.sub continuous_const).pow 2).div_const _)
  have a : AntitoneOn (bend b p) (Set.Icc x p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x p) c.continuousOn
    · exact fun y hy => (bend_deriv hb (interior_pos y hy).1 p).differentiableAt.differentiableWithinAt
    intro y hy
    obtain ⟨h1,h2⟩ := interior_pos y hy
    rw [(bend_deriv hb h1 p).deriv]
    rw [show y-p = -(p-y) by ring, neg_div]
    linarith only [grad_gap hb h1 h2.le]
  have t := a (Set.left_mem_Icc.mpr hxp) (Set.right_mem_Icc.mpr hxp) hxp
  have z : bend b p p = 0 := by simp [bend, divergence]
  rw [z] at t
  exact sub_nonneg.mp t

def divergence_pos_stmt : Prop := ∀ {b x p : ℝ}, 0 < b → 0 < p → 0 ≤ x →
    0 ≤ divergence b p x

theorem divergence_pos : divergence_pos_stmt := by
  intro b x p hb hp hx
  rcases le_total x p with h | h
  · exact le_trans (by positivity) (decreased hb hp hx h)
  have a : MonotoneOn (divergence b p) (Set.Icc p x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p x) (divergence_cont b p).continuousOn
    · intro y hy
      have h1 : 0 < y := lt_of_lt_of_le hp (interior_subset hy).1
      exact (divergence_deriv hb h1 p).differentiableAt.differentiableWithinAt
    intro y hy
    have h1 : p ≤ y := (interior_subset hy).1
    have h2 := lt_of_lt_of_le hp h1
    rw [(divergence_deriv hb h2 p).deriv]
    exact (div_nonneg (sub_nonneg.mpr h1) (by positivity)).trans (grad_gap hb hp h1)
  have t := a (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  simpa only [show divergence b p p = 0 by simp [divergence]] using t

def one_step_stmt : Prop := ∀ {b x p g : ℝ}, 0 < b → 0 < p → 0 ≤ x → 0 ≤ g →
    g*(p-x) ≤ divergence b p x + p*(p+b)*g^2/2

theorem one_step : one_step_stmt := by
  intro b x p g hb hp hx hg
  rcases le_total p x with le | le
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr le))
      (add_nonneg (divergence_pos hb hp hx) (by positivity))
  apply le_trans _ (add_le_add_right (decreased hb hp hx le) _)
  have q : 0 < p*(p+b) := by positivity
  have u := sq_nonneg (p-x-p*(p+b)*g)
  field_simp
  linarith only [u]

def entropy_nonneg_stmt : Prop := ∀ {x : ℝ}, 0 ≤ x → 0 ≤ entropy x

theorem entropy_nonneg : entropy_nonneg_stmt := by
  intro x hx
  rcases hx.eq_or_lt with z|p
  · rw [← z]; simp [entropy]
  rw [entropy_decomposition p]
  exact add_nonneg (Real.log_nonneg (by linarith)) (mul_pos p (price_pos p)).le

def reg_floor_stmt : Prop := ∀ {x b d A : ℝ}, 0 < b → 0 < d → 0 ≤ x →
    rate d = b*A → -Real.log (1+d) - A*x ≤ reg b x

theorem reg_floor : reg_floor_stmt := by
  intro x b d A hb hd hx eq
  have t := divergence_pos hb (mul_pos hb hd) hx
  unfold divergence grad at t
  have u : reg b (b*d) = -entropy d := by unfold reg; rw [mul_div_cancel_left₀ _ hb.ne']
  rw [u, entropy_decomposition hd, mul_div_cancel_left₀ _ hb.ne', eq, mul_div_cancel_left₀ _ hb.ne'] at t
  linarith only [t]

/-! ## Existence of the regularized leader by scalar normalization -/

def inverse_weight (b y : ℝ) := b / (Real.exp (b*y) - 1)

def inverse_pos_stmt : Prop := ∀ {b y : ℝ}, 0 < b → 0 < y → 0 < inverse_weight b y

theorem inverse_pos : inverse_pos_stmt := by
  intro b y hb hy
  exact div_pos hb (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb hy)))

def inverse_bound_stmt : Prop := ∀ {b y : ℝ}, 0 < b → 0 < y → inverse_weight b y ≤ 1/y

theorem inverse_bound : inverse_bound_stmt := by
  intro b y hb hy
  unfold inverse_weight
  rw [div_le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb hy))) hy]
  linarith only [Real.add_one_le_exp (b*y)]

def inverse_grad_stmt : Prop := ∀ {b y : ℝ}, 0 < b → 0 < y →
    grad b (inverse_weight b y) = -y

theorem inverse_grad : inverse_grad_stmt := by
  intro b y hb hy
  have hd : 0 < Real.exp (b*y) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb hy))
  have t : 1 + 1/(inverse_weight b y / b) = Real.exp (b*y) := by
    unfold inverse_weight
    field_simp
    ring
  rw [grad, rate, t, Real.log_exp, mul_div_cancel_left₀ _ hb.ne']

def inverse_one_stmt : Prop := ∀ {b : ℝ}, 0 < b →
    inverse_weight b (Real.log (1+b)/b) = 1

theorem inverse_one : inverse_one_stmt := by
  intro b hb
  rw [inverse_weight, mul_div_cancel₀ _ hb.ne', Real.exp_log (by positivity)]
  rw [show 1+b-1=b by ring, div_self hb.ne']

def normalization_stmt : Prop := ∀ {I : Type} [Fintype I] [Nonempty I] {b : I → ℝ},
    (∀ i, 0 < b i) → ∀ z : I → ℝ,
    ∃ l : ℝ, (∀ i, 0 < z i + l) ∧ (∑ i, inverse_weight (b i) (z i + l)) = 1

theorem normalization : normalization_stmt := by
  intro I ii ni b hb z
  obtain ⟨j, _, hj⟩ := exists_min_image univ z univ_nonempty
  let l := Real.log (1+b j)/b j - z j
  let K := (Fintype.card I : ℝ)
  let f := fun i s => inverse_weight (b i) (z i + s)
  have hk : 0 < K := by unfold K; positivity
  have p : ∀ i, 0 < z i + l := by
    intro i
    have a := div_pos (Real.log_pos (lt_add_of_pos_right 1 (hb j))) (hb j)
    unfold l
    linarith only [a,hj i (mem_univ i)]
  have low : 1 ≤ ∑ i, f i l := by
    have m := single_le_sum (f := fun i => f i l)
      (fun i _ => (inverse_pos (hb i) (p i)).le) (mem_univ j)
    have h : f j l = 1 := by
      unfold f l
      rw [show z j + (Real.log (1+b j)/b j - z j) = Real.log (1+b j)/b j by ring,
        inverse_one (hb j)]
    exact h.ge.trans m
  have high : (∑ i, f i (l+K)) ≤ 1 := by
    apply le_trans (b := ∑ _ : I, 1/K)
    · refine sum_le_sum fun i _ => ?_
      have t : K ≤ z i + (l+K) := by linarith only [p i]
      exact (inverse_bound (hb i) (lt_of_lt_of_le hk t)).trans
        (one_div_le_one_div_of_le hk t)
    rw [sum_const, card_univ, nsmul_eq_mul]
    change K * (1 / K) ≤ 1
    rw [mul_div_cancel₀ _ hk.ne']
  have ct : ContinuousOn (fun s => ∑ i, f i s) (Set.Icc l (l+K)) := by
    apply continuousOn_finset_sum
    intro i _
    unfold f inverse_weight
    have cg : Continuous (fun s : ℝ => Real.exp (b i * (z i + s)) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add continuous_id))).sub continuous_const
    refine continuousOn_const.div cg.continuousOn ?_
    intro s hs
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (hb i) (show 0 < z i + s by linarith only [hs.1, p i])))).ne'
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' (show l ≤ l+K by linarith) ct
    (show (1:ℝ) ∈ Set.Icc (∑ i, f i (l+K)) (∑ i, f i l) from ⟨high, low⟩)
  exact ⟨s, fun i => by linarith only [hs.1, p i], he⟩

def Distribution {I : Type} [Fintype I] (p : I → ℝ) :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

structure Leader {I : Type} [Fintype I] (b z p : I → ℝ) : Prop where
  interior : ∀ i, 0 < p i
  sum : (∑ i, p i) = 1
  balance : ∃ c : ℝ, ∀ i, grad (b i) (p i) + z i = c

def leader_exists_stmt : Prop := ∀ {I : Type} [Fintype I] [Nonempty I] {b : I → ℝ},
    (∀ i, 0 < b i) → ∀ z : I → ℝ, ∃ p, Leader b z p

theorem leader_exists : leader_exists_stmt := by
  intro I ii ni b hb z
  obtain ⟨l, h, e⟩ := normalization hb z
  refine ⟨fun i => inverse_weight (b i) (z i + l), fun i => inverse_pos (hb i) (h i),
    e, -l, fun i => ?_⟩
  rw [inverse_grad (hb i) (h i)]
  ring

def objective {I : Type} [Fintype I] (b z p : I → ℝ) :=
  ∑ i, (reg (b i) (p i) + z i * p i)

def movement {I : Type} [Fintype I] (b p g : I → ℝ) :=
  ∑ i, p i * (p i + b i) * g i ^ 2

def objective_diff_stmt : Prop := ∀ {I : Type} [Fintype I] {b z p y : I → ℝ},
    Leader b z p → (∑ i, y i) = 1 →
    objective b z y - objective b z p = ∑ i, divergence (b i) (p i) (y i)

theorem objective_diff : objective_diff_stmt := by
  intro I ii b z p y lead hy
  obtain ⟨c, hc⟩ := lead.balance
  unfold objective
  rw [← sum_sub_distrib]
  have t : (∑ i, c*(y i - p i)) = 0 := by
    rw [← mul_sum, sum_sub_distrib, hy, lead.sum, sub_self, mul_zero]
  conv_rhs => rw [← add_zero (∑ i, divergence (b i) (p i) (y i)), ← t, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold divergence
  rw [← hc i]
  ring

def leader_minimizes_stmt : Prop := ∀ {I : Type} [Fintype I] {b z p y : I → ℝ},
    (∀ i, 0 < b i) → Leader b z p → Distribution y →
    objective b z p ≤ objective b z y

theorem leader_minimizes : leader_minimizes_stmt := by
  intro I ii b z p y hb lead hy
  rw [← sub_nonneg, objective_diff lead hy.2]
  exact sum_nonneg fun i _ => divergence_pos (hb i) (lead.interior i) (hy.1 i)

def objective_update_stmt : Prop := ∀ {I : Type} [Fintype I] {z z' g : I → ℝ} {η : ℝ},
    (∀ i, z' i = z i + η * g i) → ∀ b y,
    objective b z' y = objective b z y + η * ∑ i, y i * g i

theorem objective_update : objective_update_stmt := by
  intro I ii z z' g η e b y
  unfold objective
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [e i]; ring

def leader_step_stmt : Prop := ∀ {I : Type} [Fintype I] {b z z' p y g : I → ℝ} {η : ℝ},
    (∀ i, 0 < b i) → Leader b z p → Leader b z' y → 0 ≤ η →
    (∀ i, 0 ≤ g i) → (∀ i, z' i = z i + η * g i) →
    η*(∑ i, p i * g i) ≤ objective b z' y - objective b z p + η^2/2 * movement b p g

theorem leader_step : leader_step_stmt := by
  intro I ii b z z' p y g η hb lead next hn hg e
  have t := sum_le_sum (s := univ) fun i _ =>
    one_step (hb i) (lead.interior i) (next.interior i).le (mul_nonneg hn (hg i))
  rw [sum_add_distrib, ← objective_diff lead next.sum] at t
  have u : (∑ i, η*g i*(p i-y i)) =
      η*(∑ i, p i*g i)-η*(∑ i, y i*g i) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have v : (∑ i, p i * (p i + b i) * (η*g i)^2/2) = η^2/2 * movement b p g := by
    rw [movement, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [u,v] at t
  rw [objective_update e]
  linarith only [t]

def oscillation_stmt : Prop := ∀ {I : Type} [Fintype I] {b d p y z : I → ℝ} {A : ℝ},
    (∀ i, 0 < b i) → (∀ i, 0 < d i) → (∀ i, rate (d i) = b i*A) →
    (∑ i, entropy (d i)) ≤ A → Distribution p → Distribution y → (∀ i, z i = 0) →
    objective b z y - objective b z p ≤ 2*A

theorem oscillation : oscillation_stmt := by
  intro I ii b d p y z A hb hd e hsum hp hy h0
  have a : objective b z y ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [h0, zero_mul, add_zero, reg]
    exact neg_nonpos.mpr (entropy_nonneg (div_nonneg (hy.1 i) (hb i).le))
  have c : (∑ i, Real.log (1+d i)) ≤ A := by
    apply le_trans _ hsum
    refine sum_le_sum fun i _ => ?_
    rw [entropy_decomposition (hd i)]
    exact le_add_of_nonneg_right (mul_pos (hd i) (price_pos (hd i))).le
  have f : (∑ i, (-Real.log (1+d i) - A*p i)) ≤ objective b z p := by
    refine sum_le_sum fun i _ => ?_
    rw [h0, zero_mul, add_zero]
    exact reg_floor (hb i) (hd i) (hp.1 i) (e i)
  rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, hp.2] at f
  linarith only [a,c,f]

def regret {I : Type} [Fintype I] (p y g : I → ℝ) :=
  (∑ i, p i * g i) - (∑ i, y i * g i)

structure Trajectory {I : Type} [Fintype I] (b : I → ℝ) (η : ℝ)
    (N : ℕ) (p g z : ℕ → I → ℝ) : Prop where
  zero : ∀ i, z 0 i = 0
  rule : ∀ t, t ≤ N → Leader b (z t) (p t)
  nonneg : ∀ t, t < N → ∀ i, 0 ≤ g t i
  update : ∀ t, t < N → ∀ i, z (t+1) i = z t i + η * g t i

def pathwise_stmt : Prop := ∀ {I : Type} [Fintype I] {b d y : I → ℝ} {A η : ℝ}
    {N : ℕ} {p g z : ℕ → I → ℝ},
    (∀ i, 0 < b i) → (∀ i, 0 < d i) → (∀ i, rate (d i) = b i*A) →
    (∑ i, entropy (d i)) ≤ A → Distribution y → 0 ≤ η → Trajectory b η N p g z →
    η*(∑ t ∈ range N, regret (p t) y (g t)) ≤
      2*A + η^2/2 * ∑ t ∈ range N, movement b (p t) (g t)

theorem pathwise : pathwise_stmt := by
  intro I ii b d y A η N p g z hb hd e budget hy he tr
  let φ := fun t => objective b (z t) (p t) - objective b (z t) y
  have last : φ N ≤ 0 := sub_nonpos.mpr (leader_minimizes hb (tr.rule N le_rfl) hy)
  have h := tr.rule 0 (Nat.zero_le N)
  have init : -φ 0 ≤ 2*A := by
    unfold φ
    rw [neg_sub]
    exact oscillation hb hd e budget ⟨fun i => (h.interior i).le, h.sum⟩ hy tr.zero
  have step : ∀ t ∈ range N, η * regret (p t) y (g t) ≤
      (φ (t+1) - φ t) + η^2/2 * movement b (p t) (g t) := by
    intro t ht
    have lt := mem_range.mp ht
    have q := leader_step hb (tr.rule t lt.le) (tr.rule (t+1) lt) he
      (tr.nonneg t lt) (tr.update t lt)
    unfold φ regret
    linarith only [q, objective_update (tr.update t lt) b y]
  have q := sum_le_sum step
  rw [sum_add_distrib, sum_range_sub, ← mul_sum, ← mul_sum] at q
  linarith only [q,init,last]

/-! ## Fractional internal and external observation prices -/

structure Prices (I J : Type) where
  obs : I → I → ℝ
  force : I → ℝ
  group : J → I → ℝ
  pay : J → ℝ

def Prices.cost {I J : Type} [Fintype I] (P : Prices I J) := ∑ i, P.force i

def Prices.play {I J : Type} [Fintype I] (P : Prices I J) (p : I → ℝ) (i : I) :=
  (1 - P.cost)*p i + P.force i

def Prices.prob {I J : Type} [Fintype I] (P : Prices I J) (p : I → ℝ) (i : I) :=
  ∑ s, P.play p s * P.obs s i

structure Cover {I J : Type} [Fintype I] [Fintype J] (P : Prices I J) (b : I → ℝ) : Prop where
  bit : ∀ i j, P.obs i j = 0 ∨ P.obs i j = 1
  self : ∀ i, P.obs i i = 1
  base : ∀ s, 0 ≤ P.force s
  half : P.cost ≤ 1/2
  active : ∀ j i, 0 ≤ P.group j i
  complete : ∀ j i, 0 < P.group j i → ∀ s, P.group j s ≤ P.obs s i
  paid : ∀ j, 0 ≤ P.pay j
  total : (∑ j, P.pay j) ≤ 1
  decompose : ∀ i, b i ≤
    (∑ s, P.force s * P.obs s i) + ∑ j, P.pay j * P.group j i

def play_law_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p : I → ℝ}, Cover P b → Distribution p →
    Distribution (P.play p) ∧ ∀ i, p i/2 ≤ P.play p i ∧ P.force i ≤ P.play p i

theorem play_law : play_law_stmt := by
  intro I J ii ij P b p v hp
  have t : ∀ i, p i/2 ≤ P.play p i ∧ P.force i ≤ P.play p i := by
    intro i
    unfold Prices.play
    constructor <;> linarith only [v.base i, hp.1 i,
      mul_le_mul_of_nonneg_right v.half (hp.1 i)]
  refine ⟨⟨fun i => (v.base i).trans (t i).2, ?_⟩, t⟩
  unfold Prices.play
  rw [sum_add_distrib, ← mul_sum, hp.2, Prices.cost]
  ring

def observation_lower_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p : I → ℝ}, Cover P b → Distribution p → ∀ i,
    p i/2 ≤ P.prob p i ∧ (∑ s, P.force s * P.obs s i) ≤ P.prob p i ∧
    ∀ j, 0 < P.group j i → (∑ s, p s * P.group j s) ≤ 2*P.prob p i

theorem observation_lower : observation_lower_stmt := by
  intro I J ii ij P b p v hp i
  obtain ⟨play, q⟩ := play_law v hp
  have pos : ∀ s, 0 ≤ P.obs s i := by
    intro s
    rcases v.bit s i with h | h <;> simp [h]
  refine ⟨?_, sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right (q s).2 (pos s)), ?_⟩
  · apply le_trans (q i).1
    have t := single_le_sum (f := fun s => P.play p s * P.obs s i)
      (fun s _ => mul_nonneg (play.1 s) (pos s)) (mem_univ i)
    simpa only [v.self i,mul_one] using t
  · intro j active
    rw [Prices.prob, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have m := mul_le_mul_of_nonneg_left (v.complete j i active s) (hp.1 s)
    linarith only [m, mul_le_mul_of_nonneg_right (q s).1 (pos s)]

def observed_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p : I → ℝ}, Cover P b → Distribution p → (∀ i, 0 < p i) → ∀ i, 0 < P.prob p i

theorem observed : observed_stmt := by
  intro I J ii ij P b p v hp hi i
  exact lt_of_lt_of_le (half_pos (hi i)) (observation_lower v hp i).1

def group_price_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p : I → ℝ}, Cover P b → Distribution p → (∀ i, 0 < p i) → ∀ j,
    (∑ i, p i * P.group j i / P.prob p i) ≤ 2

theorem group_price : group_price_stmt := by
  intro I J ii ij P b p v hp hi j
  by_cases t : ∃ i, 0 < P.group j i
  · obtain ⟨i, h⟩ := t
    let W := ∑ s, p s * P.group j s
    have w : 0 < W := lt_of_lt_of_le (mul_pos (hi i) h)
      (single_le_sum (f := fun s => p s * P.group j s)
        (fun s _ => mul_nonneg (hp.1 s) (v.active j s)) (mem_univ i))
    calc
      _ ≤ ∑ s, 2*(p s*P.group j s)/W := by
        refine sum_le_sum fun s _ => ?_
        rcases (v.active j s).eq_or_lt with hz|hs
        · simp [← hz]
        rw [div_le_div_iff₀ (observed v hp hi s) w]
        have a : W ≤ 2*P.prob p s := (observation_lower v hp s).2.2 j hs
        linarith only [mul_le_mul_of_nonneg_left a (mul_pos (hi s) hs).le]
      _ = 2 := by
        rw [← sum_div, ← mul_sum]
        exact mul_div_cancel_right₀ 2 w.ne'
  push Not at t
  have h : ∀ i, P.group j i = 0 := fun i => le_antisymm (t i) (v.active j i)
  simp [h]

def price_coordinate_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p : I → ℝ}, Cover P b → Distribution p → (∀ i, 0 < p i) → ∀ i,
    p i * (p i+b i) / P.prob p i ≤ 3*p i +
      ∑ j, P.pay j * (p i * P.group j i / P.prob p i)

theorem price_coordinate : price_coordinate_stmt := by
  intro I J ii ij P b p v hp hi i
  obtain ⟨a,c,_⟩ := observation_lower v hp i
  have q := observed v hp hi i
  have e : (∑ j, P.pay j * (p i * P.group j i / P.prob p i)) =
      p i * (∑ j, P.pay j * P.group j i) / P.prob p i := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [e, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ q]
  have h : p i + b i - (∑ j, P.pay j * P.group j i) ≤ 3 * P.prob p i := by
    linarith only [a,c,v.decompose i]
  linarith only [mul_le_mul_of_nonneg_left h (hp.1 i)]

def observation_price_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p : I → ℝ}, Cover P b → Distribution p → (∀ i, 0 < p i) →
    (∑ i, p i * (p i+b i) / P.prob p i) ≤ 5

theorem observation_price : observation_price_stmt := by
  intro I J ii ij P b p v hp hi
  apply le_trans (sum_le_sum (s := univ) fun i _ => price_coordinate v hp hi i)
  rw [sum_add_distrib, ← mul_sum, hp.2, sum_comm]
  have t := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (group_price v hp hi j) (v.paid j)
  rw [← sum_mul] at t
  simp_rw [← mul_sum]
  linarith only [t, v.total]

/-! ## Conditional first and second moments for the played action -/

def Prices.estimate {I J : Type} [Fintype I] (P : Prices I J) (p l : I → ℝ)
    (s i : I) := (l i / P.prob p i) * P.obs s i

def Bounded {I : Type} (l : I → ℝ) := ∀ i, l i ∈ Set.Icc (0:ℝ) 1

def unbiased_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p : I → ℝ}, Cover P b → Distribution p → (∀ i, 0 < p i) → ∀ (l : I → ℝ) i,
    av (P.play p) (fun s => P.estimate p l s i) = l i

theorem unbiased : unbiased_stmt := by
  intro I J ii ij P b p v hp hi l i
  unfold Prices.estimate
  rw [av_scale]
  exact div_mul_cancel₀ _ (observed v hp hi i).ne'

def estimate_square_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p l : I → ℝ}, Cover P b → Distribution p → (∀ i, 0 < p i) → Bounded l → ∀ i,
    av (P.play p) (fun s => P.estimate p l s i ^ 2) ≤ 1 / P.prob p i

theorem estimate_square : estimate_square_stmt := by
  intro I J ii ij P b p l v hp hi hl i
  have eq : (fun s => P.estimate p l s i ^ 2) =
      (fun s => (l i/P.prob p i)^2 * P.obs s i) := by
    funext s
    rw [Prices.estimate, mul_pow]
    rcases v.bit s i with e|e <;> simp [e]
  rw [eq, av_scale]
  have q := observed v hp hi i
  change (l i/P.prob p i)^2 * P.prob p i ≤ _
  field_simp
  nlinarith [(hl i).1,(hl i).2]

def estimate_movement_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p l : I → ℝ}, Cover P b → Distribution p → (∀ i, 0 < p i) →
    (∀ i, 0 < b i) → Bounded l →
    av (P.play p) (fun s => movement b p (P.estimate p l s)) ≤ 5

theorem estimate_movement : estimate_movement_stmt := by
  intro I J ii ij P b p l v hp hi hb hl
  unfold movement
  rw [av_sum (P.play p) (fun i s => p i * (p i + b i) * P.estimate p l s i ^ 2)]
  apply le_trans _ (observation_price v hp hi)
  refine sum_le_sum fun i _ => ?_
  rw [av_scale]
  apply le_trans (mul_le_mul_of_nonneg_left (estimate_square v hp hi hl i)
    (mul_nonneg (hp.1 i) (add_nonneg (hp.1 i) (hb i).le)))
  exact le_of_eq (by ring)

def estimate_gap_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p : I → ℝ}, Cover P b → Distribution p → (∀ i, 0 < p i) → ∀ (l y : I → ℝ),
    av (P.play p) (fun s => regret p y (P.estimate p l s)) = regret p y l

theorem estimate_gap : estimate_gap_stmt := by
  intro I J ii ij P b p v hp hi l y
  have e : ∀ w : I → ℝ, av (P.play p) (fun s => ∑ i, w i * P.estimate p l s i) =
      ∑ i, w i * l i := by
    intro w
    rw [av_sum (P.play p) (fun i s => w i * P.estimate p l s i)]
    exact sum_congr rfl fun i _ => by rw [av_scale, unbiased v hp hi]
  unfold regret
  rw [av_sub,e,e]

def force_cost_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {P : Prices I J}
    {b p l : I → ℝ}, Cover P b → Distribution p → Bounded l →
    ∀ y, regret (P.play p) y l ≤ regret p y l + P.cost

theorem force_cost : force_cost_stmt := by
  intro I J ii ij P b p l v hp hl y
  have c : 0 ≤ P.cost := sum_nonneg fun s _ => v.base s
  have t : (∑ i, P.play p i*l i) ≤ ∑ i, (p i*l i + P.force i) := by
    refine sum_le_sum fun i _ => ?_
    unfold Prices.play
    linarith only [mul_nonneg c (mul_nonneg (hp.1 i) (hl i).1),
      mul_le_mul_of_nonneg_left (hl i).2 (v.base i)]
  rw [sum_add_distrib] at t
  unfold regret Prices.cost
  linarith only [t]

/-! ## Run the algorithm against an arbitrary list of loss vectors

The recursive value averages over the actual sampled action. Its next
state depends only on the estimates revealed by that action. -/

structure Policy (I J : Type) where
  prices : Prices I J
  width : I → ℝ
  positive : ∀ i, 0 < width i
  step : ℝ
  learning : 0 < step

def Policy.base {I J : Type} [Fintype I] [Nonempty I] (P : Policy I J) (z : I → ℝ) :=
  Classical.choose (leader_exists P.positive z)

def Policy.dist {I J : Type} [Fintype I] [Nonempty I] (P : Policy I J) (z : I → ℝ) :=
  P.prices.play (P.base z)

def Policy.signal {I J : Type} [Fintype I] [Nonempty I] (P : Policy I J)
    (z l : I → ℝ) (s : I) := P.prices.estimate (P.base z) l s

def Policy.next {I J : Type} [Fintype I] [Nonempty I] (P : Policy I J)
    (z l : I → ℝ) (s i : I) := z i + P.step * P.signal z l s i

def Policy.potential {I J : Type} [Fintype I] [Nonempty I] (P : Policy I J)
    (z y : I → ℝ) := objective P.width z y - objective P.width z (P.base z)

def Policy.value {I J : Type} [Fintype I] [Nonempty I] (P : Policy I J) (y : I → ℝ) :
    List (I → ℝ) → (I → ℝ) → ℝ
  | [], _ => 0
  | l :: ls, z => av (P.dist z) (fun s =>
      (l s - av y l) + P.value y ls (P.next z l s))

def policy_rule_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I]
    (P : Policy I J) z, Leader P.width z (P.base z)

theorem policy_rule : policy_rule_stmt := by
  intro I J ii ni P z
  exact Classical.choose_spec (leader_exists P.positive z)

def policy_base_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I]
    (P : Policy I J) z, Distribution (P.base z)

theorem policy_base : policy_base_stmt := by
  intro I J ii ni P z
  have a := policy_rule P z
  exact ⟨fun i => (a.interior i).le, a.sum⟩

def policy_law_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {P : Policy I J}, Cover P.prices P.width → ∀ z, Distribution (P.dist z)

theorem policy_law : policy_law_stmt := by
  intro I J ii ni ij P v z
  exact (play_law v (policy_base P z)).1

def partial_feedback_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I]
    (P : Policy I J) (z l l' : I → ℝ) s,
    (∀ i, P.prices.obs s i ≠ 0 → l i = l' i) → P.next z l s = P.next z l' s

theorem partial_feedback : partial_feedback_stmt := by
  intro I J ii ni P z l l' s same
  funext i
  unfold Policy.next Policy.signal Prices.estimate
  by_cases h : P.prices.obs s i = 0
  · simp only [h, mul_zero]
  rw [same i h]

def potential_step_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {P : Policy I J} {l : I → ℝ}, Cover P.prices P.width → Bounded l →
    ∀ z y s, P.step * regret (P.base z) y (P.signal z l s) +
      P.potential (P.next z l s) y ≤
      P.potential z y + P.step^2/2 * movement P.width (P.base z) (P.signal z l s)

theorem potential_step : potential_step_stmt := by
  intro I J ii ni ij P l v hl z y s
  have lead := policy_rule P z
  have hg : ∀ i, 0 ≤ P.signal z l s i := by
    intro i
    have a : 0 ≤ P.prices.obs s i := by
      rcases v.bit s i with e|e <;> simp [e]
    exact mul_nonneg (div_nonneg (hl i).1
      (observed v (policy_base P z) lead.interior i).le) a
  have e : ∀ i, P.next z l s i = z i + P.step * P.signal z l s i := fun _ => rfl
  have t := leader_step P.positive lead (policy_rule P (P.next z l s)) P.learning.le hg e
  unfold Policy.potential regret
  linarith only [t, objective_update e P.width y]

def expected_step_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {P : Policy I J} {l : I → ℝ}, Cover P.prices P.width → Bounded l → ∀ z y,
    P.step * regret (P.dist z) y l +
      av (P.dist z) (fun s => P.potential (P.next z l s) y) ≤
      P.potential z y + (P.step*P.prices.cost + 5*P.step^2/2)

theorem expected_step : expected_step_stmt := by
  intro I J ii ni ij P l v hl z y
  have t := policy_law v z
  have f := av_mono t.1 (fun s => potential_step v hl z y s)
  rw [av_add, av_scale, av_add, av_const t.2, av_scale] at f
  have lead := policy_rule P z
  have q : av (P.dist z) (fun s => regret (P.base z) y (P.signal z l s)) =
      regret (P.base z) y l := estimate_gap v (policy_base P z) lead.interior l y
  have g : av (P.dist z) (fun s => movement P.width (P.base z) (P.signal z l s)) ≤ 5 :=
    estimate_movement v (policy_base P z) lead.interior P.positive hl
  have c : regret (P.dist z) y l ≤ regret (P.base z) y l + P.prices.cost :=
    force_cost v (policy_base P z) hl y
  rw [q] at f
  linarith only [f, mul_le_mul_of_nonneg_left g (sq_nonneg P.step),
    mul_le_mul_of_nonneg_left c P.learning.le]

def expected_path_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {P : Policy I J} {y : I → ℝ}, Cover P.prices P.width → Distribution y →
    ∀ losses : List (I → ℝ), (∀ l ∈ losses, Bounded l) → ∀ z,
    P.step * P.value y losses z ≤
      P.potential z y + losses.length * (P.step*P.prices.cost + 5*P.step^2/2)

theorem expected_path : expected_path_stmt := by
  intro I J ii ni ij P y v hy losses
  induction losses with
  | nil =>
    intro _ z
    simp only [Policy.value, List.length_nil, Nat.cast_zero, zero_mul, add_zero, mul_zero]
    exact sub_nonneg.mpr (leader_minimizes P.positive (policy_rule P z) hy)
  | cons l ls ih =>
    intro bounded z
    have ok := bounded l (List.mem_cons_self ..)
    have t := policy_law v z
    have future := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx))
    have h := av_mono t.1 (fun s => future (P.next z l s))
    rw [av_scale, av_add, av_const t.2] at h
    have a : av (P.dist z) (fun s => l s - av y l) = regret (P.dist z) y l := by
      rw [av_sub, av_const t.2]
      rfl
    rw [Policy.value, av_add, a, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h, expected_step v ok z y]

def priced_upper_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {P : Policy I J} {d y : I → ℝ} {A : ℝ}, Cover P.prices P.width → Distribution y →
    (∀ i, 0 < d i) → (∀ i, rate (d i) = P.width i*A) →
    (∑ i, entropy (d i)) ≤ A → ∀ losses : List (I → ℝ),
    (∀ l ∈ losses, Bounded l) →
    P.value y losses (fun _ => 0) ≤
      2*A/P.step + losses.length * (P.prices.cost + 5*P.step/2)

theorem priced_upper : priced_upper_stmt := by
  intro I J ii ni ij P d y A v hy hd he budget losses bounded
  have q := expected_path v hy losses bounded (fun _ => 0)
  have f : P.potential (fun _ => 0) y ≤ 2*A :=
    oscillation P.positive hd he budget (policy_base P _) hy (fun _ => rfl)
  rw [← sub_le_iff_le_add, le_div_iff₀ P.learning]
  linarith only [q, f]

/-! ## Convert dual prices to exploration probabilities -/

structure Allocation (I J : Type) where
  obs : I → I → ℝ
  group : J → I → ℝ
  d : I → ℝ
  internal : J → ℝ
  external : I → ℝ

structure Priced {I J : Type} [Fintype I] [Fintype J] (M : Allocation I J) (A L : ℝ) :
    Prop where
  area : 0 < A
  scale : 2 ≤ L
  candidates : ∀ i, 0 < M.d i
  graph : ∀ i j, M.obs i j = 0 ∨ M.obs i j = 1
  loops : ∀ i, M.obs i i = 1
  member : ∀ j i, 0 ≤ M.group j i
  clique : ∀ j i, 0 < M.group j i → ∀ s, M.group j s ≤ M.obs s i
  localPrice : ∀ j, 0 ≤ M.internal j
  queryPrice : ∀ i, 0 ≤ M.external i
  value : (∑ i, entropy (M.d i)) ≤ A
  budget : (∑ j, M.internal j) + L*(∑ s, M.external s) ≤ A
  pay : ∀ i, rate (M.d i) ≤ (∑ s, M.external s * M.obs s i) +
    ∑ j, M.internal j * M.group j i

def Allocation.table {I J : Type} (M : Allocation I J) (A : ℝ) : Prices I J :=
  ⟨M.obs, fun i => M.external i / A, M.group, fun j => M.internal j / A⟩

def Allocation.coef {I J : Type} (M : Allocation I J) (A : ℝ) (i : I) := rate (M.d i) / A

def exploration_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J]
    {M : Allocation I J} {A L : ℝ}, Priced M A L →
    (M.table A).cost ≤ 1/L ∧ (∑ j, (M.table A).pay j) ≤ 1

theorem exploration : exploration_stmt := by
  intro I J ii ij M A L t
  have h : 0 < L := by linarith only [t.scale]
  have v : 0 ≤ ∑ s, M.external s := sum_nonneg fun s _ => t.queryPrice s
  have u : 0 ≤ ∑ s, M.internal s := sum_nonneg fun s _ => t.localPrice s
  dsimp only [Prices.cost, Allocation.table]
  rw [← sum_div, ← sum_div, div_le_div_iff₀ t.area h, div_le_iff₀ t.area]
  constructor
  · linarith only [u, t.budget]
  linarith only [t.budget, mul_nonneg h.le v]

def allocation_cover_stmt : Prop := ∀ {I J : Type} [Fintype I] [Fintype J]
    {M : Allocation I J} {A L : ℝ}, Priced M A L → Cover (M.table A) (M.coef A)

theorem allocation_cover : allocation_cover_stmt := by
  intro I J ii ij M A L t
  obtain ⟨e,u⟩ := exploration t
  refine ⟨t.graph, t.loops, fun s => div_nonneg (t.queryPrice s) t.area.le,
    e.trans (one_div_le_one_div_of_le (by norm_num) t.scale), t.member, t.clique,
    fun j => div_nonneg (t.localPrice j) t.area.le, u, ?_⟩
  intro i
  have q := div_le_div_of_nonneg_right (t.pay i) t.area.le
  rw [add_div, sum_div, sum_div] at q
  dsimp only [Allocation.table, Allocation.coef]
  apply le_trans q
  exact le_of_eq (congrArg₂ (· + ·) (sum_congr rfl fun s _ => by ring)
    (sum_congr rfl fun j _ => by ring))

def Priced.algorithm {I J : Type} [Fintype I] [Fintype J] {M : Allocation I J}
    {A L : ℝ} (t : Priced M A L) (N : ℕ) (hn : 0 < N) : Policy I J where
  prices := M.table A
  width := M.coef A
  positive i := div_pos (price_pos (t.candidates i)) t.area
  step := Real.sqrt (A/N)
  learning := Real.sqrt_pos.mpr (div_pos t.area (by positivity))

def tuned_stmt : Prop := ∀ {A N c η L : ℝ}, 0 < N → 0 < η → η^2 = A/N →
    c ≤ 1/L → 2*A/η + N*(c+5*η/2) ≤ N/L + 9/2 * Real.sqrt (A*N)

theorem tuned : tuned_stmt := by
  intro A N c η L hn he eq co
  have e := (eq_div_iff hn.ne').mp eq
  have f : 2*A/η = 2*η*N := (div_eq_iff he.ne').mpr (by linarith only [e])
  have s : Real.sqrt (A*N) = η*N := by
    rw [← e, show η^2*N*N = (η*N)^2 by ring, Real.sqrt_sq (mul_pos he hn).le]
  rw [f,s,show N/L = N*(1/L) by ring]
  linarith only [mul_le_mul_of_nonneg_left co hn.le]

def paid_observation_upper_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {M : Allocation I J} {A L : ℝ} (t : Priced M A L) {N : ℕ} (hn : 0 < N)
    {y : I → ℝ}, Distribution y → ∀ losses : List (I → ℝ),
    losses.length = N → (∀ l ∈ losses, Bounded l) →
    (t.algorithm N hn).value y losses (fun _ => 0) ≤
      (N:ℝ)/L + 9/2 * Real.sqrt (A*N)

theorem paid_observation_upper : paid_observation_upper_stmt := by
  intro I J ii ni ij M A L t N hn y hy losses size bounded
  let P := t.algorithm N hn
  have v : Cover P.prices P.width := allocation_cover t
  have e : ∀ i, rate (M.d i) = P.width i * A := fun i =>
    (div_mul_cancel₀ _ t.area.ne').symm
  have a := priced_upper v hy t.candidates e t.value losses bounded
  rw [size] at a
  exact le_trans a (tuned (by positivity) P.learning
    (Real.sq_sqrt (div_nonneg t.area.le (by positivity))) (exploration t).1)

/-! ## Specialization to a star of singleton leaves

The value none represents the hub. The ordinary actions are some i.
The lower proof below treats small positive program values directly.
-/

structure StarScale (s L d : ℝ) : Prop where
  count : 2 ≤ s
  level : 1 ≤ L
  pos : 0 < d
  unit : d ≤ 1
  capacity : s*d ≤ L
  saturated : d = 1 ∨ s*d = L

def star_scale_stmt : Prop := ∀ {s L : ℝ}, 2 ≤ s → 1 ≤ L → StarScale s L (min 1 (L/s))

theorem star_scale : star_scale_stmt := by
  intro s L hs hl
  have p : 0 < s := by linarith
  have q : 0 < L := by linarith
  refine ⟨hs,hl,by positivity,min_le_left _ _,?_,?_⟩
  · rw [mul_comm, ← le_div_iff₀ p]
    exact min_le_right _ _
  rcases le_total 1 (L/s) with a|a
  · exact Or.inl (min_eq_left a)
  exact Or.inr (by rw [min_eq_right a, mul_div_cancel₀ _ p.ne'])

def star_mass_stmt : Prop := ∀ {s L d : ℝ}, StarScale s L d → 1 ≤ s*(d*rate d)

theorem star_mass : star_mass_stmt := by
  intro s L d v
  have hs : 0 < s := by linarith only [v.count]
  have ht : 0 < L := by linarith only [v.level]
  rcases v.saturated with e|e
  · rw [e, one_mul]
    linarith only [v.count, mul_le_mul_of_nonneg_left (price_half (d := 1)
      (by norm_num) le_rfl) hs.le]
  have t : 1/L ≤ 1 := (div_le_iff₀ ht).mpr (by linarith only [v.level])
  have p : Real.exp (1/L) ≤ 1+1/d := by
    apply le_trans (exp_small (by positivity) t)
    rw [show 1/d = s/L from (div_eq_div_iff v.pos.ne' ht.ne').mpr (by linarith only [e]),
      show 2*(1/L) = 2/L by ring]
    exact add_le_add_left (div_le_div_of_nonneg_right v.count ht.le) _
  have u := Real.log_le_log (Real.exp_pos _) p
  rw [Real.log_exp] at u
  rw [← mul_assoc,e,mul_comm, ← div_le_iff₀ ht]
  exact u

def star_value_stmt : Prop := ∀ {s L d : ℝ}, StarScale s L d →
    L * Real.log (1+s/L) ≤ s * entropy d ∧ s*entropy d ≤ 6*L*Real.log (1+s/L)

theorem star_value : star_value_stmt := by
  intro s L d v
  have hs : 0 < s := by linarith only [v.count]
  have ht : 0 < L := by linarith only [v.level]
  have h1 := mul_le_mul_of_nonneg_left (comparable_price v.pos v.unit).1 hs.le
  have h2 := mul_le_mul_of_nonneg_left (comparable_price v.pos v.unit).2 hs.le
  rcases v.saturated with e|e
  · subst d
    have k : 0 < s/L := by positivity
    have a := Real.log_le_sub_one_of_pos (show 0 < 1+s/L by positivity)
    have q : Real.log (1+s/L) ≥ s/L/(1+s/L) := by
      have r := log_increment (s := 1+s/L) (t := 1) (by positivity) one_pos
      rw [Real.log_one,sub_zero] at r
      rw [show s/L/(1+s/L) = 1-1/(1+s/L) by field_simp; ring]
      exact r
    have u : 1 + s/L ≤ 2 := by
      have n := v.capacity
      have m : s/L ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
      linarith
    have f := (div_le_iff₀ (show 0 < 1+s/L by positivity)).mp q
    have z := Real.log_nonneg (show 1 ≤ 1+s/L by linarith)
    have g : s/L ≤ 2*Real.log (1+s/L) := by
      linarith only [f, mul_le_mul_of_nonneg_left u z]
    have ub : Real.log (1+s/L) ≤ s/L := by linarith
    have y : 1 ≤ entropy 1 := by
      rw [entropy_decomposition (by norm_num : (0:ℝ)<1)]
      have c := price_half (d:=1) (by norm_num) le_rfl
      norm_num [rate] at c ⊢
      linarith
    constructor
    · linarith only [mul_le_mul_of_nonneg_left y hs.le, (le_div_iff₀ ht).mp ub]
    linarith only [h2, (div_le_iff₀ ht).mp g,
      mul_le_mul_of_nonneg_left (price_bounds (d:=1) (by norm_num)).2 hs.le]
  have r : Real.log (1+s/L) = rate d := by
    rw [rate, show s/L = 1/d from (div_eq_div_iff ht.ne' v.pos.ne').mpr (by linarith only [e])]
  rw [r]
  constructor
  · linarith only [h1, congrArg (fun x => x * rate d) e]
  linarith only [h2, congrArg (fun x => x * rate d) e, mul_pos ht (price_pos v.pos)]

def starPlan (I : Type) [DecidableEq I] (d : ℝ) : Allocation (Option I) (Option I) where
  obs a b := if a = none ∨ b = none ∨ a = b then 1 else 0
  group a b := if a = b then 1 else 0
  d i := if i = none then 1 else d
  internal i := if i = none then rate 1 else if d = 1 then rate d else 0
  external i := if i = none then (if d = 1 then 0 else rate d) else 0

def starArea (s d : ℝ) := entropy 1 + s*entropy d

def star_budget_stmt : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I] {d L : ℝ},
    StarScale (Fintype.card I) L d →
    (∑ i, (starPlan I d).internal i) + L*(∑ s, (starPlan I d).external s) ≤
      starArea (Fintype.card I) d

theorem star_budget : star_budget_stmt := by
  intro I ii di d L v
  have a := (comparable_price (d := 1) (by norm_num) le_rfl).1
  have c := mul_le_mul_of_nonneg_left (comparable_price v.pos v.unit).1
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  rw [Fintype.sum_option, Fintype.sum_option]
  unfold starArea
  by_cases e : d = 1
  · simp [starPlan, e, nsmul_eq_mul]
    rw [e] at c
    linarith only [a,c]
  have u := v.saturated.resolve_left e
  simp [starPlan, e]
  linarith only [a,c,congrArg (fun x => x*rate d) u]

def star_pay_stmt : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I] {d : ℝ}, 0 < d →
    ∀ i : Option I, let M := starPlan I d
    rate (M.d i) ≤ (∑ s, M.external s * M.obs s i) + ∑ j, M.internal j * M.group j i

theorem star_pay : star_pay_stmt := by
  intro I ii di d hd i
  dsimp only
  have e : (∑ j, (starPlan I d).internal j * (starPlan I d).group j i) =
      (starPlan I d).internal i := by
    simp only [starPlan, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_ite_eq' i]
  rw [e, Fintype.sum_option]
  cases i <;> by_cases h : d = 1 <;> simp [starPlan,h]
  exact (price_pos hd).le

def star_priced_stmt : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I] {d L : ℝ},
    StarScale (Fintype.card I) L d → 2 ≤ L →
    Priced (starPlan I d) (starArea (Fintype.card I) d) L

theorem star_priced : star_priced_stmt := by
  intro I ii di d L v hl
  have p := price_pos v.pos
  have q := price_pos (d := 1) (by norm_num)
  refine ⟨?_, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, star_budget v, star_pay v.pos⟩
  · unfold starArea
    have s := (comparable_price (d:=1) (by norm_num) le_rfl).1
    exact add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg (Nat.cast_nonneg _) (entropy_nonneg v.pos.le))
  · intro i
    simp only [starPlan]
    split
    · norm_num
    exact v.pos
  · intro i j
    simp only [starPlan]
    split <;> simp
  · intro i
    simp [starPlan]
  · intro j i
    simp only [starPlan]
    split <;> norm_num
  · intro j i h s
    have t : j = i := by by_contra h'; simp [starPlan, h'] at h
    subst j
    unfold starPlan
    dsimp only
    split_ifs <;> simp_all
  · intro j
    dsimp only [starPlan]
    split_ifs <;> linarith only [p,q]
  · intro j
    dsimp only [starPlan]
    split_ifs <;> linarith only [p]
  rw [Fintype.sum_option]
  simp [starPlan,starArea,nsmul_eq_mul]

def star_area_stmt : Prop := ∀ {s L d : ℝ}, StarScale s L d →
    starArea s d ≤ 3*(s*entropy d)

theorem star_area : star_area_stmt := by
  intro s L d v
  have m := star_mass v
  have u := mul_le_mul_of_nonneg_left (comparable_price v.pos v.unit).1
    (show 0 ≤ s by linarith only [v.count])
  have l := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1 by norm_num)
  have c : entropy 1 ≤ 2 := by
    unfold entropy
    rw [Real.log_one]
    linarith
  unfold starArea
  linarith only [m,u,c]

def star_root_stmt : Prop := ∀ {s L d N : ℝ}, StarScale s L d →
    0 ≤ N → L^2 * (s*entropy d) ≤ N →
    Real.sqrt (starArea s d * N) ≤ 2 * N/L

theorem star_root : star_root_stmt := by
  intro s L d N u hn bd
  have hl : 0 < L := by linarith only [u.level]
  have h : L^2 * (starArea s d * N) ≤ 4*N^2 := by
    linarith only [mul_le_mul_of_nonneg_left (star_area u)
      (mul_nonneg (sq_nonneg L) hn), mul_le_mul_of_nonneg_right bd hn, sq_nonneg N]
  rw [le_div_iff₀ hl, mul_comm, ← Real.sqrt_sq hl.le,
    ← Real.sqrt_mul (sq_nonneg _)]
  have q := Real.sqrt_le_sqrt h
  rw [show 4*N^2 = (2*N)^2 by ring, Real.sqrt_sq (by positivity)] at q
  exact q

def star_upper_stmt : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I] {d L : ℝ}
    (v : StarScale (Fintype.card I) L d) (hl : 2 ≤ L) {N : ℕ} (hn : 0 < N),
    L^2 * ((Fintype.card I:ℝ)*entropy d) ≤ N → ∀ {y : Option I → ℝ}, Distribution y →
    ∀ losses : List (Option I → ℝ), losses.length = N → (∀ l ∈ losses, Bounded l) →
    ((star_priced v hl).algorithm N hn).value y losses (fun _ => 0) ≤ 10 * N / L

theorem star_upper : star_upper_stmt := by
  intro I ii di d L v hl N hn bd y hy losses size bounds
  have t := paid_observation_upper (star_priced v hl) hn hy losses size bounds
  have s := star_root v (Nat.cast_nonneg _) bd
  rw [show 2*(N:ℝ)/L = 2*((N:ℝ)/L) by ring] at s
  rw [show 10*(N:ℝ)/L = 10*((N:ℝ)/L) by ring]
  linarith only [s,t]

/-! ## Histories on a star. Null and changed play use the same seed. -/

abbrev History (I : Type) := List (Option I × (I → Option Bool))
abbrev Stream (I : Type) := I → ℕ → Bool
abbrev ChoiceOn (I : Type) := History I → Option I

def times {I : Type} [DecidableEq I] (a : Option I) : History I → ℕ
  | [] => 0
  | (s, _) :: rest => times a rest + if s = a then 1 else 0

def reads {I : Type} [DecidableEq I] (i : I) (h : History I) :=
  times none h + times (some i) h

def takeStep {I : Type} [DecidableEq I] (f : ChoiceOn I) (x : Stream I) (h : History I) :
    History I :=
  (f h, fun i => if f h = none ∨ f h = some i then some (x i (reads i h)) else none) :: h

def transcript {I : Type} [DecidableEq I] (f : ChoiceOn I) (x : Stream I) : ℕ → History I
  | 0 => []
  | N + 1 => takeStep f x (transcript f x N)

def time_budget_stmt : Prop := ∀ {I : Type} [DecidableEq I] [Fintype I] (f : ChoiceOn I)
    (x : Stream I) (N : ℕ), (∑ j, times j (transcript f x N)) = N

theorem time_budget : time_budget_stmt := by
  intro I di ii f x N
  induction N with
  | zero => simp [transcript,times]
  | succ N ih =>
    rw [transcript]
    unfold takeStep
    simp only [times,sum_add_distrib,ih]
    rw [Fintype.sum_ite_eq (f (transcript f x N)) (fun _ => (1:ℕ))]

def step_counts_stmt : Prop := ∀ {I : Type} [DecidableEq I] (f : ChoiceOn I)
    (x : Stream I) (h : History I) (i : I),
    reads i (takeStep f x h) = reads i h + if f h = none ∨ f h = some i then 1 else 0

theorem step_counts : step_counts_stmt := by
  intro I di f x h i
  simp only [reads, takeStep, times]
  cases f h <;> simp <;> omega

def history_prefix_stmt : Prop := ∀ {I : Type} [DecidableEq I] {f : ChoiceOn I}
    {x y : Stream I} {i : I} {m : ℕ},
    (∀ j, j ≠ i → ∀ k, x j k = y j k) → (∀ k, k < m → x i k = y i k) →
    ∀ N, reads i (transcript f x N) ≤ m → transcript f x N = transcript f y N

theorem history_prefix : history_prefix_stmt := by
  intro I di f x y i m other first N
  induction N with
  | zero => exact fun _ => rfl
  | succ N ih =>
    rw [transcript, transcript, step_counts]
    intro bound
    have eq := ih (by omega)
    rw [← eq]
    let h := transcript f x N
    have ans : (fun j => if f h = none ∨ f h = some j then some (x j (reads j h)) else none) =
        (fun j => if f h = none ∨ f h = some j then some (y j (reads j h)) else none) := by
      funext j
      by_cases e : j = i
      · subst j
        by_cases hit : f h = none ∨ f h = some i
        · rw [if_pos hit] at bound
          rw [if_pos hit, if_pos hit, first _ (show reads i h < m by exact bound)]
        rw [if_neg hit,if_neg hit]
      rw [other j e]
    unfold takeStep
    dsimp [h] at ans
    rw [ans]

structure StarRun (I Ω : Type) where
  N : ℕ
  L : ℝ
  d : ℝ
  p : Ω → ℝ
  policy : Ω → ChoiceOn I
  coins : Ω → Stream I
  newTail : I → Ω → ℕ → Bool

def StarRun.limit {I Ω : Type} (D : StarRun I Ω) := prefix_cap (scale 1 D.L) D.d

def StarRun.prefixes {I Ω : Type} (D : StarRun I Ω) (i : I) (w : Ω) : Tape D.limit :=
  fun k => D.coins w i k.val

def StarRun.Y {I Ω : Type} (D : StarRun I Ω) :=
  coin_density (noise 1 D.L) (n := fun _ => D.limit) D.prefixes

def StarRun.alternative {I Ω : Type} [DecidableEq I] (D : StarRun I Ω) (i : I) (w : Ω) :
    Stream I := fun j k =>
  if j = i ∧ D.limit ≤ k then D.newTail i w k else D.coins w j k

def StarRun.path {I Ω : Type} [DecidableEq I] (D : StarRun I Ω) (w : Ω) :=
  transcript (D.policy w) (D.coins w) D.N

def StarRun.X {I Ω : Type} [DecidableEq I] (D : StarRun I Ω) (i : I) (w : Ω) : ℝ :=
  times (some i) (D.path w) / (D.N:ℝ)

def StarRun.change {I Ω : Type} [DecidableEq I] (D : StarRun I Ω) (i : I) (w : Ω) : ℝ :=
  times (some i) (transcript (D.policy w) (D.alternative i w) D.N) / (D.N:ℝ)

def StarRun.hubs {I Ω : Type} [Fintype Ω] [DecidableEq I] (D : StarRun I Ω) :=
  av D.p (fun w => (times none (D.path w) : ℝ))

def StarRun.rows {I Ω : Type} [DecidableEq I] (D : StarRun I Ω) : Visits I (Option I) Ω where
  charge a := if a = none then D.L else 1
  sees a i := if a = none ∨ a = some i then 1 else 0
  count a w := times a (D.path w)

structure StarLaw {I Ω : Type} [Fintype I] [Fintype Ω] (D : StarRun I Ω) : Prop where
  time : 0 < D.N
  program : StarScale (Fintype.card I) D.L D.d
  tested : (D.N:ℝ) ≤ 8*D.L^2*((Fintype.card I:ℝ)*entropy D.d)
  positive : ∀ w, 0 ≤ D.p w
  norm : (∑ w, D.p w) = 1
  prefixes : CoinLaw D.p (fun _ => D.limit) D.prefixes

def action_bound_stmt : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I] (f : ChoiceOn I)
    (x : Stream I) (N : ℕ) (a : Option I), times a (transcript f x N) ≤ N

theorem action_bound : action_bound_stmt := by
  intro I ii di f x N a
  apply le_trans _ (time_budget f x N).le
  exact single_le_sum (f := fun j => times j (transcript f x N))
    (fun _ _ => Nat.zero_le _) (mem_univ a)

def star_exposures_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [DecidableEq I] (D : StarRun I Ω)
    i w, D.rows.visits i w = (reads i (D.path w):ℝ)

theorem star_exposures : star_exposures_stmt := by
  intro I Ω ii di D i w
  rw [Visits.visits,Fintype.sum_option]
  simp [StarRun.rows,reads,ite_mul]

def star_agreement_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [DecidableEq I] (D : StarRun I Ω)
    i w, D.change i w = D.X i w ∨ (D.limit:ℝ) ≤ D.rows.visits i w

theorem star_agreement : star_agreement_stmt := by
  intro I Ω ii di D i w
  rw [star_exposures]
  rcases le_total D.limit (reads i (D.path w)) with hit | bound
  · exact Or.inr (Nat.cast_le.mpr hit)
  have q : D.path w = transcript (D.policy w) (D.alternative i w) D.N := by
    apply history_prefix (i := i) (m := D.limit) _ _ _ bound
    · intro j ne k
      simp [StarRun.alternative,ne]
    intro k hk
    simp [StarRun.alternative, not_le.mpr hk]
  left
  rw [StarRun.change,StarRun.X,q]

def star_fractions_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {D : StarRun I Ω}, StarLaw D →
    (∀ i w, 0 ≤ D.X i w) ∧ (∀ w, (∑ i, D.X i w) ≤ 1) ∧ (∀ i w, D.change i w ≤ 1)

theorem star_fractions : star_fractions_stmt := by
  intro I Ω ii di io D v
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr v.time
  refine ⟨fun i w => div_nonneg (Nat.cast_nonneg _) hn.le, ?_, ?_⟩
  · intro w
    have t : (∑ a, times a (D.path w)) = D.N := time_budget _ _ _
    rw [Fintype.sum_option] at t
    unfold StarRun.X
    rw [← sum_div, div_le_iff₀ hn, one_mul, ← Nat.cast_sum]
    exact Nat.cast_le.mpr (by omega)
  intro i w
  unfold StarRun.change
  rw [div_le_iff₀ hn,one_mul]
  exact Nat.cast_le.mpr (action_bound _ _ _ _)

def star_read_budget_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {D : StarRun I Ω}, StarLaw D → D.L * D.hubs ≤ D.N →
    (∑ j, D.rows.charge j * av D.p (fun w => (D.rows.count j w:ℝ))) ≤ 2*D.N

theorem star_read_budget : star_read_budget_stmt := by
  intro I Ω ii di io D e h
  have g : (∑ i, av D.p (fun w => (times (some i) (D.path w):ℝ))) ≤ D.N := by
    rw [← av_sum D.p (fun i w => (times (some i) (D.path w):ℝ)),
      ← av_const e.norm (D.N:ℝ)]
    apply av_mono e.positive
    intro w
    have t := time_budget (D.policy w) (D.coins w) D.N
    rw [Fintype.sum_option] at t
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    unfold StarRun.path
    omega
  rw [Fintype.sum_option]
  simp only [StarRun.rows, if_true, Option.some_ne_none, if_false, one_mul]
  unfold StarRun.hubs at h
  linarith only [h,g]

def star_feasible_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {D : StarRun I Ω}, StarLaw D → D.L * D.hubs ≤ D.N →
    Feasible D.rows D.p (fun _ => D.d) D.N 1

theorem star_feasible : star_feasible_stmt := by
  intro I Ω ii di io D e h
  have hl := e.program.level
  have l : 0 < D.L := by linarith
  refine ⟨?_, ?_, fun a w => action_bound (D.policy w) (D.coins w) D.N a, ?_,
    star_read_budget e h, ?_⟩
  · intro j
    simp only [StarRun.rows]
    split <;> linarith
  · intro j i
    simp only [StarRun.rows]
    split <;> simp
  · intro j
    cases j with
    | none => simpa [StarRun.rows,nsmul_eq_mul] using e.program.capacity
    | some i => simpa [StarRun.rows,ite_mul] using e.program.unit
  intro i
  rw [Fintype.sum_option]
  have t : 1 / D.L ≤ 1 := (div_le_iff₀ l).mpr (by linarith)
  simpa [StarRun.rows,one_div] using t

def single_prior_stmt : Prop := ∀ {Ω : Type} [Fintype Ω] {p x Y : Ω → ℝ} {w : ℝ},
    (∀ o, 0 ≤ p o) → 0 ≤ w → w * fluct p Y ≤ 1/64 →
    (∀ o, 0 ≤ x o) → (∀ o, x o ≤ 1) →
    w * av p (fun o => Y o * x o) ≤ (w+1/16) * av p x + w/16

theorem single_prior : single_prior_stmt := by
  intro Ω io p x Y w hp hw hv hx hx'
  apply le_trans (b := av p (fun o => (w+1/16)*x o + 4*w^2*(Y o-1)^2))
  · rw [← av_scale]
    apply av_mono hp
    intro o
    linarith only [mul_le_mul_of_nonneg_left (hx' o) (hx o),
      sq_nonneg (8*w*(Y o-1)-x o)]
  rw [av_add,av_scale,av_scale]
  unfold fluct at hv
  linarith only [mul_le_mul_of_nonneg_left hv hw]

def uniform_prior_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
    {p : Ω → ℝ} {Y X : I → Ω → ℝ} {w : ℝ},
    (∀ o, 0 ≤ p o) → (∑ o, p o) = 1 → 0 ≤ w → 1 ≤ ∑ _ : I, w →
    2*w ≤ ∑ _ : I, w → (∀ i, w * fluct p (Y i) ≤ 1/64) →
    (∀ i o, 0 ≤ X i o) → (∀ o, (∑ i, X i o) ≤ 1) →
    (∑ i, w * av p (fun o => Y i o * X i o)) ≤ 5*(∑ _ : I, w)/8

theorem uniform_prior : uniform_prior_stmt := by
  intro I Ω ii io p Y X w hp hn hw mass count hv hx hs
  have one : ∀ i o, X i o ≤ 1 := fun i o =>
    (single_le_sum (f := fun j => X j o) (fun j _ => hx j o) (mem_univ i)).trans (hs o)
  have total : (∑ i, av p (X i)) ≤ 1 := by
    rw [← av_sum p X, ← av_const hn 1]
    exact av_mono hp hs
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    single_prior hp hw (hv i) (hx i) (one i))
  rw [sum_add_distrib, ← mul_sum, ← sum_div]
  linarith only [count, mass, mul_le_mul_of_nonneg_left total (show 0 ≤ w+1/16 by positivity)]

def star_moments_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [Fintype Ω] {D : StarRun I Ω},
    StarLaw D → ∀ i, D.d * fluct D.p (D.Y i) ≤ 1/256 ∧
    D.d * rate D.d * fluct D.p (D.Y i) ≤ 1/64

theorem star_moments : star_moments_stmt := by
  intro I Ω ii io D e i
  obtain ⟨sb, _, _, sc⟩ := calibration le_rfl e.program.level
  have t : fluct D.p (D.Y i) = (1+4*noise 1 D.L ^2)^D.limit-1 :=
    coin_variance e.prefixes e.norm _ _
  rw [t]
  exact prefix_moments e.program.pos e.program.unit sb sc

def star_join_stmt : Prop := ∀ {B T W P C : ℝ}, 0 < B → 16384*T ≤ 24*B*W →
    1 ≤ W → P ≤ 5*W/8 → C ≤ 4*T + B*W/128 →
    P + W/16 + (2/B)*C ≤ 3*W/4

theorem star_join : star_join_stmt := by
  intro B T W P C hb scale hw p c
  rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ hb]
  linarith only [scale,c,mul_le_mul_of_nonneg_left hw hb.le, hb,
    mul_le_mul_of_nonneg_left p hb.le]

def star_loss_budget_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {D : StarRun I Ω}, StarLaw D → D.L * D.hubs ≤ D.N →
    (∑ i, (D.d * rate D.d) * av D.p (fun w => D.Y i w * D.change i w)) ≤
      3*(∑ _ : I, D.d * rate D.d)/4

theorem star_loss_budget : star_loss_budget_stmt := by
  intro I Ω ii di io D e small
  let B := scale 1 D.L
  let r := rate D.d
  let w := D.d * r
  let W := ∑ _ : I, w
  let V := D.rows.layers D.N (fun _ => D.limit)
  have v := e.program
  have hd := v.pos
  have hr : 0 ≤ r := (price_pos hd).le
  have hw : 0 ≤ w := mul_nonneg hd.le hr
  have area : W = (Fintype.card I:ℝ)*w := by
    rw [show W = ∑ _ : I, w from rfl, sum_const, card_univ, nsmul_eq_mul]
  have mass : 1 ≤ W := by rw [area]; exact star_mass v
  have twice : 2*w ≤ W := area.symm ▸ mul_le_mul_of_nonneg_right v.count hw
  have f := star_feasible e small
  obtain ⟨sb, dp, du, _⟩ := calibration le_rfl v.level
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) sb
  have a : Admissible D.p (fun _ => D.d) (fun _ => r) B 1 D.N V :=
    layer_feasible f le_rfl sb (fun _ => hd) (fun _ => v.unit)
  have fit : 16384*(D.N:ℝ) ≤ 24*B*W := by
    have t := scale_fit (d := fun _ : I => D.d) (fun _ => hd) (fun _ => v.unit)
      le_rfl (L := D.L) (T := D.N) (by simpa [nsmul_eq_mul] using e.tested)
    simpa only [mul_one] using t
  have ys : ∀ i, av D.p (D.Y i) = 1 := coin_mean e.prefixes _
  have ind : Factors D.p D.Y := coin_factors e.prefixes _
  have ys' : ∀ i o, 0 ≤ D.Y i o := fun i o => fair_positive dp.le du (D.prefixes i o)
  obtain ⟨hx, total, changed⟩ := star_fractions e
  have play := uniform_prior e.positive e.norm hw mass twice
    (fun i => (star_moments e i).2) hx total
  have c : (∑ i, D.d * av D.p (fun o => D.Y i o * V.cover i o)) ≤
      4*D.N + B*W/128 := by
    have t := sum_price a e.positive (independent_centered ind e.norm ys) (fun _ => hd.le)
      (fun _ => hr) (fun i => (star_moments e i).1) hb.le le_rfl
    simpa only [mul_one] using t
  have step : ∀ i, w * av D.p (fun o => D.Y i o * D.change i o) ≤
      w * av D.p (fun o => D.Y i o * D.X i o) + w/16 +
      (2/B) * (D.d * av D.p (fun o => D.Y i o * V.cover i o)) := by
    intro i
    have z : ∀ o, D.change i o = D.X i o ∨ B*r ≤ 2*(V.cover i o + 0) := by
      intro o
      rcases star_agreement D i o with same | hit
      · exact Or.inl same
      have reached := layer_hit f (fun _ => D.limit) i o 0 le_rfl (by simpa using hit)
      exact Or.inr ((cap_interval sb hd v.unit).1.trans
        (mul_le_mul_of_nonneg_left reached (by norm_num)))
    have u := target_bill (m := fun _ => 0) e.positive e.norm (ys' i) (ys i)
      hd v.unit hr (star_moments e i).1 hb (hx i) (changed i)
      (fun o => sum_nonneg fun j _ => mul_nonneg (a.nonneg j o) (a.mask j i))
      (fun _ => le_rfl) z
    simpa only [mul_zero, av_const e.norm, add_zero] using u
  apply le_trans (sum_le_sum (s:=univ) fun i _ => step i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum (a := 2/B)]
  exact star_join hb fit mass play c

/-- Either the expected cost of the null hub pulls is already large, or
    on some changed leaf the expected gap to that leaf is large. Here the
    hub has unit loss. The expression drops its additional half-unit gap. -/
def star_lower_stmt : Prop := ∀ {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {D : StarRun I Ω}, StarLaw D →
    (D.N:ℝ)/(16384*D.L) ≤ D.hubs/2 ∨
    ∃ i, (D.N:ℝ)/(16384*D.L) ≤ noise 1 D.L * ((D.N:ℝ) -
      (D.N:ℝ) * av D.p (fun w => D.Y i w * D.change i w))

theorem star_lower : star_lower_stmt := by
  intro I Ω ii di io D e
  have hL : 0 < D.L := by linarith only [e.program.level]
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr e.time
  rcases le_total (D.N:ℝ) (D.L * D.hubs) with hub | small
  · left
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn,hub]
  right
  have hc : 0 < (Fintype.card I:ℝ) := by linarith only [e.program.count]
  have nz := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hc)
  let x := fun i => av D.p (fun w => D.Y i w * D.change i w)
  have h : ∃ i, x i ≤ 3/4 := by
    by_contra! not_small
    have a := mul_pos e.program.pos (price_pos e.program.pos)
    have s : (∑ _ : I, (D.d * rate D.d) * (3/4)) < ∑ i, (D.d * rate D.d)*x i :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => mul_lt_mul_of_pos_left (not_small i) a)
    rw [← sum_mul] at s
    unfold x at s
    linarith only [s,star_loss_budget e small]
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  unfold noise
  rw [Real.sqrt_one]
  field_simp
  unfold x at hi
  nlinarith only [hi,hn]

/-! ## Explicit star transition

The real parameters v and g in the long-star calculation are cube roots
of T and 1 + log(s/v). The bounds only use their defining equalities.
-/

structure Balanced (s N L d : ℝ) : Prop where
  level : StarScale s L d
  tested : N ≤ 8*L^2*(s*entropy d)
  paid : L < 2 ∨ L^2*(s*entropy d) ≤ 6*N

def bandit_scale_stmt : Prop := ∀ {s N : ℝ}, 2 ≤ s → s^3 ≤ N →
    Balanced s N (Real.sqrt (N/s)) 1 ∧ N / Real.sqrt (N/s) = Real.sqrt (s*N)

theorem bandit_scale : bandit_scale_stmt := by
  intro s N hs hi
  have sp : 0 < s := by linarith
  have np : 0 < N := lt_of_lt_of_le (by positivity) hi
  let L := Real.sqrt (N/s)
  have p : 0 < L := by unfold L; positivity
  have e : L^2*s = N := by
    unfold L
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ sp.ne']
  have v : s ≤ L := by
    by_contra! h
    have t : L*L < s*s := by nlinarith
    linarith only [mul_lt_mul_of_pos_right t sp, e, hi]
  have lo : 1 ≤ entropy 1 := by
    rw [entropy_decomposition (by norm_num : (0:ℝ) < 1)]
    have c := price_half (d:=1) (by norm_num) le_rfl
    norm_num [rate] at c ⊢
    linarith
  have up : entropy 1 ≤ 2 := by
    unfold entropy
    rw [Real.log_one]
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1 by norm_num)]
  constructor
  · refine ⟨⟨hs, by linarith, one_pos, le_rfl, by linarith, Or.inl rfl⟩, ?_, Or.inr ?_⟩
    · change N ≤ 8*L^2*(s*entropy 1)
      linarith only [np, e,mul_le_mul_of_nonneg_left lo (mul_pos (sq_pos_of_pos p) sp).le]
    change L^2*(s*entropy 1) ≤ 6*N
    linarith only [np, e,mul_le_mul_of_nonneg_left up (mul_pos (sq_pos_of_pos p) sp).le]
  change N/L = Real.sqrt (s*N)
  rw [show s*N = (s*L)^2 by linarith only [congrArg (fun x => s*x) e],
    Real.sqrt_sq (mul_pos sp p).le, div_eq_iff p.ne']
  linarith only [e]

def star_log_stmt : Prop := ∀ {s v g L : ℝ}, 1 ≤ v → v ≤ s → 1 ≤ g →
    g^3 = 1 + Real.log (s/v) → L = max 1 (v/g) →
    g^3 ≤ 3*Real.log (1+s/L) ∧ Real.log (1+s/L) ≤ 2*g^3

theorem star_log : star_log_stmt := by
  intro s v g L hv hs hg eq hL
  have gp : 0 < g := by linarith
  have vp : 0 < v := by linarith
  have sp : 0 < s := by linarith
  have lo : 1 ≤ L := hL.symm ▸ le_max_left _ _
  have lp : 0 < L := by linarith
  have hi : L ≤ v := by
    rw [hL]
    apply max_le hv
    exact (div_le_iff₀ gp).mpr (by nlinarith)
  have y : s/v ≤ s/L := div_le_div_of_nonneg_left sp.le lp hi
  have a : 1 ≤ s/L := (one_le_div lp).mpr (hi.trans hs)
  have h1 := Real.log_le_log (div_pos sp vp) (show s/v ≤ 1+s/L by linarith)
  have h2 : 1/2 ≤ Real.log (1+s/L) := by
    have q := price_half (d:=1) (by norm_num) le_rfl
    apply le_trans q
    exact Real.log_le_log (by positivity) (by linarith)
  constructor
  · linarith
  have h3 : s/L ≤ (s/v)*g := by
    have z : v/g ≤ L := hL.symm ▸ le_max_right _ _
    rw [div_le_iff₀ lp, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ vp]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ gp).mp z) sp.le]
  have t := Real.log_le_log (show 0 < 1+s/L by positivity)
    (show 1+s/L ≤ 2*(s/v)*g by linarith only [h3,a])
  rw [Real.log_mul (by positivity) gp.ne', Real.log_mul (by norm_num) (by positivity)] at t
  have z : g ≤ g^3 := by
    have e : 1 ≤ g^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left e gp.le]
  linarith only [t, Real.log_le_sub_one_of_pos gp, Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<2), eq, z]

def hub_scale_stmt : Prop := ∀ {s v g L : ℝ}, 2 ≤ s → 1 ≤ v → v ≤ s → 1 ≤ g →
    g^3 = 1 + Real.log (s/v) → L = max 1 (v/g) →
    Balanced s (v^3) L (L/s) ∧ v^3/L = min (v^3) (v^2*g)

theorem hub_scale : hub_scale_stmt := by
  intro s v g L hs hv vs hg eq hL
  have sp : 0 < s := by linarith
  have vp : 0 < v := by linarith
  have gp : 0 < g := by linarith
  have lo : 1 ≤ L := by rw [hL]; exact le_max_left _ _
  have lp : 0 < L := by linarith
  have hi : L ≤ v := by
    rw [hL]
    exact max_le hv ((div_le_iff₀ gp).mpr (by nlinarith))
  have e : s * (L/s) = L := mul_div_cancel₀ _ sp.ne'
  have t : StarScale s L (L/s) :=
    ⟨hs, lo, div_pos lp sp, (div_le_one sp).mpr (hi.trans vs), e.le, Or.inr e⟩
  have r : rate (L/s) = Real.log (1+s/L) := by
    rw [rate, one_div, inv_div]
  have low := (star_value t).1
  have high : s * entropy (L/s) ≤ 3*L*Real.log (1+s/L) := by
    rw [← r]
    linarith only [mul_le_mul_of_nonneg_left (comparable_price t.pos t.unit).2 sp.le,
      congrArg (fun a => a*rate (L/s)) e]
  obtain ⟨a,b⟩ := star_log hv vs hg eq hL
  have q : v ≤ L*g := (div_le_iff₀ gp).mp (by rw [hL]; exact le_max_right _ _)
  have f : v^3 ≤ (L*g)^3 := pow_le_pow_left₀ vp.le q _
  have test : v^3 ≤ 8*L^2*(s*entropy (L/s)) := by
    linarith only [f, mul_le_mul_of_nonneg_left a (pow_nonneg lp.le 3),
      mul_le_mul_of_nonneg_left low (sq_nonneg L),
      mul_nonneg (pow_nonneg lp.le 3) (Real.log_nonneg (show 1 ≤ 1+s/L by
        exact le_add_of_nonneg_right (div_nonneg sp.le lp.le)))]
  constructor
  · refine ⟨t,test,?_⟩
    by_cases small : L < 2
    · exact Or.inl small
    have equal : L = v/g := by
      rcases le_total 1 (v/g) with yes|no
      · exact hL.trans (max_eq_right yes)
      have k := hL.trans (max_eq_left no)
      linarith
    right
    have p : (L*g)^3 = v^3 := by rw [(eq_div_iff gp.ne').mp equal]
    linarith only [p,mul_le_mul_of_nonneg_left high (sq_nonneg L),
      mul_le_mul_of_nonneg_left b (pow_nonneg lp.le 3)]
  rcases le_total v g with yes|no
  · rw [hL,max_eq_left ((div_le_one gp).mpr yes), div_one,
      min_eq_left (by linarith only [mul_le_mul_of_nonneg_left yes (sq_nonneg v)])]
  rw [hL,max_eq_right ((one_le_div gp).mpr no),
    min_eq_right (by linarith only [mul_le_mul_of_nonneg_left no (sq_nonneg v)])]
  field_simp

def value_cap_stmt : Prop := ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {P : Policy I J} {y : I → ℝ}, Cover P.prices P.width → Distribution y →
    ∀ losses : List (I → ℝ), (∀ l ∈ losses, Bounded l) →
    ∀ z, P.value y losses z ≤ losses.length

theorem value_cap : value_cap_stmt := by
  intro I J ii ni ij P y v hy losses
  induction losses with
  | nil => simp [Policy.value]
  | cons l ls ih =>
    intro bounded z
    have hl := bounded l (List.mem_cons_self ..)
    have a := policy_law v z
    have f : 0 ≤ av y l := av_pos hy.1 fun i => (hl i).1
    rw [Policy.value]
    apply le_trans _ (av_const a.2 ((l::ls).length:ℝ)).le
    apply av_mono a.1
    intro s
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [(hl s).2,f,ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx)) (P.next z l s)]

def balanced_root_stmt : Prop := ∀ {s L d T : ℝ}, 0 ≤ T → Balanced s T L d →
    2 ≤ L → Real.sqrt (starArea s d * T) ≤ 5*T/L

theorem balanced_root : balanced_root_stmt := by
  intro s L d T ht a hl
  have hi := a.paid.resolve_left (not_lt.mpr hl)
  have lp : 0 < L := by linarith
  have h : L^2 * (starArea s d * T) ≤ 25*T^2 := by
    linarith only [mul_le_mul_of_nonneg_left (star_area a.level)
      (mul_nonneg (sq_nonneg L) ht), mul_le_mul_of_nonneg_right hi ht, sq_nonneg T]
  rw [le_div_iff₀ lp, mul_comm, ← Real.sqrt_sq lp.le, ← Real.sqrt_mul (sq_nonneg _)]
  have q := Real.sqrt_le_sqrt h
  rw [show 25*T^2 = (5*T)^2 by ring, Real.sqrt_sq (by positivity)] at q
  exact q

def balanced_upper_stmt : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    {N : ℕ} {d L : ℝ}, 0 < N → Balanced (Fintype.card I) N L d →
    ∃ P : Policy (Option I) (Option I), P.prices.obs = (starPlan I d).obs ∧
    Cover P.prices P.width ∧ ∀ {y}, Distribution y → ∀ losses : List (Option I → ℝ),
    losses.length = N → (∀ l ∈ losses, Bounded l) →
    P.value y losses (fun _ => 0) ≤ 24*N/L

theorem balanced_upper : balanced_upper_stmt := by
  intro I ii di N d L hn b
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hl : 0 < L := by linarith only [b.level.level]
  rcases lt_or_ge L 2 with cheap | price
  · have p := star_priced (I := I) (star_scale b.level.count (by norm_num : (1:ℝ) ≤ 2)) le_rfl
    refine ⟨p.algorithm N hn, rfl, allocation_cover p, ?_⟩
    intro y hy losses size bounds
    have a := value_cap (P := p.algorithm N hn) (allocation_cover p) hy losses bounds (fun _ => 0)
    rw [size] at a
    apply le_trans a
    rw [le_div_iff₀ hl]
    nlinarith
  have p := star_priced (I := I) b.level price
  refine ⟨p.algorithm N hn, rfl, allocation_cover p, ?_⟩
  intro y hy losses size bounds
  have a := paid_observation_upper p hn hy losses size bounds
  have q := balanced_root hN.le b price
  rw [show 5*(N:ℝ)/L = 5*((N:ℝ)/L) by ring] at q
  rw [show 24*(N:ℝ)/L = 24*((N:ℝ)/L) by ring]
  linarith only [a,q,div_pos hN hl]

/-! ## A product construction of the hard alternatives

The first m signs for every leaf are fresh independent fair coins.
E carries the independent policy seed and any random continuation streams.
A seed fixes the same deterministic history rule on all alternatives.
-/

abbrev Bank (I E : Type) (m : ℕ) := (I → Tape m) × E

def prefixStream {I E : Type} {m : ℕ} (tail : E → Stream I)
    (w : Bank I E m) (i : I) (k : ℕ) :=
  if h : k < m then w.1 i ⟨k, h⟩ else tail w.2 i (k - m)

def bankRun {I E : Type} [Fintype I] (N : ℕ) (L d : ℝ) (q : E → ℝ)
    (f : E → ChoiceOn I) (u v : E → Stream I) :
    StarRun I (Bank I E (prefix_cap (scale 1 L) d)) where
  N := N
  L := L
  d := d
  p w := q w.2 * ∏ i, fair _ (w.1 i)
  policy w := f w.2
  coins := prefixStream u
  newTail i w k := v w.2 i (k - prefix_cap (scale 1 L) d)

def bank_law_stmt : Prop := ∀ {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {N : ℕ} {L d : ℝ} {q : E → ℝ}, 0 < N → Balanced (Fintype.card I) N L d →
    (∀ w, 0 ≤ q w) → (∑ w, q w) = 1 →
    ∀ (f : E → ChoiceOn I) (u v : E → Stream I), StarLaw (bankRun N L d q f u v)

theorem bank_law : bank_law_stmt := by
  intro I E ii di ie N L d q hn b hq mass f u v
  let D := bankRun N L d q f u v
  have h : CoinLaw D.p (fun _ => D.limit) D.prefixes := by
    have eq : D.prefixes = (fun i w => w.1 i) := by
      funext i w k
      exact dif_pos k.isLt
    rw [eq]
    exact coin_product _ q mass
  refine ⟨hn,b.level,b.tested,?_,?_,h⟩
  · intro w
    exact mul_nonneg (hq w.2) (prod_nonneg fun i _ => by unfold fair; positivity)
  have t := h (fun _ _ => 1)
  simp only [prod_const_one, av_const (fair_mass _)] at t
  simpa [av, D] using t

def shifted (δ : ℝ) (b : Bool) := (1/2:ℝ) * tilt δ b

def law_shift_stmt : Prop := ∀ (n : ℕ) (x : Tape n) (δ : ℝ),
    fair n x * likelihood δ x = ∏ k, shifted δ (x k)

theorem law_shift : law_shift_stmt := by
  intro n x δ
  simp [shifted,prod_mul_distrib,fair,likelihood]

def shifted_probability_stmt : Prop := ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1/2 →
    (∀ b, 0 ≤ shifted δ b) ∧ shifted δ true = 1/2-δ ∧ shifted δ false = 1/2+δ

theorem shifted_probability : shifted_probability_stmt := by
  intro δ hd hu
  refine ⟨?_, ?_, ?_⟩
  · intro b
    cases b <;> simp only [shifted,tilt] <;> norm_num <;> linarith
  · simp [shifted,tilt]; ring
  simp [shifted,tilt]; ring

def alternativeLaw {I E : Type} [Fintype I] [DecidableEq I] {m : ℕ} (q : E → ℝ)
    (δ : ℝ) (i : I) (w : Bank I E m) :=
  q w.2 * ∏ j, if j = i then ∏ k, shifted δ (w.1 j k) else fair m (w.1 j)

def bank_density_stmt : Prop := ∀ {I E : Type} [Fintype I] [DecidableEq I]
    (N : ℕ) (L d : ℝ) (q : E → ℝ) (f : E → ChoiceOn I) (u v : E → Stream I) i,
    let D := bankRun N L d q f u v
    ∀ w, D.p w * D.Y i w = alternativeLaw q (noise 1 L) i w

theorem bank_density : bank_density_stmt := by
  intro I E ii di N L d q f u v i D w
  let δ := noise 1 L
  let m := prefix_cap (scale 1 L) d
  have hp : D.prefixes i w = w.1 i := by
    funext k
    exact dif_pos k.isLt
  have eq : D.Y i w = likelihood δ (w.1 i) := by
    unfold StarRun.Y coin_density
    rw [hp]
    rfl
  have balance : (∏ j, fair m (w.1 j)) * likelihood δ (w.1 i) =
      ∏ j, if j = i then ∏ k, shifted δ (w.1 j k) else fair m (w.1 j) := by
    rw [← Fintype.prod_ite_eq' i (fun j => likelihood δ (w.1 j)), ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    split
    · exact law_shift _ _ _
    simp
  rw [eq]
  change (q w.2 * ∏ j, fair m (w.1 j)) * likelihood δ (w.1 i) = _
  rw [mul_assoc,balance]
  rfl

def bank_lower_stmt : Prop := ∀ {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {N : ℕ} {L d : ℝ} {q : E → ℝ}, 0 < N → Balanced (Fintype.card I) N L d →
    (∀ w, 0 ≤ q w) → (∑ w, q w) = 1 →
    ∀ (f : E → ChoiceOn I) (u v : E → Stream I), let D := bankRun N L d q f u v
    ((N:ℝ)/L)/16384 ≤ D.hubs/2 ∨ ∃ i,
    ((N:ℝ)/L)/16384 ≤ noise 1 L * ((N:ℝ) -
      (N:ℝ) * av (alternativeLaw q (noise 1 L) i) (D.change i))

theorem bank_lower : bank_lower_stmt := by
  intro I E ii di ie N L d q hn b hq mass f u v D
  have t := star_lower (bank_law hn b hq mass f u v)
  rw [show (N:ℝ)/L/16384 = (N:ℝ)/(16384*L) by ring]
  rcases t with high|⟨i,hi⟩
  · exact Or.inl high
  right
  refine ⟨i, ?_⟩
  have eq : av (alternativeLaw q (noise 1 L) i) (D.change i) =
      av D.p (fun w => D.Y i w * D.change i w) := by
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_assoc, bank_density N L d q f u v i w]
  rw [eq]
  exact hi

def cubeRoot (x : ℝ) := x ^ ((↑(3:ℕ):ℝ)⁻¹)

def starRate (s T : ℝ) : ℝ :=
  if s ≤ cubeRoot T then Real.sqrt (s*T)
  else min T ((cubeRoot T)^2 * cubeRoot (1+Real.log (s/cubeRoot T)))

def star_choice_stmt : Prop := ∀ {s T : ℝ}, 2 ≤ s → 1 ≤ T →
    ∃ L d, Balanced s T L d ∧ T/L = starRate s T

theorem star_choice : star_choice_stmt := by
  intro s T hs ht
  have cv : cubeRoot T ^ 3 = T := Real.rpow_inv_natCast_pow
    (zero_le_one.trans ht) (by norm_num)
  unfold starRate
  split
  next h =>
    have le : s^3 ≤ T := (pow_le_pow_left₀ (by linarith) h 3).trans_eq cv
    exact ⟨_, _, bandit_scale hs le⟩
  next h =>
    have hv : 1 ≤ cubeRoot T := Real.one_le_rpow ht (by positivity)
    have q : 1 ≤ 1 + Real.log (s / cubeRoot T) :=
      le_add_of_nonneg_right (Real.log_nonneg ((one_le_div (by linarith)).mpr (not_le.mp h).le))
    let g := cubeRoot (1 + Real.log (s/cubeRoot T))
    have hg : 1 ≤ g := Real.one_le_rpow q (by positivity)
    have cg : g^3 = 1 + Real.log (s/cubeRoot T) :=
      Real.rpow_inv_natCast_pow (zero_le_one.trans q) (by norm_num)
    have z := hub_scale hs hv (not_le.mp h).le hg cg rfl
    rw [cv] at z
    exact ⟨_,_,z⟩

/-- Matched scales on a star, including the linear cap. The upper law is
    the recursive expected regret for each oblivious list. The lower law
    is a comparison against fixed actions, expressed with independent
    prefixes followed by arbitrary continuation tables. To realize the
    oblivious alternatives take independent fair and biased continuations
    and use the same independent policy seed in every environment. -/
def sharp_star_stmt : Prop := ∀ {I : Type} [Fintype I] [DecidableEq I]
    {N : ℕ}, 2 ≤ Fintype.card I → 0 < N →
    ∃ (P : Policy (Option I) (Option I)) (L d : ℝ),
    P.prices.obs = (starPlan I d).obs ∧ Cover P.prices P.width ∧
    Balanced (Fintype.card I) N L d ∧
    (∀ {y}, Distribution y → ∀ losses : List (Option I → ℝ),
      losses.length = N → (∀ l ∈ losses, Bounded l) →
      P.value y losses (fun _ => 0) ≤ 24*starRate (Fintype.card I) N) ∧
    (∀ {E : Type} [Fintype E] {q : E → ℝ}, (∀ w, 0 ≤ q w) → (∑ w, q w) = 1 →
      ∀ (f : E → ChoiceOn I) (u v : E → Stream I), let D := bankRun N L d q f u v
      starRate (Fintype.card I) N / 16384 ≤ D.hubs/2 ∨ ∃ i,
      starRate (Fintype.card I) N / 16384 ≤ noise 1 L * ((N:ℝ) -
        (N:ℝ) * av (alternativeLaw q (noise 1 L) i) (D.change i)))

theorem sharp_star : sharp_star_stmt := by
  intro I ii di N card hn
  have hs : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast card
  have ht : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne'
  obtain ⟨L,d,balanced,rate_eq⟩ := star_choice hs ht
  obtain ⟨P,obs,ok,upper⟩ := balanced_upper (I := I) hn balanced
  refine ⟨P,L,d,obs,ok,balanced,?_,?_⟩
  · intro y hy losses size bounds
    rw [← rate_eq, ← mul_div_assoc]
    exact upper hy losses size bounds
  intro E ie q pos sum1 f u v D
  rw [← rate_eq]
  exact bank_lower hn balanced pos sum1 f u v

end

end SideObservation

-- Public statement comparisons and dependency reports.
example : SideObservation.av_mono_stmt := SideObservation.av_mono
#print axioms SideObservation.av_mono
example : SideObservation.av_pos_stmt := SideObservation.av_pos
#print axioms SideObservation.av_pos
example : SideObservation.av_add_stmt := SideObservation.av_add
#print axioms SideObservation.av_add
example : SideObservation.av_sub_stmt := SideObservation.av_sub
#print axioms SideObservation.av_sub
example : SideObservation.av_scale_stmt := SideObservation.av_scale
#print axioms SideObservation.av_scale
example : SideObservation.av_const_stmt := SideObservation.av_const
#print axioms SideObservation.av_const
example : SideObservation.av_sum_stmt := SideObservation.av_sum
#print axioms SideObservation.av_sum
example : SideObservation.av_sq_stmt := SideObservation.av_sq
#print axioms SideObservation.av_sq
example : SideObservation.young_event_stmt := SideObservation.young_event
#print axioms SideObservation.young_event
example : SideObservation.row_price_stmt := SideObservation.row_price
#print axioms SideObservation.row_price
example : SideObservation.bill_stmt := SideObservation.bill
#print axioms SideObservation.bill
example : SideObservation.sum_price_stmt := SideObservation.sum_price
#print axioms SideObservation.sum_price
example : SideObservation.clip_cost_stmt := SideObservation.clip_cost
#print axioms SideObservation.clip_cost
example : SideObservation.above_clip_stmt := SideObservation.above_clip
#print axioms SideObservation.above_clip
example : SideObservation.excess_clip_stmt := SideObservation.excess_clip
#print axioms SideObservation.excess_clip
example : SideObservation.play_price_stmt := SideObservation.play_price
#print axioms SideObservation.play_price
example : SideObservation.couple_stmt := SideObservation.couple
#print axioms SideObservation.couple
example : SideObservation.target_bill_stmt := SideObservation.target_bill
#print axioms SideObservation.target_bill
example : SideObservation.budget_finish_stmt := SideObservation.budget_finish
#print axioms SideObservation.budget_finish
example : SideObservation.likelihood_budget_stmt := SideObservation.likelihood_budget
#print axioms SideObservation.likelihood_budget
example : SideObservation.difficult_action_stmt := SideObservation.difficult_action
#print axioms SideObservation.difficult_action
example : SideObservation.aggregate_stmt := SideObservation.aggregate
#print axioms SideObservation.aggregate
example : SideObservation.marking_stmt := SideObservation.marking
#print axioms SideObservation.marking
example : SideObservation.exp_chord_stmt := SideObservation.exp_chord
#print axioms SideObservation.exp_chord
example : SideObservation.exp_small_stmt := SideObservation.exp_small
#print axioms SideObservation.exp_small
example : SideObservation.clipped_mgf_stmt := SideObservation.clipped_mgf
#print axioms SideObservation.clipped_mgf
example : SideObservation.row_mgf_stmt := SideObservation.row_mgf
#print axioms SideObservation.row_mgf
example : SideObservation.mgf_tail_stmt := SideObservation.mgf_tail
#print axioms SideObservation.mgf_tail
example : SideObservation.arbitrary_sensors_stmt := SideObservation.arbitrary_sensors
#print axioms SideObservation.arbitrary_sensors
example : SideObservation.minimax_transfer_stmt := SideObservation.minimax_transfer
#print axioms SideObservation.minimax_transfer
example : SideObservation.fair_product_stmt := SideObservation.fair_product
#print axioms SideObservation.fair_product
example : SideObservation.fair_mass_stmt := SideObservation.fair_mass
#print axioms SideObservation.fair_mass
example : SideObservation.fair_mean_stmt := SideObservation.fair_mean
#print axioms SideObservation.fair_mean
example : SideObservation.fair_second_stmt := SideObservation.fair_second
#print axioms SideObservation.fair_second
example : SideObservation.fair_positive_stmt := SideObservation.fair_positive
#print axioms SideObservation.fair_positive
example : SideObservation.coin_product_stmt := SideObservation.coin_product
#print axioms SideObservation.coin_product
example : SideObservation.coin_marginal_stmt := SideObservation.coin_marginal
#print axioms SideObservation.coin_marginal
example : SideObservation.coin_factors_stmt := SideObservation.coin_factors
#print axioms SideObservation.coin_factors
example : SideObservation.independent_centered_stmt := SideObservation.independent_centered
#print axioms SideObservation.independent_centered
example : SideObservation.coin_mean_stmt := SideObservation.coin_mean
#print axioms SideObservation.coin_mean
example : SideObservation.coin_variance_stmt := SideObservation.coin_variance
#print axioms SideObservation.coin_variance
example : SideObservation.price_pos_stmt := SideObservation.price_pos
#print axioms SideObservation.price_pos
example : SideObservation.price_bounds_stmt := SideObservation.price_bounds
#print axioms SideObservation.price_bounds
example : SideObservation.price_half_stmt := SideObservation.price_half
#print axioms SideObservation.price_half
example : SideObservation.entropy_decomposition_stmt := SideObservation.entropy_decomposition
#print axioms SideObservation.entropy_decomposition
example : SideObservation.comparable_price_stmt := SideObservation.comparable_price
#print axioms SideObservation.comparable_price
example : SideObservation.cap_interval_stmt := SideObservation.cap_interval
#print axioms SideObservation.cap_interval
example : SideObservation.half_growth_stmt := SideObservation.half_growth
#print axioms SideObservation.half_growth
example : SideObservation.prefix_moments_stmt := SideObservation.prefix_moments
#print axioms SideObservation.prefix_moments
example : SideObservation.calibration_stmt := SideObservation.calibration
#print axioms SideObservation.calibration
example : SideObservation.level_sum_stmt := SideObservation.level_sum
#print axioms SideObservation.level_sum
example : SideObservation.level_meet_stmt := SideObservation.level_meet
#print axioms SideObservation.level_meet
example : SideObservation.layer_budget_stmt := SideObservation.layer_budget
#print axioms SideObservation.layer_budget
example : SideObservation.layer_overlap_stmt := SideObservation.layer_overlap
#print axioms SideObservation.layer_overlap
example : SideObservation.layer_feasible_stmt := SideObservation.layer_feasible
#print axioms SideObservation.layer_feasible
example : SideObservation.layer_identity_stmt := SideObservation.layer_identity
#print axioms SideObservation.layer_identity
example : SideObservation.layer_hit_stmt := SideObservation.layer_hit
#print axioms SideObservation.layer_hit
example : SideObservation.scale_fit_stmt := SideObservation.scale_fit
#print axioms SideObservation.scale_fit
example : SideObservation.sampled_valid_stmt := SideObservation.sampled_valid
#print axioms SideObservation.sampled_valid
example : SideObservation.paid_observation_lower_stmt := SideObservation.paid_observation_lower
#print axioms SideObservation.paid_observation_lower
example : SideObservation.entropy_continuous_stmt := SideObservation.entropy_continuous
#print axioms SideObservation.entropy_continuous
example : SideObservation.entropy_deriv_stmt := SideObservation.entropy_deriv
#print axioms SideObservation.entropy_deriv
example : SideObservation.reg_continuous_stmt := SideObservation.reg_continuous
#print axioms SideObservation.reg_continuous
example : SideObservation.reg_deriv_stmt := SideObservation.reg_deriv
#print axioms SideObservation.reg_deriv
example : SideObservation.log_increment_stmt := SideObservation.log_increment
#print axioms SideObservation.log_increment
example : SideObservation.grad_gap_stmt := SideObservation.grad_gap
#print axioms SideObservation.grad_gap
example : SideObservation.divergence_cont_stmt := SideObservation.divergence_cont
#print axioms SideObservation.divergence_cont
example : SideObservation.divergence_deriv_stmt := SideObservation.divergence_deriv
#print axioms SideObservation.divergence_deriv
example : SideObservation.bend_deriv_stmt := SideObservation.bend_deriv
#print axioms SideObservation.bend_deriv
example : SideObservation.decreased_stmt := SideObservation.decreased
#print axioms SideObservation.decreased
example : SideObservation.divergence_pos_stmt := SideObservation.divergence_pos
#print axioms SideObservation.divergence_pos
example : SideObservation.one_step_stmt := SideObservation.one_step
#print axioms SideObservation.one_step
example : SideObservation.entropy_nonneg_stmt := SideObservation.entropy_nonneg
#print axioms SideObservation.entropy_nonneg
example : SideObservation.reg_floor_stmt := SideObservation.reg_floor
#print axioms SideObservation.reg_floor
example : SideObservation.inverse_pos_stmt := SideObservation.inverse_pos
#print axioms SideObservation.inverse_pos
example : SideObservation.inverse_bound_stmt := SideObservation.inverse_bound
#print axioms SideObservation.inverse_bound
example : SideObservation.inverse_grad_stmt := SideObservation.inverse_grad
#print axioms SideObservation.inverse_grad
example : SideObservation.inverse_one_stmt := SideObservation.inverse_one
#print axioms SideObservation.inverse_one
example : SideObservation.normalization_stmt := SideObservation.normalization
#print axioms SideObservation.normalization
example : SideObservation.leader_exists_stmt := SideObservation.leader_exists
#print axioms SideObservation.leader_exists
example : SideObservation.objective_diff_stmt := SideObservation.objective_diff
#print axioms SideObservation.objective_diff
example : SideObservation.leader_minimizes_stmt := SideObservation.leader_minimizes
#print axioms SideObservation.leader_minimizes
example : SideObservation.objective_update_stmt := SideObservation.objective_update
#print axioms SideObservation.objective_update
example : SideObservation.leader_step_stmt := SideObservation.leader_step
#print axioms SideObservation.leader_step
example : SideObservation.oscillation_stmt := SideObservation.oscillation
#print axioms SideObservation.oscillation
example : SideObservation.pathwise_stmt := SideObservation.pathwise
#print axioms SideObservation.pathwise
example : SideObservation.play_law_stmt := SideObservation.play_law
#print axioms SideObservation.play_law
example : SideObservation.observation_lower_stmt := SideObservation.observation_lower
#print axioms SideObservation.observation_lower
example : SideObservation.observed_stmt := SideObservation.observed
#print axioms SideObservation.observed
example : SideObservation.group_price_stmt := SideObservation.group_price
#print axioms SideObservation.group_price
example : SideObservation.price_coordinate_stmt := SideObservation.price_coordinate
#print axioms SideObservation.price_coordinate
example : SideObservation.observation_price_stmt := SideObservation.observation_price
#print axioms SideObservation.observation_price
example : SideObservation.unbiased_stmt := SideObservation.unbiased
#print axioms SideObservation.unbiased
example : SideObservation.estimate_square_stmt := SideObservation.estimate_square
#print axioms SideObservation.estimate_square
example : SideObservation.estimate_movement_stmt := SideObservation.estimate_movement
#print axioms SideObservation.estimate_movement
example : SideObservation.estimate_gap_stmt := SideObservation.estimate_gap
#print axioms SideObservation.estimate_gap
example : SideObservation.force_cost_stmt := SideObservation.force_cost
#print axioms SideObservation.force_cost
example : SideObservation.policy_rule_stmt := SideObservation.policy_rule
#print axioms SideObservation.policy_rule
example : SideObservation.policy_base_stmt := SideObservation.policy_base
#print axioms SideObservation.policy_base
example : SideObservation.policy_law_stmt := SideObservation.policy_law
#print axioms SideObservation.policy_law
example : SideObservation.partial_feedback_stmt := SideObservation.partial_feedback
#print axioms SideObservation.partial_feedback
example : SideObservation.potential_step_stmt := SideObservation.potential_step
#print axioms SideObservation.potential_step
example : SideObservation.expected_step_stmt := SideObservation.expected_step
#print axioms SideObservation.expected_step
example : SideObservation.expected_path_stmt := SideObservation.expected_path
#print axioms SideObservation.expected_path
example : SideObservation.priced_upper_stmt := SideObservation.priced_upper
#print axioms SideObservation.priced_upper
example : SideObservation.exploration_stmt := SideObservation.exploration
#print axioms SideObservation.exploration
example : SideObservation.allocation_cover_stmt := SideObservation.allocation_cover
#print axioms SideObservation.allocation_cover
example : SideObservation.tuned_stmt := SideObservation.tuned
#print axioms SideObservation.tuned
example : SideObservation.paid_observation_upper_stmt := SideObservation.paid_observation_upper
#print axioms SideObservation.paid_observation_upper
example : SideObservation.star_scale_stmt := SideObservation.star_scale
#print axioms SideObservation.star_scale
example : SideObservation.star_mass_stmt := SideObservation.star_mass
#print axioms SideObservation.star_mass
example : SideObservation.star_value_stmt := SideObservation.star_value
#print axioms SideObservation.star_value
example : SideObservation.star_budget_stmt := SideObservation.star_budget
#print axioms SideObservation.star_budget
example : SideObservation.star_pay_stmt := SideObservation.star_pay
#print axioms SideObservation.star_pay
example : SideObservation.star_priced_stmt := SideObservation.star_priced
#print axioms SideObservation.star_priced
example : SideObservation.star_area_stmt := SideObservation.star_area
#print axioms SideObservation.star_area
example : SideObservation.star_root_stmt := SideObservation.star_root
#print axioms SideObservation.star_root
example : SideObservation.star_upper_stmt := SideObservation.star_upper
#print axioms SideObservation.star_upper
example : SideObservation.time_budget_stmt := SideObservation.time_budget
#print axioms SideObservation.time_budget
example : SideObservation.step_counts_stmt := SideObservation.step_counts
#print axioms SideObservation.step_counts
example : SideObservation.history_prefix_stmt := SideObservation.history_prefix
#print axioms SideObservation.history_prefix
example : SideObservation.action_bound_stmt := SideObservation.action_bound
#print axioms SideObservation.action_bound
example : SideObservation.star_exposures_stmt := SideObservation.star_exposures
#print axioms SideObservation.star_exposures
example : SideObservation.star_agreement_stmt := SideObservation.star_agreement
#print axioms SideObservation.star_agreement
example : SideObservation.star_fractions_stmt := SideObservation.star_fractions
#print axioms SideObservation.star_fractions
example : SideObservation.star_read_budget_stmt := SideObservation.star_read_budget
#print axioms SideObservation.star_read_budget
example : SideObservation.star_feasible_stmt := SideObservation.star_feasible
#print axioms SideObservation.star_feasible
example : SideObservation.single_prior_stmt := SideObservation.single_prior
#print axioms SideObservation.single_prior
example : SideObservation.uniform_prior_stmt := SideObservation.uniform_prior
#print axioms SideObservation.uniform_prior
example : SideObservation.star_moments_stmt := SideObservation.star_moments
#print axioms SideObservation.star_moments
example : SideObservation.star_join_stmt := SideObservation.star_join
#print axioms SideObservation.star_join
example : SideObservation.star_loss_budget_stmt := SideObservation.star_loss_budget
#print axioms SideObservation.star_loss_budget
example : SideObservation.star_lower_stmt := SideObservation.star_lower
#print axioms SideObservation.star_lower
example : SideObservation.bandit_scale_stmt := SideObservation.bandit_scale
#print axioms SideObservation.bandit_scale
example : SideObservation.star_log_stmt := SideObservation.star_log
#print axioms SideObservation.star_log
example : SideObservation.hub_scale_stmt := SideObservation.hub_scale
#print axioms SideObservation.hub_scale
example : SideObservation.value_cap_stmt := SideObservation.value_cap
#print axioms SideObservation.value_cap
example : SideObservation.balanced_root_stmt := SideObservation.balanced_root
#print axioms SideObservation.balanced_root
example : SideObservation.balanced_upper_stmt := SideObservation.balanced_upper
#print axioms SideObservation.balanced_upper
example : SideObservation.bank_law_stmt := SideObservation.bank_law
#print axioms SideObservation.bank_law
example : SideObservation.law_shift_stmt := SideObservation.law_shift
#print axioms SideObservation.law_shift
example : SideObservation.shifted_probability_stmt := SideObservation.shifted_probability
#print axioms SideObservation.shifted_probability
example : SideObservation.bank_density_stmt := SideObservation.bank_density
#print axioms SideObservation.bank_density
example : SideObservation.bank_lower_stmt := SideObservation.bank_lower
#print axioms SideObservation.bank_lower
example : SideObservation.star_choice_stmt := SideObservation.star_choice
#print axioms SideObservation.star_choice
example : SideObservation.sharp_star_stmt := SideObservation.sharp_star
#print axioms SideObservation.sharp_star

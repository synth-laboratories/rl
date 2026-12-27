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
# The action exponent for locally observable partial monitoring

Finite signals, expected loss against arbitrary deterministic strings and
strategies that branch only on the observed symbol. The learner below uses
a quadratic comparison and a direct log-score tilt. This allows a finite
mixture proof of the upper bound without assuming a minimax oracle.
-/
open Finset Filter Topology

namespace Monitoring
noncomputable section

/-! ## Finite probability calculus -/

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


structure Law (Y : Type) [Fintype Y] where
  wt : Y → ℝ
  pos : ∀ y, 0 ≤ wt y
  mass : ∑ y, wt y = 1

def size (Y : Type) [Fintype Y] : ℝ := Fintype.card Y

def size_pos_stmt : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y], 0 < size Y

theorem size_pos : size_pos_stmt := by
  intro Y f n
  unfold size
  exact_mod_cast Fintype.card_pos

def equip (Y : Type) [Fintype Y] [Nonempty Y] : Law Y where
  wt := fun _ => (size Y)⁻¹
  pos := fun _ => (inv_pos.mpr (size_pos Y)).le
  mass := by
    have h := (size_pos Y).ne'
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ h

def push {Y S : Type} [Fintype Y] [DecidableEq S] (f : Y → S) (v : Y → ℝ) (s : S) : ℝ :=
  ∑ y, if f y = s then v y else 0

def push_av_stmt : Prop := ∀ {Y S : Type} [Fintype Y] [Fintype S] [DecidableEq S]
    (f : Y → S) (v : Y → ℝ) (g : S → ℝ),
    av (push f v) g = av v (fun y => g (f y))

theorem push_av : push_av_stmt := by
  intro Y S fy fs ds f v g
  simp only [av, push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def pushLaw {Y S : Type} [Fintype Y] [Fintype S] [DecidableEq S]
    (f : Y → S) (v : Law Y) : Law S where
  wt := push f v.wt
  pos := fun _ => sum_nonneg fun i _ => ite_nonneg (v.pos i) le_rfl
  mass := by
    simp only [push]
    rw [sum_comm]
    simpa using v.mass

structure Game (A Y S : Type) where
  x : A → Y → ℝ
  F : A → Y → S
  lo : ∀ a y, 0 ≤ x a y
  hi : ∀ a y, x a y ≤ 1

def Game.cost {A Y S : Type} [Fintype Y] (G : Game A Y S) (v : Y → ℝ) (a : A) :=
  av v (G.x a)

/-- A difference measurable additively through the two named observations. -/
def Game.sees {A Y S : Type} (G : Game A Y S) (a b : A) : Prop :=
  ∃ l r : S → ℝ, ∀ y, G.x a y - G.x b y = l (G.F a y) - r (G.F b y)

/-- A pair exposed by a strictly positive outcome vector with no third minimizer. -/
def Game.exposed {A Y S : Type} [Fintype Y] (G : Game A Y S) (a b : A) : Prop :=
  a ≠ b ∧ ∃ v : Y → ℝ, (∀ y, 0 < v y) ∧ G.cost v a = G.cost v b ∧
    ∀ c, c ≠ a → c ≠ b → G.cost v a < G.cost v c

structure Local {A Y S : Type} [Fintype Y] (G : Game A Y S) : Prop where
  strict : ∀ a, ∃ v : Y → ℝ, (∀ y, 0 < v y) ∧ ∀ c, c ≠ a → G.cost v a < G.cost v c
  observe : ∀ a b, G.exposed a b → G.sees a b

/-! ## Compressing signal potentials

Remove empty intervals between the values of the two symbol functions.
Subtracting the running maximum of t minus the accumulated interval
lengths does this without choosing a spanning forest.
-/

def part (a b t : ℝ) := min |a-b| (max 0 (t - min a b))

def part_mono_stmt : Prop := ∀ a b : ℝ, Monotone (part a b)

theorem part_mono : part_mono_stmt := by
  intro a b s t h
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

def part_inside_stmt : Prop := ∀ a b t : ℝ, min a b ≤ t → t ≤ max a b →
    part a b t = t - min a b

theorem part_inside : part_inside_stmt := by
  intro a b t h k
  unfold part
  rw [max_eq_right (sub_nonneg.mpr h), min_eq_right]
  rcases le_total a b with l|l
  · rw [min_eq_left l, abs_of_nonpos (sub_nonpos.mpr l)]
    rw [max_eq_right l] at k
    linarith
  · rw [min_eq_right l, abs_of_nonneg (sub_nonneg.mpr l)]
    rw [max_eq_left l] at k
    linarith

def compress_stmt : Prop := ∀ {Y Z : Type} [Fintype Y] [Fintype Z]
    (L R : Y → Z) (q : Z → ℝ), ∃ f : Z → ℝ,
      (∀ z, |f z| ≤ ∑ y, |q (L y) - q (R y)|) ∧
      ∀ y, f (L y) - f (R y) = q (L y) - q (R y)

theorem compress : compress_stmt := by
  intro Y Z fy fz L R q
  classical
  let H (u : Z) := q u - ∑ y, part (q (L y)) (q (R y)) (q u)
  have best : ∀ z, ∃ t, q t ≤ q z ∧ ∀ s, q s ≤ q z → H s ≤ H t := by
    intro z
    let U := univ.filter fun s => q s ≤ q z
    have h : z ∈ U := by simp [U]
    obtain ⟨t, ht, hm⟩ := exists_max_image U H ⟨z, h⟩
    exact ⟨t, (mem_filter.mp ht).2, fun s hs => hm s (mem_filter.mpr ⟨mem_univ s, hs⟩)⟩
  choose t ht hm using best
  refine ⟨fun z => q z - H (t z), ?_, ?_⟩
  · intro z
    have h : 0 ≤ ∑ y, part (q (L y)) (q (R y)) (q (t z)) :=
      sum_nonneg fun i _ => le_min (abs_nonneg _) (le_max_left _ _)
    have b : H (t z) ≤ q z := (sub_le_self _ h).trans (ht z)
    rw [abs_of_nonneg (sub_nonneg.mpr b)]
    have l := hm z z le_rfl
    calc
      _ ≤ q z - H z := sub_le_sub_left l _
      _ = ∑ y, part (q (L y)) (q (R y)) (q z) := sub_sub_cancel _ _
      _ ≤ _ := sum_le_sum fun y _ => min_le_left _ _
  intro y
  have eql : ∀ a b : Z, min (q (L y)) (q (R y)) = q a →
      max (q (L y)) (q (R y)) = q b → H (t a) = H (t b) := by
    intro a b ha hb
    have h : q a ≤ q b := ha ▸ hb ▸ min_le_max
    refine le_antisymm (hm b _ ((ht a).trans h)) ?_
    by_cases hta : q (t b) ≤ q a
    · exact hm a _ hta
    refine le_trans ?_ (hm a a le_rfl)
    have qa := not_le.mp hta
    have hs : q (t b) - q a ≤
        (∑ j, part (q (L j)) (q (R j)) (q (t b))) -
        ∑ j, part (q (L j)) (q (R j)) (q a) := by
      rw [← sum_sub_distrib]
      have hi := part_inside (q (L y)) (q (R y)) (q (t b)) (ha.le.trans qa.le)
        ((ht b).trans hb.ge)
      have hj := part_inside (q (L y)) (q (R y)) (q a) ha.le (h.trans hb.ge)
      calc
        _ = part (q (L y)) (q (R y)) (q (t b)) - part (q (L y)) (q (R y)) (q a) := by
          rw [hi, hj]; ring
        _ ≤ _ := single_le_sum (f := fun j => part (q (L j)) (q (R j)) (q (t b)) -
          part (q (L j)) (q (R j)) (q a))
          (fun j _ => sub_nonneg.mpr (part_mono _ _ qa.le)) (mem_univ y)
    unfold H
    linarith
  have m : H (t (L y)) = H (t (R y)) := by
    rcases le_total (q (L y)) (q (R y)) with l|l
    · exact eql _ _ (min_eq_left l) (max_eq_right l)
    · exact (eql _ _ (min_eq_right l) (max_eq_left l)).symm
  dsimp only
  rw [m]
  ring

def variation {S : Type} [Fintype S] (w v : S → ℝ) := ∑ s, |w s - v s|

def variation_nonneg_stmt : Prop := ∀ {S : Type} [Fintype S] (w v : S → ℝ),
    0 ≤ variation w v

theorem variation_nonneg : variation_nonneg_stmt := by
  intro S fs w v
  exact sum_nonneg fun s _ => abs_nonneg _

def variation_le_stmt : Prop := ∀ {S : Type} [Fintype S] (w v : Law S),
    variation w.wt v.wt ≤ 2

theorem variation_le : variation_le_stmt := by
  intro S fs w v
  calc
    _ ≤ ∑ s, (w.wt s + v.wt s) := by
      refine sum_le_sum fun s _ => ?_
      have := w.pos s
      have := v.pos s
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by rw [sum_add_distrib, w.mass, v.mass]; norm_num

def variation_av_stmt : Prop := ∀ {S : Type} [Fintype S]
    (w v f : S → ℝ) {B : ℝ}, (∀ s, |f s| ≤ B) →
    |av w f - av v f| ≤ B * variation w v

theorem variation_av : variation_av_stmt := by
  intro S fs w v f B h
  unfold av variation
  rw [← sum_sub_distrib, mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun s _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h s) (abs_nonneg _)

def Game.diff {A Y S : Type} [Fintype Y] (G : Game A Y S) (v : Y → ℝ) (a b : A) :=
  G.cost v b - G.cost v a

def Game.dist {A Y S : Type} [Fintype Y] [Fintype S] [DecidableEq S]
    (G : Game A Y S) (w v : Y → ℝ) (a : A) :=
  variation (push (G.F a) w) (push (G.F a) v)

def edge_bound_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] [Fintype S] [DecidableEq S]
    {G : Game A Y S} {a b : A}, G.sees a b → ∀ w v : Y → ℝ,
    |G.diff w a b - G.diff v a b| ≤ variation (G.x a) (G.x b) *
      (G.dist w v a + G.dist w v b)

theorem edge_bound : edge_bound_stmt := by
  intro A Y S fy fs ds G a b hab w v
  obtain ⟨l,r,hr⟩ := hab
  let L : Y → S ⊕ S := fun y => Sum.inl (G.F a y)
  let R : Y → S ⊕ S := fun y => Sum.inr (G.F b y)
  obtain ⟨f,hf,he⟩ := compress L R (Sum.elim l r)
  change ∀ z, |f z| ≤ ∑ y, |l (G.F a y) - r (G.F b y)| at hf
  simp_rw [← hr] at hf
  let g := fun s : S => f (Sum.inl s)
  let h := fun s : S => f (Sum.inr s)
  have rep : ∀ u, G.diff u a b =
      av (push (G.F b) u) h - av (push (G.F a) u) g := by
    intro u
    rw [push_av, push_av, Game.diff, Game.cost, Game.cost, ← av_sub, ← av_sub]
    refine congrArg (av u) (funext fun y => ?_)
    have e : g (G.F a y) - h (G.F b y) = G.x a y - G.x b y :=
      (he y).trans (hr y).symm
    linarith
  rw [rep, rep, sub_sub_sub_comm, mul_add, add_comm (_ * _) (_ * _)]
  refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
  · exact variation_av _ _ h (fun s => hf _)
  · exact variation_av _ _ g (fun s => hf _)

/-! ## Exposing an improving comparison -/

def ray {Y : Type} (v u : Y → ℝ) (t : ℝ) : Y → ℝ := fun y => v y + t * u y

def diff_ray_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] (G : Game A Y S)
    (w u : Y → ℝ) (a b : A) (t : ℝ),
    G.diff (ray w u t) a b = G.diff w a b + t * G.diff u a b

theorem diff_ray : diff_ray_stmt := by
  intro A Y S fy G w u a b t
  simp only [Game.diff, Game.cost, av, ray, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

def preserve_stmt : Prop := ∀ {A : Type} [Fintype A] (p d : A → ℝ),
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 < p i → 0 < p i + t * d i

theorem preserve : preserve_stmt := by
  intro A fa p d
  classical
  let U := univ.filter fun i => 0 < p i ∧ d i < 0
  by_cases n : U.Nonempty
  · obtain ⟨b,hb,hmin⟩ := exists_min_image U (fun i => p i / (-d i)) n
    obtain ⟨hp,hd⟩ := (mem_filter.mp hb).2
    have ht : 0 < p b / (-d b) := div_pos hp (neg_pos.mpr hd)
    refine ⟨p b / (-d b) / 2, by positivity, ?_⟩
    intro i hi
    rcases lt_or_ge (d i) 0 with h|h
    · have le := hmin i (mem_filter.mpr ⟨mem_univ _, hi, h⟩)
      have l := (lt_div_iff₀ (neg_pos.mpr h)).mp ((half_lt_self ht).trans_le le)
      linarith
    · exact add_pos_of_pos_of_nonneg hi (mul_nonneg (by positivity) h)
  refine ⟨1, by norm_num, fun i hi => ?_⟩
  have hd : 0 ≤ d i := le_of_not_gt fun h => n ⟨i, mem_filter.mpr ⟨mem_univ _, hi, h⟩⟩
  linarith

def boundary_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Fintype Y]
    (G : Game A Y S) (a : A) (w u : Y → ℝ), (∀ y, 0 < w y) →
    (∀ c, c ≠ a → 0 < G.diff w a c) → (∀ y, 0 ≤ u y) →
    (∃ i, G.diff u a i < 0) → ∃ v : Y → ℝ, (∀ y, 0 < v y) ∧
      (∀ c, 0 ≤ G.diff v a c) ∧ (∃ c, c ≠ a ∧ G.diff v a c = 0) ∧
      ∀ c, c ≠ a → G.diff v a c = 0 → G.diff u a c < 0

theorem boundary : boundary_stmt := by
  intro A Y S fa fy G a w u hw h hu hi
  classical
  let U := univ.filter fun c => G.diff u a c < 0
  have hn : U.Nonempty := by
    obtain ⟨i,hi⟩ := hi
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image U (fun i => G.diff w a i / (-G.diff u a i)) hn
  have hd := (mem_filter.mp hb).2
  have hba : b ≠ a := by rintro rfl; simp [Game.diff] at hd
  let t := G.diff w a b / (-G.diff u a b)
  have ht : 0 < t := div_pos (h b hba) (neg_pos.mpr hd)
  refine ⟨ray w u t, fun y => add_pos_of_pos_of_nonneg (hw y) (mul_nonneg ht.le (hu y)),
    ?_, ⟨b,hba,?_⟩, ?_⟩
  · intro c
    rw [diff_ray]
    by_cases hca : c = a
    · simp [hca, Game.diff]
    rcases lt_or_ge (G.diff u a c) 0 with hk|hk
    · have l : t ≤ G.diff w a c / (-G.diff u a c) :=
        hmin c (mem_filter.mpr ⟨mem_univ _,hk⟩)
      linarith [(le_div_iff₀ (neg_pos.mpr hk)).mp l]
    · exact add_nonneg (h c hca).le (mul_nonneg ht.le hk)
  · rw [diff_ray]
    have l : t * (-G.diff u a b) = G.diff w a b := div_mul_cancel₀ _ (neg_pos.mpr hd).ne'
    linarith
  · intro c hca he
    rw [diff_ray] at he
    exact lt_of_not_ge fun hn => (add_pos_of_pos_of_nonneg (h c hca)
      (mul_nonneg ht.le hn)).ne' he

def visible_descent_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Fintype Y]
    {G : Game A Y S}, Local G → ∀ a (u : Y → ℝ), (∀ y, 0 ≤ u y) →
    (∃ i, G.diff u a i < 0) → ∃ b, G.sees a b ∧ G.diff u a b < 0

theorem visible_descent : visible_descent_stmt := by
  intro A Y S fa fy G loc a u hu hi
  classical
  obtain ⟨w, hw, ha⟩ := loc.strict a
  obtain ⟨v,hv,hmin,hn,hd⟩ := boundary G a w u hw
    (fun c h => sub_pos.mpr (ha c h)) hu hi
  let U := univ.filter fun c => c ≠ a ∧ G.diff v a c = 0
  have n : U.Nonempty := by
    obtain ⟨c,hc⟩ := hn
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  obtain ⟨b,hb,hfirst⟩ := exists_min_image U (G.diff w a) n
  obtain ⟨hba,he⟩ := (mem_filter.mp hb).2
  obtain ⟨z,hz,hb'⟩ := loc.strict b
  let t := G.diff w a b / (-G.diff z a b)
  have hw' : 0 < G.diff w a b := sub_pos.mpr (ha b hba)
  have hz' : 0 < -G.diff z a b := neg_pos.mpr (sub_neg.mpr (hb' a hba.symm))
  have ht : 0 < t := div_pos hw' hz'
  let q := ray w z t
  have eq : G.diff q a b = 0 := by
    unfold q
    rw [diff_ray]
    have l : t * (-G.diff z a b) = G.diff w a b := div_mul_cancel₀ _ hz'.ne'
    linarith
  obtain ⟨s,hs,hkeep⟩ := preserve (G.diff v a) (G.diff q a)
  refine ⟨b,loc.observe a b ⟨hba.symm, ray v q s, ?_, ?_, ?_⟩, hd b hba he⟩
  · intro y
    exact add_pos (hv y) (mul_pos hs (add_pos (hw y) (mul_pos ht (hz y))))
  · apply Eq.symm
    apply sub_eq_zero.mp
    change G.diff (ray v q s) a b = 0
    rw [diff_ray, he, eq]
    ring
  · intro c hca hcb
    apply sub_pos.mp
    change 0 < G.diff (ray v q s) a c
    rw [diff_ray]
    rcases (hmin c).eq_or_lt with hc|hc
    · have hf := hfirst c (mem_filter.mpr ⟨mem_univ _,hca,hc.symm⟩)
      have l : G.diff z a b < G.diff z a c := sub_lt_sub_right (hb' c hcb) _
      have k := add_lt_add_of_le_of_lt hf (mul_lt_mul_of_pos_left l ht)
      have r : G.diff q a b < G.diff q a c := by
        unfold q
        rw [diff_ray, diff_ray]
        exact k
      rw [← hc, zero_add]
      exact mul_pos hs (eq ▸ r)
    · exact hkeep _ hc

/-! ## Accumulating squared edge changes without charging any vertex twice -/

def two_squares_stmt : Prop := ∀ {a b c d x y : ℝ},
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → x^2 ≤ a*b → y^2 ≤ c*d →
    (x+y)^2 ≤ (a+c)*(b+d)

theorem two_squares : two_squares_stmt := by
  intro a b c d x y ha hb hc hd hx hy
  have l : x^2*y^2 ≤ a*b*(c*d) := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hb)
  have h : 2*x*y ≤ a*d+c*b := by
    have ss : (2*x*y)^2 ≤ (a*d+c*b)^2 := by nlinarith [sq_nonneg (a*d-c*b)]
    by_contra! hl
    have ht := add_nonneg (mul_nonneg ha hd) (mul_nonneg hc hb)
    nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 2*x*y+(a*d+c*b) by linarith)]
  nlinarith

def charge {A : Type} [DecidableEq A] (E g d : A → ℝ) (r : ℝ) (a c : A) : ℝ :=
  if c = a then 2*(d c)^2 else
    if E c < E a ∧ g c < r then 4*(d c)^2 else 0

def budget {A : Type} [Fintype A] [DecidableEq A] (E g d : A → ℝ) (r : ℝ) (a : A) :=
  ∑ c, charge E g d r a c

def budget_pos_stmt : Prop := ∀ {A : Type} [Fintype A] [DecidableEq A] (E g d : A → ℝ)
    (r : ℝ) (a : A), 0 ≤ budget E g d r a

theorem budget_pos : budget_pos_stmt := by
  intro A fa da E g d r a
  refine sum_nonneg fun c _ => ?_
  unfold charge
  split_ifs <;> positivity

def budget_step_stmt : Prop := ∀ {A : Type} [Fintype A] [DecidableEq A]
    (E g d : A → ℝ) {r : ℝ} {a b : A}, E a < E b → g a < r →
    (d a + d b)^2 ≤ budget E g d r b - budget E g d r a

theorem budget_step : budget_step_stmt := by
  intro A fa da E g d r a b h l
  have ne : a ≠ b := ne_of_apply_ne E h.ne
  unfold budget
  rw [← sum_sub_distrib]
  calc
    _ ≤ 2*(d a)^2+2*(d b)^2 := by nlinarith [sq_nonneg (d a - d b)]
    _ = ∑ c, ((if c = a then 2*(d c)^2 else 0)+(if c = b then 2*(d c)^2 else 0)) := by
      simp [sum_add_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun c _ => ?_
      by_cases ca : c = a
      · subst c
        simp [charge, h, l, ne]
        linarith
      by_cases cb : c = b
      · subst c
        simp [charge, h.not_gt, ne.symm]
      simp only [charge, if_neg ca, if_neg cb, zero_add]
      by_cases k : E c < E a ∧ g c < r
      · rw [if_pos k, if_pos (And.intro (k.1.trans h) k.2), sub_self]
      rw [if_neg k, sub_zero]
      split <;> positivity

def budget_cap_stmt : Prop := ∀ {A : Type} [Fintype A] [DecidableEq A]
    (E g d : A → ℝ) {r z D : ℝ} {a : A}, 0 < z → (∀ c, 0 ≤ g c) → r ≤ D → g a ≤ D →
    budget E g d r a ≤ 4*(z+D)*∑ c, d c ^ 2 / (z+g c)

theorem budget_cap : budget_cap_stmt := by
  intro A fa da E g d r z D a hz hg hr ha
  have hD := (hg a).trans ha
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  have pos := add_pos_of_pos_of_nonneg hz (hg c)
  have l : g c ≤ D → 4*d c^2 ≤ 4*(z+D)*(d c^2/(z+g c)) := by
    intro h
    have he := mul_le_mul_of_nonneg_right (add_le_add_left h z)
      (div_nonneg (sq_nonneg (d c)) pos.le)
    rw [mul_div_cancel₀ _ pos.ne'] at he
    linarith
  unfold charge
  split
  · next h => subst c; nlinarith [l ha, sq_nonneg (d a)]
  · split
    · next h => exact l (h.2.le.trans hr)
    · positivity

def climb_stmt : Prop := ∀ {A : Type} [Fintype A]
    (o : A) (E g d h : A → ℝ) (r : ℝ) (stop : A → Prop),
    (∀ a, ¬ stop a → g a < r ∧ ∃ b, E a < E b ∧
      (h b - h a)^2 ≤ (E b - E a) * (d a + d b)^2) →
    ∃ f, stop f ∧ E o ≤ E f ∧ ∀ z D : ℝ, 0 < z → (∀ c, 0 ≤ g c) → r ≤ D → g f ≤ D →
      (h f - h o)^2 ≤ (E f - E o)*(4*(z+D)*∑ c, d c^2/(z+g c))

theorem climb : climb_stmt := by
  intro A fa o E g d h r stop step
  classical
  let B := budget E g d r
  let U := univ.filter fun a => E o ≤ E a ∧ (h a - h o)^2 ≤ (E a-E o)*B a
  have ho : o ∈ U := by simp [U]
  obtain ⟨f,hf,hm⟩ := exists_max_image U E ⟨o,ho⟩
  obtain ⟨he,hb⟩ := (mem_filter.mp hf).2
  refine ⟨f,?_,he,fun z D hz hg hr hf' => ?_⟩
  · by_contra ns
    obtain ⟨l,b,eb,hstep⟩ := step f ns
    have sb : (d f+d b)^2 ≤ B b - B f := budget_step E g d eb l
    have hs := two_squares (sub_nonneg.mpr he) (budget_pos E g d r f)
      (sub_nonneg.mpr eb.le) (sq_nonneg _) hb hstep
    have hbb : (h b-h o)^2 ≤ (E b - E o)*B b := by
      rw [show h b-h o = h f-h o+(h b-h f) by ring]
      refine hs.trans ?_
      rw [show E f-E o+(E b-E f) = E b-E o by ring]
      exact mul_le_mul_of_nonneg_left (by unfold B at *; linarith)
        (sub_nonneg.mpr (he.trans eb.le))
    exact eb.not_ge (hm b (mem_filter.mpr ⟨mem_univ _,he.trans eb.le,hbb⟩))
  · exact hb.trans (mul_le_mul_of_nonneg_left
      (budget_cap E g d hz hg hr hf') (sub_nonneg.mpr he))

/-! ## A changing nonnegative objective -/

def Game.width {A Y S : Type} [Fintype Y] (G : Game A Y S) (a : A) :=
  ∑ y, (1-G.x a y)^2

def Game.sqdist {A Y S : Type} [Fintype Y] (G : Game A Y S) (a b : A) :=
  ∑ y, (G.x a y - G.x b y)^2

def Game.tilt {A Y S : Type} (G : Game A Y S) (w : Y → ℝ) (α : ℝ) (a : A) :=
  ray w (fun y => 1 - G.x a y) (2*α)

def width_le_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] (G : Game A Y S)
    (a : A), 0 ≤ G.width a ∧ G.width a ≤ size Y

theorem width_le : width_le_stmt := by
  intro A Y S fy G a
  constructor
  · exact sum_nonneg fun y _ => sq_nonneg _
  calc
    _ ≤ ∑ _y : Y, (1 : ℝ) := by
      refine sum_le_sum fun y _ => ?_
      nlinarith [G.hi a y, G.lo a y]
    _ = _ := by simp [size]

def row_step_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] (G : Game A Y S)
    (a b : A), (variation (G.x a) (G.x b))^2 ≤ size Y * G.sqdist a b

theorem row_step : row_step_stmt := by
  intro A Y S fy G a b
  simpa [size, Game.sqdist, variation, sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Y => (1 : ℝ)) (fun y => |G.x a y - G.x b y|)

def tilt_step_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] (G : Game A Y S)
    (w : Y → ℝ) (α : ℝ) (a b : A), G.diff (G.tilt w α a) a b =
    G.diff w a b + α*(G.width a - G.width b + G.sqdist a b)

theorem tilt_step : tilt_step_stmt := by
  intro A Y S fy G w α a b
  rw [Game.tilt, diff_ray]
  refine congrArg (G.diff w a b + ·) ?_
  simp only [Game.diff, Game.cost, av, Game.width, Game.sqdist,
    ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun y _ => by ring

def tilt_improve_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] (G : Game A Y S)
    (w : Y → ℝ) {α : ℝ} (a b : A), 0 < α →
    G.diff (G.tilt w α a) a b ≤ G.diff w a b + 2*α*size Y

theorem tilt_improve : tilt_improve_stmt := by
  intro A Y S fy G w α a b ha
  rw [Game.tilt, diff_ray]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold Game.diff Game.cost av
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _y : Y, (1 : ℝ) := by
      refine sum_le_sum fun y _ => ?_
      have hx := G.hi a y
      nlinarith [G.lo a y, G.hi b y]
    _ = _ := by simp [size]

def Game.energy {A Y S : Type} [Fintype Y] (G : Game A Y S)
    (w : Y → ℝ) (i : A) (α : ℝ) (a : A) :=
  (size Y / α) * (α * G.width a - G.diff w i a)

def energy_rise_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] [Nonempty Y] (G : Game A Y S)
    (w : Y → ℝ) (i : A) {α : ℝ} {a b : A}, 0 < α → G.diff (G.tilt w α a) a b < 0 →
    (variation (G.x a) (G.x b))^2 < G.energy w i α b - G.energy w i α a

theorem energy_rise : energy_rise_stmt := by
  intro A Y S fy ny G w i α a b ha h
  have hm := size_pos Y
  rw [tilt_step] at h
  refine lt_of_le_of_lt (row_step G a b) ?_
  unfold Game.energy
  rw [← mul_sub]
  have e : size Y * G.sqdist a b = size Y / α * (α * G.sqdist a b) := by
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
  rw [e]
  apply mul_lt_mul_of_pos_left _ (div_pos hm ha)
  unfold Game.diff at *
  linarith

def energy_cap_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] [Nonempty Y] (G : Game A Y S)
    (w : Y → ℝ) (i o a : A) {α r : ℝ}, 0 < α → 5*α*size Y = r →
    G.diff w i o = r → 0 ≤ G.diff w i a → G.energy w i α o ≤ G.energy w i α a →
    G.energy w i α a - G.energy w i α o ≤ 6*(size Y)^2 ∧ G.diff w i a ≤ r+r/5

theorem energy_cap : energy_cap_stmt := by
  intro A Y S fy ny G w i o a α r ha hr he hn hlo
  have m := size_pos Y
  have ap := mul_le_mul_of_nonneg_left (width_le G a).2 ha.le
  have op := mul_nonneg ha.le (width_le G o).1
  unfold Game.energy at *
  constructor
  · rw [← mul_sub]
    calc
      _ ≤ size Y / α * (6*α*size Y) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg m.le ha.le)
        linarith
      _ = _ := by field_simp
  · have := le_of_mul_le_mul_left hlo (div_pos m ha)
    linarith

def Game.change {A Y S : Type} [Fintype Y] (G : Game A Y S)
    (w v : Y → ℝ) (o a : A) := G.diff v o a - G.diff w o a

def next_edge_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Fintype Y] [Nonempty Y]
    [Fintype S] [DecidableEq S] {G : Game A Y S}, Local G →
    ∀ (w : Law Y) (v : Y → ℝ) (o i a : A) {r α : ℝ}, 0 < α → 5*α*size Y = r →
    r/2 < G.diff w.wt i a →
    ∃ b, G.energy w.wt i α a < G.energy w.wt i α b ∧
      (G.change w.wt v o b - G.change w.wt v o a)^2 ≤
        (G.energy w.wt i α b - G.energy w.wt i α a) *
        (G.dist w.wt v a + G.dist w.wt v b)^2

theorem next_edge : next_edge_stmt := by
  intro A Y S fa fy ny fs ds G loc w v o i a r α ha hr he
  have hn : ∀ y, 0 ≤ G.tilt w.wt α a y := fun y =>
    add_nonneg (w.pos y) (mul_nonneg (by positivity) (sub_nonneg.mpr (G.hi a y)))
  have hneg : G.diff (G.tilt w.wt α a) a i < 0 := by
    refine lt_of_le_of_lt (tilt_improve G w.wt a i ha) ?_
    unfold Game.diff at *
    linarith [mul_pos ha (size_pos Y)]
  obtain ⟨b,hb,hlo⟩ := visible_descent loc a _ hn ⟨i,hneg⟩
  have d := energy_rise G w.wt i ha hlo
  refine ⟨b, sub_pos.mp (lt_of_le_of_lt (sq_nonneg _) d), ?_⟩
  have ex : G.change w.wt v o b - G.change w.wt v o a =
      -(G.diff w.wt a b - G.diff v a b) := by
    unfold Game.change Game.diff
    ring
  have ei := edge_bound hb w.wt v
  rw [ex, neg_sq, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ei 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right d.le (sq_nonneg _)

def ratio_inc_stmt : Prop := ∀ {r D z : ℝ}, 0 ≤ r → r ≤ D → 0 < z →
    r^2 / (z+r) ≤ D^2 / (z+D)

theorem ratio_inc : ratio_inc_stmt := by
  intro r D z hr hd hz
  have hn := hr.trans hd
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hd 2) hz.le
  have h2 := mul_le_mul_of_nonneg_left hd (mul_nonneg hr hn)
  nlinarith

/-- The priced comparison. The proof takes α = r/(5m), giving the constant 96. -/
def priced_comparison_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Fintype Y] [Nonempty Y]
    [Fintype S] [DecidableEq S] {G : Game A Y S}, Local G →
    ∀ (w v : Law Y) (o i : A), (∀ c, G.cost v.wt o ≤ G.cost v.wt c) →
    (∀ c, G.cost w.wt i ≤ G.cost w.wt c) →
    ∀ z : ℝ, 0 < z → (G.diff w.wt i o)^2 / (z + G.diff w.wt i o) ≤
      96*(size Y)^2*∑ b, (G.dist w.wt v.wt b)^2/(z+G.diff v.wt o b)

theorem priced_comparison : priced_comparison_stmt := by
  intro A Y S fa fy ny fs ds G loc w v o i hv hw z hz
  let g := G.diff v.wt o
  let e := G.diff w.wt i
  let h := G.change w.wt v.wt o
  let d := G.dist w.wt v.wt
  let r := e o
  have hg : ∀ b, 0 ≤ g b := fun b => sub_nonneg.mpr (hv b)
  have he : ∀ b, 0 ≤ e b := fun b => sub_nonneg.mpr (hw b)
  let V := ∑ b, (d b)^2/(z + g b)
  have hp : 0 ≤ V := sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (add_nonneg hz.le (hg b))
  change r^2 / (z+r) ≤ 96*(size Y)^2*V
  rcases (show 0 ≤ r from he o).eq_or_lt with hr|hr
  · rw [← hr]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  have m := size_pos Y
  let α := r/(5*size Y)
  have ha : 0 < α := by unfold α; positivity
  have ar : 5*α*size Y = r := by unfold α; field_simp
  let E := G.energy w.wt i α
  let stop := fun b => e b ≤ r/2 ∨ r ≤ g b
  have st : ∀ a, ¬stop a → g a < r ∧ ∃ b, E a < E b ∧
      (h b - h a)^2 ≤ (E b - E a) * (d a + d b)^2 := by
    intro a hn
    exact ⟨lt_of_not_ge fun h => hn (Or.inr h), next_edge loc w v.wt o i a ha ar
      (lt_of_not_ge fun h => hn (Or.inl h))⟩
  obtain ⟨f,hf,ef,hh⟩ := climb o E g d h r stop st
  obtain ⟨hE,hl⟩ := energy_cap G w.wt i o f ha ar rfl (he f) ef
  change E f - E o ≤ 6*(size Y)^2 at hE
  change e f ≤ r + r/5 at hl
  let t := h f - h o
  have eq : t = g f - e f + r := by
    unfold t h r e g Game.change Game.diff
    ring
  have ht : r ≤ 2*t ∧ g f ≤ 2*t := by
    rcases hf with hb|hb <;> constructor <;> linarith [hg f]
  have ht' : 0 < 2*t := hr.trans_le ht.1
  have bd : t^2 ≤ (E f-E o)*(4*(z+2*t)*V) := hh z (2*t) hz hg ht.1 ht.2
  refine (ratio_inc hr.le ht.1 hz).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hv' : 0 ≤ 4*(z+2*t)*V := by positivity
  nlinarith only [bd, mul_le_mul_of_nonneg_right hE hv']

/-! ## A bounded log-score bet for finite observations

The two symbol laws need not have common support. A centered exponential
of the sign of their difference works even at a signal of zero mass.
-/

def signTest {S : Type} [Fintype S] (w v : Law S) (s : S) : ℝ :=
  if v.wt s ≤ w.wt s then 1 else -1

def sign_gain_stmt : Prop := ∀ {S : Type} [Fintype S] (w v : Law S),
    av w.wt (signTest w v) - av v.wt (signTest w v) = variation w.wt v.wt

theorem sign_gain : sign_gain_stmt := by
  intro S fs w v
  unfold av variation
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold signTest
  split
  · next l => rw [abs_of_nonneg (sub_nonneg.mpr l)]; ring
  · next l => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge l))]; ring

def stake {S : Type} [Fintype S] (w v : Law S) := variation w.wt v.wt / 2

def payout {S : Type} [Fintype S] (w v : Law S) (s : S) :=
  Real.exp (stake w v * signTest w v s -
    (stake w v * av v.wt (signTest w v) + (stake w v)^2))

def payout_pos_stmt : Prop := ∀ {S : Type} [Fintype S] (w v : Law S) (s : S),
    0 < payout w v s

theorem payout_pos : payout_pos_stmt := by
  intro S fs w v s
  exact Real.exp_pos _

def payout_bound_stmt : Prop := ∀ {S : Type} [Fintype S] (w v : Law S),
    av v.wt (payout w v) ≤ 1

theorem payout_bound : payout_bound_stmt := by
  intro S fs w v
  let a := stake w v
  let f := signTest w v
  have a0 : 0 ≤ a := div_nonneg (variation_nonneg _ _) (by norm_num)
  have a1 : a ≤ 1 := by unfold a stake; linarith [variation_le w v]
  let c := a * av v.wt f + a^2
  have he : ∀ s, Real.exp (a * f s) ≤ (1 + a*f s) + a^2 := by
    intro s
    have h : |a*f s| = a := by
      rw [abs_mul, abs_of_nonneg a0]
      unfold f signTest
      split <;> simp
    have h2 := congrArg (fun x : ℝ => x^2) h
    dsimp only at h2
    rw [sq_abs] at h2
    have l := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans_le a1))).2
    linarith
  have he' : av v.wt (fun s => Real.exp (a*f s)) ≤ Real.exp c := by
    refine (av_mono v.pos he).trans ?_
    rw [av_add, av_add, av_scale, av_const v.mass, av_const v.mass]
    unfold c
    linarith [Real.add_one_le_exp (a * av v.wt f + a^2)]
  have eq : av v.wt (payout w v) =
      (Real.exp c)⁻¹ * av v.wt (fun s => Real.exp (a*f s)) := by
    rw [← av_scale]
    refine congrArg (av v.wt) (funext fun s => ?_)
    change Real.exp (a*f s - c) = _
    rw [Real.exp_sub, div_eq_mul_inv, mul_comm]
  rw [eq, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  exact he'

def payout_gain_stmt : Prop := ∀ {S : Type} [Fintype S] (w v : Law S),
    av w.wt (fun s => Real.log (payout w v s)) = (variation w.wt v.wt)^2/4

theorem payout_gain : payout_gain_stmt := by
  intro S fs w v
  simp only [payout, Real.log_exp]
  rw [av_sub, av_scale, av_const w.mass]
  unfold stake
  rw [← sign_gain]
  ring

structure Forecast (A : Type) [Fintype A] extends Law A where
  positive : ∀ a, 0 < wt a

def initial (A : Type) [Fintype A] [Nonempty A] : Forecast A where
  toLaw := equip A
  positive := fun _ => inv_pos.mpr (size_pos A)

def unit_le_stmt : Prop := ∀ {A : Type} [Fintype A] (q : Law A) (i : A), q.wt i ≤ 1

theorem unit_le : unit_le_stmt := by
  intro A fa q i
  exact le_trans (single_le_sum (f := q.wt) (fun j _ => q.pos j) (mem_univ i)) q.mass.le

def capital {A S : Type} [Fintype A] [Fintype S]
    (q : Forecast A) (w : A → Law S) (v : Law S) (s : S) : ℝ :=
  av q.wt (fun i => payout (w i) v s)

def capital_pos_stmt : Prop := ∀ {A S : Type} [Fintype A] [Nonempty A] [Fintype S]
    (q : Forecast A) (w : A → Law S) (v : Law S) (s : S), 0 < capital q w v s

theorem capital_pos : capital_pos_stmt := by
  intro A S fa na fs q w v s
  exact sum_pos (fun i _ => mul_pos (q.positive i) (payout_pos _ _ _)) univ_nonempty

def update {A S : Type} [Fintype A] [Nonempty A] [Fintype S]
    (q : Forecast A) (w : A → Law S) (v : Law S) (s : S) : Forecast A where
  wt := fun i => q.wt i * payout (w i) v s / capital q w v s
  pos := fun i => div_nonneg (mul_nonneg (q.pos _) (payout_pos _ _ _).le)
    (capital_pos _ _ _ _).le
  mass := by
    rw [← Finset.sum_div]
    exact div_self (capital_pos q w v s).ne'
  positive := fun i => div_pos (mul_pos (q.positive i) (payout_pos _ _ _))
    (capital_pos _ _ _ _)

def mixed {A Y : Type} [Fintype A] [Fintype Y] (p : Law A) (w : A → Law Y) : Law Y where
  wt := fun y => av p.wt (fun i => (w i).wt y)
  pos := fun y => av_pos p.pos (fun i => (w i).pos y)
  mass := by
    rw [← av_sum p.wt (fun y i => (w i).wt y)]
    simp only [Law.mass, av_const p.mass]

def mixed_av_stmt : Prop := ∀ {A Y : Type} [Fintype A] [Fintype Y]
    (p : Law A) (w : A → Law Y) (f : Y → ℝ),
    av (mixed p w).wt f = av p.wt (fun i => av (w i).wt f)

theorem mixed_av : mixed_av_stmt := by
  intro A Y fa fy p w f
  simp only [mixed, av, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

def capital_log_stmt : Prop := ∀ {A S : Type} [Fintype A] [Nonempty A] [Fintype S]
    (q : Forecast A) (w : A → Law S) (v : Law S),
    av v.wt (fun s => Real.log (capital q w v s)) ≤ 0

theorem capital_log : capital_log_stmt := by
  intro A S fa na fs q w v
  have e : av v.wt (capital q w v) = av q.wt (fun i => av v.wt (payout (w i) v)) := by
    simp only [capital, av, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => mul_left_comm _ _ _
  calc
    _ ≤ av v.wt (fun s => capital q w v s - 1) := av_mono v.pos (fun s =>
      Real.log_le_sub_one_of_pos (capital_pos q w v s))
    _ = av q.wt (fun i => av v.wt (payout (w i) v)) - 1 := by
      rw [av_sub, av_const v.mass, e]
    _ ≤ 0 := sub_nonpos.mpr ((av_mono q.pos (fun i => payout_bound (w i) v)).trans
      (av_const q.mass 1).le)

def observe_gain_stmt : Prop := ∀ {A Y S : Type}
    [Fintype A] [Nonempty A] [Fintype Y] [Fintype S] [DecidableEq S]
    (q : Forecast A) (p : Law A) (w : A → Law Y) (f : Y → S),
    ∃ Q : S → Forecast A, av p.wt (fun i =>
      av (w i).wt (fun y => Real.log ((Q (f y)).wt i) - Real.log (q.wt i))) ≥
      av p.wt (fun i => (variation (push f (w i).wt) (push f (mixed p w).wt))^2)/4

theorem observe_gain : observe_gain_stmt := by
  intro A Y S fa na fy fs ds q p w f
  let W := fun i => pushLaw f (w i)
  let V := pushLaw f (mixed p w)
  let Q := update q W V
  let Z := fun s => Real.log (capital q W V s)
  let d := fun i => variation (W i).wt V.wt
  refine ⟨Q, ?_⟩
  have eq : ∀ i, av (w i).wt (fun y => Real.log ((Q (f y)).wt i) - Real.log (q.wt i)) =
      (1/4)*(d i)^2 - av (w i).wt (fun y => Z (f y)) := by
    intro i
    have he : (fun y => Real.log ((Q (f y)).wt i) - Real.log (q.wt i)) =
        (fun y => Real.log (payout (W i) V (f y)) - Z (f y)) := by
      funext y
      change Real.log (q.wt i * payout (W i) V (f y) / capital q W V (f y)) -
        Real.log (q.wt i) = _
      have hq := (q.positive i).ne'
      have hp := (payout_pos (W i) V (f y)).ne'
      rw [Real.log_div (mul_ne_zero hq hp) (capital_pos _ _ _ _).ne', Real.log_mul hq hp]
      unfold Z
      ring
    rw [he, av_sub, ← push_av f (w i).wt (fun s => Real.log (payout (W i) V s))]
    change av (W i).wt _ - _ = _
    rw [payout_gain]
    unfold d
    ring
  change av p.wt (fun i => av (w i).wt (fun y => Real.log ((Q (f y)).wt i) -
    Real.log (q.wt i))) ≥ av p.wt (fun i => (d i)^2)/4
  simp_rw [eq]
  rw [av_sub, av_scale, ← mixed_av, ← push_av f (mixed p w).wt Z]
  have hz : av (push f (mixed p w).wt) Z ≤ 0 := capital_log q W V
  linarith

def split_law_stmt : Prop := ∀ {A Y : Type} [Fintype A] [Fintype Y] [Nonempty Y]
    (u : Law (A × Y)), ∃ (p : Law A) (w : A → Law Y), ∀ f : A × Y → ℝ,
      av u.wt f = av p.wt (fun i => av (w i).wt (fun y => f (i,y)))

theorem split_law : split_law_stmt := by
  intro A Y fa fy ny u
  let p : Law A := {
    wt := fun a => ∑ y, u.wt (a,y)
    pos := fun a => sum_nonneg fun y _ => u.pos (a,y)
    mass := by simpa only [Fintype.sum_prod_type] using u.mass }
  have ex : ∀ i, ∃ q : Law Y, ∀ y, p.wt i * q.wt y = u.wt (i,y) := by
    intro i
    rcases (p.pos i).eq_or_lt with h|h
    · refine ⟨equip Y, fun y => ?_⟩
      rw [← h, zero_mul]
      exact le_antisymm (u.pos _) ((single_le_sum (f := fun z => u.wt (i,z))
        (fun z _ => u.pos _) (mem_univ y)).trans h.ge)
    let q : Law Y := {
      wt := fun y => u.wt (i,y) / p.wt i
      pos := fun y => div_nonneg (u.pos _) h.le
      mass := by rw [← sum_div]; exact div_self h.ne' }
    exact ⟨q,fun y => mul_div_cancel₀ _ h.ne'⟩
  choose w hw using ex
  refine ⟨p,w,fun f => ?_⟩
  simp only [av, Fintype.sum_prod_type, mul_sum, ← mul_assoc, hw]

/-! ## Paying for a comparison with forecast gains -/

def av_div_stmt : Prop := ∀ {A : Type} [Fintype A] (p f : A → ℝ) (z : ℝ),
    av p (fun i => f i/z) = av p f / z

theorem av_div : av_div_stmt := by
  intro A fa p f z
  simp [av, Finset.sum_div, mul_div_assoc]

def ratio_average_stmt : Prop := ∀ {A : Type} [Fintype A] (p : Law A) (r : A → ℝ)
    (R : ℝ), (∀ i, 0 ≤ r i) → av p.wt r = R → 0 < R →
    R/2 ≤ av p.wt (fun i => (r i)^2/(R+r i))

theorem ratio_average : ratio_average_stmt := by
  intro A fa p r R hr hR hp
  have bound : ∀ i, (3/4)*r i - R/4 ≤ (r i)^2/(R+r i) := by
    intro i
    rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hp (hr i))]
    nlinarith [sq_nonneg (r i-R)]
  have h := av_mono p.pos bound
  rw [av_sub, av_scale, av_const p.mass, hR] at h
  linarith

def price_sum_stmt : Prop := ∀ {A : Type} [Fintype A] (p : Law A)
    (g r : A → ℝ) (d : A → A → ℝ) {m η R : ℝ},
    (∀ b, 0 ≤ g b) → (∀ i, 0 ≤ r i) → av p.wt r = R → 0 < R →
    (∀ i, (r i)^2/(R+r i) ≤ 96*m^2*∑ b, (d i b)^2/(R+g b)) →
    (∀ b, av p.wt (fun i => (d i b)^2)/4 ≤ η*(R+g b)) →
    R ≤ 768*m^2*size A*η

theorem price_sum : price_sum_stmt := by
  intro A fa p g r d m η R hg hr he hp hc hd
  have avc := (ratio_average p r R hr he hp).trans (av_mono p.pos hc)
  rw [av_scale, av_sum p.wt (fun b i => (d i b)^2/(R+g b))] at avc
  have bd : (∑ b, av p.wt (fun i => (d i b)^2/(R+g b))) ≤ size A * (4*η) := by
    calc
      _ ≤ ∑ _b : A, 4*η := by
        refine sum_le_sum fun b _ => ?_
        rw [av_div, div_le_iff₀ (add_pos_of_pos_of_nonneg hp (hg b))]
        linarith [hd b]
      _ = _ := by simp [size]
  have hh := avc.trans (mul_le_mul_of_nonneg_left bd (show 0 ≤ 96*m^2 by positivity))
  linarith

def play_charge_stmt : Prop := ∀ {A : Type} [Fintype A] [Nonempty A]
    (p : Law A) (g r : A → ℝ) (d : A → A → ℝ) {m η : ℝ}, 0 < η →
    (∀ b, 0 ≤ g b) → (∃ o, g o = 0) → (∀ i, 0 ≤ r i) →
    (∀ i z, 0 < z → (r i)^2/(z+r i) ≤ 96*m^2*∑ b, (d i b)^2/(z+g b)) →
    ∃ b, η*(av p.wt r + g b) - av p.wt (fun i => (d i b)^2)/4 ≤
      768*m^2*size A*η^2

theorem play_charge : play_charge_stmt := by
  intro A fa na p g r d m η heta hg ho hr hc
  let R := av p.wt r
  have ha := size_pos A
  by_cases hi : ∃ b, η*(R+g b) ≤ av p.wt (fun i => (d i b)^2)/4
  · obtain ⟨b,hb⟩ := hi
    exact ⟨b,(sub_nonpos.mpr hb).trans (by positivity)⟩
  push_neg at hi
  have bd : R ≤ 768*m^2*size A*η := by
    rcases (show 0 ≤ R from av_pos p.pos hr).eq_or_lt with h|h
    · rw [← h]
      positivity
    exact price_sum p g r d hg hr rfl h (fun i => hc i R h) (fun b => (hi b).le)
  obtain ⟨o,ho⟩ := ho
  refine ⟨o,?_⟩
  rw [ho, add_zero]
  have hn : 0 ≤ av p.wt (fun i => (d i o)^2) := av_pos p.pos fun i => sq_nonneg _
  unfold R at bd
  linarith [mul_le_mul_of_nonneg_left bd heta.le]

def Game.penalty {A Y S : Type} [Fintype A] (G : Game A Y S)
    (η : ℝ) (q : Forecast A) (b : A) (Q : S → Forecast A) (x : A × Y) :=
  η*(G.x b x.2 - G.x x.1 x.2) -
    (Real.log ((Q (G.F b x.2)).wt x.1) - Real.log (q.wt x.1))

def game_average_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Fintype Y]
    (G : Game A Y S) (p : Law A) (w : A → Law Y) (i : A → A) (o b : A),
    (∀ j, G.cost (w j).wt (i j) ≤ G.cost (w j).wt j) →
    av p.wt (fun j => av (w j).wt (fun y => G.x b y - G.x j y)) ≤
    av p.wt (fun j => G.diff (w j).wt (i j) o) + G.diff (mixed p w).wt o b

theorem game_average : game_average_stmt := by
  intro A Y S fa fy G p w i o b hi
  unfold Game.diff Game.cost
  rw [mixed_av, mixed_av, ← av_sub, ← av_add]
  refine av_mono p.pos fun j => ?_
  rw [av_sub]
  have hj := hi j
  unfold Game.cost at hj
  linarith

def one_round_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Nonempty A]
    [Fintype Y] [Nonempty Y] [Fintype S] [DecidableEq S]
    {G : Game A Y S}, Local G → ∀ {η : ℝ}, 0 < η →
    ∀ (q : Forecast A) (u : Law (A × Y)), ∃ (b : A) (Q : S → Forecast A),
    av u.wt (G.penalty η q b Q) ≤ 768*(size Y)^2*size A*η^2

theorem one_round : one_round_stmt := by
  intro A Y S fa na fy ny fs ds G loc η heta q u
  classical
  obtain ⟨p,w,eq⟩ := split_law u
  let v := mixed p w
  obtain ⟨o,_,hmin⟩ := exists_min_image univ (G.cost v.wt) univ_nonempty
  have hv : ∀ b, G.cost v.wt o ≤ G.cost v.wt b := fun b => hmin b (mem_univ _)
  have best : ∀ j, ∃ a, ∀ b, G.cost (w j).wt a ≤ G.cost (w j).wt b := by
    intro j
    obtain ⟨a,_,l⟩ := exists_min_image univ (G.cost (w j).wt) univ_nonempty
    exact ⟨a, fun b => l b (mem_univ _)⟩
  choose i hi using best
  let r := fun j => G.diff (w j).wt (i j) o
  let d := fun j => G.dist (w j).wt v.wt
  let g := G.diff v.wt o
  have hz : g o = 0 := sub_self _
  obtain ⟨b,hh⟩ := play_charge p g r d (m := size Y) heta
    (fun a => sub_nonneg.mpr (hv a)) ⟨o,hz⟩ (fun j => sub_nonneg.mpr (hi j o))
    (fun j => priced_comparison loc (w j) v o (i j) hv (hi j))
  obtain ⟨Q,hQ⟩ := observe_gain q p w (G.F b)
  have cost := game_average G p w i o b (fun j => hi j j)
  change _ ≤ av p.wt r + g b at cost
  change av p.wt (fun j => (d j b)^2)/4 ≤ _ at hQ
  refine ⟨b,Q,?_⟩
  rw [eq]
  let D := fun (i : A) (y : Y) => G.x b y - G.x i y
  let C := fun (i : A) (y : Y) =>
    Real.log ((Q (G.F b y)).wt i) - Real.log (q.wt i)
  have ex : ∀ i, av (w i).wt (fun y => G.penalty η q b Q (i,y)) =
      η * av (w i).wt (D i) - av (w i).wt (C i) := by
    intro j
    change av (w j).wt (fun y => η * D j y - C j y) = _
    rw [av_sub, av_scale]
  simp_rw [ex]
  rw [av_sub, av_scale]
  unfold D C
  linarith only [hh,hQ,mul_le_mul_of_nonneg_left cost heta.le]

/-! ## Finite mixtures for simultaneous guarantees

Challenge the response rule with the positive excesses of the running
total. The squared norm grows at most linearly, so a finite mixture
suffices at every strictly positive tolerance.
-/

def challenge_stmt : Prop := ∀ {I : Type} [Fintype I] [Nonempty I] {F : (I → ℝ) → Prop},
    (∀ p : Law I, ∃ f, F f ∧ av p.wt f ≤ 0) →
    ∀ u : I → ℝ, (∀ i, 0 ≤ u i) → ∃ f, F f ∧ av u f ≤ 0

theorem challenge : challenge_stmt := by
  intro I fi ni F oracle u hu
  let z := ∑ i, u i
  have hz : 0 ≤ z := sum_nonneg fun i _ => hu i
  rcases hz.eq_or_lt with h|h
  · obtain ⟨f,hf,_⟩ := oracle (equip I)
    have e : ∀ i, u i = 0 := fun i => le_antisymm
      ((single_le_sum (f := u) (fun j _ => hu j) (mem_univ i)).trans h.ge) (hu i)
    exact ⟨f,hf,by simp [av, e]⟩
  let p : Law I := {
    wt := fun i => u i / z
    pos := fun i => div_nonneg (hu i) h.le
    mass := by rw [← sum_div]; exact div_self h.ne' }
  obtain ⟨f,hf,hv⟩ := oracle p
  refine ⟨f,hf,?_⟩
  have eq : av u f = z * av p.wt f := by
    unfold av
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change _ = z * (u i / z * f i)
    rw [← mul_assoc, mul_div_cancel₀ _ h.ne']
  rw [eq]
  exact mul_nonpos_of_nonneg_of_nonpos h.le hv

def excess_sq_stmt : Prop := ∀ x y : ℝ,
    (max 0 (x+y))^2 ≤ (max 0 x)^2 + 2*(max 0 x*y) + y^2

theorem excess_sq : excess_sq_stmt := by
  intro x y
  rcases le_total x 0 with h|h
  · rw [max_eq_left h]
    rcases le_total (x+y) 0 with l|l
    · rw [max_eq_left l]; nlinarith [sq_nonneg y]
    · rw [max_eq_right l]; nlinarith
  · rw [max_eq_right h]
    rcases le_total (x+y) 0 with l|l
    · rw [max_eq_left l]; nlinarith [sq_nonneg (x+y)]
    · rw [max_eq_right l]; linarith

def excess {I : Type} [Fintype I] (q : I → ℝ) := ∑ i, (max 0 (q i))^2

def excess_add_stmt : Prop := ∀ {I : Type} [Fintype I] {x y : I → ℝ} {B : ℝ},
    (∀ i, |y i| ≤ B) → av (fun i => max 0 (x i)) y ≤ 0 →
    excess (fun i => x i+y i) ≤ excess x + size I * B^2

theorem excess_add : excess_add_stmt := by
  intro I fi x y B h hy
  calc
    _ ≤ ∑ i, ((max 0 (x i))^2 + 2*(max 0 (x i)*y i) + B^2) := by
      refine sum_le_sum fun i _ => (excess_sq (x i) (y i)).trans (add_le_add le_rfl ?_)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      unfold av at hy
      unfold excess size
      linarith

def closedMix {I : Type} (F : (I → ℝ) → Prop) : Prop :=
  ∀ f g, F f → F g → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    F (fun i => a*f i+b*g i)

def mixture_trace_stmt : Prop := ∀ {I : Type} [Fintype I] [Nonempty I]
    {F : (I → ℝ) → Prop} {B : ℝ}, closedMix F → (∀ f, F f → ∀ i, |f i| ≤ B) →
    (∀ p : Law I, ∃ f, F f ∧ av p.wt f ≤ 0) →
    ∀ n : ℕ, ∃ f, F f ∧ excess (fun i => (n:ℝ)*f i) ≤ (n:ℝ)*(size I * B^2)

theorem mixture_trace : mixture_trace_stmt := by
  intro I fi ni F B mix bound oracle n
  induction n with
  | zero =>
      obtain ⟨f,hf,_⟩ := oracle (equip I)
      exact ⟨f,hf,by simp [excess]⟩
  | succ n ih =>
      obtain ⟨f,hf,hv⟩ := ih
      obtain ⟨g,hg,hh⟩ := challenge oracle (fun i => max 0 ((n:ℝ)*f i))
        (fun i => le_max_left _ _)
      let t := (n:ℝ)+1
      have ht : 0 < t := by unfold t; positivity
      let v := fun i => ((n:ℝ)/t)*f i+(1/t)*g i
      have unit : (n:ℝ)/t+1/t=1 := by rw [← add_div]; exact div_self ht.ne'
      refine ⟨v,mix f g hf hg _ _ (by positivity) (by positivity) unit,?_⟩
      have eq : (fun i => ((n+1:ℕ):ℝ)*v i) = fun i => (n:ℝ)*f i+g i := by
        funext i
        rw [Nat.cast_succ]
        change t * (_ * _ + _ * _) = _
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ ht.ne', ← mul_assoc, mul_div_cancel₀ _ ht.ne',
          one_mul]
      rw [eq, Nat.cast_succ]
      exact (excess_add (bound g hg) hh).trans (by linarith)

def finite_mixture_stmt : Prop := ∀ {I : Type} [Fintype I] [Nonempty I]
    {F : (I → ℝ) → Prop} {B : ℝ}, closedMix F → (∀ f, F f → ∀ i, |f i| ≤ B) →
    (∀ p : Law I, ∃ f, F f ∧ av p.wt f ≤ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ f, F f ∧ ∀ i, f i ≤ ε

theorem finite_mixture : finite_mixture_stmt := by
  intro I fi ni F B mix bound oracle ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (size I * B^2 / ε^2)
  have npos : 0 < (n:ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (size_pos I).le (sq_nonneg _)) (sq_nonneg _)) hn
  obtain ⟨f,hf,hv⟩ := mixture_trace mix bound oracle n
  refine ⟨f,hf,fun i => ?_⟩
  have hi := (single_le_sum (f := fun j => (max 0 ((n:ℝ)*f j))^2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans hv
  have hn' := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos he)).mp hn) npos
  by_contra! ht
  have hle := (mul_lt_mul_of_pos_left ht npos).le.trans (le_max_right 0 _)
  nlinarith only [hi, hn', pow_le_pow_left₀ (mul_pos npos he).le hle 2]

def transfer_stmt : Prop := ∀ {I : Type} [Fintype I] [Nonempty I]
    {F : (I → ℝ) → Prop} {B η : ℝ}, closedMix F →
    (∀ f, F f → ∀ i, |f i| ≤ B) → 0 < η → ∀ h : I → ℝ,
    (∀ p : Law I, ∃ f, F f ∧ av p.wt (fun i => η*f i + h i) ≤ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ f, F f ∧ ∀ i, η*f i + h i ≤ ε

theorem transfer : transfer_stmt := by
  intro I fi ni F B η mix bound hη h oracle ε he
  let D := fun g : I → ℝ => ∃ f, F f ∧ g = fun i => η*f i + h i
  have dc : closedMix D := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ a b ha hb h1
    refine ⟨_,mix _ _ hf hg _ _ ha hb h1,?_⟩
    funext i
    linear_combination h i * h1
  have db : ∀ g, D g → ∀ i, |g i| ≤ η*B+∑ j, |h j| := by
    rintro _ ⟨f,hf,rfl⟩ i
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (bound _ hf i) hη.le
    · exact single_le_sum (f := fun j => |h j|) (fun j _ => abs_nonneg _) (mem_univ i)
  have do' : ∀ p : Law I, ∃ g, D g ∧ av p.wt g ≤ 0 := by
    intro p
    obtain ⟨f,hf,hv⟩ := oracle p
    exact ⟨_,⟨f,hf,rfl⟩,hv⟩
  obtain ⟨_,⟨f,hf,rfl⟩,hgood⟩ := finite_mixture dc db do' ε he
  exact ⟨f,hf,hgood⟩

/-! ## Strategies with only the player's own feedback

An attainable vector is indexed by the comparator and the oblivious
outcome string. The step constructor selects the same action at all inputs
and can choose its continuation only through the feedback symbol. The mix
constructor uses a private coin with fixed probability at its node.
-/

abbrev Input (A Y : Type) (n : ℕ) := A × (Fin n → Y)

def now {A Y : Type} {n : ℕ} (x : Input A Y (n+1)) : A × Y := (x.1,x.2 0)

def later {A Y : Type} {n : ℕ} (x : Input A Y (n+1)) : Input A Y n :=
  (x.1, fun j => x.2 j.succ)

def Game.first {A Y S : Type} {n : ℕ} (G : Game A Y S)
    (b : A) (u : S → Input A Y n → ℝ) (x : Input A Y (n+1)) :=
  G.x b (x.2 0) - G.x x.1 (x.2 0) + u (G.F b (x.2 0)) (later x)

inductive Play {A Y S : Type} (G : Game A Y S) :
    (n : ℕ) → (Input A Y n → ℝ) → Prop where
  | zero : Play G 0 (fun _ => 0)
  | act {n} (b : A) (u : S → Input A Y n → ℝ) :
      (∀ s, Play G n (u s)) → Play G (n+1) (G.first b u)
  | mix {n} {f g : Input A Y n → ℝ} {a b : ℝ} :
      Play G n f → Play G n g → 0 ≤ a → 0 ≤ b → a+b=1 →
      Play G n (fun i => a*f i + b*g i)

def play_cap_stmt : Prop := ∀ {A Y S : Type} {G : Game A Y S}
    {n : ℕ} {f : Input A Y n → ℝ}, Play G n f → ∀ x, |f x| ≤ (n : ℝ)

theorem play_cap : play_cap_stmt := by
  intro A Y S G n f h
  induction h with
  | zero => simp
  | @act n b u _ ih =>
    intro x
    unfold Game.first
    rw [Nat.cast_succ, add_comm (n : ℝ) 1]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _ _))
    exact abs_le.mpr ⟨by linarith [G.lo b (x.2 0), G.hi x.1 (x.2 0)],
      by linarith [G.lo x.1 (x.2 0), G.hi b (x.2 0)]⟩
  | @mix n f g a b _ _ ha hb h1 ih jh =>
    intro x
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih x) ha)
      (mul_le_mul_of_nonneg_left (jh x) hb)).trans (by rw [← add_mul, h1, one_mul])

def play_transfer_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Nonempty A]
    [Fintype Y] [Nonempty Y] {G : Game A Y S} {n : ℕ} {η : ℝ}, 0 < η →
    ∀ H : Input A Y n → ℝ,
    (∀ p : Law (Input A Y n), ∃ f, Play G n f ∧ av p.wt (fun i => η*f i + H i) ≤ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ f, Play G n f ∧ ∀ i, η*f i + H i ≤ ε

theorem play_transfer : play_transfer_stmt := by
  intro A Y S fa na fy ny G n η he H
  have m : closedMix (Play G n) := fun _ _ f g _ _ a b h => Play.mix f g a b h
  exact transfer m (fun _ h => play_cap h) he H

def forecaster_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Nonempty A]
    [Fintype Y] [Nonempty Y] [Fintype S] {G : Game A Y S}, Local G →
    ∀ {η : ℝ}, 0 < η → ∀ (n : ℕ) (q : Forecast A),
    ∃ f, Play G n f ∧ ∀ x, η*f x + Real.log (q.wt x.1) ≤
      (n:ℝ)*(1024*(size Y)^2*size A*η^2)

theorem forecaster : forecaster_stmt := by
  intro A Y S fa na fy ny fs G loc η he n
  classical
  induction n with
  | zero =>
      intro q
      refine ⟨_,Play.zero,fun x => ?_⟩
      have hq := Real.log_le_sub_one_of_pos (q.positive x.1)
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [unit_le q.toLaw x.1]
  | succ n ih =>
      intro q
      let t := (size Y)^2 * size A * η^2
      have tp : 0 < t := by
        have ha := size_pos A
        have hy := size_pos Y
        unfold t
        positivity
      let H := fun x : Input A Y (n+1) =>
        Real.log (q.wt x.1) - (n:ℝ)*(1024*t) - 768*t
      have oracle : ∀ p : Law (Input A Y (n+1)),
          ∃ f, Play G (n+1) f ∧ av p.wt (fun x => η*f x + H x) ≤ 0 := by
        intro p
        obtain ⟨b,Q,hb⟩ := one_round loc he q (pushLaw now p)
        change av (push now p.wt) (G.penalty η q b Q) ≤ _ at hb
        rw [push_av] at hb
        choose u hu hlo using fun s => ih (Q s)
        refine ⟨_,Play.act b u hu,?_⟩
        have h : ∀ x : Input A Y (n+1), η*G.first b u x + H x ≤
            G.penalty η q b Q (now x) - 768*t := by
          intro x
          have l := hlo (G.F b (x.2 0)) (later x)
          unfold H t Game.first Game.penalty now
          simp only [later] at l ⊢
          linarith
        refine (av_mono p.pos h).trans ?_
        rw [av_sub, av_const p.mass]
        unfold t
        linarith
      obtain ⟨f,hf,h⟩ := play_transfer he H oracle (256*t) (by positivity)
      refine ⟨f,hf,fun x => ?_⟩
      rw [Nat.cast_succ]
      have l := h x
      unfold H t at l
      linarith

def tuned_stmt : Prop := ∀ {m k n : ℝ}, 0 < m → 1 < k → 0 < n →
    ∃ η : ℝ, 0 < η ∧ ∀ v : ℝ, η*v - Real.log k ≤ n*(1024*m^2*k*η^2) →
      v ≤ 64*m*Real.sqrt (k*n*Real.log k)

theorem tuned : tuned_stmt := by
  intro m k n hm hk hn
  have hkp : 0 < k := by linarith
  have hp := Real.log_pos hk
  let s := Real.sqrt (k*n*Real.log k)
  have hs : 0 < s := by unfold s; positivity
  have hsq : s^2 = k*n*Real.log k := Real.sq_sqrt (by positivity)
  let η := Real.log k/(32*m*s)
  have he : 0 < η := by unfold η; positivity
  refine ⟨η,he,fun v hv => ?_⟩
  have hx : n*(1024*m^2*k*η^2) = Real.log k := by
    unfold η
    field_simp
    rw [hsq]
    ring
  have hy : η*(64*m*s) = 2*Real.log k := by unfold η; field_simp; ring
  apply le_of_mul_le_mul_left _ he
  change η*v ≤ η*(64*m*s)
  linarith

/-- A single feedback-only strategy works for all oblivious outcome lists
    and all comparators. In particular a maximizing comparator can be
    selected separately for each list. -/
def regret_upper_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Nonempty A] [Fintype Y]
    [Nonempty Y] [Fintype S] {G : Game A Y S}, Local G → 1 < size A →
    ∀ n : ℕ, 0 < n → ∃ f, Play G n f ∧
      ∀ (y : Fin n → Y) (a : A), f (a,y) ≤
        min (n:ℝ) (64*size Y * Real.sqrt (size A * (n:ℝ) * Real.log (size A)))

theorem regret_upper : regret_upper_stmt := by
  intro A Y S fa na fy ny fs G loc ha n hn
  obtain ⟨η,he,hh⟩ := tuned (size_pos Y) ha (show 0 < (n:ℝ) by exact_mod_cast hn)
  obtain ⟨f,hf,h⟩ := forecaster loc he n (initial A)
  refine ⟨f,hf,fun y a => le_min ((le_abs_self _).trans (play_cap hf _)) (hh _ ?_)⟩
  have l := h (a,y)
  change η * f (a,y) + Real.log (size A)⁻¹ ≤ _ at l
  rwa [Real.log_inv, ← sub_eq_add_neg] at l

/-! ## Testing across adaptive histories

We use a quadratic in the expected fraction of target plays in place of
a history likelihood ratio. The two endpoint symbols of the chain carry
mass under the reference law. This controls the variance term and yields
a bound quadratic in the endpoint shift.
-/

def J (x : ℝ) := x + x^2

def J_pair_stmt : Prop := ∀ (x y a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 →
    J (a*x+b*y) ≤ a*J x+b*J y

theorem J_pair : J_pair_stmt := by
  intro x y a b ha hb h
  have l : a*J x+b*J y - J (a*x+b*y) = a*b*(x-y)^2 := by
    unfold J
    linear_combination -(a*x^2+b*y^2)*h
  exact sub_nonneg.mp (l.ge.trans' (by positivity))

def J_av_stmt : Prop := ∀ {Y : Type} [Fintype Y] (p : Law Y) (u : Y → ℝ) (m : ℝ),
    av p.wt (fun y => J (u y)) =
      J m + (1+2*m)*(av p.wt u-m) + av p.wt (fun y => (u y-m)^2)

theorem J_av : J_av_stmt := by
  intro Y fy p u m
  have e : (fun y => J (u y)) = (fun y => J m + (1+2*m)*(u y-m) + (u y-m)^2) :=
    funext fun y => by unfold J; ring
  rw [e,av_add,av_add,av_const p.mass,av_scale,av_sub,av_const p.mass]

def J_jensen_stmt : Prop := ∀ {Y : Type} [Fintype Y] (p : Law Y) (u : Y → ℝ),
    J (av p.wt u) ≤ av p.wt (fun y => J (u y))

theorem J_jensen : J_jensen_stmt := by
  intro Y fy p u
  rw [J_av p u (av p.wt u), sub_self, mul_zero, add_zero]
  exact le_add_of_nonneg_right (av_pos p.pos (fun y => sq_nonneg _))

def J_shift_stmt : Prop := ∀ {Y : Type} [Fintype Y] (p q : Law Y) (u : Y → ℝ)
    {δ t : ℝ}, (∀ y, 0 ≤ u y) → (∀ y, u y ≤ 1) →
    av q.wt u - av p.wt u = δ*t →
    (∀ m : ℝ, t^2/8 ≤ av p.wt (fun y => (u y-m)^2)) →
    J (av q.wt u) ≤ av p.wt (fun y => J (u y)) + 18*δ^2

theorem J_shift : J_shift_stmt := by
  intro Y fy p q u δ t h0 h1 eq hv
  let m := av q.wt u
  have m0 : 0 ≤ m := av_pos q.pos h0
  have m1 : m ≤ 1 := (av_mono q.pos h1).trans (av_const q.mass 1).le
  have l : (1+2*m)*δ*t ≤ t^2/8+18*δ^2 := by
    have h : (1+2*m)^2 ≤ 9 := by nlinarith
    have a := mul_le_mul_of_nonneg_right h (sq_nonneg δ)
    nlinarith only [a,sq_nonneg (t - 4*(1+2*m)*δ)]
  rw [J_av p u m, show av p.wt u-m = -(δ*t) by unfold m; linarith]
  change J m ≤ _
  linarith only [l, hv m]

def indicator {A : Type} [DecidableEq A] (a b : A) : ℝ := if a = b then 1 else 0

/-- The one-step hypotheses for a family of alternative iid laws. -/
structure Experiment {A Y S : Type} [Fintype Y] [DecidableEq A]
    (G : Game A Y S) (I : Type) where
  arm : I → A
  different : Function.Injective arm
  ref : Law Y
  alt : I → Law Y
  gap : ℝ
  pos : 0 < gap
  D : ℝ
  nonneg : 0 ≤ D
  advantage : ∀ i b, gap*(1-indicator (arm i) b) ≤ G.diff (alt i).wt (arm i) b
  observation : ∀ (i : I) (b : A) (u : S → ℝ),
    (∀ s, 0 ≤ u s) → (∀ s, u s ≤ 1) →
    J (av (alt i).wt (fun y => u (G.F b y))) ≤
      av ref.wt (fun y => J (u (G.F b y))) + D * indicator (arm i) b

def indicator_total_stmt : Prop := ∀ {I A : Type} [Fintype I] [DecidableEq A]
    (a : I → A), Function.Injective a → ∀ b, (∑ i, indicator (a i) b) ≤ 1

theorem indicator_total : indicator_total_stmt := by
  intro I A fi da a hinj b
  classical
  by_cases hb : ∃ i, a i = b
  · obtain ⟨j,rfl⟩ := hb
    simp [indicator, hinj.eq_iff]
  · push_neg at hb
    simp [indicator,hb]

def iid {A Y : Type} [Fintype Y] (p : Law Y) (a : A) :
    {n : ℕ} → (Input A Y n → ℝ) → ℝ
  | 0, f => f (a,Fin.elim0)
  | n+1, f => av p.wt (fun y =>
      iid p a (n := n) (fun z => f (z.1,Fin.cons y z.2)))

def iid_mix_stmt : Prop := ∀ {A Y : Type} [Fintype Y] (p : Law Y) (i : A)
    (a b : ℝ) {n : ℕ} (f g : Input A Y n → ℝ),
    iid p i (fun x => a*f x+b*g x) = a*iid p i f+b*iid p i g

theorem iid_mix : iid_mix_stmt := by
  intro A Y fy p i a b n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro f g
    simp only [iid]
    rw [← av_scale, ← av_scale, ← av_add]
    exact congrArg (av p.wt) (funext fun _ => ih _ _)

def iid_bonus_stmt : Prop := ∀ {A Y : Type} [Fintype Y] (p : Law Y) (i : A)
    (h : A → ℝ) {n : ℕ} (f : Input A Y n → ℝ),
    iid p i (fun x => h x.1 + f x) = h i + iid p i f

theorem iid_bonus : iid_bonus_stmt := by
  intro A Y fy p i h n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro f
    simp only [iid]
    have eq := av_const p.mass (h i)
    calc
      _ = av p.wt (fun y => h i + iid p i (n := n)
        (fun z => f (z.1,Fin.cons y z.2))) :=
          congrArg (av p.wt) (funext fun _ => ih _)
      _ = _ := by rw [av_add, eq]

def iid_act_stmt : Prop := ∀ {A Y S : Type} [Fintype Y] (G : Game A Y S)
    (p : Law Y) (a b : A) {n : ℕ} (u : S → Input A Y n → ℝ),
    iid p a (G.first b u) = G.diff p.wt a b +
      av p.wt (fun y => iid p a (u (G.F b y)))

theorem iid_act : iid_act_stmt := by
  intro A Y S fy G p a b n u
  rw [iid]
  have l : ∀ y, iid p a (n := n) (fun z => G.first b u (z.1, Fin.cons y z.2)) =
      (G.x b y - G.x a y) + iid p a (u (G.F b y)) := by
    intro y
    simp only [Game.first, later, Fin.cons_zero, Fin.cons_succ]
    exact iid_bonus p a (fun i => G.x b y - G.x i y) _
  simp_rw [l]
  rw [av_add, av_sub]
  rfl

def iid_witness_stmt : Prop := ∀ {A Y : Type} [Fintype Y] [Nonempty Y]
    (p : Law Y) (i : A) {n : ℕ} (f : Input A Y n → ℝ),
    ∃ w : Fin n → Y, iid p i f ≤ f (i,w)

theorem iid_witness : iid_witness_stmt := by
  intro A Y fy ny p i n
  induction n with
  | zero => exact fun f => ⟨Fin.elim0,le_rfl⟩
  | succ n ih =>
    intro f
    let g := fun y => iid p i (n := n) (fun z => f (z.1,Fin.cons y z.2))
    obtain ⟨y,_,h⟩ := exists_max_image univ g univ_nonempty
    have l : av p.wt g ≤ g y := (av_mono p.pos (fun a => h a (mem_univ _))).trans
      (av_const p.mass _).le
    obtain ⟨w,hw⟩ := ih (fun z => f (z.1, Fin.cons y z.2))
    exact ⟨Fin.cons y w, l.trans hw⟩

structure Shares {A Y S I : Type} [Fintype Y] [DecidableEq A] [Fintype I]
    {G : Game A Y S} (T : Experiment G I)
    {n : ℕ} (f : Input A Y n → ℝ) (x : I → ℝ) : Prop where
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, x i ≤ 1
  total : (∑ i, J (x i)) ≤ 2+(n:ℝ)*T.D
  pay : ∀ i, T.gap*(n:ℝ)*(1-x i) ≤ iid (T.alt i) (T.arm i) f

def shares_mix_stmt : Prop := ∀ {A Y S I : Type} [Fintype Y] [DecidableEq A] [Fintype I]
    {G : Game A Y S} (T : Experiment G I) {n : ℕ} {f g : Input A Y n → ℝ} {x y : I → ℝ},
    Shares T f x → Shares T g y → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b=1 →
    Shares T (fun j => a*f j+b*g j) (fun i => a*x i+b*y i)

theorem shares_mix : shares_mix_stmt := by
  intro A Y S I fy da fi G T n f g x y h k a b ha hb hu
  refine ⟨fun i => add_nonneg (mul_nonneg ha (h.lo i)) (mul_nonneg hb (k.lo i)),?_,?_,?_⟩
  · intro i
    exact (add_le_add (mul_le_mul_of_nonneg_left (h.hi i) ha)
      (mul_le_mul_of_nonneg_left (k.hi i) hb)).trans (by rw [mul_one, mul_one, hu])
  · refine (sum_le_sum (s := univ) (fun i _ => J_pair (x i) (y i) a b ha hb hu)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left h.total ha)
      (mul_le_mul_of_nonneg_left k.total hb)).trans (by rw [← add_mul, hu, one_mul])
  · intro i
    rw [iid_mix]
    have l := add_le_add (mul_le_mul_of_nonneg_left (h.pay i) ha)
      (mul_le_mul_of_nonneg_left (k.pay i) hb)
    linarith only [l, congrArg (fun t : ℝ => T.gap*(n:ℝ)*t) hu]

def branch_share_stmt : Prop := ∀ {A Y S I : Type} [Fintype Y] [DecidableEq A] [Fintype I]
    {G : Game A Y S} (T : Experiment G I) {n : ℕ} (b : A) {u : S → Input A Y n → ℝ}
    {x : S → I → ℝ}, (∀ s, Shares T (u s) (x s)) →
    (∑ i, J (av (T.alt i).wt (fun y => x (G.F b y) i))) ≤ 2 + ((n:ℝ)+1)*T.D

theorem branch_share : branch_share_stmt := by
  intro A Y S I fy da fi G T n b u x h
  have l := sum_le_sum (s := univ) (fun i _ => T.observation i b (fun s => x s i)
    (fun s => (h s).lo i) (fun s => (h s).hi i))
  rw [sum_add_distrib, ← mul_sum, ← av_sum T.ref.wt (fun i y => J (x (G.F b y) i))] at l
  have k := av_mono T.ref.pos (fun y => (h (G.F b y)).total)
  rw [av_const T.ref.mass] at k
  have j := mul_le_mul_of_nonneg_left (indicator_total _ T.different b) T.nonneg
  linarith only [l,k,j]

def shares_act_stmt : Prop := ∀ {A Y S I : Type} [Fintype Y] [DecidableEq A] [Fintype I]
    {G : Game A Y S} (T : Experiment G I) {n : ℕ} (b : A) {u : S → Input A Y n → ℝ}
    {x : S → I → ℝ}, (∀ s, Shares T (u s) (x s)) → ∃ y, Shares T (G.first b u) y

theorem shares_act : shares_act_stmt := by
  intro A Y S I fy da fi G T n b u x h
  let t := (n:ℝ)+1
  have ht : 0 < t := by unfold t; positivity
  let l := 1/t
  let r := (n:ℝ)/t
  have hl : 0 ≤ l := by unfold l; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : l+r = 1 := by unfold l r; rw [← add_div, add_comm]; exact div_self ht.ne'
  let z := fun i => indicator (T.arm i) b
  let m := fun i => av (T.alt i).wt (fun y => x (G.F b y) i)
  have h0 : ∀ i, 0 ≤ z i := by intro i; unfold z indicator; split <;> norm_num
  have h1 : ∀ i, z i ≤ 1 := by intro i; unfold z indicator; split <;> norm_num
  have hm : ∀ i, 0 ≤ m i := fun i => av_pos (T.alt i).pos (fun y => (h (G.F b y)).lo i)
  have hn : ∀ i, m i ≤ 1 := fun i =>
    (av_mono (T.alt i).pos (fun y => (h (G.F b y)).hi i)).trans
      (av_const (T.alt i).mass _).le
  refine ⟨fun i => l*z i+r*m i,
    fun i => add_nonneg (mul_nonneg hl (h0 i)) (mul_nonneg hr (hm i)), ?_, ?_, ?_⟩
  · intro i
    exact (add_le_add (mul_le_mul_of_nonneg_left (h1 i) hl)
      (mul_le_mul_of_nonneg_left (hn i) hr)).trans (by rw [mul_one,mul_one,hu])
  · have hs : (∑ i, J (z i)) ≤ 2 := by
      have e : ∀ i, J (z i) = 2*z i := by
        intro i
        unfold J z indicator
        split <;> norm_num
      simp_rw [e]
      rw [← mul_sum]
      have h' : (∑ i, z i) ≤ 1 := indicator_total _ T.different b
      linarith
    have hv : (∑ i, J (m i)) ≤ 2+t*T.D := branch_share T b h
    refine (sum_le_sum (s := univ) (fun i _ => J_pair (z i) (m i) l r hl hr hu)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Nat.cast_succ]
    have hc : (∑ i, J (z i)) ≤ 2+t*T.D :=
      hs.trans (le_add_of_nonneg_right (mul_nonneg ht.le T.nonneg))
    exact (add_le_add (mul_le_mul_of_nonneg_left hc hl) (mul_le_mul_of_nonneg_left hv hr)).trans
      (by rw [← add_mul,hu,one_mul])
  · intro i
    rw [iid_act, Nat.cast_succ]
    have hc := av_mono (T.alt i).pos (fun y => (h (G.F b y)).pay i)
    rw [av_scale, av_sub, av_const (T.alt i).mass] at hc
    have he : T.gap*t*(1-(l*z i+r*m i)) =
        T.gap*(1-z i) + T.gap*(n:ℝ)*(1-m i) := by
      unfold l r
      field_simp
      unfold t
      ring
    rw [show (n:ℝ)+1 = t from rfl,he]
    exact add_le_add (T.advantage i b) hc

def testing_stmt : Prop := ∀ {A Y S I : Type} [Fintype Y] [DecidableEq A] [Fintype I]
    {G : Game A Y S} (T : Experiment G I) {n : ℕ} {f : Input A Y n → ℝ},
    Play G n f → ∃ x, Shares T f x

theorem testing : testing_stmt := by
  intro A Y S I fy da fi G T n f play
  induction play with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one, ?_, ?_⟩
    · simp [J]
    · simp [iid]
  | act b u _ ih =>
    choose x hx using ih
    exact shares_act T b hx
  | mix _ _ ha hb hu ih jh =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := jh
    exact ⟨_,shares_mix T hx hy ha hb hu⟩

def testing_lower_stmt : Prop := ∀ {A Y S I : Type} [Fintype Y] [Nonempty Y]
    [DecidableEq A] [Fintype I] [Nonempty I] {G : Game A Y S}
    (T : Experiment G I) {n : ℕ}, 2 + (n:ℝ)*T.D ≤ size I / 2 →
    ∀ f, Play G n f → ∃ (y : Fin n → Y) (a : A), T.gap*(n:ℝ)/2 ≤ f (a,y)

theorem testing_lower : testing_lower_stmt := by
  intro A Y S I fy ny da fi ni G T n ht f play
  obtain ⟨x,hx⟩ := testing T play
  have ex : ∃ i, x i ≤ 1/2 := by
    by_contra! he
    have l : (∑ _i : I, (1:ℝ)/2) < ∑ i, J (x i) := by
      refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
      unfold J
      exact (he i).trans_le (le_add_of_nonneg_right (sq_nonneg _))
    rw [sum_const,card_univ,nsmul_eq_mul] at l
    have h' := hx.total.trans ht
    unfold size at h'
    linarith
  obtain ⟨i,hi⟩ := ex
  obtain ⟨y,hy⟩ := iid_witness (T.alt i) (T.arm i) f
  refine ⟨y,T.arm i,le_trans ?_ ((hx.pay i).trans hy)⟩
  have p := mul_nonneg T.pos.le (Nat.cast_nonneg (α := ℝ) n)
  linarith [mul_le_mul_of_nonneg_left hi p]

/-! ## A concrete family with k arms and k public actions

The lower example uses the binary instance of the block construction.
Take every binary character of a binary vector space as a word. One
public action for each nonzero difference guards exactly its positions
of disagreement. A second array of bits supplies the private blocks.
-/

abbrev Bit := ZMod 2
abbrev Label (R : Type) := R → Bit

def tag {R : Type} [Fintype R] (i z : Label R) : Bit := ∑ r, i r * z r

def bit_one_stmt : Prop := ∀ x : Bit, x ≠ 0 → x = 1

theorem bit_one : bit_one_stmt := by
  unfold bit_one_stmt
  decide

def tag_sub_stmt : Prop := ∀ {R : Type} [Fintype R] (i j z : Label R),
    tag (i-j) z = tag i z - tag j z ∧ tag i (j-z) = tag i j - tag i z

theorem tag_sub : tag_sub_stmt := by
  intro R fr i j z
  simp [tag, sub_mul, mul_sub, sum_sub_distrib]

def tag_nonzero_stmt : Prop := ∀ {R : Type} [Fintype R] {i : Label R},
    i ≠ 0 → ∃ z, tag i z = 1

theorem tag_nonzero : tag_nonzero_stmt := by
  intro R fr i hi
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  have he : i j = 1 := bit_one _ hj
  exact ⟨fun r => if j = r then 1 else 0, by simp [tag, he]⟩

def tag_split_stmt : Prop := ∀ {R : Type} [Fintype R] {i j : Label R},
    j ≠ 0 → i ≠ j → ∃ z, tag i z = 0 ∧ tag j z ≠ 0

theorem tag_split : tag_split_stmt := by
  intro R fr i j hj h
  obtain ⟨x,hx⟩ := tag_nonzero hj
  obtain ⟨y,hy⟩ := tag_nonzero (sub_ne_zero.mpr h)
  rw [(tag_sub i j y).1] at hy
  by_cases a : tag i x = 0
  · exact ⟨x,a,hx ▸ one_ne_zero⟩
  by_cases b : tag j y = 0
  · have e : tag i y = 1 := by simpa [b] using hy
    refine ⟨x-y,?_,?_⟩
    · rw [(tag_sub _ _ _).2,e,bit_one _ a,sub_self]
    · rw [(tag_sub _ _ _).2,b,hx,sub_zero]
      exact one_ne_zero
  have c : tag i y = 0 := by
    by_contra ne
    rw [bit_one _ b,bit_one _ ne,sub_self] at hy
    exact zero_ne_one hy
  exact ⟨y,c,b⟩

def tag_sum_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R] {i : Label R}, i ≠ 0 →
    (∑ z : Label R, if tag i z = 0 then (0:ℝ) else 1) = size (Label R)/2

theorem tag_sum : tag_sum_stmt := by
  intro R fr dr i hi
  obtain ⟨x,hx⟩ := tag_nonzero hi
  let f := fun z : Label R => if tag i z = 0 then (0:ℝ) else 1
  have e : (∑ z, f z) = ∑ z, (1 - f z) := by
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
    change f z = 1 - f (z-x)
    unfold f
    rw [(tag_sub _ _ _).2, hx]
    by_cases h : tag i z = 0
    · simp [h]
    · simp [bit_one _ h]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at e
  change (∑ z, f z) = size (Label R)/2
  unfold size
  linarith

abbrev Moves (R : Type) := Label R ⊕ Label R
abbrev Block (R : Type) := Label R × (Label R → Bool)
abbrev Pub (R : Type) := Block R × Bool
abbrev Hidden := Bit × Bool
abbrev Outcome (R : Type) := Bool ⊕ (Pub R × Hidden)
abbrev Idx (R : Type) [Fintype R] [DecidableEq R] := Fin (Fintype.card (Block R))
abbrev Link (R : Type) [Fintype R] [DecidableEq R] := Fin (Fintype.card (Block R) + 1)
abbrev Screen (R : Type) := Bool ⊕ Pub R
abbrev Signal (R : Type) [Fintype R] [DecidableEq R] := Link R ⊕ Screen R

def bitVal (x : Bool) : ℝ := if x then 1 else 0

def earns {R : Type} [Fintype R] (i : Label R) (p : Pub R) (s : Hidden) : Bool :=
  if s.1 = tag i p.1.1 then s.2 == p.1.2 i else p.2

def guardLoss {R : Type} [Fintype R] [DecidableEq R] (i : Label R) (p : Pub R) : ℝ :=
  if i = 0 then 1/16 else if tag i p.1.1 = 0 then 0 else bitVal (!p.2) / 2

def loss {R : Type} [Fintype R] [DecidableEq R] (a : Moves R) : Outcome R → ℝ
  | .inl _ => 1
  | .inr (p,s) => match a with
    | .inl i => 1 - bitVal (earns i p s)
    | .inr j => guardLoss j p

def flipRow {R : Type} [Fintype R] [DecidableEq R] (i : Label R) (x : Block R) : Block R :=
  (x.1,fun j => if j = i then x.2 j else !(x.2 j))

def flip_twice_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (i : Label R) (x : Block R), flipRow i (flipRow i x) = x

theorem flip_twice : flip_twice_stmt := by
  intro R fr dr i x
  ext j
  · rfl
  · by_cases h : j = i <;> simp [flipRow,h]

def partner {R : Type} [Fintype R] [DecidableEq R] (i : Label R) (p : Pub R) : Pub R :=
  (if p.2 then flipRow i p.1 else p.1,p.2)

def pairing {R : Type} [Fintype R] [DecidableEq R] (i : Label R) : Equiv.Perm (Pub R) where
  toFun := partner i
  invFun := partner i
  left_inv := by rintro ⟨x,h⟩; cases h <;> simp [partner]; exact flip_twice i x
  right_inv := by rintro ⟨x,h⟩; cases h <;> simp [partner]; exact flip_twice i x

def blockIndex {R : Type} [Fintype R] [DecidableEq R] (i : Label R) (p : Pub R) : Idx R :=
  Fintype.equivFin (Block R) (partner i p).1

def tip {R : Type} [Fintype R] [DecidableEq R] (b : Bool) : Link R :=
  if b then Fin.last _ else 0

def readout {R : Type} [Fintype R] [DecidableEq R] (j : Idx R) (b : Bool) : Link R :=
  if b then j.succ else j.castSucc

def report {R : Type} [Fintype R] [DecidableEq R] (a : Moves R) (y : Outcome R) : Signal R :=
  match a, y with
  | .inl _, .inl h => .inl (tip h)
  | .inl i, .inr (p,s) => .inl (readout (blockIndex i p) (earns i p s))
  | .inr _, .inl h => .inr (.inl h)
  | .inr _, .inr (p,_) => .inr (.inr p)

def family (R : Type) [Fintype R] [DecidableEq R] :
    Game (Moves R) (Outcome R) (Signal R) where
  x := loss
  F := report
  lo := by
    rintro (i|j) (h|⟨p,s⟩) <;> simp [loss, bitVal, guardLoss] <;> split_ifs <;> norm_num
  hi := by
    rintro (i|j) (h|⟨p,s⟩) <;> simp [loss, bitVal, guardLoss] <;> split_ifs <;> norm_num

def bit_unit_stmt : Prop := ∀ a : Bool, 0 ≤ bitVal a ∧ bitVal a ≤ 1

theorem bit_unit : bit_unit_stmt := by
  intro a
  cases a <;> simp [bitVal]

def guard_compare_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    {i j : Label R}, i ≠ j → ∀ y : Outcome R,
    2*loss (.inr (i-j)) y ≤ loss (.inl i) y + loss (.inl j) y

theorem guard_compare : guard_compare_stmt := by
  intro R fr dr i j hij y
  cases y with
  | inl h => simp [loss]; norm_num
  | inr q =>
    obtain ⟨⟨x,h⟩,s⟩ := q
    have h0 := sub_ne_zero.mpr hij
    have l := (family R).lo (.inl i) (.inr ((x,h),s))
    have k := (family R).lo (.inl j) (.inr ((x,h),s))
    change 0 ≤ 1 - bitVal (earns i (x,h) s) at l
    change 0 ≤ 1 - bitVal (earns j (x,h) s) at k
    simp only [loss, guardLoss, if_neg h0]
    split
    · linarith
    · next hn =>
      rw [(tag_sub i j x.1).1] at hn
      have hne := sub_ne_zero.mp hn
      cases h
      · by_cases hi : s.1 = tag i x.1
        · have hj : s.1 ≠ tag j x.1 := hi ▸ hne
          have e : bitVal (earns j (x,false) s) = 0 := by simp [earns,hj,bitVal]
          rw [e,show bitVal (!false) = 1 by rfl]
          linarith
        · have e : bitVal (earns i (x,false) s) = 0 := by simp [earns,hi,bitVal]
          rw [e,show bitVal (!false) = 1 by rfl]
          linarith
      · rw [show bitVal (!true) = 0 by rfl]
        linarith

def guard_separates_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (i j : Label R), ¬ (family R).exposed (.inl i) (.inl j)

theorem guard_separates : guard_separates_stmt := by
  rintro R fr dr i j ⟨hn,v,hv,he,hd⟩
  have hne : i ≠ j := fun h => hn (by rw [h])
  have l := av_mono (p := v) (fun y => (hv y).le) (guard_compare hne)
  rw [av_scale, av_add] at l
  have a := hd (.inr (i-j)) (by simp) (by simp)
  change 2*(family R).cost v (.inr (i-j)) ≤
    (family R).cost v (.inl i) + (family R).cost v (.inl j) at l
  linarith

def publicPrice {R : Type} [Fintype R] [DecidableEq R] (j : Label R) : Signal R → ℝ
  | .inr (.inr p) => guardLoss j p
  | _ => 1

def symbolPrice {R : Type} [Fintype R] [DecidableEq R] : Signal R → ℝ
  | .inl x => -(x.val:ℝ)
  | _ => 0

def offset {R : Type} [Fintype R] [DecidableEq R] (i j : Label R) : Signal R → ℝ
  | .inr (.inl h) => -((tip (R:=R) h).val:ℝ)
  | .inr (.inr p) => guardLoss j p - 1 - ((blockIndex i p).val : ℝ)
  | _ => 0

def arm_price_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R] (i j : Label R),
    (family R).sees (.inl i) (.inr j)

theorem arm_price : arm_price_stmt := by
  intro R fr dr i j
  refine ⟨symbolPrice,offset i j,?_⟩
  rintro (h|⟨p,s⟩)
  · simp [family,report,loss,symbolPrice,offset]
  · simp only [family,report,loss,symbolPrice,offset]
    cases earns i p s <;> simp [bitVal,readout] <;> ring

def family_observe_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (a b : Moves R), (family R).exposed a b → (family R).sees a b

theorem family_observe : family_observe_stmt := by
  rintro R fr dr (i|i) (j|j) h
  · exact (guard_separates _ _ h).elim
  · exact arm_price i j
  · obtain ⟨u,v,hv⟩ := arm_price j i
    exact ⟨v,u,fun y => by linarith [hv y]⟩
  · refine ⟨publicPrice i, publicPrice j,?_⟩
    rintro (_|⟨_,_⟩) <;> rfl

/-! ## Paired outcomes and the observation channel -/

def hidden {R : Type} [Fintype R] (k : Option (Label R)) (p : Pub R) : Hidden :=
  match k with
  | none => (0,p.2)
  | some i => (tag i p.1.1, p.1.2 i)

def ordinary {R : Type} [Fintype R] [DecidableEq R] (k : Option (Label R)) :
    Law (Outcome R) := by
  classical
  exact pushLaw (fun p => (Sum.inr (p,hidden k p) : Outcome R)) (equip (Pub R))

def volume_stmt : Prop := ∀ (R : Type) [Fintype R] [DecidableEq R],
    size (Pub R) = 2 * size (Block R) ∧
    size (Outcome R) = 2 + 8 * size (Block R) ∧
    size (Moves R) = 2 * size (Label R) ∧
    size (Block R) = size (Label R) * 2 ^ Fintype.card (Label R) ∧
    size (Label R) = 2 ^ Fintype.card R

theorem volume : volume_stmt := by
  intro R fr dr
  simp only [size, Outcome, Pub, Hidden, Moves, Block, Label, Bit, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, ZMod.card, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow]
  norm_cast
  constructor
  · exact Nat.mul_comm _ _
  constructor
  · ring
  constructor
  · ring
  exact ⟨trivial,trivial⟩

def ordinary_sum_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (k : Option (Label R)) (f : Outcome R → ℝ),
    2*size (Block R)*av (ordinary k).wt f =
      ∑ p : Pub R, f (.inr (p,hidden k p))

theorem ordinary_sum : ordinary_sum_stmt := by
  intro R fr dr k f
  classical
  simp only [ordinary, pushLaw]
  rw [push_av, ← (volume R).1]
  change size (Pub R) * (∑ p, (size (Pub R))⁻¹ * f (.inr (p, hidden k p))) = _
  rw [← mul_sum, ← mul_assoc, mul_inv_cancel₀ (size_pos _).ne', one_mul]

def twin_index_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R] (i : Label R)
    (x : Block R) (h : Bool),
    blockIndex i (pairing i (x,h)) = Fintype.equivFin (Block R) x

theorem twin_index : twin_index_stmt := by
  intro R fr dr i x h
  unfold blockIndex
  have a : partner i (pairing i (x,h)) = (x,h) := (pairing i).symm_apply_apply _
  rw [a]

def twin {R : Type} [Fintype R] [DecidableEq R] (k : Option (Label R))
    (i : Label R) (x : Block R) (h : Bool) :=
  earns i (pairing i (x,h)) (hidden k (pairing i (x,h)))

def twins_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R] (k : Option (Label R))
    (i : Label R) (x : Block R),
    if k = some i then twin k i x false = true ∧ twin k i x true = true
    else twin k i x true = !(twin k i x false)

theorem twins : twins_stmt := by
  intro R fr dr k i x
  cases k with
  | none =>
    by_cases h : (0 : Bit) = tag i x.1 <;>
      cases v : x.2 i <;> simp [twin,earns,pairing,partner,hidden,flipRow,h,v]
  | some j =>
    by_cases h : j = i
    · subst j; simp [twin,earns,pairing,partner,hidden,flipRow]
    by_cases e : tag j x.1 = tag i x.1 <;>
      cases a : x.2 i <;> cases b : x.2 j <;>
      simp [twin,earns,pairing,partner,hidden,flipRow,h,e,a,b]

def private_sum_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (k : Option (Label R)) (i : Label R) (f : Idx R → Bool → ℝ),
    2*size (Block R)*av (equip (Pub R)).wt
      (fun p => f (blockIndex i p) (earns i p (hidden k p))) =
    ∑ j : Idx R, if k = some i then 2*f j true else f j false + f j true

theorem private_sum : private_sum_stmt := by
  intro R fr dr k i f
  let l := fun p : Pub R => f (blockIndex i p) (earns i p (hidden k p))
  change 2*size (Block R) * (∑ p, (size (Pub R))⁻¹ * l p) = _
  rw [← mul_sum, ← (volume R).1, ← mul_assoc, mul_inv_cancel₀ (size_pos _).ne', one_mul]
  have hperm : (∑ p, l p) = ∑ p, l (pairing i p) :=
    (Fintype.sum_equiv (pairing i) _ _ (fun _ => rfl)).symm
  rw [hperm,Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Fintype.equivFin (Block R)) _ _ fun x => ?_
  rw [Fintype.sum_bool]
  unfold l
  rw [twin_index,twin_index]
  let j := Fintype.equivFin (Block R) x
  change f j (twin k i x true) + f j (twin k i x false) =
    if k = some i then 2*f j true else f j false + f j true
  have h := twins k i x
  split
  · next a => rw [if_pos a] at h; rw [h.1,h.2]; ring
  · next a => rw [if_neg a] at h; rw [h]; cases twin k i x false <;> simp [add_comm]

def private_loss_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (k : Option (Label R)) (i : Label R),
    (family R).cost (ordinary k).wt (.inl i) = if k = some i then 0 else 1/2

theorem private_loss : private_loss_stmt := by
  intro R fr dr k i
  have l := private_sum k i (fun _ b => 1 - bitVal b)
  unfold Game.cost
  classical
  simp only [ordinary, pushLaw]
  rw [push_av]
  apply mul_left_cancel₀ (show 2 * size (Block R) ≠ 0 from (mul_pos
    (by norm_num : (0:ℝ) < 2) (size_pos _)).ne')
  refine l.trans ?_
  split_ifs <;> simp [Idx, size, bitVal]
  ring

def telescopes_stmt : Prop := ∀ {n : ℕ} (f : Fin (n+1) → ℝ),
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0

theorem telescopes : telescopes_stmt := by
  intro n f
  have e := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [sum_sub_distrib]
  linarith

def ordinary_report_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (k : Option (Label R)) (i : Label R) (f : Signal R → ℝ),
    2*size (Block R)*av (ordinary k).wt (fun y => f (report (.inl i) y)) =
      ∑ j : Idx R, if k = some i then 2*f (.inl j.succ)
        else f (.inl j.castSucc) + f (.inl j.succ)

theorem ordinary_report : ordinary_report_stmt := by
  intro R fr dr k i f
  classical
  simp only [ordinary, pushLaw]
  rw [push_av]
  exact private_sum k i (fun j b => f (.inl (readout j b)))

def ordinary_channel_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (i : Label R) (b : Moves R) (f : Signal R → ℝ),
    2*size (Block R)*(av (ordinary (some i)).wt (fun y => f (report b y)) -
      av (ordinary (R:=R) none).wt (fun y => f (report b y))) =
    indicator (.inl i) b * (f (.inl (tip true)) - f (.inl (tip false)))

theorem ordinary_channel : ordinary_channel_stmt := by
  intro R fr dr i b f
  rw [mul_sub]
  cases b with
  | inr b =>
    rw [ordinary_sum,ordinary_sum]
    simp [report,indicator]
  | inl b =>
    rw [ordinary_report, ordinary_report]
    by_cases hi : i = b
    · subst b
      simp only [indicator, if_true, reduceCtorEq, if_false, one_mul, ← sum_sub_distrib]
      refine Eq.trans ?_ (telescopes (n := Fintype.card (Block R)) (fun j => f (.inl j)))
      exact sum_congr rfl fun _ _ => by ring
    · simp [hi,indicator]

def public_loss_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (k : Option (Label R)) (i : Label R),
    (family R).cost (ordinary k).wt (.inr i) = if i = 0 then 1/16 else 1/8

theorem public_loss : public_loss_stmt := by
  intro R fr dr k i
  have m := size_pos (Block R)
  apply mul_left_cancel₀ (show 2 * size (Block R) ≠ 0 by positivity)
  unfold Game.cost
  rw [ordinary_sum]
  change (∑ p : Pub R, guardLoss i p) = _
  by_cases h : i = 0
  · simp only [guardLoss, if_pos h, sum_const, card_univ, nsmul_eq_mul]
    change size (Pub R)*(1/16) = _
    rw [(volume R).1]
  have pair : ∀ x : Block R, (∑ b : Bool, guardLoss i (x,b)) =
      (if tag i x.1 = 0 then (0:ℝ) else 1) / 2 := by
    intro x
    rw [Fintype.sum_bool]
    unfold guardLoss
    simp only [if_neg h]
    by_cases t : tag i x.1 = 0 <;> simp [t, bitVal]
  rw [Fintype.sum_prod_type]
  simp_rw [pair]
  rw [← sum_div, Fintype.sum_prod_type, if_neg h]
  rw [sum_comm]
  simp_rw [tag_sum h]
  rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [size,Block,Fintype.card_prod, Nat.cast_mul]
  ring

def ordinary_gap_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (i : Label R) (b : Moves R),
    (1-indicator (.inl i) b)/16 ≤ (family R).diff (ordinary (some i)).wt (.inl i) b

theorem ordinary_gap : ordinary_gap_stmt := by
  intro R fr dr i b
  unfold Game.diff
  rw [private_loss,if_pos rfl,sub_zero]
  cases b with
  | inl j =>
    rw [private_loss]
    by_cases h : i = j <;> simp [h,indicator]
    norm_num
  | inr j =>
    rw [public_loss]
    simp only [indicator, reduceCtorEq, if_false]
    split <;> norm_num

def base_unique_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (b : Moves R), b ≠ .inr 0 → 0 < (family R).diff (ordinary none).wt (.inr 0) b

theorem base_unique : base_unique_stmt := by
  intro R fr dr b h
  unfold Game.diff
  rw [public_loss,if_pos rfl]
  cases b with
  | inl j => rw [private_loss,if_neg (by simp)]; norm_num
  | inr j =>
    have he : j ≠ 0 := fun e => h (by rw [e])
    rw [public_loss,if_neg he]
    norm_num

def strict_perturb_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Fintype Y]
    (G : Game A Y S) (a : A) (v : Y → ℝ),
    (∀ y, 0 ≤ v y) → (∀ b, b ≠ a → 0 < G.diff v a b) →
    ∃ w : Y → ℝ, (∀ y, 0 < w y) ∧ ∀ b, b ≠ a → G.cost w a < G.cost w b

theorem strict_perturb : strict_perturb_stmt := by
  intro A Y S fa fy G a v hv h
  obtain ⟨t,ht,he⟩ := preserve (G.diff v a) (G.diff (fun _ => 1) a)
  refine ⟨ray v (fun _ => 1) t,fun y =>
    add_pos_of_nonneg_of_pos (hv y) (mul_pos ht one_pos),?_⟩
  intro b hb
  exact sub_pos.mp ((diff_ray G v (fun _ => 1) a b t).symm ▸ he b (h b hb) :
    0 < G.diff (ray v (fun _ => 1) t) a b)

def guard_witness_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    {i : Label R}, i ≠ 0 → ∀ b : Moves R, b ≠ .inr i →
    ∃ y, loss (.inr i) y = 0 ∧ 0 < loss b y

theorem guard_witness : guard_witness_stmt := by
  intro R fr dr i hi b hb
  cases b with
  | inl j =>
    refine ⟨.inr (((0,fun _ => false),true),tag j 0,true),?_,?_⟩
    · simp [loss,guardLoss,hi,bitVal]
    · simp [loss,earns,bitVal]
  | inr j =>
    by_cases hj : j = 0
    · subst j
      exact ⟨.inr (((0,fun _ => false),true),0,true),by simp [loss,guardLoss,hi,bitVal],
        by norm_num [loss,guardLoss]⟩
    have ne : i ≠ j := fun h => hb (by rw [h])
    obtain ⟨z,hz,hne⟩ := tag_split hj ne
    exact ⟨.inr (((z,fun _ => false),false),0,true),by simp [loss,guardLoss,hi,hz],
      by norm_num [loss,guardLoss,hj,hne,bitVal]⟩

def zeros_strict_stmt : Prop := ∀ {A Y S : Type} [Fintype A] [Fintype Y]
    (G : Game A Y S) (a : A), (∀ b, b ≠ a → ∃ y, G.x a y = 0 ∧ 0 < G.x b y) →
    ∃ w : Y → ℝ, (∀ y, 0 < w y) ∧ ∀ b, b ≠ a → G.cost w a < G.cost w b

theorem zeros_strict : zeros_strict_stmt := by
  intro A Y S fa fy G a hw
  let w := fun y => if G.x a y = 0 then (1:ℝ) else 0
  have pos : ∀ y, 0 ≤ w y := by intro y; unfold w; split <;> norm_num
  have eq : G.cost w a = 0 := by
    refine sum_eq_zero fun y _ => ?_
    unfold w
    split <;> simp_all
  refine strict_perturb G a w pos ?_
  intro b hb
  rw [Game.diff,eq,sub_zero]
  obtain ⟨y,h0,h1⟩ := hw b hb
  have hp : 0 < w y * G.x b y := by simpa [w,h0] using h1
  exact hp.trans_le (single_le_sum (f := fun z => w z*G.x b z)
    (fun z _ => mul_nonneg (pos z) (G.lo b z)) (mem_univ y))

def family_local_stmt : Prop := ∀ (R : Type) [Fintype R] [DecidableEq R], Local (family R)

theorem family_local : family_local_stmt := by
  intro R fr dr
  classical
  refine ⟨?_,family_observe⟩
  rintro (i|i)
  · refine strict_perturb (family R) (.inl i) (ordinary (some i)).wt
      (ordinary (some i)).pos ?_
    intro b h
    have l := ordinary_gap i b
    rw [indicator,if_neg h.symm] at l
    exact lt_of_lt_of_le (by norm_num) l
  · by_cases h : i = 0
    · subst i
      exact strict_perturb (family R) (.inr 0) _ (ordinary (R:=R) none).pos base_unique
    exact zeros_strict (family R) (.inr i) (guard_witness h)

/-! ## Two special outcomes obscure the ends of every chain -/

structure Rarity where
  prob : ℝ
  pos : 0 < prob
  bound : prob ≤ 1/2

def compound {Y : Type} [Fintype Y] (ρ : Rarity) (v : Law Y) (L U : Y) : Law Y := by
  classical
  exact {
    wt := fun y => ρ.prob*v.wt y + (1-ρ.prob)/2*(indicator L y + indicator U y)
    pos := fun y => add_nonneg (mul_nonneg ρ.pos.le (v.pos y))
      (mul_nonneg (by linarith [ρ.bound]) (by unfold indicator; split_ifs <;> norm_num))
    mass := by
      rw [sum_add_distrib, ← mul_sum, v.mass, ← mul_sum, sum_add_distrib]
      simp only [indicator,sum_ite_eq,mem_univ,if_true]
      ring }

def compound_av_stmt : Prop := ∀ {Y : Type} [Fintype Y] (ρ : Rarity) (v : Law Y)
    (L U : Y) (f : Y → ℝ), av (compound ρ v L U).wt f =
      ρ.prob*av v.wt f + (1-ρ.prob)/2*(f L+f U)

theorem compound_av : compound_av_stmt := by
  intro Y fy ρ v L U f
  classical
  simp only [av, compound, indicator, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp [ite_mul]

def experimentLaw {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Rarity) (k : Option (Label R)) :=
  compound ρ (ordinary k) (.inl false) (.inl true)

def experiment_gap_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Rarity) (i : Label R) (b : Moves R),
    ρ.prob/16*(1-indicator (.inl i) b) ≤
      (family R).diff (experimentLaw ρ (some i)).wt (.inl i) b

theorem experiment_gap : experiment_gap_stmt := by
  intro R fr dr ρ i b
  unfold experimentLaw Game.diff Game.cost
  rw [compound_av,compound_av]
  have k := ordinary_gap i b
  unfold Game.diff Game.cost at k
  have hi : ∀ c : Moves R, ∀ d : Bool, (family R).x c (.inl d) = 1 := fun _ _ => rfl
  simp only [hi]
  linarith only [mul_le_mul_of_nonneg_left k ρ.pos.le]

def experiment_channel_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Rarity) (i : Label R) (b : Moves R) (f : Signal R → ℝ),
    av (experimentLaw ρ (some i)).wt (fun y => f (report b y)) -
      av (experimentLaw (R:=R) ρ none).wt (fun y => f (report b y)) =
      ρ.prob/(2*size (Block R)) * indicator (.inl i) b *
        (f (.inl (tip true)) - f (.inl (tip false)))

theorem experiment_channel : experiment_channel_stmt := by
  intro R fr dr ρ i b f
  unfold experimentLaw
  rw [compound_av,compound_av,add_sub_add_right_eq_sub,← mul_sub,
    mul_assoc (ρ.prob / _), ← ordinary_channel i b f, ← mul_assoc]
  have m := size_pos (Block R)
  rw [div_mul_cancel₀ _ (by positivity)]

def end_variance_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Rarity) (i : Label R) (f : Signal R → ℝ) (m : ℝ),
    (f (.inl (tip true)) - f (.inl (tip false)))^2 / 8 ≤
      av (experimentLaw (R:=R) ρ none).wt (fun y => (f (report (.inl i) y)-m)^2)

theorem end_variance : end_variance_stmt := by
  intro R fr dr ρ i f m
  unfold experimentLaw
  rw [compound_av]
  have h := av_pos (ordinary (R:=R) none).pos
    (fun y => sq_nonneg (f (report (.inl i) y)-m))
  let x := f (.inl (tip true))
  let y := f (.inl (tip false))
  have l : (1:ℝ)/4 ≤ (1-ρ.prob)/2 := by linarith [ρ.bound]
  have e : (x-y)^2/8 ≤ (1:ℝ)/4*((y-m)^2+(x-m)^2) := by
    nlinarith [sq_nonneg (x+y-2*m)]
  exact (e.trans (mul_le_mul_of_nonneg_right l
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans
    (le_add_of_nonneg_left (mul_nonneg ρ.pos.le h))

def experiment_test_stmt : Prop := ∀ {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Rarity) (i : Label R) (b : Moves R) (f : Signal R → ℝ),
    (∀ s, 0 ≤ f s) → (∀ s, f s ≤ 1) →
    J (av (experimentLaw ρ (some i)).wt (fun y => f (report b y))) ≤
      av (experimentLaw (R:=R) ρ none).wt (fun y => J (f (report b y))) +
        18*(ρ.prob/(2*size (Block R)))^2 * indicator (.inl i) b

theorem experiment_test : experiment_test_stmt := by
  intro R fr dr ρ i b f h0 h1
  have ch := experiment_channel ρ i b f
  by_cases hb : Sum.inl (β:=Label R) i = b
  · subst b
    rw [indicator,if_pos rfl,mul_one] at ch ⊢
    exact J_shift _ _ _ (fun y => h0 _) (fun y => h1 _) ch (end_variance ρ i f)
  rw [indicator,if_neg hb,mul_zero,zero_mul,sub_eq_zero] at ch
  rw [indicator,if_neg hb,mul_zero,add_zero,ch]
  exact J_jensen _ _

def packed (R : Type) [Fintype R] [DecidableEq R] (ρ : Rarity) :
    Experiment (family R) (Label R) where
  arm := Sum.inl
  different := Sum.inl_injective
  ref := experimentLaw ρ none
  alt := fun i => experimentLaw ρ (some i)
  gap := ρ.prob/16
  pos := div_pos ρ.pos (by norm_num)
  D := 18*(ρ.prob/(2*size (Block R)))^2
  nonneg := by positivity
  advantage := experiment_gap ρ
  observation := experiment_test ρ

def target (k m n : ℝ) := min n (m*Real.sqrt (k*n))

def calibrate_stmt : Prop := ∀ {k B n : ℝ}, 8 ≤ k → 1 ≤ B → 0 < n →
    ∃ ρ : Rarity, 2 + n*(18*(ρ.prob/(2*B))^2) ≤ k/2 ∧
      target (2*k) (2+8*B) n / 8192 ≤ ρ.prob/16*n/2

theorem calibrate : calibrate_stmt := by
  intro k B n hk hB hn
  have kp : 0 < k := by linarith
  have bp : 0 < B := by linarith
  let t := target (2*k) (2+8*B) n
  have hp : 0 < t := by unfold t target; positivity
  have hlo : t ≤ n := min_le_left _ _
  have hhi : t ≤ 10*B*Real.sqrt (2*k*n) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hs : t^2 ≤ 200*B^2*k*n := by
    refine (pow_le_pow_left₀ hp.le hhi 2).trans ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  let ρ : Rarity := ⟨t/(256*n),by positivity, by
    rw [div_le_iff₀ (by positivity)]
    linarith⟩
  refine ⟨ρ,?_,?_⟩
  · have l : n*(18*(ρ.prob/(2*B))^2) ≤ k/4 := by
      change n*(18*(t/(256*n)/(2*B))^2) ≤ k/4
      field_simp
      nlinarith only [hs, sq_nonneg t]
    linarith
  · change t/8192 ≤ t/(256*n)/16*n/2
    exact le_of_eq (by field_simp; ring)

/-- For every vector space in this family with at least eight elements,
    the same finite game forces the outcome factor times the square root
    of the total action count, at every horizon up to the linear cap. -/
def product_lower_stmt : Prop := ∀ (R : Type) [Fintype R] [DecidableEq R],
    8 ≤ size (Label R) → Local (family R) ∧
    size (Moves R) = 2 * 2 ^ Fintype.card R ∧
    size (Outcome R) = 2 + 8 * (size (Label R) * 2 ^ Fintype.card (Label R)) ∧
    ∀ n : ℕ, 0 < n → ∀ f, Play (family R) n f →
    ∃ (y : Fin n → Outcome R) (a : Moves R),
      target (size (Moves R)) (size (Outcome R)) (n:ℝ) / 8192 ≤ f (a,y)

theorem product_lower : product_lower_stmt := by
  intro R fr dr hk
  obtain ⟨_,ho,ha,hb,hl⟩ := volume R
  refine ⟨family_local R,by rw [ha,hl],by rw [ho,hb],?_⟩
  intro n hn f hf
  have b1 : 1 ≤ size (Block R) := by
    unfold size
    exact_mod_cast (Fintype.card_pos (α := Block R))
  obtain ⟨ρ,hρ,ht⟩ := calibrate hk b1 (show 0 < (n:ℝ) by exact_mod_cast hn)
  obtain ⟨y,a,l⟩ := testing_lower (packed R ρ) hρ f hf
  rw [ha,ho]
  exact ⟨y,a,ht.trans l⟩

/-- The upper guarantee and a concrete obstruction in the very same
    model of feedback-only play. The lower family is a sequence of
    cardinalities. Intermediate sizes are a separate question. -/
def action_exponent_stmt : Prop :=
    (∀ {A Y S : Type} [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y] [Fintype S]
      {G : Game A Y S}, Local G → 1 < size A → ∀ n : ℕ, 0 < n →
      ∃ f, Play G n f ∧ ∀ (y : Fin n → Y) (a : A),
        f (a,y) ≤ min (n:ℝ) (64*size Y * Real.sqrt (size A * (n:ℝ) * Real.log (size A)))) ∧
    (∀ d : ℕ, 3 ≤ d →
      size (Moves (Fin d)) = 2*2^d ∧
      size (Outcome (Fin d)) = 2+8*((2:ℝ)^d * 2 ^ (2^d : ℕ)) ∧
      Local (family (Fin d)) ∧
      ∀ n : ℕ, 0 < n → ∀ f, Play (family (Fin d)) n f →
      ∃ (y : Fin n → Outcome (Fin d)) (a : Moves (Fin d)),
        target (size (Moves (Fin d))) (size (Outcome (Fin d))) (n:ℝ) / 8192 ≤ f (a,y))

theorem action_exponent : action_exponent_stmt := by
  refine ⟨regret_upper,?_⟩
  intro d hd
  obtain ⟨_,_,_,_,h⟩ := volume (Fin d)
  rw [Fintype.card_fin] at h
  have k : (8 : ℝ) ≤ size (Label (Fin d)) := by
    rw [h]
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans
      (pow_le_pow_right₀ (by norm_num) hd)
  obtain ⟨locality,hk,hm,lower⟩ := product_lower (Fin d) k
  have card : Fintype.card (Label (Fin d)) = 2^d := by
    unfold size at h
    exact_mod_cast h
  rw [Fintype.card_fin] at hk
  rw [h,card] at hm
  exact ⟨hk,hm,locality,lower⟩

end

end Monitoring

-- Public statement comparisons and dependency reports.
example : Monitoring.av_mono_stmt := Monitoring.av_mono
#print axioms Monitoring.av_mono
example : Monitoring.av_pos_stmt := Monitoring.av_pos
#print axioms Monitoring.av_pos
example : Monitoring.av_add_stmt := Monitoring.av_add
#print axioms Monitoring.av_add
example : Monitoring.av_sub_stmt := Monitoring.av_sub
#print axioms Monitoring.av_sub
example : Monitoring.av_scale_stmt := Monitoring.av_scale
#print axioms Monitoring.av_scale
example : Monitoring.av_const_stmt := Monitoring.av_const
#print axioms Monitoring.av_const
example : Monitoring.av_sum_stmt := Monitoring.av_sum
#print axioms Monitoring.av_sum
example : Monitoring.size_pos_stmt := Monitoring.size_pos
#print axioms Monitoring.size_pos
example : Monitoring.push_av_stmt := Monitoring.push_av
#print axioms Monitoring.push_av
example : Monitoring.part_mono_stmt := Monitoring.part_mono
#print axioms Monitoring.part_mono
example : Monitoring.part_inside_stmt := Monitoring.part_inside
#print axioms Monitoring.part_inside
example : Monitoring.compress_stmt := Monitoring.compress
#print axioms Monitoring.compress
example : Monitoring.variation_nonneg_stmt := Monitoring.variation_nonneg
#print axioms Monitoring.variation_nonneg
example : Monitoring.variation_le_stmt := Monitoring.variation_le
#print axioms Monitoring.variation_le
example : Monitoring.variation_av_stmt := Monitoring.variation_av
#print axioms Monitoring.variation_av
example : Monitoring.edge_bound_stmt := Monitoring.edge_bound
#print axioms Monitoring.edge_bound
example : Monitoring.diff_ray_stmt := Monitoring.diff_ray
#print axioms Monitoring.diff_ray
example : Monitoring.preserve_stmt := Monitoring.preserve
#print axioms Monitoring.preserve
example : Monitoring.boundary_stmt := Monitoring.boundary
#print axioms Monitoring.boundary
example : Monitoring.visible_descent_stmt := Monitoring.visible_descent
#print axioms Monitoring.visible_descent
example : Monitoring.two_squares_stmt := Monitoring.two_squares
#print axioms Monitoring.two_squares
example : Monitoring.budget_pos_stmt := Monitoring.budget_pos
#print axioms Monitoring.budget_pos
example : Monitoring.budget_step_stmt := Monitoring.budget_step
#print axioms Monitoring.budget_step
example : Monitoring.budget_cap_stmt := Monitoring.budget_cap
#print axioms Monitoring.budget_cap
example : Monitoring.climb_stmt := Monitoring.climb
#print axioms Monitoring.climb
example : Monitoring.width_le_stmt := Monitoring.width_le
#print axioms Monitoring.width_le
example : Monitoring.row_step_stmt := Monitoring.row_step
#print axioms Monitoring.row_step
example : Monitoring.tilt_step_stmt := Monitoring.tilt_step
#print axioms Monitoring.tilt_step
example : Monitoring.tilt_improve_stmt := Monitoring.tilt_improve
#print axioms Monitoring.tilt_improve
example : Monitoring.energy_rise_stmt := Monitoring.energy_rise
#print axioms Monitoring.energy_rise
example : Monitoring.energy_cap_stmt := Monitoring.energy_cap
#print axioms Monitoring.energy_cap
example : Monitoring.next_edge_stmt := Monitoring.next_edge
#print axioms Monitoring.next_edge
example : Monitoring.ratio_inc_stmt := Monitoring.ratio_inc
#print axioms Monitoring.ratio_inc
example : Monitoring.priced_comparison_stmt := Monitoring.priced_comparison
#print axioms Monitoring.priced_comparison
example : Monitoring.sign_gain_stmt := Monitoring.sign_gain
#print axioms Monitoring.sign_gain
example : Monitoring.payout_pos_stmt := Monitoring.payout_pos
#print axioms Monitoring.payout_pos
example : Monitoring.payout_bound_stmt := Monitoring.payout_bound
#print axioms Monitoring.payout_bound
example : Monitoring.payout_gain_stmt := Monitoring.payout_gain
#print axioms Monitoring.payout_gain
example : Monitoring.unit_le_stmt := Monitoring.unit_le
#print axioms Monitoring.unit_le
example : Monitoring.capital_pos_stmt := Monitoring.capital_pos
#print axioms Monitoring.capital_pos
example : Monitoring.mixed_av_stmt := Monitoring.mixed_av
#print axioms Monitoring.mixed_av
example : Monitoring.capital_log_stmt := Monitoring.capital_log
#print axioms Monitoring.capital_log
example : Monitoring.observe_gain_stmt := Monitoring.observe_gain
#print axioms Monitoring.observe_gain
example : Monitoring.split_law_stmt := Monitoring.split_law
#print axioms Monitoring.split_law
example : Monitoring.av_div_stmt := Monitoring.av_div
#print axioms Monitoring.av_div
example : Monitoring.ratio_average_stmt := Monitoring.ratio_average
#print axioms Monitoring.ratio_average
example : Monitoring.price_sum_stmt := Monitoring.price_sum
#print axioms Monitoring.price_sum
example : Monitoring.play_charge_stmt := Monitoring.play_charge
#print axioms Monitoring.play_charge
example : Monitoring.game_average_stmt := Monitoring.game_average
#print axioms Monitoring.game_average
example : Monitoring.one_round_stmt := Monitoring.one_round
#print axioms Monitoring.one_round
example : Monitoring.challenge_stmt := Monitoring.challenge
#print axioms Monitoring.challenge
example : Monitoring.excess_sq_stmt := Monitoring.excess_sq
#print axioms Monitoring.excess_sq
example : Monitoring.excess_add_stmt := Monitoring.excess_add
#print axioms Monitoring.excess_add
example : Monitoring.mixture_trace_stmt := Monitoring.mixture_trace
#print axioms Monitoring.mixture_trace
example : Monitoring.finite_mixture_stmt := Monitoring.finite_mixture
#print axioms Monitoring.finite_mixture
example : Monitoring.transfer_stmt := Monitoring.transfer
#print axioms Monitoring.transfer
example : Monitoring.play_cap_stmt := Monitoring.play_cap
#print axioms Monitoring.play_cap
example : Monitoring.play_transfer_stmt := Monitoring.play_transfer
#print axioms Monitoring.play_transfer
example : Monitoring.forecaster_stmt := Monitoring.forecaster
#print axioms Monitoring.forecaster
example : Monitoring.tuned_stmt := Monitoring.tuned
#print axioms Monitoring.tuned
example : Monitoring.regret_upper_stmt := Monitoring.regret_upper
#print axioms Monitoring.regret_upper
example : Monitoring.J_pair_stmt := Monitoring.J_pair
#print axioms Monitoring.J_pair
example : Monitoring.J_av_stmt := Monitoring.J_av
#print axioms Monitoring.J_av
example : Monitoring.J_jensen_stmt := Monitoring.J_jensen
#print axioms Monitoring.J_jensen
example : Monitoring.J_shift_stmt := Monitoring.J_shift
#print axioms Monitoring.J_shift
example : Monitoring.indicator_total_stmt := Monitoring.indicator_total
#print axioms Monitoring.indicator_total
example : Monitoring.iid_mix_stmt := Monitoring.iid_mix
#print axioms Monitoring.iid_mix
example : Monitoring.iid_bonus_stmt := Monitoring.iid_bonus
#print axioms Monitoring.iid_bonus
example : Monitoring.iid_act_stmt := Monitoring.iid_act
#print axioms Monitoring.iid_act
example : Monitoring.iid_witness_stmt := Monitoring.iid_witness
#print axioms Monitoring.iid_witness
example : Monitoring.shares_mix_stmt := Monitoring.shares_mix
#print axioms Monitoring.shares_mix
example : Monitoring.branch_share_stmt := Monitoring.branch_share
#print axioms Monitoring.branch_share
example : Monitoring.shares_act_stmt := Monitoring.shares_act
#print axioms Monitoring.shares_act
example : Monitoring.testing_stmt := Monitoring.testing
#print axioms Monitoring.testing
example : Monitoring.testing_lower_stmt := Monitoring.testing_lower
#print axioms Monitoring.testing_lower
example : Monitoring.bit_one_stmt := Monitoring.bit_one
#print axioms Monitoring.bit_one
example : Monitoring.tag_sub_stmt := Monitoring.tag_sub
#print axioms Monitoring.tag_sub
example : Monitoring.tag_nonzero_stmt := Monitoring.tag_nonzero
#print axioms Monitoring.tag_nonzero
example : Monitoring.tag_split_stmt := Monitoring.tag_split
#print axioms Monitoring.tag_split
example : Monitoring.tag_sum_stmt := Monitoring.tag_sum
#print axioms Monitoring.tag_sum
example : Monitoring.flip_twice_stmt := Monitoring.flip_twice
#print axioms Monitoring.flip_twice
example : Monitoring.bit_unit_stmt := Monitoring.bit_unit
#print axioms Monitoring.bit_unit
example : Monitoring.guard_compare_stmt := Monitoring.guard_compare
#print axioms Monitoring.guard_compare
example : Monitoring.guard_separates_stmt := Monitoring.guard_separates
#print axioms Monitoring.guard_separates
example : Monitoring.arm_price_stmt := Monitoring.arm_price
#print axioms Monitoring.arm_price
example : Monitoring.family_observe_stmt := Monitoring.family_observe
#print axioms Monitoring.family_observe
example : Monitoring.volume_stmt := Monitoring.volume
#print axioms Monitoring.volume
example : Monitoring.ordinary_sum_stmt := Monitoring.ordinary_sum
#print axioms Monitoring.ordinary_sum
example : Monitoring.twin_index_stmt := Monitoring.twin_index
#print axioms Monitoring.twin_index
example : Monitoring.twins_stmt := Monitoring.twins
#print axioms Monitoring.twins
example : Monitoring.private_sum_stmt := Monitoring.private_sum
#print axioms Monitoring.private_sum
example : Monitoring.private_loss_stmt := Monitoring.private_loss
#print axioms Monitoring.private_loss
example : Monitoring.telescopes_stmt := Monitoring.telescopes
#print axioms Monitoring.telescopes
example : Monitoring.ordinary_report_stmt := Monitoring.ordinary_report
#print axioms Monitoring.ordinary_report
example : Monitoring.ordinary_channel_stmt := Monitoring.ordinary_channel
#print axioms Monitoring.ordinary_channel
example : Monitoring.public_loss_stmt := Monitoring.public_loss
#print axioms Monitoring.public_loss
example : Monitoring.ordinary_gap_stmt := Monitoring.ordinary_gap
#print axioms Monitoring.ordinary_gap
example : Monitoring.base_unique_stmt := Monitoring.base_unique
#print axioms Monitoring.base_unique
example : Monitoring.strict_perturb_stmt := Monitoring.strict_perturb
#print axioms Monitoring.strict_perturb
example : Monitoring.guard_witness_stmt := Monitoring.guard_witness
#print axioms Monitoring.guard_witness
example : Monitoring.zeros_strict_stmt := Monitoring.zeros_strict
#print axioms Monitoring.zeros_strict
example : Monitoring.family_local_stmt := Monitoring.family_local
#print axioms Monitoring.family_local
example : Monitoring.compound_av_stmt := Monitoring.compound_av
#print axioms Monitoring.compound_av
example : Monitoring.experiment_gap_stmt := Monitoring.experiment_gap
#print axioms Monitoring.experiment_gap
example : Monitoring.experiment_channel_stmt := Monitoring.experiment_channel
#print axioms Monitoring.experiment_channel
example : Monitoring.end_variance_stmt := Monitoring.end_variance
#print axioms Monitoring.end_variance
example : Monitoring.experiment_test_stmt := Monitoring.experiment_test
#print axioms Monitoring.experiment_test
example : Monitoring.calibrate_stmt := Monitoring.calibrate
#print axioms Monitoring.calibrate
example : Monitoring.product_lower_stmt := Monitoring.product_lower
#print axioms Monitoring.product_lower
example : Monitoring.action_exponent_stmt := Monitoring.action_exponent
#print axioms Monitoring.action_exponent

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
namespace FrontierRL.Agnostic
noncomputable section

/- The prefix construction. Masses on a branch can be zero. -/
def overlap (x y : ℝ) := 2*x*y/(x+y)

def acceptEnd (x y b : ℝ) := (min x y-b)/(y-b)

theorem overlapBounds (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ overlap x y ∧ overlap x y ≤ 2*min x y ∧
    overlap x y ≤ Real.sqrt x * Real.sqrt y := by
  unfold overlap
  refine ⟨by positivity,?_⟩
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h|h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0,hy0]
  constructor
  · rw [div_le_iff₀ h]
    rcases le_total x y with e|e
    · rw [min_eq_left e]; nlinarith [sq_nonneg x]
    rw [min_eq_right e]; nlinarith [sq_nonneg y]
  · rw [div_le_iff₀ h]
    have step : 2*(Real.sqrt x * Real.sqrt y) ≤ x+y := by
      nlinarith [sq_nonneg (Real.sqrt x-Real.sqrt y),Real.sq_sqrt hx,Real.sq_sqrt hy]
    have m := mul_le_mul_of_nonneg_left step
      (mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
    have hs : (Real.sqrt x * Real.sqrt y)^2 = x*y := by
      rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith

theorem backwardSelection (x y b : ℝ) (_hb : 0 ≤ b) (h : b ≤ min x y) :
    acceptEnd x y b ∈ Set.Icc (0:ℝ) 1 ∧
    (y-b)*acceptEnd x y b = min x y-b ∧
    b + (y-b)*acceptEnd x y b = min x y := by
  have hn : 0 ≤ y-b := sub_nonneg.mpr (h.trans (min_le_right x y))
  have he : (y-b)*acceptEnd x y b = min x y-b := by
    unfold acceptEnd
    rcases eq_or_lt_of_le hn with z|z
    · rw [← z,zero_mul]
      linarith [min_le_right x y]
    field_simp
  refine ⟨⟨div_nonneg (sub_nonneg.mpr h) hn,?_⟩,he,by linarith⟩
  rcases eq_or_lt_of_le hn with z|z
  · simp [acceptEnd,← z]
  exact (div_le_iff₀ z).mpr (by linarith [min_le_right x y])

theorem minFlow {A : Type} [Fintype A] (x y : ℝ) (p q : A → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    ∑ a, min (x*p a) (y*q a) ≤ min x y := by
  apply le_min
  · refine le_trans (Finset.sum_le_sum (fun a _ => min_le_left (x*p a) (y*q a))) ?_
    rw [← Finset.mul_sum,hp,mul_one]
  refine le_trans (Finset.sum_le_sum (fun a _ => min_le_right (x*p a) (y*q a))) ?_
  rw [← Finset.mul_sum,hq,mul_one]

theorem ratioOnly {A : Type} [Fintype A] (x y : ℝ) (p q : A → ℝ) (hy : 0 < y) :
    (∑ a, min (x*p a) (y*q a))/y = ∑ a, min (x/y*p a) (q a) := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  have e : x*p a/y=x/y*p a := by ring
  rw [← div_eq_mul_inv,← min_div_div_right hy.le,e,mul_div_cancel_left₀ _ hy.ne']

theorem tangentBound (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*t*(Real.sqrt x * Real.sqrt y) - 2*t^2*(x+y) ≤ overlap x y := by
  unfold overlap
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h|h
  · have x0 : x = 0 := by linarith
    have y0 : y = 0 := by linarith
    simp [x0,y0]
  rw [le_div_iff₀ h]
  have hs : (Real.sqrt x * Real.sqrt y)^2 = x*y := by
    rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith [sq_nonneg (t*(x+y)-Real.sqrt x*Real.sqrt y)]

theorem harmonicChildren {A : Type} [Fintype A] (x y d : ℝ) (X Y : A → ℝ)
    (hX : ∀ a, 0 ≤ X a) (hY : ∀ a, 0 ≤ Y a)
    (sx : ∑ a, X a = x) (sy : ∑ a, Y a = y)
    (aff : ∑ a, Real.sqrt (X a)*Real.sqrt (Y a) =
       Real.sqrt x * Real.sqrt y*(1-d)) :
    overlap x y * (1-d)^2 ≤ ∑ a, overlap (X a) (Y a) := by
  have hx : 0 ≤ x := sx ▸ Finset.sum_nonneg fun a _ => hX a
  have hy : 0 ≤ y := sy ▸ Finset.sum_nonneg fun a _ => hY a
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h|h
  · simp only [overlap,← h,div_zero,zero_mul]
    exact Finset.sum_nonneg fun a _ => (overlapBounds _ _ (hX a) (hY a)).1
  let t := Real.sqrt x * Real.sqrt y * (1-d)/(x+y)
  have f := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    tangentBound _ _ t (hX a) (hY a)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,aff,
     Finset.sum_add_distrib,sx,sy] at f
  apply le_trans _ f
  dsimp [t,overlap]
  apply le_of_eq
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hx, Real.sq_sqrt hy]
  ring

theorem prefixLocal (x y d s m : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s)
    (h : overlap x y * (1-d)^2 ≤ m) :
    s*overlap x y - s*(1-d)*m ≤ 6*(s*min x y*d) := by
  obtain ⟨h0,h1,_⟩ := overlapBounds x y hx hy
  have a : 0 ≤ 1-d := sub_nonneg.mpr hd.2
  have r : 1-(1-d)^3 ≤ 3*d := by
    nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 3-d by linarith [hd.2])]
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hs a),
    mul_le_mul_of_nonneg_left r (mul_nonneg hs h0),
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hs hd.1)]

/- The first balance identity below equates mass on children and parents. -/
def rootMass (x y : ℝ) := Real.sqrt x * Real.sqrt y

def trajectoryLoss {T : Type} [Fintype T] (x y : T → ℝ) :=
  1 - ∑ t, rootMass (x t) (y t)

theorem endpointBalance {N : Type} [Fintype N] (c b s d : N → ℝ)
    (flow : (∑ h, c h*(1-s h)) = ∑ h, b h*(1-s h*(1-d h))) :
    (∑ h, (c h-b h)*(1-s h*(1-d h))) = ∑ h, s h*c h*d h := by
  have a (h : N) : (c h-b h)*(1-s h*(1-d h)) =
      c h*(1-s h) - b h*(1-s h*(1-d h)) + s h*c h*d h := by ring
  simp_rw [a]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,flow,sub_self,zero_add]

theorem endpointsNormalize {N : Type} [Fintype N] (c b : N → ℝ)
    (roots : (∑ h, c h) = 1+∑ h, b h) : (∑ h, (c h-b h)) = 1 := by
  rw [Finset.sum_sub_distrib,roots]
  ring

theorem boundTerminalHarmonic {T : Type} [Fintype T] (p q s m : T → ℝ)
    (hs : ∀ t, s t ≤ 1)
    (hm : ∀ t, m t ∈ Set.Icc (0:ℝ) (rootMass (p t) (q t))) :
    trajectoryLoss p q ≤ 1-∑ t, s t*m t := by
  unfold trajectoryLoss
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro t _
  exact le_trans (mul_le_of_le_one_left (hm t).1 (hs t)) (hm t).2

theorem lowerOverlapFlow {N T : Type} [Fintype N] [Fintype T]
    (p q st mt : T → ℝ) (s d c b m mc : N → ℝ)
    (hs : ∀ t, st t ≤ 1)
    (hm : ∀ t, mt t ∈ Set.Icc (0:ℝ) (rootMass (p t) (q t)))
    (flow : (∑ h, c h*(1-s h)) = ∑ h, b h*(1-s h*(1-d h)))
    (incidence : (∑ h, (s h*m h-s h*(1-d h)*mc h)) = 1-∑ t, st t*mt t)
    (localBound : ∀ h, s h*m h - s h*(1-d h)*mc h ≤ 6*(s h*c h*d h)) :
    trajectoryLoss p q ≤ 6*∑ h, (c h-b h)*(1-s h*(1-d h)) := by
  rw [endpointBalance c b s d flow,Finset.mul_sum]
  refine (boundTerminalHarmonic p q st mt hs hm).trans ?_
  rw [← incidence]
  exact Finset.sum_le_sum fun h _ => localBound h

theorem oneSideDefect (p q f : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : f ∈ Set.Icc (0:ℝ) 1) :
    p*f ≤ 2*rootMass p q*f + (p+q-2*rootMass p q) := by
  have u : 0 ≤ p+q-2*rootMass p q := by
    unfold rootMass
    nlinarith [sq_nonneg (Real.sqrt p-Real.sqrt q), Real.sq_sqrt hp, Real.sq_sqrt hq]
  linarith [mul_nonneg hq hf.1, mul_le_of_le_one_right u hf.2]

theorem transferLabels {T : Type} [Fintype T] (p q g : T → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (pp : ∑ t, p t = 1) (qq : ∑ t, q t = 1)
    (hg : ∀ t, g t ∈ Set.Icc (0:ℝ) 1)
    (aug : 1-(∑ t, rootMass (p t) (q t)*g t) ≤ 2*trajectoryLoss p q) :
    ∑ t, p t*(1-g t) ≤ 4*trajectoryLoss p q := by
  have r (t : T) : p t*(1-g t) ≤ (p t+q t) - 2*(rootMass (p t) (q t)*g t) := by
    have h := oneSideDefect _ _ (1-g t) (hp t) (hq t)
      ⟨sub_nonneg.mpr (hg t).2,sub_le_self _ (hg t).1⟩
    linarith
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => r i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,pp,qq,← Finset.mul_sum] at bound
  linarith

theorem doubledAffinity {N T : Type} [Fintype N] [Fintype T]
    (p q g : T → ℝ) (s d f : N → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ i, 0 ≤ d i)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (clean : (∑ i, f i*d i) = trajectoryLoss p q)
    (extra : (∑ i, s i*f i*(1-(1-d i)^2)) = 1-∑ t, rootMass (p t) (q t)*g t) :
    1-(∑ t, rootMass (p t) (q t)*g t) ≤ 2*trajectoryLoss p q := by
  rw [← extra,← clean, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 := mul_nonneg (mul_nonneg (hs i).1 (hf i)) (sq_nonneg (d i))
  have h2 := mul_nonneg (sub_nonneg.mpr (hs i).2) (mul_nonneg (hf i) (hd i))
  linarith

theorem upperOverlapFlow {N T : Type} [Fintype N] [Fintype T]
    (p q g : T → ℝ) (s d c b x : N → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (pp : ∑ t, p t = 1) (qq : ∑ t, q t = 1)
    (hg : ∀ t, g t ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, c i ≤ x i) (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 0 ≤ d i)
    (flow : (∑ h, c h*(1-s h)) = ∑ h, b h*(1-s h*(1-d h)))
    (tel : (∑ i, s i*x i*d i) = ∑ t, p t*(1-g t))
    (aug : 1-(∑ t, rootMass (p t) (q t)*g t) ≤ 2*trajectoryLoss p q) :
    ∑ h, (c h-b h)*(1-s h*(1-d h)) ≤ 4*trajectoryLoss p q := by
  rw [endpointBalance c b s d flow]
  refine le_trans ?_ (transferLabels _ _ _ hp hq pp qq hg aug)
  rw [← tel]
  apply Finset.sum_le_sum
  exact fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc i) (hs i)) (hd i)

/- Antisymmetric test on whole tuples, including zeros. -/
def contrast (p q : ℝ) := (Real.sqrt p - Real.sqrt q)/(Real.sqrt p + Real.sqrt q)

def defect {X : Type} [Fintype X] (p q : X → ℝ) :=
  (∑ x, (Real.sqrt (p x) - Real.sqrt (q x))^2) / 2

def loss {X : Type} [Fintype X] (p f : X → ℝ) := ∑ x, p x * f x

theorem contrastFlip (p q : ℝ) : contrast q p = -contrast p q := by
  unfold contrast
  rw [add_comm (Real.sqrt q),← neg_div,neg_sub]

theorem coordinateContrast (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    contrast p q ∈ Set.Icc (-1:ℝ) 1 ∧
    (p-q)*contrast p q = (Real.sqrt p-Real.sqrt q)^2 ∧
    (p+q)*(contrast p q)^2 ≤ (Real.sqrt p-Real.sqrt q)^2 := by
  have a := Real.sqrt_nonneg p
  have b := Real.sqrt_nonneg q
  have c : p-q = (Real.sqrt p+Real.sqrt q)*(Real.sqrt p-Real.sqrt q) := by
    nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq]
  unfold contrast
  rcases eq_or_lt_of_le (add_nonneg a b) with e|e
  · have x : Real.sqrt p = 0 := by linarith
    have y : Real.sqrt q = 0 := by linarith
    simp [x,y]
  refine ⟨⟨(le_div_iff₀ e).mpr (by linarith),(div_le_iff₀ e).mpr (by linarith)⟩,?_,?_⟩
  · rw [c]
    field_simp
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos e 2)]
  rw [mul_comm (p+q)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq,mul_nonneg a b]

theorem transferRoot (p r u : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    p*u-r*u ≤ p*u^2/4+5*(Real.sqrt p-Real.sqrt r)^2 ∧
    r*u^2 ≤ 2*p*u^2+2*(Real.sqrt p-Real.sqrt r)^2 := by
  let t := Real.sqrt p - Real.sqrt r
  have shift : r = p-2*Real.sqrt p*t+t^2 := by
    unfold t
    nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hr]
  have sq : (Real.sqrt p*u)^2 = p*u^2 := by rw [mul_pow,Real.sq_sqrt hp]
  have unit : u^2 ≤ 1 := by nlinarith [hu.1,hu.2]
  constructor
  · have e := sq_nonneg ((Real.sqrt p*u)/2-2*t)
    have a := mul_nonneg (sq_nonneg t) (show 0 ≤ 1+u by linarith [hu.1])
    change _ ≤ _ + 5*t^2
    rw [shift]
    linarith
  have e : r ≤ 2*p+2*t^2 := by nlinarith [sq_nonneg (Real.sqrt p+t),Real.sq_sqrt hp]
  change _ ≤ _ + 2*t^2
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg u),
    mul_le_mul_of_nonneg_left unit (sq_nonneg t)]

def meanSquare {X : Type} [Fintype X] (p f : X → ℝ) := ∑ x, p x*(f x)^2

theorem endpointContrast {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    let u := fun i => contrast (p i) (q i)
    loss p u - loss q u = 2*defect p q ∧
    meanSquare p u + meanSquare q u ≤ 2*defect p q := by
  let u := fun i => contrast (p i) (q i)
  have h (i : X) := coordinateContrast _ _ (hp i) (hq i)
  dsimp only [loss, meanSquare,defect]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have m : ∀ i, (p i*u i-q i*u i)=(Real.sqrt (p i)-Real.sqrt (q i))^2 := by
    intro i
    rw [← sub_mul]
    exact (h i).2.1
  constructor
  · rw [Finset.sum_congr rfl (fun i _ => m i)]
    ring
  rw [show ∀ a : ℝ, 2*(a/2)=a from fun a => by ring]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [← add_mul]
  exact (h i).2.2

theorem changeScore {X : Type} [Fintype X] (p r u : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ i, u i ∈ Set.Icc (-1:ℝ) 1) :
    loss p u - loss r u ≤ meanSquare p u/4 + 10*defect p r ∧
    meanSquare r u ≤ 2*meanSquare p u + 4*defect p r := by
  have h (i : X) := transferRoot _ _ _ (hp i) (hr i) (hu i)
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).1
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2
  simp_rw [div_eq_mul_inv,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum] at a
  simp_rw [mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at b
  unfold loss meanSquare defect
  constructor <;> linarith

theorem comparisonBound {X : Type} [Fintype X] (p q r : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i) :
    let u := fun i => contrast (p i) (q i)
    defect p q/2 - 10*defect p r ≤ loss r u - (loss p u + loss q u)/2 ∧
    2*meanSquare r u + (meanSquare p u + meanSquare q u) ≤ 10*defect p q+8*defect p r := by
  let u := fun i => contrast (p i) (q i)
  obtain ⟨a,b⟩ := endpointContrast p q hp hq
  have g : ∀ i, u i ∈ Set.Icc (-1:ℝ) 1 :=
    fun i => (coordinateContrast _ _ (hp i) (hq i)).1
  obtain ⟨c,d⟩ := changeScore p r u hp hr g
  have e : 0 ≤ meanSquare q u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)
  dsimp only [u] at c d e
  constructor <;> linarith

def blend {A : Type} (p q : A → ℝ) (a : A) := (p a + q a)/2

theorem blendSum {A : Type} [Fintype A] (p q : A → ℝ)
    (p1 : ∑ i, p i = 1) (q1 : ∑ i, q i = 1) : ∑ i, blend p q i = 1 := by
  simp_rw [blend,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,p1,q1]
  norm_num

theorem blendMean {A : Type} [Fintype A] (p q u : A → ℝ) :
    loss (blend p q) u = (loss p u + loss q u)/2 := by
  unfold loss
  rw [← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by unfold blend; ring

theorem independentMean {A : Type} [Fintype A] (r m u : A → ℝ)
    (r1 : ∑ i, r i = 1) (m1 : ∑ i, m i = 1) :
    (∑ i, ∑ j, r i*m j*(u i-u j)) = loss r u-loss m u := by
  have t (i j : A) :
      r i*m j*(u i-u j) = r i*u i*m j - r i*(m j*u j) := by ring
  unfold loss
  simp_rw [t,Finset.sum_sub_distrib,← Finset.mul_sum,m1,mul_one,← Finset.sum_mul,r1,one_mul]

theorem independentSquare {A : Type} [Fintype A] (r m u : A → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hm : ∀ i, 0 ≤ m i)
    (r1 : ∑ i, r i = 1) (m1 : ∑ i, m i = 1) :
    (∑ i, ∑ j, r i*m j*(u i-u j)^2) ≤
    2*meanSquare r u+2*meanSquare m u := by
  have t (i j : A) : r i*m j*(u i-u j)^2 ≤
      2*((r i*(u i)^2)*m j) + 2*(r i*(m j*(u j)^2)) := by
    linarith [mul_nonneg (mul_nonneg (hr i) (hm j)) (sq_nonneg (u i+u j))]
  have e := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => t i j))
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,m1,mul_one,← Finset.sum_mul,r1,one_mul] at e
  exact e

theorem cleanMoments {A : Type} [Fintype A] (p q r : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i)
    (p1 : ∑ i, p i = 1) (q1 : ∑ i, q i = 1) (r1 : ∑ i, r i = 1) :
    let u := fun i => contrast (p i) (q i)
    let z := fun i j => u i - u j
    (∀ i j, |z i j| ≤ 2) ∧
    defect p q/2-10*defect p r ≤ (∑ i, ∑ j, r i * blend p q j * z i j) ∧
    (∑ i, ∑ j, r i * blend p q j * (z i j)^2) ≤ 10*defect p q+8*defect p r := by
  let u := fun i => contrast (p i) (q i)
  obtain ⟨c,d⟩ := comparisonBound p q r hp hq hr
  have m1 := blendSum p q p1 q1
  have hm : ∀ i, 0 ≤ blend p q i := fun i => div_nonneg (add_nonneg (hp i) (hq i)) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · intro i j
    have a := (coordinateContrast _ _ (hp i) (hq i)).1
    have b := (coordinateContrast _ _ (hp j) (hq j)).1
    apply abs_le.mpr
    constructor <;> linarith [a.1,a.2,b.1,b.2]
  · rw [independentMean _ _ _ r1 m1,blendMean]
    exact c
  refine le_trans (independentSquare r _ u hr hm r1 m1) ?_
  have e : meanSquare (blend p q) u = (meanSquare p u + meanSquare q u)/2 :=
    blendMean p q (fun i => (u i)^2)
  rw [e]
  change 2*meanSquare r u + (meanSquare p u + meanSquare q u) ≤ _ at d
  linarith

theorem penalizedStep (g : ℝ) : Real.exp g * (1-g) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-g)) (Real.exp_pos g).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith

def retained (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) : Prop := ∀ j ≤ t, z j < limit

def stopped (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) : ℝ := by
  classical
  exact if retained limit z t then z t else limit

def live (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) (v : ℝ) : ℝ := by
  classical
  exact if retained limit z t then v else 0

theorem stepOnPath (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) :
    stopped limit z (t+1) - stopped limit z t ≤
    live limit z t (z (t+1)) - live limit z t (z t) := by
  classical
  by_cases ht : retained limit z t
  · by_cases h : retained limit z (t+1)
    · simp [live, stopped, ht, h]
    have ge : limit ≤ z (t+1) := by
      by_contra! lo
      apply h
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with he|h'
      · rwa [he]
      exact ht j (Nat.le_of_lt_succ h')
    simp [live, stopped, ht, h, ge]
  · have h : ¬retained limit z (t+1) :=
      fun hn => ht fun j hj => hn j (hj.trans (Nat.le_succ _))
    simp [live, stopped, ht, h]

theorem stepInMean {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (limit : ℝ) (z : Ω → ℕ → ℝ) (t : ℕ)
    (h : (∑ a, p a * live limit (z a) t (z a (t+1))) ≤
      ∑ a, p a * live limit (z a) t (z a t)) :
    (∑ a, p a * stopped limit (z a) (t+1)) ≤ ∑ a, p a * stopped limit (z a) t := by
  have s := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (stepOnPath limit (z i) t) (hp i))
  simp only [mul_sub,Finset.sum_sub_distrib] at s
  linarith

theorem stoppedBound {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (limit : ℝ) (z : Ω → ℕ → ℝ)
    (hinit : ∀ a, z a 0 = 1)
    (h : ∀ t, (∑ a, p a * live limit (z a) t (z a (t+1))) ≤
      ∑ a, p a * live limit (z a) t (z a t)) (n : ℕ) :
    ∑ a, p a * stopped limit (z a) n ≤ 1 := by
  classical
  induction n with
  | zero =>
    conv_rhs => rw [← hn]
    apply Finset.sum_le_sum
    intro a _
    have a1 : stopped limit (z a) 0 ≤ 1 := by
      by_cases h1 : 1 < limit
      · have he : retained limit (z a) 0 := by simp [retained, hinit,h1]
        simp [stopped,he,hinit]
      · have he : ¬retained limit (z a) 0 := fun hg => h1 (by simpa [hinit] using hg 0 le_rfl)
        simpa [stopped,he] using le_of_not_gt h1
    exact (mul_le_mul_of_nonneg_left a1 (hp a)).trans (by simp)
  | succ n ih => exact (stepInMean p hp limit z n (h n)).trans ih

def crossed (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) : ℝ := by
  classical
  exact if retained limit z t then 0 else 1

theorem crossingProbability {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (limit : ℝ) (hl : 0 < limit) (z : Ω → ℕ → ℝ)
    (hz : ∀ a t, 0 ≤ z a t) (hinit : ∀ a, z a 0 = 1)
    (h : ∀ t, (∑ a, p a * live limit (z a) t (z a (t+1))) ≤
      ∑ a, p a * live limit (z a) t (z a t)) (n : ℕ) :
    ∑ a, p a * crossed limit (z a) n ≤ 1 / limit := by
  classical
  rw [le_div_iff₀ hl, Finset.sum_mul]
  refine le_trans ?_ (stoppedBound p hp hn limit z hinit h n)
  apply Finset.sum_le_sum
  intro a _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp a)
  by_cases e : retained limit (z a) n <;> simp [crossed, stopped, e, hz]

/- Conversion of evidence on learner paths to evidence on expert paths.
   Young's inequality with ratio 22 is close to the best scalar choice. -/

/- The conditional reciprocal process. -/
theorem reciprocalPointwise (x : ℝ) (hx : -(1:ℝ)/2 ≤ x) :
    1/(1+x) ≤ 1-x+2*x^2 := by
  rw [div_le_iff₀ (by linarith : 0 < 1+x)]
  linarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]

theorem reciprocalMean {Y : Type} [Fintype Y] (p z : Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) (t : ℝ)
    (hz : ∀ i, -(1:ℝ)/2 ≤ t*z i) :
    (∑ i, p i * (1/(1+t*z i))) ≤ 1-t*loss p z+2*t^2*meanSquare p z := by
  have h (i : Y) : p i * (1/(1+t*z i)) ≤
      p i-t*(p i*z i)+2*t^2*(p i*(z i)^2) := by
    linarith [mul_le_mul_of_nonneg_left (reciprocalPointwise _ (hz i)) (hp i)]
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,p1,
    ← Finset.mul_sum,← Finset.mul_sum] at b
  exact b

theorem scoreRange (w K t z : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (tune : 8*t*K=w) (hz : |z| ≤ K) :
    -(1:ℝ)/8 ≤ t*z ∧ t*z ≤ 1/8 := by
  obtain ⟨a,b⟩ := abs_le.mp hz
  constructor <;> linarith [hw.2,mul_le_mul_of_nonneg_left a ht,mul_le_mul_of_nonneg_left b ht]

theorem scoreInversion (w K t d v m s : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (tune : 8*t*K=w) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hm : w*d-200*v ≤ m) (hs : s ≤ K*(d+v)) :
    1-t*m+2*t^2*s ≤ 1-t*w*d/2+201*t*v := by
  have e : 2*t^2*K=t*w/4 := by linarith [congrArg (t * ·) tune]
  linarith [mul_le_mul_of_nonneg_left hm ht, mul_le_mul_of_nonneg_left hs (sq_nonneg t),
    mul_nonneg (mul_nonneg ht hw.1) hd,
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hw.2)) hv, mul_nonneg ht hv,
    congrArg (· * (d+v)) e]

theorem reciprocalTest {Y : Type} [Fintype Y] (p z : Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) (w K t d v : ℝ)
    (hw : w ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (tune : 8*t*K=w) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hz : ∀ i, |z i| ≤ K)
    (hm : w*d-200*v ≤ loss p z) (hs : meanSquare p z ≤ K*(d+v)) :
    (∑ i, p i * (1/(1+t*z i))) ≤ 1-t*w*d/2+201*t*v := by
  have h : ∀ i, -(1:ℝ)/2 ≤ t*z i :=
    fun i => by linarith [(scoreRange _ _ _ _ hw ht tune (hz i)).1]
  exact (reciprocalMean p z hp p1 t h).trans
    (scoreInversion w K t d v _ _ hw ht tune hd hv hm hs)

theorem integrateBound {N : Type} [Fintype N] (p d v r : N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) (w t D e : ℝ)
    (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hd : D ≤ 6*loss p d) (hv : loss p v ≤ 4*e)
    (hr : ∀ i, r i ≤ 1-t*w*d i/2+201*t*v i) :
    Real.exp (t*w*D/12-804*t*e)*loss p r ≤ 1 := by
  have h (i : N) :
      p i*r i ≤ p i-(t*w/2)*(p i*d i)+201*t*(p i*v i) := by
    linarith [mul_le_mul_of_nonneg_left (hr i) (hp i)]
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,p1,
    ← Finset.mul_sum,← Finset.mul_sum] at a
  refine le_trans ?_ (penalizedStep (t*w*D/12-804*t*e))
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold loss at *
  linarith [mul_le_mul_of_nonneg_left hd (mul_nonneg ht hw),
    mul_le_mul_of_nonneg_left hv ht]

theorem weightedCancellation {I : Type} [Fintype I] (w : I → ℝ) (a : I → I → ℝ)
    (ha : ∀ i j, a i j = -a j i) :
    ∑ j, ∑ i, w j * w i * a i j = 0 := by
  have e (i j : I) : w i*w j*a j i + w j*w i*a i j = 0 := by
    rw [ha i j]
    ring
  have cancel : (∑ i, ∑ j, (w i*w j*a j i + w j*w i*a i j)) = 0 := by
    simp_rw [e,Finset.sum_const_zero]
  have swap : (∑ i, ∑ j, w j*w i*a i j) = ∑ i, ∑ j, w i*w j*a j i :=
    Finset.sum_comm
  simp_rw [Finset.sum_add_distrib] at cancel
  linarith

theorem martingaleTotal {I : Type} [Fintype I] (w : I → ℝ) (a : I → I → ℝ)
    (t W : ℝ) (hs : ∑ i, w i=W) (hW : 0 < W) (ha : ∀ i j, a i j = -a j i) :
    (∑ j, w j/W * (∑ i, w i * (1+t*a i j))) = W := by
  have h (j : I) : w j/W * (∑ i, w i * (1+t*a i j)) =
      w j + (t/W)*(∑ i, w j * w i * a i j) := by
    have p (i : I) : w i*(1+t*a i j)=w i+t*(w i*a i j) := by ring
    simp_rw [p,Finset.sum_add_distrib,← Finset.mul_sum,hs,mul_assoc (w j),← Finset.mul_sum]
    field_simp
  simp_rw [h,Finset.sum_add_distrib,← Finset.mul_sum,weightedCancellation w a ha,hs,mul_zero,add_zero]

theorem stepPositive (W t z : ℝ) (hW : 0 < W) (h : -(1:ℝ)/8 ≤ t*z) :
    0 < W*(1+t*z) := by exact mul_pos hW (by linarith)

theorem capConversion (m W r e l b n K w t : ℝ)
    (hm : 0 < m) (hW : 0 < W) (hr : 0 < r) (ht : 0 < t) (hw : 0 < w)
    (tune : 8*t*K=w)
    (up : W ≤ r)
    (inv : Real.exp (t*w*l/12-804*t*n*e)/(m*W) ≤ r)
    (budget : Real.log (m*r^2) ≤ b) :
    l ≤ (9648/w)*n*e+96*K/w^2*b := by
  have u := (div_le_iff₀ (mul_pos hm hW)).mp inv
  have v : Real.exp (t*w*l/12-804*t*n*e) ≤ m*r^2 := by
    linarith [mul_le_mul_of_nonneg_left up (mul_pos hr hm).le]
  have g := (Real.log_le_log (Real.exp_pos _) v).trans budget
  rw [Real.log_exp] at g
  have eq : 96*K / w^2 = 12/(t*w) := by
    field_simp
    linarith
  rw [eq]
  field_simp
  linarith

theorem medoidConclusion (L m V e b n A C : ℝ)
    (low : m/12-b ≤ C) (high : A ≤ 8*L+b) (selected : C ≤ A)
    (triangle : n*V ≤ 2*m + 4*L + 4*n*e) :
    n*V ≤ 196*L+48*b+4*n*e := by
  linarith

theorem medoidTriangle {T : Type} [Fintype T] (a m j : T → ℝ) (d e : ℝ)
    (low : ∀ i, d ≤ 2*m i+2*j i) (high : ∀ i, j i ≤ 2*a i+2*e) :
    (Fintype.card T : ℝ)*d ≤ 2*∑ i, m i + 4*∑ i, a i + 4*(Fintype.card T : ℝ)*e := by
  have r := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => show d ≤ 2*m i+4*a i+4*e by linarith [low i,high i]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at r
  linarith

/- Medoid selection for many tuning parameters on one confidence event. -/
def requiredSlack (C U a v : ℝ) := max 0 (U/C-v) / a

theorem feasibility (C U a v e : ℝ) (hc : 0 < C) (ha : 0 < a) (he : 0 ≤ e) :
    requiredSlack C U a v ≤ e ↔ U ≤ C*(a*e+v) := by
  rw [requiredSlack,div_le_iff₀ ha,max_le_iff,
    and_iff_right (mul_nonneg he ha.le),sub_le_iff_le_add,div_le_iff₀ hc]
  rw [mul_comm e a,mul_comm (a*e+v)]

def maximumSlack {K : Type} [Fintype K] [Nonempty K] (C : ℝ) (U a v : K → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => requiredSlack C (U k) (a k) (v k))

theorem simultaneousChoice {K I : Type} [Fintype K] [Nonempty K]
    (C e : ℝ) (a v : K → ℝ) (U : I → K → ℝ) (D : I → ℝ) (best pick : I)
    (hc : 0 < C) (ha : ∀ k, 0 < a k) (he : 0 ≤ e)
    (upper : ∀ k, U best k ≤ C*(a k*e+v k))
    (cost : ∀ i k, D i ≤ C*(U i k+a k*e+v k))
    (h : ∀ i, maximumSlack C (U pick) a v ≤ maximumSlack C (U i) a v) :
    ∀ k, D pick ≤ C*(1+C)*(a k*e+v k) := by
  have r : maximumSlack C (U best) a v ≤ e := by
    apply Finset.sup'_le
    intro k _
    exact (feasibility _ _ _ _ e hc (ha k) he).mpr (upper k)
  intro k
  have s : requiredSlack C (U pick k) (a k) (v k) ≤ e :=
    (Finset.le_sup' (fun j => requiredSlack C (U pick j) (a j) (v j))
      (Finset.mem_univ k)).trans ((h best).trans r)
  have u := (feasibility _ _ _ _ e hc (ha k) he).mp s
  linarith [cost pick k,mul_le_mul_of_nonneg_left u hc.le]

theorem sharedStatistics (n D A a v e b s : ℝ)
    (hn : 0 < n) (hd : D ≤ 1) (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : A/12-b ≤ s) (l : n*D ≤ 2*A+4*n*a+4*n*e)
    (score : v = min 1 ((s+b)/n)) :
    D ≤ 24*v+4*a+4*e := by
  rw [score]
  rcases le_total 1 ((s+b)/n) with x|x
  · rw [min_eq_left x]
    linarith
  rw [min_eq_right x]
  field_simp
  linarith

theorem exponentialBracket (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Real.exp x ≤ 1+2*x ∧ Real.exp (-x) ≤ 1-x/2 := by
  have hh := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,Real.exp_zero] at hh
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show Real.exp 1 ≤ 3 by
      linarith [Real.exp_one_lt_d9]) hx.1]
  rw [Real.exp_neg,← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc
    1 ≤ (1-x/2)*(x+1) := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    _ ≤ (1-x/2)*Real.exp x :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith [hx.2])

theorem observableConcentration {X : Type} [Fintype X] (p x : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (-(2*loss p x)) * (∑ i, p i*Real.exp (x i)) ≤ 1 ∧
    Real.exp (loss p x/2) * (∑ i, p i*Real.exp (-x i)) ≤ 1 := by
  have a (i : X) : p i * Real.exp (x i) ≤ p i+2*(p i*x i) := by
    linarith [mul_le_mul_of_nonneg_left (exponentialBracket _ (hx i)).1 (hp i)]
  have b (i : X) : p i * Real.exp (-x i) ≤ p i-1/2*(p i*x i) := by
    linarith [mul_le_mul_of_nonneg_left (exponentialBracket _ (hx i)).2 (hp i)]
  have f := Finset.sum_le_sum (s := Finset.univ) fun i _ => a i
  have g := Finset.sum_le_sum (s := Finset.univ) fun i _ => b i
  rw [Finset.sum_add_distrib,p1,← Finset.mul_sum] at f
  rw [Finset.sum_sub_distrib,p1,← Finset.mul_sum] at g
  constructor
  · refine le_trans ?_ (penalizedStep (-(2*loss p x)))
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    unfold loss
    linarith
  refine le_trans ?_ (penalizedStep (loss p x/2))
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold loss
  linarith

def pairMass {A : Type} (p q r : A → ℝ) (ij : A × A) :=
  r ij.1 * blend p q ij.2

def pairContrast {A : Type} (p q : A → ℝ) (ij : A × A) :=
  contrast (p ij.1) (q ij.1) - contrast (p ij.2) (q ij.2)

theorem comparisonSymmetry {A : Type} (p q r : A → ℝ) (a : A × A) :
    pairMass q p r a * pairContrast q p a = -(pairMass p q r a * pairContrast p q a) := by
  unfold pairMass pairContrast blend
  rw [contrastFlip (p a.1) (q a.1),contrastFlip (p a.2) (q a.2)]
  ring

theorem defectNormalized {A : Type} [Fintype A] (p q : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (p1 : ∑ i, p i = 1) (q1 : ∑ i, q i = 1) :
    0 ≤ defect p q ∧ defect p q = trajectoryLoss p q := by
  have h (i : A) : (Real.sqrt (p i)-Real.sqrt (q i))^2 =
      p i+q i-2*rootMass (p i) (q i) := by
    unfold rootMass
    nlinarith [Real.sq_sqrt (hp i),Real.sq_sqrt (hq i)]
  unfold defect trajectoryLoss
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,p1,q1,← Finset.mul_sum]
  ring

theorem cleanReciprocal {A : Type} [Fintype A] (p q r : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i)
    (p1 : ∑ i, p i = 1) (q1 : ∑ i, q i = 1) (r1 : ∑ i, r i = 1) :
    (∑ i, pairMass p q r i * (1/(1+(1/256)*pairContrast p q i))) ≤
    1-(1/256)*(1/2)*defect p q/2+201*(1/256)*defect p r := by
  have pp : ∀ i, 0 ≤ pairMass p q r i :=
    fun i => mul_nonneg (hr _) (div_nonneg (add_nonneg (hp _) (hq _)) (by norm_num))
  have one : ∑ i, pairMass p q r i = 1 := by
    simp_rw [Fintype.sum_prod_type,pairMass,← Finset.mul_sum,blendSum p q p1 q1,mul_one,r1]
  have hd := (defectNormalized _ _ hp hq p1 q1).1
  have hv := (defectNormalized _ _ hp hr p1 r1).1
  apply reciprocalTest _ _ pp one (1/2) 16 (1/256) _ _
      (by constructor <;> norm_num) (by norm_num) (by norm_num) hd hv
  all_goals obtain ⟨a,b,c⟩ := cleanMoments p q r hp hq hr p1 q1 r1
  · intro i
    apply le_trans (a i.1 i.2)
    norm_num
  · unfold loss
    rw [Fintype.sum_prod_type]
    exact le_trans (by linarith : (1/2)*defect p q - 200*defect p r ≤
      defect p q/2 - 10*defect p r) b
  unfold meanSquare
  rw [Fintype.sum_prod_type]
  exact le_trans c (by linarith)

theorem cleanRound {A N : Type} [Fintype A] [Fintype N]
    (p q r : N → A → ℝ) (prob : N → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j) (hr : ∀ i j, 0 ≤ r i j)
    (p1 : ∀ i, ∑ j, p i j = 1) (q1 : ∀ i, ∑ j, q i j = 1)
    (r1 : ∀ i, ∑ j, r i j = 1)
    (hprob : ∀ i, 0 ≤ prob i) (sum : ∑ i, prob i = 1)
    (D e : ℝ)
    (lower : D ≤ 6*loss prob (fun i => defect (p i) (q i)))
    (upper : loss prob (fun i => defect (p i) (r i)) ≤ 4*e) :
    Real.exp ((1/256)*(1/2)*D/12-804*(1/256)*e) *
      loss prob (fun i => ∑ a, pairMass (p i) (q i) (r i) a *
        (1/(1+(1/256)*pairContrast (p i) (q i) a))) ≤ 1 := by
  refine integrateBound prob _ _ _ hprob sum (1/2) (1/256) D e
    (by norm_num) (by norm_num) lower upper ?_
  intro i
  exact cleanReciprocal _ _ _ (hp i) (hq i) (hr i) (p1 i) (q1 i) (r1 i)

/- The mass identity holds for general antisymmetric expected comparisons. -/
theorem balancedWeights {I : Type} [Fintype I] (w : I → ℝ)
    (z : I → I → ℝ) (s : ∀ i j, z j i = -z i j) (a : ℝ) :
    (∑ j, w j * ∑ i, w i * (1+a*z i j)) = (∑ i, w i)^2 := by
  have h : (∑ i, ∑ j, w i*(w j*z j i)) = -(∑ i, ∑ j, w i*(w j*z j i)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [s i j]
    ring
  have u : (∑ i, ∑ j, w i*(w j*z j i)) = 0 := by linarith
  calc
    _ = (∑ j, ∑ i, w j*w i) + a * ∑ j, ∑ i, w j*(w i*z i j) := by
      simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [u,mul_zero,add_zero,sq,Finset.sum_mul];simp_rw [Finset.mul_sum]

/- Deterministic consequence of the four confidence bounds. -/
theorem cleanEstimate {T : Type} [Fintype T] (a m j : T → ℝ) (M W r e d b b' h k : ℝ)
    (hm : 0 < M) (hW : 0 < W) (hr : 0 < r) (up : W ≤ r)
    (inv : Real.exp ((1/256)*(1/2)*(∑ i, a i)/12 - 804*(1/256)*(Fintype.card T : ℝ)*e) /
        (M*W) ≤ r)
    (budget : Real.log (M*r^2) ≤ b')
    (low : (∑ i, m i)/12-b ≤ k) (high : h ≤ 8*(∑ i, a i)+b) (select : k ≤ h)
    (tri : ∀ i, d ≤ 2*m i+2*j i) (approx : ∀ i, j i ≤ 2*a i+2*e) :
    (Fintype.card T : ℝ)*d ≤ 3782020*(Fintype.card T : ℝ)*e+1204224*b'+48*b := by
  have h1 := capConversion M W r e (∑ i, a i) b' (Fintype.card T : ℝ) 16 (1/2) (1/256)
    hm hW hr (by norm_num) (by norm_num) (by norm_num) up inv budget
  have h2 := medoidTriangle a m j d e tri approx
  have h3 := medoidConclusion (∑ i, a i) (∑ i, m i) d e b (Fintype.card T : ℝ)
    h k low high select h2
  linarith

end

-- Target comparisons and dependency checks.
example : ∀ (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y), 0 ≤ overlap x y ∧ overlap x y ≤ 2*min x y ∧ overlap x y ≤ Real.sqrt x * Real.sqrt y := FrontierRL.Agnostic.overlapBounds
#print axioms FrontierRL.Agnostic.overlapBounds
example : ∀ (x y b : ℝ) (__hb : 0 ≤ b) (_h : b ≤ min x y), acceptEnd x y b ∈ Set.Icc (0:ℝ) 1 ∧ (y-b)*acceptEnd x y b = min x y-b ∧ b + (y-b)*acceptEnd x y b = min x y := FrontierRL.Agnostic.backwardSelection
#print axioms FrontierRL.Agnostic.backwardSelection
example : ∀ {A : Type} [Fintype A] (x y : ℝ) (p q : A → ℝ) (_hp : ∑ a, p a = 1) (_hq : ∑ a, q a = 1), ∑ a, min (x*p a) (y*q a) ≤ min x y := FrontierRL.Agnostic.minFlow
#print axioms FrontierRL.Agnostic.minFlow
example : ∀ {A : Type} [Fintype A] (x y : ℝ) (p q : A → ℝ) (_hy : 0 < y), (∑ a, min (x*p a) (y*q a))/y = ∑ a, min (x/y*p a) (q a) := FrontierRL.Agnostic.ratioOnly
#print axioms FrontierRL.Agnostic.ratioOnly
example : ∀ (x y t : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y), 4*t*(Real.sqrt x * Real.sqrt y) - 2*t^2*(x+y) ≤ overlap x y := FrontierRL.Agnostic.tangentBound
#print axioms FrontierRL.Agnostic.tangentBound
example : ∀ {A : Type} [Fintype A] (x y d : ℝ) (X Y : A → ℝ) (_hX : ∀ a, 0 ≤ X a) (_hY : ∀ a, 0 ≤ Y a) (_sx : ∑ a, X a = x) (_sy : ∑ a, Y a = y) (_aff : ∑ a, Real.sqrt (X a)*Real.sqrt (Y a) = Real.sqrt x * Real.sqrt y*(1-d)), overlap x y * (1-d)^2 ≤ ∑ a, overlap (X a) (Y a) := FrontierRL.Agnostic.harmonicChildren
#print axioms FrontierRL.Agnostic.harmonicChildren
example : ∀ (x y d s m : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_hd : d ∈ Set.Icc (0:ℝ) 1) (_hs : 0 ≤ s) (_h : overlap x y * (1-d)^2 ≤ m), s*overlap x y - s*(1-d)*m ≤ 6*(s*min x y*d) := FrontierRL.Agnostic.prefixLocal
#print axioms FrontierRL.Agnostic.prefixLocal
example : ∀ {N : Type} [Fintype N] (c b s d : N → ℝ) (_flow : (∑ h, c h*(1-s h)) = ∑ h, b h*(1-s h*(1-d h))), (∑ h, (c h-b h)*(1-s h*(1-d h))) = ∑ h, s h*c h*d h := FrontierRL.Agnostic.endpointBalance
#print axioms FrontierRL.Agnostic.endpointBalance
example : ∀ {N : Type} [Fintype N] (c b : N → ℝ) (_roots : (∑ h, c h) = 1+∑ h, b h), (∑ h, (c h-b h)) = 1 := FrontierRL.Agnostic.endpointsNormalize
#print axioms FrontierRL.Agnostic.endpointsNormalize
example : ∀ {T : Type} [Fintype T] (p q s m : T → ℝ) (_hs : ∀ t, s t ≤ 1) (_hm : ∀ t, m t ∈ Set.Icc (0:ℝ) (rootMass (p t) (q t))), trajectoryLoss p q ≤ 1-∑ t, s t*m t := FrontierRL.Agnostic.boundTerminalHarmonic
#print axioms FrontierRL.Agnostic.boundTerminalHarmonic
example : ∀ {N T : Type} [Fintype N] [Fintype T] (p q st mt : T → ℝ) (s d c b m mc : N → ℝ) (_hs : ∀ t, st t ≤ 1) (_hm : ∀ t, mt t ∈ Set.Icc (0:ℝ) (rootMass (p t) (q t))) (_flow : (∑ h, c h*(1-s h)) = ∑ h, b h*(1-s h*(1-d h))) (_incidence : (∑ h, (s h*m h-s h*(1-d h)*mc h)) = 1-∑ t, st t*mt t) (_localBound : ∀ h, s h*m h - s h*(1-d h)*mc h ≤ 6*(s h*c h*d h)), trajectoryLoss p q ≤ 6*∑ h, (c h-b h)*(1-s h*(1-d h)) := FrontierRL.Agnostic.lowerOverlapFlow
#print axioms FrontierRL.Agnostic.lowerOverlapFlow
example : ∀ (p q f : ℝ) (_hp : 0 ≤ p) (_hq : 0 ≤ q) (_hf : f ∈ Set.Icc (0:ℝ) 1), p*f ≤ 2*rootMass p q*f + (p+q-2*rootMass p q) := FrontierRL.Agnostic.oneSideDefect
#print axioms FrontierRL.Agnostic.oneSideDefect
example : ∀ {T : Type} [Fintype T] (p q g : T → ℝ) (_hp : ∀ t, 0 ≤ p t) (_hq : ∀ t, 0 ≤ q t) (_pp : ∑ t, p t = 1) (_qq : ∑ t, q t = 1) (_hg : ∀ t, g t ∈ Set.Icc (0:ℝ) 1) (_aug : 1-(∑ t, rootMass (p t) (q t)*g t) ≤ 2*trajectoryLoss p q), ∑ t, p t*(1-g t) ≤ 4*trajectoryLoss p q := FrontierRL.Agnostic.transferLabels
#print axioms FrontierRL.Agnostic.transferLabels
example : ∀ {N T : Type} [Fintype N] [Fintype T] (p q g : T → ℝ) (s d f : N → ℝ) (_hf : ∀ i, 0 ≤ f i) (_hd : ∀ i, 0 ≤ d i) (_hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (_clean : (∑ i, f i*d i) = trajectoryLoss p q) (_extra : (∑ i, s i*f i*(1-(1-d i)^2)) = 1-∑ t, rootMass (p t) (q t)*g t), 1-(∑ t, rootMass (p t) (q t)*g t) ≤ 2*trajectoryLoss p q := FrontierRL.Agnostic.doubledAffinity
#print axioms FrontierRL.Agnostic.doubledAffinity
example : ∀ {N T : Type} [Fintype N] [Fintype T] (p q g : T → ℝ) (s d c b x : N → ℝ) (_hp : ∀ t, 0 ≤ p t) (_hq : ∀ t, 0 ≤ q t) (_pp : ∑ t, p t = 1) (_qq : ∑ t, q t = 1) (_hg : ∀ t, g t ∈ Set.Icc (0:ℝ) 1) (_hc : ∀ i, c i ≤ x i) (_hs : ∀ i, 0 ≤ s i) (_hd : ∀ i, 0 ≤ d i) (_flow : (∑ h, c h*(1-s h)) = ∑ h, b h*(1-s h*(1-d h))) (_tel : (∑ i, s i*x i*d i) = ∑ t, p t*(1-g t)) (_aug : 1-(∑ t, rootMass (p t) (q t)*g t) ≤ 2*trajectoryLoss p q), ∑ h, (c h-b h)*(1-s h*(1-d h)) ≤ 4*trajectoryLoss p q := FrontierRL.Agnostic.upperOverlapFlow
#print axioms FrontierRL.Agnostic.upperOverlapFlow
example : ∀ (p q : ℝ), contrast q p = -contrast p q := FrontierRL.Agnostic.contrastFlip
#print axioms FrontierRL.Agnostic.contrastFlip
example : ∀ (p q : ℝ) (_hp : 0 ≤ p) (_hq : 0 ≤ q), contrast p q ∈ Set.Icc (-1:ℝ) 1 ∧ (p-q)*contrast p q = (Real.sqrt p-Real.sqrt q)^2 ∧ (p+q)*(contrast p q)^2 ≤ (Real.sqrt p-Real.sqrt q)^2 := FrontierRL.Agnostic.coordinateContrast
#print axioms FrontierRL.Agnostic.coordinateContrast
example : ∀ (p r u : ℝ) (_hp : 0 ≤ p) (_hr : 0 ≤ r) (_hu : u ∈ Set.Icc (-1:ℝ) 1), p*u-r*u ≤ p*u^2/4+5*(Real.sqrt p-Real.sqrt r)^2 ∧ r*u^2 ≤ 2*p*u^2+2*(Real.sqrt p-Real.sqrt r)^2 := FrontierRL.Agnostic.transferRoot
#print axioms FrontierRL.Agnostic.transferRoot
example : ∀ {X : Type} [Fintype X] (p q : X → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i), let u := fun i => contrast (p i) (q i); loss p u - loss q u = 2*defect p q ∧ meanSquare p u + meanSquare q u ≤ 2*defect p q := FrontierRL.Agnostic.endpointContrast
#print axioms FrontierRL.Agnostic.endpointContrast
example : ∀ {X : Type} [Fintype X] (p r u : X → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hr : ∀ i, 0 ≤ r i) (_hu : ∀ i, u i ∈ Set.Icc (-1:ℝ) 1), loss p u - loss r u ≤ meanSquare p u/4 + 10*defect p r ∧ meanSquare r u ≤ 2*meanSquare p u + 4*defect p r := FrontierRL.Agnostic.changeScore
#print axioms FrontierRL.Agnostic.changeScore
example : ∀ {X : Type} [Fintype X] (p q r : X → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i) (_hr : ∀ i, 0 ≤ r i), let u := fun i => contrast (p i) (q i); defect p q/2 - 10*defect p r ≤ loss r u - (loss p u + loss q u)/2 ∧ 2*meanSquare r u + (meanSquare p u + meanSquare q u) ≤ 10*defect p q+8*defect p r := FrontierRL.Agnostic.comparisonBound
#print axioms FrontierRL.Agnostic.comparisonBound
example : ∀ {A : Type} [Fintype A] (p q : A → ℝ) (_p1 : ∑ i, p i = 1) (_q1 : ∑ i, q i = 1), ∑ i, blend p q i = 1 := FrontierRL.Agnostic.blendSum
#print axioms FrontierRL.Agnostic.blendSum
example : ∀ {A : Type} [Fintype A] (p q u : A → ℝ), loss (blend p q) u = (loss p u + loss q u)/2 := FrontierRL.Agnostic.blendMean
#print axioms FrontierRL.Agnostic.blendMean
example : ∀ {A : Type} [Fintype A] (r m u : A → ℝ) (_r1 : ∑ i, r i = 1) (_m1 : ∑ i, m i = 1), (∑ i, ∑ j, r i*m j*(u i-u j)) = loss r u-loss m u := FrontierRL.Agnostic.independentMean
#print axioms FrontierRL.Agnostic.independentMean
example : ∀ {A : Type} [Fintype A] (r m u : A → ℝ) (_hr : ∀ i, 0 ≤ r i) (_hm : ∀ i, 0 ≤ m i) (_r1 : ∑ i, r i = 1) (_m1 : ∑ i, m i = 1), (∑ i, ∑ j, r i*m j*(u i-u j)^2) ≤ 2*meanSquare r u+2*meanSquare m u := FrontierRL.Agnostic.independentSquare
#print axioms FrontierRL.Agnostic.independentSquare
example : ∀ {A : Type} [Fintype A] (p q r : A → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i) (_hr : ∀ i, 0 ≤ r i) (_p1 : ∑ i, p i = 1) (_q1 : ∑ i, q i = 1) (_r1 : ∑ i, r i = 1), let u := fun i => contrast (p i) (q i); let z := fun i j => u i - u j; (∀ i j, |z i j| ≤ 2) ∧ defect p q/2-10*defect p r ≤ (∑ i, ∑ j, r i * blend p q j * z i j) ∧ (∑ i, ∑ j, r i * blend p q j * (z i j)^2) ≤ 10*defect p q+8*defect p r := FrontierRL.Agnostic.cleanMoments
#print axioms FrontierRL.Agnostic.cleanMoments
example : ∀ (g : ℝ), Real.exp g * (1-g) ≤ 1 := FrontierRL.Agnostic.penalizedStep
#print axioms FrontierRL.Agnostic.penalizedStep
example : ∀ (limit : ℝ) (z : ℕ → ℝ) (t : ℕ), stopped limit z (t+1) - stopped limit z t ≤ live limit z t (z (t+1)) - live limit z t (z t) := FrontierRL.Agnostic.stepOnPath
#print axioms FrontierRL.Agnostic.stepOnPath
example : ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (_hp : ∀ a, 0 ≤ p a) (limit : ℝ) (z : Ω → ℕ → ℝ) (t : ℕ) (_h : (∑ a, p a * live limit (z a) t (z a (t+1))) ≤ ∑ a, p a * live limit (z a) t (z a t)), (∑ a, p a * stopped limit (z a) (t+1)) ≤ ∑ a, p a * stopped limit (z a) t := FrontierRL.Agnostic.stepInMean
#print axioms FrontierRL.Agnostic.stepInMean
example : ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (_hp : ∀ a, 0 ≤ p a) (_hn : ∑ a, p a = 1) (limit : ℝ) (z : Ω → ℕ → ℝ) (_hinit : ∀ a, z a 0 = 1) (_h : ∀ t, (∑ a, p a * live limit (z a) t (z a (t+1))) ≤ ∑ a, p a * live limit (z a) t (z a t)) (n : ℕ), ∑ a, p a * stopped limit (z a) n ≤ 1 := FrontierRL.Agnostic.stoppedBound
#print axioms FrontierRL.Agnostic.stoppedBound
example : ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (_hp : ∀ a, 0 ≤ p a) (_hn : ∑ a, p a = 1) (limit : ℝ) (_hl : 0 < limit) (z : Ω → ℕ → ℝ) (_hz : ∀ a t, 0 ≤ z a t) (_hinit : ∀ a, z a 0 = 1) (_h : ∀ t, (∑ a, p a * live limit (z a) t (z a (t+1))) ≤ ∑ a, p a * live limit (z a) t (z a t)) (n : ℕ), ∑ a, p a * crossed limit (z a) n ≤ 1 / limit := FrontierRL.Agnostic.crossingProbability
#print axioms FrontierRL.Agnostic.crossingProbability
example : ∀ (x : ℝ) (_hx : -(1:ℝ)/2 ≤ x), 1/(1+x) ≤ 1-x+2*x^2 := FrontierRL.Agnostic.reciprocalPointwise
#print axioms FrontierRL.Agnostic.reciprocalPointwise
example : ∀ {Y : Type} [Fintype Y] (p z : Y → ℝ) (_hp : ∀ i, 0 ≤ p i) (_p1 : ∑ i, p i = 1) (t : ℝ) (_hz : ∀ i, -(1:ℝ)/2 ≤ t*z i), (∑ i, p i * (1/(1+t*z i))) ≤ 1-t*loss p z+2*t^2*meanSquare p z := FrontierRL.Agnostic.reciprocalMean
#print axioms FrontierRL.Agnostic.reciprocalMean
example : ∀ (w K t z : ℝ) (_hw : w ∈ Set.Icc (0:ℝ) 1) (_ht : 0 ≤ t) (_tune : 8*t*K=w) (_hz : |z| ≤ K), -(1:ℝ)/8 ≤ t*z ∧ t*z ≤ 1/8 := FrontierRL.Agnostic.scoreRange
#print axioms FrontierRL.Agnostic.scoreRange
example : ∀ (w K t d v m s : ℝ) (_hw : w ∈ Set.Icc (0:ℝ) 1) (_ht : 0 ≤ t) (_tune : 8*t*K=w) (_hd : 0 ≤ d) (_hv : 0 ≤ v) (_hm : w*d-200*v ≤ m) (_hs : s ≤ K*(d+v)), 1-t*m+2*t^2*s ≤ 1-t*w*d/2+201*t*v := FrontierRL.Agnostic.scoreInversion
#print axioms FrontierRL.Agnostic.scoreInversion
example : ∀ {Y : Type} [Fintype Y] (p z : Y → ℝ) (_hp : ∀ i, 0 ≤ p i) (_p1 : ∑ i, p i = 1) (w K t d v : ℝ) (_hw : w ∈ Set.Icc (0:ℝ) 1) (_ht : 0 ≤ t) (_tune : 8*t*K=w) (_hd : 0 ≤ d) (_hv : 0 ≤ v) (_hz : ∀ i, |z i| ≤ K) (_hm : w*d-200*v ≤ loss p z) (_hs : meanSquare p z ≤ K*(d+v)), (∑ i, p i * (1/(1+t*z i))) ≤ 1-t*w*d/2+201*t*v := FrontierRL.Agnostic.reciprocalTest
#print axioms FrontierRL.Agnostic.reciprocalTest
example : ∀ {N : Type} [Fintype N] (p d v r : N → ℝ) (_hp : ∀ i, 0 ≤ p i) (_p1 : ∑ i, p i = 1) (w t D e : ℝ) (_hw : 0 ≤ w) (_ht : 0 ≤ t) (_hd : D ≤ 6*loss p d) (_hv : loss p v ≤ 4*e) (_hr : ∀ i, r i ≤ 1-t*w*d i/2+201*t*v i), Real.exp (t*w*D/12-804*t*e)*loss p r ≤ 1 := FrontierRL.Agnostic.integrateBound
#print axioms FrontierRL.Agnostic.integrateBound
example : ∀ {I : Type} [Fintype I] (w : I → ℝ) (a : I → I → ℝ) (_ha : ∀ i j, a i j = -a j i), ∑ j, ∑ i, w j * w i * a i j = 0 := FrontierRL.Agnostic.weightedCancellation
#print axioms FrontierRL.Agnostic.weightedCancellation
example : ∀ {I : Type} [Fintype I] (w : I → ℝ) (a : I → I → ℝ) (t W : ℝ) (_hs : ∑ i, w i=W) (_hW : 0 < W) (_ha : ∀ i j, a i j = -a j i), (∑ j, w j/W * (∑ i, w i * (1+t*a i j))) = W := FrontierRL.Agnostic.martingaleTotal
#print axioms FrontierRL.Agnostic.martingaleTotal
example : ∀ (W t z : ℝ) (_hW : 0 < W) (_h : -(1:ℝ)/8 ≤ t*z), 0 < W*(1+t*z) := FrontierRL.Agnostic.stepPositive
#print axioms FrontierRL.Agnostic.stepPositive
example : ∀ (m W r e l b n K w t : ℝ) (_hm : 0 < m) (_hW : 0 < W) (_hr : 0 < r) (_ht : 0 < t) (_hw : 0 < w) (_tune : 8*t*K=w) (_up : W ≤ r) (_inv : Real.exp (t*w*l/12-804*t*n*e)/(m*W) ≤ r) (_budget : Real.log (m*r^2) ≤ b), l ≤ (9648/w)*n*e+96*K/w^2*b := FrontierRL.Agnostic.capConversion
#print axioms FrontierRL.Agnostic.capConversion
example : ∀ (L m V e b n A C : ℝ) (_low : m/12-b ≤ C) (_high : A ≤ 8*L+b) (_selected : C ≤ A) (_triangle : n*V ≤ 2*m + 4*L + 4*n*e), n*V ≤ 196*L+48*b+4*n*e := FrontierRL.Agnostic.medoidConclusion
#print axioms FrontierRL.Agnostic.medoidConclusion
example : ∀ {T : Type} [Fintype T] (a m j : T → ℝ) (d e : ℝ) (_low : ∀ i, d ≤ 2*m i+2*j i) (_high : ∀ i, j i ≤ 2*a i+2*e), (Fintype.card T : ℝ)*d ≤ 2*∑ i, m i + 4*∑ i, a i + 4*(Fintype.card T : ℝ)*e := FrontierRL.Agnostic.medoidTriangle
#print axioms FrontierRL.Agnostic.medoidTriangle
example : ∀ (C U a v e : ℝ) (_hc : 0 < C) (_ha : 0 < a) (_he : 0 ≤ e), requiredSlack C U a v ≤ e ↔ U ≤ C*(a*e+v) := FrontierRL.Agnostic.feasibility
#print axioms FrontierRL.Agnostic.feasibility
example : ∀ {K I : Type} [Fintype K] [Nonempty K] (C e : ℝ) (a v : K → ℝ) (U : I → K → ℝ) (D : I → ℝ) (best pick : I) (_hc : 0 < C) (_ha : ∀ k, 0 < a k) (_he : 0 ≤ e) (_upper : ∀ k, U best k ≤ C*(a k*e+v k)) (_cost : ∀ i k, D i ≤ C*(U i k+a k*e+v k)) (_h : ∀ i, maximumSlack C (U pick) a v ≤ maximumSlack C (U i) a v), ∀ k, D pick ≤ C*(1+C)*(a k*e+v k) := FrontierRL.Agnostic.simultaneousChoice
#print axioms FrontierRL.Agnostic.simultaneousChoice
example : ∀ (n D A a v e b s : ℝ) (_hn : 0 < n) (_hd : D ≤ 1) (_ha : 0 ≤ a) (_he : 0 ≤ e) (_h : A/12-b ≤ s) (_l : n*D ≤ 2*A+4*n*a+4*n*e) (_score : v = min 1 ((s+b)/n)), D ≤ 24*v+4*a+4*e := FrontierRL.Agnostic.sharedStatistics
#print axioms FrontierRL.Agnostic.sharedStatistics
example : ∀ (x : ℝ) (_hx : x ∈ Set.Icc (0:ℝ) 1), Real.exp x ≤ 1+2*x ∧ Real.exp (-x) ≤ 1-x/2 := FrontierRL.Agnostic.exponentialBracket
#print axioms FrontierRL.Agnostic.exponentialBracket
example : ∀ {X : Type} [Fintype X] (p x : X → ℝ) (_hp : ∀ i, 0 ≤ p i) (_p1 : ∑ i, p i = 1) (_hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1), Real.exp (-(2*loss p x)) * (∑ i, p i*Real.exp (x i)) ≤ 1 ∧ Real.exp (loss p x/2) * (∑ i, p i*Real.exp (-x i)) ≤ 1 := FrontierRL.Agnostic.observableConcentration
#print axioms FrontierRL.Agnostic.observableConcentration
example : ∀ {A : Type} (p q r : A → ℝ) (a : A × A), pairMass q p r a * pairContrast q p a = -(pairMass p q r a * pairContrast p q a) := FrontierRL.Agnostic.comparisonSymmetry
#print axioms FrontierRL.Agnostic.comparisonSymmetry
example : ∀ {A : Type} [Fintype A] (p q : A → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i) (_p1 : ∑ i, p i = 1) (_q1 : ∑ i, q i = 1), 0 ≤ defect p q ∧ defect p q = trajectoryLoss p q := FrontierRL.Agnostic.defectNormalized
#print axioms FrontierRL.Agnostic.defectNormalized
example : ∀ {A : Type} [Fintype A] (p q r : A → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i) (_hr : ∀ i, 0 ≤ r i) (_p1 : ∑ i, p i = 1) (_q1 : ∑ i, q i = 1) (_r1 : ∑ i, r i = 1), (∑ i, pairMass p q r i * (1/(1+(1/256)*pairContrast p q i))) ≤ 1-(1/256)*(1/2)*defect p q/2+201*(1/256)*defect p r := FrontierRL.Agnostic.cleanReciprocal
#print axioms FrontierRL.Agnostic.cleanReciprocal
example : ∀ {A N : Type} [Fintype A] [Fintype N] (p q r : N → A → ℝ) (prob : N → ℝ) (_hp : ∀ i j, 0 ≤ p i j) (_hq : ∀ i j, 0 ≤ q i j) (_hr : ∀ i j, 0 ≤ r i j) (_p1 : ∀ i, ∑ j, p i j = 1) (_q1 : ∀ i, ∑ j, q i j = 1) (_r1 : ∀ i, ∑ j, r i j = 1) (_hprob : ∀ i, 0 ≤ prob i) (_sum : ∑ i, prob i = 1) (D e : ℝ) (_lower : D ≤ 6*loss prob (fun i => defect (p i) (q i))) (_upper : loss prob (fun i => defect (p i) (r i)) ≤ 4*e), Real.exp ((1/256)*(1/2)*D/12-804*(1/256)*e) * loss prob (fun i => ∑ a, pairMass (p i) (q i) (r i) a * (1/(1+(1/256)*pairContrast (p i) (q i) a))) ≤ 1 := FrontierRL.Agnostic.cleanRound
#print axioms FrontierRL.Agnostic.cleanRound
example : ∀ {I : Type} [Fintype I] (w : I → ℝ) (z : I → I → ℝ) (_s : ∀ i j, z j i = -z i j) (a : ℝ), (∑ j, w j * ∑ i, w i * (1+a*z i j)) = (∑ i, w i)^2 := FrontierRL.Agnostic.balancedWeights
#print axioms FrontierRL.Agnostic.balancedWeights
example : ∀ {T : Type} [Fintype T] (a m j : T → ℝ) (M W r e d b b' h k : ℝ) (_hm : 0 < M) (_hW : 0 < W) (_hr : 0 < r) (_up : W ≤ r) (_inv : Real.exp ((1/256)*(1/2)*(∑ i, a i)/12 - 804*(1/256)*(Fintype.card T : ℝ)*e) / (M*W) ≤ r) (_budget : Real.log (M*r^2) ≤ b') (_low : (∑ i, m i)/12-b ≤ k) (_high : h ≤ 8*(∑ i, a i)+b) (_select : k ≤ h) (_tri : ∀ i, d ≤ 2*m i+2*j i) (_approx : ∀ i, j i ≤ 2*a i+2*e), (Fintype.card T : ℝ)*d ≤ 3782020*(Fintype.card T : ℝ)*e+1204224*b'+48*b := FrontierRL.Agnostic.cleanEstimate
#print axioms FrontierRL.Agnostic.cleanEstimate

end FrontierRL.Agnostic

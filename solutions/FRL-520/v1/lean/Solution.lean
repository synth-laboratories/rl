import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace FrontierRL.Paid520
open Finset Real
noncomputable section

-- Work directly in square roots of the action probabilities.
structure Root (K : ℕ) where
  r : Fin K → ℝ
  pos : ∀ i, 0 < r i
  total : ∑ i, r i ^ 2 = 1

variable {K : ℕ}

def Fit (p : Root K) (β : ℝ) (L : Fin K → ℝ) : Prop :=
  ∃ c : ℝ, ∀ i, (L i+c)*p.r i = β

def price (p : Root K) := 2*((∑ i, p.r i) - 1)
def expected (p : Root K) (x : Fin K → ℝ) := ∑ i, p.r i ^ 2 * x i
def objective (p : Root K) (β : ℝ) (L : Fin K → ℝ) :=
  expected p L - β*price p
def gap (p : Root K) (x : Fin K → ℝ) (j : Fin K) := expected p x - x j

lemma small (p : Root K) (i : Fin K) : p.r i ≤ 1 := by
  have h := single_le_sum (s:=univ) (f:=fun j => p.r j^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)
  rw [p.total] at h
  nlinarith [p.pos i]

lemma average_sub (p : Root K) (x : Fin K → ℝ) (c : ℝ) :
    expected p x - c = ∑ i, p.r i^2 * (x i - c) := by
  simp only [expected,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul]

lemma entropy_bound (p : Root K) (j : Fin K) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ i, i ≠ j → p.r i ≤ v) : price p ≤ 2*K*v := by
  have hh (i : Fin K) : p.r i ≤ (if i = j then (1:ℝ) else 0)+v := by
    by_cases he : i = j
    · rw [if_pos he]; exact le_add_of_le_of_nonneg (small p i) hv
    · simpa [he] using h i he
  have hs := sum_le_sum (s:=univ) (fun i _ => hh i)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold price
  linarith

theorem residual {β : ℝ} {L : Fin K → ℝ} {p : Root K} (hf : Fit p β L)
    (q : Root K) :
    objective q β L - objective p β L =
    ∑ i, β * (q.r i-p.r i)^2 / p.r i := by
  obtain ⟨c,hc⟩ := hf
  have he (i : Fin K) : β * (q.r i-p.r i)^2 / p.r i =
      (q.r i^2*L i-p.r i^2*L i) + c*(q.r i^2-p.r i^2) - 2*β*(q.r i-p.r i) := by
    have hi := p.pos i
    rw [← hc i]
    field_simp
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,p.total,q.total,
    objective,price,expected]
  ring

theorem optimal {β : ℝ} {L : Fin K → ℝ} {p : Root K}
    (hb : 0 ≤ β) (hf : Fit p β L) (q : Root K) :
    objective p β L ≤ objective q β L := by
  apply sub_nonneg.mp
  rw [residual hf]
  exact sum_nonneg (fun i _ => div_nonneg (mul_nonneg hb (sq_nonneg _)) (p.pos i).le)

lemma relative {β : ℝ} {L : Fin K → ℝ} {p : Root K}
    (hb : 0 < β) (hf : Fit p β L) (j i : Fin K) :
    (β + (L i-L j))*p.r i ≤ β := by
  obtain ⟨c,hc⟩ := hf
  have he : β ≤ L j+c := by
    have hl : 0 < L j+c := pos_of_mul_pos_left (show 0 < (L j+c)*p.r j by rw [hc j]; exact hb) (p.pos j).le
    exact (hc j).symm.le.trans (mul_le_of_le_one_right hl.le (small p j))
  linarith [mul_le_mul_of_nonneg_right he (p.pos i).le,hc i]

lemma transfer {β g : ℝ} {L : Fin K → ℝ} {p : Root K}
    (hb : 0 < β) (hg : 0 ≤ g) (hf : Fit p β L) {a i : Fin K}
    (hi : i ≠ a) (hd : L i-L a ≤ g) :
    (β/(β+g))^2/2 ≤ 1-p.r a^2 := by
  obtain ⟨c,hc⟩ := hf
  have he : β*p.r a ≤ (β+g)*p.r i := by
    have hl := mul_le_mul_of_nonneg_right hd (mul_pos (p.pos i) (p.pos a)).le
    have hu := mul_le_of_le_one_right (mul_nonneg hg (p.pos i).le) (small p a)
    linarith [congrArg (fun z => z*p.r a) (hc i),congrArg (fun z => z*p.r i) (hc a)]
  have hp : β/(β+g)*p.r a ≤ p.r i := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (p.r i)]
    exact he
  have hs := sum_le_sum_of_subset_of_nonneg (s:={i,a}) (t:=univ)
    (f:=fun j => p.r j^2) (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair hi,p.total] at hs
  have hu : β/(β+g) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hl : 0 < β/(β+g) := by positivity
  have hq : (β/(β+g))^2 ≤ 1 := by nlinarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hl.le (p.pos a).le) hp 2
  rw [mul_pow] at hsq
  linarith [mul_le_mul_of_nonneg_right hq
    (show 0 ≤ 1-p.r a^2 by linarith [sq_nonneg (p.r i)])]

-- Complete a square per coordinate. Z has the same center subtracted from
-- every coordinate, so the leading coordinate pays no error.
lemma young {β r t z M u : ℝ} (hb : 0 < β) (hr : 0 < r) (ht : 0 < t)
    (hr' : r ≤ u) (ht' : t ≤ 3*u) (hz : |z| ≤ 2*M) :
    (r^2-t^2)*z - β*(t-r)^2/r ≤ 16*u^3*M^2/β := by
  have hu : 0 < u := hr.trans_le hr'
  have hm : 0 ≤ M := by linarith [abs_nonneg z]
  have h0 : r*((r+t)*z)^2 ≤ u*((4*u)*(2*M))^2 := by
    apply mul_le_mul hr' _ (sq_nonneg _) hu.le
    rw [← sq_abs ((r+t)*z),abs_mul,abs_of_pos (add_pos hr ht)]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg _))
      (mul_le_mul (by linarith) hz (abs_nonneg z) (by positivity)) _
  have hs := sq_nonneg (2*β*(r-t)-r*(r+t)*z)
  rw [le_div_iff₀ hb,sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add]
  rw [← mul_le_mul_iff_right₀ hr,mul_add,mul_div_cancel₀ _ hr.ne']
  linarith [mul_le_mul_of_nonneg_left h0 hr.le]

theorem paid_step {β g h M : ℝ} {L Z : Fin K → ℝ} {p q : Root K} {j : Fin K}
    (hb : 0 < β) (hg : 0 ≤ g) (hh : 0 ≤ h) (hu : h ≤ β)
    (hp : Fit p β L) (hq : Fit q (β+h) (L+Z))
    (hg' : ∀ i, i ≠ j → g ≤ L i - L j)
    (hz : ∀ i, |Z i| ≤ M) (hm : 16*M ≤ β+g) :
    expected p Z - (objective q (β+h) (L+Z) - objective p β L) ≤
      K*(16*(β/(β+g))^3*M^2/β) + 6*K*(β/(β+g))*h := by
  let u := β/(β+g)
  have hu0 : 0 < u := by unfold u; positivity
  have h1 (i : Fin K) (hi : i ≠ j) : p.r i ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity)]
    linarith [relative hb hp j i,mul_le_mul_of_nonneg_right (hg' i hi) (p.pos i).le]
  have h2 (i : Fin K) (hi : i ≠ j) : q.r i ≤ 3*u := by
    have hs := relative (add_pos_of_pos_of_nonneg hb hh) hq j i
    simp only [Pi.add_apply] at hs
    have ht : 7*(β+g) ≤ 8*(β+h+(L i+Z i-(L j+Z j))) := by
      linarith [(abs_le.mp (hz i)).1,(abs_le.mp (hz j)).2,hg' i hi]
    unfold u
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ht (q.pos i).le]
  have h3 (i : Fin K) : (p.r i^2-q.r i^2)*(Z i-Z j) - β*(q.r i-p.r i)^2/p.r i ≤
      16*u^3*M^2/β := by
    by_cases hi : i = j
    · subst i
      rw [sub_self,mul_zero,zero_sub]
      exact le_trans (neg_nonpos.mpr (div_nonneg (by positivity) (p.pos j).le)) (by positivity)
    have hd : |Z i-Z j| ≤ 2*M := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hz i)).1,(abs_le.mp (hz i)).2,
        (abs_le.mp (hz j)).1,(abs_le.mp (hz j)).2]
    exact young hb (p.pos i) (q.pos i) (h1 i hi) (h2 i hi) hd
  have hc := sum_le_sum (s:=univ) (fun i _ => h3 i)
  simp only [sum_sub_distrib,sub_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  rw [← residual hp q,← average_sub,← average_sub] at hc
  have he : objective q (β+h) (L+Z) = objective q β L + expected q Z - h*price q := by
    simp only [objective,expected,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  have hx := entropy_bound q j (show 0 ≤ 3*u by positivity) h2
  change _ ≤ K*(16*u^3*M^2/β) + 6*K*u*h
  linarith [mul_le_mul_of_nonneg_right hx hh]


lemma sq_to_one {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) : z^2 ≤ 1 := by nlinarith

lemma sq_to_self {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) : z^2 ≤ z := by nlinarith

theorem exists_fit (hk : 0 < K) {β : ℝ} (hb : 0 < β) (L : Fin K → ℝ) :
    ∃ p : Root K, Fit p β L := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ L ⟨⟨0,hk⟩,mem_univ _⟩
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  let y (z : ℝ) (i : Fin K) := β/(z+(L i-L j))
  let f (z : ℝ) := ∑ i, (y z i)^2
  have hp (i : Fin K) (z : ℝ) (hz : β ≤ z) : 0 < z+(L i-L j) := by
    linarith [hj i (mem_univ i)]
  have h0 : 1 ≤ f β := by
    have h := single_le_sum (f:=fun i => y β i^2) (fun i _ => sq_nonneg _) (mem_univ j)
    change _ ≤ ∑ i, y β i^2
    apply le_trans _ h
    simp [y,hb.ne']
  have ht : β ≤ β*(K:ℝ) := le_mul_of_one_le_right hb.le hk'
  have h1 : f (β*K) ≤ 1 := by
    have hil (i : Fin K) : y (β*K) i ≤ 1/(K:ℝ) := by
      unfold y
      rw [div_le_div_iff₀ (hp i _ ht) (by positivity)]
      linarith [hj i (mem_univ i)]
    have his (i : Fin K) : y (β*K) i^2 ≤ 1/(K:ℝ) := by
      have hn : 0 < y (β*K) i := div_pos hb (hp i _ ht)
      have hlt : 1/(K:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
      exact (sq_to_self hn.le ((hil i).trans hlt)).trans (hil i)
    apply le_trans (sum_le_sum (s:=univ) (fun i _ => his i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by field_simp)
  have hc : ContinuousOn f (Set.Icc β (β*K)) := by
    apply continuousOn_finset_sum
    intro i _
    exact (continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun z hz => (hp i z hz.1).ne')).pow 2
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' ht hc (show (1:ℝ) ∈ Set.Icc (f (β*K)) (f β)
    from ⟨h1,h0⟩)
  let p : Root K := ⟨y z,fun i => div_pos hb (hp i z hz.1),he⟩
  refine ⟨p,z-L j,?_⟩
  intro i
  change (L i+(z-L j))*(β/(z+(L i-L j))) = β
  rw [show L i+(z-L j)=z+(L i-L j) by ring,mul_div_cancel₀ _ (hp i z hz.1).ne']

theorem unique_fit {β : ℝ} (hb : 0 < β) {L : Fin K → ℝ} {p q : Root K}
    (hp : Fit p β L) (hq : Fit q β L) : p = q := by
  have h0 : (∑ i, β * (q.r i-p.r i)^2 / p.r i) = 0 := by
    rw [← residual hp q,(optimal hb.le hp q).antisymm (optimal hb.le hq p),sub_self]
  have he : q.r = p.r := by
    funext i
    have hn (j : Fin K) : 0 ≤ β * (q.r j-p.r j)^2 / p.r j :=
      div_nonneg (by positivity) (p.pos j).le
    have hz := (single_le_sum (s:=univ) (fun j _ => hn j) (mem_univ i)).trans_eq h0
    by_contra h
    exact (div_pos (mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) (p.pos i)).not_ge hz
  cases p
  cases q
  simp only [Root.mk.injEq] at *
  exact he.symm


-- A convex mixture with small estimated gap contains a vertex with small
-- estimated gap. The weight can be arbitrarily small and only has to be positive.
lemma supporting {m : ℕ} {w z : Fin m → ℝ} {g : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hz : ∑ i, w i*z i ≤ g) :
    ∃ i, 0 < w i ∧ z i ≤ g := by
  have hn : ∃ i, 0 < w i := by
    by_contra! he
    have h0 := sum_nonpos (s:=univ) (fun i _ => he i)
    linarith
  by_contra! h
  obtain ⟨i,hi⟩ := hn
  have he (j : Fin m) : w j*g ≤ w j*z j := by
    rcases (hw j).eq_or_lt with hj|hj
    · rw [← hj,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (h j hj).le hj.le
  have hs := sum_lt_sum (s:=univ) (fun j _ => he j)
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (h i hi) hi⟩
  rw [← sum_mul,ht,one_mul] at hs
  exact hs.not_ge hz

def separated (x : Fin K → ℝ) (a : Fin K) (δ : ℝ) :=
  ∀ j, j ≠ a → δ ≤ x j - x a

lemma margin (p : Root K) {δ : ℝ} {x : Fin K → ℝ} {a : Fin K}
    (h : separated x a δ) : δ*(1-p.r a^2) ≤ gap p x a := by
  have he (i : Fin K) :
      (δ*p.r i^2 - if i = a then δ*p.r a^2 else 0) ≤ p.r i^2*(x i-x a) := by
    by_cases hi : i = a
    · simp [hi]
    · rw [if_neg hi]
      linarith [mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg (p.r i))]
  unfold gap
  rw [average_sub]
  have hh := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_sub_distrib,← mul_sum,p.total,sum_ite_eq',if_pos (mem_univ _)] at hh
  linarith

theorem vertices {m : ℕ} {β g Δ : ℝ} (hb : 0 < β) (hg : 0 ≤ g) (hΔ : 0 < Δ)
    (p : Fin m → Root K) (L x : Fin m → Fin K → ℝ) (a : Fin m → Fin K)
    (hf : ∀ v, Fit (p v) β (L v)) (ha : ∀ v, separated (x v) (a v) (Δ/6))
    {w : Fin m → ℝ} (hw : ∀ v, 0 ≤ w v) (ht : ∑ v, w v = 1)
    (i : Fin K) (hi : ∀ v, 0 < w v → i ≠ a v)
    (hz : ∑ v, w v*(L v i-L v (a v)) ≤ g) :
    Δ/12*(β/(β+g))^2 ≤ ∑ v, gap (p v) (x v) (a v) := by
  obtain ⟨v,hv,hd⟩ := supporting (z:=fun j => L j i-L j (a j)) hw ht hz
  have he := mul_le_mul_of_nonneg_left (transfer hb hg (hf v) (hi v hv) hd)
    (show 0 ≤ Δ/6 by positivity)
  have hn (j : Fin m) : 0 ≤ gap (p j) (x j) (a j) := by
    apply le_trans _ (margin (p j) (ha j))
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (sq_to_one ((p j).pos _).le (small _ _)))
  apply le_trans _ (single_le_sum (s:=univ) (fun j _ => hn j) (mem_univ v))
  linarith [margin (p v) (ha v)]


-- Dyadic choice of an increment. It uses only a two-sided square test.
def ratio (β g : ℝ) := β/(β+g)
def budget (β g h : ℝ) := ratio β g * h
def baseQuery (B β g h : ℝ) := min 1 (32*B*budget β g h)
def localQuery (B β g h d : ℝ) :=
  min 1 (32*B*budget β g h * (1+β/(β+d)))

structure Rule (β g h : ℝ) : Prop where
  init : 1024 ≤ β
  gap : 0 ≤ g
  step : 1/β ≤ h
  lower : 1 ≤ (h-1/β)^2*(β+g)
  upper : (h-1/β)^2*(β+g) ≤ 4

namespace Rule
variable {β g h : ℝ} (r : Rule β g h)
include r

lemma pos : 0 < β := by linarith [r.init]
lemma hpos : 0 < h := lt_of_lt_of_le (one_div_pos.mpr r.pos) r.step

lemma unit : 0 < ratio β g ∧ ratio β g ≤ 1 := by
  have hb := r.pos
  have hg := r.gap
  unfold ratio
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma hsmall : h*√β ≤ 3 := by
  have hb := r.pos
  have hu : ((h-1/β)*√β)^2 ≤ 4 := by
    rw [mul_pow,sq_sqrt hb.le]
    linarith [r.upper,mul_nonneg (sq_nonneg (h-1/β)) r.gap]
  have h1 : √β ≤ β := by
    rw [sqrt_le_left hb.le]
    nlinarith [r.init]
  have hc : (1/β)*√β ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    linarith
  have hh : (h-1/β)*√β ≤ 2 := by nlinarith
  linarith

lemma step_size : h ≤ 1 := by
  have hs : 3 ≤ √β := by
    rw [le_sqrt (by norm_num) r.pos.le]
    linarith [r.init]
  linarith [r.hsmall,mul_le_mul_of_nonneg_left hs r.hpos.le]

lemma floor : 1/(β+g) ≤ budget β g h := by
  have hb := r.pos
  have hg := r.gap
  unfold budget
  exact le_trans (le_of_eq (show 1/(β+g) = ratio β g*(1/β) by
    unfold ratio; field_simp)) (mul_le_mul_of_nonneg_left r.step r.unit.1.le)

lemma square : ratio β g ≤ β*h^2 := by
  have hb := r.pos
  have hg := r.gap
  unfold ratio
  rw [div_le_iff₀ (by positivity),mul_assoc]
  apply le_mul_of_one_le_right hb.le
  have hr : h-1/β ≤ h := sub_le_self _ (by positivity)
  exact r.lower.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr r.step) hr 2) (by positivity))

lemma query {B : ℝ} (hb : 1 ≤ B) (hh : 32*B ≤ β) {d : ℝ} (hd : 0 ≤ d) :
    budget β g h ≤ baseQuery B β g h ∧
    32*B/(β+g) ≤ baseQuery B β g h ∧
    baseQuery B β g h ≤ localQuery B β g h d ∧
    localQuery B β g h d ≤ 64*B*budget β g h := by
  have he := r.pos
  have hg := r.gap
  have hp : 0 < B := by linarith
  have hc : 0 < budget β g h := mul_pos r.unit.1 r.hpos
  have hm : 1 ≤ 32*B := by linarith
  have hu : 0 ≤ β/(β+d) := by positivity
  have hv : β/(β+d) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold baseQuery localQuery
  refine ⟨le_min ?_ (le_mul_of_one_le_left hc.le hm),le_min ?_ ?_,?_,?_⟩
  · exact (mul_le_of_le_one_right r.unit.1.le r.step_size).trans r.unit.2
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · convert mul_le_mul_of_nonneg_left r.floor (show 0 ≤ 32*B by positivity) using 1
    ring
  · exact min_le_min_left _ (le_mul_of_one_le_right (by positivity) (by linarith))
  · exact (min_le_right _ _).trans (by
      linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 32*B*budget β g h by positivity)])

lemma match_cost {ρ : ℝ} (hρ : budget β g h ≤ ρ) :
    (ratio β g)^3/(β*ρ) ≤ budget β g h := by
  have h0 := r.unit.1
  have h1 := r.hpos
  have hp := r.pos
  have hc : 0 < ρ := (mul_pos h0 h1).trans_le hρ
  rw [div_le_iff₀ (by positivity)]
  unfold budget at *
  linarith [mul_le_mul_of_nonneg_left r.square (sq_nonneg (ratio β g)),
    mul_le_mul_of_nonneg_left hρ (show 0 ≤ β * ratio β g * h by positivity)]


lemma large {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hτ : 9 ≤ ε^2*β*ratio β g) : h ≤ ε*ratio β g := by
  have hb := r.pos
  have hu := r.unit.1
  have hg := r.gap
  have hx : β*(h-1/β)^2 ≤ 4*ratio β g := by
    unfold ratio
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left r.upper hb.le]
  have hsq : (h-1/β)^2 ≤ ((2/3)*ε*ratio β g)^2 := by
    rw [← mul_le_mul_iff_right₀ hb]
    linarith [mul_le_mul_of_nonneg_right hτ hu.le]
  have hc : h-1/β ≤ (2/3)*ε*ratio β g :=
    le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_pos (by positivity)))
  have hd : 1/β ≤ (1/3)*ε*ratio β g := by
    rw [div_le_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_right (sq_to_self he.le he')
      (show 0 ≤ β*ratio β g by positivity)]
  linarith

lemma log_increment : h/β ≤ 2*(log (β+h)-log β) := by
  have hb := r.pos
  have hh := r.hpos
  have hx := log_le_sub_one_of_pos (show 0 < β/(β+h) by positivity)
  rw [log_div hb.ne' (by positivity)] at hx
  have he : h/β ≤ 2*(1-β/(β+h)) := by
    field_simp
    nlinarith [r.step_size,r.init]
  linarith

lemma charge {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    budget β g h ≤ ε*(ratio β g)^2 + (18/ε^2)*(log (β+h)-log β) := by
  have hb := r.pos
  have hh := r.hpos
  have hu := r.unit.1
  by_cases hτ : 9 ≤ ε^2*β*ratio β g
  · have hl : 0 ≤ log (β+h)-log β := sub_nonneg.mpr
      (log_le_log hb (le_add_of_nonneg_right hh.le))
    apply le_add_of_le_of_nonneg _ (by positivity)
    unfold budget
    linarith [mul_le_mul_of_nonneg_left (r.large he he' hτ) hu.le]
  · have hu' : ratio β g ≤ 9/ε^2/β := by
      rw [le_div_iff₀ hb,le_div_iff₀ (by positivity)]
      linarith
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      budget β g h ≤ (9/ε^2/β)*h := mul_le_mul_of_nonneg_right hu' hh.le
      _ = (9/ε^2)*(h/β) := by ring
      _ ≤ _ := by
        apply le_trans (mul_le_mul_of_nonneg_left r.log_increment (show 0 ≤ 9/ε^2 by positivity))
        exact le_of_eq (by ring)

lemma growth : (β+h)*√(β+h)-β*√β ≤ 7 := by
  have hb := r.pos
  have hh := r.hpos
  have hl : √(β+h) ≤ (3/2)*√β := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt hb.le]
    linarith [r.init,r.step_size]
  have hs : 2*√β*(√(β+h)-√β) ≤ h := by
    nlinarith [sq_nonneg (√(β+h)-√β),sq_sqrt hb.le,sq_sqrt (add_pos hb hh).le]
  have he := mul_le_mul_of_nonneg_left hs (sqrt_nonneg β)
  have hi : √β * (2*√β*(√(β+h)-√β)) = 2*β*(√(β+h)-√β) := by
    rw [← mul_assoc,show √β*(2*√β) = 2*β by
      linarith [sq_sqrt hb.le]]
  rw [hi] at he
  linarith [r.hsmall,mul_le_mul_of_nonneg_left hl hh.le]

end Rule

theorem global_bound {n : ℕ} {β g h : ℕ → ℝ}
    (hs : ∀ i < n, Rule (β i) (g i) (h i)) (hh : ∀ i < n, β (i+1) = β i+h i)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    (∑ i ∈ range n, budget (β i) (g i) (h i)) ≤ β n-β 0 ∧
    β n*√(β n) ≤ β 0*√(β 0) + 7*n ∧
    (∑ i ∈ range n, budget (β i) (g i) (h i)) ≤
      ε*(∑ i ∈ range n, (ratio (β i) (g i))^2) + (18/ε^2)*(log (β n)-log (β 0)) := by
  constructor
  · have hb (i : ℕ) (hi : i ∈ range n) :
        budget (β i) (g i) (h i) ≤ β (i+1) - β i := by
      have hr := hs i (mem_range.mp hi)
      rw [hh i (mem_range.mp hi),add_sub_cancel_left]
      exact mul_le_of_le_one_left hr.hpos.le hr.unit.2
    simpa only [sum_range_sub] using sum_le_sum hb
  constructor
  · have ha (i : ℕ) (hi : i ∈ range n) :
        β (i+1)*√(β (i+1))-β i*√(β i) ≤ 7 := by
      rw [hh i (mem_range.mp hi)]
      exact (hs i (mem_range.mp hi)).growth
    have hx := sum_le_sum ha
    rw [sum_range_sub (fun i => β i*√(β i)),sum_const,card_range,nsmul_eq_mul] at hx
    linarith
  · have ha (i : ℕ) (hi : i ∈ range n) :
        budget (β i) (g i) (h i) ≤ ε*(ratio (β i) (g i))^2 +
        (18/ε^2)*(log (β (i+1))-log (β i)) := by
      rw [hh i (mem_range.mp hi)]
      exact (hs i (mem_range.mp hi)).charge he he'
    have hx := sum_le_sum ha
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub (fun i => log (β i))] at hx
    exact hx


-- Track potential relative to an arbitrary fixed action.
def rel (p : Root K) (β : ℝ) (L : Fin K → ℝ) (a : Fin K) := objective p β L - L a

lemma rel_end {p : Root K} {β : ℝ} {L : Fin K → ℝ} (hb : 0 < β)
    (hf : Fit p β L) (a : Fin K) : rel p β L a ≤ 0 := by
  obtain ⟨c,hc⟩ := hf
  have he (i : Fin K) : p.r i^2*L i = β*p.r i-c*p.r i^2 := by
    linarith [congrArg (fun z => z*p.r i) (hc i)]
  have hu : 1 ≤ ∑ i, p.r i := p.total.ge.trans
    (sum_le_sum (fun i _ => sq_to_self (p.pos i).le (small p i)))
  have hl : 0 < L a+c := pos_of_mul_pos_left
    (show 0 < (L a+c)*p.r a by rw [hc a]; exact hb) (p.pos a).le
  have ha := mul_le_of_le_one_right hl.le (small p a)
  rw [hc a] at ha
  simp only [rel,objective,price,expected,he,sum_sub_distrib,← mul_sum,p.total]
  linarith [mul_le_mul_of_nonneg_left hu hb.le]

lemma rel_start (p : Root K) {β : ℝ} {L : Fin K → ℝ} (hb : 0 < β)
    {A : ℝ} (hA : ∀ i, |L i| ≤ A) (a : Fin K) :
    -(2*A + 2*β*√(K:ℝ)) ≤ rel p β L a := by
  have hs : ∑ i, p.r i ≤ √(K:ℝ) := by
    apply (le_sqrt (sum_nonneg (fun i _ => (p.pos i).le)) (by positivity)).mpr
    simpa [p.total] using sum_mul_sq_le_sq_mul_sq univ p.r (fun _ => (1:ℝ))
  have ht : -A ≤ expected p L := by
    have h := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (abs_le.mp (hA i)).1 (sq_nonneg (p.r i)))
    rw [← sum_mul,p.total,one_mul] at h
    exact h
  unfold rel objective price
  linarith [(abs_le.mp (hA a)).2,mul_le_mul_of_nonneg_left hs hb.le]

def coefficient (B : ℝ) (K : ℕ) := 64*K^2*B+6*(K:ℝ)
def diff (p : Root K) (a : Fin K) (x Z : Fin K → ℝ) (B β g M ρ : ℝ) :=
  gap p x a - gap p Z a + (K:ℝ)*(16*(ratio β g)^3/β)*(M^2-4*K*B/ρ)

-- Only the M² term of this difference need be biased, in the good direction.
theorem increments {B β g h ρ M : ℝ} {L Z : Fin K → ℝ} {p q : Root K}
    (hr : Rule β g h) (hB : 0 ≤ B) (hρ : budget β g h ≤ ρ)
    (hp : Fit p β L) (hq : Fit q (β+h) (L+Z)) {j : Fin K}
    (hg' : ∀ i, i ≠ j → g ≤ L i - L j)
    (hz : ∀ i, |Z i| ≤ M) (hm : 16*M ≤ β+g)
    (x : Fin K → ℝ) (a : Fin K) :
    gap p x a ≤ rel q (β+h) (L+Z) a - rel p β L a +
      coefficient B K*budget β g h + diff p a x Z B β g M ρ := by
  have hu : h ≤ β := by linarith [hr.init,hr.step_size]
  have h0 := paid_step hr.pos hr.gap hr.hpos.le hu hp hq hg' hz hm
  have ht := mul_le_mul_of_nonneg_left (hr.match_cost hρ)
    (show 0 ≤ 64*(K:ℝ)^2*B by positivity)
  have hi : (K:ℝ)*(16*(ratio β g)^3/β)*(4*K*B/ρ) =
      64*(K:ℝ)^2*B*((ratio β g)^3/(β*ρ)) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hj : (K:ℝ)*(16*(ratio β g)^3/β)*M^2 = (K:ℝ)*(16*(ratio β g)^3*M^2/β) := by ring
  unfold rel coefficient diff
  simp only [gap,Pi.add_apply]
  rw [mul_sub,hj,hi]
  unfold budget ratio at *
  linarith


-- A trace covers any one evaluation point, even off the support.
structure Trace (K n : ℕ) (B : ℝ) (β g h : ℕ → ℝ) where
  p : ℕ → Root K
  L : ℕ → Fin K → ℝ
  Z : ℕ → Fin K → ℝ
  M : ℕ → ℝ
  ρ : ℕ → ℝ
  j : ℕ → Fin K
  step : ∀ t < n, Rule (β t) (g t) (h t)
  regularize : ∀ t < n, β (t+1) = β t+h t
  update : ∀ t < n, L (t+1) = L t + Z t
  fitted : ∀ t ≤ n, Fit (p t) (β t) (L t)
  lead : ∀ t < n, ∀ i, i ≠ j t → g t ≤ L t i - L t (j t)
  bounded : ∀ t < n, ∀ i, |Z t i| ≤ M t
  scale : ∀ t < n, 16*M t ≤ β t+g t
  paid : ∀ t < n, budget (β t) (g t) (h t) ≤ ρ t

variable {n : ℕ} {B : ℝ} {β g h : ℕ → ℝ}

def Q (β g h : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, budget (β i) (g i) (h i)
def initialCost (K : ℕ) (A b : ℝ) := 2*A + 2*b*√(K:ℝ)
def excess (s : Trace K n B β g h) (x : ℕ → Fin K → ℝ) (a : Fin K) :=
  ∑ i ∈ range n, gap (s.p i) (x i) a
def noise (s : Trace K n B β g h) (x : ℕ → Fin K → ℝ) (a : Fin K) :=
  ∑ i ∈ range n, diff (s.p i) a (x i) (s.Z i) B (β i) (g i) (s.M i) (s.ρ i)

theorem pointwise (s : Trace K n B β g h) (hb : 0 < β 0) (hB : 0 ≤ B)
    {A : ℝ} (ha : ∀ i, |s.L 0 i| ≤ A) (x : ℕ → Fin K → ℝ) (a : Fin K) :
    excess s x a ≤ initialCost K A (β 0) + coefficient B K * Q β g h n + noise s x a := by
  let φ (t : ℕ) := rel (s.p t) (β t) (s.L t) a
  have he (i : ℕ) (hi : i ∈ range n) : gap (s.p i) (x i) a ≤ φ (i+1) - φ i +
      coefficient B K*budget (β i) (g i) (h i) +
      diff (s.p i) a (x i) (s.Z i) B (β i) (g i) (s.M i) (s.ρ i) := by
    have ht := mem_range.mp hi
    have hh := s.fitted (i+1) ht
    unfold φ
    rw [s.regularize i ht,s.update i ht] at hh ⊢
    exact increments (s.step i ht) hB (s.paid i ht) (s.fitted i ht.le) hh (s.lead i ht)
      (s.bounded i ht) (s.scale i ht) _ _
  have hend : 0 < β n := by
    by_cases hn : n = 0
    · rw [hn]; exact hb
    obtain ⟨i,heq⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hi : i < n := by omega
    have hu : β n = β i + h i := by rw [← s.regularize i hi,heq]
    rw [hu]
    exact add_pos (s.step i hi).pos (s.step i hi).hpos
  have hs := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_range_sub,← mul_sum] at hs
  have h0 : -initialCost K A (β 0) ≤ φ 0 := rel_start (s.p 0) hb ha a
  have hf : φ n ≤ 0 := rel_end hend (s.fitted n le_rfl) a
  unfold excess Q noise
  linarith

theorem log_time (hs : ∀ i < n, Rule (β i) (g i) (h i))
    (hh : ∀ i < n, β (i+1) = β i+h i) (hb : 1 ≤ β 0) :
    log (β n) - log (β 0) ≤ log ((n:ℝ)+1) := by
  have he (i : ℕ) (hi : i ∈ range n) : β (i+1)-β i ∈ Set.Icc (0:ℝ) 1 := by
    have ht := mem_range.mp hi
    rw [hh i ht,add_sub_cancel_left]
    exact ⟨(hs i ht).hpos.le,(hs i ht).step_size⟩
  have hl := sum_nonneg (fun i hi => (he i hi).1)
  have hu := sum_le_sum (fun i hi => (he i hi).2)
  rw [sum_range_sub] at hl hu
  rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hu
  have hp : 0 < β n := by linarith
  have h0 : 0 < β 0 := by linarith
  rw [← log_div hp.ne' h0.ne']
  apply log_le_log (by positivity)
  rw [div_le_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n)]


-- A time-varying convex combination over a fixed collection of virtual
-- points. The arms a v are fixed for the whole continuation.
variable {m : ℕ}

def covered (s : Fin m → Trace K n B β g h) (a : Fin m → Fin K) :=
  ∀ t < n, ∃ (i : Fin K) (w : Fin m → ℝ),
    (∀ v, 0 ≤ w v) ∧ (∑ v, w v = 1) ∧
    (∀ v, 0 < w v → i ≠ a v) ∧
    ∑ v, w v*((s v).L t i-(s v).L t (a v)) ≤ g t

theorem summed_vertices (hm : 0 < m) (s : Fin m → Trace K n B β g h)
    (hb : 0 < β 0) (hB : 0 ≤ B) {A : ℝ} (ha : ∀ v i, |(s v).L 0 i| ≤ A)
    (x : Fin m → Fin K → ℝ) (a : Fin m → Fin K) {Δ : ℝ} (hΔ : 0 < Δ)
    (hx : ∀ v, separated (x v) (a v) (Δ/6)) (hc : covered s a) :
    Δ/12*(∑ t ∈ range n, (ratio (β t) (g t))^2) ≤
    m*(initialCost K A (β 0)+coefficient B K*Q β g h n) +
    ∑ v, noise (s v) (fun _ => x v) (a v) := by
  let j : Fin m := ⟨0,hm⟩
  have ht (t : ℕ) (h : t ∈ range n) :
      Δ/12*(ratio (β t) (g t))^2 ≤ ∑ v, gap ((s v).p t) (x v) (a v) := by
    have hi := mem_range.mp h
    obtain ⟨i,w,hw,hs,he,hu⟩ := hc t hi
    exact vertices ((s j).step t hi).pos ((s j).step t hi).gap hΔ
      (fun v => (s v).p t) (fun v => (s v).L t) x a
      (fun v => (s v).fitted t hi.le) hx hw hs i he hu
  have h0 := sum_le_sum ht
  rw [← mul_sum,sum_comm] at h0
  refine h0.trans ?_
  have he := sum_le_sum (s:=univ)
    (fun v _ => pointwise (s v) hb hB (ha v) (fun _ => x v) (a v))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he

lemma absorb {a b c d e f q u : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e)
    (hd : 0 < d) (ha : e*c ≤ d/2)
    (h : d*u ≤ a + c*q + b) (h' : q ≤ e*u + f) :
    q ≤ (2*e/d)*(a+b)+2*f := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left h he,
    mul_le_mul_of_nonneg_left h' hd.le,mul_le_mul_of_nonneg_right ha hq]

theorem stochastic (hm : 0 < m) (s : Fin m → Trace K n B β g h)
    (hb : 1 ≤ β 0) (hB : 0 ≤ B) {A : ℝ} (ha : ∀ v i, |(s v).L 0 i| ≤ A)
    (x : Fin m → Fin K → ℝ) (a : Fin m → Fin K) {Δ : ℝ} (hΔ : 0 < Δ)
    (hx : ∀ v, separated (x v) (a v) (Δ/6)) (hc : covered s a)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (he'' : ε*(m*coefficient B K) ≤ Δ/24) :
    Q β g h n ≤ (24*ε/Δ) * (m*initialCost K A (β 0) +
      ∑ v, noise (s v) (fun _ => x v) (a v)) + (36/ε^2)*log ((n:ℝ)+1) := by
  let j : Fin m := ⟨0,hm⟩
  have hs := (s j).step
  have ht := (s j).regularize
  have hq : 0 ≤ Q β g h n := by
    unfold Q
    exact sum_nonneg (fun i hi => mul_nonneg (hs i (mem_range.mp hi)).unit.1.le
      (hs i (mem_range.mp hi)).hpos.le)
  have hv := summed_vertices hm s (by linarith) hB ha x a hΔ hx hc
  rw [mul_add,← mul_assoc (m:ℝ)] at hv
  have hu := (global_bound hs ht he he').2.2
  have ha' : ε*(m*coefficient B K) ≤ Δ/12/2 := by linarith
  have hu' := hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_time hs ht hb)
    (show 0 ≤ 18/ε^2 by positivity)))
  have h0 := absorb hq he.le (show 0 < Δ/12 by positivity) ha'
    hv hu'
  convert h0 using 1
  ring


-- Inverse-covariance weighting over a finite support. Dual specifies the
-- linear system for the inverse applied to a test vector.
def dot {d : ℕ} (x y : Fin d → ℝ) := ∑ j, x j * y j
def inner {d : ℕ} (μ : Fin m → ℝ) (X : Fin m → Fin d → ℝ)
    (u v : Fin d → ℝ) := ∑ i, μ i * (dot (X i) u * dot (X i) v)
def dual {d : ℕ} (μ : Fin m → ℝ) (X : Fin m → Fin d → ℝ)
    (z u : Fin d → ℝ) := ∀ v, inner μ X u v = dot z v

section Inverse
variable {d : ℕ} {D p : Fin m → ℝ} {X : Fin m → Fin d → ℝ}
    {z u v : Fin d → ℝ} {ρ : ℝ}

lemma covariance (hρ : 0 < ρ) (hD : ∀ i, 0 ≤ D i) (hp : ∀ i, ρ ≤ p i)
    (hu : dual (D*p) X z u) (hv : dual D X z v) :
    inner (D*p) X u u ≤ inner D X v v / ρ := by
  have he (i : Fin m) :
      2*ρ*(D i*(dot (X i) v * dot (X i) u)) -
        ρ*((D*p) i*(dot (X i) u * dot (X i) u)) ≤ D i*(dot (X i) v * dot (X i) v) := by
    rw [Pi.mul_apply]
    have hr : 0 ≤ (dot (X i) v - ρ*dot (X i) u)^2 +
        ρ*(p i-ρ)*dot (X i) u^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr (hp i))) (sq_nonneg _))
    linarith [mul_nonneg (hD i) hr]
  have ht := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at ht
  change 2*ρ*inner D X v u - ρ*inner (D*p) X u u ≤ inner D X v v at ht
  rw [hv u,← hu u] at ht
  rw [le_div_iff₀ hρ]
  linarith

lemma cross (hD : ∀ i, 0 ≤ D i) (X : Fin m → Fin d → ℝ) (u v : Fin d → ℝ) :
    (inner D X u v)^2 ≤ inner D X u u * inner D X v v := by
  have he (a b : Fin d → ℝ) (i : Fin m) :
      (√(D i)*dot (X i) a) * (√(D i)*dot (X i) b) = D i*(dot (X i) a*dot (X i) b) := by
    rw [mul_mul_mul_comm,← pow_two,sq_sqrt (hD i)]
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => √(D i)*dot (X i) u)
    (fun i => √(D i)*dot (X i) v)
  simp only [pow_two,he] at hs
  rw [pow_two]
  exact hs

theorem leverage {B : ℝ} (hB : 0 < B) (hρ : 0 < ρ) (hD : ∀ i, 0 ≤ D i)
    (hp : ∀ i, ρ ≤ p i) (hu : dual (D*p) X z u) (hv : dual D X z v)
    (hz : dot z v ≤ 4*B) (i : Fin m) {a b : Fin d → ℝ}
    (ha : dual (D*p) X (X i) a) (hb : dual D X (X i) b)
    (hx : dot (X i) b ≤ B) : |dot (X i) u| ≤ 2*B/ρ ∧ inner (D*p) X u u ≤ 4*B/ρ := by
  have hm (j : Fin m) : 0 ≤ (D*p) j := mul_nonneg (hD j) (hρ.le.trans (hp j))
  have h1 := covariance hρ hD hp hu hv
  have h2 := covariance hρ hD hp ha hb
  rw [hv v] at h1
  rw [hb b] at h2
  have hu' := h1.trans (div_le_div_of_nonneg_right hz hρ.le)
  have ha' := h2.trans (div_le_div_of_nonneg_right hx hρ.le)
  refine ⟨?_,hu'⟩
  have hs := cross hm X a u
  rw [ha u] at hs
  have h0 : 0 ≤ inner (D*p) X u u :=
    sum_nonneg (fun j _ => mul_nonneg (hm j) (mul_self_nonneg _))
  have hc := hs.trans (mul_le_mul ha' hu' h0 (by positivity))
  have hd : B/ρ*(4*B/ρ) = (2*B/ρ)^2 := by ring
  rw [hd,sq_le_sq,abs_of_pos (by positivity : 0 < 2*B/ρ)] at hc
  exact hc

-- first and second are conditional moments of 1[queried]*Y on each context.
theorem observed (hu : dual (D*p) X z u) (hD : ∀ i, 0 ≤ D i)
    (θ : Fin d → ℝ) (first second : Fin m → ℝ)
    (h1 : ∀ i, first i = p i * dot (X i) θ) (h2 : ∀ i, second i ≤ p i) :
    (∑ i, D i * (dot (X i) u * first i)) = dot z θ ∧
    (∑ i, D i * (dot (X i) u ^ 2 * second i)) ≤ inner (D*p) X u u := by
  constructor
  · rw [← hu θ]
    refine sum_congr rfl ?_
    intro i _
    rw [h1,Pi.mul_apply]
    ring
  · apply sum_le_sum
    intro i _
    rw [Pi.mul_apply]
    linarith [mul_le_mul_of_nonneg_left (h2 i) (mul_nonneg (hD i) (sq_nonneg (dot (X i) u)))]

end Inverse


-- The random remainder is bounded pointwise by predictable multiples of
-- centered first moments and upper-centered second moments. No conditional
-- independence between observations of different arms is used.
theorem centered (p : Root K) (a j : Fin K) (x Z : Fin K → ℝ)
    (B β g ρ : ℝ) (hb : 0 < β) (hg : 0 ≤ g) :
    diff p a x Z B β g |Z j| ρ ≤
      (∑ i, (p.r i^2 - if i = a then 1 else 0)*(x i-Z i)) +
      (K:ℝ)*(16*(ratio β g)^3/β)*(∑ i, (Z i^2-4*B/ρ)) := by
  have he (i : Fin K) : (p.r i^2 - if i = a then 1 else 0)*(x i-Z i) =
      p.r i^2*x i-p.r i^2*Z i - (if i = a then x i-Z i else 0) := by
    by_cases h : i = a <;> simp [h] <;> ring
  have hf : (∑ i, if i = a then x i-Z i else 0) = x a - Z a := by simp
  have hu : |Z j|^2 ≤ ∑ i, Z i^2 := by
    rw [sq_abs]
    exact single_le_sum (s:=univ) (f:=fun i => Z i^2) (fun i _ => sq_nonneg _) (mem_univ j)
  have ht : 0 < ratio β g := by unfold ratio; positivity
  simp only [he,sum_sub_distrib,hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (K:ℝ)*(4*B/ρ) = 4*K*B/ρ := by ring
  rw [hn]
  unfold diff gap expected
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (K:ℝ)*(16*(ratio β g)^3/β) by positivity)]

theorem charges {β g h B c : ℝ} (r : Rule β g h) (hB : 1 ≤ B)
    (hf : 32*B ≤ β) (hc : 0 ≤ c) (d : Fin K → ℝ) (hd : ∀ i, 0 ≤ d i) :
    c*(∑ i, localQuery B β g h (d i)) ≤ 64*c*K*B*budget β g h := by
  have hs := sum_le_sum (s:=univ) (fun i _ => (r.query hB hf (hd i)).2.2.2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith [mul_le_mul_of_nonneg_left hs hc]


-- Calibration with estimated and true minimum gaps G and Δ.
theorem certificate {G Δ R B : ℝ} (hB : 1 ≤ B) (hΔ : 0 < Δ) (h2 : Δ ≤ 2)
    (he : |G-Δ| ≤ 2*R) (hg : 4*R < G) :
    Δ/(12*B) ≤ min 1 (G/(8*B)) ∧ G/2 ≤ Δ ∧ Δ ≤ 3*G/2 ∧
      Δ/6 ≤ Δ-2*min 1 (G/(8*B))*√B ∧ 2*min 1 (G/(8*B))*B ≤ G/4 := by
  have hb : 0 < B := by linarith
  have h0 := (abs_le.mp he).1
  have h1 := (abs_le.mp he).2
  have h3 : 0 < G := by linarith
  have hl : √B ≤ B := (sqrt_le_left hb.le).mpr (by nlinarith)
  have hu : 2*min 1 (G/(8*B))*B ≤ G/4 := by
    have hx := min_le_right (1:ℝ) (G/(8*B))
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  refine ⟨le_min ?_ ?_,by linarith,by linarith,?_,hu⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (show Δ ≤ 3*G/2 by linarith) hb.le]
  · linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*min 1 (G/(8*B)) by positivity)]

-- A point with coordinate offset l1 norm at most r is a convex mixture
-- of the 2d signed vertices. The identity holds for every affine score.
theorem hull {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (y : Fin d → ℝ)
    (hy : (∑ i, |y i|) ≤ r) :
    ∃ w v : Fin d → ℝ, (∀ i, 0 ≤ w i ∧ 0 ≤ v i) ∧ (∑ i, (w i+v i)) = 1 ∧
      ∀ (z : ℝ) (s : Fin d → ℝ),
      (∑ i, (w i*(z+r*s i)+v i*(z-r*s i))) = z+∑ i, y i*s i := by
  let c := (r-∑ i, |y i|)/(d:ℝ)
  let w (i : Fin d) := (|y i|+c+y i)/(2*r)
  let v (i : Fin d) := (|y i|+c-y i)/(2*r)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hy) (by positivity)
  have hn (i : Fin d) : 0 ≤ w i ∧ 0 ≤ v i := by
    exact ⟨div_nonneg (by linarith [neg_le_abs (y i)]) (by positivity),
      div_nonneg (by linarith [le_abs_self (y i)]) (by positivity)⟩
  have he (i : Fin d) : w i+v i = (|y i|+c)*r⁻¹ := by
    unfold w v
    ring
  have ht : (∑ i, (w i+v i)) = 1 := by
    simp only [he,← sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),add_sub_cancel,
      mul_inv_cancel₀ hr.ne']
  refine ⟨w,v,hn,ht,?_⟩
  intro z s
  have hv (i : Fin d) : w i*(z+r*s i)+v i*(z-r*s i) =
      (w i+v i)*z + y i*s i := by
    unfold w v
    field_simp
    ring
  simp only [hv,sum_add_distrib,← sum_mul]
  rw [sum_add_distrib] at ht
  rw [ht,one_mul]


end


example : ∀ {K : ℕ}, 0 < K → ∀ {β : ℝ}, 0 < β → ∀ L : Fin K → ℝ, ∃ p : Root K, Fit p β L := FrontierRL.Paid520.exists_fit
#print axioms FrontierRL.Paid520.exists_fit
example : ∀ {K : ℕ} {β : ℝ}, 0 < β → ∀ {L : Fin K → ℝ} {p q : Root K}, Fit p β L → Fit q β L → p = q := FrontierRL.Paid520.unique_fit
#print axioms FrontierRL.Paid520.unique_fit
example : ∀ {K : ℕ} {β : ℝ} {L : Fin K → ℝ} {p : Root K}, Fit p β L → ∀ q : Root K, objective q β L - objective p β L = ∑ i, β * (q.r i-p.r i)^2 / p.r i := FrontierRL.Paid520.residual
#print axioms FrontierRL.Paid520.residual
example : ∀ {G Δ R B : ℝ}, 1 ≤ B → 0 < Δ → Δ ≤ 2 → |G-Δ| ≤ 2*R → 4*R < G → Δ/(12*B) ≤ min 1 (G/(8*B)) ∧ G/2 ≤ Δ ∧ Δ ≤ 3*G/2 ∧ Δ/6 ≤ Δ-2*min 1 (G/(8*B))*√B ∧ 2*min 1 (G/(8*B))*B ≤ G/4 := FrontierRL.Paid520.certificate
#print axioms FrontierRL.Paid520.certificate
example : ∀ {d : ℕ}, 0 < d → ∀ {r : ℝ}, 0 < r → ∀ y : Fin d → ℝ, (∑ i, |y i|) ≤ r → ∃ w v : Fin d → ℝ, (∀ i, 0 ≤ w i ∧ 0 ≤ v i) ∧ (∑ i, (w i+v i)) = 1 ∧ ∀ (z : ℝ) (s : Fin d → ℝ), (∑ i, (w i*(z+r*s i)+v i*(z-r*s i))) = z+∑ i, y i*s i := FrontierRL.Paid520.hull
#print axioms FrontierRL.Paid520.hull
example : ∀ {K m : ℕ} {β g Δ : ℝ}, 0 < β → 0 ≤ g → 0 < Δ → ∀ (p : Fin m → Root K) (L x : Fin m → Fin K → ℝ) (a : Fin m → Fin K), (∀ v, Fit (p v) β (L v)) → (∀ v, separated (x v) (a v) (Δ/6)) → ∀ {w : Fin m → ℝ}, (∀ v, 0 ≤ w v) → ∑ v, w v = 1 → ∀ i : Fin K, (∀ v, 0 < w v → i ≠ a v) → ∑ v, w v*(L v i-L v (a v)) ≤ g → Δ/12*(β/(β+g))^2 ≤ ∑ v, gap (p v) (x v) (a v) := FrontierRL.Paid520.vertices
#print axioms FrontierRL.Paid520.vertices
example : ∀ {K : ℕ} {β g h M : ℝ} {L Z : Fin K → ℝ} {p q : Root K} {j : Fin K}, 0 < β → 0 ≤ g → 0 ≤ h → h ≤ β → Fit p β L → Fit q (β+h) (L+Z) → (∀ i, i ≠ j → g ≤ L i - L j) → (∀ i, |Z i| ≤ M) → 16*M ≤ β+g → expected p Z - (objective q (β+h) (L+Z) - objective p β L) ≤ K*(16*(β/(β+g))^3*M^2/β) + 6*K*(β/(β+g))*h := FrontierRL.Paid520.paid_step
#print axioms FrontierRL.Paid520.paid_step
example : ∀ {K : ℕ} {β g h B c : ℝ}, Rule β g h → 1 ≤ B → 32*B ≤ β → 0 ≤ c → ∀ d : Fin K → ℝ, (∀ i, 0 ≤ d i) → c*(∑ i, localQuery B β g h (d i)) ≤ 64*c*K*B*budget β g h := FrontierRL.Paid520.charges
#print axioms FrontierRL.Paid520.charges
example : ∀ {n : ℕ} {β g h : ℕ → ℝ}, (∀ i < n, Rule (β i) (g i) (h i)) → (∀ i < n, β (i+1) = β i+h i) → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → (∑ i ∈ range n, budget (β i) (g i) (h i)) ≤ β n-β 0 ∧ β n*√(β n) ≤ β 0*√(β 0) + 7*n ∧ (∑ i ∈ range n, budget (β i) (g i) (h i)) ≤ ε*(∑ i ∈ range n, (ratio (β i) (g i))^2) + (18/ε^2)*(log (β n)-log (β 0)) := FrontierRL.Paid520.global_bound
#print axioms FrontierRL.Paid520.global_bound
example : ∀ {K n : ℕ} {B : ℝ} {β g h : ℕ → ℝ} (s : Trace K n B β g h), 0 < β 0 → 0 ≤ B → ∀ {A : ℝ}, (∀ i, |s.L 0 i| ≤ A) → ∀ (x : ℕ → Fin K → ℝ) (a : Fin K), excess s x a ≤ initialCost K A (β 0) + coefficient B K * Q β g h n + noise s x a := FrontierRL.Paid520.pointwise
#print axioms FrontierRL.Paid520.pointwise
example : ∀ {K n : ℕ} {B : ℝ} {β g h : ℕ → ℝ} {m : ℕ}, 0 < m → ∀ s : Fin m → Trace K n B β g h, 1 ≤ β 0 → 0 ≤ B → ∀ {A : ℝ}, (∀ v i, |(s v).L 0 i| ≤ A) → ∀ (x : Fin m → Fin K → ℝ) (a : Fin m → Fin K) {Δ : ℝ}, 0 < Δ → (∀ v, separated (x v) (a v) (Δ/6)) → covered s a → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ε*(m*coefficient B K) ≤ Δ/24 → Q β g h n ≤ (24*ε/Δ) * (m*initialCost K A (β 0) + ∑ v, noise (s v) (fun _ => x v) (a v)) + (36/ε^2)*log ((n:ℝ)+1) := FrontierRL.Paid520.stochastic
#print axioms FrontierRL.Paid520.stochastic
example : ∀ {m d : ℕ} {D p : Fin m → ℝ} {X : Fin m → Fin d → ℝ} {z u v : Fin d → ℝ} {ρ B : ℝ}, 0 < B → 0 < ρ → (∀ i, 0 ≤ D i) → (∀ i, ρ ≤ p i) → dual (D*p) X z u → dual D X z v → dot z v ≤ 4*B → ∀ (i : Fin m) {a b : Fin d → ℝ}, dual (D*p) X (X i) a → dual D X (X i) b → dot (X i) b ≤ B → |dot (X i) u| ≤ 2*B/ρ ∧ inner (D*p) X u u ≤ 4*B/ρ := FrontierRL.Paid520.leverage
#print axioms FrontierRL.Paid520.leverage
example : ∀ {m d : ℕ} {D p : Fin m → ℝ} {X : Fin m → Fin d → ℝ} {z u : Fin d → ℝ}, dual (D*p) X z u → (∀ i, 0 ≤ D i) → ∀ (θ : Fin d → ℝ) (first second : Fin m → ℝ), (∀ i, first i = p i * dot (X i) θ) → (∀ i, second i ≤ p i) → (∑ i, D i * (dot (X i) u * first i)) = dot z θ ∧ (∑ i, D i * (dot (X i) u ^ 2 * second i)) ≤ inner (D*p) X u u := FrontierRL.Paid520.observed
#print axioms FrontierRL.Paid520.observed
example : ∀ {K : ℕ} (p : Root K) (a j : Fin K) (x Z : Fin K → ℝ) (B β g ρ : ℝ), 0 < β → 0 ≤ g → diff p a x Z B β g |Z j| ρ ≤ (∑ i, (p.r i^2 - if i = a then 1 else 0)*(x i-Z i)) + (K:ℝ)*(16*(ratio β g)^3/β)*(∑ i, (Z i^2-4*B/ρ)) := FrontierRL.Paid520.centered
#print axioms FrontierRL.Paid520.centered

end FrontierRL.Paid520

namespace FrontierRL.Paid520
open Finset Real
noncomputable section

-- §§7–10. Linear scores at the 2d projected points. F is the calibration
-- difference, H any later difference, and τ = H(Σ F)/D_F. The coefficients
-- below represent σx, with σ chosen so that its F-score is positive.
variable {d K m : ℕ}

def probeScore (d : ℕ) (G τ F H : ℝ) := (G*τ + d*(H-F*τ)) / ((d:ℝ)+1)

theorem projected {G τ g z : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hz : 0 ≤ z)
    (hG : 0 < G) (A F H : Fin d → ℝ) (ha : ∀ i, |A i| ≤ 1)
    (hc : G ≤ ∑ i, A i*F i) (hs : (∑ i, A i*H i) ≤ z)
    (hp : ∀ i, g ≤ max 0 (probeScore d G τ (F i) (H i)))
    (hn : ∀ i, g ≤ max 0 (probeScore d G τ (-F i) (-H i))) :
    g ≤ z := by
  by_cases h : g ≤ 0
  · exact h.trans hz
  have hpos := lt_of_not_ge h
  let η := G / (∑ i, A i * F i)
  have hf : 0 < ∑ i, A i * F i := hG.trans_le hc
  have he : 0 < η := div_pos hG hf
  have he' : η ≤ 1 := (div_le_iff₀ hf).mpr (by linarith)
  have hc' : η * (∑ i, A i * F i) = G := div_mul_cancel₀ _ hf.ne'
  have hx : (∑ i, |η*A i|) ≤ (d:ℝ) := by
    have hh (i : Fin d) : |η*A i| ≤ 1 := by
      rw [abs_mul,abs_of_pos he]
      exact (mul_le_of_le_one_right he.le (ha i)).trans he'
    simpa using sum_le_sum (s:=univ) (fun i _ => hh i)
  obtain ⟨w,v,hw,ht,hm⟩ := hull hd (by positivity) (fun i => η*A i) hx
  have h0 := hm (G*τ) (fun i => H i - F i*τ)
  have h1 (b : ℝ) (hb : g ≤ max 0 (b/((d:ℝ)+1))) :
      g*((d:ℝ)+1) ≤ b :=
    (le_div_iff₀ (by positivity)).mp ((le_max_iff.mp hb).resolve_left h)
  have hi (i : Fin d) :
      (w i+v i)*(g*((d:ℝ)+1)) ≤
      w i*(G*τ + (d:ℝ)*(H i-F i*τ)) + v i*(G*τ - (d:ℝ)*(H i-F i*τ)) := by
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (h1 _ (hp i)) (hw i).1) ?_
    apply mul_le_mul_of_nonneg_left _ (hw i).2
    convert h1 _ (hn i) using 1
    ring
  have hu := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [← sum_mul,ht,one_mul,h0] at hu
  have ht' (i : Fin d) :
      η*A i*(H i-F i*τ) = η*(A i*H i) - η*(A i*F i)*τ := by ring
  simp_rw [ht',sum_sub_distrib,← sum_mul,← mul_sum,hc'] at hu
  have hu' := mul_le_mul_of_nonneg_left hs he.le
  linarith [mul_le_of_le_one_left hz he', mul_nonneg hg (Nat.cast_nonneg (α:=ℝ) d)]

-- In the Σ⁻¹ norm, residual slopes are bounded by one, projection can
-- only decrease squared length, and a scaled vertex has length ≤ √B.
theorem residual_coordinate {xv vv xx : ℝ} (hv : 0 < vv) (hx : xx ≤ vv)
    (h : xv^2 ≤ xx*vv) : |xv/vv| ≤ 1 := by
  rw [abs_div,abs_of_pos hv,div_le_iff₀ hv,one_mul]
  rw [← abs_of_pos hv, ← sq_le_sq]
  linarith [mul_le_mul_of_nonneg_right hx hv.le]

theorem projected_size {D G B vv fv : ℝ} (hD : 0 < D)
    (hB : 0 ≤ B) (hg : G^2 ≤ B*D) (hv : vv ≤ B) (n : ℕ) :
    (G^2/D + (n:ℝ)^2*(vv-fv^2/D)) / ((n:ℝ)+1)^2 ≤ B := by
  have hx := (div_le_iff₀ hD).mpr hg
  have hy : vv - fv^2/D ≤ B := sub_le_self _ (by positivity) |>.trans hv
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (n:ℝ)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hB]

theorem pair_margin {G R J Δ y : ℝ} (hj : 1 ≤ J) (hr : 0 ≤ R)
    (he : |G-Δ| ≤ 2*R) (hg : 4*J*R < G) (hy : |y-G/J| ≤ 2*R) :
    Δ/(3*J) ≤ y := by
  have hp : 0 < J := by linarith
  have hl := (abs_le.mp he).1
  have hm := (abs_le.mp hy).1
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le] at hm
  have h0 := (div_le_iff₀ hp).mp hm
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_nonneg (sub_nonneg.mpr hj) hr]

def buy (B β g h w k2 : ℝ) :=
  32*B/(β+g) + budget β g h * max ((w/ratio β g)^3) (k2/B)

-- k2 is the largest squared comparison projection for this arm, or 0.
theorem local_match {β g h B w k2 : ℝ} (r : Rule β g h) (hb : 1 ≤ B)
    (hi : (32*B)^2 ≤ β) (hw : 0 ≤ w) (hu : w ≤ ratio β g)
    (hk : 0 ≤ k2) (hm : k2 ≤ B^2) :
    32*B/(β+g) ≤ buy B β g h w k2 ∧
    buy B β g h w k2 ≤ 33*B*budget β g h ∧
    buy B β g h w k2 ≤ 1/8 ∧
    w^3 * budget β g h ≤ (ratio β g)^3 * buy B β g h w k2 ∧
    k2 * budget β g h ≤ B * buy B β g h w k2 := by
  have hB : 0 < B := by linarith
  have hβ := r.pos
  have hg := r.gap
  have h0 := r.unit.1
  have hh := r.hpos
  have hc : 0 < budget β g h := mul_pos h0 hh
  have hq : w/ratio β g ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  have hl : max ((w/ratio β g)^3) (k2/B) ≤ B := by
    refine max_le ((pow_le_one₀ (by positivity) hq).trans hb) ?_
    rw [div_le_iff₀ hB]
    linarith
  have hz : 0 ≤ max ((w/ratio β g)^3) (k2/B) :=
    le_max_of_le_right (by positivity)
  have hv : 32*B/(β+g) ≤ 1/32 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have ht : B*budget β g h ≤ 3/32 := by
    have hs : 32*B ≤ √β := (le_sqrt (by positivity) hβ.le).mpr hi
    have h1 := mul_le_mul_of_nonneg_left hs hh.le
    have h2 : budget β g h ≤ h := mul_le_of_le_one_left hh.le r.unit.2
    linarith [r.hsmall,mul_le_mul_of_nonneg_left h2 hB.le]
  have hb' := mul_le_mul_of_nonneg_left hl hc.le
  have hf := mul_le_mul_of_nonneg_left r.floor (show 0 ≤ 32*B by positivity)
  rw [← mul_div_assoc,mul_one] at hf
  unfold buy
  refine ⟨le_add_of_nonneg_right (by positivity),by linarith,by linarith,?_,?_⟩
  · have hu' := (le_max_left ((w/ratio β g)^3) (k2/B))
    rw [div_pow,div_le_iff₀ (by positivity), ← div_pow] at hu'
    linarith [mul_le_mul_of_nonneg_right hu' hc.le,
      mul_nonneg (show 0 ≤ (ratio β g)^3 by positivity)
        (show 0 ≤ 32*B/(β+g) by positivity)]
  · have hk' := (le_max_right ((w/ratio β g)^3) (k2/B))
    rw [div_le_iff₀ hB] at hk'
    linarith [mul_le_mul_of_nonneg_right hk' hc.le,
      mul_nonneg hB.le (show 0 ≤ 32*B/(β+g) by positivity)]


-- Cross-leverage control. A local projection term buys a variance
-- guarantee for fixed virtual comparisons, without paying b at every x.
theorem projected_variance {D p : Fin m → ℝ} {X : Fin m → Fin d → ℝ}
    {z u v : Fin d → ℝ} {B b : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hD : ∀ i, 0 ≤ D i) (h1 : ∑ i, D i = 1)
    (hu : dual (D*p) X z u) (hv : dual D X z v)
    (hk : ∀ i, (dot (X i) v)^2 * b ≤ B*p i) :
    inner (D*p) X u u ≤ B/b := by
  have he (i : Fin m) : 2*b*B*(D i*(dot (X i) v*dot (X i) u)) ≤
      B^2*D i + b*B*((D*p) i*(dot (X i) u*dot (X i) u)) := by
    rw [Pi.mul_apply]
    have h0 := mul_le_mul_of_nonneg_right (hk i)
      (show 0 ≤ D i*b*(dot (X i) u)^2 by
        have := hD i
        positivity)
    linarith [mul_nonneg (hD i) (sq_nonneg (b*dot (X i) v*dot (X i) u-B))]
  have ht := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,h1] at ht
  change 2*b*B*inner D X v u ≤ B^2*1 + b*B*inner (D*p) X u u at ht
  rw [hv u,← hu u] at ht
  rw [le_div_iff₀ hb,← mul_le_mul_iff_right₀ hB]
  linarith

def basis (j : Fin d) : Fin d → ℝ := fun k => if j = k then 1 else 0

lemma exchange (μ : Fin m → ℝ) (X : Fin m → Fin d → ℝ) (a b : Fin d → ℝ) :
    inner μ X a b = inner μ X b a := by
  apply sum_congr rfl
  intro i _
  rw [mul_comm (dot (X i) a)]

theorem trace_id {μ : Fin m → ℝ} {X U : Fin m → Fin d → ℝ}
    {V : Fin d → Fin d → ℝ} (hu : ∀ i, dual μ X (X i) (U i))
    (hv : ∀ j, dual μ X (basis j) (V j)) :
    ∑ i, μ i*inner μ X (U i) (U i) = (d:ℝ) := by
  have h0 (i : Fin m) (j : Fin d) : U i j = dot (X i) (V j) := by
    rw [← hu i (V j),exchange,hv j]
    simp [dot,basis]
  have he (i : Fin m) : μ i * inner μ X (U i) (U i) =
      ∑ j, μ i*(dot (X i) (V j)*X i j) := by
    rw [hu i]
    unfold dot
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [h0,mul_comm (X i j)]
    rfl
  have hf (j : Fin d) : (∑ i, μ i*(dot (X i) (V j)*X i j)) = 1 := by
    have hb (x : Fin d → ℝ) : dot x (basis j) = x j := by simp [dot,basis]
    have hs := hv j (basis j)
    unfold inner at hs
    simp_rw [hb] at hs
    simpa [basis] using hs
  simp_rw [he]
  rw [sum_comm]
  simp [hf]

theorem real_variance {D p w H : Fin m → ℝ} {X U : Fin m → Fin d → ℝ}
    {V : Fin d → Fin d → ℝ} {b u : ℝ} (hb : 0 < b)
    (hD : ∀ i, 0 ≤ D i) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, dual (D*p) X (X i) (U i))
    (hv : ∀ j, dual (D*p) X (basis j) (V j))
    (h2 : ∀ i, H i ≤ inner (D*p) X (U i) (U i))
    (hk : ∀ i, (w i)^3 * b ≤ u^3*p i) :
    (∑ i, D i*((w i)^3 * H i)) ≤ d*u^3/b := by
  have he (i : Fin m) :
      D i*((w i)^3 * H i)*b ≤ u^3*((D*p) i*inner (D*p) X (U i) (U i)) := by
    have hi : 0 ≤ inner (D*p) X (U i) (U i) := by
      apply sum_nonneg
      intro j _
      exact mul_nonneg (mul_nonneg (hD _) (hp _)) (mul_self_nonneg _)
    rw [Pi.mul_apply]
    have hl := mul_le_mul_of_nonneg_right (hk i) hi
    have hm := mul_le_mul_of_nonneg_left (h2 i) (show 0 ≤ w i^3 * b by
      have := hw i
      positivity)
    have he' : (w i)^3 * b * H i ≤ u^3*p i * inner (D*p) X (U i) (U i) := hm.trans hl
    linarith [mul_le_mul_of_nonneg_left he' (hD i)]
  have ht := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [← sum_mul,← mul_sum,trace_id hu hv] at ht
  rw [le_div_iff₀ hb]
  linarith


def weightedError (w Z : Fin K → ℝ) : ℝ := ∑ i, (w i)^3*(Z i)^2

lemma weighted_pair {β : ℝ} {p q : Root K} {w Z : Fin K → ℝ} {j : Fin K}
    (hb : 0 < β) (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, w i ≤ w j)
    (hp : ∀ i, i ≠ j → p.r i ≤ w i) (hq : ∀ i, i ≠ j → q.r i ≤ 3*w i)
    (i : Fin K) :
    (p.r i^2-q.r i^2)*(Z i-Z j)-β*(q.r i-p.r i)^2/p.r i ≤
      8/β*weightedError w Z := by
  have nn (k : Fin K) : 0 ≤ w k^3 * Z k^2 := mul_nonneg
    (pow_nonneg (hw _) _) (sq_nonneg _)
  by_cases hi : i = j
  · subst i
    simp only [sub_self,mul_zero,zero_sub]
    have hf : 0 ≤ weightedError w Z := sum_nonneg (fun k _ => nn k)
    exact le_trans (neg_nonpos.mpr (div_nonneg (by positivity) (p.pos j).le)) (by positivity)
  have ht := sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=univ)
    (f:=fun k => w k^3*Z k^2) (subset_univ _) (fun k _ _ => nn k)
  rw [sum_pair hi] at ht
  have hu := young (z:=Z i-Z j) (M:=|Z i-Z j|/2) hb (p.pos i) (q.pos i)
    (hp i hi) (hq i hi) (by linarith)
  apply hu.trans
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hb,div_pow,sq_abs]
  change w i^3*Z i^2+w j^3*Z j^2 ≤ weightedError w Z at ht
  linarith [mul_nonneg (pow_nonneg (hw i) 3) (sq_nonneg (Z i+Z j)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw i) (hl i) 3) (sq_nonneg (Z j))]

-- The leader receives the runner-up weight. For every other arm the
-- denominator is β plus its own score gap.
structure LocalFit (β g : ℝ) (L w : Fin K → ℝ) (j : Fin K) : Prop where
  lead : ∀ i, i ≠ j → g ≤ L i-L j
  localGap : ∀ i, i ≠ j → w i = β/(β+(L i-L j))
  peak : ∀ i, w i ≤ w j
  uniform : w j ≤ ratio β g
  nonneg : ∀ i, 0 ≤ w i

theorem weighted_step {β g h : ℝ} {L Z w : Fin K → ℝ} {p q : Root K} {j : Fin K}
    (r : Rule β g h) (hp : Fit p β L) (hq : Fit q (β+h) (L+Z))
    (f : LocalFit β g L w j) (hz : ∀ i, 16*|Z i| ≤ β+g) :
    expected p Z - (objective q (β+h) (L+Z) - objective p β L) ≤
      8*K/β * weightedError w Z + 6*K*budget β g h := by
  have hb := r.pos
  have hg := r.gap
  have hh := r.hpos
  have hu : h ≤ β := by linarith [r.step_size,r.init]
  have h1 (i : Fin K) (hi : i ≠ j) : p.r i ≤ w i := by
    have hc := f.lead i hi
    rw [f.localGap i hi, le_div_iff₀ (by linarith : 0 < β+(L i-L j))]
    linarith [relative hb hp j i]
  have h2 (i : Fin K) (hi : i ≠ j) : q.r i ≤ 3*w i := by
    have ht := f.lead i hi
    have hs := relative (add_pos hb hh) hq j i
    simp only [Pi.add_apply] at hs
    have hd : 7*(β+(L i-L j)) ≤ 8*(β+h+(L i+Z i-(L j+Z j))) := by
      linarith [hz i,hz j,neg_le_abs (Z i),le_abs_self (Z j)]
    rw [f.localGap i hi,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < β+(L i-L j))]
    linarith [mul_le_mul_of_nonneg_right hd (q.pos i).le]
  have hc := sum_le_sum (s:=univ)
    (fun i _ => weighted_pair (Z:=Z) hb f.nonneg f.peak h1 h2 i)
  simp only [sum_sub_distrib,sub_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  rw [← residual hp q,← average_sub,← average_sub] at hc
  have he : objective q (β+h) (L+Z) = objective q β L + expected q Z - h*price q := by
    simp only [objective,expected,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  have hx := entropy_bound q j (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) r.unit.1.le)
    (fun i hi => (h2 i hi).trans (mul_le_mul_of_nonneg_left
        ((f.peak i).trans f.uniform) (by norm_num)))
  have hv : 8*K/β * weightedError w Z = K*(8/β*weightedError w Z) := by ring
  rw [hv]
  unfold budget
  linarith [mul_le_mul_of_nonneg_right hx hh.le]

-- The same upper bound, after the real-context variance identity for each arm.
theorem average_cost {β g h V : ℝ} (r : Rule β g h) (k n : ℕ)
    (hv : V ≤ k*(n*(ratio β g)^3 / budget β g h)) :
    8*k/β * V + 6*k*budget β g h ≤
      (8*(k:ℝ)^2*n+6*k)*budget β g h := by
  have hb := r.pos
  have he : 8*k/β * (k*(n*(ratio β g)^3 / budget β g h)) =
      8*(k:ℝ)^2*n*((ratio β g)^3/(β*budget β g h)) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 8*(k:ℝ)/β by positivity),
    mul_le_mul_of_nonneg_left (r.match_cost le_rfl) (show 0 ≤ 8*(k:ℝ)^2*n by positivity)]


variable {n : ℕ} {B : ℝ} {β g h : ℕ → ℝ}

-- In the refined proof the ρ field of Trace is a variance scale for the
-- auxiliary comparison, not a lower bound on every real query probability.
-- For the real points this field is unused.
def localNoise (s : Trace K n B β g h) (w x : ℕ → Fin K → ℝ) (a : Fin K)
    (d : ℕ) (t : ℕ) :=
  gap (s.p t) (x t) a - gap (s.p t) (s.Z t) a +
  8*K/β t * weightedError (w t) (s.Z t) -
  8*(K:ℝ)^2*d * budget (β t) (g t) (h t)

theorem weighted_trace (s : Trace K n B β g h) (w : ℕ → Fin K → ℝ)
    (hf : ∀ i < n, LocalFit (β i) (g i) (s.L i) (w i) (s.j i))
    (hb : 0 < β 0) {A : ℝ} (ha : ∀ i, |s.L 0 i| ≤ A)
    (x : ℕ → Fin K → ℝ) (a : Fin K) (d : ℕ) :
    excess s x a ≤ initialCost K A (β 0) + (8*(K:ℝ)^2*d+6*K)*Q β g h n +
      ∑ t ∈ range n, localNoise s w x a d t := by
  let φ (t : ℕ) := rel (s.p t) (β t) (s.L t) a
  have he (i : ℕ) (hi : i ∈ range n) : gap (s.p i) (x i) a ≤ φ (i+1) - φ i +
      (8*(K:ℝ)^2*d+6*K)*budget (β i) (g i) (h i) + localNoise s w x a d i := by
    have ht := mem_range.mp hi
    have hh := s.fitted (i+1) ht
    unfold φ
    rw [s.regularize i ht,s.update i ht] at hh ⊢
    have hz (k : Fin K) : 16*|s.Z i k| ≤ β i + g i := by
      linarith [s.scale i ht,s.bounded i ht k]
    have hc := weighted_step (s.step i ht) (s.fitted i ht.le) hh (hf i ht) hz
    unfold rel localNoise gap
    simp only [Pi.add_apply]
    linarith
  have hend : 0 < β n := by
    by_cases hn : n = 0
    · rw [hn]; exact hb
    obtain ⟨i,heq⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hi : i < n := by omega
    have hu : β n = β i + h i := by rw [← s.regularize i hi,heq]
    rw [hu]
    exact add_pos (s.step i hi).pos (s.step i hi).hpos
  have hs := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_range_sub,← mul_sum] at hs
  have h0 : -initialCost K A (β 0) ≤ φ 0 := rel_start (s.p 0) hb ha a
  have ht : φ n ≤ 0 := rel_end hend (s.fitted n le_rfl) a
  unfold excess Q
  linarith

-- The positive part of the minimum signed comparison score supplies
-- a one-hot witness. Only the two arms tracked by that comparison enter.
theorem signed_comparisons (hm : 0 < m) (s : Fin m → Trace 2 n B β g h)
    (hb : 1 ≤ β 0) (hB : 0 ≤ B) {A : ℝ} (ha : ∀ v i, |(s v).L 0 i| ≤ A)
    (x : Fin m → Fin 2 → ℝ) {Δ J : ℝ} (hΔ : 0 < Δ) (hJ : 0 < J)
    (hx : ∀ v, Δ/(3*J) ≤ x v 1 - x v 0)
    (hc : ∀ t < n, ∃ v, (s v).L t 1 - (s v).L t 0 ≤ g t)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (he'' : ε*(m*coefficient B 2) ≤ Δ/(12*J)) :
    Q β g h n ≤ (12*J*ε/Δ) * (m*initialCost 2 A (β 0) +
      ∑ v, noise (s v) (fun _ => x v) 0) + (36/ε^2)*log ((n:ℝ)+1) := by
  have hcov : covered s (fun _ => 0) := by
    intro t ht
    obtain ⟨v,hv⟩ := hc t ht
    refine ⟨1,(fun j => if v = j then 1 else 0),?_,?_,?_,?_⟩
    · intro j
      by_cases he : v = j <;> simp [he]
    · simp
    · intro j _
      exact (by decide : (1 : Fin 2) ≠ 0)
    · simpa using hv
  have hsep (v : Fin m) : separated (x v) 0 ((2*Δ/J)/6) := by
    intro i hi
    have h : i = 1 := by omega
    rw [h, show 2*Δ/J/6 = Δ/(3*J) by ring]
    exact hx v
  have ht : ε*(m*coefficient B 2) ≤ 2*Δ/J/24 := by
    rwa [show 2*Δ/J/24 = Δ/(12*J) by ring]
  have hu := stochastic hm s hb hB ha x (fun _ => 0) (show 0 < 2*Δ/J by positivity)
    hsep hcov he he' ht
  rw [show 24*ε/(2*Δ/J) = 12*J*ε/Δ by field_simp; ring] at hu
  exact hu

end


example : ∀ {d : ℕ} {G τ g z : ℝ}, 0 < d → 0 ≤ g → 0 ≤ z → 0 < G → ∀ A F H : Fin d → ℝ, (∀ i, |A i| ≤ 1) → G ≤ ∑ i, A i*F i → (∑ i, A i*H i) ≤ z → (∀ i, g ≤ max 0 (probeScore d G τ (F i) (H i))) → (∀ i, g ≤ max 0 (probeScore d G τ (-F i) (-H i))) → g ≤ z := FrontierRL.Paid520.projected
#print axioms FrontierRL.Paid520.projected
example : ∀ {xv vv xx : ℝ}, 0 < vv → xx ≤ vv → xv^2 ≤ xx*vv → |xv/vv| ≤ 1 := FrontierRL.Paid520.residual_coordinate
#print axioms FrontierRL.Paid520.residual_coordinate
example : ∀ {D G B vv fv : ℝ}, 0 < D → 0 ≤ B → G^2 ≤ B*D → vv ≤ B → ∀ n : ℕ, (G^2/D + (n:ℝ)^2*(vv-fv^2/D)) / ((n:ℝ)+1)^2 ≤ B := FrontierRL.Paid520.projected_size
#print axioms FrontierRL.Paid520.projected_size
example : ∀ {G R J Δ y : ℝ}, 1 ≤ J → 0 ≤ R → |G-Δ| ≤ 2*R → 4*J*R < G → |y-G/J| ≤ 2*R → Δ/(3*J) ≤ y := FrontierRL.Paid520.pair_margin
#print axioms FrontierRL.Paid520.pair_margin
example : ∀ {β g h B w k2 : ℝ}, Rule β g h → 1 ≤ B → (32*B)^2 ≤ β → 0 ≤ w → w ≤ ratio β g → 0 ≤ k2 → k2 ≤ B^2 → 32*B/(β+g) ≤ buy B β g h w k2 ∧ buy B β g h w k2 ≤ 33*B*budget β g h ∧ buy B β g h w k2 ≤ 1/8 ∧ w^3 * budget β g h ≤ (ratio β g)^3 * buy B β g h w k2 ∧ k2 * budget β g h ≤ B * buy B β g h w k2 := FrontierRL.Paid520.local_match
#print axioms FrontierRL.Paid520.local_match
example : ∀ {d m : ℕ} {D p : Fin m → ℝ} {X : Fin m → Fin d → ℝ} {z u v : Fin d → ℝ} {B b : ℝ}, 0 < b → 0 < B → (∀ i, 0 ≤ D i) → ∑ i, D i = 1 → dual (D*p) X z u → dual D X z v → (∀ i, (dot (X i) v)^2 * b ≤ B*p i) → inner (D*p) X u u ≤ B/b := FrontierRL.Paid520.projected_variance
#print axioms FrontierRL.Paid520.projected_variance
example : ∀ {d m : ℕ} {μ : Fin m → ℝ} {X U : Fin m → Fin d → ℝ} {V : Fin d → Fin d → ℝ}, (∀ i, dual μ X (X i) (U i)) → (∀ j, dual μ X (basis j) (V j)) → ∑ i, μ i*inner μ X (U i) (U i) = (d:ℝ) := FrontierRL.Paid520.trace_id
#print axioms FrontierRL.Paid520.trace_id
example : ∀ {d m : ℕ} {D p w H : Fin m → ℝ} {X U : Fin m → Fin d → ℝ} {V : Fin d → Fin d → ℝ} {b u : ℝ}, 0 < b → (∀ i, 0 ≤ D i) → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ w i) → (∀ i, dual (D*p) X (X i) (U i)) → (∀ j, dual (D*p) X (basis j) (V j)) → (∀ i, H i ≤ inner (D*p) X (U i) (U i)) → (∀ i, (w i)^3 * b ≤ u^3*p i) → (∑ i, D i*((w i)^3 * H i)) ≤ d*u^3/b := FrontierRL.Paid520.real_variance
#print axioms FrontierRL.Paid520.real_variance
example : ∀ {K : ℕ} {β g h : ℝ} {L Z w : Fin K → ℝ} {p q : Root K} {j : Fin K}, Rule β g h → Fit p β L → Fit q (β+h) (L+Z) → LocalFit β g L w j → (∀ i, 16*|Z i| ≤ β+g) → expected p Z - (objective q (β+h) (L+Z) - objective p β L) ≤ 8*K/β * weightedError w Z + 6*K*budget β g h := FrontierRL.Paid520.weighted_step
#print axioms FrontierRL.Paid520.weighted_step
example : ∀ {β g h V : ℝ}, Rule β g h → ∀ k n : ℕ, V ≤ k*(n*(ratio β g)^3 / budget β g h) → 8*k/β * V + 6*k*budget β g h ≤ (8*(k:ℝ)^2*n+6*k)*budget β g h := FrontierRL.Paid520.average_cost
#print axioms FrontierRL.Paid520.average_cost
example : ∀ {K n : ℕ} {B : ℝ} {β g h : ℕ → ℝ} (s : Trace K n B β g h) (w : ℕ → Fin K → ℝ), (∀ i < n, LocalFit (β i) (g i) (s.L i) (w i) (s.j i)) → 0 < β 0 → ∀ {A : ℝ}, (∀ i, |s.L 0 i| ≤ A) → ∀ (x : ℕ → Fin K → ℝ) (a : Fin K) (d : ℕ), excess s x a ≤ initialCost K A (β 0) + (8*(K:ℝ)^2*d+6*K)*Q β g h n + ∑ t ∈ range n, localNoise s w x a d t := FrontierRL.Paid520.weighted_trace
#print axioms FrontierRL.Paid520.weighted_trace
example : ∀ {m n : ℕ} {B : ℝ} {β g h : ℕ → ℝ}, 0 < m → ∀ s : Fin m → Trace 2 n B β g h, 1 ≤ β 0 → 0 ≤ B → ∀ {A : ℝ}, (∀ v i, |(s v).L 0 i| ≤ A) → ∀ x : Fin m → Fin 2 → ℝ, ∀ {Δ J : ℝ}, 0 < Δ → 0 < J → (∀ v, Δ/(3*J) ≤ x v 1 - x v 0) → (∀ t < n, ∃ v, (s v).L t 1 - (s v).L t 0 ≤ g t) → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ε*(m*coefficient B 2) ≤ Δ/(12*J) → Q β g h n ≤ (12*J*ε/Δ) * (m*initialCost 2 A (β 0) + ∑ v, noise (s v) (fun _ => x v) 0) + (36/ε^2)*log ((n:ℝ)+1) := FrontierRL.Paid520.signed_comparisons
#print axioms FrontierRL.Paid520.signed_comparisons

end FrontierRL.Paid520

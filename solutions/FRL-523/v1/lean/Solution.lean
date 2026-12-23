import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.Mixture523

open Finset Filter Topology

noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

def Z (e : ι → ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, Real.exp (e i t)

def w (e : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ := Real.exp (e i t) / Z e t

def v (e : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ := Real.exp (-e i t)

def J (r : ι → ℝ) (e : ι → ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, w e i t * r i

-- Only differentiability on the positive half-line is needed. At zero we
-- use continuity, so a solution need not be extended to negative times.
structure Flow (r : ι → ℝ) (e : ι → ℝ → ℝ) : Prop where
  continuous : ∀ i, ContinuousOn (e i) (Set.Ici 0)
  ode : ∀ i t, 0 < t → HasDerivAt (e i) (w e i t * (r i - J r e t)) t

variable {r : ι → ℝ} {e : ι → ℝ → ℝ}

lemma zp (e : ι → ℝ → ℝ) (t : ℝ) : 0 < Z e t :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

omit [Fintype ι] [Nonempty ι] in
lemma vp (e : ι → ℝ → ℝ) (i : ι) (t : ℝ) : 0 < v e i t := Real.exp_pos _

lemma normalized (e : ι → ℝ → ℝ) (t : ℝ) : ∑ i, w e i t = 1 := by
  unfold w
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  exact mul_inv_cancel₀ (zp e t).ne'

omit [Nonempty ι] in
lemma vc (h : Flow r e) (i : ι) : ContinuousOn (v e i) (Set.Ici 0) :=
  Real.continuous_exp.comp_continuousOn (h.continuous i).neg

lemma vd (h : Flow r e) (i : ι) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (v e i) ((J r e t - r i) / Z e t) t := by
  have hh := (h.ode i t ht).neg.exp
  unfold v
  convert hh using 1
  rw [Pi.neg_apply, Real.exp_neg, w]
  field_simp [(zp e t).ne', Real.exp_ne_zero]
  ring

lemma const_from_zero {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
  obtain ⟨c, hc', hratio⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h
    (hc.mono Set.Icc_subset_Ici_self) (fun x hx => hd x hx.1)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hratio.symm).resolve_right (by linarith))

lemma conserved (h : Flow r e) {t : ℝ} (ht : 0 ≤ t) :
    ∏ i, v e i t = ∏ i, v e i 0 := by
  have hc : ContinuousOn (fun x => ∑ i, e i x) (Set.Ici 0) :=
    continuousOn_finset_sum _ (fun i _ => h.continuous i)
  have hd : ∀ x, 0 < x → HasDerivAt (fun y => ∑ i, e i y) 0 x := by
    intro x hx
    have hz : ∑ i, w e i x * (r i - J r e x) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, normalized, one_mul, J, sub_self]
    rw [← hz]
    exact HasDerivAt.fun_sum (fun i _ => h.ode i x hx)
  unfold v
  rw [← Real.exp_sum, ← Real.exp_sum, sum_neg_distrib, sum_neg_distrib,
      const_from_zero hc hd ht]

-- u is one highest-initial-logit optimizer. j is a suboptimal component.
structure Choice (r : ι → ℝ) (e : ι → ℝ → ℝ) (u j : ι) : Prop where
  top : ∀ i, r i ≤ r u
  strict : r j < r u
  start : ∀ i, r i = r u → e i 0 ≤ e u 0

variable {u j : ι}

lemma falls (h : Flow r e) (p : Choice r e u j) :
    AntitoneOn (v e u) (Set.Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => (J r e t - r u) / Z e t)
    (convex_Ici _) (vc h u)
  · intro t ht
    rw [interior_Ici] at ht
    exact (vd h u t ht).hasDerivWithinAt
  intro t _
  apply div_nonpos_of_nonpos_of_nonneg _ (zp e t).le
  apply sub_nonpos.mpr
  calc
    J r e t ≤ ∑ i, w e i t * r u := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (p.top i) (div_pos (Real.exp_pos _) (zp e t)).le
    _ = r u := by rw [← sum_mul, normalized, one_mul]

def clock (r : ι → ℝ) (e : ι → ℝ → ℝ) (u j : ι) (t : ℝ) : ℝ :=
  ((v e j t - v e u t) - (v e j 0 - v e u 0)) / (r u - r j)

omit [Nonempty ι] in
lemma clockC (h : Flow r e) (u j : ι) : ContinuousOn (clock r e u j) (Set.Ici 0) :=
  ((vc h j |>.sub (vc h u)).sub continuousOn_const).div_const _

lemma clockD (h : Flow r e) (p : Choice r e u j) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (clock r e u j) (1 / Z e t) t := by
  have hh := (((vd h j t ht).sub (vd h u t ht)).sub_const
    (v e j 0 - v e u 0)).div_const (r u - r j)
  unfold clock
  convert hh using 1
  field_simp [(zp e t).ne', (sub_pos.mpr p.strict).ne']
  ring

lemma affinePath (h : Flow r e) (p : Choice r e u j) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    v e i t = v e u t + (v e i 0 - v e u 0) + (r u - r i) * clock r e u j t := by
  have hc := ((vc h i).sub (vc h u)).sub ((continuousOn_const (c := r u - r i)).mul (clockC h u j))
  have hd : ∀ x, 0 < x → HasDerivAt
      (fun y => v e i y - v e u y - (r u - r i) * clock r e u j y) 0 x := by
    intro x hx
    have hh := ((vd h i x hx).sub (vd h u x hx)).sub ((clockD h p hx).const_mul (r u-r i))
    convert hh using 1
    field_simp [(zp e x).ne']
    ring
  have he := const_from_zero hc hd ht
  have h0 : clock r e u j 0 = 0 := by simp [clock]
  change v e i t - v e u t - _ = v e i 0 - v e u 0 - (r u-r i) * clock r e u j 0 at he
  rw [h0] at he
  linarith

lemma clockMono (h : Flow r e) (p : Choice r e u j) :
    MonotoneOn (clock r e u j) (Set.Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 1 / Z e t)
    (convex_Ici _) (clockC h u j)
  · intro x hx
    rw [interior_Ici] at hx
    exact (clockD h p hx).hasDerivWithinAt
  exact fun t _ => (div_pos one_pos (zp e t)).le

lemma clockLimit (h : Flow r e) (p : Choice r e u j) :
    Tendsto (clock r e u j) atTop atTop := by
  classical
  rw [tendsto_atTop]
  intro a
  suffices ∃ T, 0 ≤ T ∧ a ≤ clock r e u j T by
    obtain ⟨T,hT,ha⟩ := this
    filter_upwards [eventually_ge_atTop T] with t ht
    exact ha.trans (clockMono h p hT (hT.trans ht) ht)
  by_contra! bound
  have h0 : clock r e u j 0 = 0 := by simp [clock]
  have ha : 0 < a := h0 ▸ bound 0 le_rfl
  let M (i : ι) := v e i 0 + (r u - r i) * a
  have upper : ∀ t, 0 ≤ t → ∀ i, v e i t ≤ M i := by
    intro t ht i
    have hle := falls h p (Set.mem_Ici.mpr (le_refl 0)) ht ht
    rw [affinePath h p i ht]
    unfold M
    linarith [mul_le_mul_of_nonneg_left (bound t ht).le (sub_nonneg.mpr (p.top i))]
  let C := ∏ i, v e i 0
  have hc : 0 < C := prod_pos fun i _ => vp e i 0
  let L := ∑ i : ι, (∏ l ∈ univ.erase i, M l) / C
  have hL : ∀ t, 0 ≤ t → Z e t ≤ L := by
    intro t ht
    apply sum_le_sum
    intro i _
    rw [le_div_iff₀ hc]
    dsimp [C]
    rw [← conserved h ht, ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc]
    have hi : Real.exp (e i t) * v e i t = 1 := by
      rw [v, Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _)]
    rw [hi, one_mul]
    exact prod_le_prod (fun i _ => (vp e i t).le) (fun i _ => upper t ht i)
  have hl : 0 < L := (zp e 0).trans_le (hL 0 le_rfl)
  let T := a * L
  have hT : 0 < T := mul_pos ha hl
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope (clock r e u j) (fun y => 1 / Z e y)
    hT ((clockC h u j).mono Set.Icc_subset_Ici_self) (fun _ hy => clockD h p hy.1)
  rw [h0, sub_zero, sub_zero] at eq
  have low := one_div_le_one_div_of_le (zp e x) (hL x hx.1.le)
  rw [eq, le_div_iff₀ hT] at low
  have cancel : 1 / L * T = a := by unfold T; field_simp
  rw [cancel] at low
  exact (bound T hT.le).not_ge low

lemma subLimit (h : Flow r e) (p : Choice r e u j) (i : ι) (hi : r i < r u) :
    Tendsto (v e i) atTop atTop := by
  rw [tendsto_atTop]
  intro a
  have hg := sub_pos.mpr hi
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (clockLimit h p).eventually (eventually_ge_atTop ((a - (v e i 0 - v e u 0)) / (r u - r i)))]
    with t ht hm
  rw [affinePath h p i ht]
  linarith [(div_le_iff₀ hg).mp hm, vp e u t]

lemma limitZero (h : Flow r e) (p : Choice r e u j) :
    Tendsto (v e u) atTop (𝓝 0) := by
  classical
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t =>
    ha.trans (vp e u t), fun a ha => ?_⟩
  suffices ∃ T, 0 ≤ T ∧ v e u T < a by
    obtain ⟨T,hT,hlt⟩ := this
    filter_upwards [eventually_ge_atTop T] with t ht
    exact lt_of_le_of_lt (falls h p hT (hT.trans ht) ht) hlt
  by_contra! hb
  have he : ∀ᶠ t in atTop, ∀ i, a ≤ v e i t := by
    rw [Filter.eventually_all]
    intro i
    rcases (p.top i).eq_or_lt with hi | hi
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hdom : v e u 0 ≤ v e i 0 :=
        Real.exp_le_exp.mpr (neg_le_neg (p.start i hi))
      rw [affinePath h p i ht, hi, sub_self]
      linarith [hb t ht]
    · exact (subLimit h p i hi).eventually (eventually_ge_atTop a)
  let K := ∏ _i ∈ univ.erase j, a
  have hk : 0 < K := prod_pos fun _ _ => ha
  let C := ∏ i, v e i 0
  have big := (subLimit h p j p.strict).eventually (eventually_gt_atTop (C/K))
  obtain ⟨t,ht,hlo,hbig⟩ := ((eventually_ge_atTop (0:ℝ)).and (he.and big)).exists
  have ht' := (div_lt_iff₀ hk).mp hbig
  apply ht'.not_ge
  dsimp [C]
  rw [← conserved h ht, ← mul_prod_erase _ _ (mem_univ j)]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => ha.le) (fun i _ => hlo i)) (vp e j t).le


lemma tiedLimit (h : Flow r e) (p : Choice r e u j) (i : ι) (hi : r i = r u) :
    Tendsto (v e i) atTop (𝓝 (v e i 0 - v e u 0)) := by
  have hlim := (limitZero h p).add (tendsto_const_nhds (x := v e i 0 - v e u 0))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [affinePath h p i ht, hi, sub_self, zero_mul, add_zero]

def winners (r : ι → ℝ) (e : ι → ℝ → ℝ) (u : ι) : Finset ι :=
  univ.filter (fun i => r i = r u ∧ e i 0 = e u 0)

lemma ratioLimit (h : Flow r e) (p : Choice r e u j) (i : ι) :
    Tendsto (fun t => v e u t / v e i t) atTop
      (𝓝 (if r i = r u ∧ e i 0 = e u 0 then (1:ℝ) else 0)) := by
  rcases (p.top i).eq_or_lt with hr | hr
  · rcases (p.start i hr).eq_or_lt with hi | hi
    · rw [if_pos ⟨hr,hi⟩]
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hinit : v e i 0 = v e u 0 := by unfold v; rw [hi]
      rw [affinePath h p i ht, hr, hinit, sub_self, sub_self, zero_mul, add_zero, add_zero]
      exact div_self (vp e u t).ne'
    · rw [if_neg (fun h' => hi.ne h'.2)]
      have hv : 0 < v e i 0 - v e u 0 :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hi))
      simpa using (limitZero h p).div (tiedLimit h p i hr) hv.ne'
  · rw [if_neg (fun h' => hr.ne h'.1)]
    exact (limitZero h p).div_atTop (subLimit h p i hr)

lemma sumLimit (h : Flow r e) (p : Choice r e u j) :
    Tendsto (fun t => ∑ i, v e u t / v e i t) atTop (𝓝 ((winners r e u).card : ℝ)) := by
  have hs := tendsto_finset_sum univ (fun i _ => ratioLimit h p i)
  rw [sum_boole] at hs
  exact hs

omit [Nonempty ι] in
lemma normalizeRatio (e : ι → ℝ → ℝ) (u i : ι) (t : ℝ) :
    v e u t / v e i t / (∑ k, v e u t / v e k t) = w e i t := by
  have hterm (a : ι) : v e u t / v e a t = v e u t * Real.exp (e a t) := by
    simp only [v, Real.exp_neg, div_inv_eq_mul]
  simp_rw [hterm]
  rw [← mul_sum, w]
  exact mul_div_mul_left _ _ (vp e u t).ne'

theorem allocation (h : Flow r e) (p : Choice r e u j) (i : ι) :
    Tendsto (w e i) atTop
      (𝓝 ((if r i = r u ∧ e i 0 = e u 0 then (1:ℝ) else 0) / (winners r e u).card)) := by
  have hpos : 0 < (winners r e u).card := card_pos.mpr ⟨u, by simp [winners]⟩
  have hn : ((winners r e u).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  exact ((ratioLimit h p i).div (sumLimit h p) hn).congr'
    (Eventually.of_forall fun t => normalizeRatio e u i t)

theorem fullSplit (h : Flow r e) (hgap : ∃ i k, r i < r k) :
    ∃ u j, Choice r e u j ∧
    (∀ i, r i = r u → Tendsto (v e i) atTop (𝓝 (v e i 0 - v e u 0))) ∧
    (∀ i, r i < r u → Tendsto (v e i) atTop atTop) ∧
    (∀ i, Tendsto (w e i) atTop
      (𝓝 ((if r i = r u ∧ e i 0 = e u 0 then (1:ℝ) else 0) / (winners r e u).card))) := by
  obtain ⟨j,k,hjk⟩ := hgap
  obtain ⟨m,_,hm⟩ := exists_max_image univ r univ_nonempty
  let S := univ.filter (fun i => r i = r m)
  have hS : S.Nonempty := ⟨m, by simp [S]⟩
  obtain ⟨u,hu,hU⟩ := exists_max_image S (fun i => e i 0) hS
  have hum : r u = r m := (mem_filter.mp hu).2
  have top : ∀ i, r i ≤ r u := fun i => (hm i (mem_univ _)).trans_eq hum.symm
  have p : Choice r e u j :=
    ⟨top, hjk.trans_le (top k), fun i hi => hU i (mem_filter.mpr ⟨mem_univ _, hi.trans hum⟩)⟩
  exact ⟨u,j,p,tiedLimit h p,subLimit h p,allocation h p⟩

end

end FrontierRL.Mixture523

open FrontierRL.Mixture523 Filter Topology

example : ∀ {ι : Type} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {e : ι → ℝ → ℝ}, Flow r e → (∃ i k, r i < r k) → ∃ u j, Choice r e u j ∧ (∀ i, r i = r u → Tendsto (v e i) atTop (𝓝 (v e i 0 - v e u 0))) ∧ (∀ i, r i < r u → Tendsto (v e i) atTop atTop) ∧ (∀ i, Tendsto (w e i) atTop (𝓝 ((if r i = r u ∧ e i 0 = e u 0 then (1:ℝ) else 0) / (winners r e u).card))) := FrontierRL.Mixture523.fullSplit
#print axioms FrontierRL.Mixture523.fullSplit

example : ∀ {ι : Type} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {e : ι → ℝ → ℝ} {u j : ι}, Flow r e → Choice r e u j → Tendsto (clock r e u j) atTop atTop := FrontierRL.Mixture523.clockLimit
#print axioms FrontierRL.Mixture523.clockLimit

namespace FrontierRL.Mixture523
open Finset Filter Topology
noncomputable section

-- Cesàro argument via the mean value theorem. The derivative need only
-- exist on the strictly positive ray.
lemma slope_limit {f d : ℝ → ℝ} {a : ℝ} (hd : ∀ t, 0 < t → HasDerivAt f (d t) t)
    (ht : Tendsto d atTop (𝓝 a)) : Tendsto (fun t => f t/t) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp ht (ε/2) (by linarith)).and
    (eventually_gt_atTop (0:ℝ)))
  have h0 := (hR R le_rfl).2
  have hu : Tendsto (fun t => (f R - a*R)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [Metric.tendsto_nhds.mp hu (ε/2) (by linarith),eventually_gt_atTop R]
    with t hrt ht'
  have hpos : 0 < t := h0.trans ht'
  have hc : ContinuousOn f (Set.Icc R t) := fun x hx =>
    (hd x (h0.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c,⟨hl,_⟩,he⟩ := exists_hasDerivAt_eq_slope f d ht' hc
    (fun x hx => hd x (h0.trans hx.1))
  have he' := (hR c hl.le).1
  rw [he,Real.dist_eq,abs_lt] at he'
  rw [Real.dist_eq, sub_zero, abs_lt] at hrt
  rw [Real.dist_eq,abs_lt]
  have hs := sub_pos.mpr ht'
  rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hs,div_lt_iff₀ hs] at he'
  rw [lt_div_iff₀ hpos,div_lt_iff₀ hpos] at hrt
  rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hpos,div_lt_iff₀ hpos]
  constructor <;> linarith [mul_pos hε h0,mul_pos hε hpos]

variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {r : ι → ℝ} {e : ι → ℝ → ℝ} {u j : ι}

def others (r : ι → ℝ) (u : ι) : Finset ι := univ.filter (fun i => r i < r u)
def speed (r : ι → ℝ) (e : ι → ℝ → ℝ) (u j : ι) (t : ℝ) :=
  clock r e u j t / v e u t

omit [Nonempty ι] in
lemma k_pos (r : ι → ℝ) (e : ι → ℝ → ℝ) (u : ι) : 0 < ((winners r e u).card:ℝ) := by
  exact_mod_cast (show 0 < (winners r e u).card from card_pos.mpr ⟨u,by simp [winners]⟩)

lemma scaled_inv (h : Flow r e) (p : Choice r e u j) (i : ι) (hi : r i < r u) :
    Tendsto (fun t => clock r e u j t / v e i t) atTop (𝓝 (1/(r u-r i))) := by
  have h0 := sub_pos.mpr hi
  have hl := ((limitZero h p).add_const (v e i 0 - v e u 0)).div_atTop (clockLimit h p)
  have hx : Tendsto (fun t => v e i t / clock r e u j t) atTop (𝓝 (r u-r i)) := by
    have hh := hl.add_const (r u-r i)
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ), (clockLimit h p).eventually (eventually_gt_atTop (0:ℝ))]
      with t ht hc
    rw [affinePath h p i ht]
    field_simp
  simpa only [one_div,inv_div] using hx.inv₀ h0.ne'

lemma outside_speed (h : Flow r e) (p : Choice r e u j) (i : ι) (hi : r i < r u) :
    Tendsto (fun t => speed r e u j t * w e i t) atTop
      (𝓝 (1/(r u-r i)/(winners r e u).card)) := by
  refine ((scaled_inv h p i hi).div (sumLimit h p) (k_pos r e u).ne').congr' ?_
  refine Eventually.of_forall (fun t => ?_)
  simp only [Pi.div_apply]
  rw [← normalizeRatio e u i t,speed]
  rw [← mul_div_assoc, ← mul_div_assoc,div_mul_cancel₀ _ (vp e u t).ne']


lemma speed_gap (h : Flow r e) (p : Choice r e u j) :
    Tendsto (fun t => speed r e u j t * (r u-J r e t)) atTop
      (𝓝 ((others r u).card / ((winners r e u).card : ℝ))) := by
  have hl (i : ι) : Tendsto (fun t => speed r e u j t * w e i t * (r u-r i)) atTop
      (𝓝 ((if r i < r u then (1:ℝ) else 0)/(winners r e u).card)) := by
    rcases (p.top i).eq_or_lt with hi | hi
    · simp [hi]
    rw [if_pos hi]
    convert (outside_speed h p i hi).mul_const (r u-r i) using 2
    field_simp [(sub_pos.mpr hi).ne']
  have hs := tendsto_finset_sum univ (fun i _ => hl i)
  have he : ∑ i, ((if r i < r u then (1:ℝ) else 0)/(winners r e u).card) =
      ((others r u).card:ℝ)/(winners r e u).card := by
    simp only [div_eq_mul_inv,← sum_mul,sum_boole,others]
  rw [he] at hs
  refine hs.congr' (Eventually.of_forall fun t => ?_)
  simp only [mul_sub,mul_assoc,sum_sub_distrib,← mul_sum,← sum_mul,normalized,J]
  ring

lemma speed_rate (h : Flow r e) (p : Choice r e u j) :
    Tendsto (fun t => speed r e u j t/t) atTop
      (𝓝 ((((winners r e u).card:ℝ)+(others r u).card)/((winners r e u).card:ℝ)^2)) := by
  let d := fun t => w e u t * (1+speed r e u j t*(r u-J r e t))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (speed r e u j) (d t) t := by
    have hc := (clockD h p ht).mul (h.ode u t ht).exp
    have hid : speed r e u j = fun z => clock r e u j z * Real.exp (e u z) := by
      funext z
      simp only [speed,v,Real.exp_neg,div_inv_eq_mul]
    rw [hid]
    convert hc using 1
    simp only [d,w,speed,v,Real.exp_neg,div_inv_eq_mul]
    ring
  apply slope_limit hd
  have ha := allocation h p u
  rw [if_pos ⟨rfl,rfl⟩] at ha
  have hl := ha.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.add (speed_gap h p))
  convert hl using 2
  field_simp [(k_pos r e u).ne']

lemma inverse_speed (h : Flow r e) (p : Choice r e u j) :
    Tendsto (fun t => t / speed r e u j t) atTop
      (𝓝 (((winners r e u).card:ℝ)^2/((winners r e u).card+(others r u).card:ℝ))) := by
  have hk := k_pos r e u
  simpa only [inv_div] using (speed_rate h p).inv₀ (by positivity)


lemma speed_pos (h : Flow r e) (p : Choice r e u j) :
    ∀ᶠ t in atTop, 0 < speed r e u j t := by
  filter_upwards [(clockLimit h p).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  exact div_pos ht (vp e u t)

theorem reward_rate (h : Flow r e) (p : Choice r e u j) :
    Tendsto (fun t => t*(r u-J r e t)) atTop
      (𝓝 (((winners r e u).card:ℝ)*(others r u).card/
        ((winners r e u).card+(others r u).card:ℝ))) := by
  have hk := k_pos r e u
  have hl := (inverse_speed h p).mul (speed_gap h p)
  have he : ((winners r e u).card:ℝ)^2/((winners r e u).card+(others r u).card:ℝ) *
      ((others r u).card / ((winners r e u).card : ℝ)) =
      ((winners r e u).card:ℝ)*(others r u).card/
        ((winners r e u).card+(others r u).card:ℝ) := by field_simp
  rw [he] at hl
  apply hl.congr'
  filter_upwards [speed_pos h p] with t ht
  rw [← mul_assoc,div_mul_cancel₀ _ ht.ne']

theorem inferior_rate (h : Flow r e) (p : Choice r e u j) (i : ι) (hi : r i < r u) :
    Tendsto (fun t => t*w e i t) atTop
      (𝓝 (((winners r e u).card:ℝ)/
        (((winners r e u).card+(others r u).card:ℝ)*(r u-r i)))) := by
  have hk := k_pos r e u
  have hl := (inverse_speed h p).mul (outside_speed h p i hi)
  have he : ((winners r e u).card:ℝ)^2/((winners r e u).card+(others r u).card:ℝ) *
      (1/(r u-r i)/((winners r e u).card : ℝ)) =
      ((winners r e u).card:ℝ)/(((winners r e u).card+(others r u).card:ℝ)*(r u-r i)) := by
    field_simp [(sub_pos.mpr hi).ne']
  rw [he] at hl
  apply hl.congr'
  filter_upwards [speed_pos h p] with t ht
  rw [← mul_assoc,div_mul_cancel₀ _ ht.ne']


def limit_factor (r : ι → ℝ) (e : ι → ℝ → ℝ) (u i : ι) :=
  if r i < r u then 1/(r u-r i)
  else if e i 0 = e u 0 then 1 else 1/(v e i 0-v e u 0)

def scale_factor (r : ι → ℝ) (e : ι → ℝ → ℝ) (u j i : ι) (t : ℝ) :=
  ((if r i = r u ∧ e i 0 = e u 0 then v e u t else 1) *
   (if r i < r u then clock r e u j t else 1)) / v e i t

omit [Fintype ι] [Nonempty ι] in
lemma positive_offset {i : ι} (hi : e i 0 < e u 0) : 0 < v e i 0 - v e u 0 :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hi))

lemma each_factor (h : Flow r e) (p : Choice r e u j) (i : ι) :
    0 < limit_factor r e u i ∧
    Tendsto (scale_factor r e u j i) atTop (𝓝 (limit_factor r e u i)) := by
  unfold scale_factor
  rcases (p.top i).eq_or_lt with hr | hr
  · rcases (p.start i hr).eq_or_lt with hi | hi
    · have hv := ratioLimit h p i
      rw [if_pos ⟨hr,hi⟩] at hv
      simp only [limit_factor,hr,hi,lt_self_iff_false,
        if_false,ite_true,true_and,mul_one]
      exact ⟨one_pos,hv⟩
    · have hp := positive_offset hi
      have hv := tendsto_const_nhds (x:=(1:ℝ)) |>.div (tiedLimit h p i hr) hp.ne'
      simp only [limit_factor,hr,hi.ne,lt_self_iff_false,if_false,and_false,mul_one]
      exact ⟨one_div_pos.mpr hp,hv⟩
  · simp only [limit_factor,hr,hr.ne,false_and,if_false,if_true,one_mul]
    exact ⟨one_div_pos.mpr (sub_pos.mpr hr),scaled_inv h p i hr⟩

def leading (r : ι → ℝ) (e : ι → ℝ → ℝ) (u : ι) :=
  (∏ i, v e i 0) * (∏ i, limit_factor r e u i)

lemma product_rate (h : Flow r e) (p : Choice r e u j) :
    0 < leading r e u ∧
    Tendsto (fun t => (v e u t)^(winners r e u).card * (clock r e u j t)^(others r u).card)
      atTop (𝓝 (leading r e u)) := by
  refine ⟨mul_pos (prod_pos (fun i _ => vp e i 0))
    (prod_pos (fun i _ => (each_factor h p i).1)),?_⟩
  have hs := tendsto_finset_prod univ (fun i _ => (each_factor h p i).2)
  apply (tendsto_const_nhds (x:=∏ i, v e i 0) |>.mul hs).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have h1 : ∏ i, (if r i = r u ∧ e i 0 = e u 0 then v e u t else 1) =
      (v e u t)^(winners r e u).card := by rw [← prod_filter,prod_const]; rfl
  have h2 : ∏ i, (if r i < r u then clock r e u j t else 1) =
      (clock r e u j t)^(others r u).card := by rw [← prod_filter,prod_const]; rfl
  have hn : 0 < ∏ i, v e i t := prod_pos (fun i _ => vp e i t)
  simp only [scale_factor,prod_div_distrib,prod_mul_distrib,h1,h2]
  rw [← conserved h ht,mul_div_cancel₀ _ hn.ne']


def amplitude (r : ι → ℝ) (e : ι → ℝ → ℝ) (u i : ι) :=
  let k := (winners r e u).card
  let m := (others r u).card
  leading r e u * ((k:ℝ)^2/(k+m:ℝ))^m *
    (1/(v e i 0-v e u 0)/(k:ℝ))^(k+m)

theorem tie_rate (h : Flow r e) (p : Choice r e u j)
    (i : ι) (hi : r i = r u) (he : e i 0 < e u 0) :
    0 < amplitude r e u i ∧
    Tendsto (fun t => t^(others r u).card * w e i t^((winners r e u).card+(others r u).card))
      atTop (𝓝 (amplitude r e u i)) := by
  have hk := k_pos r e u
  have hu := positive_offset he
  have hc := (product_rate h p).1
  unfold amplitude
  dsimp only
  refine ⟨by positivity,?_⟩
  have h0 := ((tendsto_const_nhds (x:=(1:ℝ)) |>.div (tiedLimit h p i hi) hu.ne').div
    (sumLimit h p) hk.ne')
  have h1 := (product_rate h p).2.mul ((inverse_speed h p).pow (others r u).card)
  apply (h1.mul (h0.pow ((winners r e u).card+(others r u).card))).congr'
  filter_upwards [(clockLimit h p).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  have hv := vp e u t
  simp only [Pi.div_apply,speed]
  rw [← normalizeRatio e u i t,
    show v e u t / v e i t / (∑ k, v e u t / v e k t) =
      v e u t * (1/v e i t / (∑ k, v e u t / v e k t)) by ring]
  rw [mul_pow, pow_add (v e u t)]
  have heq : (clock r e u j t)^(others r u).card * (t/(clock r e u j t / v e u t))^(others r u).card =
      t^(others r u).card * (v e u t)^(others r u).card := by
    rw [← mul_pow,← mul_pow]
    field_simp
  rw [mul_assoc ((v e u t)^(winners r e u).card),heq]
  ring


-- Each coordinate of the full Euclidean gradient of the softmax objective.
section Gradient
variable [DecidableEq ι]

def exponentialLine (e : ι → ℝ → ℝ) (t : ℝ) (i k : ι) (s : ℝ) :=
  Real.exp (e k t + s * (if k = i then 1 else 0))

def objectiveLine (r : ι → ℝ) (e : ι → ℝ → ℝ) (t : ℝ) (i : ι) (s : ℝ) :=
  (∑ k, exponentialLine e t i k s*r k)/(∑ k, exponentialLine e t i k s)

theorem partial_gradient (r : ι → ℝ) (e : ι → ℝ → ℝ) (i : ι) (t : ℝ) :
    objectiveLine r e t i 0 = J r e t ∧
    HasDerivAt (objectiveLine r e t i) (w e i t*(r i-J r e t)) 0 := by
  have hz (k : ι) : exponentialLine e t i k 0 = Real.exp (e k t) := by
    simp [exponentialLine]
  have hd (k : ι) : HasDerivAt (exponentialLine e t i k)
      (if k = i then Real.exp (e k t) else 0) 0 := by
    have he := (((hasDerivAt_id' (0:ℝ)).mul_const (if k = i then (1:ℝ) else 0)).const_add
      (e k t)).exp
    unfold exponentialLine
    simpa [ite_mul,mul_ite] using he
  have hnum := HasDerivAt.fun_sum (u:=univ) (fun k _ => (hd k).mul_const (r k))
  have hden := HasDerivAt.fun_sum (u:=univ) (fun k _ => hd k)
  have hn : (∑ k, exponentialLine e t i k 0) ≠ 0 := by
    simp only [hz]
    exact (zp e t).ne'
  have hdv := hnum.div hden hn
  have he : J r e t = (∑ k, Real.exp (e k t)*r k)/Z e t := by
    unfold J w
    simp only [div_eq_mul_inv,sum_mul]
    exact sum_congr rfl (fun k _ => by ring)
  constructor
  · rw [he]
    simp only [objectiveLine,hz,Z]
  · simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,hz] at hdv
    convert hdv using 1
    rw [w,he]
    have hz' := zp e t
    unfold Z at *
    field_simp

def Euclidean (r : ι → ℝ) (e : ι → ℝ → ℝ) :=
  (∀ i, ContinuousOn (e i) (Set.Ici 0)) ∧
    ∀ i t, 0 < t → HasDerivAt (e i) (deriv (objectiveLine r e t i) 0) t

theorem identify : Euclidean r e ↔ Flow r e := by
  have he (i : ι) (t : ℝ) := (partial_gradient r e i t).2.deriv
  unfold Euclidean
  simp only [he]
  exact ⟨fun hh => ⟨hh.1,hh.2⟩,fun hh => ⟨hh.continuous,hh.ode⟩⟩

end Gradient


end


example : ∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (r : ι → ℝ) (e : ι → ℝ → ℝ) (i : ι) (t : ℝ), objectiveLine r e t i 0 = J r e t ∧ HasDerivAt (objectiveLine r e t i) (w e i t*(r i-J r e t)) 0 := FrontierRL.Mixture523.partial_gradient
#print axioms FrontierRL.Mixture523.partial_gradient
example : ∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] {r : ι → ℝ} {e : ι → ℝ → ℝ}, Euclidean r e ↔ Flow r e := FrontierRL.Mixture523.identify
#print axioms FrontierRL.Mixture523.identify
example : ∀ {ι : Type} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {e : ι → ℝ → ℝ} {u j : ι}, Flow r e → Choice r e u j → Tendsto (fun t => t*(r u-J r e t)) atTop (𝓝 (((winners r e u).card:ℝ)*(others r u).card/((winners r e u).card+(others r u).card:ℝ))) := FrontierRL.Mixture523.reward_rate
#print axioms FrontierRL.Mixture523.reward_rate
example : ∀ {ι : Type} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {e : ι → ℝ → ℝ} {u j : ι}, Flow r e → Choice r e u j → ∀ i : ι, r i < r u → Tendsto (fun t => t*w e i t) atTop (𝓝 (((winners r e u).card:ℝ)/(((winners r e u).card+(others r u).card:ℝ)*(r u-r i)))) := FrontierRL.Mixture523.inferior_rate
#print axioms FrontierRL.Mixture523.inferior_rate
example : ∀ {ι : Type} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {e : ι → ℝ → ℝ} {u j : ι}, Flow r e → Choice r e u j → ∀ i : ι, r i = r u → e i 0 < e u 0 → 0 < amplitude r e u i ∧ Tendsto (fun t => t^(others r u).card * w e i t^((winners r e u).card+(others r u).card)) atTop (𝓝 (amplitude r e u i)) := FrontierRL.Mixture523.tie_rate
#print axioms FrontierRL.Mixture523.tie_rate

end FrontierRL.Mixture523

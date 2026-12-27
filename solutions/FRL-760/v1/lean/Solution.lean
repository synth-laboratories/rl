import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Secant
noncomputable section
open Set Metric Filter
open scoped RealInnerProductSpace Topology

-- Work in the linear span of occupancy differences.
def Differences {E : Type} [AddCommGroup E] (A : Set E) : Set E :=
  {d | ∃ x ∈ A, ∃ y ∈ A, x - y = d}

def Polar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) : Set E := {q | ∀ d ∈ S, 0 ≤ ⟪q,d⟫}

def Cone {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) : Set E := Polar (Polar S)

def Lineality {E : Type} [AddCommGroup E] (K : Set E) : Set E :=
  {d | d ∈ K ∧ -d ∈ K}

def Gains {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (r : E) (ε : ℝ) := {d ∈ Differences A | ε < ⟪r,d⟫}

def Ties {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (r : E) := {d ∈ Differences A | ⟪r,d⟫ = 0}

def Unhackable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (r q : E) (ε : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, ⟪q,x⟫ < ⟪q,y⟫ → ⟪r,x⟫ ≤ ⟪r,y⟫ + ε

def SameOrder {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (r q : E) :=
  ∀ x ∈ A, ∀ y ∈ A, (⟪r,x⟫ < ⟪r,y⟫ ↔ ⟪q,x⟫ < ⟪q,y⟫)

def Active {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (q : E) := ∃ x ∈ A, ∃ y ∈ A, ⟪q,x⟫ ≠ ⟪q,y⟫

theorem active_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (h : Submodule.span ℝ (Differences A) = ⊤) (q : E) :
    Active A q ↔ q ≠ 0 := by
  constructor
  · rintro ⟨x,_,y,_,hne⟩ rfl
    simp at hne
  · intro hn
    by_contra ha
    unfold Active at ha
    push_neg at ha
    have hh (z : E) (hz : z ∈ Submodule.span ℝ (Differences A)) : ⟪q,z⟫ = 0 := by
      induction hz using Submodule.span_induction with
      | mem d hd =>
        obtain ⟨x,hx,y,hy,rfl⟩ := hd
        rw [inner_sub_right, ha x hx y hy, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul r d _ hd => rw [real_inner_smul_right, hd, mul_zero]
    have hq := hh q (by rw [h]; trivial)
    rw [real_inner_self_eq_norm_sq] at hq
    have := norm_pos_iff.mpr hn
    nlinarith

theorem admissible {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (r q : E) (ε : ℝ) :
    Unhackable A r q ε ↔ q ∈ Polar (Gains A r ε) := by
  constructor
  · intro h d hd
    obtain ⟨⟨x,hx,y,hy,rfl⟩,hv⟩ := hd
    rw [inner_sub_right] at hv ⊢
    by_contra! hrev
    linarith [h x hx y hy (sub_neg.mp hrev)]
  · intro h x hx y hy hq
    by_contra! he
    have hn := h (x-y) ⟨⟨x,hx,y,hy,rfl⟩,by rw [inner_sub_right]; linarith⟩
    rw [inner_sub_right] at hn
    linarith

theorem polar_closed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) : IsClosed (Polar S) := by
  have he : Polar S = ⋂ d ∈ S, {q | 0 ≤ ⟪q,d⟫} := by
    ext q
    simp [Polar]
  rw [he]
  exact isClosed_biInter fun _ _ => isClosed_le continuous_const
    (continuous_id.inner continuous_const)

theorem polar_scale {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (q : E) (hq : q ∈ Polar S) (t : ℝ) (ht : 0 ≤ t) :
    t • q ∈ Polar S := by
  intro d hd
  rw [real_inner_smul_left]
  exact mul_nonneg ht (hq d hd)

theorem on_line {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (x : E) :
    x ∈ Lineality (Cone S) ↔ ∀ q ∈ Polar S, ⟪q,x⟫ = 0 := by
  constructor
  · rintro ⟨h,k⟩ q hq
    have ha := h q hq
    have hb := k q hq
    rw [inner_neg_left] at hb
    rw [real_inner_comm]
    linarith
  · intro h
    constructor
    · intro q hq
      rw [real_inner_comm, h q hq]
    · intro q hq
      rw [inner_neg_left, real_inner_comm, h q hq, neg_zero]

theorem interior_strict {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (x : E) (hx : x ∈ interior (Cone S))
    (q : E) (hq : q ∈ Polar S) (hn : q ≠ 0) : 0 < ⟪q,x⟫ := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hq' := norm_pos_iff.mpr hn
  let t := δ / (2 * ‖q‖)
  have ht : 0 < t := by unfold t; positivity
  have hy : x - t • q ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul_of_nonneg ht.le]
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * ‖q‖)]
    nlinarith
  have hp := hb hy q hq
  rw [real_inner_comm, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hp
  exact lt_of_lt_of_le (by positivity : 0 < t * ‖q‖ ^ 2) (sub_nonneg.mp hp)

theorem uniform_positive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) (x : E)
    (h : ∀ q ∈ Polar S, q ≠ 0 → 0 < ⟪q,x⟫) :
    ∃ δ > (0 : ℝ), ∀ q ∈ Polar S, ‖q‖ = 1 → δ ≤ ⟪q,x⟫ := by
  letI := FiniteDimensional.proper_real E
  let T := Polar S ∩ sphere (0 : E) 1
  have hc : IsCompact T := (isCompact_sphere (0 : E) 1).inter_left (polar_closed S)
  by_cases hn : T.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn
      (f := fun q => ⟪q,x⟫) (continuous_id.inner continuous_const).continuousOn
    have hz : p ≠ 0 := by
      intro he
      have hh := hp.2
      simp [he] at hh
    refine ⟨⟪p,x⟫, h p hp.1 hz, fun q hq hq' => ?_⟩
    exact hmin ⟨hq,by simpa [Metric.mem_sphere] using hq'⟩
  · refine ⟨1, one_pos, fun q hq hq' => ?_⟩
    exact False.elim (hn ⟨q,hq,by simpa [Metric.mem_sphere] using hq'⟩)

theorem strict_interior {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) (x : E)
    (h : ∀ q ∈ Polar S, q ≠ 0 → 0 < ⟪q,x⟫) :
    x ∈ interior (Cone S) := by
  obtain ⟨δ,hδ,hu⟩ := uniform_positive S x h
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro y hy q hq
  rw [real_inner_comm]
  by_cases hn : q = 0
  · simp [hn]
  have hpos := norm_pos_iff.mpr hn
  let p := ‖q‖⁻¹ • q
  have hp : p ∈ Polar S := polar_scale _ _ hq _ (by positivity)
  have he : ‖p‖ = 1 := by
    rw [show p = ‖q‖⁻¹ • q from rfl, norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ hpos.ne']
  have hl := hu p hp he
  have hb := (le_abs_self ⟪p,x-y⟫).trans (abs_real_inner_le_norm p (x-y))
  rw [inner_sub_right, he, one_mul, ← dist_eq_norm, dist_comm] at hb
  have hc : 0 < ⟪p,y⟫ := by linarith [Metric.mem_ball.mp hy]
  rw [show p = ‖q‖⁻¹ • q from rfl, real_inner_smul_left] at hc
  exact (pos_of_mul_pos_right hc (by positivity)).le

theorem order_parts {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (r q : E) :
    SameOrder A r q ↔
      (∀ d ∈ Ties A r, ⟪q,d⟫ = 0) ∧ (∀ d ∈ Gains A r 0, 0 < ⟪q,d⟫) := by
  constructor
  · intro h
    constructor
    · rintro d ⟨⟨x,hx,y,hy,rfl⟩,he⟩
      rw [inner_sub_right] at he ⊢
      rcases lt_trichotomy ⟪q,x⟫ ⟪q,y⟫ with hxy | hxy | hxy
      · linarith [(h x hx y hy).mpr hxy]
      · exact sub_eq_zero.mpr hxy
      · linarith [(h y hy x hx).mpr hxy]
    · rintro d ⟨⟨x,hx,y,hy,rfl⟩,he⟩
      rw [inner_sub_right] at he ⊢
      exact sub_pos.mpr ((h y hy x hx).mp (sub_pos.mp he))
  · rintro ⟨ht,hg⟩ x hx y hy
    have strict (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ A)
        (h : ⟪r,a⟫ < ⟪r,b⟫) : ⟪q,a⟫ < ⟪q,b⟫ := by
      have he := hg (b-a) ⟨⟨b,hb,a,ha,rfl⟩,by rw [inner_sub_right]; exact sub_pos.mpr h⟩
      rw [inner_sub_right] at he
      exact sub_pos.mp he
    refine ⟨strict x hx y hy, ?_⟩
    intro he
    rcases lt_trichotomy ⟪r,x⟫ ⟪r,y⟫ with h | h | h
    · exact h
    · have hz := ht (x-y) ⟨⟨x,hx,y,hy,rfl⟩,by rw [inner_sub_right,h,sub_self]⟩
      rw [inner_sub_right] at hz
      linarith
    · exact False.elim (he.not_ge (strict y hy x hx h).le)

theorem rigidity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Set E) (r : E) (ε : ℝ)
    (span : Submodule.span ℝ (Differences A) = ⊤) :
    (∀ q, Active A q → Unhackable A r q ε → SameOrder A r q) ↔
      Ties A r ⊆ Lineality (Cone (Gains A r ε)) ∧
      Gains A r 0 ⊆ interior (Cone (Gains A r ε)) := by
  constructor
  · intro h
    have hp (q : E) (hq : q ∈ Polar (Gains A r ε)) (hn : q ≠ 0) :=
      (order_parts A r q).mp
        (h q ((active_iff A span q).mpr hn) ((admissible A r q ε).mpr hq))
    constructor
    · intro d hd
      apply (on_line _ d).mpr
      intro q hq
      by_cases hn : q = 0
      · simp [hn]
      · exact (hp q hq hn).1 d hd
    · intro d hd
      exact strict_interior _ _ (fun q hq hn => (hp q hq hn).2 d hd)
  · rintro ⟨ht,hg⟩ q ha hu
    have hp := (admissible A r q ε).mp hu
    apply (order_parts A r q).mpr
    exact ⟨fun d hd => (on_line _ d).mp (ht hd) q hp,
      fun d hd => interior_strict _ d (hg hd) q hp ((active_iff A span q).mp ha)⟩

theorem geometry_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Set E) (r : E) (ε : ℝ)
    (span : Submodule.span ℝ (Differences A) = ⊤) :
    (∃ q, Active A q ∧ Unhackable A r q ε ∧ ¬ SameOrder A r q) ↔
      (∃ d ∈ Ties A r, d ∉ Lineality (Cone (Gains A r ε))) ∨
      (∃ d ∈ Gains A r 0, d ∉ interior (Cone (Gains A r ε))) := by
  have h := not_congr (rigidity A r ε span)
  rw [not_and_or] at h
  simp only [Set.not_subset] at h
  push_neg at h
  exact h

-- Rigidity for analytic functions on a connected open parameter domain.
def Compatible {D : Type} (S : Set D) (f g : D → ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, f x < f y → g x ≤ g y

theorem compatible_swap {D : Type} {S : Set D} {f g : D → ℝ} (h : Compatible S f g) :
    Compatible S g f := by
  intro x hx y hy he
  exact le_of_not_gt (fun hgt => he.not_ge (h y hy x hx hgt))

theorem no_plateau {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {S : Set D} (ho : IsOpen S) (hc : IsPreconnected S)
    {f g : D → ℝ} (hf : ContinuousOn f S) (hg : AnalyticOnNhd ℝ g S)
    (hv : ∃ x ∈ S, ∃ y ∈ S, g x ≠ g y) (h : Compatible S f g)
    {x y : D} (hx : x ∈ S) (hy : y ∈ S) (he : f x < f y) : g x < g y := by
  apply lt_of_le_of_ne (h x hx y hy he)
  intro e
  obtain ⟨v,hv1,hv2⟩ := exists_between he
  obtain ⟨z,hz,hz'⟩ := hc.intermediate_value hx hy hf ⟨hv1.le,hv2.le⟩
  have hm : f z ∈ Ioo (f x) (f y) := by rw [hz']; exact ⟨hv1,hv2⟩
  have hs : g =ᶠ[𝓝 z] (fun _ => g x) := by
    have hnear : ∀ᶠ w in 𝓝 z, f w ∈ Ioo (f x) (f y) :=
      (hf.continuousAt (ho.mem_nhds hz)).eventually (isOpen_Ioo.mem_nhds hm)
    filter_upwards [ho.mem_nhds hz,hnear] with w hw hw'
    exact le_antisymm ((h w hw y hy hw'.2).trans_eq e.symm) (h x hx w hw hw'.1)
  have hid := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz hs
  obtain ⟨a,ha,b,hb,hn⟩ := hv
  exact hn ((hid ha).trans (hid hb).symm)

theorem analytic_orders {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {S : Set D} (ho : IsOpen S) (hc : IsPreconnected S)
    {f g : D → ℝ} (hf : AnalyticOnNhd ℝ f S) (hg : AnalyticOnNhd ℝ g S)
    (hu : ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y) (hv : ∃ x ∈ S, ∃ y ∈ S, g x ≠ g y)
    (h : Compatible S f g) (x : D) (hx : x ∈ S) (y : D) (hy : y ∈ S) :
    f x < f y ↔ g x < g y := by
  exact ⟨no_plateau ho hc hf.continuousOn hg hv h hx hy,
    no_plateau ho hc hg.continuousOn hf hu (compatible_swap h) hx hy⟩

def ClosedGains {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (r : E) (ε : ℝ) := {d ∈ Differences A | ε ≤ ⟪r,d⟫}

theorem compact_differences {E : Type} [NormedAddCommGroup E] (A : Set E)
    (ha : IsCompact A) : IsCompact (Differences A) := by
  have he : Differences A = (fun p : E × E => p.1 - p.2) '' (A ×ˢ A) := by
    ext d
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      exact ⟨(x,y),⟨hx,hy⟩,he⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩
      exact ⟨x,hx,y,hy,he⟩
  rw [he]
  exact (ha.prod ha).image (continuous_fst.sub continuous_snd)

theorem compact_flatten {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (ha : IsCompact A) (span : Submodule.span ℝ (Differences A) = ⊤)
    (r a : E) (hind : ∀ t : ℝ, a ≠ t • r)
    (ε : ℝ) (he : 0 < ε) (hn : (ClosedGains A r ε).Nonempty) :
    ∃ q, Active A q ∧ Unhackable A r q ε ∧ ∃ d ∈ ClosedGains A r ε, ⟪q,d⟫ = 0 := by
  have hs : IsClosed {d : E | ε ≤ ⟪r,d⟫} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hc : IsCompact (ClosedGains A r ε) := (compact_differences A ha).inter_right hs
  let ratio (d : E) := ⟪a,d⟫ / ⟪r,d⟫
  have hr (d : E) (hd : d ∈ ClosedGains A r ε) : 0 < ⟪r,d⟫ := he.trans_le hd.2
  have hf : ContinuousOn ratio (ClosedGains A r ε) :=
    (continuous_const.inner continuous_id).continuousOn.div
      (continuous_const.inner continuous_id).continuousOn (fun d h => (hr d h).ne')
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn hf
  refine ⟨a - ratio p • r, (active_iff A span _).mpr (sub_ne_zero.mpr (hind _)),
    (admissible A r _ ε).mpr ?_, p,hp,?_⟩
  · intro d hd
    have hmem : d ∈ ClosedGains A r ε := ⟨hd.1, hd.2.le⟩
    have hl : ratio p ≤ ratio d := hmin hmem
    rw [inner_sub_left, real_inner_smul_left]
    exact sub_nonneg.mpr ((le_div_iff₀ (hr d hmem)).mp hl)
  · rw [inner_sub_left, real_inner_smul_left, show ratio p = ⟪a,p⟫ / ⟪r,p⟫ from rfl,
      div_mul_cancel₀ _ (hr p hp).ne', sub_self]

theorem compact_tolerance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (ha : IsCompact A) (span : Submodule.span ℝ (Differences A) = ⊤)
    (r a : E) (hr : Active A r) (hind : ∀ t : ℝ, a ≠ t • r) (ε : ℝ) (he : 0 < ε) :
    ∃ q, Active A q ∧ Unhackable A r q ε ∧ ¬ SameOrder A r q := by
  by_cases hn : (ClosedGains A r ε).Nonempty
  · obtain ⟨q,hq,hu,d,hd,heq⟩ := compact_flatten A ha span r a hind ε he hn
    refine ⟨q,hq,hu,?_⟩
    intro hs
    exact ((order_parts A r q).mp hs).2 d ⟨hd.1,he.trans_le hd.2⟩ |>.ne' <| heq
  · have hne := (active_iff A span r).mp hr
    refine ⟨-r,(active_iff A span _).mpr (neg_ne_zero.mpr hne),
      (admissible A r _ ε).mpr ?_, ?_⟩
    · intro d hd
      exact False.elim (hn ⟨d,hd.1,hd.2.le⟩)
    · obtain ⟨x,hx,y,hy,hxy⟩ := hr
      intro hs
      have h1 := hs x hx y hy
      have h2 := hs y hy x hx
      simp only [inner_neg_left, neg_lt_neg_iff] at h1 h2
      rcases lt_or_gt_of_ne hxy with h | h
      · exact h.asymm (h1.mp h)
      · exact h.asymm (h2.mp h)

-- For a unit proxy u the angular cap is cut at cosine c.
def Cap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c : ℝ) : Set E := {w | ‖w‖ = 1 ∧ c ≤ ⟪w,u⟫}

def Plane {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) := ∃ v, ‖v‖ = 1 ∧ ⟪u,v⟫ = 0

def side {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u d : E) :=
  ‖d - ⟪u,d⟫ • u‖

def support {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c s : ℝ) (d : E) :=
  if c * ‖d‖ ≤ ⟪u,d⟫ then ‖d‖ else c * ⟪u,d⟫ + s * side u d

theorem pythagoras {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u d : E) (hu : ‖u‖ = 1) :
    ‖d‖ ^ 2 = ⟪u,d⟫ ^ 2 + side u d ^ 2 := by
  have h : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  rw [side, ← real_inner_self_eq_norm_sq (d - ⟪u,d⟫ • u), inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_left, h, real_inner_self_eq_norm_sq, real_inner_comm u d]
  ring

theorem side_dir {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u d : E) (hu : ‖u‖ = 1) (hv : Plane u) :
    ∃ v, ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 ∧ d = ⟪u,d⟫ • u + side u d • v := by
  let p := d - ⟪u,d⟫ • u
  have hz : ⟪u,p⟫ = 0 := by
    unfold p
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  by_cases h : p = 0
  · obtain ⟨v,hv1,hv2⟩ := hv
    have he : side u d = 0 := by change ‖p‖ = 0; rw [h,norm_zero]
    refine ⟨v,hv1,hv2,?_⟩
    rw [he, zero_smul, add_zero]
    exact sub_eq_zero.mp h
  · have hp := norm_pos_iff.mpr h
    refine ⟨‖p‖⁻¹ • p, ?_, ?_, ?_⟩
    · rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
    · rw [real_inner_smul_right,hz,mul_zero]
    · rw [show side u d = ‖p‖ from rfl, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
      exact (add_sub_cancel _ _).symm

theorem tilted {a b c s n : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b) (hs : 0 < s)
    (hu : c^2+s^2 = 1) (hd : n^2 = a^2+b^2) (h : a < c*n) :
    0 ≤ b*c-a*s := by
  have e : (b*c)^2 - (a*s)^2 = (c*n)^2 - a^2 := by
    linear_combination -(c^2)*hd - (a^2)*hu
  rcases le_total 0 c with hc | hc
  · rcases le_total a 0 with ha | ha
    · exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg ha hs.le)
        (mul_nonneg hb hc))
    · have ht : a^2 < (c*n)^2 := by nlinarith
      have hbc := mul_nonneg hb hc
      nlinarith
  · have hcn := mul_nonpos_of_nonpos_of_nonneg hc hn
    have has := mul_nonpos_of_nonpos_of_nonneg (h.le.trans hcn) hs.le
    have ht : (c*n)^2 < a^2 := by nlinarith
    nlinarith

theorem cap_boundary {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ⟪u,v⟫ = 0)
    (c s : ℝ) (ht : c^2+s^2 = 1) :
    c • u + s • v ∈ Cap u c ∧
    ⟪c • u + s • v,u⟫ = c ∧ ⟪c • u + s • v,v⟫ = s := by
  have h1 : ⟪c • u + s • v,u⟫ = c := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm u v,
      he, real_inner_self_eq_norm_sq, hu]
    ring
  have h2 : ⟪c • u + s • v,v⟫ = s := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he,
      real_inner_self_eq_norm_sq, hv]
    ring
  refine ⟨⟨?_,h1.ge⟩,h1,h2⟩
  have h3 := real_inner_self_eq_norm_sq (c • u + s • v)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2] at h3
  nlinarith [norm_nonneg (c • u + s • v)]

theorem edge_optimal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (c s a b : ℝ) (hs : 0 < s) (hb : 0 ≤ b)
    (hsl : 0 ≤ b*c-a*s) (hn : ‖c • u + s • v‖ = 1)
    (w : E) (hw : w ∈ Cap u c) (hu : c^2+s^2 = 1) :
    ⟪w,a • u + b • v⟫ ≤ c*a+s*b := by
  have hh := (le_abs_self ⟪w,c • u + s • v⟫).trans (abs_real_inner_le_norm w (c • u + s • v))
  rw [hn, hw.1, one_mul, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hh
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hp := mul_nonneg hsl (sub_nonneg.mpr hw.2)
  have ht := mul_nonneg hb (sub_nonneg.mpr hh)
  apply le_of_mul_le_mul_left _ hs
  linear_combination hp + ht - b*hu

theorem spherical_support {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (hv : Plane u)
    (c s : ℝ) (hs : 0 < s) (ht : c^2+s^2 = 1) (d : E) :
    (∀ w ∈ Cap u c, ⟪w,d⟫ ≤ support u c s d) ∧
    ∃ w ∈ Cap u c, ⟪w,d⟫ = support u c s d := by
  unfold support
  split
  next h =>
    constructor
    · intro w hw
      have hh := (le_abs_self ⟪w,d⟫).trans (abs_real_inner_le_norm w d)
      simpa [hw.1] using hh
    · by_cases hd : d = 0
      · have hc : c ≤ 1 := by nlinarith
        refine ⟨u,⟨hu,?_⟩,by simp [hd]⟩
        rw [real_inner_self_eq_norm_sq,hu,one_pow]
        exact hc
      · have hn := norm_pos_iff.mpr hd
        refine ⟨‖d‖⁻¹ • d,⟨?_,?_⟩,?_⟩
        · rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
        · rw [real_inner_smul_left, real_inner_comm u d, ← div_eq_inv_mul]
          exact (le_div_iff₀ hn).mpr h
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp
  next h =>
    obtain ⟨v,hv',he,hd⟩ := side_dir u d hu hv
    obtain ⟨hm,h1,h2⟩ := cap_boundary u v hu hv' he c s ht
    have hb : 0 ≤ side u d := norm_nonneg _
    have hsl := tilted (norm_nonneg d) hb hs ht (pythagoras u d hu) (lt_of_not_ge h)
    constructor
    · intro w hw
      calc
        ⟪w,d⟫ = ⟪w,⟪u,d⟫ • u + side u d • v⟫ := congrArg (fun y => ⟪w,y⟫) hd
        _ ≤ _ := edge_optimal u v c s _ _ hs hb hsl hm.1 w hw ht
    · refine ⟨c • u + s • v,hm,?_⟩
      have hx := congrArg (fun y => ⟪c • u + s • v,y⟫) hd
      dsimp only at hx
      rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1,h2]
      ring

theorem cap_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (hv : Plane u) (c s : ℝ)
    (hs : 0 < s) (ht : c^2+s^2 = 1) (d : E) (z : ℝ) :
    (∀ w ∈ Cap u c, ⟪w,d⟫ ≤ z) ↔ support u c s d ≤ z := by
  obtain ⟨ha,w,hw,he⟩ := spherical_support u hu hv c s hs ht d
  exact ⟨fun h => he ▸ h w hw, fun h v hm => (ha v hm).trans h⟩

def RiskOK {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (u : E) (c : ℝ) (base x : E) (z : ℝ) : Prop :=
  x ∈ Ω ∧ ∀ w ∈ Cap u c, ⟪w,base⟫ ≤ ⟪w,x⟫ ∧
    ∀ v ∈ Ω, ⟪w,v⟫ - ⟪w,x⟫ ≤ z

theorem frontier {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (u : E) (hu : ‖u‖ = 1) (hv : Plane u)
    (c s : ℝ) (hs : 0 < s) (ht : c^2+s^2 = 1) (base x : E) (z : ℝ) :
    RiskOK Ω u c base x z ↔ x ∈ Ω ∧ support u c s (base - x) ≤ 0 ∧
      ∀ v ∈ Ω, support u c s (v - x) ≤ z := by
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,(cap_test u hu hv c s hs ht _ _).mp ?_,?_⟩
    · intro w hw
      rw [inner_sub_right]
      exact sub_nonpos.mpr (h w hw).1
    · intro v hm
      apply (cap_test u hu hv c s hs ht _ _).mp
      intro w hw
      rw [inner_sub_right]
      exact (h w hw).2 v hm
  · rintro ⟨hx,hb,hv'⟩
    refine ⟨hx,?_⟩
    intro w hw
    have hb' := (cap_test u hu hv c s hs ht _ _).mpr hb w hw
    rw [inner_sub_right] at hb'
    refine ⟨sub_nonpos.mp hb',?_⟩
    intro v hm
    rw [← inner_sub_right]
    exact (cap_test u hu hv c s hs ht _ _).mpr (hv' v hm) w hw

theorem safety_scalar {a n b s c : ℝ} (hn : 0 < n) (hb : 0 ≤ b)
    (hs : 0 < s) (ht : c^2+s^2 = 1) (hd : n^2 = a^2+b^2) :
    (if c*n ≤ a then n else c*a+s*b) ≤ 0 ↔ 0 ≤ c ∧ a ≤ -(s*n) := by
  have hsn := mul_pos hs hn
  split
  next h =>
    constructor
    · exact fun he => False.elim (hn.not_ge he)
    · rintro ⟨hc,ha⟩
      linarith [mul_nonneg hc hn.le]
  next h =>
    have he : (c*a)^2-(s*b)^2 = a^2 - (s*n)^2 := by
      linear_combination a^2*ht + s^2*hd
    have hp := mul_nonneg hs.le hb
    have hl := lt_of_not_ge h
    constructor
    · intro hk
      have hc : 0 ≤ c := by
        by_contra! hc
        have ha : a < 0 := hl.trans (mul_neg_of_neg_of_pos hc hn)
        linarith [mul_pos_of_neg_of_neg hc ha]
      have ha : a ≤ 0 := by
        rcases hc.eq_or_lt with e | e
        · rw [← e,zero_mul] at hl
          exact hl.le
        · exact nonpos_of_mul_nonpos_right (by linarith : c*a ≤ 0) e
      have hh : (s*b)^2 ≤ (c*a)^2 := by nlinarith
      exact ⟨hc,by nlinarith⟩
    · rintro ⟨hc,ha⟩
      have hl' := mul_nonpos_of_nonneg_of_nonpos hc (by linarith : a ≤ 0)
      have hh : (s*n)^2 ≤ a^2 := by nlinarith
      nlinarith

theorem safe_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (hv : Plane u) (c s : ℝ)
    (hs : 0 < s) (ht : c^2+s^2 = 1) (base x : E) (hne : x ≠ base) :
    (∀ w ∈ Cap u c, ⟪w,base⟫ ≤ ⟪w,x⟫) ↔
      0 ≤ c ∧ s * ‖x-base‖ ≤ ⟪u,x-base⟫ := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hp := cap_test u hu hv c s hs ht (base-x) 0
  have hb := safety_scalar hn (show 0 ≤ side u (base-x) from norm_nonneg _) hs ht
    (pythagoras u (base-x) hu)
  have h := hp.trans hb
  simp only [inner_sub_right, sub_nonpos] at h
  rw [h,norm_sub_rev,inner_sub_right]
  constructor <;> rintro ⟨hc,ha⟩ <;> exact ⟨hc,by linarith⟩

def Epigraph {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c : ℝ) (d : E) (z : ℝ) := ∃ t : ℝ, 0 ≤ t ∧ ‖d+t • u‖ ≤ z+c*t

theorem conic_support {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (hv : Plane u) (c s : ℝ)
    (hs : 0 < s) (ht : c^2+s^2 = 1) (d : E) (z : ℝ) :
    support u c s d ≤ z ↔ Epigraph u c d z := by
  constructor
  · intro hz
    unfold support at hz
    split at hz
    next => exact ⟨0,le_rfl,by simpa using hz⟩
    next h =>
      obtain ⟨v,hv',he,hd⟩ := side_dir u d hu hv
      have hn := (cap_boundary u v hu hv' he c s ht).1.1
      have hb : 0 ≤ side u d := norm_nonneg _
      have hsl := tilted (norm_nonneg d) hb hs ht (pythagoras u d hu) (lt_of_not_ge h)
      let t := (side u d*c-⟪u,d⟫*s)/s
      refine ⟨t,div_nonneg hsl hs.le,?_⟩
      have hl : d + t • u = (side u d / s) • (c • u + s • v) := by
        rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hs.ne']
        have heq : side u d / s * c = ⟪u,d⟫ + t := by
          unfold t
          field_simp
          ring
        rw [heq, add_smul, add_right_comm, ← hd]
      rw [hl,norm_smul_of_nonneg (div_nonneg hb hs.le),hn,mul_one]
      apply le_trans _ (add_le_add_right hz (c*t))
      have e : side u d / s = (c*⟪u,d⟫ + s*side u d) + c*t := by
        unfold t
        field_simp
        linear_combination -(side u d)*ht
      exact e.le
  · rintro ⟨t,ht',he⟩
    apply (cap_test u hu hv c s hs ht d z).mp
    intro w hw
    have hv' := (le_abs_self ⟪w,d+t • u⟫).trans (abs_real_inner_le_norm w (d+t • u))
    rw [hw.1,one_mul,inner_add_right,real_inner_smul_right] at hv'
    linarith [mul_le_mul_of_nonneg_left hw.2 ht']

-- A vertex list is sufficient when every linear objective is dominated there.
def Dominates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω V : Set E) : Prop := V ⊆ Ω ∧ ∀ w : E, ∀ y ∈ Ω, ∃ v ∈ V, ⟪w,y⟫ ≤ ⟪w,v⟫

theorem conic_frontier {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω V : Set E) (hV : Dominates Ω V) (u : E) (hu : ‖u‖ = 1) (hv : Plane u)
    (c s : ℝ) (hs : 0 < s) (ht : c^2+s^2 = 1) (base x : E) (z : ℝ) :
    RiskOK Ω u c base x z ↔ x ∈ Ω ∧ Epigraph u c (base-x) 0 ∧
      ∀ v ∈ V, Epigraph u c (v-x) z := by
  constructor
  · intro h
    obtain ⟨hx,hb,hr⟩ := (frontier Ω u hu hv c s hs ht base x z).mp h
    exact ⟨hx,(conic_support u hu hv c s hs ht _ _).mp hb,
      fun v hm => (conic_support u hu hv c s hs ht _ _).mp (hr v (hV.1 hm))⟩
  · rintro ⟨hx,hb,hr⟩
    have ep (d : E) (b : ℝ) := (cap_test u hu hv c s hs ht d b).trans
      (conic_support u hu hv c s hs ht d b)
    refine ⟨hx,?_⟩
    intro w hw
    have h1 := (ep _ _).mpr hb w hw
    rw [inner_sub_right] at h1
    refine ⟨sub_nonpos.mp h1,?_⟩
    intro y hy
    obtain ⟨v,hm,h2⟩ := hV.2 w y hy
    have h3 := (ep _ _).mpr (hr v hm) w hw
    rw [inner_sub_right] at h3
    exact (sub_le_sub_right h2 _).trans h3

theorem zero_aperture {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) : Cap u 1 = {u} := by
  ext w
  constructor
  · rintro ⟨hw,hc⟩
    have he := real_inner_self_eq_norm_sq (w-u)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm w u,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw,hu] at he
    have hz : ‖w-u‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · rintro (rfl : w = u)
    exact ⟨hu,by rw [real_inner_self_eq_norm_sq,hu,one_pow]⟩

theorem interval_case {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (hs : ∀ w : E, ‖w‖ = 1 → w = u ∨ w = -u)
    (c : ℝ) (hl : -1 < c) (hh : c ≤ 1) : Cap u c = {u} := by
  ext w
  constructor
  · rintro ⟨hw,hc⟩
    rcases hs w hw with e | e
    · exact e
    · rw [e,inner_neg_left,real_inner_self_eq_norm_sq,hu,one_pow] at hc
      exact False.elim (hl.not_ge hc)
  · rintro (rfl : w = u)
    exact ⟨hu,by rw [real_inner_self_eq_norm_sq,hu,one_pow]; exact hh⟩

theorem full_aperture {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (d : E) (z : ℝ) :
    (∀ w ∈ Cap u (-1), ⟪w,d⟫ ≤ z) ↔ ‖d‖ ≤ z := by
  have h (w : E) (hw : ‖w‖ = 1) : w ∈ Cap u (-1) := by
    have hh := (abs_le.mp (abs_real_inner_le_norm w u)).1
    rw [hu,hw,one_mul] at hh
    exact ⟨hw,hh⟩
  constructor
  · intro ha
    by_cases hd : d = 0
    · simpa [hd] using ha u (h u hu)
    have hn := norm_pos_iff.mpr hd
    have hw : ‖‖d‖⁻¹ • d‖ = 1 := by
      rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
    have ht := ha _ (h _ hw)
    have he : ⟪‖d‖⁻¹ • d,d⟫ = ‖d‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    exact he ▸ ht
  · intro hd w hw
    have hb := (le_abs_self ⟪w,d⟫).trans (abs_real_inner_le_norm w d)
    rw [hw.1,one_mul] at hb
    exact hb.trans hd

end
open Set Metric Filter
open scoped RealInnerProductSpace Topology

-- Target comparisons and dependency checks.
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E) (_h : Submodule.span ℝ (Differences A) = ⊤) (q : E), Active A q ↔ q ≠ 0 := FrontierRL.Secant.active_iff
#print axioms FrontierRL.Secant.active_iff
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E) (r q : E) (ε : ℝ), Unhackable A r q ε ↔ q ∈ Polar (Gains A r ε) := FrontierRL.Secant.admissible
#print axioms FrontierRL.Secant.admissible
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E), IsClosed (Polar S) := FrontierRL.Secant.polar_closed
#print axioms FrontierRL.Secant.polar_closed
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) (q : E) (_hq : q ∈ Polar S) (t : ℝ) (_ht : 0 ≤ t), t • q ∈ Polar S := FrontierRL.Secant.polar_scale
#print axioms FrontierRL.Secant.polar_scale
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) (x : E), x ∈ Lineality (Cone S) ↔ ∀ q ∈ Polar S, ⟪q,x⟫ = 0 := FrontierRL.Secant.on_line
#print axioms FrontierRL.Secant.on_line
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) (x : E) (_hx : x ∈ interior (Cone S)) (q : E) (_hq : q ∈ Polar S) (_hn : q ≠ 0), 0 < ⟪q,x⟫ := FrontierRL.Secant.interior_strict
#print axioms FrontierRL.Secant.interior_strict
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Set E) (x : E) (_h : ∀ q ∈ Polar S, q ≠ 0 → 0 < ⟪q,x⟫), ∃ δ > (0 : ℝ), ∀ q ∈ Polar S, ‖q‖ = 1 → δ ≤ ⟪q,x⟫ := FrontierRL.Secant.uniform_positive
#print axioms FrontierRL.Secant.uniform_positive
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Set E) (x : E) (_h : ∀ q ∈ Polar S, q ≠ 0 → 0 < ⟪q,x⟫), x ∈ interior (Cone S) := FrontierRL.Secant.strict_interior
#print axioms FrontierRL.Secant.strict_interior
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E) (r q : E), SameOrder A r q ↔ (∀ d ∈ Ties A r, ⟪q,d⟫ = 0) ∧ (∀ d ∈ Gains A r 0, 0 < ⟪q,d⟫) := FrontierRL.Secant.order_parts
#print axioms FrontierRL.Secant.order_parts
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : Set E) (r : E) (ε : ℝ) (_span : Submodule.span ℝ (Differences A) = ⊤), (∀ q, Active A q → Unhackable A r q ε → SameOrder A r q) ↔ Ties A r ⊆ Lineality (Cone (Gains A r ε)) ∧ Gains A r 0 ⊆ interior (Cone (Gains A r ε)) := FrontierRL.Secant.rigidity
#print axioms FrontierRL.Secant.rigidity
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : Set E) (r : E) (ε : ℝ) (_span : Submodule.span ℝ (Differences A) = ⊤), (∃ q, Active A q ∧ Unhackable A r q ε ∧ ¬ SameOrder A r q) ↔ (∃ d ∈ Ties A r, d ∉ Lineality (Cone (Gains A r ε))) ∨ (∃ d ∈ Gains A r 0, d ∉ interior (Cone (Gains A r ε))) := FrontierRL.Secant.geometry_test
#print axioms FrontierRL.Secant.geometry_test
example : ∀ {D : Type} {S : Set D} {f g : D → ℝ} (_h : Compatible S f g), Compatible S g f := FrontierRL.Secant.compatible_swap
#print axioms FrontierRL.Secant.compatible_swap
example : ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {S : Set D} (_ho : IsOpen S) (_hc : IsPreconnected S) {f g : D → ℝ} (_hf : ContinuousOn f S) (_hg : AnalyticOnNhd ℝ g S) (_hv : ∃ x ∈ S, ∃ y ∈ S, g x ≠ g y) (_h : Compatible S f g) {x y : D} (_hx : x ∈ S) (_hy : y ∈ S) (_he : f x < f y), g x < g y := FrontierRL.Secant.no_plateau
#print axioms FrontierRL.Secant.no_plateau
example : ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {S : Set D} (_ho : IsOpen S) (_hc : IsPreconnected S) {f g : D → ℝ} (_hf : AnalyticOnNhd ℝ f S) (_hg : AnalyticOnNhd ℝ g S) (_hu : ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y) (_hv : ∃ x ∈ S, ∃ y ∈ S, g x ≠ g y) (_h : Compatible S f g) (x : D) (_hx : x ∈ S) (y : D) (_hy : y ∈ S), f x < f y ↔ g x < g y := FrontierRL.Secant.analytic_orders
#print axioms FrontierRL.Secant.analytic_orders
example : ∀ {E : Type} [NormedAddCommGroup E] (A : Set E) (_ha : IsCompact A), IsCompact (Differences A) := FrontierRL.Secant.compact_differences
#print axioms FrontierRL.Secant.compact_differences
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E) (_ha : IsCompact A) (_span : Submodule.span ℝ (Differences A) = ⊤) (r a : E) (_hind : ∀ t : ℝ, a ≠ t • r) (ε : ℝ) (_he : 0 < ε) (_hn : (ClosedGains A r ε).Nonempty), ∃ q, Active A q ∧ Unhackable A r q ε ∧ ∃ d ∈ ClosedGains A r ε, ⟪q,d⟫ = 0 := FrontierRL.Secant.compact_flatten
#print axioms FrontierRL.Secant.compact_flatten
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Set E) (_ha : IsCompact A) (_span : Submodule.span ℝ (Differences A) = ⊤) (r a : E) (_hr : Active A r) (_hind : ∀ t : ℝ, a ≠ t • r) (ε : ℝ) (_he : 0 < ε), ∃ q, Active A q ∧ Unhackable A r q ε ∧ ¬ SameOrder A r q := FrontierRL.Secant.compact_tolerance
#print axioms FrontierRL.Secant.compact_tolerance
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u d : E) (_hu : ‖u‖ = 1), ‖d‖ ^ 2 = ⟪u,d⟫ ^ 2 + side u d ^ 2 := FrontierRL.Secant.pythagoras
#print axioms FrontierRL.Secant.pythagoras
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u d : E) (_hu : ‖u‖ = 1) (_hv : Plane u), ∃ v, ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 ∧ d = ⟪u,d⟫ • u + side u d • v := FrontierRL.Secant.side_dir
#print axioms FrontierRL.Secant.side_dir
example : ∀ {a b c s n : ℝ} (_hn : 0 ≤ n) (_hb : 0 ≤ b) (_hs : 0 < s) (_hu : c^2+s^2 = 1) (_hd : n^2 = a^2+b^2) (_h : a < c*n), 0 ≤ b*c-a*s := FrontierRL.Secant.tilted
#print axioms FrontierRL.Secant.tilted
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) (_hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) (_he : ⟪u,v⟫ = 0) (c s : ℝ) (_ht : c^2+s^2 = 1), c • u + s • v ∈ Cap u c ∧ ⟪c • u + s • v,u⟫ = c ∧ ⟪c • u + s • v,v⟫ = s := FrontierRL.Secant.cap_boundary
#print axioms FrontierRL.Secant.cap_boundary
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) (c s a b : ℝ) (_hs : 0 < s) (_hb : 0 ≤ b) (_hsl : 0 ≤ b*c-a*s) (_hn : ‖c • u + s • v‖ = 1) (w : E) (_hw : w ∈ Cap u c) (_hu : c^2+s^2 = 1), ⟪w,a • u + b • v⟫ ≤ c*a+s*b := FrontierRL.Secant.edge_optimal
#print axioms FrontierRL.Secant.edge_optimal
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (_hu : ‖u‖ = 1) (_hv : Plane u) (c s : ℝ) (_hs : 0 < s) (_ht : c^2+s^2 = 1) (d : E), (∀ w ∈ Cap u c, ⟪w,d⟫ ≤ support u c s d) ∧ ∃ w ∈ Cap u c, ⟪w,d⟫ = support u c s d := FrontierRL.Secant.spherical_support
#print axioms FrontierRL.Secant.spherical_support
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (_hu : ‖u‖ = 1) (_hv : Plane u) (c s : ℝ) (_hs : 0 < s) (_ht : c^2+s^2 = 1) (d : E) (z : ℝ), (∀ w ∈ Cap u c, ⟪w,d⟫ ≤ z) ↔ support u c s d ≤ z := FrontierRL.Secant.cap_test
#print axioms FrontierRL.Secant.cap_test
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ω : Set E) (u : E) (_hu : ‖u‖ = 1) (_hv : Plane u) (c s : ℝ) (_hs : 0 < s) (_ht : c^2+s^2 = 1) (base x : E) (z : ℝ), RiskOK Ω u c base x z ↔ x ∈ Ω ∧ support u c s (base - x) ≤ 0 ∧ ∀ v ∈ Ω, support u c s (v - x) ≤ z := FrontierRL.Secant.frontier
#print axioms FrontierRL.Secant.frontier
example : ∀ {a n b s c : ℝ} (_hn : 0 < n) (_hb : 0 ≤ b) (_hs : 0 < s) (_ht : c^2+s^2 = 1) (_hd : n^2 = a^2+b^2), (if c*n ≤ a then n else c*a+s*b) ≤ 0 ↔ 0 ≤ c ∧ a ≤ -(s*n) := FrontierRL.Secant.safety_scalar
#print axioms FrontierRL.Secant.safety_scalar
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (_hu : ‖u‖ = 1) (_hv : Plane u) (c s : ℝ) (_hs : 0 < s) (_ht : c^2+s^2 = 1) (base x : E) (_hne : x ≠ base), (∀ w ∈ Cap u c, ⟪w,base⟫ ≤ ⟪w,x⟫) ↔ 0 ≤ c ∧ s * ‖x-base‖ ≤ ⟪u,x-base⟫ := FrontierRL.Secant.safe_step
#print axioms FrontierRL.Secant.safe_step
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (_hu : ‖u‖ = 1) (_hv : Plane u) (c s : ℝ) (_hs : 0 < s) (_ht : c^2+s^2 = 1) (d : E) (z : ℝ), support u c s d ≤ z ↔ Epigraph u c d z := FrontierRL.Secant.conic_support
#print axioms FrontierRL.Secant.conic_support
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ω V : Set E) (_hV : Dominates Ω V) (u : E) (_hu : ‖u‖ = 1) (_hv : Plane u) (c s : ℝ) (_hs : 0 < s) (_ht : c^2+s^2 = 1) (base x : E) (z : ℝ), RiskOK Ω u c base x z ↔ x ∈ Ω ∧ Epigraph u c (base-x) 0 ∧ ∀ v ∈ V, Epigraph u c (v-x) z := FrontierRL.Secant.conic_frontier
#print axioms FrontierRL.Secant.conic_frontier
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (_hu : ‖u‖ = 1), Cap u 1 = {u} := FrontierRL.Secant.zero_aperture
#print axioms FrontierRL.Secant.zero_aperture
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (_hu : ‖u‖ = 1) (_hs : ∀ w : E, ‖w‖ = 1 → w = u ∨ w = -u) (c : ℝ) (_hl : -1 < c) (_hh : c ≤ 1), Cap u c = {u} := FrontierRL.Secant.interval_case
#print axioms FrontierRL.Secant.interval_case
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (_hu : ‖u‖ = 1) (d : E) (z : ℝ), (∀ w ∈ Cap u (-1), ⟪w,d⟫ ≤ z) ↔ ‖d‖ ≤ z := FrontierRL.Secant.full_aperture
#print axioms FrontierRL.Secant.full_aperture

end FrontierRL.Secant

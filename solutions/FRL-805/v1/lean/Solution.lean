import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# Shared features, uncertain transformations and common generators

The finite-direction theorem bounds all admissible trajectories by one
radius. The later claims isolate the analytic or algebraic interfaces
used to pass from that bound to guarantees for coherence training.
-/

open Finset
open scoped BigOperators RealInnerProductSpace

namespace Coherence

noncomputable section

/-! ## A uniform path bound in a real finite-dimensional inner product space -/

/-- A common angular tolerance for the finitely many positive directions. -/
def tolerance_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Finset E) (v : E),
  ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ u ∈ U, 0 < ⟪v, u⟫ → e*(1 + ‖u‖) ≤ ⟪v, u⟫

theorem tolerance : tolerance_stmt := by
  intro E instE instI U v
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨e, he, he1, hw⟩ := ih
    by_cases ha : 0 < ⟪v, a⟫
    · let b := ⟪v, a⟫ / (1 + ‖a‖)
      have hb : 0 < b := by unfold b; positivity
      refine ⟨min e b, lt_min he hb, (min_le_left e b).trans he1, ?_⟩
      intro u hu hp
      rcases mem_insert.mp hu with rfl | h
      · exact (le_div_iff₀ (by positivity : 0 < 1 + ‖u‖)).mp (min_le_right e b)
      · exact (mul_le_mul_of_nonneg_right (min_le_left e b) (by positivity)).trans (hw u h hp)
    · refine ⟨e, he, he1, ?_⟩
      intro u hu hp
      rcases mem_insert.mp hu with rfl | h
      · exact (ha hp).elim
      · exact hw u h hp

def cone_exclusion_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v x u : E) (e C : ℝ),
  ‖v‖ = 1 → 0 < e → e * (1 + ‖u‖) ≤ ⟪v, u⟫ → C / e < ‖x‖ →
  (1-e^2/2)*‖x‖ < ⟪v,x⟫ → C < ⟪x,u⟫

theorem cone_exclusion : cone_exclusion_stmt := by
  intro E instE instI v x u e C hv he hdir hfar hclose
  have hnear : ‖‖x‖ • v - x‖ ≤ e * ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real,
      norm_smul_of_nonneg (norm_nonneg _), hv, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left hclose.le (norm_nonneg x)]
  have hest := (real_inner_le_norm (‖x‖ • v - x) u).trans
    (mul_le_mul_of_nonneg_right hnear (norm_nonneg u))
  rw [inner_sub_left, real_inner_smul_left] at hest
  linarith [(div_lt_iff₀ he).mp hfar, mul_le_mul_of_nonneg_left hdir (norm_nonneg x)]

/-- The bounds are on the whole step and the directions actually used. -/
def Motion {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Finset E) (A C D : ℝ) (x : ℕ → E) : Prop :=
  ‖x 0‖ ≤ A ∧ ∀ t, ‖x (t+1) - x t‖ ≤ D ∧
    ∃ a : E → ℝ, x (t+1) - x t = ∑ u ∈ U, a u • u ∧
    ∀ u ∈ U, 0 ≤ a u ∧ (0 < a u → ⟪x t,u⟫ ≤ C)

def cone_induction_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Finset E) (A C D : ℝ) (x : ℕ → E) (v : E) (e R : ℝ) (t : ℕ),
    0 ≤ A → 0 ≤ C → 0 ≤ D → Motion U A C D x → ‖v‖ = 1 →
    0 < e → e ≤ 1 → (∀ u ∈ U, 0 < ⟪v,u⟫ → e*(1+‖u‖) ≤ ⟪v,u⟫) →
    (∀ j ≤ t, ‖x j‖ ≤ R) →
    ⟪v, x t⟫ ≤ (1-e^2/2)*R + (A+C/e+D)

theorem cone_induction : cone_induction_stmt := by
  intro E instE instI U A C D x v e R t hA hC hD hm hv he he1 hdir hR
  have he2 : 0 ≤ 1-e^2/2 := by nlinarith
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (Nat.zero_le _))
  have hp := mul_nonneg he2 hR0
  have hc : 0 ≤ C/e := by positivity
  induction t with
  | zero =>
    have h := real_inner_le_norm v (x 0)
    rw [hv] at h
    linarith [hm.1]
  | succ t ih =>
    obtain ⟨hd, a, hstep, ha⟩ := hm.2 t
    have ht : ∀ j ≤ t, ‖x j‖ ≤ R :=
      fun j hj => hR j (Nat.le.step hj)
    have hinc := real_inner_le_norm v (x (t+1) - x t)
    rw [hv, inner_sub_right] at hinc
    by_cases hfar : C/e < ‖x t‖
    · by_cases hclose : (1-e^2/2)*‖x t‖ < ⟪v,x t⟫
      · have hnon : ⟪v,x (t+1) - x t⟫ ≤ 0 := by
          rw [hstep, inner_sum]
          refine Finset.sum_nonpos ?_
          intro u hu
          rw [real_inner_smul_right]
          obtain ⟨hnn, hallowed⟩ := ha u hu
          rcases hnn.eq_or_lt with hzero | hpos
          · rw [← hzero, zero_mul]
          · apply mul_nonpos_of_nonneg_of_nonpos hnn
            by_contra! hbad
            exact (not_lt_of_ge (hallowed hpos))
              (cone_exclusion v (x t) u e C hv he (hdir u hu hbad) hfar hclose)
        rw [inner_sub_right] at hnon
        exact (sub_nonpos.mp hnon).trans (ih ht)
      · linarith [mul_le_mul_of_nonneg_left (ht t le_rfl) he2]
    · have h := real_inner_le_norm v (x t)
      rw [hv] at h
      linarith

/-- The radius is selected before the path, including adaptive paths. -/
def bounded_motion_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Finset E) (A C D : ℝ), 0 ≤ A → 0 ≤ C → 0 ≤ D →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℕ → E, Motion U A C D x → ∀ t, ‖x t‖ ≤ R

theorem bounded_motion : bounded_motion_stmt := by
  intro E instE instI fin U A C D hA hC hD
  classical
  letI : ProperSpace E := FiniteDimensional.proper_real E
  let K := Metric.sphere (0 : E) 1
  have unit : ∀ v : K, ‖(v : E)‖ = 1 := by
    intro v
    simpa only [K, Metric.mem_sphere, dist_zero_right] using v.property
  have hex : ∀ v : K, ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧
      ∀ u ∈ U, 0 < ⟪(v : E),u⟫ → e*(1+‖u‖) ≤ ⟪(v : E),u⟫ :=
    fun v => tolerance U (v : E)
  let e := fun v : K => (hex v).choose
  have he := fun v : K => (hex v).choose_spec
  let cap := fun v : K => {z : E | 1 - (e v)^2/4 < ⟪(v : E),z⟫}
  have hopen : ∀ v, IsOpen (cap v) :=
    fun _ => isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hcover : K ⊆ ⋃ v, cap v := by
    intro z hz
    let v : K := ⟨z,hz⟩
    refine Set.mem_iUnion.mpr ⟨v, ?_⟩
    change 1 - (e v)^2/4 < ⟪(v : E),(v : E)⟫
    rw [real_inner_self_eq_norm_sq, unit]
    have h : 0 < e v := (he v).1
    nlinarith
  obtain ⟨V,hV⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover cap hopen hcover
  let b := fun v : K => 4 * (A + C / e v + D) / (e v)^2
  have hb : ∀ v ∈ V, 0 ≤ b v := by
    intro v _
    have h : 0 < e v := (he v).1
    dsimp [b]
    positivity
  refine ⟨∑ v ∈ V, b v, sum_nonneg hb, ?_⟩
  intro x hx t
  obtain ⟨j, hjmem, hj⟩ := (range (t+1)).exists_max_image (fun i => ‖x i‖)
    ⟨t, mem_range.mpr (Nat.lt_succ_self t)⟩
  have hm : ∀ i ≤ t, ‖x i‖ ≤ ‖x j‖ :=
    fun i hi => hj i (mem_range.mpr (Nat.lt_succ_of_le hi))
  refine (hm t le_rfl).trans ?_
  rcases (norm_nonneg (x j)).eq_or_lt with h0 | hr
  · rw [← h0]
    exact sum_nonneg hb
  have hz : ‖x j‖⁻¹ • x j ∈ K := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ hr.ne']
  obtain ⟨v, hv, hcap⟩ := Set.mem_iUnion₂.mp (hV hz)
  change 1 - (e v)^2 / 4 < ⟪(v : E), ‖x j‖⁻¹ • x j⟫ at hcap
  rw [real_inner_smul_right, ← div_eq_inv_mul] at hcap
  have hlower := (lt_div_iff₀ hr).mp hcap
  obtain ⟨he0,he1,hdir⟩ : 0 < e v ∧ e v ≤ 1 ∧ ∀ u ∈ U, 0 < ⟪(v:E), u⟫ → e v * (1+‖u‖) ≤ ⟪(v:E), u⟫ := he v
  have hj' : j ≤ t := Nat.le_of_lt_succ (mem_range.mp hjmem)
  have hupper := cone_induction U A C D x (v : E) (e v) ‖x j‖ j hA hC hD hx
    (unit v) he0 he1 hdir (fun i hi => hm i (hi.trans hj'))
  refine le_trans (b := b v) ?_ (single_le_sum hb hv)
  apply (le_div_iff₀ (sq_pos_of_pos he0)).mpr
  linarith

/-- A signed two-label update. The row chosen, the offset logits, the
anchor, the label and the estimate of the mean may all be history-dependent.
The β entries are log probabilities and l is the selected row loss signal. -/
def Anchored {E I Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : I → Y → E) (B C U D : ℝ) (x y : E) : Prop :=
  ‖y - x‖ ≤ D ∧ ∃ (i : I) (a h : Y) (f β : Y → ℝ) (l m r : ℝ),
    y - x = (r * (l-m)) • (v i h - v i a) ∧
    0 ≤ r ∧ -5*U ≤ m ∧ -U ≤ β h ∧ l ≤ β a + C ∧
    β h - β a = ⟪x,v i h - v i a⟫ + f h - f a ∧
    (∀ j, β j ≤ 0) ∧ (∀ j, |f j| ≤ B)

/-- Construct the finite menu from the features before drawing a trajectory. -/
def sampled_trajectories_stmt : Prop :=
  ∀ {E I Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [Fintype Y]
    (v : I → Y → E) (A B C U D : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ U → 0 ≤ D →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℕ → E, ‖x 0‖ ≤ A →
    (∀ t, Anchored v B C U D (x t) (x (t+1))) → ∀ t, ‖x t‖ ≤ R

theorem sampled_trajectories : sampled_trajectories_stmt := by
  intro E I Y instE instI fin fi fy v A B C U D hA hB hC hU hD
  classical
  let menu : Finset E := Finset.univ.image
    (fun p : I × Y × Y => v p.1 p.2.1 - v p.1 p.2.2)
  have mem : ∀ i a b, v i a - v i b ∈ menu :=
    fun i a b => mem_image.mpr ⟨(i,a,b), mem_univ _, rfl⟩
  obtain ⟨R,hr,hpath⟩ := bounded_motion menu A (C+5*U+2*B) D hA (by positivity) hD
  refine ⟨R,hr,?_⟩
  intro x hx step
  apply hpath x
  refine ⟨hx, ?_⟩
  intro t
  obtain ⟨hn,i,a,h,f,β,l,m,r,hd,hrr,hm,hh,hl,hβ,hneg,hf⟩ := step t
  refine ⟨hn, ?_⟩
  obtain ⟨fa,ga⟩ := abs_le.mp (hf a)
  obtain ⟨fh,gh⟩ := abs_le.mp (hf h)
  have single : ∀ u ∈ menu, ∀ b : ℝ, 0 ≤ b →
      x (t+1) - x t = b • u → ⟪x t,u⟫ ≤ C+5*U+2*B →
      ∃ c : E → ℝ, x (t+1) - x t = ∑ w ∈ menu, c w • w ∧
        ∀ w ∈ menu, 0 ≤ c w ∧ (0 < c w → ⟪x t,w⟫ ≤ C+5*U+2*B) := by
    intro u hu b hb hd' hbound
    refine ⟨fun w => if w = u then b else 0, ?_, ?_⟩
    · rw [hd', sum_eq_single_of_mem u hu]
      · simp
      · intro w _ hwu
        simp [hwu]
    · intro w _
      by_cases hw : w = u
      · subst w
        simp only [if_true]
        exact ⟨hb,fun _ => hbound⟩
      · simp [hw]
  rcases le_total m l with hml | hlm
  · exact single _ (mem i h a) (r*(l-m)) (mul_nonneg hrr (sub_nonneg.mpr hml)) hd
      (by linarith [hneg h])
  · refine single _ (mem i a h) (r*(m-l)) (mul_nonneg hrr (sub_nonneg.mpr hlm)) ?_ ?_
    · rw [hd, show m-l = -(l-m) by ring, mul_neg, neg_smul, ← smul_neg, neg_sub]
    · rw [inner_sub_right] at hβ ⊢
      linarith [hneg a]

/-! ## Sampling labels with a random anchor -/

def mean {Y : Type} [Fintype Y] (p f : Y → ℝ) : ℝ := ∑ i, p i * f i

private lemma affine_mean {Y : Type} [Fintype Y] (p f g : Y → ℝ) (b c d : ℝ)
    (hp : ∑ i, p i = 1) :
    mean p (fun i => b * f i + c * g i + d) = b * mean p f + c * mean p g + d := by
  have h : (∑ i, p i * d) = d := by rw [← sum_mul, hp, one_mul]
  unfold mean
  rw [mul_sum, mul_sum]
  conv_rhs => rhs; rw [← h]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private lemma mean_mono {Y : Type} [Fintype Y] (p : Y → ℝ) (f g : Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i, f i ≤ g i) : mean p f ≤ mean p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

def anchor_center_stmt : Prop :=
  ∀ {Y : Type} [Fintype Y] (q u w l : Y → ℝ) (h : Y),
    (∑ i, u i) = 1 → (∑ i, q i) = 1 → (∀ i, u i * w i = q i) →
    mean u (fun b => l h + w b * (l b - l h)) = mean q l

theorem anchor_center : anchor_center_stmt := by
  intro Y inst q u w l h hu hq hw
  unfold mean
  simp_rw [mul_add, ← mul_assoc, hw, mul_sub]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hu, hq]
  ring

/-- Equality against every test vector gives the entire expected logit gradient. -/
def label_unbiased_stmt : Prop :=
  ∀ {Y : Type} [Fintype Y] (q u w l v : Y → ℝ) (h : Y),
    (∑ i, u i) = 1 → (∑ i, q i) = 1 → (∀ i, u i * w i = q i) →
    mean u (fun a => mean u (fun b =>
      w a * (l a - (l h + w b * (l b - l h))) * (v a - v h))) =
    mean q (fun a => (l a - mean q l) * v a)

theorem label_unbiased : label_unbiased_stmt := by
  intro Y inst q u w l v h hu hq hw
  let center := fun b => l h + w b * (l b - l h)
  have hc : mean u center = mean q l := anchor_center q u w l h hu hq hw
  have inner : ∀ a, mean u (fun b => w a * (l a - center b) * (v a - v h)) =
      w a * (l a - mean q l) * (v a - v h) := by
    intro a
    rw [← hc]
    have he := affine_mean u center center (-(w a * (v a - v h))) 0
      (w a * l a * (v a - v h)) hu
    convert he using 1
    · apply congrArg (mean u)
      funext b
      ring
    · ring
  change mean u (fun a => mean u (fun b => w a * (l a - center b) * (v a - v h))) = _
  simp_rw [inner]
  have hz : (∑ a, q a * (l a - mean q l)) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hq, one_mul]
    exact sub_self _
  calc
    _ = mean q (fun a => (l a - mean q l) * v a) -
        (∑ a, q a * (l a - mean q l)) * v h := by
      unfold mean
      rw [sum_mul, ← sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ← mul_assoc, hw]
      ring
    _ = _ := by rw [hz, zero_mul, sub_zero]

/-- A mixture proposal gives a weighted squared residual by summation.
The anchor distribution can be zero away from its acceptance set. -/
def square_transfer_stmt : Prop :=
  ∀ {Y : Type} [Fintype Y] (q t w r : Y → ℝ) (K : ℝ),
    (∀ i, t i * (w i)^2 ≤ K * (q i)^2) →
    mean t (fun i => (w i * r i)^2) ≤ K * ∑ i, (q i * r i)^2

theorem square_transfer : square_transfer_stmt := by
  intro Y inst q t w r K ht
  unfold mean
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  change t i * (w i * r i)^2 ≤ K*(q i*r i)^2
  rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht i) (sq_nonneg _)

def mixture_weights_stmt : Prop :=
  ∀ (k q u w : ℝ), 0 < k → 0 ≤ q → 2*u = q + 1/k → u*w = q →
    0 < u ∧ 0 ≤ w ∧ w ≤ 2 ∧ u*w^2 ≤ (2*k)*q^2 ∧ (1-w)^2 ≤ 1

theorem mixture_weights : mixture_weights_stmt := by
  intro k q u w hk hq hu hw
  have hp : 0 < 1 / k := by positivity
  have hu' : 0 < u := by linarith
  have hw' : 0 ≤ w := nonneg_of_mul_nonneg_right (hw.symm ▸ hq) hu'
  have hw2 : w ≤ 2 := by apply le_of_mul_le_mul_left _ hu'; linarith
  have hku : 1 ≤ 2*k*u := by
    have h := (div_le_iff₀ hk).mp (show 1/k ≤ 2*u by linarith)
    linarith
  refine ⟨hu', hw', hw2, ?_, by nlinarith⟩
  rw [← hw]
  nlinarith [mul_le_mul_of_nonneg_right hku (show 0 ≤ u*w^2 by positivity)]

def accepted_weights_stmt : Prop :=
  ∀ (k q P t : ℝ), 0 < k → 0 ≤ q → 1/2 ≤ P →
    (t = 0 ∨ (1/(2*k) ≤ q ∧ t*P = q)) → t ≤ (4*k)*q^2

theorem accepted_weights : accepted_weights_stmt := by
  intro k q P t hk hq hp ht
  rcases ht with rfl | ⟨hfloor,hweight⟩
  · positivity
  have h : 1 ≤ q * (2*k) := (div_le_iff₀ (by positivity : 0 < 2*k)).mp hfloor
  have ht' : t ≤ 2*q := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < P)
    nlinarith [mul_le_mul_of_nonneg_left hp hq]
  linarith [mul_le_mul_of_nonneg_left h hq]

/-- The centered estimate of the row mean has second moment at most
12 times the label count times the squared row-gradient norm. -/
def center_noise_stmt : Prop :=
  ∀ {Y : Type} [Fintype Y] (u t w r : Y → ℝ) (K : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ t i) →
    (∑ i, u i) = 1 → (∑ i, t i) = 1 → (∀ i, (1-w i)^2 ≤ 1) →
    mean t (fun i => (r i)^2) ≤ 4*K → mean u (fun i => (w i * r i)^2) ≤ 2*K →
    mean t (fun h => mean u (fun b => ((1-w b)*r h + w b*r b)^2)) ≤ 12*K

theorem center_noise : center_noise_stmt := by
  intro Y inst u t w r K hu ht hu1 ht1 hw hr hv
  have hpoint : ∀ h, mean u (fun b => ((1-w b)*r h + w b*r b)^2) ≤
      2*(r h)^2 + 0*(r h)^2 + 4*K := by
    intro h
    let f := fun i => (w i * r i)^2
    refine (mean_mono u _ (fun b => 2*f b + 0*f b + 2*(r h)^2) hu ?_).trans ?_
    · intro b
      dsimp [f]
      linarith [sq_nonneg ((1-w b)*r h - w b*r b),
        mul_le_mul_of_nonneg_right (hw b) (sq_nonneg (r h))]
    · rw [affine_mean u f f 2 0 _ hu1]
      dsimp [f]
      linarith
  refine (mean_mono t _ _ ht hpoint).trans ?_
  rw [affine_mean t (fun i => (r i)^2) (fun i => (r i)^2) 2 0 _ ht1]
  linarith

/-- Tensorizing the second moments needs independence of the estimate and
the first proposal draw. The estimate may depend on the anchor. -/
def label_noise_stmt : Prop :=
  ∀ {Y M : Type} [Fintype Y] [Fintype M] (u w r : Y → ℝ) (t z : M → ℝ) (K : ℝ),
    0 ≤ K → (∀ i, 0 ≤ u i) → (∑ i, u i) = 1 → (∑ i, t i) = 1 →
    mean t z = 0 → mean t (fun j => (z j)^2) ≤ 12*K →
    mean u (fun i => (w i)^2) ≤ 2 → mean u (fun i => (w i * r i)^2) ≤ 2*K →
    2 * mean u (fun i => mean t (fun j => (w i * (r i-z j))^2)) ≤ 52*K

theorem label_noise : label_noise_stmt := by
  intro Y M iy im u w r t z K hk hu hu1 ht1 hz hz2 hw hr
  have he : ∀ i, mean t (fun j => (w i * (r i-z j))^2) ≤
      1*(w i*r i)^2 + 12*K*(w i)^2 + 0 := by
    intro i
    have hp := affine_mean t (fun j => (z j)^2) z ((w i)^2)
      (-2*(w i)^2*r i) ((w i*r i)^2) ht1
    rw [hz] at hp
    have hid : mean t (fun j => (w i * (r i-z j))^2) =
        (w i)^2 * mean t (fun j => (z j)^2) +
        -2*(w i)^2*r i*0 + (w i*r i)^2 := by
      rw [← hp]
      apply congrArg (mean t)
      funext j
      ring
    rw [hid]
    linarith [mul_le_mul_of_nonneg_left hz2 (sq_nonneg (w i))]
  have h := mean_mono u _ _ hu he
  rw [affine_mean u (fun i => (w i*r i)^2) (fun i => (w i)^2) 1 (12*K) 0 hu1] at h
  linarith [mul_le_mul_of_nonneg_left hw hk]

def direction_cap_stmt : Prop :=
  ∀ (U l w a b c : ℝ), 0 ≤ U → |l| ≤ U → |w*b| ≤ 2*U → |w| ≤ 2 →
    |a*c| ≤ 2*U → |a| ≤ 2 →
    |l+w*(b-l)| ≤ 5*U ∧ |a*(c-(l+w*(b-l)))| ≤ 12*U

theorem direction_cap : direction_cap_stmt := by
  intro U l w a b c hU hl hb hw hc ha
  have hwl : |w*l| ≤ 2*U := by
    rw [abs_mul]
    exact mul_le_mul hw hl (abs_nonneg _) (by norm_num)
  have h : |l+w*(b-l)| ≤ 5*U := by
    rw [mul_sub]
    linarith [abs_add_le l (w*b-w*l), abs_sub (w*b) (w*l)]
  refine ⟨h,?_⟩
  have hx : |a*(l+w*(b-l))| ≤ 2*(5*U) := by
    rw [abs_mul]
    exact mul_le_mul ha h (abs_nonneg _) (by norm_num)
  rw [mul_sub]
  linarith [abs_sub (a*c) (a*(l+w*(b-l)))]

/-! ## From smoothness and gradient bounds to a simultaneous guarantee -/

def progress_stmt : Prop :=
  ∀ (gap next grad second L K s μ : ℝ), 0 ≤ s → 0 ≤ L → 0 ≤ grad →
    2*μ*gap ≤ grad → second ≤ K * grad → s*L*K ≤ 1 →
    next ≤ gap - s*grad + L*s^2*second/2 →
    next ≤ gap - s*grad/2 ∧ next ≤ (1-s*μ)*gap

theorem progress : progress_stmt := by
  intro gap next grad second L K s μ hs hL hg hl hu hstep hnext
  have h : next ≤ gap - s*grad/2 := by
    linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ L*s^2 by positivity),
      mul_le_mul_of_nonneg_right hstep (mul_nonneg hs hg)]
  exact ⟨h, by linarith [mul_le_mul_of_nonneg_left hl hs]⟩

def geometric_gap_stmt : Prop :=
  ∀ (g : ℕ → ℝ) (ρ : ℝ), 0 ≤ ρ → (∀ t, g (t+1) ≤ ρ*g t) →
    ∀ n, g n ≤ ρ^n*g 0

theorem geometric_gap : geometric_gap_stmt := by
  intro g ρ hρ h n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hρ)

/-- The first time in a finite tail at which the accuracy guarantee fails.
The path table here begins at the burn-in time. -/
def Crossed {Ω : Type} (g : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (i : Ω) : Prop :=
  ∃ j ≤ n, b ≤ g j i

open scoped Classical in
def first_crossing_stmt : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (g : ℕ → Ω → ℝ) (b : ℝ),
    (∀ i, 0 ≤ p i) → (∀ t i, 0 ≤ g t i) →
    (∀ t, (∑ i, p i * (if Crossed g b t i then 0 else g (t+1) i - g t i)) ≤ 0) →
    ∀ n, b * (∑ i, p i * (if Crossed g b n i then 1 else 0)) ≤ mean p (g 0)

theorem first_crossing : first_crossing_stmt := by
  classical
  intro Ω inst p g b hp hg hsuper n
  let v := fun t i => if Crossed g b t i then b else g t i
  have h : mean p (v n) ≤ mean p (g 0) := by
    induction n with
    | zero =>
      apply mean_mono p _ _ hp
      intro i
      unfold v
      split
      · rename_i hi
        obtain ⟨j,hj,hb⟩ := hi
        rw [Nat.eq_zero_of_le_zero hj] at hb
        exact hb
      · exact le_rfl
    | succ t ih =>
      apply le_trans _ ih
      apply sub_nonpos.mp
      unfold mean
      rw [← sum_sub_distrib]
      refine le_trans (sum_le_sum ?_) (hsuper t)
      intro i _
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      by_cases hhit : Crossed g b t i
      · obtain ⟨j,hj,hb⟩ := hhit
        have h0 : Crossed g b t i := ⟨j,hj,hb⟩
        have h1 : Crossed g b (t+1) i := ⟨j,Nat.le.step hj,hb⟩
        simp [v,h0,h1]
      · by_cases hnew : Crossed g b (t+1) i
        · obtain ⟨j,hj,hb⟩ := hnew
          have heq : j = t+1 := by
            rcases hj.eq_or_lt with hj' | hj'
            · exact hj'
            · exact (hhit ⟨j,Nat.le_of_lt_succ hj',hb⟩).elim
          subst j
          have hn : Crossed g b (t+1) i := ⟨t+1,le_rfl,hb⟩
          simp only [v, if_pos hn, if_neg hhit]
          exact sub_le_sub hb le_rfl
        · simp [v,hhit,hnew]
  refine le_trans ?_ h
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hc : Crossed g b n i
  · simp [v,hc,mul_comm]
  · simpa [v,hc] using mul_nonneg (hp i) (hg n i)

def gain_threshold_stmt : Prop :=
  ∀ (α b I actual e η : ℝ), 0 < α → α ≤ 1 → 0 < b → b ≤ I →
    η < α^2*b^2/2 → e^2 ≤ 2*η → I-e/α ≤ actual →
    η < α*I^2/2 ∧ 0 < actual

theorem gain_threshold : gain_threshold_stmt := by
  intro α b I actual e η ha ha1 hb hI he he2 hl
  have hlt : e < α*b := by
    by_contra! h
    have hsq := (sq_le_sq₀ (mul_pos ha hb).le ((mul_pos ha hb).le.trans h)).mpr h
    linarith
  have hdiv : e/α < b := (div_lt_iff₀ ha).mpr (by linarith)
  refine ⟨?_, by linarith⟩
  have hs := (sq_le_sq₀ hb.le (hb.le.trans hI)).mpr hI
  have hα : α^2 ≤ α := by nlinarith
  linarith [mul_le_mul hα hs (sq_nonneg b) ha.le]

/-! ## Completing a common metric on the displacement span -/

private lemma transpose_exists {V E : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : V →ₗ[ℝ] E) :
    ∃ S : E →ₗ[ℝ] V, ∀ x v, ⟪S x,v⟫ = ⟪x,T v⟫ := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let r := fun x : E => (InnerProductSpace.toDual ℝ V).symm
    ((innerSL ℝ x).comp (LinearMap.toContinuousLinearMap T))
  have hr : ∀ x v, ⟪r x,v⟫ = ⟪x,T v⟫ := by
    intro x v
    unfold r
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have ha : ∀ x y, r (x+y) = r x + r y := by
    intro x y
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left, hr, hr, hr, inner_add_left]
  have hs : ∀ (c : ℝ) x, r (c • x) = c • r x := by
    intro c x
    apply ext_inner_right ℝ
    intro v
    rw [hr, real_inner_smul_left, real_inner_smul_left, hr]
  exact ⟨{ toFun := r, map_add' := ha, map_smul' := hs }, hr⟩

/-- V parametrizes the span. The map T already respects its linear
relations. The extension uses a positive form plus a squared residual. -/
def common_metric_stmt : Prop :=
  ∀ {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ι T : V →ₗ[ℝ] E), (∀ v w, ⟪ι v,T w⟫ = ⟪ι w,T v⟫) →
    (∀ v, v ≠ 0 → 0 < ⟪ι v, T v⟫) →
    ∃ M : E →ₗ[ℝ] E, (∀ v, M (ι v) = T v) ∧
      (∀ x y, ⟪x,M y⟫ = ⟪y,M x⟫) ∧ (∀ x, x ≠ 0 → 0 < ⟪x,M x⟫)

theorem common_metric : common_metric_stmt := by
  intro V E nv iv fv ne ie fe ι T hsym hpos
  obtain ⟨S,hS⟩ := transpose_exists T
  let A := S.comp ι
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra h
    have hp := hpos v h
    rw [← hS] at hp
    change 0 < ⟪A v,v⟫ at hp
    rw [hv, inner_zero_left] at hp
    exact lt_irrefl _ hp
  let F := LinearEquiv.ofBijective A ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let P := F.symm.toLinearMap.comp S
  have hleft : ∀ v, P (ι v) = v := fun v => F.symm_apply_apply v
  have hdual : ∀ x, S (ι (P x)) = S x := fun x => F.apply_symm_apply (S x)
  let R := LinearMap.id (R := ℝ) (M := E) - ι.comp P
  obtain ⟨B,hB⟩ := transpose_exists R
  let M := T.comp P + B.comp R
  have identity : ∀ x y, ⟪x, M y⟫ = ⟪ι (P x),T (P y)⟫ + ⟪R x,R y⟫ := by
    intro x y
    change ⟪x, T (P y) + B (R y)⟫ = _
    rw [inner_add_right, ← hS x, ← hS (ι (P x)), hdual,
        real_inner_comm (B (R y)) x, hB, real_inner_comm (R x) (R y)]
  refine ⟨M,?_,?_,?_⟩
  · intro v
    have hzero : R (ι v) = 0 := by
      change ι v - ι (P (ι v)) = 0
      rw [hleft, sub_self]
    change T (P (ι v)) + B (R (ι v)) = _
    rw [hzero, map_zero, add_zero, hleft]
  · intro x y
    rw [identity, identity y x, hsym (P x) (P y), real_inner_comm (R y) (R x)]
  · intro x hx
    rw [identity, real_inner_self_eq_norm_sq]
    by_cases hz : P x = 0
    · have hR : R x = x := by
        change x - ι (P x) = x
        rw [hz, map_zero, sub_zero]
      rw [hz, map_zero, inner_zero_left, zero_add, hR]
      exact sq_pos_of_pos (norm_pos_iff.mpr hx)
    · exact add_pos_of_pos_of_nonneg (hpos _ hz) (sq_nonneg _)

/-! ## Interpolation under a shared generator -/

/-- Walk weights in the complete graph of pooled nodes. We set a diagonal
edge weight to zero in a strict off-diagonal test. -/
inductive Walk {I : Type} (w : I → I → ℝ) (a : I) : I → ℝ → Prop
  | start : Walk w a a 0
  | step {b : I} {s : ℝ} : Walk w a b s → (c : I) → Walk w a c (s + w b c)

/-- Cycle elimination for the height variables. The proof even allows
infinitely many nodes when an edge returning to the root always exists. -/
def cycle_potential_stmt : Prop :=
  ∀ {I : Type} (w : I → I → ℝ) (a : I),
    (∀ s, Walk w a a s → s ≤ 0) ↔ ∃ f : I → ℝ, ∀ i j, f i + w i j ≤ f j

theorem cycle_potential : cycle_potential_stmt := by
  intro I w a
  constructor
  · intro h
    let scores := fun i => {s : ℝ | Walk w a i s}
    have nonempty : ∀ i, (scores i).Nonempty :=
      fun i => ⟨0 + w a i, Walk.step Walk.start i⟩
    have bound : ∀ i, BddAbove (scores i) := by
      intro i
      refine ⟨-w i a,?_⟩
      intro s hs
      have path : Walk w a i s := hs
      linarith [h _ (path.step a)]
    refine ⟨fun i => sSup (scores i),?_⟩
    intro i j
    apply le_sub_iff_add_le.mp
    apply csSup_le (nonempty i)
    intro s hs
    apply le_sub_iff_add_le.mpr
    exact le_csSup (bound j) (Walk.step hs j)
  · rintro ⟨f,h⟩ s hw
    have aux : ∀ i r, Walk w a i r → f a + r ≤ f i := by
      intro i r path
      induction path with
      | start => simp
      | @step b t _ c ht => linarith [h b c]
    linarith [aux a s hw]

/-- Recenter the finite jet constraints around the reference values.
Every edge of a simple path has a small positive part. -/
def edge_control_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g g₀ d : E) (Fz Fw ε D τ κ : ℝ), 0 ≤ ε → ‖g-g₀‖ ≤ ε → ‖d‖ ≤ D →
    ⟪g₀,d⟫ ≤ Fw-Fz → τ ≤ ε → κ ≤ ε →
    ⟪g,d⟫ + τ*‖d‖^2/2 + κ - (Fw-Fz) ≤ ε*(D + D^2/2 + 1)

theorem edge_control : edge_control_stmt := by
  intro E ne ie g g₀ d Fz Fw ε D τ κ he hgrad hd hs ht hk
  have hg := (real_inner_le_norm (g-g₀) d).trans
    (mul_le_mul hgrad hd (norm_nonneg d) he)
  rw [inner_sub_left] at hg
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hd)).mpr hd
  linarith [mul_le_mul ht hsq (sq_nonneg _) he]

/-- The Hessian-ball jet test is the convex smooth interpolation
inequality for the function shifted by L times squared norm over two. -/
def jet_shift_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hz hw d : E) (a L : ℝ), 0 < L →
    ((a ≥ ⟪hz+hw,d⟫/2 + ‖hw-hz‖^2/(4*L) - L*‖d‖^2/4) ↔
    (a - ⟪hz,d⟫ + L*‖d‖^2/2 ≥ ‖hw-hz+L • d‖^2/(4*L)))

theorem jet_shift : jet_shift_stmt := by
  intro E ne ie hz hw d a L hL
  rw [inner_add_left, norm_add_sq_real, real_inner_smul_right, inner_sub_left,
    norm_smul_of_nonneg hL.le]
  have h : a - (⟪hz,d⟫ + ⟪hw,d⟫)/2 - ‖hw-hz‖^2/(4*L) + L*‖d‖^2/4 =
      a - ⟪hz,d⟫ + L*‖d‖^2/2 -
      (‖hw-hz‖^2 + 2*(L*(⟪hw,d⟫ - ⟪hz,d⟫)) + (L*‖d‖)^2)/(4*L) := by
    field_simp
    ring
  constructor <;> intro h1 <;> linarith

def jet_lipschitz_stmt : Prop :=
  ∀ (a b c d L : ℝ), 0 ≤ c → 0 ≤ d → 0 < L →
    b ≥ a/2 + c^2/(4*L) - L*d^2/4 →
    -b ≥ -a/2 + c^2/(4*L) - L*d^2/4 → c ≤ L*d

theorem jet_lipschitz : jet_lipschitz_stmt := by
  intro a b c d L hc hd hl h1 h2
  have h : c^2/(4*L) ≤ L*d^2/4 := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 4*L)] at h
  apply (sq_le_sq₀ hc (mul_nonneg hl.le hd)).mp
  linarith

/-- Recover a directional derivative from two function comparisons,
including a possible uniform value error on the enclosing neighborhood. -/
def secant_control_stmt : Prop :=
  ∀ (a b c x y z u v s δ ω : ℝ),
    0 < s → |x-a| ≤ δ → |y-b| ≤ δ → |z-c| ≤ δ →
    y-x ≤ s*u → s*u ≤ z-y → s*(v-ω) ≤ b-a → c-b ≤ s*(v+ω) →
    |u-v| ≤ ω + 2*δ/s

theorem secant_control : secant_control_stmt := by
  intro a b c x y z u v s δ ω hs ha hb hc hlow hhigh hlo hhi
  obtain ⟨hxa,hax⟩ := abs_le.mp ha
  obtain ⟨hyb,hby⟩ := abs_le.mp hb
  obtain ⟨hzc,hcz⟩ := abs_le.mp hc
  apply abs_le.mpr
  constructor
  · have h : v-u-ω ≤ 2*δ/s := (le_div_iff₀ hs).mpr (by linarith)
    linarith
  · have h : u-v-ω ≤ 2*δ/s := (le_div_iff₀ hs).mpr (by linarith)
    linarith

def tie_obstruction_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y h z : E), ⟪h-z,y-h⟫ = 0 → ⟪h-z,y-z⟫ ≤ 0 → h = z

theorem tie_obstruction : tie_obstruction_stmt := by
  intro E ne ie y h z ho hle
  rw [show y-z = (y-h)+(h-z) by abel, inner_add_right, ho,
    real_inner_self_eq_norm_sq, zero_add] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (h-z)]))

def tie_separation_stmt : Prop :=
  (∀ L x a b : ℝ, 0 ≤ x → L ≤ 1/3 → (1-L)*x ≤ a → b ≤ (1+L)*x → 0 ≤ a-b/2) ∧
  (∀ ε : ℝ, 0 < ε →
    ε+ε+3*ε+(-1/20-6*ε)+(1/20+ε) = 0 ∧ ε-(3*ε)/2 < 0) ∧
  (∀ x y : ℝ, 3*x = 1/5 → 11*y = 1/5 → x-y = 8/165)

theorem tie_separation : tie_separation_stmt := by
  refine ⟨?_,?_,?_⟩
  · intro L x a b hx hl ha hb
    linarith [mul_le_mul_of_nonneg_right hl hx]
  · intro ε he
    constructor <;> linarith
  · intro x y h1 h2
    linarith

/-- A single worst-case displacement is enough above the threshold. -/
def disk_threshold_stmt : Prop :=
  ∀ (y r a : ℝ), 0 < y → 0 < r → 0 < a →
    ((∃ s : ℝ, 0 ≤ s ∧ s ≤ 2*a ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 2*a →
       0 ≤ (y+s)*t^2+2*(r^2-a*(y+s))*t+r^2*(y-s)) ↔ a ≤ r+r^2/y)

theorem disk_threshold : disk_threshold_stmt := by
  intro y r a hy hr ha
  constructor
  · rintro ⟨s,hs,_,hsuccess⟩
    by_contra! hbad
    have hlt : r < a := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hbad
    have hneg : r^2 < (a-r)*y := (div_lt_iff₀ hy).mp (by linarith)
    have hp := hsuccess r hr.le (by linarith)
    linarith [mul_lt_mul_of_pos_right hneg hr, show 0 ≤ a*s*r by positivity]
  · intro h
    have hb : (a-r)*y ≤ r^2 := (le_div_iff₀ hy).mp (by linarith)
    refine ⟨0,le_rfl,by linarith,?_⟩
    intro t ht _
    linarith [mul_nonneg hy.le (sq_nonneg (t-r)), mul_le_mul_of_nonneg_right hb ht]

/-! ## A directly checkable pair of learned transformation heads -/

/-- Score differences for a Bernoulli row. The arguments a,b are
the likelihood ratios of the two outcomes. -/
def binary (p a b : ℝ) : ℝ := p*Real.log a + (1-p)*Real.log b

private lemma binary_small (x y : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    0 < binary x (49/50) (53/50) + binary x (47/45) (53/55) +
      binary y (49/50) (53/50) := by
  have ha : Real.log (49/50) ≤ Real.log (53/50) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h0 : 0 < Real.log (49/50) + Real.log (53/50) + Real.log (53/55) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  have h1 : 0 < Real.log (49/50) + Real.log (49/50) + Real.log (47/45) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  have hh : 0 < x * (Real.log (49/50) + Real.log (49/50) + Real.log (47/45)) +
      (1-x) * (Real.log (49/50) + Real.log (53/50) + Real.log (53/55)) := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add, sub_zero, one_mul]
      exact h0
    · exact add_pos_of_pos_of_nonneg (mul_pos h h1)
        (mul_nonneg (sub_nonneg.mpr hx1) h0.le)
  unfold binary
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hy1)]

/-- Predict (147/200,47/100,147/200), the average of
(47/100,47/100,1) and (1,47/100,47/100), against (3/4,9/20,3/4).
The inequality holds at all fractional targets for either swap. -/
def mixed_maps_stmt : Prop :=
  ∀ (x y z : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 → (x = y ∨ y = z) →
    0 < binary x (49/50) (53/50) + binary y (47/45) (53/55) +
      binary z (49/50) (53/50)

theorem mixed_maps : mixed_maps_stmt := by
  intro x y z hx hx1 hz hz1 h
  rcases h with h | h
  · rw [← h]
    exact binary_small x z hx hx1 hz1
  · rw [h]
    linarith [binary_small z x hz hz1 hx1]

/-- The best response tied on the first two rows has strictly negative
gain against the half mixture of the two valid target witnesses. -/
def single_map_loss_stmt : Prop :=
  binary (3/4) (5/6) (3/2) + binary (1/2) (25/18) (15/22) < 0

theorem single_map_loss : single_map_loss_stmt := by
  unfold single_map_loss_stmt binary
  have h : Real.log (((5:ℝ)/6)^3 * (3/2) * ((25/18)*(15/22))^2) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  linarith

def bias_threshold_stmt : Prop :=
  ∀ (x y z u v w ε : ℝ),
    ((u=v ∧ w ≤ 1) ∨ (v=w ∧ u ≤ 1)) →
    |x-u| + |y-v| + |z-w| ≤ 3*ε →
    x-y+z ≤ 1+3*ε

theorem bias_threshold : bias_threshold_stmt := by
  intro x y z u v w ε maps err
  rcases maps with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    linarith [le_abs_self (x-u), neg_le_abs (y-v), le_abs_self (z-w)]

def exact_tolerance_stmt : Prop :=
  (∀ ε : ℝ, 3/4-9/20+3/4 ≤ 1+3*ε → 1/60 ≤ ε) ∧
  ((1/2 + 1)/2 : ℝ) = 3/4 ∧ |9/20-1/2|/3 = (1/60 : ℝ)

theorem exact_tolerance : exact_tolerance_stmt := by
  refine ⟨fun ε h => by linarith, ?_⟩
  norm_num

/-! ## Weighted Jensen-Shannon curvature and the gain margin -/

def js_square_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (a r : I → ℝ) (m : ℝ),
    (∀ i, 0 ≤ a i) → (∑ i, a i * r i) = (∑ i, a i)*m →
    let total := ∑ i, a i * (r i)^2
    let loss := total - (∑ i, a i) * m^2
    loss = (∑ i, a i * (r i-m)^2) ∧ 0 ≤ loss ∧ loss ≤ total

theorem js_square : js_square_stmt := by
  intro I inst a r m ha hm total loss
  have he : loss = ∑ i, a i * (r i-m)^2 := by
    calc
      loss = total - (∑ i, a i * r i) * (2*m) + (∑ i, a i)*m^2 := by
        rw [hm]
        dsimp [loss]
        ring
      _ = _ := by
        dsimp [total]
        rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl (fun i _ => by ring)
  refine ⟨he,?_,?_⟩
  · rw [he]
    exact sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))
  · exact sub_le_self _ (mul_nonneg (sum_nonneg (fun i _ => ha i)) (sq_nonneg _))

def margin_square_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x p : E)
    (penalty : ℝ), 0 ≤ penalty → (penalty/(1+penalty))*‖p‖^2 ≤ ‖x-p‖^2 + penalty*‖x‖^2

theorem margin_square : margin_square_stmt := by
  intro E ne ie x p l hl
  have h := sq_nonneg ‖(1+l) • x - p‖
  rw [norm_sub_sq_real, norm_smul_of_nonneg (by positivity), real_inner_smul_left] at h
  rw [norm_sub_sq_real, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+l)]
  linarith

def mirror_progress_stmt : Prop :=
  ∀ (penalty Jq Jv Ju Dvq Duq Duv p q : ℝ),
    Jv ≤ Jq + p + (1+penalty)*Dvq →
    Ju ≥ Jq + q + Duq →
    p-q = (1+penalty)*(Duq-Duv-Dvq) →
    Jv-Ju + (1+penalty)*Duv ≤ penalty*Duq

theorem mirror_progress : mirror_progress_stmt := by
  intro l Jq Jv Ju Dvq Duq Duv p q upper lower step
  linarith

def log_gain_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (d p m q z : I → ℝ) (ρ err : ℝ),
    (∀ i, 0 ≤ d i) → (∑ i, d i) = 1 →
    (∀ i, |q i - ((1-ρ)*p i + ρ*m i - z i)| ≤ err) →
    mean d (fun i => q i - p i) ≥ ρ*mean d (fun i => m i - p i) - mean d z - err

theorem log_gain : log_gain_stmt := by
  intro I inst d p m q z ρ err hd hs h
  have h1 : mean d (fun i => ρ*(m i - p i) + (-1)*z i + (-err)) ≤
      mean d (fun i => q i - p i) := by
    refine mean_mono _ _ _ hd ?_
    intro i
    linarith [(abs_le.mp (h i)).1]
  rw [affine_mean d (fun i => m i - p i) z ρ (-1) (-err) hs] at h1
  linarith

def optimal_gain_stmt : Prop :=
  ∀ (I J N pooled penalty : ℝ), 0 ≤ penalty → I ≤ pooled → J = (1+penalty)*N →
    I = (penalty/(1+penalty))*pooled + N → J ≤ I

theorem optimal_gain : optimal_gain_stmt := by
  intro I J N pooled l hl hi hj eq
  have hpos : 0 < 1+l := by positivity
  rw [div_mul_eq_mul_div] at eq
  have he : (I-N)*(1+l) = l*pooled :=
    (eq_div_iff (ne_of_gt hpos)).mp (by linarith)
  linarith [mul_le_mul_of_nonneg_left hi hl]

end

end Coherence

-- Public statement comparisons and dependency reports.
example : Coherence.tolerance_stmt := Coherence.tolerance
#print axioms Coherence.tolerance
example : Coherence.cone_exclusion_stmt := Coherence.cone_exclusion
#print axioms Coherence.cone_exclusion
example : Coherence.cone_induction_stmt := Coherence.cone_induction
#print axioms Coherence.cone_induction
example : Coherence.bounded_motion_stmt := Coherence.bounded_motion
#print axioms Coherence.bounded_motion
example : Coherence.sampled_trajectories_stmt := Coherence.sampled_trajectories
#print axioms Coherence.sampled_trajectories
example : Coherence.anchor_center_stmt := Coherence.anchor_center
#print axioms Coherence.anchor_center
example : Coherence.label_unbiased_stmt := Coherence.label_unbiased
#print axioms Coherence.label_unbiased
example : Coherence.square_transfer_stmt := Coherence.square_transfer
#print axioms Coherence.square_transfer
example : Coherence.mixture_weights_stmt := Coherence.mixture_weights
#print axioms Coherence.mixture_weights
example : Coherence.accepted_weights_stmt := Coherence.accepted_weights
#print axioms Coherence.accepted_weights
example : Coherence.center_noise_stmt := Coherence.center_noise
#print axioms Coherence.center_noise
example : Coherence.label_noise_stmt := Coherence.label_noise
#print axioms Coherence.label_noise
example : Coherence.direction_cap_stmt := Coherence.direction_cap
#print axioms Coherence.direction_cap
example : Coherence.progress_stmt := Coherence.progress
#print axioms Coherence.progress
example : Coherence.geometric_gap_stmt := Coherence.geometric_gap
#print axioms Coherence.geometric_gap
example : Coherence.first_crossing_stmt := Coherence.first_crossing
#print axioms Coherence.first_crossing
example : Coherence.gain_threshold_stmt := Coherence.gain_threshold
#print axioms Coherence.gain_threshold
example : Coherence.common_metric_stmt := Coherence.common_metric
#print axioms Coherence.common_metric
example : Coherence.cycle_potential_stmt := Coherence.cycle_potential
#print axioms Coherence.cycle_potential
example : Coherence.edge_control_stmt := Coherence.edge_control
#print axioms Coherence.edge_control
example : Coherence.jet_shift_stmt := Coherence.jet_shift
#print axioms Coherence.jet_shift
example : Coherence.jet_lipschitz_stmt := Coherence.jet_lipschitz
#print axioms Coherence.jet_lipschitz
example : Coherence.secant_control_stmt := Coherence.secant_control
#print axioms Coherence.secant_control
example : Coherence.tie_obstruction_stmt := Coherence.tie_obstruction
#print axioms Coherence.tie_obstruction
example : Coherence.tie_separation_stmt := Coherence.tie_separation
#print axioms Coherence.tie_separation
example : Coherence.disk_threshold_stmt := Coherence.disk_threshold
#print axioms Coherence.disk_threshold
example : Coherence.mixed_maps_stmt := Coherence.mixed_maps
#print axioms Coherence.mixed_maps
example : Coherence.single_map_loss_stmt := Coherence.single_map_loss
#print axioms Coherence.single_map_loss
example : Coherence.bias_threshold_stmt := Coherence.bias_threshold
#print axioms Coherence.bias_threshold
example : Coherence.exact_tolerance_stmt := Coherence.exact_tolerance
#print axioms Coherence.exact_tolerance
example : Coherence.js_square_stmt := Coherence.js_square
#print axioms Coherence.js_square
example : Coherence.margin_square_stmt := Coherence.margin_square
#print axioms Coherence.margin_square
example : Coherence.mirror_progress_stmt := Coherence.mirror_progress
#print axioms Coherence.mirror_progress
example : Coherence.log_gain_stmt := Coherence.log_gain
#print axioms Coherence.log_gain
example : Coherence.optimal_gain_stmt := Coherence.optimal_gain
#print axioms Coherence.optimal_gain

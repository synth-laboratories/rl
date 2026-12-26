import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push


/-!
# Memory and stopping in separable linear classification

We work with signed feature vectors, so feasibility always has right side one.
The projection result uses a positive definite bilinear form on a real inner
product space. No eigenbasis or independence assumption is needed.
-/

open Finset Filter Topology
open scoped RealInnerProductSpace

namespace Retention

noncomputable section

section Forms
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def MetricForm (B : E → E → ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧
  (∀ (x y z : E) (t : ℝ), B x (y + t • z) = B x y + t * B x z) ∧
  (∀ x : E, x ≠ 0 → 0 < B x x) ∧ (∀ x, B x 0 = 0)

def metric (d a x y : E) : ℝ :=
  ⟪a,x⟫*⟪a,y⟫/⟪a,d⟫ + ⟪x,y⟫ - ⟪d,x⟫*⟪d,y⟫/⟪d,d⟫

def linear_metric_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ d a : E, 0 < ⟪a,d⟫ →
    MetricForm (metric d a) ∧ ∀ y, metric d a d y = ⟪a,y⟫

theorem linear_metric : linear_metric_stmt := by
  intro E _ _ d a had
  have hd : d ≠ 0 := by
    intro h
    simp [h] at had
  have hdd := real_inner_self_pos.mpr hd
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x y
    unfold metric
    rw [real_inner_comm y x]
    ring
  · intro x y z t
    simp only [metric, inner_add_right, real_inner_smul_right]
    ring
  · intro x hx
    let t := ⟪d,x⟫/⟪d,d⟫
    have eq : metric d a x x = ⟪a,x⟫^2/⟪a,d⟫ + ‖x-t • d‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [metric, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, t]
      rw [real_inner_comm d x]
      field_simp
      ring
    rw [eq]
    by_cases ht : x-t • d = 0
    · have hx' : x = t • d := sub_eq_zero.mp ht
      have hne : t ≠ 0 := fun h => hx (by rw [hx', h, zero_smul])
      have hax : ⟪a,x⟫ ≠ 0 := by rw [hx', real_inner_smul_right]; exact mul_ne_zero hne had.ne'
      exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hax) had) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) had.le)
        (sq_pos_of_pos (norm_pos_iff.mpr ht))
  · intro x
    simp [metric]
  · intro y
    unfold metric
    field_simp
    ring

def Fits (S : Finset E) (x : E) : Prop := ∀ a ∈ S, 1 ≤ ⟪a,x⟫

def Selected (S : Finset E) (w y : E) : Prop :=
  Fits S y ∧ ∃ B : E → E → ℝ, MetricForm B ∧
    ∀ z : E, Fits S z → z ≠ y → B (y-w) (y-w) < B (z-w) (z-w)

def supported_update_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (S : Finset E) (w y : E), Fits S y →
    (∃ a ∈ S, ⟪a,w⟫ < 1 ∧ ⟪a,y⟫ = 1) → Selected S w y

theorem supported_update : supported_update_stmt := by
  intro E _ _
  rintro S w y hy ⟨a,ha,hw,he⟩
  have had : 0 < ⟪a,y-w⟫ := by rw [inner_sub_right,he]; linarith
  obtain ⟨hB,heq⟩ := linear_metric (y-w) a had
  refine ⟨hy,metric (y-w) a,hB,?_⟩
  intro z hz hzy
  have h1 := hB.2.2.1 _ (sub_ne_zero.mpr hzy)
  have h2 : 0 ≤ metric (y-w) a (y-w) (z-y) := by
    rw [heq,inner_sub_right,he]
    exact sub_nonneg.mpr (hz _ ha)
  have hadd (x u v : E) :
      metric (y-w) a x (u+v) = metric (y-w) a x u + metric (y-w) a x v := by
    simpa using hB.2.1 x u v 1
  have hh : z-w = (y-w)+(z-y) := by rw [add_comm,sub_add_sub_cancel]
  rw [hh,hadd,hB.1 ((y-w)+(z-y)) (y-w),hadd,
    hB.1 ((y-w)+(z-y)) (z-y),hadd,hB.1 (z-y) (y-w)]
  linarith

end Forms

open scoped RealInnerProductSpace

/-- A finite task has a single positive step size for returning towards the center
if no tight current constraint was violated. -/
def return_segment_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (S : Finset E) (w y : E), Fits S y →
    (∀ a ∈ S, ⟪a,y⟫ = 1 → 1 ≤ ⟪a,w⟫) →
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      Fits S (w+(1-t) • (y-w))

theorem return_segment : return_segment_stmt := by
  intro E _ _ S w y hy h
  classical
  let r := fun a : E => if ⟪a,y⟫ = 1 then 1 else
    (⟪a,y⟫-1)/(1+|⟪a,y⟫-⟪a,w⟫|)
  have hr (a : E) (ha : a ∈ S) : 0 < r a := by
    have := hy a ha
    dsimp [r]
    split
    · norm_num
    · rename_i hne
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hne))) (by positivity)
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha,hm⟩ := S.exists_min_image r hS
    refine ⟨min 1 (r a), lt_min zero_lt_one (hr a ha), min_le_left _ _, ?_⟩
    intro t ht ht' b hb
    have hb' := hy b hb
    have hb'' := (ht'.trans (min_le_right _ _)).trans (hm b hb)
    rw [inner_add_right, real_inner_smul_right, inner_sub_right]
    by_cases he : ⟪b,y⟫ = 1
    · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (h b hb he))]
    · simp only [r, if_neg he] at hb''
      have hc := (le_div_iff₀ (by positivity : 0 < 1+|⟪b,y⟫-⟪b,w⟫|)).mp hb''
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (⟪b,y⟫-⟪b,w⟫)) ht.le]
  · exact ⟨1, one_pos, le_rfl, fun _ _ _ a ha => (hS ⟨a,ha⟩).elim⟩

def selection_iff_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (S : Finset E) (w y : E), y ≠ w →
    (Selected S w y ↔ Fits S y ∧ ∃ a ∈ S, ⟪a,w⟫ < 1 ∧ ⟪a,y⟫ = 1)

theorem selection_iff : selection_iff_stmt := by
  intro E _ _ S w y hne
  refine ⟨?_, fun h => supported_update S w y h.1 h.2⟩
  rintro ⟨hy,B,hB,opt⟩
  refine ⟨hy,?_⟩
  by_contra hn
  obtain ⟨t,ht,ht',hfit⟩ := return_segment S w y hy fun a ha he =>
    le_of_not_gt fun h => hn ⟨a,ha,h,he⟩
  have hn' : w+(1-t) • (y-w) ≠ y := by
    intro eq
    have h0 : t • (y-w) = 0 := by
      rw [sub_smul,one_smul] at eq
      rw [← add_sub_assoc, add_sub_cancel] at eq
      exact sub_eq_self.mp eq
    exact (smul_ne_zero ht.ne' (sub_ne_zero.mpr hne)) h0
  have hi := opt _ (hfit t ht le_rfl) hn'
  have sc (x z : E) (s : ℝ) : B x (s • z) = s*B x z := by
    simpa [hB.2.2.2] using hB.2.1 x 0 z s
  rw [add_sub_cancel_left,sc,hB.1 ((1-t) • (y-w)) (y-w),sc] at hi
  have hp := hB.2.2.1 _ (sub_ne_zero.mpr hne)
  have hu := mul_le_mul_of_nonneg_right
    (show (1-t)^2 ≤ 1 by nlinarith) hp.le
  nlinarith only [hi,hu]

def full_information_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (P S : Finset E) (w u : E), Fits P w →
    (∀ a ∈ P, 0 ≤ ⟪a,u⟫) → (∀ a ∈ S, 0 < ⟪a,u⟫) →
    ∃ t : ℝ, 0 ≤ t ∧ Fits P (w+t • u) ∧ Selected S w (w+t • u)

theorem full_information : full_information_stmt := by
  intro E _ _ P S w u hp hu hs
  by_cases h : Fits S w
  · refine ⟨0,le_rfl,?_⟩
    rw [zero_smul,add_zero]
    refine ⟨hp,h,fun x y => ⟪x,y⟫,⟨fun _ _ => real_inner_comm _ _,?_,?_,?_⟩,?_⟩
    · intro x y z r
      simp only [inner_add_right,real_inner_smul_right]
    · exact fun _ h' => real_inner_self_pos.mpr h'
    · exact fun x => inner_zero_right x
    · intro z _ hz
      simp only [sub_self,inner_zero_right]
      exact real_inner_self_pos.mpr (sub_ne_zero.mpr hz)
  · unfold Fits at h
    push Not at h
    obtain ⟨b,hb,hbw⟩ := h
    let f := fun a : E => (1-⟪a,w⟫)/⟪a,u⟫
    obtain ⟨a,ha,hm⟩ := S.exists_max_image f ⟨b,hb⟩
    have ht : 0 < f a := lt_of_lt_of_le (div_pos (sub_pos.mpr hbw) (hs _ hb)) (hm b hb)
    have he : f a * ⟪a,u⟫ = 1 - ⟪a,w⟫ := div_mul_cancel₀ _ (hs a ha).ne'
    refine ⟨f a,ht.le,?_,supported_update S _ _ ?_ ?_⟩
    · intro x hx
      rw [inner_add_right, real_inner_smul_right]
      exact le_add_of_le_of_nonneg (hp _ hx) (mul_nonneg ht.le (hu _ hx))
    · intro x hx
      rw [inner_add_right, real_inner_smul_right]
      linarith only [(div_le_iff₀ (hs x hx)).mp (hm x hx)]
    · refine ⟨a,ha,?_,?_⟩
      · linarith only [he, mul_pos ht (hs a ha)]
      · rw [inner_add_right,real_inner_smul_right]
        linarith only [he]

/-- The unit directions of the two KKT contributions cannot be too far apart. -/
def separator_angle_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (v h u : E) (γ : ℝ), ‖u‖ = 1 → ‖v‖ = 1 → ‖h‖ = 1 →
    0 ≤ γ → γ ≤ ⟪u,v⟫ → γ ≤ ⟪u,h⟫ → 2*γ^2-1 ≤ ⟪v,h⟫

theorem separator_angle : separator_angle_stmt := by
  intro E _ _ v h u γ hu hv hh hg hx hy
  have he := norm_inner_le_norm (𝕜 := ℝ) u (v+h)
  rw [Real.norm_eq_abs] at he
  replace he := (le_abs_self _).trans he
  rw [inner_add_right,hu,one_mul] at he
  have hs := norm_add_sq_real v h
  rw [hv,hh] at hs
  have hr : 2*γ ≤ ‖v+h‖ := by linarith
  nlinarith only [hs,pow_le_pow_left₀ (show 0 ≤ 2*γ by positivity) hr 2]

def normalized_turn_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (v h u : E) (γ : ℝ), ‖u‖ = 1 → 0 < ‖v‖ → 0 < ‖h‖ →
    0 < γ → γ*‖v‖ ≤ ⟪u,v⟫ → γ*‖h‖ ≤ ⟪u,h⟫ →
    ⟪v+h,h⟫ = 0 → ‖h‖ / ‖v‖ ≤ 1-2*γ^2

theorem normalized_turn : normalized_turn_stmt := by
  intro E _ _ v h u γ hu hv hh hg hx hy he
  have unit (z : E) (hz : 0 < ‖z‖) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_cancel₀ hz.ne']
  have inner (z : E) (hz : 0 < ‖z‖) (ha : γ*‖z‖ ≤ ⟪u,z⟫) :
      γ ≤ ⟪u,‖z‖⁻¹ • z⟫ := by
    rw [real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ hz]
    exact ha
  have ht := separator_angle _ _ u γ hu (unit v hv) (unit h hh) hg.le
    (inner _ hv hx) (inner _ hh hy)
  rw [inner_add_left,real_inner_self_eq_norm_sq] at he
  rw [real_inner_smul_left,real_inner_smul_right,
    show ⟪v,h⟫ = -(‖h‖^2) by linarith] at ht
  have heq : ‖v‖⁻¹*(‖h‖⁻¹ * -(‖h‖^2)) = -(‖h‖/‖v‖) := by field_simp
  linarith only [heq,ht]

def distance_to_line_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (d a : E) (s c t : ℝ), ‖d‖ = 1 → ‖a‖ = 1 →
    0 ≤ ⟪d,a⟫ → ⟪d,a⟫ ≤ s → s^2+c^2 = 1 → c ≤ ‖d-t • a‖

theorem distance_to_line : distance_to_line_stmt := by
  intro E _ _ d a s c t hd ha hi hs he
  have h := norm_sub_sq_real d (t • a)
  rw [hd,real_inner_smul_right,norm_smul,Real.norm_eq_abs,ha,mul_one,sq_abs] at h
  have h' := pow_le_pow_left₀ hi hs 2
  nlinarith [sq_nonneg (t-⟪d,a⟫),norm_nonneg (d-t • a)]

section Reflection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def reflected (r : ℝ) (k x y : E) : ℝ :=
  (1+r)*⟪x,y⟫ - 2*r*(⟪k,x⟫*⟪k,y⟫/⟪k,k⟫)

def spectrum_bounds_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (k x : E) (r : ℝ), 0 ≤ r →
    (1-r)*‖x‖^2 ≤ reflected r k x x ∧ reflected r k x x ≤ (1+r)*‖x‖^2

theorem spectrum_bounds : spectrum_bounds_stmt := by
  intro E _ _ k x r hr
  have hs : ⟪k,x⟫*⟪k,x⟫/⟪k,k⟫ ≤ ‖x‖^2 := by
    by_cases hk : k = 0
    · simp [hk]
    · rw [div_le_iff₀ (real_inner_self_pos.mpr hk)]
      have hu := norm_inner_le_norm (𝕜 := ℝ) k x
      rw [Real.norm_eq_abs] at hu
      have hb := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs, mul_pow] at hb
      rw [real_inner_self_eq_norm_sq]
      nlinarith only [hb]
  have hp : 0 ≤ ⟪k,x⟫*⟪k,x⟫/⟪k,k⟫ := by
    rw [real_inner_self_eq_norm_sq,← sq]
    positivity
  unfold reflected
  rw [real_inner_self_eq_norm_sq]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hs hr,mul_nonneg hr hp]

def metric_of_reflection_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (e f : E) (r : ℝ), ‖e‖ = 1 → ‖f‖ = 1 → 0 ≤ r → r < 1 →
    MetricForm (reflected r (e-f)) ∧ ∀ y, reflected r (e-f) e y = ⟪e+r • f,y⟫

theorem metric_of_reflection : metric_of_reflection_stmt := by
  intro E _ _ e f r he hf hr hu
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x y
    unfold reflected
    rw [real_inner_comm y x]
    ring
  · intro x y z t
    simp only [reflected, inner_add_right, real_inner_smul_right]
    ring
  · intro x hx
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hu) (sq_pos_of_pos (norm_pos_iff.mpr hx)))
      (spectrum_bounds (e-f) x r hr).1
  · intro x
    simp [reflected]
  · intro y
    rw [inner_add_left,real_inner_smul_left]
    by_cases h : e = f
    · subst f
      simp [reflected]
      ring
    · have hp := real_inner_self_pos.mpr (sub_ne_zero.mpr h)
      have ha : 2*⟪e-f,e⟫ = ⟪e-f,e-f⟫ := by
        simp only [inner_sub_left,inner_sub_right, real_inner_self_eq_norm_sq, he, hf]
        rw [real_inner_comm f e]
        ring
      unfold reflected
      have ha' : 2*r*(⟪e-f,e⟫*⟪e-f,y⟫/⟪e-f,e-f⟫) = r*⟪e-f,y⟫ := by
        field_simp
        linear_combination r * ⟪e-f,y⟫ * ha
      rw [ha',inner_sub_left]
      ring

end Reflection

/- The signs in the lower construction are adversarial. -/
def obstruction_stmt : Prop :=
  ∀ c s w : ℝ, 0 < c → ∃ σ : ℝ, σ^2 = 1 ∧ -c + σ*s*w ≤ -c ∧ -c < 0

theorem obstruction : obstruction_stmt := by
  intro c s w hc
  rcases le_total (s*w) 0 with h|h
  · exact ⟨1, by norm_num, by linarith, by linarith⟩
  · exact ⟨-1, by norm_num, by linarith, by linarith⟩

def precommit_failure_stmt : Prop :=
  ∀ c s p q : ℝ, 0 < c → 0 < p →
    ∃ σ : ℝ, σ^2 = 1 ∧ ∀ t : ℝ, 0 < t → 1 + t*(-c*p + σ*s*q) < 1

theorem precommit_failure : precommit_failure_stmt := by
  intro c s p q hc hp
  obtain ⟨σ,he,hu,_⟩ := obstruction c s q hc
  refine ⟨σ,he,?_⟩
  intro t ht
  have h : -c*p+σ*s*q < 0 := by nlinarith [mul_pos hc hp]
  linarith [mul_neg_of_pos_of_neg ht h]

def condition_bound_stmt : Prop :=
  ∀ γ k : ℝ, 0 < γ → 1 ≤ k →
    (1-2*γ^2 ≤ (k-1)/(k+1) ↔ max 1 ((1-γ^2)/γ^2) ≤ k)

theorem condition_bound : condition_bound_stmt := by
  intro γ k hg hk
  rw [max_le_iff, and_iff_right hk, div_le_iff₀ (by positivity : 0 < γ^2),
    le_div_iff₀ (by linarith : 0 < k+1)]
  constructor <;> intro h <;> linarith

def two_row_witness_stmt : Prop :=
  ∀ γ c s : ℝ, 0 < γ → c = 1-2*γ^2 → c^2+s^2 = 1 →
    let x := (1-c)/(2*γ)
    let y := s/(2*γ)
    x^2+y^2 = 1 ∧ x = γ ∧ -c*x+s*y = γ

theorem two_row_witness : two_row_witness_stmt := by
  intro γ c s hg hc hs
  dsimp
  refine ⟨?_,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    linarith
  · field_simp
    nlinarith

/- A single suffix can request any sign. Distances here are measured in
units of h. All homogeneous forms have been scaled to have right side one. -/
abbrev Triple (E : Type) := E × ℝ × ℝ

section Readout
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def encoded (b : Bool) : ℝ := if b then 1/2 else -1/2

def baseScore (q : E) (w : Triple E) :=
  w.2.1 - 2*⟪q,w.1⟫ + ‖q‖^2*w.2.2

def oldRows (q e : E) (b : Bool) (w : Triple E) : Prop :=
  1 + |⟪e,w.1⟫-(⟪e,q⟫+encoded b)*w.2.2| ≤ baseScore q w - w.2.2

def request (q : E) (w : Triple E) : Prop :=
  1 ≤ 5/4*w.2.2 - baseScore q w

def separating (q e : E) (b : Bool) : Triple E :=
  ((8 : ℝ) • (q + encoded b • e),
    8*(‖q‖^2+2*encoded b*⟪e,q⟫+9/8), 8)

def score_formula_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (p q e : E) (b : Bool),
    baseScore p (separating q e b) = 8*‖q-p‖^2 + 16*encoded b*⟪e,q-p⟫ + 9

theorem score_formula : score_formula_stmt := by
  intro E _ _ p q e b
  simp only [baseScore, separating,real_inner_smul_right,inner_add_right,
    norm_sub_sq_real,inner_sub_right]
  rw [real_inner_comm q p,real_inner_comm e p]
  ring

def separator_witness_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (q e : E) (b : Bool), ‖e‖ = 1 →
    request q (separating q e b) ∧ oldRows q e b (separating q e b)

theorem separator_witness : separator_witness_stmt := by
  intro E _ _ q e b he
  unfold request oldRows
  rw [score_formula,sub_self]
  simp only [norm_zero,inner_zero_right,separating,real_inner_smul_right,
    inner_add_right,real_inner_self_eq_norm_sq,he]
  have h : 8*(⟪e,q⟫+encoded b*1^2) - (⟪e,q⟫+encoded b)*8 = 0 := by ring
  rw [h,abs_zero]
  norm_num

def separated_witness_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (p q e : E) (b c : Bool), ‖e‖ = 1 → 8 ≤ ‖q-p‖ →
    oldRows p e c (separating q e b)

theorem separated_witness : separated_witness_stmt := by
  intro E _ _ p q e b c he hd
  have ha := norm_inner_le_norm (𝕜 := ℝ) e (q-p)
  rw [Real.norm_eq_abs,he,one_mul] at ha
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  rw [inner_sub_right] at hl hr
  unfold oldRows
  rw [score_formula]
  simp only [separating, real_inner_smul_right, inner_add_right, inner_sub_right,
    real_inner_self_eq_norm_sq, he]
  rw [← le_sub_iff_add_le',abs_le]
  have hsq : 8*‖q-p‖ ≤ ‖q-p‖^2 := by nlinarith
  cases b <;> cases c <;> norm_num [encoded] <;> constructor <;>
    linarith only [hl,hr,hd,hsq]

def read_bit_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (q e : E) (b : Bool) (w : Triple E), oldRows q e b w → request q w →
    0 < w.2.2 ∧ (b = true ↔ ⟪e,q⟫*w.2.2 < ⟪e,w.1⟫)

theorem read_bit : read_bit_stmt := by
  intro E _ _ q e b w h hq
  unfold oldRows at h
  unfold request at hq
  have hh : |⟪e,w.1⟫-(⟪e,q⟫+encoded b)*w.2.2| ≤ w.2.2/4-2 := by linarith
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  have hp : 0 < w.2.2 := by linarith
  refine ⟨hp,?_⟩
  cases b <;> norm_num [encoded] at hl hr ⊢ <;> linarith

end Readout

/-- Success on all strictly feasible requests forces distinct states. -/
def all_queries_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (n : ℕ) (q : Fin n → E) (e : E), ‖e‖ = 1 →
    (∀ i j, i ≠ j → 8 ≤ ‖q j-q i‖) →
    ∀ (b : Fin n → Bool) (j : Fin n), ∃ w : Triple E,
      (∀ i, oldRows (q i) e (b i) w) ∧ request (q j) w

theorem all_queries : all_queries_stmt := by
  intro E _ _ n q e he sep b j
  obtain ⟨hr,ho⟩ := separator_witness (q j) e (b j) he
  refine ⟨separating (q j) e (b j),?_,hr⟩
  intro i
  by_cases h : i = j
  · subst i
    exact ho
  · exact separated_witness _ _ _ _ _ he (sep i j h)

def code_lower_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (M : Type) [Fintype M] (n : ℕ) (q : Fin n → E) (e : E),
    ‖e‖ = 1 → (∀ i j, i ≠ j → 8 ≤ ‖q j-q i‖) →
    ∀ (enc : (Fin n → Bool) → M) (dec : M → Fin n → Triple E),
    (∀ (b : Fin n → Bool) (j : Fin n),
      (∃ w, (∀ i, oldRows (q i) e (b i) w) ∧ request (q j) w) →
      let y := dec (enc b) j
      (∀ i, oldRows (q i) e (b i) y) ∧ request (q j) y) →
    2^n ≤ Fintype.card M

theorem code_lower : code_lower_stmt := by
  intro E _ _ M _ n q e he sep enc dec ok
  have hi : Function.Injective enc := by
    intro a b eq
    funext j
    have ha := ok a j (all_queries n q e he sep a j)
    have hb := ok b j (all_queries n q e he sep b j)
    have ea := (read_bit _ _ _ _ (ha.1 j) ha.2).2
    have eb := (read_bit _ _ _ _ (hb.1 j) hb.2).2
    rw [eq] at ea
    exact Bool.eq_iff_iff.mpr (ea.trans eb.symm)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc hi

/- A finite-sum proof of the random-access lower bound. Compare the
distribution assigning probability 2/3 to each decoded bit, independently.
The seed can include all random choices made in either task. -/
abbrev Word (n : ℕ) := Fin n → Bool

def logScore (b c : Bool) : ℝ :=
  if b = c then Real.log (2/3) else Real.log (1/3)

def good (b c : Bool) : ℝ := if b = c then 1 else 0

def mark : ℝ := (2/3)*Real.log (2/3)+(1/3)*Real.log (1/3)

def law {n : ℕ} (c b : Word n) :=
  Real.exp (∑ i, logScore (b i) (c i))

def whole_law_stmt : Prop :=
  ∀ (n : ℕ) (c : Word n), (∑ b, law c b) = 1

theorem whole_law : whole_law_stmt := by
  intro n c
  have h (i : Fin n) : (∑ b : Bool, Real.exp (logScore b (c i))) = 1 := by
    rw [Fintype.sum_bool]
    cases c i <;> norm_num [logScore,Real.exp_log]
  simp only [law, Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i b => Real.exp (logScore b (c i)))]
  simp only [h,prod_const_one]

def billed_mass_stmt : Prop :=
  ∀ (n : ℕ) (M : Type) [Fintype M] (enc : Word n → M) (dec : M → Word n),
    (∑ b, law (dec (enc b)) b) ≤ Fintype.card M

theorem billed_mass : billed_mass_stmt := by
  intro n M _ enc dec
  calc
    _ ≤ ∑ b : Word n, ∑ m : M, law (dec m) b := by
      refine sum_le_sum fun b _ => single_le_sum (f := fun m => law (dec m) b) ?_ (mem_univ (enc b))
      exact fun _ _ => (Real.exp_pos _).le
    _ = _ := by
      rw [sum_comm]
      simp only [fun m => whole_law n (dec m),sum_const,card_univ,nsmul_eq_mul,mul_one]

def bit_budget_stmt : Prop :=
  ∀ (R : Type) [Fintype R] (p : R → ℝ) (c : R → Bool) (b : Bool),
    (∑ r, p r) = 1 → 2/3 ≤ (∑ r, p r * good b (c r)) →
    mark ≤ ∑ r, p r * logScore b (c r)

theorem bit_budget : bit_budget_stmt := by
  intro R _ p c b hp h
  let u := Real.log (2/3)
  let v := Real.log (1/3)
  have hl : 0 ≤ u-v := sub_nonneg.mpr
    (Real.log_le_log (by norm_num) (by norm_num))
  have he r : p r * logScore b (c r) = p r * v + p r * good b (c r) * (u-v) := by
    unfold logScore good
    split <;> dsimp [u,v] <;> ring
  simp only [he,sum_add_distrib,← sum_mul,hp]
  change (2/3)*u+(1/3)*v ≤ _
  linarith only [mul_le_mul_of_nonneg_right h hl]

def tangent_exponential_stmt : Prop :=
  ∀ (R : Type) [Fintype R] (p z : R → ℝ) (a : ℝ),
    (∀ r, 0 ≤ p r) → (∑ r, p r) = 1 → a ≤ (∑ r, p r*z r) →
    Real.exp a ≤ ∑ r, p r * Real.exp (z r)

theorem tangent_exponential : tangent_exponential_stmt := by
  intro R _ p z a hp ho ha
  calc
    _ ≤ (∑ r, p r * (z r-a+1))*Real.exp a := by
      simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,ho]
      nlinarith only [mul_le_mul_of_nonneg_right ha (Real.exp_pos a).le]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun r _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hp r)
      have hu := Real.add_one_le_exp (z r-a)
      rwa [Real.exp_sub,le_div_iff₀ (Real.exp_pos a)] at hu

def random_access_stmt : Prop :=
  ∀ (R M : Type) [Fintype R] [Fintype M] (n : ℕ)
    (p : R → ℝ) (enc : R → Word n → M) (dec : R → M → Word n),
    (∀ r, 0 ≤ p r) → (∑ r, p r) = 1 →
    (∀ b i, 2/3 ≤ ∑ r, p r * good (b i) (dec r (enc r b) i)) →
    (2 * Real.exp mark)^n ≤ (Fintype.card M : ℝ)

theorem random_access : random_access_stmt := by
  intro R M _ _ n p enc dec hp ho h
  have hb (b : Word n) : Real.exp (n*mark) ≤ ∑ r, p r * law (dec r (enc r b)) b := by
    apply tangent_exponential R p
      (fun r => ∑ i, logScore (b i) (dec r (enc r b) i)) (n*mark) hp ho
    simp only [mul_sum]
    rw [sum_comm]
    have hu := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
      bit_budget R p (fun r => dec r (enc r b) i) (b i) ho (h b i))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hu
  calc
    _ = ∑ _b : Word n, Real.exp (n*mark) := by
      simp [Word,Real.exp_nat_mul,mul_pow]
    _ ≤ ∑ b : Word n, ∑ r, p r * law (dec r (enc r b)) b := sum_le_sum fun b _ => hb b
    _ ≤ ∑ r, p r * (Fintype.card M : ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun r _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (billed_mass n M (enc r) (dec r)) (hp r)
    _ = _ := by rw [← sum_mul,ho,one_mul]

def exponential_base_stmt : Prop :=
  (2*Real.exp mark)^3 = 32/27 ∧ 1 < 2*Real.exp mark

theorem exponential_base : exponential_base_stmt := by
  have he : (2*Real.exp mark)^3 = 32/27 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have heq : (↑(3 : ℕ) : ℝ)*mark = Real.log (2/3) + Real.log (2/3) + Real.log (1/3) := by
      norm_num [mark]
      ring
    rw [heq,Real.exp_add,Real.exp_add]
    norm_num [Real.exp_log]
  refine ⟨he,?_⟩
  by_contra! hu
  have := pow_le_pow_left₀ (by positivity) hu 3
  linarith

/-- The solver may be randomized, may use the same random tape on the
two tasks, and need only be right with probability 2/3 per legal sequence. -/
def classification_memory_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (R M : Type) [Fintype R] [Fintype M] (n : ℕ)
    (q : Fin n → E) (e : E) (p : R → ℝ) (enc : R → Word n → M)
    (reply : R → M → Fin n → Triple E) (ok : R → Word n → Fin n → ℝ),
    ‖e‖ = 1 → (∀ i j, i ≠ j → 8 ≤ ‖q j-q i‖) →
    (∀ r, 0 ≤ p r) → (∑ r, p r) = 1 →
    (∀ r b j, ok r b j ≤ 1) →
    (∀ r b j, 0 < ok r b j →
      let w := reply r (enc r b) j
      (∀ i, oldRows (q i) e (b i) w) ∧ request (q j) w) →
    (∀ (b : Word n) j, (∃ w, (∀ i, oldRows (q i) e (b i) w) ∧ request (q j) w) →
      2/3 ≤ ∑ r, p r * ok r b j) →
    (2*Real.exp mark)^n ≤ (Fintype.card M : ℝ)

theorem classification_memory : classification_memory_stmt := by
  intro E _ _ R M _ _ n q e p enc reply ok he sep hp ho h1 hs hh
  let dec : R → M → Word n := fun r m j =>
    decide (⟪e,q j⟫*(reply r m j).2.2 < ⟪e,(reply r m j).1⟫)
  apply random_access R M n p enc dec hp ho
  intro b j
  refine le_trans (hh b j (all_queries n q e he sep b j)) (sum_le_sum fun r _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (hp r)
  by_cases h : 0 < ok r b j
  · have hr := hs r b j h
    have hd : b j = dec r (enc r b) j := by
      apply Bool.eq_iff_iff.mpr
      simp only [dec,decide_eq_true_eq]
      exact (read_bit _ _ _ _ (hr.1 j) hr.2).2
    rw [good,if_pos hd]
    exact h1 r b j
  · unfold good
    split <;> linarith

def spaced_line_stmt : Prop :=
  ∀ (n : ℕ) (i j : Fin n), i ≠ j → 8 ≤ ‖(8:ℝ)*j.val - 8*i.val‖

theorem spaced_line : spaced_line_stmt := by
  intro n i j h
  rw [Real.norm_eq_abs,le_abs]
  rcases lt_or_gt_of_ne h with hl|hl
  · have hu : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hl)
    left
    linarith
  · have hu : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from hl)
    right
    linarith

/-- A query point passing a rounded empty-ball test at a grid site
cannot extend the support function by more than a quadratic error. -/
def support_test_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x y u e z : E) (t b δ r : ℝ), 2 ≤ t → z = y + t • u + e →
    ‖z-x‖^2 ≤ b + δ^2 → b ≤ ‖z-y‖^2 → ‖e‖^2 ≤ r*δ^2 →
    ⟪u,y⟫ ≤ ⟪u,x⟫ + (r+1)*δ^2/4

theorem support_test : support_test_stmt := by
  intro E _ _ x y u e z t b δ r ht hz hx hy he
  have ident : ‖z-x‖^2 - ‖z-y‖^2 =
      2*t*(⟪u,y⟫-⟪u,x⟫) + ‖y-x+e‖^2 - ‖e‖^2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_add_sq_real,norm_sub_sq_real]
    subst z
    simp only [inner_add_left,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm e y, real_inner_comm e x]
    ring
  have hb := sq_nonneg ‖y-x+e‖
  by_cases h : ⟪u,x⟫ ≤ ⟪u,y⟫
  · nlinarith only [ident,hx,hy,he,hb,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]
  · nlinarith only [he,not_le.mp h,sq_nonneg ‖e‖,sq_nonneg δ]

/-- Existence of a robust direction from the support estimate.  The
free-coordinate normal may have norm below one. -/
def sketch_promise_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x y v d : E) (c c' g η : ℝ), 0 < g → 0 ≤ η → η ≤ g/32 →
    ‖v‖ ≤ 1 → g ≤ c + ⟪v,x⟫ →
    ⟪v,x⟫ - ⟪v,y⟫ ≤ η*‖v‖ →
    |c + ⟪v,y⟫ - (c' + ⟪d,y⟫)| ≤ g/8 → g/2 ≤ c' + ⟪d,y⟫

theorem sketch_promise : sketch_promise_stmt := by
  intro E _ _ x y v d c c' g η hg hn hu hv hx hy hr
  linarith [(abs_le.mp hr).2,mul_le_mul_of_nonneg_left hv hn]

def neighboring_rounds_stmt : Prop :=
  ∀ x c u v : ℝ, |x| ≤ 4*c → 0 ≤ c →
    u ≤ x^2+v → x^2+v < u+1 →
    (x+1)^2+v-u ≤ 8*c+2 ∧ (x-1)^2+v-u ≤ 8*c+2

theorem neighboring_rounds : neighboring_rounds_stmt := by
  intro x c u v h _ _ hu
  obtain ⟨hl,hr⟩ := abs_le.mp h
  constructor <;> nlinarith

/-- Use the middle site's minimizer for both neighbors. -/
def second_difference_stmt : Prop :=
  ∀ x v l m r : ℝ, l ≤ (x-1)^2+v → x^2+v < m+1 → r ≤ (x+1)^2+v →
    r-2*m+l < 4

theorem second_difference : second_difference_stmt := by
  intro x v l m r hl hm hr
  nlinarith

def line_storage_stmt : Prop :=
  ∀ (d : ℕ → ℝ) (n : ℕ) (B : ℝ), |d 0| ≤ B → |d n| ≤ B →
    (∀ i < n, d (i+1)-d i ≤ 4) →
    (∑ i ∈ range n, (|d (i+1)-d i|+2)) ≤ 10*n+2*B

theorem line_storage : line_storage_stmt := by
  intro d n B h0 hn hup
  calc
    _ ≤ ∑ i ∈ range n, (10-(d (i+1)-d i)) := by
      refine sum_le_sum fun i hi => ?_
      have hu := hup i (mem_range.mp hi)
      rcases le_total (d (i+1)-d i) 0 with h|h
      · rw [abs_of_nonpos h]; linarith
      · rw [abs_of_nonneg h]; linarith
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_range_sub,sum_const,card_range,nsmul_eq_mul]
      linarith [(abs_le.mp h0).2,(abs_le.mp hn).1]

/-- First value, first difference and successive curvatures determine the line. -/
def line_recover_stmt : Prop :=
  ∀ (b c : ℕ → ℝ) (n : ℕ), b 0 = c 0 → b 1-b 0 = c 1-c 0 →
    (∀ i < n, b (i+2)-2*b (i+1)+b i = c (i+2)-2*c (i+1)+c i) →
    b n = c n ∧ b (n+1) = c (n+1)

theorem line_recover : line_recover_stmt := by
  intro b c n h0 h1 h
  induction n with
  | zero => exact ⟨h0,by norm_num; linarith⟩
  | succ n ih =>
    obtain ⟨hl,hm⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    exact ⟨hm,by linarith [h n n.lt_succ_self]⟩

def old_margin_after_round_stmt : Prop :=
  ∀ q y ξ ζ H t : ℝ, 0 < ξ → 1 ≤ H → 0 ≤ ζ → 16*H*ζ ≤ ξ →
    ξ/(2*H) ≤ t → t ≤ 1 → 1-ζ ≤ q → 2 ≤ y → 1 < (1-t)*q + t*y

theorem old_margin_after_round : old_margin_after_round_stmt := by
  intro q y ξ ζ H t hx hh hz hu ht ht' hq hy
  have hH : 0 < H := by linarith
  have hp := (div_le_iff₀ (by positivity : 0 < 2*H)).mp ht
  have hr : ζ < t := by
    apply lt_of_mul_lt_mul_left _ hH.le
    nlinarith [mul_nonneg hH.le hz]
  have h0 : 0 ≤ t := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hy h0,hr,mul_nonneg hz h0]

def segment_floor_stmt : Prop :=
  ∀ q y ξ H t : ℝ, 0 < ξ → ξ ≤ 1 → 1 ≤ H → q ≤ 1-ξ/2 → y ≤ H →
    0 ≤ t → t ≤ 1 → 1 ≤ (1-t)*q + t*y → ξ/(2*H) ≤ t

theorem segment_floor : segment_floor_stmt := by
  intro q y ξ H t hx hx' hh hq hy ht ht' he
  rw [div_le_iff₀ (by linarith : 0 < 2*H)]
  nlinarith only [he, ht, mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hy ht,mul_le_mul_of_nonneg_left hx' ht]

def preserve_ray_stmt : Prop :=
  ∀ m t a : ℝ, 0 < m → m < 1 → 0 < t → 1 ≤ a*t →
    1 < a*(t/m) ∧ (m/t)*(t/m) = 1 ∧ t/m = 1/(m/t)

theorem preserve_ray : preserve_ray_stmt := by
  intro m t a hm hm' ht h
  refine ⟨?_,?_,?_⟩
  · rw [← mul_div_assoc,lt_div_iff₀ hm]; linarith
  · field_simp
  · field_simp

/- Transform the original logistic sum exactly, without any assumption
that all current margins are positive. Work with nonempty index subsets,
so repeated features retain their multiplicities. -/
def parts (s : Finset ℕ) := s.powerset.erase ∅

def logistic_transform_stmt : Prop :=
  ∀ (s : Finset ℕ) (z : ℕ → ℝ),
    Real.exp (∑ i ∈ s, Real.log (1+Real.exp (z i))) - 1 =
      ∑ t ∈ parts s, Real.exp (∑ i ∈ t, z i)

theorem logistic_transform : logistic_transform_stmt := by
  intro s z
  rw [Real.exp_sum]
  have h (i : ℕ) : Real.exp (Real.log (1+Real.exp (z i))) = 1+Real.exp (z i) :=
    Real.exp_log (by positivity)
  simp only [h, Real.exp_sum]
  rw [prod_one_add]
  have he : (∅ : Finset ℕ) ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  have hx := sum_erase_add _ (fun t : Finset ℕ => ∏ i ∈ t, Real.exp (z i)) he
  simp only [prod_empty] at hx
  unfold parts
  linarith only [hx]

def positive_level_stmt : Prop :=
  ∀ ε : ℝ, 0 < ε →
    0 ≤ Real.log ((Real.exp ε-1)/ε) ∧ Real.log ((Real.exp ε-1)/ε) ≤ ε

theorem positive_level : positive_level_stmt := by
  intro ε he
  have h1 := Real.add_one_le_exp ε
  have h2 := Real.add_one_le_exp (-ε)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h2
  constructor
  · exact Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  · have hu : (Real.exp ε-1)/ε ≤ Real.exp ε := (div_le_iff₀ he).mpr (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (div_pos (by linarith) he) hu

def capacity_stmt : Prop :=
  ∀ (s : Finset ℕ) (n : ℝ), 1 ≤ n → (s.card : ℝ) ≤ n →
    (∑ t ∈ parts s, Real.exp (-1-t.card*Real.log n)) ≤ 1

theorem capacity : capacity_stmt := by
  intro s n hn hc
  have hn' : 0 < n := by linarith
  have h (t : Finset ℕ) :
      Real.exp (-1-t.card*Real.log n) =
        Real.exp (-1) * ∏ _i ∈ t, (1/n) := by
    rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log hn',prod_const,one_div,inv_pow,
      div_eq_mul_inv]
  simp only [h,← mul_sum]
  calc
    _ ≤ Real.exp (-1) * ∑ t ∈ s.powerset, ∏ _i ∈ t, (1/n) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    _ = Real.exp (-1) * (1+1/n)^s.card := by
      rw [← prod_one_add (f := fun _ => (1/n)), prod_const]
    _ ≤ Real.exp (-1) * Real.exp 1 := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      calc
        _ ≤ Real.exp (1/n)^s.card := by
          apply pow_le_pow_left₀ (by positivity)
          linarith only [Real.add_one_le_exp (1/n)]
        _ ≤ _ := by
          rw [← Real.exp_nat_mul,Real.exp_le_exp, ← mul_div_assoc]
          exact (div_le_iff₀ hn').mpr (by simpa using hc)
    _ = 1 := by rw [← Real.exp_add]; norm_num

/-- An entropy budget that charges mean cardinality, with no 2^n factor. -/
def coding_entropy_stmt : Prop :=
  ∀ (ι : Type) (s : Finset ι) (p c : ι → ℝ),
    (∀ i ∈ s, 0 < p i) → (∑ i ∈ s, p i) = 1 →
    (∑ i ∈ s, Real.exp (-c i)) ≤ 1 →
    -(∑ i ∈ s, p i * Real.log (p i)) ≤ ∑ i ∈ s, p i * c i

theorem coding_entropy : coding_entropy_stmt := by
  intro ι s p c hp ho hc
  have each i (hi : i ∈ s) :
      -(p i * Real.log (p i)) - p i*c i ≤ Real.exp (-c i) - p i := by
    have he := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-c i)) (hp i hi))
    rw [Real.log_div (Real.exp_pos _).ne' (hp i hi).ne',Real.log_exp] at he
    have ht := mul_le_mul_of_nonneg_left he (hp i hi).le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (hp i hi).ne'] at ht
    linarith
  have hs := sum_le_sum each
  simp only [sum_sub_distrib,sum_neg_distrib,ho] at hs
  linarith

def subset_entropy_stmt : Prop :=
  ∀ (s : Finset ℕ) (n : ℝ) (p : Finset ℕ → ℝ),
    1 ≤ n → (s.card : ℝ) ≤ n → (∀ t ∈ parts s, 0 < p t) →
    (∑ t ∈ parts s, p t) = 1 →
    -(∑ t ∈ parts s, p t * Real.log (p t)) ≤
      (∑ t ∈ parts s, p t * t.card) * (1+Real.log n)

theorem subset_entropy : subset_entropy_stmt := by
  intro s n p hn hc hp ho
  have hcap : (∑ t ∈ parts s, Real.exp (-(1+t.card*Real.log n))) ≤ 1 := by
    simp only [neg_add,← sub_eq_add_neg]
    exact capacity s n hn hc
  have he := coding_entropy _ (parts s) p (fun t => 1+t.card*Real.log n) hp ho hcap
  have hh : 1 ≤ (∑ t ∈ parts s, p t * t.card) := by
    calc
      1 = ∑ t ∈ parts s, p t := ho.symm
      _ ≤ _ := by
        refine sum_le_sum fun t ht => ?_
        have ht' : t.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1
        have h1 : (1 : ℝ) ≤ t.card := by exact_mod_cast card_pos.mpr ht'
        exact le_mul_of_one_le_right (hp t ht).le h1
  simp only [mul_add,mul_one,← mul_assoc,sum_add_distrib,← sum_mul,ho] at he
  linarith

/- Differentiation and comparison of paths. Polarization gives the scalar
product rule without a finite-dimensional coordinate convention. -/

def inner_limit_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (l : Filter ℝ) (f g : ℝ → E) (a b : E),
    Tendsto f l (𝓝 a) → Tendsto g l (𝓝 b) →
    Tendsto (fun t => ⟪f t,g t⟫) l (𝓝 ⟪a,b⟫)

theorem inner_limit : inner_limit_stmt := by
  intro E _ _ l f g a b hf hg
  have identity (x y : E) :
      ⟪x,y⟫ = (‖x+y‖^2-‖x‖^2-‖y‖^2)/2 := by rw [norm_add_sq_real]; ring
  simp only [identity]
  exact ((((hf.add hg).norm.pow 2).sub (hf.norm.pow 2)).sub (hg.norm.pow 2)).div_const 2

def product_derivative_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (f g : ℝ → E) (a b : E) (t : ℝ),
    HasDerivAt f a t → HasDerivAt g b t →
    HasDerivAt (fun s => ⟪f s,g s⟫) (⟪a,g t⟫+⟪f t,b⟫) t

theorem product_derivative : product_derivative_stmt := by
  intro E _ _ f g a b t hf hg
  have ht : Tendsto (fun h : ℝ => t+h) (𝓝[≠] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add
      (tendsto_nhdsWithin_of_tendsto_nhds (Filter.tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0)))
  have hg' := hg.continuousAt.tendsto.comp ht
  have h := (inner_limit _ _ _ _ _ (hasDerivAt_iff_tendsto_slope_zero.mp hf) hg').add
    (inner_limit _ _ _ (f t) _ tendsto_const_nhds (hasDerivAt_iff_tendsto_slope_zero.mp hg))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply h.congr'
  filter_upwards with s
  simp only [Function.comp_apply,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
    inner_sub_right,smul_eq_mul]
  ring

def norm_derivative_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (f : ℝ → E) (a : E) (t : ℝ), HasDerivAt f a t →
    HasDerivAt (fun s => ‖f s‖^2) (2*⟪a,f t⟫) t

theorem norm_derivative : norm_derivative_stmt := by
  intro E _ _ f a t hf
  have hd := product_derivative f f a a t hf hf
  simp only [real_inner_self_eq_norm_sq,real_inner_comm a (f t),← two_mul] at hd
  exact hd

def mean_lower_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (p : ℕ → ℝ) (x : E) (m : ℝ),
    (∀ i ∈ s, 0 ≤ p i) → (∑ i ∈ s, p i) = 1 →
    (∀ i ∈ s, m ≤ ⟪a i,x⟫) →
    m ≤ ⟪∑ i ∈ s, p i • a i,x⟫

theorem mean_lower : mean_lower_stmt := by
  intro E _ _ s a p x m hp h hs
  simp only [sum_inner,real_inner_smul_left]
  calc
    _ = ∑ i ∈ s, p i*m := by rw [← sum_mul,h,one_mul]
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (hp i hi)

def entropy_drift_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (p k : ℕ → ℝ) (u x : E) (F R γ α : ℝ),
    (∀ i ∈ s, 0 < p i) → (∑ i ∈ s, p i) = 1 →
    (∀ i ∈ s, Real.log (p i) = R*(-⟪a i,x⟫-F)) →
    (∀ i ∈ s, γ*k i ≤ ⟪a i,u⟫) → 0 < γ → 0 ≤ α →
    -(∑ i ∈ s, p i * Real.log (p i)) ≤ (∑ i ∈ s, p i*k i)*α →
    γ*R*(F+⟪∑ i ∈ s, p i • a i,x⟫) ≤ α*⟪∑ i ∈ s, p i • a i,u⟫

theorem entropy_drift : entropy_drift_stmt := by
  intro E _ _ s a p k u x F R γ α hp ho hc hu hg hα he
  have sumScore : -(∑ i ∈ s, p i * Real.log (p i)) =
      R*(F+∑ i ∈ s, p i * ⟪a i,x⟫) := by
    have ht : (∑ i ∈ s, p i * Real.log (p i)) =
        ∑ i ∈ s, ((-R*F)*p i - R*(p i*⟪a i,x⟫)) := by
      exact sum_congr rfl fun i hi => by rw [hc i hi]; ring
    rw [ht,sum_sub_distrib,← mul_sum,← mul_sum,ho]
    ring
  have hsep : γ*(∑ i ∈ s, p i*k i) ≤ ∑ i ∈ s, p i*⟪a i,u⟫ := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu i hi) (hp i hi).le
  rw [sumScore] at he
  simp only [sum_inner,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left he hg.le,mul_le_mul_of_nonneg_left hsep hα]

def soft_radial_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (p : ℕ → ℝ) (x q : E) (F R : ℝ),
    (∀ i ∈ s, 0 < p i) → (∑ i ∈ s, p i) = 1 →
    (∀ i ∈ s, Real.log (p i) = R*(-⟪a i,x⟫-F)) → 0 < R →
    (∑ i ∈ s, Real.exp (R*(-⟪a i,q⟫-F))) ≤ 1 →
    ⟪∑ i ∈ s, p i • a i,x-q⟫ ≤ 0

theorem soft_radial : soft_radial_stmt := by
  intro E _ _ s a p x q F R hp ho h hr hq
  have hc : (∑ i ∈ s, Real.exp (-(R*(⟪a i,q⟫+F)))) ≤ 1 := by
    simpa only [← mul_neg,neg_add,← sub_eq_add_neg] using hq
  have hi := coding_entropy _ s p (fun i => R*(⟪a i,q⟫+F)) hp ho hc
  simp only [sum_inner,real_inner_smul_left,inner_sub_right]
  have he : R*(∑ i ∈ s, p i*(⟪a i,x⟫-⟪a i,q⟫)) =
      -(∑ i ∈ s, p i * Real.log (p i)) - ∑ i ∈ s, p i*(R*(⟪a i,q⟫+F)) := by
    rw [mul_sum,← sum_neg_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [h i hi]; ring
  exact (by simpa only [mul_sub,sum_sub_distrib] using
    nonpos_of_mul_nonpos_right (he.trans_le (sub_nonpos.mpr hi)) hr)

def soft_maximum_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (p : ℕ → ℝ) (x : E) (F R : ℝ),
    (∀ i ∈ s, 0 < p i) → (∑ i ∈ s, p i) = 1 →
    (∀ i ∈ s, Real.log (p i) = R*(-⟪a i,x⟫-F)) → 0 < R →
    ∀ i ∈ s, -F ≤ ⟪a i,x⟫

theorem soft_maximum : soft_maximum_stmt := by
  intro E _ _ s a p x F R hp ho h hr i hi
  have h1 : p i ≤ 1 := (single_le_sum (fun j hj => (hp j hj).le) hi).trans_eq ho
  have hl := Real.log_nonpos (hp i hi).le h1
  rw [h i hi] at hl
  linarith only [nonpos_of_mul_nonpos_right hl hr]

/- The smooth velocity is either stopped or an actual exponential average.
The exact level at q may be strictly better than the current one. The
hard velocity needs only convex weights on active rows. -/
section Steps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Soft (s : Finset ℕ) (a : ℕ → E) (u q : E) (γ R α : ℝ) (x d : E) : Prop :=
  (d = 0 ∧ ∀ i ∈ s, 1-1/R ≤ ⟪a i,x⟫) ∨
  ∃ (F : ℝ) (p k : ℕ → ℝ),
    -1 ≤ F ∧ d = (∑ i ∈ s, p i • a i) ∧
    (∀ i ∈ s, 0 < p i) ∧ (∑ i ∈ s, p i) = 1 ∧
    (∀ i ∈ s, Real.log (p i) = R*(-⟪a i,x⟫-F)) ∧
    (∀ i ∈ s, γ*k i ≤ ⟪a i,u⟫) ∧
    -(∑ i ∈ s, p i * Real.log (p i)) ≤ (∑ i ∈ s, p i*k i)*α ∧
    (∑ i ∈ s, Real.exp (R*(-⟪a i,q⟫-F))) ≤ 1

def Hard (s : Finset ℕ) (a : ℕ → E) (y d : E) : Prop :=
  (d = 0 ∧ ∀ i ∈ s, 1 ≤ ⟪a i,y⟫) ∨
  ∃ (m : ℝ) (p : ℕ → ℝ),
    m ≤ 1 ∧ d = (∑ i ∈ s, p i • a i) ∧
    (∀ i ∈ s, 0 ≤ p i) ∧ (∑ i ∈ s, p i) = 1 ∧
    (∀ i ∈ s, m ≤ ⟪a i,y⟫) ∧ ⟪d,y⟫ = m

def common_ball_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (u q x y d e : E) (γ R α : ℝ),
    0 < R → (∀ i ∈ s, 1 ≤ ⟪a i,q⟫) →
    Soft s a u q γ R α x d → Hard s a y e →
    ⟪d,x-q⟫ ≤ 0 ∧ ⟪e,y-q⟫ ≤ 0

theorem common_ball : common_ball_stmt := by
  intro E _ _ s a u q x y d e γ R α hr hq hd he
  constructor
  · rcases hd with ⟨rfl,_⟩|⟨F,p,k,_,rfl,hp,ho,hs,_,_,hc⟩
    · simp
    · exact soft_radial s a p x q F R hp ho hs hr hc
  · rcases he with ⟨rfl,_⟩|⟨m,p,hm,rfl,hp,ho,_,ht⟩
    · simp
    · rw [inner_sub_right,ht]
      exact sub_nonpos.mpr (hm.trans (mean_lower s a p q 1 hp ho hq))

def stopped_comparison_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (u q x y d e : E) (γ R α : ℝ),
    0 < R → 0 < γ → 0 ≤ α → (∀ i ∈ s, γ ≤ ⟪a i,u⟫) →
    Soft s a u q γ R α x d → Hard s a y e →
    γ*R*⟪d-e,x-y⟫ ≤ α*⟪d,u⟫ + ⟪e,u⟫

theorem stopped_comparison : stopped_comparison_stmt := by
  intro E _ _ s a u q x y d e γ R α hr hg ha hm hd he
  have hgr := mul_pos hg hr
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  rcases hd with ⟨rfl,hx⟩|⟨F,p,k,hF,rfl,hp,ho,hs,hk,hc,_⟩
  · simp only [inner_zero_left,zero_sub,sub_zero,mul_zero,zero_add]
    rcases he with ⟨rfl,_⟩|⟨m,p,ht,rfl,hp,ho,_,hy⟩
    · simp
    · have hu := mean_lower s a p u γ hp ho hm
      have hi := mean_lower s a p x (1-1/R) hp ho hx
      have eq : γ*R*(1/R) = γ := by field_simp
      linarith only [hu,eq,mul_le_mul_of_nonneg_left
        (show ⟪∑ i ∈ s, p i • a i,y⟫-⟪∑ i ∈ s, p i • a i,x⟫ ≤ 1/R by
          linarith only [hi,hy,ht]) hgr.le]
  · have budget := entropy_drift s a p k u x F R γ α hp ho hs hk hg ha hc
    have low := mean_lower s a p y
    have hp' : ∀ i ∈ s, 0 ≤ p i := fun i hi => (hp i hi).le
    rcases he with ⟨rfl,hy⟩|⟨m,b,_,rfl,hb,hb',hmy,hby⟩
    · simp only [inner_zero_left,sub_zero,add_zero]
      have hv := low 1 hp' ho hy
      linarith only [budget, mul_le_mul_of_nonneg_left
        (show -(⟪∑ i ∈ s, p i • a i,y⟫) ≤ F by linarith only [hv,hF]) hgr.le]
    · have hu := mean_lower s a b u γ hb hb' hm
      have hi := mean_lower s a b x (-F) hb hb' (soft_maximum s a p x F R hp ho hs hr)
      have hv := low m hp' ho hmy
      have ht : -⟪∑ i ∈ s, p i • a i,y⟫-⟪∑ i ∈ s, b i • a i,x⟫+
          ⟪∑ i ∈ s, b i • a i,y⟫ ≤ F := by linarith only [hi,hv,hby]
      linarith only [budget,hu,hg,mul_le_mul_of_nonneg_left ht hgr.le]
end Steps

def interval_decay_stmt : Prop :=
  ∀ (T : ℝ) (f : ℝ → ℝ), 0 ≤ T → ContinuousOn f (Set.Icc 0 T) →
    (∀ t ∈ Set.Ioo 0 T, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ 0) →
    f T ≤ f 0

theorem interval_decay : interval_decay_stmt := by
  intro T f hT hc hd
  have hi : AntitoneOn f (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,he,_⟩ := hd t ht
      exact he.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,he,hu⟩ := hd t ht
      rw [he.deriv]
      exact hu
  exact hi (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT

section Segments

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def potential (u : E) (γ R α : ℝ) (x y : E) :=
  γ*R*‖x-y‖^2 - 2*α*⟪x,u⟫ - 2*⟪y,u⟫

def potential_derivative_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x y : ℝ → E) (u d e : E) (t γ R α : ℝ),
    HasDerivAt x d t → HasDerivAt y e t →
    HasDerivAt (fun s => potential u γ R α (x s) (y s))
      (γ*R*(2*⟪d-e,x t-y t⟫) - 2*α*⟪d,u⟫ - 2*⟪e,u⟫) t

theorem potential_derivative : potential_derivative_stmt := by
  intro E _ _ x y u d e t γ R α hx hy
  have hn := (norm_derivative _ _ _ (hx.sub hy)).const_mul (γ*R)
  have hd := (product_derivative x _ d 0 t hx (hasDerivAt_const t u)).const_mul (2*α)
  have he := (product_derivative y _ e 0 t hy (hasDerivAt_const t u)).const_mul 2
  simpa only [potential,inner_zero_right,add_zero,Pi.sub_apply] using (hn.sub hd).sub he

def potential_continuous_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x y : ℝ → E) (u : E) (γ R α T : ℝ),
    ContinuousOn x (Set.Icc 0 T) → ContinuousOn y (Set.Icc 0 T) →
    ContinuousOn (fun s => potential u γ R α (x s) (y s)) (Set.Icc 0 T)

theorem potential_continuous : potential_continuous_stmt := by
  intro E _ _ x y u γ R α T hx hy t ht
  have hu : Tendsto (fun _ => u) (𝓝[Set.Icc 0 T] t) (𝓝 u) := tendsto_const_nhds
  have h1 := inner_limit _ _ _ _ u (hx t ht) hu
  have h2 := inner_limit _ _ _ _ u (hy t ht) hu
  have h3 := ((hx t ht).sub (hy t ht)).norm.pow 2
  exact ((h3.const_mul _).sub (h1.const_mul _)).sub (h2.const_mul _)

def radius_control_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x : ℝ → E) (q : E) (T : ℝ),
    0 ≤ T → ContinuousOn x (Set.Icc 0 T) →
    (∀ t ∈ Set.Ioo 0 T, ∃ d : E, HasDerivAt x d t ∧ ⟪d,x t-q⟫ ≤ 0) →
    ‖x T-q‖ ≤ ‖x 0-q‖

theorem radius_control : radius_control_stmt := by
  intro E _ _ x q T ht hx h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine interval_decay T (fun t => ‖x t-q‖^2) ht
    (((hx.sub continuousOn_const).norm).pow 2) ?_
  intro t hh
  obtain ⟨d,hd,he⟩ := h t hh
  have hd' := norm_derivative _ _ _ (hd.sub (hasDerivAt_const t q))
  simp only [Pi.sub_apply,sub_zero] at hd'
  exact ⟨_,hd',by linarith only [he]⟩

end Segments

section Stitch
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One interval between changes of task or active rule, including intervals
where just one flow moves. Rows, weights and duration can differ by interval. -/
def Traverse (u q : E) (γ R α : ℝ) (v w : E × E) : Prop :=
  ∃ (s : Finset ℕ) (a : ℕ → E) (T : ℝ) (x y : ℝ → E),
    (∀ i ∈ s, γ ≤ ⟪a i,u⟫) ∧ (∀ i ∈ s, 1 ≤ ⟪a i,q⟫) ∧
    0 ≤ T ∧ ContinuousOn x (Set.Icc 0 T) ∧ ContinuousOn y (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, ∃ d e : E, HasDerivAt x d t ∧ HasDerivAt y e t ∧
      Soft s a u q γ R α (x t) d ∧ Hard s a (y t) e) ∧
    v = (x 0,y 0) ∧ w = (x T,y T)

def segment_estimate_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (u q : E) (γ R α : ℝ) (v w : E × E), 0 < γ → 0 < R → 0 ≤ α →
    Traverse u q γ R α v w →
    ‖w.1-q‖ ≤ ‖v.1-q‖ ∧ ‖w.2-q‖ ≤ ‖v.2-q‖ ∧
    potential u γ R α w.1 w.2 ≤ potential u γ R α v.1 v.2

theorem segment_estimate : segment_estimate_stmt := by
  intro E _ _ u q γ R α v w hg hr ha h
  obtain ⟨s,a,T,x,y,hu,hq,hT,hx,hy,hd,rfl,rfl⟩ := h
  refine ⟨radius_control x q T hT hx ?_,radius_control y q T hT hy ?_,?_⟩
  · intro t ht
    obtain ⟨d,e,h1,_,hs,hh⟩ := hd t ht
    exact ⟨d,h1,(common_ball s a u q _ _ d e _ _ _ hr hq hs hh).1⟩
  · intro t ht
    obtain ⟨d,e,_,h2,hs,hh⟩ := hd t ht
    exact ⟨e,h2,(common_ball s a u q _ _ d e _ _ _ hr hq hs hh).2⟩
  · refine interval_decay T _ hT (potential_continuous x y u γ R α T hx hy) ?_
    intro t ht
    obtain ⟨d,e,h1,h2,hs,hh⟩ := hd t ht
    refine ⟨_,potential_derivative x y u d e t γ R α h1 h2,?_⟩
    linarith only [stopped_comparison s a u q _ _ d e _ _ _ hr hg ha hu hs hh]

def stream_invariant_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (u q : E) (γ R α : ℝ) (z : E × E), 0 < γ → 0 < R → 0 ≤ α →
    Relation.ReflTransGen (Traverse u q γ R α) (0,0) z →
    ‖z.1-q‖ ≤ ‖q‖ ∧ ‖z.2-q‖ ≤ ‖q‖ ∧ potential u γ R α z.1 z.2 ≤ 0

theorem stream_invariant : stream_invariant_stmt := by
  intro E _ _ u q γ R α z hg hr ha h
  induction h with
  | refl => simp [potential]
  | tail _ h ih =>
    obtain ⟨hx,hy,he⟩ := segment_estimate u q γ R α _ _ hg hr ha h
    exact ⟨hx.trans ih.1, hy.trans ih.2.1, he.trans ih.2.2⟩

def stream_bound_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (u q : E) (γ R α : ℝ) (z : E × E), 0 < γ → 0 < R → 0 ≤ α →
    ‖u‖ = 1 → γ*‖q‖ ≤ 2 →
    Relation.ReflTransGen (Traverse u q γ R α) (0,0) z →
    γ*‖z.1-z.2‖ ≤ Real.sqrt (8*(α+1)/R)

theorem stream_bound : stream_bound_stmt := by
  intro E _ _ u q γ R α z hg hr ha hu hq h
  obtain ⟨hx,hy,he⟩ := stream_invariant u q γ R α z hg hr ha h
  have bound (x : E) (ht : ‖x-q‖ ≤ ‖q‖) : γ*⟪x,u⟫ ≤ 4 := by
    have hb := norm_inner_le_norm (𝕜 := ℝ) x u
    rw [Real.norm_eq_abs,hu,mul_one] at hb
    have hv : ⟪x,u⟫ ≤ 2*‖q‖ := by
      linarith only [(abs_le.mp hb).2,norm_le_norm_sub_add x q,ht]
    linarith only [hq,mul_le_mul_of_nonneg_left hv hg.le]
  unfold potential at he
  rw [Real.le_sqrt (by positivity) (by positivity),le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left he hg.le,
    mul_le_mul_of_nonneg_left (bound _ hx) ha,bound _ hy]
end Stitch

def moving_interval_stmt : Prop :=
  ∀ R : ℝ, 0 < R → Traverse (1:ℝ) 2 1 R 1 (0,0) (1,1)

theorem moving_interval : moving_interval_stmt := by
  intro R hr
  have unit (x : ℝ) : ⟪(1 : ℝ),x⟫ = x := by simp
  refine ⟨{0},fun _ => 1,1,id,id,?_,?_,zero_le_one,
    continuousOn_id,continuousOn_id,?_,rfl,rfl⟩
  · simp
  · norm_num
  · intro t ht
    refine ⟨1,1,hasDerivAt_id t,hasDerivAt_id t,Or.inr ?_,Or.inr ?_⟩
    · refine ⟨-t,fun _ => 1,fun _ => 1,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · linarith [ht.2]
      · simp
      · simp
      · simp
      · simp
      · simp
      · norm_num
      · simp only [sum_singleton,unit,Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith [ht.2])
    · refine ⟨t,fun _ => 1,ht.2.le,?_,?_,?_,?_,?_⟩ <;> simp

/- Face geometry of the limiting algorithm. -/
section Faces
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Mix (s : Finset ℕ) (a : ℕ → E) (v : E) : Prop :=
  ∃ p : ℕ → ℝ, (∀ i ∈ s, 0 ≤ p i) ∧ (∑ i ∈ s, p i) = 1 ∧
    v = ∑ i ∈ s, p i • a i

def minimum_face_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (v w : E),
    (∀ i ∈ s, ‖v‖^2 ≤ ⟪a i,v⟫) → Mix s a w →
    ‖v‖^2 + ‖w-v‖^2 ≤ ‖w‖^2

theorem minimum_face : minimum_face_stmt := by
  intro E _ _ s a v w h m
  obtain ⟨p,hp,ho,rfl⟩ := m
  rw [norm_sub_sq_real]
  linarith only [mean_lower s a p v _ hp ho h]

def new_face_drop_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (old new : E),
    Mix s a old → (∀ i ∈ s, ‖new‖^2 ≤ ⟪a i,new⟫) →
    (∃ i ∈ s, ⟪a i,old⟫ < ‖old‖^2) → ‖new‖ < ‖old‖

theorem new_face_drop : new_face_drop_stmt := by
  intro E _ _ s a old new h1 h2 h
  obtain ⟨i,hi,hs⟩ := h
  have hn : old ≠ new := by
    intro he
    rw [he] at hs
    exact (h2 i hi).not_gt hs
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  nlinarith [minimum_face s a new old h2 h1, norm_nonneg old]

def face_motion_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x v b : E) (m t : ℝ),
    ⟪b,x⟫ = m → 0 < t → ‖v‖^2 ≤ ⟪b,v⟫ →
    m+t*‖v‖^2 ≤ ⟪b,x+t • v⟫ ∧
    (⟪b,x+t • v⟫ = m+t*‖v‖^2 ↔ ⟪b,v⟫ = ‖v‖^2)

theorem face_motion : face_motion_stmt := by
  intro E _ _ x v b m t hm ht hv
  rw [inner_add_right,real_inner_smul_right,hm]
  exact ⟨by gcongr,by rw [add_right_inj,mul_right_inj' ht.ne']⟩

def incoming_row_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x v b : E) (m t : ℝ), m < ⟪b,x⟫ → 0 < t →
    ⟪b,x+t • v⟫ = m+t*‖v‖^2 → ⟪b,v⟫ < ‖v‖^2

theorem incoming_row : incoming_row_stmt := by
  intro E _ _ x v b m t hs ht he
  rw [inner_add_right,real_inner_smul_right] at he
  exact lt_of_mul_lt_mul_left (by linarith : t*⟪b,v⟫ < t*‖v‖^2) ht.le

/-- The two moving hard velocities use the same minimum rule. -/
def hard_contraction_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (x y d e : E), Hard s a x d → Hard s a y e →
    ⟪d-e,x-y⟫ ≤ 0

theorem hard_contraction : hard_contraction_stmt := by
  intro E _ _ s a x y d e hx hy
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  rcases hx with ⟨rfl,hx⟩|⟨m,p,hm,rfl,hp,ho,hl,ht⟩ <;>
    rcases hy with ⟨rfl,hy⟩|⟨n,b,hn,rfl,hb,hb',hu,he⟩
  · simp
  · simp only [inner_zero_left]
    linarith only [mean_lower s a b x 1 hb hb' hx,he,hn]
  · simp only [inner_zero_left]
    linarith only [mean_lower s a p y 1 hp ho hy,ht,hm]
  · linarith only [mean_lower s a b x m hb hb' hl,mean_lower s a p y n hp ho hu,ht,he]
end Faces

/-- Normalize an inverse-times-ones solution. Every active score then
has the same derivative, and the combination minimizes the norm. -/
def affine_motion_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (c : ℕ → ℝ),
    (∀ i ∈ s, 0 ≤ c i) → 0 < (∑ i ∈ s, c i) →
    (∀ i ∈ s, (∑ j ∈ s, c j*⟪a j,a i⟫) = 1) →
    ∃ v : E, Mix s a v ∧ ‖v‖^2 = 1/(∑ i ∈ s, c i) ∧
      (∀ i ∈ s, ⟪a i,v⟫ = ‖v‖^2) ∧
      ∀ w, Mix s a w → ‖v‖^2 + ‖w-v‖^2 ≤ ‖w‖^2

theorem affine_motion : affine_motion_stmt := by
  intro E _ _ s a c hc hp he
  let z := ∑ i ∈ s, c i
  let p := fun i => c i/z
  let v := ∑ i ∈ s, p i • a i
  have ho : (∑ i ∈ s, p i) = 1 := by
    unfold p
    rw [← sum_div,div_self hp.ne']
  have hi i (h : i ∈ s) : ⟪v,a i⟫ = 1/z := by
    simp only [v,sum_inner,real_inner_smul_left,p,div_mul_eq_mul_div,← sum_div,he i h]
  have hv : ‖v‖^2 = 1/z := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      _ = ∑ i ∈ s, p i * ⟪v,a i⟫ := by simp only [v,inner_sum,real_inner_smul_right]
      _ = ∑ i ∈ s, p i * (1/z) := sum_congr rfl fun i h => by rw [hi i h]
      _ = _ := by rw [← sum_mul,ho,one_mul]
  have hs i (h : i ∈ s) : ⟪a i,v⟫ = ‖v‖^2 := by
    rw [real_inner_comm,hi i h,hv]
  exact ⟨v,⟨p,fun i h => div_nonneg (hc i h) hp.le,ho,rfl⟩,hv,hs,
    fun w => minimum_face s a v w (fun i h => (hs i h).ge)⟩

/-- No coordinate can be negative in a solution of a principal system
with positive right side and nonpositive cross inner products. -/
def inverse_sign_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (s : Finset ℕ) (a : ℕ → E) (p : ℕ → ℝ),
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪a i,a j⟫ ≤ 0) →
    (∀ i ∈ s, 0 < ⟪a i,∑ j ∈ s, p j • a j⟫) →
    ∀ i ∈ s, 0 ≤ p i

theorem inverse_sign : inverse_sign_stmt := by
  intro E _ _ s a p hk h i hi
  by_contra! hneg
  let N := s.filter (fun j => p j < 0)
  let P := s.filter (fun j => ¬p j < 0)
  let v := ∑ j ∈ N, p j • a j
  let w := ∑ j ∈ P, p j • a j
  have he : v+w = ∑ j ∈ s, p j • a j := sum_filter_add_sum_filter_not s _ _
  have hN : N.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hneg⟩⟩
  have hl : ⟪v,v+w⟫ < 0 := by
    rw [he,show v = ∑ j ∈ N, p j • a j from rfl,sum_inner]
    apply sum_neg _ hN
    intro j hj
    obtain ⟨hm,hp⟩ := mem_filter.mp hj
    rw [real_inner_smul_left]
    exact mul_neg_of_neg_of_pos hp (h j hm)
  have hh : 0 ≤ ⟪v,w⟫ := by
    rw [show v = ∑ j ∈ N, p j • a j from rfl,sum_inner]
    apply sum_nonneg
    intro j hj
    obtain ⟨hm,hp⟩ := mem_filter.mp hj
    rw [real_inner_smul_left]
    apply mul_nonneg_of_nonpos_of_nonpos hp.le
    rw [show w = ∑ j ∈ P, p j • a j from rfl,inner_sum]
    apply sum_nonpos
    intro k hkp
    obtain ⟨hkm,hp'⟩ := mem_filter.mp hkp
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hp')
      (hk j hm k hkm (by rintro rfl; contradiction))
  rw [inner_add_right,real_inner_self_eq_norm_sq] at hl
  linarith [sq_nonneg ‖v‖]

/- Exact two-row trajectories. For each segment certify the lower envelope
at *both* endpoints. Any additional tie in the open segment has identical
slope, so the displayed velocity has minimum norm throughout. -/
abbrev Plane := ℝ × ℝ

def dot (p q : Plane) : ℝ := p.1*q.1 + p.2*q.2
def add (p q : Plane) : Plane := (p.1+q.1,p.2+q.2)
def step (p g : Plane) (t : ℝ) : Plane := (p.1+t*g.1,p.2+t*g.2)

def line_score_stmt : Prop :=
  ∀ (p a g : Plane) (t : ℝ), dot a (step p g t) = dot a p + t * dot a g

theorem line_score : line_score_stmt := by
  intro p a g t
  simp only [step,dot]
  ring

def endpoint_test_stmt : Prop :=
  ∀ (p a g : Plane) (T t : ℝ), 0 < t → t < T →
    dot g p ≤ dot a p → dot g (step p g T) ≤ dot a (step p g T) →
    dot g (step p g t) ≤ dot a (step p g t) ∧
    (dot g (step p g t) = dot a (step p g t) → dot g g = dot a g)

theorem endpoint_test : endpoint_test_stmt := by
  intro p a g T t ht hu hl hr
  rw [line_score, line_score] at hr
  rw [line_score,line_score]
  rcases lt_trichotomy (dot g g) (dot a g) with h|h|h
  · have h' := mul_lt_mul_of_pos_left h ht
    exact ⟨by linarith,by intro; linarith⟩
  · exact ⟨by rw [h]; linarith,fun _ => h⟩
  · have h' := mul_pos (sub_pos.mpr hu) (sub_pos.mpr h)
    exact ⟨by linarith,by intro; linarith⟩

def lowest (L : Bool) (a b x g : Plane) : Prop :=
  dot g x ≤ dot a x ∧ dot g x ≤ dot b x ∧ (L = true → dot g x ≤ dot (add a b) x)

def leg (L : Bool) (a b x g : Plane) (T : ℝ) (y : Plane) : Prop :=
  0 < T ∧ y = step x g T ∧
  (g = a ∨ g = b ∨ (L = true ∧ g = add a b)) ∧
  lowest L a b x g ∧ lowest L a b y g ∧ dot g x < 1 ∧ dot g y ≤ 1

def leg_interior_stmt : Prop :=
  ∀ (L : Bool) (a b x g : Plane) (T : ℝ) (y : Plane), leg L a b x g T y →
    ∀ t : ℝ, 0 < t → t < T → lowest L a b (step x g t) g ∧
      dot g (step x g t) < 1 ∧
      ∀ c, c = a ∨ c = b ∨ (L = true ∧ c = add a b) →
        dot g (step x g t) = dot c (step x g t) → dot g g = dot c g

theorem leg_interior : leg_interior_stmt := by
  rintro L a b x g T y ⟨_,rfl,_,⟨h1,h2,h3⟩,⟨k1,k2,k3⟩,hx,hy⟩ t ht hu
  have ha := endpoint_test x a g T t ht hu h1 k1
  have hb := endpoint_test x b g T t ht hu h2 k2
  have hc h := endpoint_test x (add a b) g T t ht hu (h3 h) (k3 h)
  refine ⟨⟨ha.1,hb.1,fun h => (hc h).1⟩,?_,?_⟩
  · rw [line_score] at hy ⊢
    rcases le_or_gt (dot g g) 0 with h|h
    · linarith [mul_nonpos_of_nonneg_of_nonpos ht.le h]
    · linarith [mul_lt_mul_of_pos_right hu h]
  · rintro c (rfl|rfl|⟨h,rfl⟩)
    · exact ha.2
    · exact hb.2
    · exact (hc h).2

def first : Plane := (10,1)
def leftRow : Plane := (-10,1)
def rightRow : Plane := (-15,1/2)
def start : Plane := (10/101,1/101)
def projEnd : Plane := (-990/10201,301/10201)
def expEnd : Plane := (-298030/3050099,69799/3050099)
def logEnd : Plane := (-149517050/1534199797,39029297/1534199797)

def distanceSq (x y : Plane) := (x.1-y.1)^2 + (x.2-y.2)^2

def nearest_boundary_stmt : Prop :=
  ∀ (a x y z : Plane) (t : ℝ), 0 ≤ t → y = step x a t →
    dot a y = 1 → 1 ≤ dot a z →
    distanceSq x y + distanceSq y z ≤ distanceSq x z

theorem nearest_boundary : nearest_boundary_stmt := by
  rintro a x y z t ht rfl hy hz
  have h := mul_le_mul_of_nonneg_left (hy.trans_le hz) ht
  simp only [distanceSq,step,dot] at h ⊢
  linarith only [h]

def figure_projection_stmt : Prop :=
  dot first start = 1 ∧ dot leftRow projEnd = 1 ∧ 1 < dot rightRow projEnd ∧
  (∀ z, 1 ≤ dot first z → distanceSq (0,0) start + distanceSq start z ≤ distanceSq (0,0) z) ∧
  (∀ z, 1 ≤ dot leftRow z → distanceSq start projEnd + distanceSq projEnd z ≤ distanceSq start z)

theorem figure_projection : figure_projection_stmt := by
  have h1 : dot first start = 1 := by norm_num [first,start,dot]
  have h2 : dot leftRow projEnd = 1 := by norm_num [leftRow,projEnd,dot]
  refine ⟨h1,h2,by norm_num [rightRow,projEnd,dot],?_,?_⟩
  · intro z
    exact nearest_boundary first (0,0) start z (1/101) (by norm_num)
      (by norm_num [step,start,first]) h1
  · intro z
    exact nearest_boundary leftRow start projEnd z (200/10201) (by norm_num)
      (by norm_num [step,start,projEnd,leftRow]) h2

def figure_exp_stmt : Prop :=
  let b := step start rightRow (2/299)
  leg false leftRow rightRow start rightRow (2/299) b ∧
  leg false leftRow rightRow b leftRow (29399/3050099) expEnd ∧
  dot leftRow expEnd = 1 ∧ 1 < dot rightRow expEnd

theorem figure_exp : figure_exp_stmt := by
  norm_num [figure_exp_stmt,leg,lowest,step,dot,leftRow,rightRow,start,expEnd,add]

def figure_log_stmt : Prop :=
  let c := step start (add leftRow rightRow) (198/50803)
  let b := step c rightRow (3200/15190097)
  leg true leftRow rightRow start (add leftRow rightRow) (198/50803) c ∧
  leg true leftRow rightRow c rightRow (3200/15190097) b ∧
  leg true leftRow rightRow b leftRow (14708497/1534199797) logEnd ∧
  dot leftRow logEnd = 1 ∧ 1 < dot rightRow logEnd

theorem figure_log : figure_log_stmt := by
  norm_num [figure_log_stmt,leg,lowest,step,dot,leftRow,rightRow,start,logEnd,add]

def figure_forgetting_stmt : Prop :=
  dot first projEnd = -9599/10201 ∧ dot first logEnd = -1456141203/1534199797 ∧
  dot first expEnd = -2910501/3050099 ∧
  (1-dot first projEnd)^2 < (1-dot first logEnd)^2 ∧
  (1-dot first logEnd)^2 < (1-dot first expEnd)^2

theorem figure_forgetting : figure_forgetting_stmt := by
  norm_num [figure_forgetting_stmt,dot,first,projEnd,logEnd,expEnd]

/- The third coordinate remains one while the final rows move only
the first two. A probe is given by its affine score on this slice. -/
def probe_task_stmt : Prop :=
  ∀ L : Bool,
    leg L (1,0) (2,-1) (0,1/2) (2,-1) (1/6) (1/3,1/3) ∧
    leg L (1,0) (2,-1) (1/3,1/3) (1,0) (2/3) (1,1/3) ∧
    dot (1,0) (1,1/3) = 1 ∧ 1 < dot (2,-1) (1,1/3) ∧
    dot (1,0) (1,1/2) = 1 ∧ 1 < dot (2,-1) (1,1/2) ∧
    (∀ z, 1 ≤ dot (1,0) z →
      distanceSq (0,1/2) (1,1/2) + distanceSq (1,1/2) z ≤ distanceSq (0,1/2) z)

theorem probe_task : probe_task_stmt := by
  intro L
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [leg,lowest,dot,step,add]
  · norm_num [leg,lowest,dot,step,add]
  · norm_num [dot]
  · norm_num [dot]
  · norm_num [dot]
  · norm_num [dot]
  · intro z
    exact nearest_boundary (1,0) (0,1/2) (1,1/2) z 1 (by norm_num)
      (by norm_num [step]) (by norm_num [dot])

def pastA (M : ℝ) (p : Plane) : ℝ :=
  let l := 6*(M+2)
  dot (-l,l) p + 2+l/2

def pastB (M : ℝ) (p : Plane) : ℝ :=
  let l := 6*(M+2)
  dot (-M-2,-l) p + 2+l/2

def squaredHinge (t : ℝ) := (max 0 (1-t))^2

def probe_reversal_stmt : Prop :=
  ∀ M : ℝ, 0 < M →
    1 < pastA M (0,1/2) ∧ 1 < pastB M (0,1/2) ∧
    pastA M (1,1/2) = 2 ∧ pastA M (1,1/3) = -M ∧
    pastB M (1,1/2) = -M ∧ pastB M (1,1/3) = 2 ∧
    squaredHinge (pastA M (1,1/3)) - squaredHinge (pastA M (1,1/2)) = (1+M)^2 ∧
    squaredHinge (pastB M (1,1/3)) - squaredHinge (pastB M (1,1/2)) = -((1+M)^2)

theorem probe_reversal : probe_reversal_stmt := by
  intro M hm
  have hA : pastA M (1,1/2) = 2 := by unfold pastA dot; dsimp; ring
  have ha : pastA M (1,1/3) = -M := by unfold pastA dot; dsimp; ring
  have hB : pastB M (1,1/2) = -M := by unfold pastB dot; dsimp; ring
  have hb : pastB M (1,1/3) = 2 := by unfold pastB dot; dsimp; ring
  refine ⟨?_,?_,hA,ha,hB,hb,?_⟩
  · dsimp [pastA,dot]; linarith
  · dsimp [pastB,dot]; linarith
  · simp only [ha,hA,hb,hB,squaredHinge,max_eq_left (by norm_num : (1:ℝ)-2 ≤ 0),
      max_eq_right (by linarith : 0 ≤ 1 - -M)]
    constructor <;> ring

def finite_deficit_stmt : Prop :=
  ∀ d d' A e : ℝ, 0 ≤ d → 0 ≤ d' → |d'-d| ≤ A*e →
    |(d')^2-d^2| ≤ A*e*(2*d+A*e)

theorem finite_deficit : finite_deficit_stmt := by
  intro d d' A e hd hd' h
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hd' hd), mul_comm (d'+d)]
  exact mul_le_mul h (by linarith [(abs_le.mp h).2]) (by positivity) ((abs_nonneg _).trans h)

/- The logarithm in the fixed-data rate. Parametrize by the first
coordinate in the two-row example. -/
def exact_curve_stmt : Prop :=
  ∀ (y : ℝ → ℝ) (X : ℝ), 0 ≤ X → y 0 = 0 → ContinuousOn y (Set.Icc 0 X) →
    (∀ t ∈ Set.Ioo 0 X, HasDerivAt y (1/(1+Real.exp (y t))) t) →
    y X + Real.exp (y X) = 1+X

theorem exact_curve : exact_curve_stmt := by
  intro y X hx hy hc hd
  let f := fun t => y t + Real.exp (y t) - t
  have hf : ContinuousOn f (Set.Icc 0 X) := (hc.add hc.rexp).sub continuousOn_id
  have hh (t : ℝ) (ht : t ∈ Set.Ioo 0 X) : HasDerivAt f 0 t := by
    have h1 := hd t ht
    have h2 := (h1.add h1.exp).sub (hasDerivAt_id t)
    have heq : 1/(1+Real.exp (y t)) + Real.exp (y t)*(1/(1+Real.exp (y t))) - 1 = 0 := by
      field_simp
      ring
    rw [heq] at h2
    exact h2
  have hi := interval_decay X f hx hf (fun t ht => ⟨0,hh t ht,le_rfl⟩)
  have hj := interval_decay X (fun t => -f t) hx hf.neg
    (fun t ht => ⟨-0,(hh t ht).neg,by norm_num⟩)
  have eq : f X = f 0 := le_antisymm hi (neg_le_neg_iff.mp hj)
  simp only [f,hy,Real.exp_zero] at eq
  linarith

def logarithmic_displacement_stmt : Prop :=
  ∀ X Y : ℝ, 0 < X → 0 ≤ Y → Y+Real.exp Y = 1+X →
    Real.log (X/2) ≤ Y ∧ Y ≤ Real.log (1+X)

theorem logarithmic_displacement : logarithmic_displacement_stmt := by
  intro X Y hx hy he
  constructor
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith [Real.add_one_le_exp Y])
  · exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)

def logistic_coefficients_stmt : Prop :=
  ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
    let a := 1/(1+Real.exp X)
    let b := 1/(1+Real.exp (X+Y))
    1/4 ≤ Real.exp Y * (b/(a+b)) ∧ Real.exp Y * (b/(a+b)) ≤ 2

theorem logistic_coefficients : logistic_coefficients_stmt := by
  intro X Y hx hy
  dsimp
  rw [Real.exp_add]
  have hX := Real.one_le_exp_iff.mpr hx
  have hY := Real.one_le_exp_iff.mpr hy
  constructor
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)]
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)]

def logistic_curve_stmt : Prop :=
  ∀ (y : ℝ → ℝ) (X : ℝ), 0 ≤ X → y 0 = 0 → ContinuousOn y (Set.Icc 0 X) →
    (∀ t ∈ Set.Ioo 0 X, 0 ≤ y t ∧
      let a := 1/(1+Real.exp t)
      let b := 1/(1+Real.exp (t+y t))
      HasDerivAt y (b/(a+b)) t) →
    1+X/4 ≤ Real.exp (y X) ∧ Real.exp (y X) ≤ 1+2*X

theorem logistic_curve : logistic_curve_stmt := by
  intro y X hx hy hc hd
  have hl := interval_decay X (fun t => t/4-Real.exp (y t)) hx
    ((continuousOn_id.div_const 4).sub hc.rexp) (by
      intro t ht
      obtain ⟨hp,h⟩ := hd t ht
      exact ⟨_,((hasDerivAt_id t).div_const 4).sub h.exp,
        sub_nonpos.mpr (logistic_coefficients t _ ht.1.le hp).1⟩)
  have hu := interval_decay X (fun t => Real.exp (y t)-2*t) hx
    (hc.rexp.sub (continuousOn_const.mul continuousOn_id)) (by
      intro t ht
      obtain ⟨hp,h⟩ := hd t ht
      refine ⟨_,h.exp.sub ((hasDerivAt_id t).const_mul 2),?_⟩
      rw [mul_one]
      exact sub_nonpos.mpr (logistic_coefficients t _ ht.1.le hp).2)
  simp only [hy,Real.exp_zero] at hl hu
  constructor <;> linarith

/-- One ideal visit, parameterized by flow time. The derivative of
the deficit equals minus the squared speed on each open segment. -/
def distance_drop_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x : ℝ → E) (d : ℝ → ℝ) (q : E) (B T : ℝ),
    0 ≤ T → ContinuousOn x (Set.Icc 0 T) → ContinuousOn d (Set.Icc 0 T) →
    (∀ t ∈ Set.Ioo 0 T, ∃ v : E, HasDerivAt x v t ∧ HasDerivAt d (-(‖v‖^2)) t ∧
      ‖v‖ ≤ B ∧ 0 ≤ d t ∧ ⟪v,x t⟫ = 1-d t ∧ 1 ≤ ⟪v,q⟫) →
    B^2*‖x T-q‖^2 - (d T)^2 ≤ B^2*‖x 0-q‖^2 - (d 0)^2

theorem distance_drop : distance_drop_stmt := by
  intro E _ _ x d q B T hT hx hd h
  refine interval_decay T (fun t => B^2*‖x t-q‖^2 - (d t)^2) hT
    ((continuousOn_const.mul ((hx.sub continuousOn_const).norm.pow 2)).sub (hd.pow 2)) ?_
  intro t ht
  obtain ⟨v,hv,hd',hb,hp,hi,hq⟩ := h t ht
  have he := norm_derivative _ _ _ (hv.sub (hasDerivAt_const t q))
  simp only [Pi.sub_apply,sub_zero] at he
  refine ⟨_,(he.const_mul (B^2)).sub (hd'.pow 2),?_⟩
  rw [inner_sub_right,hi]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg B),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hp]

def cumulative_length_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ∀ (x : ℕ → E) (n : ℕ) (u : E) (A γ : ℝ), 0 < γ → 0 ≤ A →
    x 0 = 0 → ‖u‖ = 1 → γ*‖x n‖ ≤ 4 →
    (∀ i < n, γ*‖x (i+1)-x i‖ ≤ A*⟪u,x (i+1)-x i⟫) →
    γ^2*(∑ i ∈ range n, ‖x (i+1)-x i‖) ≤ 4*A

theorem cumulative_length : cumulative_length_stmt := by
  intro E _ _ x n u A γ hg ha hx hu hr h
  have hs := sum_le_sum (s := range n) fun i hi => h i (mem_range.mp hi)
  rw [← mul_sum,← mul_sum,← inner_sum,sum_range_sub,hx,sub_zero] at hs
  have hv := norm_inner_le_norm (𝕜 := ℝ) u (x n)
  rw [Real.norm_eq_abs,hu,one_mul] at hv
  have ht : γ*⟪u,x n⟫ ≤ 4 := (mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hg.le).trans hr
  linarith only [mul_le_mul_of_nonneg_left hs hg.le,mul_le_mul_of_nonneg_left ht ha]

def cyclic_rate_stmt : Prop :=
  ∀ S D H γ B c : ℝ, 0 < γ → 0 < B → 0 < c → 0 ≤ S → 0 ≤ D →
    γ*D ≤ c*Real.sqrt S → B^2*H^2 + S ≤ B^2*D^2 →
    H^2 ≤ (1-γ^2/(B^2*c^2))*D^2

theorem cyclic_rate : cyclic_rate_stmt := by
  intro S D H γ B c hg hb hc hs hd h he
  have hu := pow_le_pow_left₀ (mul_nonneg hg.le hd) h 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hs] at hu
  have hp := mul_le_mul_of_nonneg_right he (sq_nonneg c)
  rw [sub_mul,one_mul,le_sub_comm,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < B^2*c^2)]
  linarith only [hu,hp]

/-- If both limits exist the error at the limiting endpoints inherits
the finite-prefix estimate. -/
def limit_comparison_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] (x y : ℕ → E) (a b : E) (c : ℝ),
    Tendsto x atTop (𝓝 a) → Tendsto y atTop (𝓝 b) →
    (∀ i, ‖x i-y i‖ ≤ c) → ‖a-b‖ ≤ c

theorem limit_comparison : limit_comparison_stmt := by
  intro E _ x y a b c hx hy h
  exact le_of_tendsto (hx.sub hy).norm (Eventually.of_forall h)

end

end Retention

-- Public statement comparisons and dependency reports.
example : Retention.linear_metric_stmt := Retention.linear_metric
#print axioms Retention.linear_metric
example : Retention.supported_update_stmt := Retention.supported_update
#print axioms Retention.supported_update
example : Retention.return_segment_stmt := Retention.return_segment
#print axioms Retention.return_segment
example : Retention.selection_iff_stmt := Retention.selection_iff
#print axioms Retention.selection_iff
example : Retention.full_information_stmt := Retention.full_information
#print axioms Retention.full_information
example : Retention.separator_angle_stmt := Retention.separator_angle
#print axioms Retention.separator_angle
example : Retention.normalized_turn_stmt := Retention.normalized_turn
#print axioms Retention.normalized_turn
example : Retention.distance_to_line_stmt := Retention.distance_to_line
#print axioms Retention.distance_to_line
example : Retention.spectrum_bounds_stmt := Retention.spectrum_bounds
#print axioms Retention.spectrum_bounds
example : Retention.metric_of_reflection_stmt := Retention.metric_of_reflection
#print axioms Retention.metric_of_reflection
example : Retention.obstruction_stmt := Retention.obstruction
#print axioms Retention.obstruction
example : Retention.precommit_failure_stmt := Retention.precommit_failure
#print axioms Retention.precommit_failure
example : Retention.condition_bound_stmt := Retention.condition_bound
#print axioms Retention.condition_bound
example : Retention.two_row_witness_stmt := Retention.two_row_witness
#print axioms Retention.two_row_witness
example : Retention.score_formula_stmt := Retention.score_formula
#print axioms Retention.score_formula
example : Retention.separator_witness_stmt := Retention.separator_witness
#print axioms Retention.separator_witness
example : Retention.separated_witness_stmt := Retention.separated_witness
#print axioms Retention.separated_witness
example : Retention.read_bit_stmt := Retention.read_bit
#print axioms Retention.read_bit
example : Retention.all_queries_stmt := Retention.all_queries
#print axioms Retention.all_queries
example : Retention.code_lower_stmt := Retention.code_lower
#print axioms Retention.code_lower
example : Retention.whole_law_stmt := Retention.whole_law
#print axioms Retention.whole_law
example : Retention.billed_mass_stmt := Retention.billed_mass
#print axioms Retention.billed_mass
example : Retention.bit_budget_stmt := Retention.bit_budget
#print axioms Retention.bit_budget
example : Retention.tangent_exponential_stmt := Retention.tangent_exponential
#print axioms Retention.tangent_exponential
example : Retention.random_access_stmt := Retention.random_access
#print axioms Retention.random_access
example : Retention.exponential_base_stmt := Retention.exponential_base
#print axioms Retention.exponential_base
example : Retention.classification_memory_stmt := Retention.classification_memory
#print axioms Retention.classification_memory
example : Retention.spaced_line_stmt := Retention.spaced_line
#print axioms Retention.spaced_line
example : Retention.support_test_stmt := Retention.support_test
#print axioms Retention.support_test
example : Retention.sketch_promise_stmt := Retention.sketch_promise
#print axioms Retention.sketch_promise
example : Retention.neighboring_rounds_stmt := Retention.neighboring_rounds
#print axioms Retention.neighboring_rounds
example : Retention.second_difference_stmt := Retention.second_difference
#print axioms Retention.second_difference
example : Retention.line_storage_stmt := Retention.line_storage
#print axioms Retention.line_storage
example : Retention.line_recover_stmt := Retention.line_recover
#print axioms Retention.line_recover
example : Retention.old_margin_after_round_stmt := Retention.old_margin_after_round
#print axioms Retention.old_margin_after_round
example : Retention.segment_floor_stmt := Retention.segment_floor
#print axioms Retention.segment_floor
example : Retention.preserve_ray_stmt := Retention.preserve_ray
#print axioms Retention.preserve_ray
example : Retention.logistic_transform_stmt := Retention.logistic_transform
#print axioms Retention.logistic_transform
example : Retention.positive_level_stmt := Retention.positive_level
#print axioms Retention.positive_level
example : Retention.capacity_stmt := Retention.capacity
#print axioms Retention.capacity
example : Retention.coding_entropy_stmt := Retention.coding_entropy
#print axioms Retention.coding_entropy
example : Retention.subset_entropy_stmt := Retention.subset_entropy
#print axioms Retention.subset_entropy
example : Retention.inner_limit_stmt := Retention.inner_limit
#print axioms Retention.inner_limit
example : Retention.product_derivative_stmt := Retention.product_derivative
#print axioms Retention.product_derivative
example : Retention.norm_derivative_stmt := Retention.norm_derivative
#print axioms Retention.norm_derivative
example : Retention.mean_lower_stmt := Retention.mean_lower
#print axioms Retention.mean_lower
example : Retention.entropy_drift_stmt := Retention.entropy_drift
#print axioms Retention.entropy_drift
example : Retention.soft_radial_stmt := Retention.soft_radial
#print axioms Retention.soft_radial
example : Retention.soft_maximum_stmt := Retention.soft_maximum
#print axioms Retention.soft_maximum
example : Retention.common_ball_stmt := Retention.common_ball
#print axioms Retention.common_ball
example : Retention.stopped_comparison_stmt := Retention.stopped_comparison
#print axioms Retention.stopped_comparison
example : Retention.interval_decay_stmt := Retention.interval_decay
#print axioms Retention.interval_decay
example : Retention.potential_derivative_stmt := Retention.potential_derivative
#print axioms Retention.potential_derivative
example : Retention.potential_continuous_stmt := Retention.potential_continuous
#print axioms Retention.potential_continuous
example : Retention.radius_control_stmt := Retention.radius_control
#print axioms Retention.radius_control
example : Retention.segment_estimate_stmt := Retention.segment_estimate
#print axioms Retention.segment_estimate
example : Retention.stream_invariant_stmt := Retention.stream_invariant
#print axioms Retention.stream_invariant
example : Retention.stream_bound_stmt := Retention.stream_bound
#print axioms Retention.stream_bound
example : Retention.moving_interval_stmt := Retention.moving_interval
#print axioms Retention.moving_interval
example : Retention.minimum_face_stmt := Retention.minimum_face
#print axioms Retention.minimum_face
example : Retention.new_face_drop_stmt := Retention.new_face_drop
#print axioms Retention.new_face_drop
example : Retention.face_motion_stmt := Retention.face_motion
#print axioms Retention.face_motion
example : Retention.incoming_row_stmt := Retention.incoming_row
#print axioms Retention.incoming_row
example : Retention.hard_contraction_stmt := Retention.hard_contraction
#print axioms Retention.hard_contraction
example : Retention.affine_motion_stmt := Retention.affine_motion
#print axioms Retention.affine_motion
example : Retention.inverse_sign_stmt := Retention.inverse_sign
#print axioms Retention.inverse_sign
example : Retention.line_score_stmt := Retention.line_score
#print axioms Retention.line_score
example : Retention.endpoint_test_stmt := Retention.endpoint_test
#print axioms Retention.endpoint_test
example : Retention.leg_interior_stmt := Retention.leg_interior
#print axioms Retention.leg_interior
example : Retention.nearest_boundary_stmt := Retention.nearest_boundary
#print axioms Retention.nearest_boundary
example : Retention.figure_projection_stmt := Retention.figure_projection
#print axioms Retention.figure_projection
example : Retention.figure_exp_stmt := Retention.figure_exp
#print axioms Retention.figure_exp
example : Retention.figure_log_stmt := Retention.figure_log
#print axioms Retention.figure_log
example : Retention.figure_forgetting_stmt := Retention.figure_forgetting
#print axioms Retention.figure_forgetting
example : Retention.probe_task_stmt := Retention.probe_task
#print axioms Retention.probe_task
example : Retention.probe_reversal_stmt := Retention.probe_reversal
#print axioms Retention.probe_reversal
example : Retention.finite_deficit_stmt := Retention.finite_deficit
#print axioms Retention.finite_deficit
example : Retention.exact_curve_stmt := Retention.exact_curve
#print axioms Retention.exact_curve
example : Retention.logarithmic_displacement_stmt := Retention.logarithmic_displacement
#print axioms Retention.logarithmic_displacement
example : Retention.logistic_coefficients_stmt := Retention.logistic_coefficients
#print axioms Retention.logistic_coefficients
example : Retention.logistic_curve_stmt := Retention.logistic_curve
#print axioms Retention.logistic_curve
example : Retention.distance_drop_stmt := Retention.distance_drop
#print axioms Retention.distance_drop
example : Retention.cumulative_length_stmt := Retention.cumulative_length
#print axioms Retention.cumulative_length
example : Retention.cyclic_rate_stmt := Retention.cyclic_rate
#print axioms Retention.cyclic_rate
example : Retention.limit_comparison_stmt := Retention.limit_comparison
#print axioms Retention.limit_comparison

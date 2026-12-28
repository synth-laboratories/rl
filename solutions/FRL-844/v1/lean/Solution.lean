import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Reliability
noncomputable section
open Set
def spread (r : ℝ) : ℝ := Real.sqrt (1-r^2)
def gap (r d e : ℝ) : ℝ := r * d - spread r * e

theorem spread_decreases (r s : ℝ) (hr : 0 ≤ r) (hs : r ≤ s) :
    spread s ≤ spread r := by
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem endpoint_bound (l r h d e z : ℝ) (hl : 0 ≤ l) (hr : l ≤ r)
    (hh : r ≤ h) (hz : 0 ≤ z) (he : 0 < d → 0 ≤ e)
    (h1 : gap l d e ≤ z) (h2 : gap h d e ≤ z) :
    gap r d e ≤ z := by
  have hp := hl.trans hr
  unfold gap at *
  rcases lt_or_ge 0 d with hd|hd
  · linarith [mul_le_mul_of_nonneg_right hh hd.le,
      mul_le_mul_of_nonneg_right (spread_decreases r h hp hh) (he hd)]
  · rcases le_total 0 e with hu|hu
    · have hsp : 0 ≤ spread r := Real.sqrt_nonneg _
      linarith [mul_nonpos_of_nonneg_of_nonpos hp hd, mul_nonneg hsp hu]
    · linarith [mul_le_mul_of_nonpos_right hr hd,
        mul_le_mul_of_nonpos_right (spread_decreases l r hl hr) hu]

theorem dominate_gap (r x y b c v t : ℝ) (hr : 0 ≤ r)
    (ha : x ≤ y) (hb : c ≤ b) :
    gap r (v-y) (t-c) ≤ gap r (v-x) (t-b) := by
  have hs : 0 ≤ spread r := Real.sqrt_nonneg _
  unfold gap
  linarith [mul_le_mul_of_nonneg_left ha hr, mul_le_mul_of_nonneg_left hb hs]

theorem efficient {X : Type} [TopologicalSpace X] (K : Set X)
    (a b : X → ℝ) (hk : IsCompact K) (ha : Continuous a) (hb : Continuous b)
    (x : X) (hx : x ∈ K) :
    ∃ u ∈ K, a x ≤ a u ∧ b u ≤ b x ∧ ∀ y ∈ K, a u < a y → b u ≤ b y := by
  let T : Set X := (K ∩ {y | a x ≤ a y}) ∩ {y | b y ≤ b x}
  have hc : IsCompact T :=
    (hk.inter_right (isClosed_le continuous_const ha)).inter_right
      (isClosed_le hb continuous_const)
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn ⟨x, ⟨⟨hx, show a x ≤ a x from le_rfl⟩, show b x ≤ b x from le_rfl⟩⟩
    (ha.sub hb).continuousOn
  have hu1 : a x ≤ a u := hu.1.2
  have hu2 : b u ≤ b x := hu.2
  refine ⟨u, hu.1.1, hu1, hu2, ?_⟩
  intro y hy h
  by_contra! hn
  have hy' : y ∈ T := ⟨⟨hy, hu1.trans h.le⟩, hn.le.trans hu2⟩
  have hv : a y - b y ≤ a u - b u := hm hy'
  linarith

def cap {X : Type} (K : Set X) (a b : X → ℝ) (x : X) (r z : ℝ) : Prop :=
  ∀ y ∈ K, gap r (a y - a x) (b y - b x) ≤ z

theorem endpoints {X : Type} [TopologicalSpace X] (K : Set X)
    (a b : X → ℝ) (hk : IsCompact K) (ha : Continuous a) (hb : Continuous b)
    (l h z : ℝ) (hl : 0 ≤ l) (hh : l ≤ h) :
    (∃ x ∈ K, cap K a b x l z ∧ cap K a b x h z) ↔
    (∃ x ∈ K, ∀ r ∈ Icc l h, cap K a b x r z) := by
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    obtain ⟨u, hu, hu1, hu2, he⟩ := efficient K a b hk ha hb x hx
    have hz : 0 ≤ z := by simpa [gap] using h1 x hx
    refine ⟨u, hu, ?_⟩
    intro r hr y hy
    apply endpoint_bound l r h _ _ z hl hr.1 hr.2 hz
    · exact fun h => sub_nonneg.mpr (he y hy (sub_pos.mp h))
    · exact (dominate_gap l _ _ _ _ _ _ hl hu1 hu2).trans (h1 y hy)
    · exact (dominate_gap h _ _ _ _ _ _ (hl.trans hh) hu1 hu2).trans (h2 y hy)
  · rintro ⟨x, hx, hr⟩
    exact ⟨x, hx, hr l ⟨le_rfl, hh⟩, hr h ⟨hh, le_rfl⟩⟩

def shortfall (H β : ℝ → ℝ) (r v : ℝ) : ℝ := H r - gap r v (β v)

theorem negative_increases (H β : ℝ → ℝ) (r v x : ℝ)
    (hr : r ≤ 0) (hx : v ≤ x) (hb : β v ≤ β x) :
    shortfall H β r v ≤ shortfall H β r x := by
  unfold shortfall gap
  have hn : 0 ≤ spread r := Real.sqrt_nonneg _
  linarith [mul_le_mul_of_nonpos_left hx hr, mul_le_mul_of_nonneg_left hb hn]

theorem crossing (R L : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hr : ContinuousOn R (Icc 0 t)) (hl : ContinuousOn L (Icc 0 t))
    (h0 : L 0 ≤ R 0) (h1 : R t ≤ L t) :
    ∃ u ∈ Icc 0 t, L u = R u := by
  obtain ⟨u, hu, hz⟩ := intermediate_value_Icc ht (hl.sub hr)
    (show (0 : ℝ) ∈ Icc (L 0 - R 0) (L t - R t) from
      ⟨sub_nonpos.mpr h0, sub_nonneg.mpr h1⟩)
  exact ⟨u, hu, sub_eq_zero.mp hz⟩

-- A profile uses the minimum residual attainable at each proxy mean.
def benchmark (J : Set ℝ) (H β : ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ y ∈ J, gap r y (β y) ≤ H r) ∧ ∃ y ∈ J, H r = gap r y (β y)

theorem two_scenarios (J : Set ℝ) (H β L : ℝ → ℝ) (l h t : ℝ)
    (hl : l ≤ 0) (hh : 0 ≤ h) (ht : 0 ≤ t) (hj : Icc 0 t ⊆ J)
    (hmax : ∀ r ∈ Icc 0 h, benchmark J H β r)
    (hb : ∀ v ∈ J, ∀ x ∈ J, 0 ≤ v → v ≤ x → β v ≤ β x)
    (hfall : ∀ v ∈ J, ∀ x ∈ J, x ≤ v → v ≤ t →
      shortfall H β h v ≤ shortfall H β h x)
    (hcont : ContinuousOn (shortfall H β h) (Icc 0 t))
    (hlc : ContinuousOn L (Icc 0 t)) (h0 : L 0 ≤ shortfall H β h 0)
    (htop : shortfall H β h t ≤ L t)
    (hleft : ∀ v ∈ Icc 0 t, (∀ r ∈ Icc l 0, shortfall H β r v ≤ L v) ∧
      ∃ s ∈ Icc l 0, L v = shortfall H β s v) :
    ∃ u ∈ Icc 0 t, ∃ s ∈ Icc l 0,
      shortfall H β s u = shortfall H β h u ∧
      (∀ r ∈ Icc l h, shortfall H β r u ≤ shortfall H β h u) ∧
      ∀ x ∈ J, shortfall H β h u ≤ max (shortfall H β h x) (shortfall H β s x) := by
  obtain ⟨u, hu, he⟩ := crossing _ _ _ ht hcont hlc h0 htop
  have hj' := hj hu
  obtain ⟨hrest, s, hs, heq⟩ := hleft u hu
  refine ⟨u, hu, s, hs, heq.symm.trans he, ?_, ?_⟩
  · intro r hr
    rcases le_total r 0 with hneg|hpos
    · exact (hrest r ⟨hr.1, hneg⟩).trans he.le
    obtain ⟨y, hy, hym⟩ := (hmax r ⟨hpos, hr.2⟩).2
    have hyh := (hmax h ⟨hh, le_rfl⟩).1 y hy
    have hy0 := (hmax 0 ⟨le_rfl, hh⟩).1 y hy
    have hhu := (hmax h ⟨hh, le_rfl⟩).1 u hj'
    have hh0 := (hrest 0 ⟨hl, le_rfl⟩).trans he.le
    have hg : shortfall H β r u = gap r (y-u) (β y-β u) := by
      unfold shortfall
      rw [hym]
      unfold gap
      ring
    rw [hg]
    apply endpoint_bound 0 r h _ _ _ le_rfl hpos hr.2 (sub_nonneg.mpr hhu)
    · exact fun e => sub_nonneg.mpr (hb u hj' y hy hu.1 (sub_pos.mp e).le)
    · unfold shortfall gap at *
      linarith
    · unfold shortfall gap at *
      linarith
  · intro x hx
    rcases le_total x u with hle|hle
    · exact le_max_of_le_left (hfall u hj' x hx hle hu.2)
    · rw [← he, heq]
      exact le_max_of_le_right (negative_increases H β s u x hs.2 hle
        (hb u hj' x hx hu.1 hle))

-- The two-step counterexample is scaled by V times the proxy coefficient.
def tent (r s p : ℝ) : ℝ := r * (p - 7/64) - s * |p - 7/64|

theorem tent_vertices (r s y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 1) :
    tent r s y ≤ max (tent r s 0) (max (tent r s (7 / 64)) (tent r s 1)) := by
  unfold tent
  rw [abs_of_nonpos (by norm_num : (0:ℝ) - 7 / 64 ≤ 0), sub_self, abs_zero,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 7 / 64)]
  rcases le_total y (7 / 64) with hs|hs
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    rcases le_total (r+s) 0 with hl|hl
    · exact le_max_of_le_left (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hl hy])
    · exact le_max_of_le_right (le_max_of_le_left (by nlinarith))
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    rcases le_total (r-s) 0 with hl|hl
    · exact le_max_of_le_right (le_max_of_le_left (by nlinarith))
    · exact le_max_of_le_right (le_max_of_le_right (by nlinarith))

theorem circle_linear (a b c r s : ℝ) (hc : 0 ≤ c)
    (h : a^2 + b^2 ≤ c^2) (he : r^2+s^2 = 1) :
    a*r+b*s ≤ c := by
  have hiss : (a*r+b*s)^2+(a*s-b*r)^2 = a^2+b^2 := by
    linear_combination (a^2+b^2)*he
  by_contra! hn
  nlinarith [sq_nonneg (a*s-b*r)]

theorem signed_upper (r s y : ℝ) (hs : 0 ≤ s) (he : r^2+s^2 = 1)
    (hy : 0 ≤ y) (hu : y ≤ 1) :
    tent r s y - tent r s (15/32) ≤ 17/32 := by
  rw [sub_le_iff_le_add]
  apply le_trans (tent_vertices r s y hy hu)
  have h1 := circle_linear (-15) 8 17 r s (by norm_num) (by norm_num) he
  have h2 := circle_linear (-23) 23 34 r s (by norm_num) (by norm_num) he
  have h3 := circle_linear 1 0 1 r s (by norm_num) (by norm_num) he
  unfold tent
  refine max_le ?_ (max_le ?_ ?_) <;> norm_num <;> linarith

theorem signed_lower (p : ℝ) (hne : p ≠ 15/32) :
    ∃ r s y : ℝ, 0 ≤ s ∧ r^2+s^2=1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      17/32 < tent r s y - tent r s p := by
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨1, 0, 1, le_rfl, by norm_num, by norm_num, le_rfl, ?_⟩
    unfold tent
    norm_num
    linarith
  · refine ⟨-15/17, 8/17, 0, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
    unfold tent
    rw [abs_of_nonneg (show 0 ≤ p - 7/64 by linarith)]
    norm_num
    linarith

theorem signed_unique (p : ℝ) :
    (∀ r s y : ℝ, 0 ≤ s → r^2+s^2 = 1 → 0 ≤ y → y ≤ 1 →
     tent r s y - tent r s p ≤ 17/32) ↔ p = 15/32 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨r,s,y,hs,he,hy,hu,hg⟩ := signed_lower p hn
    exact (not_lt_of_ge (h r s y hs he hy hu)) hg
  · intro hp r s y hs he hy hu
    rw [hp]
    exact signed_upper r s y hs he hy hu

theorem endpoint_only (p : ℝ) :
    max (tent (-1) 0 0 - tent (-1) 0 p) (tent 1 0 1 - tent 1 0 p) ≤ 1/2 ↔ p = 1/2 := by
  rw [max_le_iff]
  unfold tent
  norm_num
  constructor
  · rintro ⟨hl, hr⟩
    linarith
  · intro hp
    constructor <;> linarith

-- Collision means and score directions on a finite supported alphabet.
def mean {I : Type} [Fintype I] (x g : I → ℝ) := ∑ i, x i * g i

def resid {I : Type} [Fintype I] (b x g : I → ℝ) (i : I) : ℝ :=
  x i / b i - 1 - mean x g * g i

def square {I : Type} [Fintype I] (b x g : I → ℝ) : ℝ :=
  ∑ i, b i * resid b x g i ^ 2

def conditional {I : Type} [DecidableEq I] [Fintype I]
    (b x g : I → ℝ) (i : I) : ℝ :=
  ∑ j, x j * ((if j = i then (1 / b i) else 0) - 1 - g i * g j)

theorem collision_conditional {I : Type} [DecidableEq I] [Fintype I]
    (b x g : I → ℝ) (i : I) (hx : ∑ j, x j = 1) :
    conditional b x g i = resid b x g i := by
  have hu : (∑ j, x j * (if j = i then (1 / b i) else 0)) = x i / b i := by
    simp [mul_ite, div_eq_mul_inv]
  have hg : (∑ j, x j * (g i * g j)) = mean x g * g i := by
    unfold mean
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold conditional resid
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hu, hg, hx]

theorem residual_center {I : Type} [Fintype I] (b x g : I → ℝ)
    (hp : ∀ i, 0 < b i) (hb : ∑ i, b i = 1)
    (hx : ∑ i, x i = 1) (hg : mean b g = 0) :
    mean b (resid b x g) = 0 := by
  have h (i : I) : b i * resid b x g i = x i - b i - mean x g * (b i * g i) := by
    unfold resid
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hp i).ne']
    ring
  unfold mean at hg
  unfold mean
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hb, hx, hg]
  ring

theorem residual_orthogonal {I : Type} [Fintype I] (b x g : I → ℝ)
    (hp : ∀ i, 0 < b i) (hg : mean b g = 0) (hv : ∑ i, b i * g i ^ 2 = 1) :
    (∑ i, b i * resid b x g i * g i) = 0 := by
  have h (i : I) : b i * resid b x g i * g i =
      x i * g i - b i * g i - mean x g * (b i * g i ^ 2) := by
    unfold resid
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hp i).ne']
    ring
  unfold mean at hg
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hg, hv, mul_one, sub_zero]
  exact sub_self _

theorem collision_mean {I : Type} [DecidableEq I] [Fintype I] (b x g : I → ℝ)
    (hp : ∀ i, 0 < b i) (hb : ∑ i, b i = 1)
    (hx : ∑ i, x i = 1) (hg : mean b g = 0) (hv : ∑ i, b i * g i ^ 2 = 1) :
    mean x (conditional b x g) = square b x g := by
  have h (i : I) : x i * conditional b x g i =
     b i * resid b x g i ^ 2 + b i * resid b x g i +
       mean x g * (b i * resid b x g i * g i) := by
    rw [collision_conditional b x g i hx]
    have he : b i * resid b x g i = x i - b i - mean x g * (b i * g i) := by
      unfold resid
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hp i).ne']
      ring
    linear_combination -(resid b x g i) * he
  have hc := residual_center b x g hp hb hx hg
  unfold mean at hc
  unfold mean square
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hc,
    residual_orthogonal b x g hp hg hv, mul_zero, add_zero]

def deltaResid {I : Type} [Fintype I] (b v g : I → ℝ) (i : I) :=
  v i / b i - mean v g * g i

theorem residual_line {I : Type} [Fintype I] (b x v g : I → ℝ) (s : ℝ) (i : I) :
    resid b (fun j => x j + s * v j) g i =
      resid b x g i + s * deltaResid b v g i := by
  have hm : mean (fun j => x j + s * v j) g = mean x g + s * mean v g := by
    unfold mean
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  unfold resid deltaResid
  rw [hm, add_div]
  ring

theorem collision_direction {I : Type} [DecidableEq I] [Fintype I] (b x v g : I → ℝ)
    (s : ℝ) (hp : ∀ i, 0 < b i) (hx : ∑ i, x i = 1)
    (hg : mean b g = 0) (hv : ∑ i, b i * g i ^ 2 = 1) :
    square b (fun j => x j + s * v j) g = square b x g +
      2*s * mean v (conditional b x g) +
      s^2 * (∑ i, b i * deltaResid b v g i ^ 2) := by
  have h (i : I) :
      b i * resid b (fun j => x j + s * v j) g i ^ 2 =
      b i * resid b x g i ^ 2 + 2*s*(v i * conditional b x g i) +
        s^2*(b i * deltaResid b v g i ^ 2) -
        2*s*mean v g * (b i * resid b x g i * g i) := by
    rw [residual_line, collision_conditional b x g i hx]
    unfold deltaResid
    have hn := (hp i).ne'
    field_simp
    ring
  unfold square mean
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    residual_orthogonal b x g hp hg hv, mul_zero, sub_zero]

-- Antithetic splitting removes the linear fluctuation of an inverse square root.
theorem cancellation (x y fmid fx fy c : ℝ) :
    fmid - (fx + fy) / 2 =
      -((fx - fmid - c * (x - (x+y)/2)) +
        (fy - fmid - c * (y - (x+y)/2))) / 2 := by
  ring

theorem residual_barrier (z p θ : ℝ) :
    2 * ((θ/2)^2/(1/8)) + 2 * (((z*(2*p-1) + θ)/2)^2/(1/4)) =
      4 * θ^2 + 2 * (z*(2*p-1) + θ)^2 := by
  ring

theorem no_linear_square (c d : ℝ) :
    ¬ (∀ p : ℝ, 0 < p → p < 1 → (c * p + d)^2 = 2 * (1 + (2*p-1)^2)) := by
  intro h
  have h1 := h (1/4) (by norm_num) (by norm_num)
  have h2 := h (1/2) (by norm_num) (by norm_num)
  have h3 := h (3/4) (by norm_num) (by norm_num)
  have he : c * (c+2*d) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with hc|hc
  · subst c
    nlinarith
  · have hz : c/2+d = 0 := by linarith
    rw [mul_one_div, hz] at h2
    norm_num at h2

theorem cost_moment (δ m n : ℝ) (hh : 8 ≤ 2 * m * (16 * δ^2 * n))
    (hd : 0 < δ) : 1 / (4 * δ^2) ≤ m * n := by
  rw [div_le_iff₀ (by positivity)]
  linarith

end
open Set

-- Target comparisons and dependency checks.
example : ∀ (r s : ℝ) (_hr : 0 ≤ r) (_hs : r ≤ s), spread s ≤ spread r := FrontierRL.Reliability.spread_decreases
#print axioms FrontierRL.Reliability.spread_decreases
example : ∀ (l r h d e z : ℝ) (_hl : 0 ≤ l) (_hr : l ≤ r) (_hh : r ≤ h) (_hz : 0 ≤ z) (_he : 0 < d → 0 ≤ e) (_h1 : gap l d e ≤ z) (_h2 : gap h d e ≤ z), gap r d e ≤ z := FrontierRL.Reliability.endpoint_bound
#print axioms FrontierRL.Reliability.endpoint_bound
example : ∀ (r x y b c v t : ℝ) (_hr : 0 ≤ r) (_ha : x ≤ y) (_hb : c ≤ b), gap r (v-y) (t-c) ≤ gap r (v-x) (t-b) := FrontierRL.Reliability.dominate_gap
#print axioms FrontierRL.Reliability.dominate_gap
example : ∀ {X : Type} [TopologicalSpace X] (K : Set X) (a b : X → ℝ) (_hk : IsCompact K) (_ha : Continuous a) (_hb : Continuous b) (x : X) (_hx : x ∈ K), ∃ u ∈ K, a x ≤ a u ∧ b u ≤ b x ∧ ∀ y ∈ K, a u < a y → b u ≤ b y := FrontierRL.Reliability.efficient
#print axioms FrontierRL.Reliability.efficient
example : ∀ {X : Type} [TopologicalSpace X] (K : Set X) (a b : X → ℝ) (_hk : IsCompact K) (_ha : Continuous a) (_hb : Continuous b) (l h z : ℝ) (_hl : 0 ≤ l) (_hh : l ≤ h), (∃ x ∈ K, cap K a b x l z ∧ cap K a b x h z) ↔ (∃ x ∈ K, ∀ r ∈ Icc l h, cap K a b x r z) := FrontierRL.Reliability.endpoints
#print axioms FrontierRL.Reliability.endpoints
example : ∀ (H β : ℝ → ℝ) (r v x : ℝ) (_hr : r ≤ 0) (_hx : v ≤ x) (_hb : β v ≤ β x), shortfall H β r v ≤ shortfall H β r x := FrontierRL.Reliability.negative_increases
#print axioms FrontierRL.Reliability.negative_increases
example : ∀ (R L : ℝ → ℝ) (t : ℝ) (_ht : 0 ≤ t) (_hr : ContinuousOn R (Icc 0 t)) (_hl : ContinuousOn L (Icc 0 t)) (_h0 : L 0 ≤ R 0) (_h1 : R t ≤ L t), ∃ u ∈ Icc 0 t, L u = R u := FrontierRL.Reliability.crossing
#print axioms FrontierRL.Reliability.crossing
example : ∀ (J : Set ℝ) (H β L : ℝ → ℝ) (l h t : ℝ) (_hl : l ≤ 0) (_hh : 0 ≤ h) (_ht : 0 ≤ t) (_hj : Icc 0 t ⊆ J) (_hmax : ∀ r ∈ Icc 0 h, benchmark J H β r) (_hb : ∀ v ∈ J, ∀ x ∈ J, 0 ≤ v → v ≤ x → β v ≤ β x) (_hfall : ∀ v ∈ J, ∀ x ∈ J, x ≤ v → v ≤ t → shortfall H β h v ≤ shortfall H β h x) (_hcont : ContinuousOn (shortfall H β h) (Icc 0 t)) (_hlc : ContinuousOn L (Icc 0 t)) (_h0 : L 0 ≤ shortfall H β h 0) (_htop : shortfall H β h t ≤ L t) (_hleft : ∀ v ∈ Icc 0 t, (∀ r ∈ Icc l 0, shortfall H β r v ≤ L v) ∧ ∃ s ∈ Icc l 0, L v = shortfall H β s v), ∃ u ∈ Icc 0 t, ∃ s ∈ Icc l 0, shortfall H β s u = shortfall H β h u ∧ (∀ r ∈ Icc l h, shortfall H β r u ≤ shortfall H β h u) ∧ ∀ x ∈ J, shortfall H β h u ≤ max (shortfall H β h x) (shortfall H β s x) := FrontierRL.Reliability.two_scenarios
#print axioms FrontierRL.Reliability.two_scenarios
example : ∀ (r s y : ℝ) (_hy : 0 ≤ y) (_hu : y ≤ 1), tent r s y ≤ max (tent r s 0) (max (tent r s (7 / 64)) (tent r s 1)) := FrontierRL.Reliability.tent_vertices
#print axioms FrontierRL.Reliability.tent_vertices
example : ∀ (a b c r s : ℝ) (_hc : 0 ≤ c) (_h : a^2 + b^2 ≤ c^2) (_he : r^2+s^2 = 1), a*r+b*s ≤ c := FrontierRL.Reliability.circle_linear
#print axioms FrontierRL.Reliability.circle_linear
example : ∀ (r s y : ℝ) (_hs : 0 ≤ s) (_he : r^2+s^2 = 1) (_hy : 0 ≤ y) (_hu : y ≤ 1), tent r s y - tent r s (15/32) ≤ 17/32 := FrontierRL.Reliability.signed_upper
#print axioms FrontierRL.Reliability.signed_upper
example : ∀ (p : ℝ) (_hne : p ≠ 15/32), ∃ r s y : ℝ, 0 ≤ s ∧ r^2+s^2=1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 17/32 < tent r s y - tent r s p := FrontierRL.Reliability.signed_lower
#print axioms FrontierRL.Reliability.signed_lower
example : ∀ (p : ℝ), (∀ r s y : ℝ, 0 ≤ s → r^2+s^2 = 1 → 0 ≤ y → y ≤ 1 → tent r s y - tent r s p ≤ 17/32) ↔ p = 15/32 := FrontierRL.Reliability.signed_unique
#print axioms FrontierRL.Reliability.signed_unique
example : ∀ (p : ℝ), max (tent (-1) 0 0 - tent (-1) 0 p) (tent 1 0 1 - tent 1 0 p) ≤ 1/2 ↔ p = 1/2 := FrontierRL.Reliability.endpoint_only
#print axioms FrontierRL.Reliability.endpoint_only
example : ∀ {I : Type} [DecidableEq I] [Fintype I] (b x g : I → ℝ) (i : I) (_hx : ∑ j, x j = 1), conditional b x g i = resid b x g i := FrontierRL.Reliability.collision_conditional
#print axioms FrontierRL.Reliability.collision_conditional
example : ∀ {I : Type} [Fintype I] (b x g : I → ℝ) (_hp : ∀ i, 0 < b i) (_hb : ∑ i, b i = 1) (_hx : ∑ i, x i = 1) (_hg : mean b g = 0), mean b (resid b x g) = 0 := FrontierRL.Reliability.residual_center
#print axioms FrontierRL.Reliability.residual_center
example : ∀ {I : Type} [Fintype I] (b x g : I → ℝ) (_hp : ∀ i, 0 < b i) (_hg : mean b g = 0) (_hv : ∑ i, b i * g i ^ 2 = 1), (∑ i, b i * resid b x g i * g i) = 0 := FrontierRL.Reliability.residual_orthogonal
#print axioms FrontierRL.Reliability.residual_orthogonal
example : ∀ {I : Type} [DecidableEq I] [Fintype I] (b x g : I → ℝ) (_hp : ∀ i, 0 < b i) (_hb : ∑ i, b i = 1) (_hx : ∑ i, x i = 1) (_hg : mean b g = 0) (_hv : ∑ i, b i * g i ^ 2 = 1), mean x (conditional b x g) = square b x g := FrontierRL.Reliability.collision_mean
#print axioms FrontierRL.Reliability.collision_mean
example : ∀ {I : Type} [Fintype I] (b x v g : I → ℝ) (s : ℝ) (i : I), resid b (fun j => x j + s * v j) g i = resid b x g i + s * deltaResid b v g i := FrontierRL.Reliability.residual_line
#print axioms FrontierRL.Reliability.residual_line
example : ∀ {I : Type} [DecidableEq I] [Fintype I] (b x v g : I → ℝ) (s : ℝ) (_hp : ∀ i, 0 < b i) (_hx : ∑ i, x i = 1) (_hg : mean b g = 0) (_hv : ∑ i, b i * g i ^ 2 = 1), square b (fun j => x j + s * v j) g = square b x g + 2*s * mean v (conditional b x g) + s^2 * (∑ i, b i * deltaResid b v g i ^ 2) := FrontierRL.Reliability.collision_direction
#print axioms FrontierRL.Reliability.collision_direction
example : ∀ (x y fmid fx fy c : ℝ), fmid - (fx + fy) / 2 = -((fx - fmid - c * (x - (x+y)/2)) + (fy - fmid - c * (y - (x+y)/2))) / 2 := FrontierRL.Reliability.cancellation
#print axioms FrontierRL.Reliability.cancellation
example : ∀ (z p θ : ℝ), 2 * ((θ/2)^2/(1/8)) + 2 * (((z*(2*p-1) + θ)/2)^2/(1/4)) = 4 * θ^2 + 2 * (z*(2*p-1) + θ)^2 := FrontierRL.Reliability.residual_barrier
#print axioms FrontierRL.Reliability.residual_barrier
example : ∀ (c d : ℝ), ¬ (∀ p : ℝ, 0 < p → p < 1 → (c * p + d)^2 = 2 * (1 + (2*p-1)^2)) := FrontierRL.Reliability.no_linear_square
#print axioms FrontierRL.Reliability.no_linear_square
example : ∀ (δ m n : ℝ) (_hh : 8 ≤ 2 * m * (16 * δ^2 * n)) (_hd : 0 < δ), 1 / (4 * δ^2) ≤ m * n := FrontierRL.Reliability.cost_moment
#print axioms FrontierRL.Reliability.cost_moment

end FrontierRL.Reliability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Conditional prediction and sampling

A feedback pair consists of a positive anchor and a strict extension.
The forecaster, cap and stopping rules are specified in the manuscript.
The trial algebra below admits arbitrary finite branching, zero subtrees
and an immediate witness following a successful low-ratio reset.
-/

open Finset
open scoped BigOperators

namespace ConditionalSampling

noncomputable section

def witness_stmt : Prop :=
  ∀ (R κ M p h t g q : ℝ), 0 < R → 0 ≤ κ → 0 ≤ q → 0 < p → 0 ≤ h →
    p ≤ R*h → g ≤ R*t → κ*R^2 ≤ M → M*h*q < g → κ*q < t/p

theorem witness : witness_stmt := by
  intro R κ M p h t g q hr hk hq hp hh ha hb hm hbad
  rw [lt_div_iff₀ hp]
  have hu := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ R * κ * q by positivity)
  have hv := mul_le_mul_of_nonneg_right hm (mul_nonneg hh hq)
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith

/-- Strict one-sided filtering on extension conditionals. -/
def halving_stmt : Prop :=
  ∀ {I : Type} (S : Finset I) (x : I → ℝ) (j : I) (q : ℝ),
    j ∈ S → (∀ i ∈ S, 0 ≤ x i) → (∑ i ∈ S, x i) = S.card*q → 2*q < x j →
    let V := S.filter (fun i => 2*q < x i)
    j ∈ V ∧ 2*V.card < S.card

theorem halving : halving_stmt := by
  intro I S x j q hj hx hmean hq V
  have hv : j ∈ V := mem_filter.mpr ⟨hj, hq⟩
  have hlt : (∑ _i ∈ V, 2*q) < ∑ i ∈ V, x i :=
    sum_lt_sum_of_nonempty ⟨j,hv⟩ (fun _ hi => (mem_filter.mp hi).2)
  have hle : (∑ i ∈ V, x i) ≤ ∑ i ∈ S, x i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => hx i hi)
  have hpos : 0 < q := by
    by_contra! h
    have hz : (∑ i ∈ S, x i) ≤ 0 :=
      hmean.le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
    have hj' := (single_le_sum hx hj).trans hz
    have ha : (∑ i ∈ S, x i) = 0 := le_antisymm hz (sum_nonneg hx)
    have hb : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨j,hj⟩).ne'
    have hc := (mul_eq_zero.mp (hmean.symm.trans ha)).resolve_left hb
    linarith
  have hu := hlt.trans_le (hle.trans hmean.le)
  rw [sum_const, nsmul_eq_mul] at hu
  have hr : (2:ℝ)*V.card < S.card := by
    apply lt_of_mul_lt_mul_right _ hpos.le
    linarith
  exact ⟨hv, by exact_mod_cast hr⟩

def feedback_count_stmt : Prop :=
  ∀ (s : ℕ → ℕ) (j : ℕ), (∀ i < j, 2*s (i+1) ≤ s i) → 0 < s j → 2^j ≤ s 0

theorem feedback_count : feedback_count_stmt := by
  intro s j h hj
  have hu : ∀ k ≤ j, 2^k * s k ≤ s 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (h k hk)).trans (ih (Nat.le_of_succ_le hk))
  exact (Nat.le_mul_of_pos_right _ hj).trans (hu j le_rfl)

def cover_conditional_stmt : Prop :=
  ∀ (p t q u α : ℝ), 0 < α → 0 < p → 0 < q → 0 ≤ u →
    t ≤ α*u → q ≤ α*p → t/p ≤ α^2*(u/q)

theorem cover_conditional : cover_conditional_stmt := by
  intro p t q u α ha hp hq hu ht hb
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ hq
  have h := mul_le_mul ht hb hq.le (by positivity)
  convert h using 1
  field_simp

def log_mistake_bound_stmt : Prop :=
  ∀ (j : ℕ) (κ : ℝ) (p q : ℕ → ℝ), 0 < κ →
    (∀ i < j, 0 < q i ∧ κ * q i < p i) →
    (∑ i ∈ range j, Real.log (p i / q i)) ≤ j * Real.log κ → j = 0

theorem log_mistake_bound : log_mistake_bound_stmt := by
  intro j κ p q hk h hr
  by_contra hj
  have hu : (∑ _i ∈ range j, Real.log κ) < ∑ i ∈ range j, Real.log (p i / q i) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hj)
    intro i hi
    obtain ⟨hq,hp⟩ := h i (mem_range.mp hi)
    exact Real.log_lt_log hk ((lt_div_iff₀ hq).mpr hp)
  rw [sum_const, card_range, nsmul_eq_mul] at hu
  exact hu.not_ge hr

/-! ## Exact trial law, with interior resets and zero cylinders

The variable a is the incoming mass h(anchor) q(node | anchor).
It is scaled by the original popped prefix mass, so child sums are
taken after the possible low-ratio survival. The masses t and e are
for the whole cylinder and its intersection with a fixed leaf event.
The last four real fields are conditional expected emitted weight,
emitted event weight, emitted depth weight, and inspection count.
-/

structure Record where
  a : ℝ
  t : ℝ
  e : ℝ
  mass : ℝ
  event : ℝ
  depth : ℝ
  cost : ℝ
  expanded : Bool

def kept (a h : ℝ) := if h < a / 2 then h else a

lemma kept_properties {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    0 < kept a h ∧ kept a h ≤ 2*h ∧ kept a h ≤ a := by
  unfold kept
  split <;> constructor
  · exact hh
  · constructor <;> linarith
  · exact ha
  · constructor <;> linarith

def stop (M : ℝ) (n : ℕ) (a h t e : ℝ) : Record :=
  ⟨a,t,e, h/(M*a)*(t/h), h/(M*a)*(e/h), h/(M*a)*(n*t/h),
    if n = 0 then 0 else kept a h/a, false⟩

def recurse {b : ℕ} (a h : ℝ) (f : Fin b → Record) (X : Record → ℝ) :=
  kept a h / a * ∑ i, (f i).a / kept a h * X (f i)

def branch {b : ℕ} (a h : ℝ) (f : Fin b → Record) : Record :=
  ⟨a, ∑ i, (f i).t, ∑ i, (f i).e, recurse a h f Record.mass,
    recurse a h f Record.event, recurse a h f Record.depth,
    kept a h / a + recurse a h f Record.cost, true⟩

/-- A branch with no incoming proposal may be omitted only when its
target mass is zero. The nonzero stopping rule permits the survival
test and a sibling stop at the very same node. -/
inductive Trial (R M : ℝ) : ℕ → Record → Prop where
  | dead (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
      Trial R M n ⟨a,0,0,0,0,0,0,false⟩
  | endpoint (n : ℕ) (a h t e : ℝ)
      (ha : 0 < a) (hh : 0 < h) (he : 0 ≤ e) (ht : e ≤ t)
      (upper : h ≤ R*t) (lower : t ≤ R*h) (guard : h ≤ M*a) :
      Trial R M n (stop M n a h t e)
  | splitNode (n b : ℕ) (a h : ℝ) (f : Fin b → Record)
      (ha : 0 < a) (hh : 0 < h) (upper : h ≤ R*∑ i, (f i).t)
      (lower : (∑ i, (f i).t) ≤ R*h) (guard : h ≤ M*a)
      (children : (∑ i, (f i).a) = kept a h)
      (valid : ∀ i, Trial R M n (f i)) : Trial R M (n+1) (branch a h f)

def saving (M : ℝ) (n : ℕ) (z : Record) :=
  (n : ℝ)*z.t - M*z.a*z.depth

structure Invariant (R M : ℝ) (n : ℕ) (z : Record) : Prop where
  pos : 0 ≤ z.t
  total : M*z.a*z.mass = z.t
  subevent : M*z.a*z.event = z.e
  descent : 0 ≤ saving M n z
  progress : z.expanded = true → z.t ≤ saving M n z
  queries : z.a*z.cost ≤ 2*R*(saving M n z + z.t)

lemma weighted_recurse {b : ℕ} {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (f : Fin b → Record) (X : Record → ℝ) :
    a * recurse a h f X = ∑ i, (f i).a * X (f i) := by
  have hk := (kept_properties ha hh).1
  unfold recurse
  rw [← mul_assoc, mul_sum]
  apply sum_congr rfl
  intro i _
  field_simp

lemma scaled_recurse {b : ℕ} {a h : ℝ} (M : ℝ) (ha : 0 < a) (hh : 0 < h)
    (f : Fin b → Record) (X : Record → ℝ) :
    M*a*recurse a h f X = ∑ i, M*(f i).a * X (f i) := by
  rw [mul_assoc, weighted_recurse ha hh, mul_sum]
  simp only [mul_assoc]

lemma split_saving {a h : ℝ} (M : ℝ) {b : ℕ} (n : ℕ) (f : Fin b → Record)
    (ha : 0 < a) (hh : 0 < h) :
    saving M (n+1) (branch a h f) = (∑ i, (f i).t) + ∑ i, saving M n (f i) := by
  simp only [saving, branch, Nat.cast_add, Nat.cast_one, scaled_recurse M ha hh]
  rw [add_mul, one_mul, mul_sum, sum_sub_distrib]
  ring

def trial_invariant_stmt : Prop :=
  ∀ (R M : ℝ), 1 ≤ R → 0 < M →
    ∀ (n : ℕ) (z : Record), Trial R M n z → Invariant R M n z

theorem trial_invariant : trial_invariant_stmt := by
  intro R M hR hM n z h
  induction h with
  | dead n a _ =>
    constructor <;> simp [saving]
  | endpoint n a h t e ha hh he ht upper _ _ =>
    have ht0 := he.trans ht
    have hd : saving M n (stop M n a h t e) = 0 := by
      simp only [saving, stop]
      field_simp
      ring
    refine ⟨ht0, ?_, ?_, hd.ge, ?_, ?_⟩
    · simp only [stop]
      field_simp
    · simp only [stop]
      field_simp
    · simp [stop]
    · rw [hd]
      simp only [stop, zero_add]
      split
      · rw [mul_zero]
        exact mul_nonneg (by linarith) ht0
      · rw [mul_div_cancel₀ _ ha.ne']
        linarith [(kept_properties ha hh).2.1]
  | splitNode n b a h f ha hh upper _ _ _ _ ih =>
    have ht : 0 ≤ ∑ i, (f i).t := sum_nonneg fun i _ => (ih i).pos
    have hd : 0 ≤ ∑ i, saving M n (f i) := sum_nonneg fun i _ => (ih i).descent
    have he := split_saving M n f ha hh
    refine ⟨ht, ?_, ?_, he.ge.trans' (add_nonneg ht hd), ?_, ?_⟩
    · simp only [branch, scaled_recurse M ha hh]
      exact sum_congr rfl (fun i _ => (ih i).total)
    · simp only [branch, scaled_recurse M ha hh]
      exact sum_congr rfl (fun i _ => (ih i).subevent)
    · intro _
      rw [he]
      exact le_add_of_nonneg_right hd
    · have hc := sum_le_sum (s := univ) fun i _ => (ih i).queries
      rw [← mul_sum, sum_add_distrib] at hc
      have hl := (kept_properties ha hh).2.1
      rw [he]
      simp only [branch, mul_add a, weighted_recurse ha hh, mul_div_cancel₀ _ ha.ne']
      linarith

/-- At the root a = h(w). Preprocessing charges a single extra batch. -/
def root_drift_stmt : Prop :=
  ∀ (R M : ℝ) (n : ℕ) (z : Record), 1 ≤ R → 1 ≤ M → 0 < z.a →
    Trial R M n z → z.expanded = true → z.a ≤ R*z.t →
    M * z.mass = z.t/z.a ∧ M * z.event = z.e/z.a ∧
    1+M*z.cost ≤ (4*M+1)*R*((n : ℝ)*z.t/z.a - M*z.depth)

theorem root_drift : root_drift_stmt := by
  intro R M n z hR hM ha hz he ht
  have hf := trial_invariant R M hR (by linarith) n z hz
  have hm := hf.progress he
  have hu := hf.queries
  have hc := mul_le_mul_of_nonneg_left hm (show 0 ≤ R by linarith)
  have hy : z.a * z.cost ≤ 4 * R * saving M n z := by linarith
  have hb := mul_le_mul_of_nonneg_left hy (show 0 ≤ M by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff ha.ne']
    linarith [hf.total]
  · rw [eq_div_iff ha.ne']
    linarith [hf.subevent]
  · apply le_of_mul_le_mul_right _ ha
    rw [mul_assoc ((4*M+1)*R), sub_mul, div_mul_cancel₀ _ ha.ne']
    unfold saving at hc hb
    linarith

/-! ## Conditional exponential estimate (8)

Rows are the outcome probabilities for each trial in a frozen pop.
The product of row transforms is the transform under conditional
independence. Population and amortized query cost use different scores.
-/

lemma transform_majorant {R r x : ℝ} (hr : 0 ≤ r) (hu : 2*r*R ≤ 1)
    (hx : 0 ≤ x) (hb : x ≤ 2*R) :
    Real.exp (r*x) ≤ 1 + (r + 2*R*r^2)*x := by
  have ha : |r*x| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hr hx)]
    linarith [mul_le_mul_of_nonneg_left hb hr]
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ha)
  have hq := mul_le_mul_of_nonneg_left hb (show 0 ≤ r^2*x by positivity)
  linarith

def independent_transform_stmt : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (R r a b : ℝ) (p X : I → J → ℝ),
    1 ≤ R → 0 ≤ r → 2*r*R ≤ 1 → 0 ≤ a → b ≤ R →
    (∀ i j, 0 ≤ p i j) → (∀ i, ∑ j, p i j = 1) →
    (∀ i j, 0 ≤ X i j ∧ X i j ≤ 2*R) →
    a + (∑ i, ∑ j, p i j * X i j) ≤ b →
    Real.exp (r*(a-b)) * (∏ i, ∑ j, p i j * Real.exp (r*X i j))
      ≤ Real.exp (2*r^2*R^2)

theorem independent_transform : independent_transform_stmt := by
  intro I J fi fj R r a b p X hR hr hu ha hb hp hp1 hx h
  let C := r + 2*R*r^2
  have hR0 : 0 ≤ R := by linarith
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hi : ∀ i, (∑ j, p i j * Real.exp (r*X i j)) ≤
      Real.exp (C * ∑ j, p i j * X i j) := by
    intro i
    apply le_trans _ (Real.add_one_le_exp _)
    rw [← hp1 i, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hh := mul_le_mul_of_nonneg_left
      (transform_majorant hr hu (hx i j).1 (hx i j).2) (hp i j)
    dsimp [C]
    linarith
  have hu' : (∏ i, ∑ j, p i j * Real.exp (r*X i j)) ≤
      ∏ i, Real.exp (C * ∑ j, p i j * X i j) :=
    prod_le_prod (fun i _ => sum_nonneg (fun j _ =>
      mul_nonneg (hp i j) (Real.exp_pos _).le)) (fun i _ => hi i)
  apply (mul_le_mul_of_nonneg_left hu' (Real.exp_pos _).le).trans
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left h hc
  have h2 := mul_le_mul_of_nonneg_left (show b-a ≤ R by linarith)
    (show 0 ≤ 2*R*r^2 by positivity)
  dsimp [C] at h1 ⊢
  linarith

def iterate_transform_stmt : Prop :=
  ∀ (m : ℕ) (f : ℕ → ℝ) (c : ℝ), f 0 ≤ 1 →
    (∀ i < m, f (i+1) ≤ f i * Real.exp c) → f m ≤ Real.exp (m*c)

theorem iterate_transform : iterate_transform_stmt := by
  intro m f c h0 h
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have hu := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    apply (h m m.lt_succ_self).trans
    rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le

def population_size_stmt : Prop :=
  ∀ (R N L M H : ℝ), 0 ≤ R → 0 < N → 0 < L → 0 ≤ M → 0 ≤ H →
    16*R^2*L ≤ N → 4*R*Real.sqrt (M*H*L) ≤ N →
    8*R^2*(N+M*H)*L ≤ N^2

theorem population_size : population_size_stmt := by
  intro R N L M H hr hn hl hm hh h1 h2
  have h3 := pow_le_pow_left₀ (show 0 ≤ 4*R*Real.sqrt (M*H*L) by positivity) h2 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
  linarith [mul_le_mul_of_nonneg_left h1 hn.le]

def chernoff_parameters_stmt : Prop :=
  ∀ (R N T L : ℝ), 1 ≤ R → 0 < N → N ≤ T → 1 ≤ L →
    8*R^2*T*L ≤ N^2 →
    let r := N/(4*R^2*T)
    0 < r ∧ 2*r*R ≤ 1 ∧ 1 ≤ 2*N*r ∧ 2*r^2*R^2*T - r*N ≤ -L

theorem chernoff_parameters : chernoff_parameters_stmt := by
  intro R N T L hr hn ht hl h r
  have hR : 0 < R := by linarith
  have hT : 0 < T := hn.trans_le ht
  dsimp [r]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · field_simp
    nlinarith
  · field_simp
    linarith [sq_nonneg N, mul_le_mul_of_nonneg_left hl (show 0 ≤ R^2*T by positivity)]
  · field_simp
    linarith

/-- Both a cap probability and a clipping expectation are dominated by
the same exponential moment. No conditioning on completion cost. -/
def clipping_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p Y : I → ℝ) (r N C L : ℝ),
    (∀ i, 0 ≤ p i) → 0 < r → 0 < N → 1 ≤ 2*N*r → C-r*N ≤ -L →
    (∑ i, p i * Real.exp (r*(Y i-N))) ≤ Real.exp C →
    (∑ i, p i * (if 2*N < Y i then 1 else 0)) ≤ Real.exp (-L) ∧
    (∑ i, p i * (max 0 (Y i - 2*N)/(2*N))) ≤ Real.exp (-L)

theorem clipping : clipping_stmt := by
  intro I inst p Y r N C L hp hr hn hscale hcl hmgf
  have hu : (∑ i, p i * Real.exp (r*(Y i - 2*N))) ≤ Real.exp (-L) := by
    calc
      _ = (∑ i, p i * Real.exp (r*(Y i-N))) * Real.exp (-(r*N)) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp C * Real.exp (-(r*N)) :=
        mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
  constructor
  · apply le_trans _ hu
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    split
    · exact Real.one_le_exp_iff.mpr (mul_nonneg hr.le (by linarith))
    · exact (Real.exp_pos _).le
  · apply le_trans _ hu
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    rw [div_le_iff₀ (by positivity), max_le_iff]
    refine ⟨by positivity, ?_⟩
    by_cases h : Y i ≤ 2*N
    · exact (sub_nonpos.mpr h).trans (by positivity)
    · have hc := mul_le_mul_of_nonneg_right hscale (sub_nonneg.mpr (le_of_not_ge h))
      have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*(Y i - 2*N))) hn.le
      linarith

/-! ## Capping, corruption and identification -/

def normalized_tv_stmt : Prop :=
  ∀ (p a z D : ℝ), 0 < z → z + D = 1/2 → 0 ≤ D →
    0 ≤ a → a ≤ z → a ≤ p/2 → z-a ≤ (1-p)/2 →
    |a/z-p| ≤ 2*D

theorem normalized_tv : normalized_tv_stmt := by
  intro p a z D hz h hD ha hsub hlo hhi
  have h1 : 0 ≤ a/z := div_nonneg ha hz.le
  have h2 : a/z ≤ 1 := (div_le_iff₀ hz).mpr (by linarith)
  have he : a/z-p = 2*D*(a/z) - 2*(p/2-a) := by
    have hh := congrArg (fun t : ℝ => t * (a/z)) h
    simp only [add_mul, mul_div_cancel₀ _ hz.ne'] at hh
    linarith
  rw [he, abs_le]
  constructor
  · linarith [mul_nonneg hD h1]
  · linarith [mul_le_mul_of_nonneg_left h2 hD]

/-- Conditionally expected telescope along a single target cylinder.
drop i is the expected loss from steps whose cut goes below that cylinder. -/
def visit_budget_stmt : Prop :=
  ∀ (T : ℕ) (N h M : ℝ) (potential drop : ℕ → ℝ)
    (pops inserted fromInside fromStop calls : ℝ),
    0 ≤ h → 0 ≤ M → potential 0 = N → 0 ≤ potential T →
    (∀ i < T, drop i = potential i - potential (i+1)) →
    pops ≤ h*(∑ i ∈ range T, drop i) → inserted ≤ pops →
    fromInside ≤ 2*M*h*(∑ i ∈ range T, drop i) →
    fromStop ≤ 2*M*inserted → calls ≤ pops + fromInside + fromStop →
    calls ≤ (4*M+1)*N*h

theorem visit_budget : visit_budget_stmt := by
  intro T N h M potential drop pops inserted fromInside fromStop calls hh hm h0 ht hd hp hi hi' hs hc
  have he : (∑ i ∈ range T, drop i) = N - potential T := by
    rw [← h0, ← sum_range_sub' potential]
    exact sum_congr rfl (fun i h => hd i (mem_range.mp h))
  have hu : (∑ i ∈ range T, drop i) ≤ N := by rw [he]; linarith
  have hl := hp.trans (mul_le_mul_of_nonneg_left hu hh)
  have hv := hs.trans (mul_le_mul_of_nonneg_left (hi.trans hl) (by positivity))
  have hw := hi'.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  linarith

def corruption_transfer_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (parentCost mass : I → ℝ) (R M N K ε δ tv : ℝ),
    0 ≤ R → 0 ≤ M → 0 ≤ N → 0 ≤ K → (∑ i, mass i) ≤ ε →
    (∀ i, parentCost i ≤ (4*M+1)*N*(R*mass i)) →
    tv ≤ δ/2 + K*(∑ i, parentCost i) →
    tv ≤ δ/2 + K*(4*M+1)*R*N*ε

theorem corruption_transfer : corruption_transfer_stmt := by
  intro I fi cost mass R M N K ε δ tv hr hm hn hk he hcost htv
  have h := sum_le_sum (s := univ) (fun i _ => hcost i)
  rw [← mul_sum, ← mul_sum] at h
  have hu := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hr) (by positivity))
  linarith [mul_le_mul_of_nonneg_left hu hk]

def matching (a b x y : ℝ) : Prop :=
  (a = 0 ↔ x = 0) ∧ (b = 0 ↔ y = 0) ∧ a*y = b*x

def scaled_elimination_stmt : Prop :=
  ∀ a b c d x y : ℝ, a*d ≠ b*c → ¬(matching a b x y ∧ matching c d x y)

theorem scaled_elimination : scaled_elimination_stmt := by
  intro a b c d x y hdet h
  obtain ⟨⟨ha,hb,hab⟩,⟨_,_,hcd⟩⟩ := h
  apply hdet
  by_cases hx : x = 0
  · rw [ha.mpr hx]
    by_cases hy : y = 0
    · rw [hb.mpr hy]
      ring
    · have hc : c = 0 := (mul_eq_zero.mp (hcd.trans (by rw [hx,mul_zero]))).resolve_right hy
      rw [hc]
      ring
  · apply mul_right_cancel₀ hx
    linarith [congrArg (fun z : ℝ => a*z) hcd, congrArg (fun z : ℝ => c*z) hab]

def scaled_truth_stmt : Prop :=
  ∀ (a b k : ℝ), 0 < k → matching a b (k*a) (k*b) ∧
    (0 : ℝ)*a = 0*b ∧ ¬matching 1 0 0 0 ∧ ¬matching 0 1 0 0

theorem scaled_truth : scaled_truth_stmt := by
  intro a b k hk
  simp [matching, hk.ne']
  ring

/-- For fixed coins, hits are charged to distinct queries. At most one
event is hit by the final answer of the common reference run. -/
def star_bound_stmt : Prop :=
  ∀ {I W : Type} [Fintype I] [Fintype W]
    (p : W → ℝ) (hit guess success : I → W → ℝ) (q t δ : ℝ),
    (∀ w, 0 ≤ p w) → (∑ w, p w) = 1 →
    (∀ w, ∑ i, hit i w ≤ q) → (∀ w, ∑ i, guess i w ≤ 1) →
    (∀ i w, success i w ≤ hit i w + guess i w) →
    (∀ i, t-δ ≤ ∑ w, p w * success i w) →
    Fintype.card I * (t-δ) - 1 ≤ q

theorem star_bound : star_bound_stmt := by
  intro I W fi fw p hit guess success q t δ hp hp1 hhit hguess hs ht
  have hu := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hu
  have hl : (∑ w, ∑ i, p w * success i w) ≤ q+1 := by
    calc
      _ ≤ ∑ w, p w * (q+1) := by
        apply sum_le_sum
        intro w _
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hp w)
        have hd := sum_le_sum (s := univ) (fun i _ => hs i w)
        rw [sum_add_distrib] at hd
        exact hd.trans (add_le_add (hhit w) (hguess w))
      _ = _ := by rw [← sum_mul, hp1, one_mul]
  linarith

def marked_block_stmt : Prop :=
  ∀ (a R : ℝ) (j : ℕ), 0 < a → a < 1 → 1 ≤ R*(1-a) →
    (1-a)^j / R ≤ (1-a)^(j+1) ∧ (1-a)^(j+1) ≤ (1-a)^j

theorem marked_block : marked_block_stmt := by
  intro a R j ha hu h
  have hr : 0 < R := by
    by_contra! hr'
    linarith [mul_nonpos_of_nonpos_of_nonneg hr' (sub_nonneg.mpr hu.le)]
  have ht := pow_nonneg (sub_nonneg.mpr hu.le) j
  rw [pow_succ, div_le_iff₀ hr]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h ht]
  · linarith [mul_nonneg ha.le ht]

/-! ## Model-specific prediction and the cutting-plane application -/

def smoothing_stmt : Prop :=
  ∀ (u p q h R β : ℝ), 0 ≤ u → 0 ≤ p → 0 ≤ q → 1 ≤ R → 0 ≤ β → β ≤ 1 →
    p ≤ R*h → h ≤ R*p → |q-p| ≤ β*u/2 →
    let f := fun x => (1-β)*x+β*u
    f p ≤ R*f h ∧ f h ≤ R*f p ∧ f p ≤ 2*f q ∧ f q ≤ 2*f p

theorem smoothing : smoothing_stmt := by
  intro u p q h R β hu hp _ hr hb hu' hph hhp hq f
  have ha := sub_nonneg.mpr hu'
  have h0 := mul_nonneg hb hu
  have he := mul_le_mul_of_nonneg_left hr h0
  have h1 := mul_le_mul_of_nonneg_left hph ha
  have h2 := mul_le_mul_of_nonneg_left hhp ha
  have h3 := (abs_le.mp hq).1
  have h4 := (abs_le.mp hq).2
  have h5 := mul_le_mul_of_nonneg_left h3 ha
  have h6 := mul_le_mul_of_nonneg_left h4 ha
  have h7 := mul_nonneg ha hp
  have h8 := mul_nonneg hb h0
  dsimp [f]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

def normalizer {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, Real.exp (x i)

def softmax {I : Type} [Fintype I] (x : I → ℝ) (i : I) :=
  Real.exp (x i) / normalizer x

lemma norm_pos {I : Type} [Fintype I] [Nonempty I] (x : I → ℝ) : 0 < normalizer x :=
  sum_pos (fun i _ => Real.exp_pos (x i)) univ_nonempty

lemma softmax_one {I : Type} [Fintype I] [Nonempty I] (x : I → ℝ) :
    ∑ i, softmax x i = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (norm_pos x).ne'

/-- Supporting hyperplane inequality for an observed log-softmax score.
The logits at the query and true parameter are x and y respectively. -/
def softmax_tangent_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (x y : I → ℝ) (i : I),
    Real.log (softmax y i) - Real.log (softmax x i) ≤
      (y i - x i) - ∑ j, softmax x j * (y j - x j)

theorem softmax_tangent : softmax_tangent_stmt := by
  intro I fi x y i
  letI : Nonempty I := ⟨i⟩
  have hx := norm_pos x
  have hy := norm_pos y
  have ht : ∀ j, 0 < softmax x j :=
    fun j => div_pos (Real.exp_pos _) hx
  have hu : ∀ j, 0 < softmax y j :=
    fun j => div_pos (Real.exp_pos _) hy
  have hl : ∀ j, Real.log (softmax y j / softmax x j) =
      y j - x j - (Real.log (normalizer y) - Real.log (normalizer x)) := by
    intro j
    rw [Real.log_div (hu j).ne' (ht j).ne']
    simp only [softmax, Real.log_div (Real.exp_pos _).ne' hx.ne',
      Real.log_div (Real.exp_pos _).ne' hy.ne', Real.log_exp]
    ring
  let d := Real.log (normalizer y) - Real.log (normalizer x)
  have hg : ∀ j, softmax x j * (y j - x j) - softmax x j * d
      ≤ softmax y j - softmax x j := by
    intro j
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hu j) (ht j))) (ht j).le
    rw [hl, mul_sub (softmax x j) (_ / _) 1, mul_div_cancel₀ _ (ht j).ne'] at h
    dsimp [d]
    linarith
  have hs := sum_le_sum (s := univ) fun j _ => hg j
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, softmax_one, softmax_one] at hs
  rw [← Real.log_div (hu i).ne' (ht i).ne', hl]
  dsimp [d] at hs
  linarith

open scoped InnerProductSpace

def separation_ball_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a z θ x : E) (G p q : ℝ),
    0 < G → ‖a‖ ≤ G → 0 < q → 2*q < p → Real.log p - Real.log q ≤ ⟪a, θ-z⟫_ℝ →
    ‖x-θ‖ ≤ Real.log 2 / (2*G) →
    Real.log 2 / 2 < ⟪a, x-z⟫_ℝ

theorem separation_ball : separation_ball_stmt := by
  intro E ne ns a z θ x G p q hg ha hq hp hscore hx
  have h := Real.log_lt_log (show 0 < 2*q by positivity) hp
  rw [Real.log_mul (by norm_num) hq.ne'] at h
  have hs := real_inner_le_norm a (θ-x)
  rw [norm_sub_rev θ x] at hs
  have hb := hs.trans (mul_le_mul ha hx (norm_nonneg _) hg.le)
  rw [show G * (Real.log 2 / (2 * G)) = Real.log 2 / 2 by field_simp] at hb
  rw [inner_sub_right] at hb hscore ⊢
  linarith

def ellipsoid_slice_stmt : Prop :=
  ∀ (d t s : ℝ), 2 ≤ d → 0 ≤ t → t ≤ 1 → s ≤ 1-t^2 →
    ((d+1)*t - 1)^2 + (d^2-1)*s ≤ d^2

theorem ellipsoid_slice : ellipsoid_slice_stmt := by
  intro d t s hd ht hu hs
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ d^2-1 by nlinarith)
  have h' := mul_nonneg (show 0 ≤ d+1 by linarith) (mul_nonneg ht (sub_nonneg.mpr hu))
  linarith

def ellipsoid_volume_stmt : Prop :=
  ∀ (d : ℝ), 2 ≤ d →
    -Real.log (1+1/d) + (d-1)/2 * Real.log (1+1/(d^2-1)) ≤ -(1/(2*(d+1)))

theorem ellipsoid_volume : ellipsoid_volume_stmt := by
  intro d hd
  have hd0 : 0 < d := by linarith
  have hp : 0 < d^2-1 := by nlinarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+1/d)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have hj := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 1+1/(d^2-1) by positivity))
    (show 0 ≤ (d-1)/2 by linarith)
  apply (add_le_add h hj).trans
  apply le_of_eq
  field_simp
  ring

/-! ## A nondegenerate witness to the inductive calculation

Both children are internal stops. The first requires thinning before
the child batch. In the second, the ordinary emission ratio is 18/5.
The event is the entire left subtree, of target mass 1/10.
-/

def exampleChildren (i : Fin 2) : Record :=
  if i = 0 then stop 4 1 (3/4) (1/10) (1/10) (1/10)
  else stop 4 1 (1/4) (9/10) (9/10) 0

def reset_instance_stmt : Prop :=
  let z := branch 1 1 exampleChildren
  Trial 1 4 2 z ∧ z.mass = 1/4 ∧ z.event = 1/40 ∧
    z.cost = 27/20 ∧ saving 4 2 z = 1

theorem reset_instance : reset_instance_stmt := by
  unfold reset_instance_stmt
  intro z
  have hi : ∀ i, Trial 1 4 1 (exampleChildren i) := by
    intro i
    unfold exampleChildren
    split
    · exact Trial.endpoint _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact Trial.endpoint _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · apply Trial.splitNode 1 2 1 1 exampleChildren
    · norm_num
    · norm_num
    · norm_num [Fin.sum_univ_two, exampleChildren, stop]
    · norm_num [Fin.sum_univ_two, exampleChildren, stop]
    · norm_num
    · norm_num [Fin.sum_univ_two, exampleChildren, stop, kept]
    · exact hi
  · norm_num [z, saving, branch, recurse, Fin.sum_univ_two, exampleChildren, stop, kept]

end

end ConditionalSampling

-- Public statement comparisons and dependency reports.
example : ConditionalSampling.witness_stmt := ConditionalSampling.witness
#print axioms ConditionalSampling.witness
example : ConditionalSampling.halving_stmt := ConditionalSampling.halving
#print axioms ConditionalSampling.halving
example : ConditionalSampling.feedback_count_stmt := ConditionalSampling.feedback_count
#print axioms ConditionalSampling.feedback_count
example : ConditionalSampling.cover_conditional_stmt := ConditionalSampling.cover_conditional
#print axioms ConditionalSampling.cover_conditional
example : ConditionalSampling.log_mistake_bound_stmt := ConditionalSampling.log_mistake_bound
#print axioms ConditionalSampling.log_mistake_bound
example : ConditionalSampling.trial_invariant_stmt := ConditionalSampling.trial_invariant
#print axioms ConditionalSampling.trial_invariant
example : ConditionalSampling.root_drift_stmt := ConditionalSampling.root_drift
#print axioms ConditionalSampling.root_drift
example : ConditionalSampling.independent_transform_stmt := ConditionalSampling.independent_transform
#print axioms ConditionalSampling.independent_transform
example : ConditionalSampling.iterate_transform_stmt := ConditionalSampling.iterate_transform
#print axioms ConditionalSampling.iterate_transform
example : ConditionalSampling.population_size_stmt := ConditionalSampling.population_size
#print axioms ConditionalSampling.population_size
example : ConditionalSampling.chernoff_parameters_stmt := ConditionalSampling.chernoff_parameters
#print axioms ConditionalSampling.chernoff_parameters
example : ConditionalSampling.clipping_stmt := ConditionalSampling.clipping
#print axioms ConditionalSampling.clipping
example : ConditionalSampling.normalized_tv_stmt := ConditionalSampling.normalized_tv
#print axioms ConditionalSampling.normalized_tv
example : ConditionalSampling.visit_budget_stmt := ConditionalSampling.visit_budget
#print axioms ConditionalSampling.visit_budget
example : ConditionalSampling.corruption_transfer_stmt := ConditionalSampling.corruption_transfer
#print axioms ConditionalSampling.corruption_transfer
example : ConditionalSampling.scaled_elimination_stmt := ConditionalSampling.scaled_elimination
#print axioms ConditionalSampling.scaled_elimination
example : ConditionalSampling.scaled_truth_stmt := ConditionalSampling.scaled_truth
#print axioms ConditionalSampling.scaled_truth
example : ConditionalSampling.star_bound_stmt := ConditionalSampling.star_bound
#print axioms ConditionalSampling.star_bound
example : ConditionalSampling.marked_block_stmt := ConditionalSampling.marked_block
#print axioms ConditionalSampling.marked_block
example : ConditionalSampling.smoothing_stmt := ConditionalSampling.smoothing
#print axioms ConditionalSampling.smoothing
example : ConditionalSampling.softmax_tangent_stmt := ConditionalSampling.softmax_tangent
#print axioms ConditionalSampling.softmax_tangent
example : ConditionalSampling.separation_ball_stmt := ConditionalSampling.separation_ball
#print axioms ConditionalSampling.separation_ball
example : ConditionalSampling.ellipsoid_slice_stmt := ConditionalSampling.ellipsoid_slice
#print axioms ConditionalSampling.ellipsoid_slice
example : ConditionalSampling.ellipsoid_volume_stmt := ConditionalSampling.ellipsoid_volume
#print axioms ConditionalSampling.ellipsoid_volume
example : ConditionalSampling.reset_instance_stmt := ConditionalSampling.reset_instance
#print axioms ConditionalSampling.reset_instance

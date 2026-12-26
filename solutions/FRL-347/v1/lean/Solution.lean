import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real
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
# Unforced Gaussian Top Two

After one pull per arm, time t counts the additional pulls. The source
round is K+t+1. All comparisons permit ties. Only the balance rule has a
strict inequality at the leader. Counts are natural numbers.

The first part proves a pathwise upper bound on elapsed time in terms of
the *least* count and the squared deviations on the tapes. The proof
orders the labels by true mean instead of locating a sequence of visit
intervals. The learner has no access to this order.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TopTwo

noncomputable section

def elapsed (β : Type) [Fintype β] (t : ℕ) := Fintype.card β+t
def turn (β : Type) [Fintype β] (t : ℕ) := elapsed β t+1

def cost (s n a b : ℝ) := (a-b)^2/(2*(1/s+1/n))

def score {β : Type} (M : β → ℕ → ℝ) (u : ℝ) (N : β → ℕ) (b i : β) :=
  cost (N b) (N i) (M b (N b)) (M i (N i)) + u*Real.log (N i)

def balanced {β : Type} [Fintype β] [DecidableEq β] (N : β → ℕ) (b : β) : Prop :=
  (N b)^2 < ∑ i ∈ univ.erase b, (N i)^2

def chooseArm {β : Type} [Fintype β] [DecidableEq β] (N : β → ℕ) (b c : β) :=
  if (N b)^2 < ∑ i ∈ univ.erase b, (N i)^2 then b else c

def bump {β : Type} [DecidableEq β] (N : β → ℕ) (a i : β) :=
  if i=a then N i+1 else N i

def pairOK {β : Type} (M : β → ℕ → ℝ) (u : ℝ) (N : β → ℕ) (b c : β) :=
  (∀ j, M j (N j) ≤ M b (N b)) ∧ c ≠ b ∧
  ∀ j, j ≠ b → score M u N b c ≤ score M u N b j

structure Trace (β : Type) where
  N : ℕ → β → ℕ
  B : ℕ → β
  C : ℕ → β

def rule {β : Type} [Fintype β] [DecidableEq β]
    (M : β → ℕ → ℝ) (u : ℝ) (p : Trace β) :=
  p.N 0=(fun _ => 1) ∧
  ∀ t, pairOK M u (p.N t) (p.B t) (p.C t) ∧
    p.N (t+1) = bump (p.N t) (chooseArm (p.N t) (p.B t) (p.C t))

def pair_exists_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] [Nontrivial β]
    (M : β → ℕ → ℝ) (u : ℝ) (N : β → ℕ), ∃ b c, pairOK M u N b c
theorem pair_exists : pair_exists_stmt := by
  intro β _ _ _ M u N
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun i => M i (N i)) univ_nonempty
  obtain ⟨j,hj⟩ := exists_ne b
  have h : (univ.erase b).Nonempty := ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
  obtain ⟨c,hc,he⟩ := exists_min_image _ (score M u N b) h
  exact ⟨b,c,fun i => hb i (mem_univ _),(mem_erase.mp hc).1,
    fun i hi => he i (mem_erase.mpr ⟨hi,mem_univ _⟩)⟩

def trace_exists_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] [Nontrivial β]
    (M : β → ℕ → ℝ) (u : ℝ), ∃ p, rule M u p
theorem trace_exists : trace_exists_stmt := by
  intro β _ _ _ M u
  choose B C h using pair_exists M u
  let next := fun (n : β → ℕ) => bump n (chooseArm n (B n) (C n))
  let N : ℕ → β → ℕ := Nat.rec (fun _ => 1) (fun _ => next)
  exact ⟨⟨N,fun t => B (N t),fun t => C (N t)⟩,rfl,fun t => ⟨h _,rfl⟩⟩

def bump_monotone_stmt : Prop := ∀ {β : Type} [DecidableEq β] (n : β → ℕ) (a i : β),
    n i ≤ bump n a i
theorem bump_monotone : bump_monotone_stmt := by
  intro β _ n a i
  unfold bump
  split <;> omega

def bump_total_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (n : β → ℕ) (a : β), (∑ i, bump n a i) = (∑ i, n i)+1
theorem bump_total : bump_total_stmt := by
  intro β _ _ n a
  have h (i : β) : bump n a i = n i + if i=a then 1 else 0 := by
    unfold bump
    split <;> simp
  simp_rw [h,sum_add_distrib]
  simp

def counts_total_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (M : β → ℕ → ℝ) (u : ℝ) (p : Trace β), rule M u p →
    ∀ t, (∑ i, p.N t i) = elapsed β t
theorem counts_total : counts_total_stmt := by
  intro β _ _ M u p h t
  induction t with
  | zero => simp [h.1,elapsed]
  | succ t ih => rw [(h.2 t).2,bump_total,ih]; rfl

def counts_mono_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (M : β → ℕ → ℝ) (u : ℝ) (p : Trace β), rule M u p →
    ∀ i, Monotone (fun t => p.N t i)
theorem counts_mono : counts_mono_stmt := by
  intro β _ _ M u p h i
  apply monotone_nat_of_le_succ
  intro t
  rw [(h.2 t).2]
  exact bump_monotone _ _ _

def counts_range_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (M : β → ℕ → ℝ) (u : ℝ) (p : Trace β), rule M u p →
    ∀ t i, 1 ≤ p.N t i ∧ p.N t i ≤ elapsed β t
theorem counts_range : counts_range_stmt := by
  intro β _ _ M u p h t i
  have e : p.N 0 i ≤ p.N t i := counts_mono M u p h i (Nat.zero_le t)
  rw [h.1] at e
  exact ⟨e, (single_le_sum (s := univ) (f := p.N t)
    (fun j _ => Nat.zero_le _) (mem_univ i)).trans (counts_total M u p h t).le⟩

def challenger_balance_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (n : β → ℕ) (b c : β), c ≠ b → ¬balanced n b → n c ≤ n b
theorem challenger_balance : challenger_balance_stmt := by
  intro β _ _ n b c h hb
  have h1 := single_le_sum (s := univ.erase b) (f := fun i => (n i)^2)
    (fun i _ => Nat.zero_le _) (mem_erase.mpr ⟨h,mem_univ c⟩)
  have h2 := h1.trans (le_of_not_gt hb)
  nlinarith

def leader_balance_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (n : β → ℕ) (b : β) (x : ℝ), balanced n b → 1 ≤ x →
    (∀ i, i ≠ b → (n i:ℝ) ≤ x) → (n b:ℝ)+1 ≤ ((Fintype.card β:ℝ)+1)*x
theorem leader_balance : leader_balance_stmt := by
  intro β _ _ n b x h hx ho
  have hs : (n b:ℝ)^2 < ∑ i ∈ univ.erase b, (n i:ℝ)^2 := by
    unfold balanced at h
    exact_mod_cast h
  have ht := sum_sq_le_sq_sum_of_nonneg (s := univ.erase b)
    (f := fun i => (n i:ℝ)) (fun _ _ => by positivity)
  have hb : (n b:ℝ) ≤ ∑ i ∈ univ.erase b, (n i:ℝ) := by
    have hnn : 0 ≤ ∑ i ∈ univ.erase b, (n i:ℝ) := by positivity
    nlinarith [hs.trans_le ht]
  have hu := sum_le_sum (s := univ.erase b)
    (fun i hi => ho i (mem_erase.mp hi).1)
  rw [sum_const,nsmul_eq_mul] at hu
  have hu' : ((univ.erase b).card:ℝ) ≤ Fintype.card β := by
    exact_mod_cast card_le_univ (univ.erase b)
  linarith [mul_le_mul_of_nonneg_right hu' (show 0 ≤ x by linarith)]

/-! The price of a challenger. The constants below use bounds G,D on
*squared* true gaps. x bounds each count times squared estimation error. -/

def weight (s n : ℝ) := s*n/(s+n)

def weight_limits_stmt : Prop := ∀ s n : ℝ, 0 < s → 0 < n →
    0 < weight s n ∧ weight s n ≤ s ∧ weight s n ≤ n ∧ (n ≤ s → n ≤ 2*weight s n)
theorem weight_limits : weight_limits_stmt := by
  intro s n hs hn
  unfold weight
  have h := add_pos hs hn
  refine ⟨by positivity,(div_le_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_,?_⟩
  · nlinarith
  · nlinarith
  · intro hle
    rw [← mul_div_assoc, le_div_iff₀ h]
    nlinarith

def cost_weight_stmt : Prop := ∀ s n a b : ℝ, 0 < s → 0 < n →
    cost s n a b = weight s n*(a-b)^2/2
theorem cost_weight : cost_weight_stmt := by
  intro s n a b hs hn
  unfold cost weight
  field_simp
  ring

def three_terms_stmt : Prop := ∀ a b c d : ℝ,
    (a-b)^2 ≤ 3*((a-c)^2+(c-d)^2+(b-d)^2)
theorem three_terms : three_terms_stmt := by
  intro a b c d
  nlinarith only [sq_nonneg ((a-c)-(c-d)),sq_nonneg ((a-c)+(b-d)),
    sq_nonneg ((c-d)+(b-d))]

def index_ceiling_stmt : Prop := ∀ s n a b μ ν D x u : ℝ,
    1 ≤ s → 1 ≤ n → 0 ≤ u → (μ-ν)^2 ≤ D →
    s*(a-μ)^2 ≤ x → n*(b-ν)^2 ≤ x →
    cost s n a b + u*Real.log n ≤ 3*x+(3*D/2+u)*n
theorem index_ceiling : index_ceiling_stmt := by
  intro s n a b μ ν D x u hs hn hu hD he hf
  have hs' : 0 < s := by linarith
  have hn' : 0 < n := by linarith
  have h := weight_limits s n hs' hn'
  have hx := (mul_le_mul_of_nonneg_right h.2.1 (sq_nonneg (a-μ))).trans he
  have hy := (mul_le_mul_of_nonneg_right h.2.2.1 (sq_nonneg (b-ν))).trans hf
  have hz := mul_le_mul h.2.2.1 hD (sq_nonneg _) hn'.le
  have ht := mul_le_mul_of_nonneg_left (three_terms a b μ ν) h.1.le
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn') hu
  rw [cost_weight s n a b hs' hn']
  linarith only [hx,hy,hz,ht,hl,hu]

def index_floor_stmt : Prop := ∀ s n a b μ ν G x u : ℝ,
    1 ≤ n → n ≤ s → 0 ≤ u → G ≤ (μ-ν)^2 →
    s*(a-μ)^2 ≤ x → n*(b-ν)^2 ≤ x →
    n*G ≤ 6*x+12*(cost s n a b + u*Real.log n)
theorem index_floor : index_floor_stmt := by
  intro s n a b μ ν G x u hn hs hu hG he hf
  have hs' : 0 < s := by linarith
  have hn' : 0 < n := by linarith
  have h := (weight_limits s n hs' hn').2.2.2 hs
  have hx := (mul_le_mul_of_nonneg_right hs (sq_nonneg (a-μ))).trans he
  have hy := mul_le_mul_of_nonneg_right h (sq_nonneg (a-b))
  have ht := mul_le_mul_of_nonneg_left (hG.trans (three_terms μ ν a b)) hn'.le
  rw [cost_weight s n a b hs' hn']
  linarith only [hx,hy,hf,ht,mul_nonneg hu (Real.log_nonneg hn)]

structure Bounds {β : Type} (μ : β → ℝ) (u : ℝ) where
  G : ℝ
  D : ℝ
  gpos : 0 < G
  dnonneg : 0 ≤ D
  upos : 0 ≤ u
  lower : ∀ i j, i ≠ j → G ≤ (μ i-μ j)^2
  upper : ∀ i j, (μ i-μ j)^2 ≤ D

def bounds_exist_stmt : Prop := ∀ {β : Type} [Fintype β] [Nontrivial β]
    (μ : β → ℝ) (u : ℝ), Function.Injective μ → 0 ≤ u → Nonempty (Bounds μ u)
theorem bounds_exist : bounds_exist_stmt := by
  intro β _ _ μ u h hu
  classical
  let E := (univ : Finset (β × β)).filter fun p => p.1 ≠ p.2
  let f := fun p : β × β => (μ p.1-μ p.2)^2
  obtain ⟨i,j,he⟩ := exists_pair_ne β
  have hn : E.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_min_image E f hn
  obtain ⟨q,_,hM⟩ := exists_max_image univ f univ_nonempty
  exact ⟨⟨f p,f q,sq_pos_of_ne_zero (sub_ne_zero.mpr (h.ne (mem_filter.mp hp).2)),
    sq_nonneg _,hu,fun a b hab => hm (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩),
    fun a b => hM (a,b) (mem_univ _)⟩⟩

def envelope {β : Type} (M : β → ℕ → ℝ) (μ : β → ℝ) (x : ℝ) (n : ℕ) :=
  ∀ i, ∀ s : ℕ, 1 ≤ s → s ≤ n → (s:ℝ)*(M i s-μ i)^2 ≤ x

def withinBand {β : Type} (M : β → ℕ → ℝ) (μ : β → ℝ) (x : ℝ) (N : β → ℕ) :=
  ∀ i, 1 ≤ (N i:ℝ) ∧ (N i:ℝ)*(M i (N i)-μ i)^2 ≤ x

def envelope_at_time_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (M : β → ℕ → ℝ) (μ : β → ℝ) (p : Trace β) (u x : ℝ) (T : ℕ),
    rule M u p → envelope M μ x (elapsed β T) → ∀ t ≤ T, withinBand M μ x (p.N t)
theorem envelope_at_time : envelope_at_time_stmt := by
  intro β _ _ M μ p u x T hp hx t ht i
  have h := counts_range M u p hp t i
  exact ⟨by exact_mod_cast h.1, hx i _ h.1 (h.2.trans (Nat.add_le_add_left ht _))⟩

def reversed_pair_stmt : Prop := ∀ a b s n μ ν x : ℝ, 0 ≤ s → 0 ≤ n →
    μ < ν → b ≤ a → s*(a-μ)^2 ≤ x → n*(b-ν)^2 ≤ x →
    s*(μ-ν)^2 ≤ 4*x ∨ n*(μ-ν)^2 ≤ 4*x
theorem reversed_pair : reversed_pair_stmt := by
  intro a b s n μ ν x hs hn h ht he hf
  rcases le_total (μ+ν) (2*a) with e|e
  · left
    have v : (μ-ν)^2 ≤ 4*(a-μ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 2*a-3*μ+ν by linarith)]
    linarith [mul_le_mul_of_nonneg_left v hs]
  · right
    have v : (μ-ν)^2 ≤ 4*(b-ν)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ μ+ν-2*b by linarith)
        (show 0 ≤ 3*ν-2*b-μ by linarith)]
    linarith [mul_le_mul_of_nonneg_left v hn]

def barrier {β : Type} {μ : β → ℝ} {u : ℝ} (H : Bounds μ u) (x w : ℝ) :=
  1+w+(42*x+(18*H.D+12*u)*w)/H.G

def barrier_bounds_stmt : Prop := ∀ {β : Type} {μ : β → ℝ} {u : ℝ}
    (H : Bounds μ u) (x w : ℝ), 0 ≤ x → 0 ≤ w →
    1 ≤ barrier H x w ∧ w+1 ≤ barrier H x w ∧
    ∀ s : ℝ, s*H.G ≤ 42*x+(18*H.D+12*u)*w → s+1 ≤ barrier H x w
theorem barrier_bounds : barrier_bounds_stmt := by
  intro β μ u H x w hx hw
  have hD := H.dnonneg
  have hu := H.upos
  have hg := H.gpos
  have h : 0 ≤ (42*x+(18*H.D+12*u)*w)/H.G := by positivity
  unfold barrier
  refine ⟨by linarith,by linarith,?_⟩
  intro s hs
  linarith [(le_div_iff₀ hg).mpr hs]

def barrier_swapped_stmt : Prop := ∀ {β : Type} {μ : β → ℝ} {u : ℝ}
    (H : Bounds μ u) (M : β → ℕ → ℝ) (N : β → ℕ) (x w : ℝ) (b i : β),
    0 ≤ x → 0 ≤ w → withinBand M μ x N → μ b < μ i → M i (N i) ≤ M b (N b) →
    (N b:ℝ)+1 ≤ barrier H x w ∨ (N i:ℝ)+1 ≤ barrier H x w
theorem barrier_swapped : barrier_swapped_stmt := by
  intro β μ u H M N x w b i hx hw h hb hm
  have v : 4*x ≤ 42*x+(18*H.D+12*u)*w := by
    nlinarith [mul_nonneg H.dnonneg hw,mul_nonneg H.upos hw]
  have e := H.lower b i (ne_of_apply_ne μ hb.ne)
  have d := reversed_pair _ _ _ _ _ _ x (by positivity) (by positivity) hb hm
    (h b).2 (h i).2
  rcases d with d|d
  · exact Or.inl ((barrier_bounds H x w hx hw).2.2 _
      ((mul_le_mul_of_nonneg_left e (by positivity)).trans (d.trans v)))
  · exact Or.inr ((barrier_bounds H x w hx hw).2.2 _
      ((mul_le_mul_of_nonneg_left e (by positivity)).trans (d.trans v)))

def challenger_barrier_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    {μ : β → ℝ} {u : ℝ} (H : Bounds μ u) (M : β → ℕ → ℝ) (N : β → ℕ)
    (x w : ℝ) (b c j : β), 0 ≤ x → (N j:ℝ) ≤ w →
    withinBand M μ x N → pairOK M u N b c → ¬balanced N b →
    (N c:ℝ)+1 ≤ barrier H x w
theorem challenger_barrier : challenger_barrier_stmt := by
  intro β _ _ μ u H M N x w b c j hx hj h hp hn
  have hw : 0 ≤ w := le_trans (by positivity) hj
  have ha := challenger_balance N b c hp.2.1 hn
  by_cases ej : j=b
  · subst j
    exact (add_le_add ((Nat.cast_le.mpr ha).trans hj) le_rfl).trans
      (barrier_bounds H x w hx hw).2.1
  have h1 : (N c:ℝ)*H.G ≤ 6*x+12*score M u N b c :=
    index_floor _ _ _ _ _ _ _ _ _ (h c).1 (Nat.cast_le.mpr ha) H.upos
      (H.lower b c hp.2.1.symm) (h b).2 (h c).2
  have h2 : score M u N b j ≤ 3*x+(3*H.D/2+u)*N j :=
    index_ceiling _ _ _ _ _ _ _ _ _ (h b).1 (h j).1 H.upos
      (H.upper b j) (h b).2 (h j).2
  apply (barrier_bounds H x w hx hw).2.2
  have hk : 0 ≤ 3*H.D/2+u := by linarith [H.dnonneg,H.upos]
  linarith only [h1,h2,hp.2.2 j ej,mul_le_mul_of_nonneg_left hj hk]

def lowerSet {β : Type} [Fintype β] (μ : β → ℝ) (i : β) :=
  univ.filter (fun j => μ j < μ i)

def tier {β : Type} [Fintype β] (μ : β → ℝ) (i : β) :=
  (lowerSet μ i).card

def tier_order_stmt : Prop := ∀ {β : Type} [Fintype β] (μ : β → ℝ)
    (i j : β), μ j < μ i → tier μ j < tier μ i
theorem tier_order : tier_order_stmt := by
  intro β _ μ i j h
  apply card_lt_card
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h⟩
  · intro h'
    have hj : j ∈ lowerSet μ i := mem_filter.mpr ⟨mem_univ _,h⟩
    exact lt_irrefl _ (mem_filter.mp (h' hj)).2

def scale (β : Type) [Fintype β] (r : ℕ) (L : ℝ) :=
  ((Fintype.card β:ℝ)+1)^r*L

def scale_mono_stmt : Prop := ∀ (β : Type) [Fintype β] (a r : ℕ) (L : ℝ),
    0 ≤ L → a ≤ r → scale β a L ≤ scale β r L
theorem scale_mono : scale_mono_stmt := by
  intro β _ a r L h ha
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) ha) h

def scale_base_stmt : Prop := ∀ (β : Type) [Fintype β] (r : ℕ) (L : ℝ),
    0 ≤ L → L ≤ scale β r L
theorem scale_base : scale_base_stmt := by
  intro β _ r L h
  simpa [scale] using scale_mono β 0 r L h (Nat.zero_le _)

def scale_step_stmt : Prop := ∀ (β : Type) [Fintype β] (r : ℕ) (L : ℝ),
    scale β (r+1) L = ((Fintype.card β:ℝ)+1)*scale β r L
theorem scale_step : scale_step_stmt := by
  intro β _ r L
  rw [scale,scale,pow_succ]
  ring

def underControl {β : Type} [Fintype β] (μ : β → ℝ) (N : β → ℕ) (L : ℝ) :=
  ∀ i, (N i:ℝ) ≤ scale β (tier μ i+1) L

def leader_barrier_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    {μ : β → ℝ} {u : ℝ} (H : Bounds μ u) (M : β → ℕ → ℝ) (N : β → ℕ)
    (x w : ℝ) (b : β), 0 ≤ x → 0 ≤ w →
    withinBand M μ x N → (∀ i, M i (N i) ≤ M b (N b)) → balanced N b →
    underControl μ N (barrier H x w) →
    (N b:ℝ)+1 ≤ scale β (tier μ b+1) (barrier H x w)
theorem leader_barrier : leader_barrier_stmt := by
  intro β _ _ μ u H M N x w b hx hw h hb hal hctl
  have hl := (barrier_bounds H x w hx hw).1
  have hn := zero_le_one.trans hl
  by_cases e : (N b:ℝ)+1 ≤ barrier H x w
  · exact e.trans (scale_base β _ _ hn)
  rw [scale_step]
  have hs := scale_base β (tier μ b) _ hn
  apply leader_balance N b _ hal (hl.trans hs)
  intro i hi
  rcases lt_or_ge (μ i) (μ b) with ht|ht
  · exact (hctl i).trans (scale_mono β _ _ _ hn (tier_order μ b i ht))
  · have he : μ b < μ i := by
      apply lt_of_le_of_ne ht
      intro eq
      have a := H.lower i b hi
      rw [eq,sub_self] at a
      linarith [H.gpos]
    have hh := (barrier_swapped H M N x w b i hx hw h he (hb i)).resolve_left e
    exact (by linarith : (N i:ℝ) ≤ barrier H x w).trans hs

def control_step_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    {μ : β → ℝ} {u : ℝ} (H : Bounds μ u) (M : β → ℕ → ℝ) (N : β → ℕ)
    (x w : ℝ) (b c j : β), 0 ≤ x → (N j:ℝ) ≤ w →
    withinBand M μ x N → pairOK M u N b c →
    underControl μ N (barrier H x w) →
    underControl μ (bump N (chooseArm N b c)) (barrier H x w)
theorem control_step : control_step_stmt := by
  intro β _ _ μ u H M N x w b c j hx hj h hp hctl i
  have hw : 0 ≤ w := le_trans (by positivity) hj
  have hl := (barrier_bounds H x w hx hw).1
  unfold bump
  split
  · rename_i he
    rw [he, Nat.cast_add, Nat.cast_one]
    by_cases e : balanced N b
    · rw [show chooseArm N b c = b from if_pos e]
      exact leader_barrier H M N x w b hx hw h hp.1 e hctl
    · rw [show chooseArm N b c = c from if_neg e]
      exact (challenger_barrier H M N x w b c j hx hj h hp e).trans
        (scale_base β _ _ (zero_le_one.trans hl))
  · exact hctl i

def control_path_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    {μ : β → ℝ} {u : ℝ} (H : Bounds μ u) (M : β → ℕ → ℝ)
    (p : Trace β) (x : ℝ) (T : ℕ) (j : β), 0 ≤ x → rule M u p →
    envelope M μ x (elapsed β T) →
    ∀ t ≤ T, underControl μ (p.N t) (barrier H x (p.N T j))
theorem control_path : control_path_stmt := by
  intro β _ _ μ u H M p x T j hx h he t ht
  induction t with
  | zero =>
    intro i
    have hl := (barrier_bounds H x (p.N T j) hx (by positivity)).1
    rw [h.1]
    simpa using hl.trans (scale_base β (tier μ i+1) _ (zero_le_one.trans hl))
  | succ t ih =>
    rw [(h.2 t).2]
    exact control_step H M _ x _ _ _ j hx (Nat.cast_le.mpr (counts_mono M u p h j (by omega)))
      (envelope_at_time M μ p u x T h he t (by omega)) (h.2 t).1 (ih (by omega))

def coverConstant {β : Type} [Fintype β] {μ : β → ℝ} {u : ℝ} (H : Bounds μ u) :=
  (Fintype.card β:ℝ)*((Fintype.card β:ℝ)+1)^(Fintype.card β+1)*
  (2+(42+18*H.D+12*u)/H.G)

def constant_pos_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β]
    {μ : β → ℝ} {u : ℝ} (H : Bounds μ u), 0 < coverConstant H
theorem constant_pos : constant_pos_stmt := by
  intro β _ _ μ u H
  have h := H.gpos
  have h' := H.dnonneg
  have h'' := H.upos
  have hc := Fintype.card_pos (α := β)
  unfold coverConstant
  positivity

def barrier_uniform_stmt : Prop := ∀ {β : Type} {μ : β → ℝ} {u : ℝ}
    (H : Bounds μ u) (x w : ℝ), 0 ≤ x → 1 ≤ w →
    barrier H x w ≤ (2+(42+18*H.D+12*u)/H.G)*(x+w)
theorem barrier_uniform : barrier_uniform_stmt := by
  intro β μ u H x w hx hw
  have h1 : 0 ≤ (18*H.D+12*u)*x := by
    have hD := H.dnonneg
    have hu := H.upos
    positivity
  have he := H.gpos
  unfold barrier
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) he.le]

def forced_counts_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    {μ : β → ℝ} {u : ℝ} (H : Bounds μ u) (M : β → ℕ → ℝ)
    (p : Trace β) (x : ℝ) (T : ℕ), 0 ≤ x → rule M u p →
    envelope M μ x (elapsed β T) →
    ∀ j, (elapsed β T:ℝ) ≤ coverConstant H*(x+p.N T j)
theorem forced_counts : forced_counts_stmt := by
  intro β _ _ μ u H M p x T hx hp he j
  have h := control_path H M p x T j hx hp he T le_rfl
  have hj : (1:ℝ) ≤ p.N T j := by exact_mod_cast (counts_range M u p hp T j).1
  have hw := zero_le_one.trans hj
  have hl := zero_le_one.trans (barrier_bounds H x _ hx hw).1
  have hi (i : β) : (p.N T i:ℝ) ≤
      scale β (Fintype.card β+1) ((2+(42+18*H.D+12*u)/H.G)*(x+p.N T j)) := by
    have e : tier μ i ≤ Fintype.card β := card_le_univ _
    apply (h i).trans
    apply (scale_mono β _ _ _ hl (Nat.succ_le_succ e)).trans
    exact mul_le_mul_of_nonneg_left (barrier_uniform H x _ hx hj) (by positivity)
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.cast_sum,counts_total M u p hp T] at hs
  apply hs.trans
  unfold coverConstant scale
  exact le_of_eq (by ring)

def largeAt {β : Type} [Fintype β] (p : Trace β) (a : ℝ) (T : ℕ) :=
  ∀ j, a*(elapsed β T:ℝ) ≤ (p.N T j:ℝ)

def winner {β : Type} (μ : β → ℝ) (o : β) := ∀ i, i ≠ o → μ i < μ o

def exponents_exist_stmt : Prop := ∀ G C : ℝ, 0 < G → 0 < C →
    ∃ a e : ℝ, 0 < a ∧ 0 < e ∧ C*(a+e) < 1 ∧ 4*e < a*G
theorem exponents_exist : exponents_exist_stmt := by
  intro G C hg hc
  let a := 1/(4*C)
  let e := min a (a*G/8)
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < e := lt_min ha (by positivity)
  refine ⟨a,e,ha,he,?_,?_⟩
  · have h : C*a=1/4 := by unfold a; field_simp
    linarith [mul_le_mul_of_nonneg_left (show e ≤ a from min_le_left _ _) hc.le]
  · linarith [show e ≤ a*G/8 from min_le_right _ _]

def correct_if_large_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    {μ : β → ℝ} {u : ℝ} (H : Bounds μ u) (M : β → ℕ → ℝ) (p : Trace β)
    (o : β) (a e : ℝ) (T : ℕ), winner μ o → rule M u p →
    0 ≤ e → 4*e < a*H.G → largeAt p a T →
    envelope M μ (e*elapsed β T) (elapsed β T) → p.B T=o
theorem correct_if_large : correct_if_large_stmt := by
  intro β _ _ μ u H M p o a e T ho h _ hgap hbig he
  have hi := envelope_at_time M μ p u _ T h he T le_rfl
  have h0 : (0:ℝ) < elapsed β T := by
    have h' := counts_range M u p h T o
    exact_mod_cast h'.1.trans h'.2
  by_contra hn
  have ht := ho _ hn
  have hb := (h.2 T).1.1 o
  have hh := reversed_pair _ _ _ _ _ _ _ (by positivity) (by positivity) ht hb
    (hi _).2 (hi _).2
  have hg := H.lower _ _ hn
  have hy (j : β) : 4*(e*elapsed β T) <
      (p.N T j:ℝ)*(μ (p.B T)-μ o)^2 := by
    have hu := mul_lt_mul_of_pos_right hgap h0
    have hv := mul_le_mul_of_nonneg_right (hbig j) H.gpos.le
    linarith only [hu,hv,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) (p.N T j))]
  exact hh.elim (hy _).not_ge (hy _).not_ge

def deterministic_exploration_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] (μ : β → ℝ) (u : ℝ) (o : β), Function.Injective μ → winner μ o → 0 ≤ u →
    ∃ a e : ℝ, 0 < a ∧ 0 < e ∧ ∀ (M : β → ℕ → ℝ) (p : Trace β) (t : ℕ),
    rule M u p → envelope M μ (e*elapsed β t) (elapsed β t) →
    p.B t=o ∧ largeAt p a t
theorem deterministic_exploration : deterministic_exploration_stmt := by
  intro β _ _ _ μ u o hi ho hu
  obtain ⟨H⟩ := bounds_exist μ u hi hu
  obtain ⟨a,e,ha,he,hc,hg⟩ := exponents_exist H.G (coverConstant H) H.gpos (constant_pos H)
  refine ⟨a,e,ha,he,?_⟩
  intro M p t h henv
  have hlarge : largeAt p a t := by
    intro j
    have h1 := forced_counts H M p (e*elapsed β t) t (by positivity) h henv j
    by_contra! h'
    have ht := mul_lt_mul_of_pos_left
      (add_lt_add_right h' (e*(elapsed β t:ℝ))) (constant_pos H)
    have hs := mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α := ℝ) (elapsed β t))
    linarith only [h1,ht,hs]
  exact ⟨correct_if_large H M p o a e t ho h he.le hg hlarge henv,hlarge⟩

def floor_threshold_stmt : Prop := ∀ (a : ℝ), 0 < a → ∃ T : ℕ,
    ∀ n k : ℕ, 0 < k → T ≤ n → Real.sqrt (((n:ℝ)+1)/k) ≤ a*n
theorem floor_threshold : floor_threshold_stmt := by
  intro a ha
  obtain ⟨m,hm⟩ := exists_nat_gt (2/a^2)
  refine ⟨m+1,?_⟩
  intro n k hk hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_iff.mpr (by omega : 0 < n)
  have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : 2 ≤ (n:ℝ)*a^2 := (div_le_iff₀ (by positivity)).mp
    (hm.le.trans (Nat.cast_le.mpr (by omega)))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  apply (div_le_self (by positivity : 0 ≤ (n:ℝ)+1) h2).trans
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

/-! The probability calculation uses the marginal distribution at each
fixed count. Independence is used only within each arm's tape. -/

def errors {β Ω : Type} (X : β → ℕ → Ω → ℝ) (i : β) (s : ℕ) (ω : Ω) :=
  ∑ j ∈ range s, X i j ω

def estimates {β Ω : Type} (μ : β → ℝ) (X : β → ℕ → Ω → ℝ) (ω : Ω)
    (i : β) (s : ℕ) := μ i+errors X i s ω/s

def gaussian_mgf_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
    P.map X=gaussianReal 0 1 → HasSubgaussianMGF X 1 P
theorem gaussian_mgf : gaussian_mgf_stmt := by
  intro Ω _ P _ X h
  constructor
  · intro t
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal h]
    exact Real.exp_pos _
  · intro t
    rw [mgf_gaussianReal h,zero_mul,zero_add]

def tape_mgf_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : β → ℕ → Ω → ℝ),
    (∀ i, iIndepFun (X i) P) → (∀ i s, P.map (X i s)=gaussianReal 0 1) →
    ∀ i s, HasSubgaussianMGF (errors X i s) s P
theorem tape_mgf : tape_mgf_stmt := by
  intro β Ω _ P _ X hi hg i s
  have h := HasSubgaussianMGF.sum_of_iIndepFun (s := range s) (hi i)
    (c := fun _ => 1) (fun j _ => gaussian_mgf P _ (hg i j))
  simpa [errors] using h

def two_tails_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (s : ℕ) (x : ℝ),
    0 < s → 0 ≤ x → HasSubgaussianMGF X s P →
    P.real {ω | x*s < (X ω)^2} ≤ 2*Real.exp (-x/2)
theorem two_tails : two_tails_stmt := by
  intro Ω _ P _ X s x hs hx h
  let r := Real.sqrt (x*s)
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r^2 = x*s := Real.sq_sqrt (by positivity)
  have hsub : {ω | x*s < (X ω)^2} ⊆ {ω | r ≤ X ω} ∪ {ω | r ≤ (-X) ω} := by
    intro ω he
    change x*s < (X ω)^2 at he
    change r ≤ X ω ∨ r ≤ -X ω
    by_contra! ht
    nlinarith [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]
  have ht := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  apply ht.trans
  apply (add_le_add (h.measure_ge_le hr) (h.neg.measure_ge_le hr)).trans
  have e : -r^2/(2*(s:ℝ)) = -x/2 := by rw [hr']; field_simp
  rw [NNReal.coe_natCast, e, two_mul]

def estimate_tail_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : β → ℝ) (X : β → ℕ → Ω → ℝ)
    (i : β) (s : ℕ) (x : ℝ), 0 < s → 0 ≤ x →
    HasSubgaussianMGF (errors X i s) s P →
    P.real {ω | x < (s:ℝ)*(estimates μ X ω i s-μ i)^2} ≤ 2*Real.exp (-x/2)
theorem estimate_tail : estimate_tail_stmt := by
  intro β Ω _ P _ μ X i s x hs hx h
  apply le_trans _ (two_tails P _ s x hs hx h)
  refine measureReal_mono ?_
  intro ω he
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  change x < (s:ℝ)*(estimates μ X ω i s-μ i)^2 at he
  rw [estimates,add_sub_cancel_left] at he
  change x*s < (errors X i s ω)^2
  field_simp at he
  exact he

def path_tail_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : β → ℝ) (X : β → ℕ → Ω → ℝ)
    (n : ℕ) (x : ℝ), 0 ≤ x → (∀ i s, HasSubgaussianMGF (errors X i s) s P) →
    P.real {ω | ¬envelope (estimates μ X ω) μ x n} ≤
    2*Fintype.card β*n*Real.exp (-x/2)
theorem path_tail : path_tail_stmt := by
  intro β Ω _ _ P _ μ X n x hx hg
  let E (i : β) (s : ℕ) := {ω | x < (s:ℝ)*(estimates μ X ω i s-μ i)^2}
  have hsub : {ω | ¬envelope (estimates μ X ω) μ x n} ⊆
      ⋃ i, ⋃ s ∈ Icc 1 n, E i s := by
    intro ω he
    change ¬envelope (estimates μ X ω) μ x n at he
    unfold envelope at he
    push Not at he
    obtain ⟨i,s,hs,hs',hf⟩ := he
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr
      ⟨mem_Icc.mpr ⟨hs,hs'⟩,hf⟩⟩⟩
  have hl (i : β) : P.real (⋃ s ∈ Icc 1 n, E i s) ≤ n*(2*Real.exp (-x/2)) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    have hm := sum_le_sum (s := Icc 1 n) (fun s hs =>
      estimate_tail P μ X i s x (mem_Icc.mp hs).1 hx (hg i s))
    rw [sum_const, nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hm
    exact hm
  apply (measureReal_mono (μ := P) hsub).trans
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum fun i _ => hl i).trans
  rw [sum_const, nsmul_eq_mul,card_univ]
  exact le_of_eq (by ring)

def sufficient {β : Type} [Fintype β] (p : Trace β) (o : β) (t : ℕ) :=
  p.B t=o ∧ ∀ i, Real.sqrt ((turn β t:ℝ)/Fintype.card β) ≤ p.N t i

def misses {β Ω : Type} [Fintype β] (p : Ω → Trace β) (o : β) (t : ℕ) :=
  {ω | ¬sufficient (p ω) o t}

def excursions {β Ω : Type} [Fintype β] (p : Ω → Trace β) (o : β) (a : ℝ) (t : ℕ) :=
  {ω | ¬(sufficient (p ω) o t ∧ largeAt (p ω) a t)}

def quantitative_tail_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (u : ℝ) (o : β), Function.Injective μ → winner μ o → 0 ≤ u →
    ∃ (a e : ℝ) (T : ℕ), 0 < a ∧ 0 < e ∧
    ∀ (X : β → ℕ → Ω → ℝ) (p : Ω → Trace β),
    (∀ i s, HasSubgaussianMGF (errors X i s) s P) →
    (∀ ω, rule (estimates μ X ω) u (p ω)) → ∀ t ≥ T,
    P.real (excursions p o a t) ≤
      2*Fintype.card β*elapsed β t*Real.exp (-(e*elapsed β t)/2)
theorem quantitative_tail : quantitative_tail_stmt := by
  intro β Ω _ _ _ _ P _ μ u o hi ho hu
  obtain ⟨a,e,ha,he,h⟩ := deterministic_exploration μ u o hi ho hu
  obtain ⟨T,ht⟩ := floor_threshold a ha
  refine ⟨a,e,T,ha,he,?_⟩
  intro X p hg hp t hT
  apply le_trans _ (path_tail P μ X _ _ (by positivity) hg)
  refine measureReal_mono ?_
  intro ω hw hen
  obtain ⟨hb,hl⟩ := h _ _ t (hp ω) hen
  refine hw ⟨⟨hb,?_⟩,hl⟩
  intro i
  rw [turn,Nat.cast_add,Nat.cast_one]
  apply le_trans _ (hl i)
  exact ht _ _ Fintype.card_pos (hT.trans (Nat.le_add_left _ _))

/-! The first permanent round is represented by the supremum of one plus
the failed round numbers and the first possible round. This convention
gives infinity on paths with arbitrarily late failures. -/

open scoped Classical in
def stamp {Ω : Type} (k : ℕ) (E : ℕ → Set Ω) (t : ℕ) (ω : Ω) : ℕ :=
  if ω ∈ E t then k+t+2 else k+1

def firstPermanent {Ω : Type} (k : ℕ) (E : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℕ, (stamp k E t ω:ℝ≥0∞)

def N₀ {β Ω : Type} [Fintype β] (p : Ω → Trace β) (o : β) :=
  firstPermanent (Fintype.card β) (misses p o)

def first_permanent_iff_stmt : Prop := ∀ {Ω : Type} (k n : ℕ) (E : ℕ → Set Ω) (ω : Ω),
    firstPermanent k E ω ≤ ((k+n+1:ℕ):ℝ≥0∞) ↔ ∀ t ≥ n, ω ∉ E t
theorem first_permanent_iff : first_permanent_iff_stmt := by
  intro Ω k n E ω
  classical
  unfold firstPermanent
  constructor
  · intro h t ht he
    have he' := (le_iSup (fun s => (stamp k E s ω:ℝ≥0∞)) t).trans h
    have hs : stamp k E t ω ≤ k+n+1 := by exact_mod_cast he'
    rw [stamp,if_pos he] at hs
    omega
  · intro h
    apply iSup_le
    intro t
    have he : stamp k E t ω ≤ k+n+1 := by
      unfold stamp
      split
      · rename_i hi
        have hn : t < n := lt_of_not_ge (fun hn => h t hn hi)
        omega
      · omega
    exact_mod_cast he

def sufficient_iff_stmt : Prop := ∀ {β Ω : Type} [Fintype β] (p : Ω → Trace β)
    (o : β) (ω : Ω) (n : ℕ),
    N₀ p o ω ≤ (turn β n:ℝ≥0∞) ↔ ∀ t ≥ n, (p ω).B t=o ∧
      ∀ i, Real.sqrt ((turn β t:ℝ)/Fintype.card β) ≤ (p ω).N t i
theorem sufficient_iff : sufficient_iff_stmt := by
  intro β Ω _ p o ω n
  unfold N₀ turn elapsed
  rw [first_permanent_iff]
  simp [misses,sufficient,turn,elapsed]

def penalty {Ω : Type} (k : ℕ) (E : ℕ → Set Ω) (w : ℕ → ℝ) (ω : Ω) :=
  ⨆ t : ℕ, ENNReal.ofReal (w (stamp k E t ω))

def measurable_charge_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : ℕ → Set Ω) (v : ℕ → ℝ),
    (∀ n, 0 ≤ v n) → Summable (fun n => v n*P.real (E n)) →
    (∫⁻ ω, ∑' t : ℕ, (toMeasurable P (E t)).indicator
      (fun _ => ENNReal.ofReal (v t)) ω ∂P) < ⊤
theorem measurable_charge : measurable_charge_stmt := by
  intro Ω _ P _ E v hv hs
  let F (t : ℕ) := (toMeasurable P (E t)).indicator (fun _ => ENNReal.ofReal (v t))
  have hm (t : ℕ) : AEMeasurable (F t) P :=
    (measurable_const.indicator (measurableSet_toMeasurable _ _)).aemeasurable
  rw [lintegral_tsum hm]
  have he (t : ℕ) : ∫⁻ ω, F t ω ∂P ≤ ENNReal.ofReal (v t*P.real (E t)) := by
    have hi := lintegral_indicator_const_le (μ := P) (toMeasurable P (E t)) (ENNReal.ofReal (v t))
    rw [measure_toMeasurable] at hi
    rw [ENNReal.ofReal_mul (hv t),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hi
  apply (ENNReal.tsum_le_tsum he).trans_lt
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg (hv t) measureReal_nonneg) hs]
  exact ENNReal.ofReal_lt_top

def finite_penalty_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ) (E : ℕ → Set Ω) (w : ℕ → ℝ),
    (∀ n, 0 ≤ w n) → Summable (fun t => w (k+t+2)*P.real (E t)) →
    (∫⁻ ω, penalty k E w ω ∂P) < ⊤
theorem finite_penalty : finite_penalty_stmt := by
  intro Ω _ P _ k E w hw hs
  classical
  let F (t : ℕ) := (toMeasurable P (E t)).indicator
    (fun _ => ENNReal.ofReal (w (k+t+2)))
  let b := ENNReal.ofReal (w (k+1))
  have h : penalty k E w ≤ fun ω => b+∑' t, F t ω := by
    intro ω
    apply iSup_le
    intro t
    by_cases he : ω ∈ E t
    · rw [stamp,if_pos he]
      have ht := ENNReal.le_tsum (f := fun j => F j ω) t
      have he' := subset_toMeasurable P (E t) he
      have h' : F t ω=ENNReal.ofReal (w (k+t+2)) := Set.indicator_of_mem he' _
      rw [← h']
      exact ht.trans (le_add_of_nonneg_left (zero_le _))
    · rw [stamp,if_neg he]
      exact le_add_of_nonneg_right (zero_le _)
  apply (lintegral_mono h).trans_lt
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    measurable_charge P E (fun t => w (k+t+2)) (fun _ => hw _) hs⟩

def charge (b : ℝ) (n : ℕ) := (n:ℝ)+Real.exp (b*n)

def charge_bound_stmt : Prop := ∀ (b K : ℝ) (n t : ℕ), 0 < b → 0 ≤ K → t ≤ n →
    charge b (n+2) * (2*K*n*Real.exp (-(8*b*n)/2)) ≤
      (2*K*(1/b+1)*(1/b)*Real.exp (2*b)) * Real.exp (-2*b)^t
theorem charge_bound : charge_bound_stmt := by
  intro b K n t hb hk ht
  have h (x : ℝ) : x ≤ 1/b*Real.exp (b*x) := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hb]
    linarith [Real.add_one_le_exp (b*x)]
  have h1 : charge b (n+2) ≤ (1/b+1)*Real.exp (b*((n:ℝ)+2)) := by
    unfold charge
    push_cast
    linarith [h (n+2)]
  have h2 : (2*K*n*Real.exp (-(8*b*n)/2)) ≤
      2*K*(1/b*Real.exp (b*n))*Real.exp (-(8*b*n)/2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h n) (by positivity)) (by positivity)
  apply (mul_le_mul h1 h2 (by positivity) (by positivity)).trans
  calc
    _ = (2*K*(1/b+1)*(1/b)*Real.exp (2*b))*Real.exp (n*(-2*b)) := by
      have he : Real.exp (b*((n:ℝ)+2)) * Real.exp (b*n) * Real.exp (-(8*b*n)/2) =
          Real.exp (2*b) * Real.exp (n*(-2*b)) := by
        rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      linear_combination (2*K*(1/b+1)*(1/b))*he
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr ht) (by linarith))

def summable_charge_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k T : ℕ) (E : ℕ → Set Ω) (e : ℝ), 0 < e →
    (∀ t ≥ T, P.real (E t) ≤ 2*k*(↑(k+t:ℕ):ℝ)*Real.exp (-(e*↑(k+t:ℕ))/2)) →
    Summable (fun t => charge (e/8) (k+t+2)*P.real (E t))
theorem summable_charge : summable_charge_stmt := by
  intro Ω _ P _ k T E e he h
  let b := e/8
  have hb : 0 < b := by unfold b; positivity
  have h8 : 8*b=e := by unfold b; ring
  let A := 2*(k:ℝ)*(1/b+1)*(1/b)*Real.exp (2*b)
  have hs := (summable_geometric_of_lt_one (Real.exp_pos (-2*b)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -2*b < 0))).mul_left A
  rw [← summable_nat_add_iff T] at hs ⊢
  apply Summable.of_nonneg_of_le _ _ hs
  · intro n
    exact mul_nonneg (by unfold charge; positivity) measureReal_nonneg
  · intro n
    have ht := h (n+T) (by omega)
    have hh := charge_bound b k (k+(n+T)) (n+T) hb (by positivity) (by omega)
    rw [h8] at hh
    exact (mul_le_mul_of_nonneg_left ht (by unfold charge; positivity)).trans hh

def exponentialStamp {Ω : Type} (k : ℕ) (E : ℕ → Set Ω) (b : ℝ) :=
  penalty k E (fun t => Real.exp (b*t))

def transient_moments_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k T : ℕ) (E : ℕ → Set Ω) (e : ℝ), 0 < e →
    (∀ t ≥ T, P.real (E t) ≤ 2*k*(↑(k+t:ℕ):ℝ)*Real.exp (-(e*↑(k+t:ℕ))/2)) →
    (∫⁻ ω, firstPermanent k E ω ∂P) < ⊤ ∧
    (∫⁻ ω, exponentialStamp k E (e/8) ω ∂P) < ⊤
theorem transient_moments : transient_moments_stmt := by
  intro Ω _ P _ k T E e he h
  have hc := finite_penalty P k E (charge (e/8))
    (fun n => by unfold charge; positivity) (summable_charge P k T E e he h)
  constructor
  · refine lt_of_le_of_lt (lintegral_mono ?_) hc
    intro ω
    apply iSup_mono
    intro t
    have ht : (stamp k E t ω:ℝ) ≤ charge (e/8) (stamp k E t ω) :=
      le_add_of_nonneg_right (Real.exp_pos _).le
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal ht
  · refine lt_of_le_of_lt (lintegral_mono ?_) hc
    intro ω
    apply iSup_mono
    intro t
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (Nat.cast_nonneg _))

def exponential_transient_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (u : ℝ) (o : β), Function.Injective μ → winner μ o → 0 ≤ u →
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ (X : β → ℕ → Ω → ℝ) (p : Ω → Trace β),
    (∀ i s, HasSubgaussianMGF (errors X i s) s P) →
    (∀ ω, rule (estimates μ X ω) u (p ω)) →
    (∫⁻ ω, firstPermanent (Fintype.card β) (excursions p o a) ω ∂P) < ⊤ ∧
    (∫⁻ ω, exponentialStamp (Fintype.card β) (excursions p o a) c ω ∂P) < ⊤
theorem exponential_transient : exponential_transient_stmt := by
  intro β Ω _ _ _ _ P _ μ u o hi ho hu
  obtain ⟨a,e,T,ha,he,h⟩ := quantitative_tail P μ u o hi ho hu
  exact ⟨a,e/8,ha,by positivity, fun X p hg hp =>
    transient_moments P _ T _ e he (h X p hg hp)⟩

def stamp_order_stmt : Prop := ∀ {Ω : Type} (k : ℕ) (E F : ℕ → Set Ω),
    (∀ t, E t ⊆ F t) → ∀ t ω, stamp k E t ω ≤ stamp k F t ω
theorem stamp_order : stamp_order_stmt := by
  intro Ω k E F h t ω
  classical
  by_cases e : ω ∈ E t
  · rw [stamp,if_pos e,stamp,if_pos (h t e)]
  · rw [stamp,if_neg e,stamp]
    split <;> omega

def gaussian_bold_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (o : β) (X : β → ℕ → Ω → ℝ) (p : Ω → Trace β),
    Function.Injective μ → winner μ o →
    (∀ i, iIndepFun (X i) P) → (∀ i s, P.map (X i s)=gaussianReal 0 1) →
    (∀ ω, rule (estimates μ X ω) 0 (p ω)) →
    (∫⁻ ω, N₀ p o ω ∂P) < ⊤ ∧
    ∃ c : ℝ, 0 < c ∧
      (∫⁻ ω, exponentialStamp (Fintype.card β) (misses p o) c ω ∂P) < ⊤
theorem gaussian_bold : gaussian_bold_stmt := by
  intro β Ω _ _ _ _ P _ μ o X p hi ho hn hx hp
  obtain ⟨a,c,_,hc,h⟩ := exponential_transient P μ 0 o hi ho le_rfl
  have ht := h X p (tape_mgf P X hn hx) hp
  have he (t : ℕ) : misses p o t ⊆ excursions p o a t := fun _ hw he => hw he.1
  have hs := stamp_order (Fintype.card β) _ _ he
  refine ⟨lt_of_le_of_lt (lintegral_mono ?_) ht.1,c,hc,
    lt_of_le_of_lt (lintegral_mono ?_) ht.2⟩
  · intro ω
    apply iSup_mono
    intro t
    exact Nat.cast_le.mpr (hs t ω)
  · intro ω
    apply iSup_mono
    intro t
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs t ω)) hc.le))

def finite_mean_exact_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (o : β) (X : β → ℕ → Ω → ℝ) (p : Ω → Trace β),
    Function.Injective μ → winner μ o →
    (∀ i, iIndepFun (X i) P) → (∀ i s, P.map (X i s)=gaussianReal 0 1) →
    (∀ ω, rule (estimates μ X ω) 0 (p ω)) →
    ∃ D : Ω → ℝ≥0∞, (∫⁻ ω, D ω ∂P) < ⊤ ∧ ∀ ω n,
      D ω ≤ (turn β n:ℝ≥0∞) ↔ ∀ t ≥ n, (p ω).B t=o ∧
        ∀ i, Real.sqrt ((turn β t:ℝ)/Fintype.card β) ≤ (p ω).N t i
theorem finite_mean_exact : finite_mean_exact_stmt := by
  intro β Ω _ _ _ _ P _ μ o X p hi ho hn hx hp
  exact ⟨N₀ p o,(gaussian_bold P μ o X p hi ho hn hx hp).1,sufficient_iff p o⟩

def permanent_measurable_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (k : ℕ) (E : ℕ → Set Ω), (∀ t, MeasurableSet (E t)) → Measurable (firstPermanent k E)
theorem permanent_measurable : permanent_measurable_stmt := by
  intro Ω _ k E h
  classical
  apply Measurable.iSup (f := fun t ω => (stamp k E t ω:ℝ≥0∞))
  intro t
  have he : Measurable (stamp k E t) :=
    Measurable.ite (p := fun ω => ω ∈ E t) (h t) measurable_const measurable_const
  exact (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp he

def obstruction {β Ω : Type} [Fintype β] [DecidableEq β]
    (X : β → ℕ → Ω → ℝ) (μ : β → ℝ) (u : ℝ) (o : β) (a : ℝ) (t : ℕ) : Set Ω :=
  {ω | ∃ p : Trace β, rule (estimates μ X ω) u p ∧ ¬(sufficient p o t ∧ largeAt p a t)}

def common_obstruction_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (u : ℝ) (o : β) (X : β → ℕ → Ω → ℝ),
    Function.Injective μ → winner μ o → 0 ≤ u →
    (∀ i s, HasSubgaussianMGF (errors X i s) s P) →
    ∃ (a e : ℝ) (T : ℕ), 0 < a ∧ 0 < e ∧
    ∀ t ≥ T, P.real (toMeasurable P (obstruction X μ u o a t)) ≤
      2*Fintype.card β*elapsed β t*Real.exp (-(e*elapsed β t)/2)
theorem common_obstruction : common_obstruction_stmt := by
  intro β Ω _ _ _ _ P _ μ u o X hi ho hu hg
  obtain ⟨a,e,ha,he,h⟩ := deterministic_exploration μ u o hi ho hu
  obtain ⟨T,ht⟩ := floor_threshold a ha
  refine ⟨a,e,T,ha,he,?_⟩
  intro t hT
  rw [measureReal_def,measure_toMeasurable,← measureReal_def]
  apply le_trans _ (path_tail P μ X _ _ (by positivity) hg)
  refine measureReal_mono ?_
  rintro ω ⟨p,hp,hbad⟩ hen
  obtain ⟨hb,hl⟩ := h _ _ t hp hen
  refine hbad ⟨⟨hb,?_⟩,hl⟩
  intro i
  rw [turn,Nat.cast_add,Nat.cast_one]
  exact (ht _ _ Fintype.card_pos (hT.trans (Nat.le_add_left _ _))).trans (hl i)

def common_transient_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (u : ℝ) (o : β) (X : β → ℕ → Ω → ℝ),
    Function.Injective μ → winner μ o → 0 ≤ u →
    (∀ i s, HasSubgaussianMGF (errors X i s) s P) →
    ∃ (a : ℝ) (D : Ω → ℝ≥0∞), 0 < a ∧ Measurable D ∧ (∫⁻ ω, D ω ∂P) < ⊤ ∧
    (∀ᵐ ω ∂P, D ω < ⊤) ∧
    ∀ ω (p : Trace β), rule (estimates μ X ω) u p → ∀ t, D ω ≤ (turn β t:ℝ≥0∞) →
      sufficient p o t ∧ largeAt p a t
theorem common_transient : common_transient_stmt := by
  intro β Ω _ _ _ _ P _ μ u o X hi ho hu hg
  obtain ⟨a,e,T,ha,he,h⟩ := common_obstruction P μ u o X hi ho hu hg
  let E (t : ℕ) := toMeasurable P (obstruction X μ u o a t)
  let k := Fintype.card β
  have hm := permanent_measurable k E (fun t => measurableSet_toMeasurable _ _)
  have hf := (transient_moments P k T E e he h).1
  refine ⟨a,firstPermanent k E,ha,hm,hf,ae_lt_top hm hf.ne,?_⟩
  intro ω p hp t ht
  by_contra hn
  exact (first_permanent_iff k t E ω).mp ht t le_rfl
    (subset_toMeasurable P (obstruction X μ u o a t) ⟨p,hp,hn⟩)

/-! Passing from observed rewards to centered tapes leaves the rule
unchanged. Count zero is never queried. -/

def centered {β Ω : Type} (μ : β → ℝ) (Y : β → ℕ → Ω → ℝ)
    (i : β) (s : ℕ) (ω : Ω) := Y i s ω-μ i

def empirical {β Ω : Type} (Y : β → ℕ → Ω → ℝ) (ω : Ω)
    (i : β) (s : ℕ) := (∑ j ∈ range s, Y i j ω)/s

def centered_law_stmt : Prop := ∀ {β Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : β → ℝ) (Y : β → ℕ → Ω → ℝ), (∀ i s, Measurable (Y i s)) →
    (∀ i, iIndepFun (Y i) P) → (∀ i s, P.map (Y i s)=gaussianReal (μ i) 1) →
    (∀ i, iIndepFun (centered μ Y i) P) ∧
    ∀ i s, P.map (centered μ Y i s)=gaussianReal 0 1
theorem centered_law : centered_law_stmt := by
  intro β Ω _ P μ Y hm hi hg
  constructor
  · exact fun i => (hi i).comp (fun _ x => x-μ i)
      (fun _ => measurable_id.sub_const _)
  · intro i s
    change P.map ((fun x => x-μ i) ∘ Y i s) = _
    rw [← Measure.map_map (show Measurable (fun x : ℝ => x-μ i) from measurable_id.sub_const (μ i)) (hm i s),hg,
      gaussianReal_map_sub_const,sub_self]

def empirical_identity_stmt : Prop := ∀ {β Ω : Type} (μ : β → ℝ)
    (Y : β → ℕ → Ω → ℝ) (ω : Ω) (i : β) (s : ℕ), 0 < s →
    estimates μ (centered μ Y) ω i s=empirical Y ω i s
theorem empirical_identity : empirical_identity_stmt := by
  intro β Ω μ Y ω i s hs
  have h : (0:ℝ)<s := by exact_mod_cast hs
  unfold estimates errors centered empirical
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

def centered_rule_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    (μ : β → ℝ) (Y : β → ℕ → Ω → ℝ) (u : ℝ) (ω : Ω) (p : Trace β),
    rule (empirical Y ω) u p → rule (estimates μ (centered μ Y) ω) u p
theorem centered_rule : centered_rule_stmt := by
  intro β Ω _ _ μ Y u ω p h
  refine ⟨h.1,?_⟩
  intro t
  have e (i : β) := empirical_identity μ Y ω i _ (counts_range _ u p h t i).1
  refine ⟨?_,(h.2 t).2⟩
  unfold pairOK score
  simp_rw [e]
  exact (h.2 t).1

def unforced_exploration_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (o : β) (Y : β → ℕ → Ω → ℝ),
    Function.Injective μ → winner μ o → (∀ i s, Measurable (Y i s)) →
    (∀ i, iIndepFun (Y i) P) → (∀ i s, P.map (Y i s)=gaussianReal (μ i) 1) →
    (∀ ω, ∃ p, rule (empirical Y ω) 0 p) ∧
    ∃ (a : ℝ) (D : Ω → ℝ≥0∞), 0 < a ∧ Measurable D ∧ (∫⁻ ω, D ω ∂P) < ⊤ ∧
    (∀ᵐ ω ∂P, D ω < ⊤) ∧
    ∀ ω (p : Trace β), rule (empirical Y ω) 0 p → ∀ t, D ω ≤ (turn β t:ℝ≥0∞) →
      p.B t=o ∧ ∀ i, Real.sqrt ((turn β t:ℝ)/Fintype.card β) ≤ p.N t i ∧
        a*(elapsed β t:ℝ) ≤ p.N t i
theorem unforced_exploration : unforced_exploration_stmt := by
  intro β Ω _ _ _ _ P _ μ o Y hi ho hm hn hg
  obtain ⟨h1,h2⟩ := centered_law P μ Y hm hn hg
  obtain ⟨a,D,ha,hD,hf,hfin,h⟩ := common_transient P μ 0 o (centered μ Y) hi ho
    le_rfl (tape_mgf P _ h1 h2)
  refine ⟨fun ω => trace_exists (empirical Y ω) 0,a,D,ha,hD,hf,hfin,?_⟩
  intro ω p hp t ht
  obtain ⟨⟨hb,hs⟩,hl⟩ := h ω p (centered_rule μ Y 0 ω p hp) t ht
  exact ⟨hb,fun i => ⟨hs i, hl i⟩⟩

/-! The converse effect of inferior ties. First a finite maximal
inequality for one tape. Partition a block into sixteen pieces, control
its values at the left endpoints, then use the same argument on each
piece at a higher normalized threshold. -/

def increment {Ω : Type} (X : ℕ → Ω → ℝ) (a r : ℕ) (ω : Ω) :=
  ∑ j ∈ Ico a (a+r), X j ω

def increments_add_stmt : Prop := ∀ {Ω : Type} (X : ℕ → Ω → ℝ) (a b c : ℕ)
    (ω : Ω), increment X a (b+c) ω =
      increment X a b ω + increment X (a+b) c ω
theorem increments_add : increments_add_stmt := by
  intro Ω X a b c ω
  unfold increment
  rw [← Nat.add_assoc]
  exact (sum_Ico_consecutive (f := fun j => X j ω) (by omega) (by omega)).symm

def increment_mgf_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    iIndepFun X P → (∀ j, HasSubgaussianMGF (X j) 1 P) →
    ∀ a r, HasSubgaussianMGF (increment X a r) r P
theorem increment_mgf : increment_mgf_stmt := by
  intro Ω _ P _ X hi hg a r
  have h := HasSubgaussianMGF.sum_of_iIndepFun (s := Ico a (a+r)) hi
    (c := fun _ => 1) (fun j _ => hg j)
  simpa [increment] using h

def radius (m : ℕ) (x : ℝ) := 4*Real.sqrt x*4^m

def maximal {Ω : Type} (X : ℕ → Ω → ℝ) (a m : ℕ) (x : ℝ) :=
  {ω | ∃ r ≤ 16^m, radius m x < |increment X a r ω|}

def radius_sq_stmt : Prop := ∀ m x, 0 ≤ x → radius m x ^ 2 = 16*x*↑(16^m:ℕ)
theorem radius_sq : radius_sq_stmt := by
  intro m x hx
  unfold radius
  rw [mul_pow,mul_pow,Real.sq_sqrt hx,← pow_mul,Nat.mul_comm m 2,pow_mul]
  push_cast
  ring

def radius_step_stmt : Prop := ∀ m x, 0 ≤ x → radius m (4*x) = radius (m+1) x / 2
theorem radius_step : radius_step_stmt := by
  intro m x _
  unfold radius
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4=2 by
    nlinarith [Real.sqrt_nonneg 4,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4)],pow_succ]
  ring

def block_end_tail_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    (∀ a r, HasSubgaussianMGF (increment X a r) r P) →
    ∀ (a r m : ℕ) (x : ℝ), 0 ≤ x → r ≤ 16^m →
    P.real {ω | radius m x/2 < |increment X a r ω|} ≤ 2*Real.exp (-(2*x))
theorem block_end_tail : block_end_tail_stmt := by
  intro Ω _ P _ X hg a r m x hx hr
  have hpos : 0 ≤ radius m x/2 := by unfold radius; positivity
  by_cases e : r=0
  · subst r
    have he : {ω | radius m x/2 < |increment X a 0 ω|}=∅ := by
      ext ω
      simp [increment,not_lt.mpr hpos]
    rw [he,measureReal_empty]
    positivity
  have h := two_tails P _ r (4*x) (by omega) (by positivity) (hg a r)
  rw [show -(4*x)/2=-(2*x) by ring] at h
  apply le_trans _ h
  refine measureReal_mono ?_
  intro ω hw
  change radius m x/2 < |increment X a r ω| at hw
  change 4*x*r < (increment X a r ω)^2
  have hs := pow_lt_pow_left₀ hw hpos (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs,div_pow,radius_sq m x hx] at hs
  have hu : (r:ℝ) ≤ ↑(16^m:ℕ) := by exact_mod_cast hr
  linarith only [hs,mul_le_mul_of_nonneg_left hu hx]

def missed_piece_stmt : Prop := ∀ {Ω : Type} (X : ℕ → Ω → ℝ)
    (a m : ℕ) (x : ℝ), 0 ≤ x →
    maximal X a (m+1) x ⊆ ⋃ j ∈ range 17,
      ({ω | radius (m+1) x/2 < |increment X a (16^m*j) ω|} ∪
        maximal X (a+16^m*j) m (4*x))
theorem missed_piece : missed_piece_stmt := by
  rintro Ω X a m x hx ω ⟨r,hr,he⟩
  let D := (16:ℕ)^m
  have hd : 0 < D := by unfold D; positivity
  have hj : r / D < 17 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    rw [pow_succ] at hr
    change r ≤ D*16 at hr
    omega
  refine Set.mem_iUnion.mpr ⟨r/D, Set.mem_iUnion.mpr ⟨mem_range.mpr hj,?_⟩⟩
  by_cases hu : radius (m+1) x / 2 < |increment X a (D*(r/D)) ω|
  · exact Or.inl hu
  right
  refine ⟨r%D,(Nat.mod_lt r hd).le,?_⟩
  have e := Nat.div_add_mod r D
  have hh := abs_add_le (increment X a (D*(r/D)) ω)
    (increment X (a+D*(r/D)) (r%D) ω)
  rw [← increments_add,e] at hh
  rw [radius_step m x hx]
  change _ < |increment X (a+D*(r/D)) (r%D) ω|
  linarith

def dyadic_factor_stmt : Prop := ∀ x : ℝ, 50 ≤ x →
    17*(2*Real.exp (-(2*x))+Real.exp (-(4*x))) ≤ Real.exp (-x)
theorem dyadic_factor : dyadic_factor_stmt := by
  intro x hx
  have h : Real.exp (-(4*x)) ≤ Real.exp (-(2*x)) := Real.exp_le_exp.mpr (by linarith)
  have h1 : 51 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(2*x))).le
  rw [← Real.exp_add,show x + -(2*x) = -x by ring] at h2
  linarith

def maximal_tail_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    (∀ a r, HasSubgaussianMGF (increment X a r) r P) →
    ∀ (m a : ℕ) (x : ℝ), 50 ≤ x → P.real (maximal X a m x) ≤ Real.exp (-x)
theorem maximal_tail : maximal_tail_stmt := by
  intro Ω _ P _ X hg m
  induction m with
  | zero =>
    intro a x hx
    have h : maximal X a 0 x ⊆ {ω | radius 0 x/2 < |increment X a 1 ω|} := by
      rintro ω ⟨r,hr,he⟩
      have hn : 0 ≤ radius 0 x := by unfold radius; positivity
      norm_num at hr
      rcases (by omega : r=0 ∨ r=1) with e|e
      · subst r
        simp [increment, not_lt.mpr hn] at he
      · subst r
        exact (half_le_self hn).trans_lt he
    apply (measureReal_mono (μ := P) h).trans
    apply (block_end_tail P X hg a 1 0 x (by linarith) (by decide)).trans
    linarith [dyadic_factor x hx,Real.exp_pos (-(2*x)),Real.exp_pos (-(4*x))]
  | succ m ih =>
    intro a x hx
    apply (measureReal_mono (μ := P) (missed_piece X a m x (by linarith))).trans
    apply (measureReal_biUnion_finset_le _ _).trans
    apply le_trans _ (dyadic_factor x hx)
    have ht : (17:ℝ)*(2*Real.exp (-(2*x))+Real.exp (-(4*x))) =
        ∑ _j ∈ range 17, (2*Real.exp (-(2*x))+Real.exp (-(4*x))) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      norm_num
    rw [ht]
    apply sum_le_sum
    intro j hj
    apply (measureReal_union_le _ _).trans
    have hr : 16^m*j ≤ 16^(m+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))
    exact add_le_add (block_end_tail P X hg _ _ _ x (by linarith) hr)
      (ih _ _ (by linarith))

def tame (m : ℕ) (x : ℝ) : Set (ℕ → ℝ) :=
  {y | ∀ j ≤ m, ∀ r ≤ 16^j, |∑ k ∈ range r, y k| ≤ radius j x}

def measurable_tame_stmt : Prop := ∀ m x, MeasurableSet (tame m x)
theorem measurable_tame : measurable_tame_stmt := by
  intro m x
  unfold tame
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
    MeasurableSet.iInter (fun r => MeasurableSet.iInter (fun _ => ?_))))
  exact measurableSet_le (Finset.measurable_fun_sum _ (fun k _ => measurable_pi_apply k)).abs
    measurable_const

def tame_bound_stmt : Prop := ∀ (y : ℕ → ℝ) (m : ℕ) (x : ℝ),
    0 ≤ x → y ∈ tame m x → ∀ r ≤ 16^m, (∑ k ∈ range r, y k)^2 ≤ 256*x*r
theorem tame_bound : tame_bound_stmt := by
  intro y m x hx
  induction m with
  | zero =>
    intro h r hr
    have hu := h 0 le_rfl r hr
    have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,radius_sq 0 x hx] at he
    norm_num at hr
    rcases (by omega : r=0 ∨ r=1) with e|e
    · simp [e]
    · rw [e] at he ⊢
      norm_num at he ⊢
      linarith
  | succ m ih =>
    intro h r hr
    by_cases he : r ≤ 16^m
    · exact ih (fun j hj => h j (by omega)) r he
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h (m+1) le_rfl r hr) 2
    rw [sq_abs,radius_sq _ _ hx,pow_succ (16:ℕ) m,Nat.cast_mul,Nat.cast_ofNat] at h1
    have h2 : (↑(16^m:ℕ):ℝ) ≤ r := by exact_mod_cast (le_of_not_ge he)
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hx]

def tame_tail_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    iIndepFun X P → (∀ j, HasSubgaussianMGF (X j) 1 P) →
    ∀ (m : ℕ) (x : ℝ), 50 ≤ x →
    P.real {ω | (fun j => X j ω) ∉ tame m x} ≤ ((m:ℝ)+1)*Real.exp (-x)
theorem tame_tail : tame_tail_stmt := by
  intro Ω _ P _ X hi hg m x hx
  have hs : {ω | (fun j => X j ω) ∉ tame m x} ⊆ ⋃ j ∈ range (m+1), maximal X 0 j x := by
    intro ω h
    change ¬(∀ j ≤ m, ∀ r ≤ 16^j, |∑ k ∈ range r, X k ω| ≤ radius j x) at h
    push Not at h
    obtain ⟨j,hj,r,hr,he⟩ := h
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
      ⟨mem_range.mpr (by omega),r,hr,?_⟩⟩
    simpa [increment] using he
  apply (measureReal_mono (μ := P) hs).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  have hh := sum_le_sum (s := range (m+1)) (fun j _ =>
    maximal_tail P X (increment_mgf P X hi hg) j 0 x hx)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  exact hh

/-! A sharper estimate also gives a necessity result for positive
logarithmic penalties. -/

def gaussianConstant := (Real.sqrt (2*Real.pi))⁻¹
def normalLower (a : ℝ) := gaussianConstant*Real.exp (-(a+1)^2/2)

def normal_lower_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
    Measurable X → P.map X=gaussianReal 0 1 →
    ∀ a : ℝ, 0 ≤ a → normalLower a ≤ P.real {ω | X ω ≤ -a}
theorem normal_lower : normal_lower_stmt := by
  intro Ω _ P _ X hm hg a ha
  let J := Set.Icc (-a-1) (-a)
  have h (x : ℝ) (hx : x ∈ J) : normalLower a ≤ gaussianPDFReal 0 1 x := by
    rw [gaussianPDFReal,normalLower,gaussianConstant,NNReal.coe_one,mul_one,mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h1 := hx.1
    have h2 := hx.2
    nlinarith [sq_le_sq' (show -(a+1) ≤ x by linarith) (show x ≤ a+1 by linarith)]
  have hJ : volume J ≠ ⊤ := by unfold J; rw [Real.volume_Icc]; finiteness
  have h1 := setIntegral_mono_on (integrableOn_const (C := normalLower a) hJ)
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc h
  rw [setIntegral_const,Real.volume_real_Icc,show -a-(-a-1)=1 by ring,
    max_eq_left zero_le_one,one_smul] at h1
  have h2 : 0 ≤ normalLower a := by unfold normalLower gaussianConstant; positivity
  have hs : X ⁻¹' J ⊆ {ω | X ω ≤ -a} := fun _ he => he.2
  apply le_trans _ (measureReal_mono (μ := P) hs)
  rw [measureReal_def,← Measure.map_apply hm (show MeasurableSet J from measurableSet_Icc),
    hg,gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal (h2.trans h1)]
  exact h1

def isolated {β Ω : Type} (X : β → ℕ → Ω → ℝ) (o : β) (m : ℕ) (x a : ℝ) : Set Ω :=
  {ω | X o 0 ω ≤ -a ∧ ∀ i, i ≠ o → (fun j => X i j ω) ∈ tame m x}

def independent_tapes {β Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : β → ℕ → Ω → ℝ) (o : β) :=
  ∀ i, i ≠ o → IndepFun (X o 0) (fun ω j => X i j ω) P

def measurable_isolated_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (X : β → ℕ → Ω → ℝ) (o : β) (m : ℕ) (x a : ℝ),
    (∀ i j, Measurable (X i j)) → MeasurableSet (isolated X o m x a)
theorem measurable_isolated : measurable_isolated_stmt := by
  intro β Ω _ _ X o m x a hm
  unfold isolated
  simp only [Set.setOf_and,Set.setOf_forall]
  apply MeasurableSet.inter (measurableSet_le (hm o 0) measurable_const)
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => ?_))
  exact (measurable_pi_lambda _ (hm i)) (measurable_tame m x)

def isolated_sharp_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : β → ℕ → Ω → ℝ) (o : β) (m : ℕ) (x a : ℝ),
    (∀ i j, Measurable (X i j)) → (∀ i, iIndepFun (X i) P) →
    (∀ i j, P.map (X i j)=gaussianReal 0 1) → independent_tapes P X o →
    50 ≤ x → 1 ≤ a → (Fintype.card β:ℝ)*(m+1)*Real.exp (-x) ≤ 1/2 →
    normalLower a/2 ≤ P.real (isolated X o m x a)
theorem isolated_sharp : isolated_sharp_stmt := by
  intro β Ω _ _ _ P _ X o m x a hm hi hg hind hx ha hk
  let H := (X o 0) ⁻¹' Set.Iic (-a)
  let B (i : β) := (fun ω j => X i j ω) ⁻¹' (tame m x)ᶜ
  have h (i : β) (hne : i ≠ o) : P.real (H ∩ B i) ≤
      P.real H*((m+1)*Real.exp (-x)) := by
    have h1 := (hind i hne).measure_inter_preimage_eq_mul (Set.Iic (-a)) (tame m x)ᶜ
      measurableSet_Iic (measurable_tame m x).compl
    have h2 : P.real (H ∩ B i)=P.real H*P.real (B i) := by
      unfold H B
      rw [measureReal_def,h1,ENNReal.toReal_mul]
      rfl
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (tame_tail P (X i) (hi i) (fun s => gaussian_mgf P _ (hg i s)) m x hx)
      measureReal_nonneg
  have hu : P.real (⋃ i ∈ univ.erase o, H ∩ B i) ≤ P.real H/2 := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (sum_le_sum (s := univ.erase o) (fun i he => h i (mem_erase.mp he).1)).trans
    rw [sum_const,nsmul_eq_mul]
    have h1 : ((univ.erase o).card:ℝ) ≤ Fintype.card β := by
      exact_mod_cast card_le_univ _
    have hn : 0 ≤ P.real H := measureReal_nonneg
    apply (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_left hk hn]
  have he : H ⊆ isolated X o m x a ∪ (⋃ i ∈ univ.erase o, H ∩ B i) := by
    intro ω hw
    by_cases e : ∀ i, i ≠ o → (fun j => X i j ω) ∈ tame m x
    · exact Or.inl ⟨hw,e⟩
    push Not at e
    obtain ⟨i,hne,hb⟩ := e
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨mem_erase.mpr ⟨hne,mem_univ _⟩,hw,hb⟩⟩)
  have hl : normalLower a ≤ P.real H := normal_lower P _ (hm o 0) (hg o 0) a (by linarith)
  have hd := (measureReal_mono (μ := P) he).trans (measureReal_union_le _ _)
  linarith

/-! A hidden winner among at least two tied alternatives. -/

def uniform_rivals {β : Type} (μ : β → ℝ) (o : β) :=
  0 < μ o ∧ ∀ i, i ≠ o → μ i=0

def two_rivals {β : Type} (o : β) :=
  ∃ i j, i ≠ o ∧ j ≠ o ∧ i ≠ j

def available_rival_stmt : Prop := ∀ {β : Type} (o b : β), two_rivals o →
    ∃ i, i ≠ o ∧ i ≠ b
theorem available_rival : available_rival_stmt := by
  rintro β o b ⟨i,j,hi,hj,hij⟩
  by_cases he : i=b
  · subst b
    exact ⟨j,hj,hij.symm⟩
  exact ⟨i,hi,he⟩

def rival_score_stmt : Prop := ∀ s n a b A : ℝ,
    1 ≤ s → 1 ≤ n → s*a^2 ≤ A^2 → n*b^2 ≤ A^2 → cost s n a b ≤ 3*A^2
theorem rival_score : rival_score_stmt := by
  intro s n a b A hs hn h1 h2
  have h := index_ceiling s n a b 0 0 0 (A^2) 0 hs hn le_rfl (by norm_num)
    (by simpa using h1) (by simpa using h2)
  simpa using h

def tape_scale (x : ℝ) := 16*Real.sqrt x
def threshold (d x : ℝ) := (d+128)*Real.sqrt x

def isolated_means_stmt : Prop := ∀ {β Ω : Type}
    (μ : β → ℝ) (X : β → ℕ → Ω → ℝ) (ω : Ω) (o : β) (m : ℕ) (x : ℝ),
    uniform_rivals μ o → 50 ≤ x → ω ∈ isolated X o m x (threshold (μ o) x) →
    estimates μ X ω o 1 ≤ -8*tape_scale x ∧
    ∀ i, i ≠ o → ∀ s : ℕ, 1 ≤ s → s ≤ 16^m → (s:ℝ)*(estimates μ X ω i s)^2 ≤ (tape_scale x)^2
theorem isolated_means : isolated_means_stmt := by
  intro β Ω μ X ω o m x h hx he
  have hx' : 0 ≤ x := by linarith
  constructor
  · have hs : 1 ≤ Real.sqrt x := (Real.one_le_sqrt).mpr (by linarith)
    have hd := mul_le_mul_of_nonneg_left hs h.1.le
    have h1 := he.1
    unfold threshold at h1
    simp only [estimates,errors,tape_scale,Nat.cast_one,div_one,sum_range_one]
    linarith
  · intro i hi s hs hsm
    have hs' : (0:ℝ)<s := by exact_mod_cast hs
    have ht : (errors X i s ω)^2 ≤ 256*x*s :=
      tame_bound _ _ _ hx' (he.2 i hi) _ hsm
    rw [estimates, h.2 i hi, zero_add, tape_scale, mul_pow, Real.sq_sqrt hx']
    field_simp
    linarith

def rareScale (k n : ℕ) : ℝ := 50+2*(k:ℝ)+2*n

def rare_scale_bound_stmt : Prop := ∀ k n : ℕ,
    50 ≤ rareScale k n ∧
    (k:ℝ)*((↑(n^2:ℕ):ℝ)+1)*Real.exp (-rareScale k n) ≤ 1/2
theorem rare_scale_bound : rare_scale_bound_stmt := by
  intro k n
  constructor
  · unfold rareScale
    linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) k]
  · have hk : 2*(k:ℝ) ≤ Real.exp (50+2*k) := by
      linarith [Real.add_one_le_exp (50+2*(k:ℝ))]
    have hn : (↑(n^2:ℕ):ℝ)+1 ≤ Real.exp (2*n) := by
      rw [two_mul, Real.exp_add,Nat.cast_pow]
      nlinarith [Real.add_one_le_exp (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
    have he := mul_le_mul hk hn (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at he
    rw [Real.exp_neg,← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    unfold rareScale
    linarith only [he]

def moment_floor_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Set Ω) (D : Ω → ℝ≥0∞)
    (m : ℕ) (p q : ℝ), MeasurableSet E → 0 < p →
    (∀ ω ∈ E, (m:ℝ≥0∞) ≤ D ω) → q ≤ P.real E →
    ENNReal.ofReal ((m:ℝ)^p*q) ≤ ∫⁻ ω, (D ω)^p ∂P
theorem moment_floor : moment_floor_stmt := by
  intro Ω _ P _ E D m p q hm hp h he
  have hl : E.indicator (fun _ => (m:ℝ≥0∞)^p) ≤ fun ω => (D ω)^p := by
    intro ω
    by_cases e : ω ∈ E
    · rw [Set.indicator_of_mem e]
      exact ENNReal.rpow_le_rpow (h ω e) hp.le
    rw [Set.indicator_of_notMem e]
    exact zero_le _
  have ht := lintegral_mono (μ := P) hl
  rw [lintegral_indicator_const hm] at ht
  apply le_trans _ ht
  apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by positivity))).trans
  rw [ENNReal.ofReal_mul (by positivity),measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ENNReal.ofReal_natCast]

def exponent_unbounded_stmt : Prop := ∀ (a b c L : ℝ), 0 < a →
    ∃ n : ℕ, L ≤ Real.exp (a*(n:ℝ)^2-b*(c+2*n))/2
theorem exponent_unbounded : exponent_unbounded_stmt := by
  intro a b c L ha
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((2*b+1)/a) (2*L+b*c))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  have h3 := (div_lt_iff₀ ha).mp h1
  refine ⟨n,?_⟩
  have h4 := mul_le_mul_of_nonneg_right h3.le (Nat.cast_nonneg (α := ℝ) n)
  linarith [Real.add_one_le_exp (a*(n:ℝ)^2-b*(c+2*n))]

/-! The logarithmic challenger test at all leader counts. -/

def extra (u v : ℝ) := Real.sqrt (2*u*(1+Real.log v))

def log_score_stmt : Prop := ∀ s n L a h A u : ℝ, 1 ≤ n → n ≤ s → s ≤ L → 0 < A → 0 ≤ u →
    -A ≤ a → h ≤ -8*A-extra u L →
    3*A^2+u*Real.log n < cost s 1 a h
theorem log_score : log_score_stmt := by
  intro s n L a h A u hn hns hl ha hu hlo hh
  have hs : 1 ≤ s := hn.trans hns
  have hs' : 0 < s := by linarith
  have hn' : 0 < n := by linarith
  have hg := Real.log_nonneg (hs.trans hl)
  have hx : 0 ≤ extra u L := Real.sqrt_nonneg _
  have hx2 : (extra u L)^2=2*u*(1+Real.log L) := Real.sq_sqrt (by positivity)
  have he : 1/s ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hs).trans (by norm_num)
  have hp : 7*A+extra u L ≤ a-h := by linarith
  have hv : Real.log n*(1/s) ≤ 1 := by
    rw [mul_one_div,div_le_iff₀ hs']
    linarith [Real.log_le_sub_one_of_pos hn']
  have hd := pow_le_pow_left₀ (show 0 ≤ 7*A+extra u L by positivity) hp 2
  have h1 := mul_le_mul_of_nonneg_left hv hu
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hn' (hns.trans hl)) hu
  have h3 := mul_le_mul_of_nonneg_left he (sq_nonneg A)
  unfold cost
  rw [lt_div_iff₀ (by positivity),div_one]
  linarith only [hd,hx2,h1,h2,h3,mul_nonneg ha.le hx,sq_pos_of_pos ha]

def log_blocked_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (M : β → ℕ → ℝ) (N : β → ℕ) (b c o : β) (A L u : ℝ),
    0 < A → 1 ≤ L → 0 ≤ u → two_rivals o → pairOK M u N b c →
    N o=1 → M o 1 ≤ -8*A-extra u L →
    (∀ i, i ≠ o → 1 ≤ (N i:ℝ) ∧ (N i:ℝ)*(M i (N i))^2 ≤ A^2 ∧ (N i:ℝ) ≤ L) →
    b ≠ o ∧ chooseArm N b c ≠ o
theorem log_blocked : log_blocked_stmt := by
  intro β _ _ M N b c o A L u ha _ hu h2 hp hn hm h
  have hl (i : β) (hi : i ≠ o) : -A ≤ M i (N i) := by
    have hs := mul_le_mul_of_nonneg_right (h i hi).1 (sq_nonneg (M i (N i)))
    nlinarith [(h i hi).2.1]
  obtain ⟨i,hi,hb⟩ := available_rival o b h2
  have eb : b ≠ o := by
    intro e
    have he := hp.1 i
    rw [e,hn] at he
    linarith [hl i hi,show 0 ≤ extra u L from Real.sqrt_nonneg _]
  refine ⟨eb,?_⟩
  unfold chooseArm
  split
  · exact eb
  · rename_i e
    intro ec
    have he := hp.2.2 i hb
    rw [ec] at he
    simp only [score,hn,Nat.cast_one,Real.log_one,mul_zero,add_zero] at he
    have hd := rival_score _ _ _ _ A (h b eb).1 (h i hi).1 (h b eb).2.1 (h i hi).2.1
    have hle : (N i:ℝ) ≤ N b := Nat.cast_le.mpr (challenger_balance N b i hb e)
    have hx := log_score _ _ _ _ _ _ _ (h i hi).1 hle (h b eb).2.2 ha hu (hl b eb) hm
    exact hx.not_ge (he.trans (add_le_add hd le_rfl))

def log_stays_hidden_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (M : β → ℕ → ℝ) (p : Trace β) (o : β) (A u : ℝ) (n : ℕ),
    0 < A → 0 ≤ u → 0 < n → two_rivals o → rule M u p →
    M o 1 ≤ -8*A-extra u n →
    (∀ i, i ≠ o → ∀ s : ℕ, 1 ≤ s → s ≤ n → (s:ℝ)*(M i s)^2 ≤ A^2) →
    ∀ t, elapsed β t ≤ n → p.N t o=1 ∧ p.B t ≠ o ∧
      chooseArm (p.N t) (p.B t) (p.C t) ≠ o
theorem log_stays_hidden : log_stays_hidden_stmt := by
  intro β _ _ M p o A u n ha hu hn h2 hp hm h t
  have e (j : ℕ) (hj : elapsed β j ≤ n) (he : p.N j o=1) :
      p.B j ≠ o ∧ chooseArm (p.N j) (p.B j) (p.C j) ≠ o := by
    apply log_blocked _ _ _ _ _ A _ _ ha (by exact_mod_cast hn) hu h2 (hp.2 j).1 he hm
    intro i hi
    have hs := counts_range _ _ _ hp j i
    exact ⟨by exact_mod_cast hs.1,h i hi _ hs.1 (hs.2.trans hj),
      Nat.cast_le.mpr (hs.2.trans hj)⟩
  induction t with
  | zero =>
    intro hk
    have he : p.N 0 o=1 := by rw [hp.1]
    exact ⟨he,e 0 hk he⟩
  | succ t ih =>
    intro hk
    obtain ⟨he,_,hc⟩ := ih (le_trans (Nat.le_succ _) hk)
    have he' : p.N (t+1) o=1 := by rw [(hp.2 t).2,bump,if_neg hc.symm,he]
    exact ⟨he',e (t+1) hk he'⟩

def deep (d x u : ℝ) (m : ℕ) := threshold d x + extra u (↑(16^m:ℕ))

def log_hidden_delay_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    (μ : β → ℝ) (X : β → ℕ → Ω → ℝ) (p : Ω → Trace β) (o : β)
    (m : ℕ) (x u : ℝ), uniform_rivals μ o → two_rivals o → 50 ≤ x → 0 ≤ u →
    (∀ ω, rule (estimates μ X ω) u (p ω)) →
    ∀ ω ∈ isolated X o m x (deep (μ o) x u m), (↑(16^m:ℕ):ℝ≥0∞) ≤ N₀ p o ω
theorem log_hidden_delay : log_hidden_delay_stmt := by
  intro β Ω _ _ μ X p o m x u h h2 hx hu hp ω hw
  let k := Fintype.card β
  let t := 16^m-k
  let v := extra u (↑(16^m:ℕ))
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hl : X o 0 ω ≤ -(threshold (μ o) x + v) := hw.1
  have wo : ω ∈ isolated X o m x (threshold (μ o) x) := ⟨by linarith,hw.2⟩
  have hs := le_iSup (fun j => (stamp k (misses p o) j ω:ℝ≥0∞)) t
  apply le_trans _ hs
  apply Nat.cast_le.mpr
  unfold stamp
  split
  · unfold t; omega
  · rename_i hn
    by_cases hk : 16^m ≤ k+1
    · exact hk
    have he : elapsed β t ≤ 16^m := by
      change k+(16^m-k) ≤ 16^m
      omega
    have hr := (isolated_means μ X ω o m x h hx wo).2
    have ha : 0 < tape_scale x := by
      have h0 : 0 < x := by linarith
      unfold tape_scale; positivity
    have hm : estimates μ X ω o 1 ≤ -8*tape_scale x-v := by
      have hh : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
      have hd := mul_le_mul_of_nonneg_left hh h.1.le
      unfold threshold at hl
      simp only [estimates,errors,tape_scale,Nat.cast_one,div_one,sum_range_one]
      linarith
    have hb := (log_stays_hidden _ _ o _ _ _ ha hu (by positivity) h2 (hp ω) hm hr t he).2.1
    exact (hn (fun h' => hb h'.1)).elim

def coefficient_slack_stmt : Prop := ∀ u s : ℝ, 0 ≤ u → u < s →
    ∃ η : ℝ, 0 < η ∧ (1+η)*u<s
theorem coefficient_slack : coefficient_slack_stmt := by
  intro u s hu hs
  let η := (s-u)/(1+u)
  have h : 0 < η := div_pos (sub_pos.mpr hs) (by positivity)
  have e : η*(1+u)=s-u := div_mul_cancel₀ _ (by positivity)
  exact ⟨η,h,by linarith⟩

def two_squares_stmt : Prop := ∀ z y η : ℝ, 0 < η →
    (z+y)^2 ≤ (1+η)*z^2+(1+1/η)*y^2
theorem two_squares : two_squares_stmt := by
  intro z y η h
  field_simp
  nlinarith only [sq_nonneg (η*z-y)]

def lossCoefficient (d u η : ℝ) := (1+η)*u+(1+1/η)*(d+129)^2/2

def deep_limit_stmt : Prop := ∀ d x u η : ℝ, 0 < d → 1 ≤ x → 0 ≤ u → 0 < η →
    ∀ m, (deep d x u m+1)^2/2 ≤
      (1+η)*u*((m:ℝ)*Real.log 16)+lossCoefficient d u η*x
theorem deep_limit : deep_limit_stmt := by
  intro d x u η hd hx hu hη m
  have hx' : 0 < x := by linarith
  let z := extra u (↑(16^m:ℕ))
  let y := threshold d x + 1
  have he : deep d x u m+1 = z+y := by unfold deep z y; ring
  have hz : z^2=2*u*(1+(m:ℝ)*Real.log 16) := by
    unfold z extra
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have h16 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)
    exact Real.sq_sqrt (by positivity)
  have hy : y^2 ≤ (d+129)^2*x := by
    have h : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
    have k : y ≤ (d+129)*Real.sqrt x := by unfold y threshold; linarith
    have l := pow_le_pow_left₀ (show 0 ≤ y by unfold y threshold; positivity) k 2
    rwa [mul_pow, Real.sq_sqrt hx'.le] at l
  have h := two_squares z y η hη
  rw [hz] at h
  rw [he,lossCoefficient]
  linarith only [h,mul_le_mul_of_nonneg_left hy (show 0 ≤ 1+1/η by positivity),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ (1+η)*u by positivity)]

def normal_charge_stmt : Prop := ∀ d u η s : ℝ, 0 < d → 0 ≤ u → 0 < η →
    ∀ k n : ℕ,
    gaussianConstant * (Real.exp (((s-(1+η)*u)*Real.log 16)*(n:ℝ)^2 -
      lossCoefficient d u η*(50+2*k+2*n))/2) ≤
    (↑(16^(n^2):ℕ):ℝ)^s * (normalLower (deep d (rareScale k n) u (n^2))/2)
theorem normal_charge : normal_charge_stmt := by
  intro d u η s hd hu he k n
  have hx : 1 ≤ rareScale k n := le_trans (by norm_num : (1:ℝ) ≤ 50) (rare_scale_bound k n).1
  have h := deep_limit d _ u η hd hx hu he (n^2)
  rw [Nat.cast_pow] at h
  rw [normalLower,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_def_of_pos (by positivity),
    Real.log_pow,Nat.cast_pow]
  rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm (Real.exp _) gaussianConstant,
    ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by unfold gaussianConstant; positivity)
  apply Real.exp_le_exp.mpr
  unfold rareScale at *
  linarith only [h]

def moment_obstruction_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (o : β) (X : β → ℕ → Ω → ℝ) (p : Ω → Trace β) (u : ℝ),
    uniform_rivals μ o → two_rivals o → 0 ≤ u →
    (∀ i j, Measurable (X i j)) → (∀ i, iIndepFun (X i) P) →
    (∀ i j, P.map (X i j)=gaussianReal 0 1) → independent_tapes P X o →
    (∀ ω, rule (estimates μ X ω) u (p ω)) →
    ∀ s : ℝ, u < s → (∫⁻ ω, (N₀ p o ω)^s ∂P) = ⊤
theorem moment_obstruction : moment_obstruction_stmt := by
  intro β Ω _ _ _ P _ μ o X p u h h2 hu hm hi hg hind hp s hs
  by_contra hfin
  let I := ∫⁻ ω, (N₀ p o ω)^s ∂P
  let K := Fintype.card β
  obtain ⟨η,he,hη⟩ := coefficient_slack u s hu hs
  have hlog : 0 < (s-(1+η)*u)*Real.log 16 :=
    mul_pos (sub_pos.mpr hη) (Real.log_pos (by norm_num))
  have hG : 0 < gaussianConstant := by unfold gaussianConstant; positivity
  obtain ⟨n,hn⟩ := exponent_unbounded _ (lossCoefficient (μ o) u η) (50+2*K)
    ((I.toReal+1)/gaussianConstant) hlog
  let x := rareScale K n
  let a := deep (μ o) x u (n^2)
  obtain ⟨hx,hk⟩ := rare_scale_bound K n
  have ha : 1 ≤ a := by
    have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by unfold x; linarith)
    unfold a deep threshold
    exact le_add_of_le_of_nonneg
      (one_le_mul_of_one_le_of_one_le (by linarith [h.1]) h1) (Real.sqrt_nonneg _)
  have hv := isolated_sharp P X o (n^2) x a hm hi hg hind hx ha hk
  have ht := moment_floor P _ (N₀ p o) _ s _ (measurable_isolated _ _ _ _ _ hm)
    (hu.trans_lt hs) (log_hidden_delay μ X p o (n^2) x u h h2 hx hu hp) hv
  have hupper := (ENNReal.ofReal_le_iff_le_toReal hfin).mp ht
  have ht' := (normal_charge (μ o) u η s h.1 hu he K n).trans hupper
  have hlow := (div_le_iff₀ hG).mp hn
  unfold I at hlow
  linarith only [ht',hlow]

def tied_example_stmt : Prop := ∃ (o : Fin 3) (μ : Fin 3 → ℝ),
    two_rivals o ∧ uniform_rivals μ o ∧ winner μ o ∧
    ∀ (M : Fin 3 → ℕ → ℝ) (u : ℝ), ∃ p, rule M u p
theorem tied_example : tied_example_stmt := by
  refine ⟨0,fun i => if i=0 then 1 else 0,⟨1,2,by decide,by decide,by decide⟩,?_,?_,
    fun M u => trace_exists M u⟩
  · exact ⟨by simp, fun i h => by simp [h]⟩
  · intro i h
    simp [h]

def infinite_moments_plain_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (o : β) (X : β → ℕ → Ω → ℝ) (p : Ω → Trace β),
    uniform_rivals μ o → two_rivals o →
    (∀ i j, Measurable (X i j)) → (∀ i, iIndepFun (X i) P) →
    (∀ i j, P.map (X i j)=gaussianReal 0 1) → independent_tapes P X o →
    (∀ ω, rule (estimates μ X ω) 0 (p ω)) →
    ∀ s : ℝ, 0 < s → (∫⁻ ω, (N₀ p o ω)^s ∂P) = ⊤
theorem infinite_moments_plain : infinite_moments_plain_stmt := by
  intro β Ω _ _ _ P _ μ o X p h h2 hm hi hg hind hp
  exact moment_obstruction P μ o X p 0 h h2 le_rfl hm hi hg hind hp

/-! Design and tracking. Here β indexes only the challengers. The
winner is written separately. We verify that every positive vector of
gaps admits a unique scalar design root. -/

def inverseRoot {β : Type} [Fintype β] (d : β → ℝ) (x : ℝ) :=
  ∑ i, (d i/(x-d i))^2

def root_continuous_stmt : Prop := ∀ {β : Type} [Fintype β] (d : β → ℝ)
    (A B : ℝ), (∀ i, d i < A) → ContinuousOn (inverseRoot d) (Set.Icc A B)
theorem root_continuous : root_continuous_stmt := by
  intro β _ d A B h
  unfold inverseRoot
  apply continuousOn_finset_sum
  intro i _
  apply ContinuousOn.pow
  apply ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
  exact fun _ hx => (sub_pos.mpr ((h i).trans_le hx.1)).ne'

def root_above_stmt : Prop := ∀ {β : Type} [Fintype β] (d : β → ℝ) (D : ℝ),
    0 < D → (∀ i, 0 < d i) → (∀ i, d i ≤ D) →
    inverseRoot d (((Fintype.card β:ℝ)+2)*D) ≤ 1
theorem root_above : root_above_stmt := by
  intro β _ d D hD h hd
  let k : ℝ := Fintype.card β
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have he (i : β) : (d i/((k+2)*D-d i))^2 ≤ (1/(k+1))^2 := by
    have hu : 0 < (k+2)*D-d i := by nlinarith [hd i]
    apply pow_le_pow_left₀ (div_pos (h i) hu).le
    rw [div_le_div_iff₀ hu (by positivity)]
    nlinarith [hd i]
  unfold inverseRoot
  apply (sum_le_sum (s := univ) (fun i _ => he i)).trans
  rw [sum_const,nsmul_eq_mul,card_univ]
  change k*(1/(k+1))^2 ≤ 1
  field_simp
  nlinarith

def design_root_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] (d : β → ℝ),
    (∀ i, 0 < d i) → ∃ x, 0 < x ∧ (∀ i, 2*d i ≤ x) ∧ inverseRoot d x=1
theorem design_root : design_root_stmt := by
  intro β _ _ d h
  obtain ⟨j,_,hj⟩ := exists_max_image univ d univ_nonempty
  have ht (i : β) := hj i (mem_univ _)
  have hD := h j
  let B := ((Fintype.card β:ℝ)+2)*d j
  have hab : 2*d j ≤ B := by
    unfold B
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card β)) hD.le]
  have hl : 1 ≤ inverseRoot d (2*d j) := by
    have he := single_le_sum (f := fun i => (d i/(2*d j-d i))^2)
      (fun i _ => sq_nonneg _) (mem_univ j)
    dsimp only at he
    rwa [show 2*d j-d j=d j by ring,div_self hD.ne',one_pow] at he
  have hr := root_above d (d j) hD h ht
  have hc := root_continuous d (2*d j) B (fun i => by linarith [ht i])
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hab hc (show (1:ℝ) ∈
    Set.Icc (inverseRoot d B) (inverseRoot d (2*d j)) from ⟨hr,hl⟩)
  exact ⟨x,(show 0 < 2*d j by positivity).trans_le hx.1,fun i =>
    (mul_le_mul_of_nonneg_left (ht i) (by norm_num : (0:ℝ) ≤ 2)).trans hx.1,he⟩

def root_strict_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] (d : β → ℝ)
    (x y : ℝ), (∀ i, 0 < d i) → (∀ i, d i < x) → x < y →
    inverseRoot d y < inverseRoot d x
theorem root_strict : root_strict_stmt := by
  intro β _ _ d x y h hd he
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro i _
  have h1 := sub_pos.mpr (hd i)
  have h2 := sub_pos.mpr ((hd i).trans he)
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_left (h i) h1 (sub_lt_sub_right he _))
    (div_pos (h i) h2).le (by decide : (2:ℕ) ≠ 0)

def unique_root_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] (d : β → ℝ),
    (∀ i, 0 < d i) → ∃! x, (∀ i, d i < x) ∧ inverseRoot d x=1
theorem unique_root : unique_root_stmt := by
  intro β _ _ d h
  obtain ⟨x,_,hb,he⟩ := design_root d h
  have hl (i) : d i < x := by linarith [hb i,h i]
  refine ⟨x,⟨hl,he⟩,?_⟩
  rintro y ⟨hy,hf⟩
  rcases lt_trichotomy y x with hm|hm|hm
  · linarith [root_strict d y x h hy hm]
  · exact hm
  · linarith [root_strict d x y h hl hm]

structure Design {β : Type} [Fintype β] (g : β → ℝ) where
  x : ℝ
  a : β → ℝ
  gap : ∀ i, 0 < g i
  pos : 0 < x
  ap : ∀ i, 0 < a i
  eq : ∀ i, x*g i^2*a i=1+a i
  anchor : ∑ i, a i^2=1

def design_exists_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] (g : β → ℝ),
    (∀ i, 0 < g i) → Nonempty (Design g)
theorem design_exists : design_exists_stmt := by
  intro β _ _ g hg
  let d (i) := 1/g i^2
  have hd (i) : 0 < d i := by
    unfold d
    have := hg i
    positivity
  obtain ⟨x,hx,hb,he⟩ := design_root d hd
  have ht (i) : 0 < x-d i := by linarith [hb i,hd i]
  refine ⟨⟨x,(fun i => d i/(x-d i)),hg,hx,fun i => div_pos (hd i) (ht i),?_,he⟩⟩
  intro i
  have hk : d i*g i^2=1 := one_div_mul_cancel (by have := hg i; positivity)
  have hu := ht i
  field_simp
  linear_combination x*hk

variable {β : Type} [Fintype β] {g : β → ℝ}

def W (D : Design g) := 1/(1 + ∑ i, D.a i)
def rate (D : Design g) := W D/(2*D.x)
def rho (D : Design g) (i : β) := W D*D.a i*(1+D.a i)
def disp (D : Design g) (i : β) := g i/(1+D.a i)
def ideal (D : Design g) (i : β) := W D*D.a i

def weight_positive_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g),
    0 < W D ∧ 0 < rate D
theorem weight_positive : weight_positive_stmt := by
  intro β _ g D
  have hw : 0 < W D := by
    have := sum_nonneg (s := univ) (fun i _ => (D.ap i).le)
    unfold W
    positivity
  exact ⟨hw,div_pos hw (mul_pos (by norm_num) D.pos)⟩

def design_positive_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (i : β), 0 < rho D i ∧ 0 < disp D i ∧ 0 < ideal D i
theorem design_positive : design_positive_stmt := by
  intro β _ g D i
  have := (weight_positive D).1
  have := D.ap i
  have := D.gap i
  unfold rho disp ideal
  exact ⟨by positivity,by positivity,by positivity⟩

def share_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g),
    W D+∑ i, ideal D i=1 ∧ ∑ i, rho D i=1
theorem share : share_stmt := by
  intro β _ g D
  have hs := sum_nonneg (s := univ) (fun i _ => (D.ap i).le)
  have hw : W D*(1+∑ i, D.a i)=1 := one_div_mul_cancel (by positivity)
  constructor
  · unfold ideal
    rw [← mul_sum,← hw]
    ring
  · calc
      _ = ∑ i, W D*(D.a i + D.a i^2) := by
        apply sum_congr rfl
        intro i _
        unfold rho
        ring
      _ = _ := by rw [← mul_sum,sum_add_distrib,D.anchor,add_comm,hw]

def pairInfo (s n g : ℝ) := weight s n*g^2/2

def equal_targets_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (s : ℝ) (i : β), 0 < s → pairInfo s (s*D.a i) (g i)=s/(2*D.x)
theorem equal_targets : equal_targets_stmt := by
  intro β _ g D s i hs
  have ha := D.ap i
  have hx := D.pos
  have h : 0 < s+s*D.a i := by positivity
  unfold pairInfo weight
  field_simp
  linear_combination D.eq i

def equalized_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (t : ℝ) (i : β), 0 < t → pairInfo (t*W D) (t*ideal D i) (g i)=t*rate D
theorem equalized : equalized_stmt := by
  intro β _ g D t i ht
  unfold ideal rate
  rw [← mul_assoc,equal_targets D _ i (mul_pos ht (weight_positive D).1),mul_div_assoc]

def drift_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g) (i : β),
    rho D i * (disp D i)^2/2=rate D ∧
    D.a i * disp D i=1/(D.x*g i) ∧ g i = D.a i*disp D i+disp D i
theorem drift : drift_stmt := by
  intro β _ g D i
  have ha := D.ap i
  have hx := D.pos
  have hg := D.gap i
  refine ⟨?_,?_,?_⟩
  · unfold rho disp rate
    field_simp
    linear_combination W D * D.eq i
  · unfold disp
    field_simp
    linear_combination D.eq i
  · unfold disp
    field_simp
    ring

def leader_drift_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g),
    ∑ i, rho D i*(D.a i*disp D i)^2/2=rate D
theorem leader_drift : leader_drift_stmt := by
  intro β _ g D
  calc
    _ = ∑ i, rate D*D.a i^2 := by
      apply sum_congr rfl
      intro i _
      linear_combination D.a i^2 * (drift D i).1
    _ = _ := by rw [← mul_sum,D.anchor,mul_one]

def distancePenalty {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (s n : ℝ) (i : β) := rate D*(s*D.a i-n)^2/(s+n)

def pair_defect_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (s n : ℝ) (i : β), 0 < s+n →
    rho D i * pairInfo s n (g i) + distancePenalty D s n i =
      rate D*(s*D.a i^2+n)
theorem pair_defect : pair_defect_stmt := by
  intro β _ g D s n i h
  have hm := (drift D i).1
  unfold distancePenalty pairInfo weight
  rw [(drift D i).2.2]
  field_simp
  linear_combination 2*s*n*(D.a i+1)^2*hm

/-! A quadratic remainder for every allocation, with no compactness
or lower count assumption beyond a positive total on each edge. -/

def total_defect_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (s : ℝ) (n : β → ℝ), (∀ i, 0 < s+n i) →
    (∑ i, rho D i * pairInfo s (n i) (g i)) + ∑ i, distancePenalty D s (n i) i =
      rate D*(s+∑ i, n i)
theorem total_defect : total_defect_stmt := by
  intro β _ g D s n h
  rw [← sum_add_distrib]
  calc
    _ = ∑ i, rate D*(s*D.a i^2+n i) := sum_congr rfl fun i _ => pair_defect D s _ i (h i)
    _ = _ := by rw [← mul_sum,sum_add_distrib,← mul_sum,D.anchor,mul_one]

def near_optimal_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (s : ℝ) (n : β → ℝ) (R : ℝ), (∀ i, 0 < s+n i) →
    (∀ i, R ≤ pairInfo s (n i) (g i)) →
    R ≤ rate D*(s+∑ i, n i) ∧
    ∀ i, rate D*(s*D.a i-n i)^2 ≤ (rate D*(s+∑ j, n j)-R)*(s+n i)
theorem near_optimal : near_optimal_stmt := by
  intro β _ g D s n R h hr
  have hp (i) : 0 ≤ distancePenalty D s (n i) i :=
    div_nonneg (mul_nonneg (weight_positive D).2.le (sq_nonneg _)) (h i).le
  have hw : R ≤ ∑ i, rho D i * pairInfo s (n i) (g i) := by
    calc
      _ = ∑ i, rho D i*R := by rw [← sum_mul,(share D).2,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (design_positive D i).1.le
  have hb := total_defect D s n h
  constructor
  · linarith only [hb,hw,sum_nonneg (s := univ) (fun i _ => hp i)]
  intro i
  apply (div_le_iff₀ (h i)).mp
  exact (single_le_sum (f := fun j => distancePenalty D s (n j) j)
    (fun j _ => hp j) (mem_univ i)).trans (by linarith only [hb,hw])

def optimal_iff_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (s t : ℝ) (n : β → ℝ), (∀ i, 0 < s+n i) → 0 < t → s+∑ i, n i=t →
    ((∀ i, t*rate D ≤ pairInfo s (n i) (g i)) ↔ s=t*W D ∧ ∀ i, n i=t*ideal D i)
theorem optimal_iff : optimal_iff_stmt := by
  intro β _ g D s t n h ht he
  constructor
  · intro hb
    have hd (i) := (near_optimal D s n _ h hb).2 i
    have hf (i) : n i=s*D.a i := by
      have hk := hd i
      rw [he,mul_comm (rate D) t,sub_self, zero_mul] at hk
      by_contra hn
      exact (mul_pos (weight_positive D).2 (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))).not_ge hk
    have hs : s=t*W D := by
      simp_rw [hf] at he
      rw [← mul_sum,← mul_one_add] at he
      have hn := sum_nonneg (s := univ) (fun i _ => (D.ap i).le)
      unfold W
      rw [← he]
      field_simp
    refine ⟨hs,fun i => ?_⟩
    rw [hf,hs,mul_assoc]
    rfl
  · rintro ⟨hs,hn⟩ i
    rw [hs,hn,equalized D t i ht]

/-! At a challenger pull the balance test itself puts one of the
counts at or below target. This avoids a derivative approximation. -/

def target_anchor_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (s : ℝ), ∑ i, (s*D.a i)^2=s^2 ∧ ∀ i, D.a i ≤ 1
theorem target_anchor : target_anchor_stmt := by
  intro β _ g D s
  constructor
  · simp_rw [mul_pow,← mul_sum,D.anchor,mul_one]
  intro i
  have h := single_le_sum (s := univ) (f := fun j => D.a j^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [D.anchor] at h
  nlinarith

def target_witness_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (s : ℝ) (n : β → ℝ) (_c : β), 0 < s →
    ∑ i, n i^2 ≤ s^2 → ∃ i, n i ≤ s*D.a i
theorem target_witness : target_witness_stmt := by
  intro β _ g D s n c hs hh
  haveI : Nonempty β := ⟨c⟩
  by_contra! hf
  have hd := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ =>
    pow_lt_pow_left₀ (hf i) (mul_pos hs (D.ap i)).le (by decide : (2:ℕ) ≠ 0)
  rw [(target_anchor D s).1] at hd
  exact hd.not_ge hh

def foil_slope_stmt : Prop := ∀ s n v g : ℝ, 0 < s → 0 < n → 0 < v →
    pairInfo s n g - pairInfo s v g =
      g^2*(n-v)*s^2/(2*(s+n)*(s+v))
theorem foil_slope : foil_slope_stmt := by
  intro s n v g hs hn hv
  have hx : 0 < s+n := by positivity
  have hy : 0 < s+v := by positivity
  unfold pairInfo weight
  field_simp
  ring

def foil_slope_lower_stmt : Prop := ∀ s n v g : ℝ, 0 < s → 0 < v → v ≤ n → n ≤ s →
    g^2*(n-v)/8 ≤ pairInfo s n g - pairInfo s v g
theorem foil_slope_lower : foil_slope_lower_stmt := by
  intro s n v g hs hv hn hl
  rw [foil_slope _ _ _ _ hs (hv.trans_le hn) hv]
  have hb : 2*(s+n)*(s+v) ≤ 8*s^2 := by
    calc
      _ ≤ 2*(s+s)*(s+s) := by
        have := hv.trans_le hn
        gcongr
        exact hn.trans hl
      _ = _ := by ring
  apply (le_div_iff₀ (by have := hv.trans_le hn; positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hn))]

def selected_bound_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (s u α : ℝ) (n : β → ℝ) (c : β),
    0 < s → 0 ≤ u → 0 < α → α ≤ 1 → (∀ i, 0 < n i) → α*s ≤ n c →
    ∑ i, n i^2 ≤ s^2 →
    (∀ i, pairInfo s (n c) (g c) + u*Real.log (n c) ≤
      pairInfo s (n i) (g i) + u*Real.log (n i)) →
    g c^2*(n c-s*D.a c) ≤ 8*u*Real.log (1/α)
theorem selected_bound : selected_bound_stmt := by
  intro β _ g D s u α n c hs hu ha hb hn hl hsq hsel
  by_cases hh : n c ≤ s*D.a c
  · have he := Real.log_nonneg ((one_le_div ha).mpr hb)
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hh)).trans (by positivity)
  obtain ⟨i,hi⟩ := target_witness D s n c hs hsq
  have hc (j) : n j ≤ s := by
    have hk := single_le_sum (s := univ) (f := fun j => n j^2)
      (fun j _ => sq_nonneg _) (mem_univ j)
    nlinarith
  have hw : pairInfo s (n i) (g i) ≤ s/(2*D.x) := by
    have hz := mul_pos hs (D.ap i)
    rw [← equal_targets D s i hs,← sub_nonpos,foil_slope _ _ _ _ hs (hn i) hz]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hi)) (sq_nonneg _))
      (by have := hn i; positivity)
  have hd := foil_slope_lower s _ _ (g c) hs (mul_pos hs (D.ap c)) (le_of_not_ge hh) (hc c)
  rw [equal_targets D s c hs] at hd
  have ht : n i / n c ≤ 1/α := by
    rw [div_le_div_iff₀ (hn c) ha]
    nlinarith [mul_le_mul_of_nonneg_left (hc i) ha.le]
  have hk := Real.log_le_log (div_pos (hn i) (hn c)) ht
  rw [Real.log_div (hn i).ne' (hn c).ne'] at hk
  linarith only [hsel i,hw,hd,mul_le_mul_of_nonneg_left hk hu]

/-! Quantitative stability of the design. A comparison between two
positive gap vectors suffices. No differentiation of the root is used. -/

def compare_coordinates_stmt : Prop := ∀ {β : Type} [Fintype β] {g h : β → ℝ}
    (D : Design g) (E : Design h) (i : β) (C : ℝ),
    E.x*h i^2 ≤ C*(D.x*g i^2) ↔ D.a i*(1+E.a i) ≤ C*(E.a i*(1+D.a i))
theorem compare_coordinates : compare_coordinates_stmt := by
  intro β _ g h D E i C
  rw [← mul_le_mul_iff_left₀ (mul_pos (D.ap i) (E.ap i))]
  have he : E.x*h i^2*(D.a i*E.a i)=D.a i*(1+E.a i) := by
    linear_combination D.a i*E.eq i
  have hd : C*(D.x*g i^2)*(D.a i*E.a i)=C*(E.a i*(1+D.a i)) := by
    linear_combination C*E.a i*D.eq i
  rw [he,hd]

def compare_roots_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] {g h : β → ℝ}
    (D : Design g) (E : Design h) (c : ℝ),
    0 < c → (∀ i, g i ≤ c*h i) → E.x ≤ c^2*D.x
theorem compare_roots : compare_roots_stmt := by
  intro β _ _ g h D E c hc hle
  by_contra! hr
  have hlt (i) : E.a i < D.a i := by
    have hz := mul_lt_mul_of_pos_right hr (pow_pos (E.gap i) 2)
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.gap i).le (hle i) 2) D.pos.le
    have hlt : ¬ E.x*h i^2 ≤ 1*(D.x*g i^2) := by
      rw [mul_pow] at hq
      linarith only [hz,hq]
    rw [compare_coordinates D E] at hlt
    linarith only [hlt]
  have ht := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ =>
    pow_lt_pow_left₀ (hlt i) (E.ap i).le (by decide : (2:ℕ) ≠ 0)
  rw [D.anchor,E.anchor] at ht
  exact lt_irrefl _ ht

def power_margin_stmt : Prop := ∀ a b e : ℝ,
    0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ e →
    a*(1+b) ≤ (1+e)^4*(b*(1+a)) → a-b ≤ 8*e
theorem power_margin : power_margin_stmt := by
  intro a b e ha hu hb hv he hk
  let r := 1+e
  have hr : 1 ≤ r := by unfold r; linarith
  have hpow : 0 < r^4 := pow_pos (by linarith) _
  have hs : r^4-1 ≤ 4*e*r^4 := by
    unfold r
    linarith only [show 0 ≤ 10*e^2+20*e^3+15*e^4+4*e^5 by positivity]
  have ha' : a*(1+b) ≤ 2 := by nlinarith
  change a*(1+b) ≤ r^4*(b*(1+a)) at hk
  apply (mul_le_mul_iff_left₀ hpow).mp
  linarith only [hk,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ a*(1+b)),
    mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 4*e*r^4)]

def ratio_stability_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] {g h : β → ℝ}
    (D : Design g) (E : Design h) (e : ℝ),
    0 ≤ e → (∀ i, g i ≤ (1+e)*h i) → (∀ i, h i ≤ (1+e)*g i) →
    ∀ i, D.a i - E.a i ≤ 8*e
theorem ratio_stability : ratio_stability_stmt := by
  intro β _ _ g h D E e he hf hb i
  have hx := compare_roots D E _ (by positivity) hf
  have hm := pow_le_pow_left₀ (E.gap i).le (hb i) 2
  apply power_margin _ _ _ (D.ap i).le ((target_anchor D 1).2 i)
    (E.ap i).le ((target_anchor E 1).2 i) he
  rw [← compare_coordinates D E]
  have ht := mul_le_mul hx hm (sq_nonneg _) (E.pos.le.trans hx)
  rw [mul_pow] at ht
  linarith only [ht]

def uniform_root_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (m : ℝ), (∀ i, m ≤ g i^2) →
    D.x*m ≤ 2*(Fintype.card β:ℝ)
theorem uniform_root : uniform_root_stmt := by
  intro β _ g D m hm
  have h (i) : D.x*m*D.a i^2 ≤ 2 := by
    have hs := (target_anchor D 1).2 i
    have hp := D.ap i
    calc
      _ ≤ D.x*g i^2*D.a i^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm i) D.pos.le) (sq_nonneg _)
      _ = (1+D.a i)*D.a i := by linear_combination D.a i * D.eq i
      _ ≤ 2 := by nlinarith
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum,D.anchor,mul_one,sum_const,nsmul_eq_mul,card_univ,mul_comm _ (2:ℝ)] at hh
  exact hh

def uniform_ratio_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (m M r : ℝ), 0 < m → (∀ i, m ≤ g i^2) →
    (∀ i, g i^2 ≤ M) → 0 ≤ r → 2*Fintype.card β*M*r ≤ m → ∀ i, r ≤ D.a i
theorem uniform_ratio : uniform_ratio_stmt := by
  intro β _ g D m M r h hm hM hr hc i
  have hv : D.x*g i^2*r ≤ 1 := by
    have hl : 0 ≤ M := (sq_nonneg _).trans (hM i)
    apply (mul_le_mul_iff_left₀ h).mp
    calc
      _ = D.x*m*g i^2*r := by ring
      _ ≤ 2*(Fintype.card β:ℝ)*M*r := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul (uniform_root D _ hm) (hM i)
          (sq_nonneg _) (by positivity)) hr
      _ ≤ _ := by simpa using hc
  have hf := mul_pos D.pos (pow_pos (D.gap i) 2)
  exact (mul_le_mul_iff_right₀ hf).mp (by linarith only [hv,D.eq i,D.ap i])

def gap_stability_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] {g h : β → ℝ}
    (D : Design g) (E : Design h) (m y t : ℝ), 0 < m → 0 ≤ y → 0 < t →
    (∀ i, m ≤ g i) → (∀ i, m ≤ h i) → (∀ i, t*|g i-h i| ≤ y) →
    ∀ i, t*(D.a i-E.a i) ≤ (8/m)*y
theorem gap_stability : gap_stability_stmt := by
  intro β _ _ g h D E m y t hm hy ht h1 h2 hc i
  have aux (a b : ℝ) (hb : m ≤ b) (hd : t*(a-b) ≤ y) : a ≤ (1+y/(t*m))*b := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hd hm.le,mul_le_mul_of_nonneg_left hb hy]
  have hg (j) := aux _ _ (h2 j) (le_trans (mul_le_mul_of_nonneg_left
    (le_abs_self (g j-h j)) ht.le) (hc j))
  have hh (j) := aux _ _ (h1 j) (le_trans (mul_le_mul_of_nonneg_left
    (show h j-g j ≤ |g j-h j| by rw [abs_sub_comm]; exact le_abs_self _) ht.le) (hc j))
  have hu := ratio_stability D E _ (by positivity) hg hh i
  apply (mul_le_mul_of_nonneg_left hu ht.le).trans
  exact le_of_eq (by field_simp)

/-! Work on a window of the original process after the identity of the
empirical winner has stabilized. Here time counts all pulls. Counts are
written as reals, with exact unit increments. -/

def comparison {β : Type} (g n : β → ℝ) (s u : ℝ) (i : β) :=
  pairInfo s (n i) (g i)+u*Real.log (n i)

structure Window (β : Type) [Fintype β] [DecidableEq β] where
  s : ℕ → ℝ
  n : ℕ → β → ℝ
  g : ℕ → β → ℝ
  u : ℝ
  α : ℝ
  start : ℕ
  stop : ℕ
  m : ℝ
  M : ℝ
  init : 0 < start
  long : start ≤ stop
  pos : 0 < α
  small : α ≤ 1
  penalty : 0 ≤ u
  sep : 0 < m
  gaps : ∀ v, start ≤ v → v ≤ stop → ∀ i, m ≤ g v i ∧ g v i^2 ≤ M
  size : ∀ v, start ≤ v → v ≤ stop → s v + ∑ i, n v i = v
  linear : ∀ v, start ≤ v → v ≤ stop → α*v ≤ s v ∧ ∀ i, α*v ≤ n v i
  step : ∀ v, start ≤ v → v < stop →
    (s v^2 < ∑ i, n v i^2 ∧ s (v+1)=s v+1 ∧ n (v+1)=n v) ∨
    ((∑ i, n v i^2) ≤ s v^2 ∧ s (v+1)=s v ∧
      ∃ c, n (v+1)=(fun i => n v i+if i=c then 1 else 0) ∧
        ∀ i, comparison (g v) (n v) (s v) u c ≤ comparison (g v) (n v) (s v) u i)

def window_range_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (A : Window β)
    (v : ℕ), A.start ≤ v → v ≤ A.stop →
    (0 < A.s v ∧ A.s v ≤ v) ∧ ∀ i, 0 < A.n v i ∧ A.n v i ≤ v
theorem window_range : window_range_stmt := by
  intro β _ _ A v hl hu
  obtain ⟨hs,hn⟩ := A.linear v hl hu
  have hp := mul_pos A.pos (show (0:ℝ) < v by exact_mod_cast A.init.trans_le hl)
  have ht := A.size v hl hu
  have he := sum_nonneg (s := univ) fun i _ => hp.le.trans (hn i)
  exact ⟨⟨hp.trans_le hs,by linarith⟩,fun i => ⟨hp.trans_le (hn i),
    (single_le_sum (f := A.n v) (fun j _ => hp.le.trans (hn j))
      (mem_univ i)).trans (by linarith)⟩⟩

def window_mono_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (A : Window β)
    (r v : ℕ), A.start ≤ r → r ≤ v → v ≤ A.stop →
    A.s r ≤ A.s v ∧ ∀ i, A.n r i ≤ A.n v i
theorem window_mono : window_mono_stmt := by
  intro β _ _ A r v hr hv
  induction v, hv using Nat.le_induction with
  | base => exact fun _ => ⟨le_rfl,fun _ => le_rfl⟩
  | succ v h ih =>
    intro hv
    obtain ⟨hs,hn⟩ := ih (Nat.le_of_succ_le hv)
    rcases A.step v (hr.trans h) hv with ⟨_,hx,hy⟩|⟨_,hx,c,hy,_⟩
    · rw [hx,hy]
      exact ⟨by linarith,hn⟩
    · rw [hx,hy]
      refine ⟨hs,fun i => (hn i).trans (le_add_of_nonneg_right ?_)⟩
      split <;> norm_num

def last_change_stmt : Prop := ∀ (f : ℕ → ℝ) (r v : ℕ), r ≤ v →
    (∀ j, r ≤ j → j < v → f j ≤ f (j+1)) → f r < f v →
    ∃ j, r ≤ j ∧ j < v ∧ f j < f (j+1) ∧ f (j+1) = f v
theorem last_change : last_change_stmt := by
  intro f r v h
  induction v, h using Nat.le_induction with
  | base => intro _ hf; exact (lt_irrefl _ hf).elim
  | succ v hv ih =>
    intro hm hf
    rcases (hm v hv (Nat.lt_succ_self v)).eq_or_lt with he|hl
    · obtain ⟨j,hj,hv',hh,he'⟩ := ih (fun j h1 h2 => hm j h1 (by omega)) (hf.trans_eq he.symm)
      exact ⟨j,hj,by omega,hh,he'.trans he⟩
    · exact ⟨v,hv,by omega,hl,rfl⟩

def lower_anchor_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (A : Window β) (v : ℕ), A.start ≤ v → v ≤ A.stop → A.s A.start < A.s v →
    (A.s v-1)^2 ≤ ∑ i, A.n v i^2
theorem lower_anchor : lower_anchor_stmt := by
  intro β _ _ A v hl hu hs
  obtain ⟨j,hj,hv,hf,he⟩ := last_change A.s _ _ hl (fun j h1 h2 =>
    (window_mono A j (j+1) h1 (by omega) (by omega)).1) hs
  rcases A.step j hj (hv.trans_le hu) with ⟨hm,hn,_⟩|⟨_,hn,_⟩
  · rw [← he,hn,add_sub_cancel_right]
    exact hm.le.trans (sum_le_sum fun i _ => pow_le_pow_left₀
      ((window_range A j hj (hv.le.trans hu)).2 i).1.le
      ((window_mono A j v hj hv.le hu).2 i) 2)
  · exact (hf.ne hn.symm).elim

def switch_norm_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (n : β → ℝ)
    (c : β) (s : ℝ), 0 < s → (∑ i, n i^2) ≤ s^2 →
    (∑ i, (n i+if i=c then 1 else 0)^2) ≤ (s+1)^2
theorem switch_norm : switch_norm_stmt := by
  intro β _ _ n c s hs h
  have hx := single_le_sum (s := univ) (f := fun i => n i^2)
    (fun i _ => sq_nonneg _) (mem_univ c)
  have he (i) : (n i+if i=c then 1 else 0)^2 =
      n i^2 + if i=c then 2*n c+1 else 0 := by
    by_cases hi : i=c
    · subst i
      simp only [↓reduceIte]
      ring
    · simp [hi]
  simp_rw [he,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  nlinarith

def upper_anchor_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (A : Window β) (v : ℕ), A.start ≤ v → v ≤ A.stop →
    (∃ i, A.n A.start i < A.n v i) → (∑ i, A.n v i^2) ≤ (A.s v+1)^2
theorem upper_anchor : upper_anchor_stmt := by
  intro β _ _ A v hl
  induction v, hl using Nat.le_induction with
  | base =>
    rintro _ ⟨i,hi⟩
    exact (lt_irrefl _ hi).elim
  | succ v h ih =>
    intro hv hr
    have hs := (window_range A v h (Nat.le_of_succ_le hv)).1.1
    rcases A.step v h hv with ⟨_,hx,hy⟩|⟨he,hx,c,hy,_⟩
    · rw [hy] at hr
      rw [hx,hy]
      have hm := ih (Nat.le_of_succ_le hv) hr
      nlinarith
    · rw [hx,hy]
      exact switch_norm (A.n v) c _ hs he

def last_challenger_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (A : Window β) (i : β), A.n A.start i < A.n A.stop i →
    ∃ j, A.start ≤ j ∧ j < A.stop ∧ A.n A.stop i=A.n j i+1 ∧
      ∑ k, A.n j k^2 ≤ A.s j^2 ∧
      ∀ k, comparison (A.g j) (A.n j) (A.s j) A.u i ≤ comparison (A.g j) (A.n j) (A.s j) A.u k
theorem last_challenger : last_challenger_stmt := by
  intro β _ _ A i h
  obtain ⟨j,hj,hv,hi,hf⟩ := last_change (fun v => A.n v i) _ _ A.long
    (fun j h1 h2 => (window_mono A j (j+1) h1 (by omega) h2).2 i) h
  rcases A.step j hj hv with ⟨_,_,he⟩|⟨hs,_,c,he,hp⟩
  · rw [he] at hi
    exact (lt_irrefl _ hi).elim
  rw [he] at hi hf
  by_cases hc : i=c
  · subst c
    refine ⟨j,hj,hv,?_,hs,hp⟩
    simpa using hf.symm
  · simp [hc] at hi

def progress_bound_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (A : Window β) (v : ℕ), A.start ≤ v → v ≤ A.stop → A.s A.start < A.s v →
    (∃ i, A.n A.start i < A.n A.stop i) →
    A.α*((A.stop:ℝ)-v) ≤ 3*(A.s A.stop-A.s v)+4
theorem progress_bound : progress_bound_stmt := by
  intro β _ _ A v hl hu hs hn
  have hb := lower_anchor A v hl hu hs
  have hc := upper_anchor A _ A.long le_rfl hn
  have hy := window_mono A v _ hl hu le_rfl
  have he (i) : A.α*A.stop*(A.n A.stop i-A.n v i) ≤
      A.n A.stop i^2-A.n v i^2 := by
    rw [sq_sub_sq]
    have hk := (A.linear A.stop A.long le_rfl).2 i
    have hf := ((window_range A v hl hu).2 i).1
    nlinarith only [mul_le_mul_of_nonneg_right (show A.α*A.stop ≤ A.n A.stop i+A.n v i
      by linarith) (sub_nonneg.mpr (hy.2 i))]
  have hx := sum_le_sum (s := univ) fun i _ => he i
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib] at hx
  have hf := A.size A.stop A.long le_rfl
  have hg := A.size v hl hu
  have ht := (window_range A _ A.long le_rfl).1.2
  have hw := ((window_range A _ hl hu).1.2.trans (show (v:ℝ) ≤ A.stop by exact_mod_cast hu))
  have hz : (A.s A.stop+1)^2-(A.s v-1)^2 ≤
      2*(A.stop:ℝ)*(A.s A.stop-A.s v+2) := by
    rw [sq_sub_sq]
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add ht hw)
      (show 0 ≤ A.s A.stop-A.s v+2 by linarith [hy.1])]
  have hp : (0:ℝ) < A.stop := by exact_mod_cast A.init.trans_le A.long
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hx,hb,hc,hz,congrArg (fun z : ℝ => A.α*A.stop*z) hf,
    congrArg (fun z : ℝ => A.α*A.stop*z) hg,
    mul_le_mul_of_nonneg_right A.small (mul_nonneg hp.le (sub_nonneg.mpr hy.1))]

def room {β : Type} [Fintype β] [DecidableEq β] (A : Window β) : Prop :=
  (A.start:ℝ) < A.α*(A.α*A.stop-1)

def enough_room_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (A : Window β), room A →
    A.s A.start < A.s A.stop ∧ (∀ i, A.n A.start i < A.n A.stop i) ∧
    (∀ i v, A.start ≤ v → v ≤ A.stop → A.n A.stop i=A.n v i+1 → A.s A.start < A.s v)
theorem enough_room : enough_room_stmt := by
  intro β _ _ A hr
  unfold room at hr
  obtain ⟨hs,hn⟩ := A.linear _ A.long le_rfl
  obtain ⟨hs',hn'⟩ := window_range A A.start le_rfl A.long
  have ha := A.pos
  have hb : (A.start:ℝ) < A.α*A.stop := by
    nlinarith only [hr,ha,mul_le_mul_of_nonneg_right A.small
      (mul_nonneg ha.le (Nat.cast_nonneg A.stop))]
  refine ⟨hs'.2.trans_lt (hb.trans_le hs),fun i => (hn' i).2.trans_lt (hb.trans_le (hn i)),?_⟩
  intro i v hl hu he
  have hm := ((window_range A v hl hu).2 i).2
  have hf := (A.linear v hl hu).1
  exact hs'.2.trans_lt (hr.trans_le ((mul_le_mul_of_nonneg_left
    (show A.α*A.stop-1 ≤ v by linarith [hn i]) ha.le).trans hf))

def variation {β : Type} [Fintype β] [DecidableEq β] (A : Window β) (y h : ℝ) :=
  ∀ v, A.start ≤ v → v ≤ A.stop → ∀ i,
    A.stop*|A.g v i-A.g A.stop i| ≤ y+h*((A.stop:ℝ)-v)

def countCost {β : Type} [Fintype β] [DecidableEq β] (A : Window β) :=
  8*A.u*Real.log (1/A.α)/A.m^2

def countAllowance {β : Type} [Fintype β] [DecidableEq β] (A : Window β)
    (r y : ℝ) := countCost A + 1 + 8/A.m*y + 4*r/3

def cost_nonneg_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β] (A : Window β),
    0 ≤ countCost A
theorem cost_nonneg : cost_nonneg_stmt := by
  intro β _ _ A
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) A.penalty)
    (Real.log_nonneg ((one_le_div A.pos).mpr A.small))) (sq_nonneg _)

def current_overshoot_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (A : Window β) (v : ℕ) (D : Design (A.g v)) (i : β),
    A.start ≤ v → v ≤ A.stop → (∑ j, A.n v j^2) ≤ A.s v^2 →
    (∀ k, comparison (A.g v) (A.n v) (A.s v) A.u i ≤ comparison (A.g v) (A.n v) (A.s v) A.u k) →
    A.n v i-A.s v*D.a i ≤ countCost A
theorem current_overshoot : current_overshoot_stmt := by
  intro β _ _ A v D i hl hu hs hm
  obtain ⟨⟨hp,hb⟩,hn⟩ := window_range A v hl hu
  have ht := (mul_le_mul_of_nonneg_left hb A.pos.le).trans ((A.linear v hl hu).2 i)
  have hw := selected_bound D _ _ _ _ i hp A.penalty A.pos A.small (fun j => (hn j).1) ht hs hm
  rcases le_total (A.n v i-A.s v*D.a i) 0 with h|h
  · exact h.trans (cost_nonneg A)
  · apply (le_div_iff₀ (pow_pos A.sep 2)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A.sep.le (A.gaps v hl hu i).1 2) h).trans hw

def target_motion_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (A : Window β) (v : ℕ) (D : Design (A.g v)) (E : Design (A.g A.stop))
    (i : β) (r y h : ℝ), A.start ≤ v → v ≤ A.stop → A.s A.start < A.s v →
    (∃ j, A.n A.start j < A.n A.stop j) → 0 ≤ r → 2*Fintype.card β*A.M*r ≤ A.m^2 →
    0 ≤ y → 0 ≤ h → 3*(8/A.m)*h ≤ r*A.α → variation A y h →
    A.s v*D.a i - A.s A.stop*E.a i ≤ 8/A.m*y + 4*r/3
theorem target_motion : target_motion_stmt := by
  intro β _ _ _ A v D E i r y h hl hu hs hn hr hc hy hh hd hv
  have he := progress_bound A v hl hu hs hn
  have hm := A.sep
  have hp := (window_mono A v _ hl hu le_rfl).1
  have hi := uniform_ratio E _ _ _ (pow_pos hm 2)
    (fun j => pow_le_pow_left₀ hm.le (A.gaps _ A.long le_rfl j).1 2)
    (fun j => (A.gaps _ A.long le_rfl j).2) hr hc i
  have ht : (v:ℝ) ≤ A.stop := by exact_mod_cast hu
  have ht' := sub_nonneg.mpr ht
  have hu' := (window_range A v hl hu).1
  have hk := gap_stability D E A.m (y+h*((A.stop:ℝ)-v)) A.stop hm
    (add_nonneg hy (mul_nonneg hh ht')) (hu'.1.trans_le (hu'.2.trans ht))
    (fun j => (A.gaps v hl hu j).1) (fun j => (A.gaps _ A.long le_rfl j).1) (hv v hl hu) i
  have hj : A.s v*(D.a i-E.a i) ≤ 8/A.m*(y+h*((A.stop:ℝ)-v)) := by
    rcases le_total (D.a i-E.a i) 0 with h0|h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hu'.1.le h0).trans
        (mul_nonneg (by positivity) (add_nonneg hy (mul_nonneg hh ht')))
    exact (mul_le_mul_of_nonneg_right (hu'.2.trans ht) h0).trans hk
  linarith only [hj,mul_le_mul_of_nonneg_right hd ht',mul_le_mul_of_nonneg_left he hr,
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hp)]

def last_pull_bound_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (A : Window β) (E : Design (A.g A.stop)) (r y h : ℝ), room A →
    0 ≤ r → 2*Fintype.card β*A.M*r ≤ A.m^2 →
    0 ≤ y → 0 ≤ h → 3*(8/A.m)*h ≤ r*A.α → variation A y h →
    ∀ i, A.n A.stop i - A.s A.stop*E.a i ≤ countAllowance A r y
theorem last_pull_bound : last_pull_bound_stmt := by
  intro β _ _ _ A E r y h hrm hr hc hy hh hd hv i
  obtain ⟨_,hn,hs⟩ := enough_room A hrm
  obtain ⟨v,hl,ht,he,hb,hk⟩ := last_challenger A i (hn i)
  obtain ⟨D⟩ := design_exists (A.g v) (fun j => A.sep.trans_le (A.gaps v hl ht.le j).1)
  have hu := current_overshoot A v D i hl ht.le hb hk
  have hw := target_motion A v D E i r y h hl ht.le (hs i v hl ht.le he) ⟨i,hn i⟩
    hr hc hy hh hd hv
  unfold countAllowance
  linarith only [he,hu,hw]

def one_deficit_stmt : Prop := ∀ {β : Type} [Fintype β] (n b : β → ℝ)
    (t α H : ℝ), 0 < t → 0 < α → 0 ≤ H →
    (∀ i, α*t ≤ n i ∧ n i ≤ t) → (∀ i, 0 ≤ b i ∧ b i ≤ t) →
    (∑ i, b i^2) ≤ (∑ i, n i^2)+2*t → (∀ i, n i-b i ≤ H) →
    ∀ i, b i-n i ≤ (2*Fintype.card β*H+2)/α
theorem one_deficit : one_deficit_stmt := by
  intro β _ n b t α H ht ha hh hn hb he hu i
  have ha' := mul_pos ha ht
  have hp (j) : 0 ≤ 2*t*H-(n j^2-b j^2) := by
    rw [sq_sub_sq]
    have hv : n j+b j ≤ 2*t := by linarith [(hn j).2,(hb j).2]
    have hz : 0 ≤ n j+b j := by linarith [(hn j).1,(hb j).1]
    linarith only [mul_le_mul_of_nonneg_left (hu j) hz,mul_le_mul_of_nonneg_right hv hh]
  have hd := single_le_sum (f := fun j => 2*t*H-(n j^2-b j^2))
    (fun j _ => hp j) (mem_univ i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] at hd
  rcases le_total (b i-n i) 0 with h|h
  · exact h.trans (by positivity)
  have hs : α*t ≤ n i+b i := by linarith [(hn i).1,(hb i).1]
  apply (le_div_iff₀ ha).mpr
  apply (mul_le_mul_iff_left₀ ht).mp
  linarith only [hd,he,mul_le_mul_of_nonneg_right hs h,
    mul_nonneg ht.le hh]

def normalize_counts_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (s t H : ℝ) (n : β → ℝ), 0 ≤ H → s + ∑ i, n i = t →
    (∀ i, |n i-s*D.a i| ≤ H) →
    |s-t*W D| ≤ Fintype.card β*H ∧
    ∀ i, |n i-t*ideal D i| ≤ (Fintype.card β+1:ℝ)*H
theorem normalize_counts : normalize_counts_stmt := by
  intro β _ g D s t H n hh he hn
  have hw := (weight_positive D).1
  have hl : W D ≤ 1 := by
    have hv := sum_nonneg (s := univ) fun i _ => (design_positive D i).2.2.le
    linarith only [(share D).1,hv]
  have hs : |∑ i, (n i-s*D.a i)| ≤ (Fintype.card β:ℝ)*H := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => hn i
  have hid : s-t*W D = -(∑ i, (n i-s*D.a i))*W D := by
    rw [sum_sub_distrib,← mul_sum]
    have hf := (share D).1
    unfold ideal at hf
    rw [← mul_sum] at hf
    linear_combination W D*he - s*hf
  have hp : |s-t*W D| ≤ Fintype.card β*H := by
    rw [hid,abs_mul,abs_neg,abs_of_pos hw]
    exact (mul_le_of_le_one_right (abs_nonneg _) hl).trans hs
  refine ⟨hp,?_⟩
  intro i
  have hg : n i-t*ideal D i = (n i-s*D.a i)+(s-t*W D)*D.a i := by unfold ideal; ring
  rw [hg]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (D.ap i)]
  have hf := mul_le_of_le_one_right (abs_nonneg (s-t*W D)) ((target_anchor D s).2 i)
  linarith only [hp,hf,hn i]

def countRadius {β : Type} [Fintype β] [DecidableEq β] (A : Window β) (r y : ℝ) :=
  countAllowance A r y + (2*Fintype.card β*countAllowance A r y+2)/A.α

def window_tracking_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (A : Window β) (E : Design (A.g A.stop)) (r y h : ℝ), room A →
    0 ≤ r → 2*Fintype.card β*A.M*r ≤ A.m^2 →
    0 ≤ y → 0 ≤ h → 3*(8/A.m)*h ≤ r*A.α → variation A y h →
    |A.s A.stop-A.stop*W E| ≤ Fintype.card β*countRadius A r y ∧
    ∀ i, |A.n A.stop i-A.stop*ideal E i| ≤ (Fintype.card β+1:ℝ)*countRadius A r y
theorem window_tracking : window_tracking_stmt := by
  intro β _ inst _ A E r y h hrm hr hc hy hh hd hv
  obtain ⟨hs,hn,_⟩ := enough_room A hrm
  have he := last_pull_bound A E r y h hrm hr hc hy hh hd hv
  obtain ⟨⟨hp,hu⟩,hb⟩ := window_range A _ A.long le_rfl
  have ht := hp.trans_le hu
  have hf := lower_anchor A _ A.long le_rfl hs
  let b (i) := A.s A.stop*E.a i
  have hi (i) : 0 ≤ b i ∧ b i ≤ A.stop :=
    ⟨(mul_pos hp (E.ap i)).le,(mul_le_of_le_one_right hp.le ((target_anchor E 1).2 i)).trans hu⟩
  have hsq : (∑ i, b i^2) ≤ (∑ i, A.n A.stop i^2)+2*A.stop := by
    unfold b
    rw [(target_anchor E _).1]
    nlinarith only [hf,hu]
  have hm := A.sep
  have ha := A.pos
  have hz : 0 ≤ countAllowance A r y := by
    unfold countAllowance
    have := cost_nonneg A
    positivity
  have hx := one_deficit _ _ _ _ _ ht ha hz
    (fun i => ⟨(A.linear _ A.long le_rfl).2 i,(hb i).2⟩) hi hsq he
  have hq : 0 ≤ (2*Fintype.card β*countAllowance A r y+2)/A.α := by positivity
  apply normalize_counts E _ _ _ _ (add_nonneg hz hq) (A.size _ A.long le_rfl)
  intro i
  rw [abs_le]
  have hk := hx i
  unfold b at hk
  constructor <;> linarith only [he i,hk,hz,hq]

def count_increments_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (A : Window β) (v : ℕ), A.start ≤ v → v ≤ A.stop →
    (0 ≤ A.s A.stop-A.s v ∧ A.s A.stop-A.s v ≤ (A.stop:ℝ)-v) ∧
    ∀ i, 0 ≤ A.n A.stop i-A.n v i ∧ A.n A.stop i-A.n v i ≤ (A.stop:ℝ)-v
theorem count_increments : count_increments_stmt := by
  intro β _ _ A v hl hu
  obtain ⟨hs,hn⟩ := window_mono A v A.stop hl hu le_rfl
  have he := A.size v hl hu
  have hf := A.size _ A.long le_rfl
  refine ⟨⟨sub_nonneg.mpr hs,?_⟩,fun i => ⟨sub_nonneg.mpr (hn i),?_⟩⟩
  · linarith only [he,hf,sum_le_sum (s := univ) (fun i _ => hn i)]
  · have hk := single_le_sum (s := univ) (f := fun j => A.n A.stop j-A.n v j)
      (fun j _ => sub_nonneg.mpr (hn j)) (mem_univ i)
    rw [sum_sub_distrib] at hk
    linarith only [he,hf,hk,hs]

def error_change_stmt : Prop := ∀ n n' e e' α t V κ η d : ℝ,
    0 < α → 0 < t → 0 ≤ n'-n → n'-n ≤ d → α*t ≤ n' →
    |e| ≤ η → |n'*e'-n*e| ≤ V+κ*d →
    t*|e-e'| ≤ (V+(κ+η)*d)/α
theorem error_change : error_change_stmt := by
  intro n n' e e' α t V κ η d ha ht hl hu hn he hc
  have hk : n'*(e-e') = (n'-n)*e-(n'*e'-n*e) := by ring
  have hd : α*t*|e-e'| ≤ n'*|e-e'| := mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  have hf := abs_sub ((n'-n)*e) (n'*e'-n*e)
  rw [← hk,abs_mul,abs_of_pos ((mul_pos ha ht).trans_le hn),abs_mul,abs_of_nonneg hl] at hf
  apply (le_div_iff₀ ha).mpr
  linarith only [hd,hf,hc,mul_le_mul hu he (abs_nonneg _) (hl.trans hu)]

def residuals {β : Type} [Fintype β] [DecidableEq β] (A : Window β)
    (V κ η : ℝ) :=
  ∃ (gap : β → ℝ) (e : ℕ → ℝ) (f : ℕ → β → ℝ),
    ∀ v, A.start ≤ v → v ≤ A.stop →
      |e v| ≤ η ∧ |A.s A.stop*e A.stop-A.s v*e v| ≤ V+κ*((A.stop:ℝ)-v) ∧
      ∀ i, A.g v i=gap i+e v-f v i ∧ |f v i| ≤ η ∧
        |A.n A.stop i*f A.stop i-A.n v i*f v i| ≤ V+κ*((A.stop:ℝ)-v)

def variation_from_sums_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (A : Window β) (V κ η : ℝ), residuals A V κ η →
    variation A (2*V/A.α) (2*(κ+η)/A.α)
theorem variation_from_sums : variation_from_sums_stmt := by
  rintro β _ _ A V κ η ⟨gap,e,f,h⟩ v hl hu i
  obtain ⟨he,hf,hg⟩ := h v hl hu
  obtain ⟨hx,hy,hz⟩ := hg i
  have hf' := ((h _ A.long le_rfl).2.2 i).1
  have ht : (0:ℝ) < A.stop := by exact_mod_cast A.init.trans_le A.long
  obtain ⟨hs,hn⟩ := A.linear _ A.long le_rfl
  obtain ⟨⟨hm,hb⟩,hc⟩ := count_increments A v hl hu
  have hu' := error_change _ _ _ _ _ _ _ _ _ _ A.pos ht hm hb hs he hf
  have hv' := error_change _ _ _ _ _ _ _ _ _ _ A.pos ht (hc i).1 (hc i).2 (hn i) hy hz
  have hi : A.g v i-A.g A.stop i=(e v-e A.stop)-(f v i-f A.stop i) := by rw [hx,hf'];ring
  rw [hi]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) ht.le).trans
  rw [mul_add]
  apply (add_le_add hu' hv').trans
  exact le_of_eq (by ring)

def scale_exists_stmt : Prop := ∀ (k : ℕ) (m M α : ℝ), 0 < m → 0 < M → 0 < α →
    ∃ r κ η : ℝ, 0 < r ∧ 0 < κ ∧ 0 < η ∧ 2*k*M*r ≤ m^2 ∧
      3*(8/m)*(2*(κ+η)/α) ≤ r*α
theorem scale_exists : scale_exists_stmt := by
  intro k m M α hm hM ha
  let r := m^2/(2*k*M+1)
  let e := r*m*α^2/96
  have hr : 0 < r := by unfold r; positivity
  have he : 0 < e := by unfold e; positivity
  refine ⟨r,e,e,hr,he,he,?_,?_⟩
  · have hh : (2*k*M+1)*r=m^2 := by unfold r; field_simp
    linarith
  · apply le_of_eq
    unfold e
    field_simp
    ring

def tracking_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (A : Window β), room A →
    ∃ E : Design (A.g A.stop), ∀ r κ η V : ℝ, 0 < r → 0 < κ → 0 < η →
    2*Fintype.card β*A.M*r ≤ A.m^2 → 3*(8/A.m)*(2*(κ+η)/A.α) ≤ r*A.α →
    0 ≤ V → residuals A V κ η →
    |A.s A.stop-A.stop*W E| ≤ Fintype.card β*countRadius A r (2*V/A.α) ∧
    ∀ i, |A.n A.stop i-A.stop*ideal E i| ≤ (Fintype.card β+1:ℝ)*countRadius A r (2*V/A.α)
theorem tracking : tracking_stmt := by
  intro β _ _ _ A hr
  obtain ⟨E⟩ := design_exists (A.g A.stop) (fun i => A.sep.trans_le (A.gaps _ A.long le_rfl i).1)
  refine ⟨E,?_⟩
  intro r κ η V hb hk he hc hd hv hz
  have ha := A.pos
  exact window_tracking A E _ _ _ hr hb.le hc (by positivity) (by positivity) hd
    (variation_from_sums A V κ η hz)

/-! Strict invertibility of the Gaussian pair center. The gap within
the pair is held fixed. Outside gaps move by the change in level.
The algebra gives a secant estimate, including arbitrarily small gaps. -/

def design_lower_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (i : β), 2 ≤ D.x*g i^2
theorem design_lower : design_lower_stmt := by
  intro β _ g D i
  apply (mul_le_mul_iff_left₀ (D.ap i)).mp
  linarith only [D.eq i,(target_anchor D 1).2 i]

def relative_secant_stmt : Prop := ∀ X Y c : ℝ,
    0 < Y → Y < X → 1 < c → X ≤ c^2*Y → (X-Y)^2 < 4*(c-1)^2*X*Y
theorem relative_secant : relative_secant_stmt := by
  intro X Y c hY h hc he
  have hp := hY.trans h
  have hd : (c^2-1)^2 < 4*c^2*(c-1)^2 := by
    linarith only [show 0 < (c-1)^3*(3*c+1) from mul_pos
      (pow_pos (sub_pos.mpr hc) 3) (by linarith)]
  have hx : 0 < c := by linarith
  have hu : X-Y ≤ (c^2-1)*Y := by linarith
  have hv : c^2*(X-Y) ≤ (c^2-1)*X := by linarith
  have hf := mul_le_mul hu hv (mul_pos (pow_pos hx 2) (sub_pos.mpr h)).le
    ((sub_pos.mpr h).le.trans hu)
  apply (mul_lt_mul_iff_right₀ (pow_pos hx 2)).mp
  linarith only [hf,mul_lt_mul_of_pos_right hd (mul_pos hp hY)]

def inverse_secant_stmt : Prop := ∀ X Y c m g : ℝ,
    0 < X → 0 < Y → 0 < m → 0 < g → 1 < c → X ≤ c^2*Y →
    2 ≤ X*m^2 → 2 ≤ Y*g^2 →
    1/(Y*g)-1/(X*g) < (c-1)*m
theorem inverse_secant : inverse_secant_stmt := by
  intro X Y c m g hx hy hm hg hc he hu hv
  have hp := sub_pos.mpr hc
  have hb : X-Y < (c-1)*m*X*Y*g := by
    rcases le_or_gt X Y with h|h
    · exact (sub_nonpos.mpr h).trans_lt (by positivity)
    have hk := relative_secant X Y c hy h hc he
    have hq : (X-Y)^2 < ((c-1)*m*X*Y*g)^2 := by
      have hh := mul_le_mul hu hv (by norm_num) (by positivity)
      linarith only [hk,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (c-1)^2*X*Y)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hq
  field_simp
  linarith only [hb]

def center {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (y : ℝ) (i : β) := y-1/(D.x*g i)

def center_strict_stmt : Prop := ∀ {β : Type} [Fintype β] {g h : β → ℝ}
    (D : Design g) (E : Design h) (i : β) (y z : ℝ), y < z → h i=g i →
    (∀ j, h j ≤ g j+(z-y)) → center D y i < center E z i
theorem center_strict : center_strict_stmt := by
  intro β _ g h D E i y z hlt hfix hm
  haveI : Nonempty β := ⟨i⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ g univ_nonempty
  have hg := D.gap j
  have hz : 0 < z-y := sub_pos.mpr hlt
  let c := 1+(z-y)/g j
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hx := compare_roots E D c (by linarith) (fun k => by
    have hk := hj k (mem_univ k)
    have he : (z-y)/g j*g j=z-y := div_mul_cancel₀ _ hg.ne'
    unfold c
    linarith only [hm k,he,mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (z-y)/g j)])
  have he := design_lower E i
  rw [hfix] at he
  have ht := inverse_secant D.x E.x c (g j) (g i) D.pos E.pos hg (D.gap i) hc hx
    (design_lower D j) he
  have hw : (c-1)*g j=z-y := by
    unfold c
    rw [add_sub_cancel_left,div_mul_cancel₀ _ hg.ne']
  unfold center
  rw [hfix]
  linarith only [ht,hw]

def center_fraction_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (i : β) (y : ℝ),
    (y-center D y i)/g i = ideal D i/(W D+ideal D i) ∧
    0 < y-center D y i ∧ y-center D y i ≤ g i/2 ∧
    ∀ j, y-center D y i ≤ (g j)^2/(2*g i)
theorem center_fraction : center_fraction_stmt := by
  intro β _ g D i y
  have hx := D.pos
  have hw := (weight_positive D).1
  have ha := D.ap i
  have hg := D.gap i
  unfold center
  rw [sub_sub_cancel]
  refine ⟨?_,by positivity,?_,?_⟩
  · unfold ideal
    have hs : 0 < W D+W D*D.a i := by positivity
    field_simp
    linear_combination -D.eq i
  · field_simp
    linarith only [design_lower D i]
  · intro j
    field_simp
    linarith only [design_lower D j]

def center_above_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (i j : β) (y : ℝ), y-g j < center D y i
theorem center_above : center_above_stmt := by
  intro β _ g D i j y
  obtain ⟨_,_,hb,hq⟩ := center_fraction D i y
  have hi := D.gap i
  have hj := D.gap j
  rcases le_total (g i) (g j) with h|h
  · linarith
  have ht := (le_div_iff₀ (by positivity)).mp (hq j)
  by_contra! hle
  linarith only [ht,mul_le_mul_of_nonneg_left h hj.le,pow_pos hj 2,
    mul_le_mul_of_nonneg_right hle hi.le]

/-! Likelihood calculations for the scalar mixture test.
The ratio uses the common null level q and alternative displacement a. -/

def gain (x q a : ℝ) := a*(x-q)-a^2/2

def log_gaussian_stmt : Prop := ∀ x q a : ℝ, Real.exp (gain x q a)*gaussianPDFReal q 1 x =
    gaussianPDFReal (q+a) 1 x
theorem log_gaussian : log_gaussian_stmt := by
  intro x q a
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one]
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  unfold gain
  ring

def null_factor_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (μ q a : ℝ),
    P.map X=gaussianReal μ 1 →
    (∫ ω, Real.exp (gain (X ω) q a) ∂P) = Real.exp (a*(μ-q))
theorem null_factor : null_factor_stmt := by
  intro Ω _ P _ X μ q a hx
  have he (ω) : Real.exp (gain (X ω) q a) =
      Real.exp (a*(-q)-a^2/2)*Real.exp (a*X ω) := by
    rw [← Real.exp_add]
    unfold gain
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change Real.exp _ * mgf X P a = _
  rw [mgf_gaussianReal hx,NNReal.coe_one,← Real.exp_add]
  congr 1
  ring

def null_payoff_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (μ ν q D p : ℝ),
    P.map X=gaussianReal μ 1 → P.map Y=gaussianReal ν 1 →
    μ ≤ q → q ≤ ν → 0 < D → 0 ≤ p → p ≤ 1 →
    (∫ ω, Real.exp (gain (X ω) q (p*D)) ∂P) ≤ 1 ∧
    (∫ ω, Real.exp (gain (Y ω) q (-(1-p)*D)) ∂P) ≤ 1
theorem null_payoff : null_payoff_stmt := by
  intro Ω _ P _ X Y μ ν q D p hx hy h1 h2 h3 h4 h5
  rw [null_factor P X μ _ _ hx,null_factor P Y ν _ _ hy,Real.exp_le_one_iff,
    Real.exp_le_one_iff]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h1),
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr h5)) h3.le) (sub_nonneg.mpr h2)⟩

def logPair (s n a b q D p : ℝ) :=
  s*gain a q (p*D) + n*gain b q (-(1-p)*D)

def profile (N P d b D p : ℝ) :=
  N*P*(1-P)*d^2/2 + N*b^2/2-N*(b+(p-P)*D)^2/2-N*P*(1-P)*(D-d)^2/2

def likelihood_profile_stmt : Prop := ∀ N P a b q D p : ℝ,
    logPair (N*(1-P)) (N*P) a b q D p =
      profile N P (a-b) (q-(a-P*(a-b))) D p
theorem likelihood_profile : likelihood_profile_stmt := by
  intro N P a b q D p
  unfold logPair gain profile
  ring

def profile_cost_stmt : Prop := ∀ N P a b : ℝ, 0 < N → 0 < P → P < 1 →
    cost (N*(1-P)) (N*P) a b=N*P*(1-P)*(a-b)^2/2
theorem profile_cost : profile_cost_stmt := by
  intro N P a b hN hp hu
  have hv := sub_pos.mpr hu
  rw [cost_weight _ _ a b (by positivity) (by positivity)]
  unfold weight
  rw [show N*(1-P)+N*P=N by ring]
  field_simp

def profiled_upper_stmt : Prop := ∀ N P a b D p : ℝ, 0 < N → 0 < P → P < 1 →
    logPair (N*(1-P)) (N*P) a b (a-P*(a-b)) D p ≤
      cost (N*(1-P)) (N*P) a b - N*P*(1-P)*(D-(a-b))^2/2
theorem profiled_upper : profiled_upper_stmt := by
  intro N P a b D p hN hp hu
  rw [profile_cost _ _ _ _ hN hp hu,likelihood_profile,sub_self]
  unfold profile
  linarith only [mul_nonneg hN.le (sq_nonneg ((p-P)*D))]

def correction (b c : ℝ) := max (-c) (min b c)

def center_shift_stmt : Prop := ∀ b c e : ℝ, 0 < c → |e| ≤ c/2 →
    (b-correction b c+e)^2 + min (b^2) (c*|b|/2) ≤ b^2+e^2
theorem center_shift : center_shift_stmt := by
  intro b c e hc he
  have ⟨hl,hu⟩ := abs_le.mp he
  unfold correction
  rcases le_total b (-c) with h|h
  · rw [max_eq_left ((min_le_left b c).trans h),abs_of_nonpos (by linarith)]
    have hd := min_le_right (b^2) (c*(-b)/2)
    linarith only [hd,mul_nonneg (show 0 ≤ -c-b by linarith) (show 0 ≤ e+c/2 by linarith),
      mul_nonneg (show 0 ≤ -b by linarith) hc.le]
  rcases le_total b c with h'|h'
  · rw [min_eq_left h',max_eq_right h,sub_self,zero_add]
    exact (add_le_add (le_refl _) (min_le_left _ _)).trans_eq (add_comm _ _)
  rw [min_eq_right h',max_eq_right (by linarith : -c ≤ c),abs_of_nonneg (by linarith)]
  have hd := min_le_right (b^2) (c*b/2)
  linarith only [hd,mul_nonneg (show 0 ≤ b-c by linarith) (show 0 ≤ c/2-e by linarith),
    mul_nonneg (show 0 ≤ b by linarith) hc.le]

def feasible_slice_stmt : Prop := ∀ P p b c e D : ℝ, 0 < c → 0 < D →
    2*c ≤ P*D → 2*c ≤ (1-P)*D → |e| ≤ c/2 →
    (p-P)*D = -correction b c+e → 0 < p ∧ p < 1
theorem feasible_slice : feasible_slice_stmt := by
  intro P p b c e D hc hD hl hu he hp
  have hx : -c ≤ correction b c := le_max_left _ _
  have hy : correction b c ≤ c := max_le (by linarith) (min_le_right _ _)
  have ⟨he1,he2⟩ := abs_le.mp he
  constructor
  · apply (mul_lt_mul_iff_left₀ hD).mp
    linarith
  apply (mul_lt_mul_iff_left₀ hD).mp
  linarith

def profiled_lower_stmt : Prop := ∀ N P d b D p c e : ℝ, 0 < N → 0 < c → |e| ≤ c/2 →
    (p-P)*D = -correction b c+e →
    N*P*(1-P)*d^2/2 + N*min (b^2) (c*|b|/2)/2 - N*e^2/2 - N*(D-d)^2/8 ≤
      profile N P d b D p
theorem profiled_lower : profiled_lower_stmt := by
  intro N P d b D p c e hn hc he hp
  unfold profile
  rw [hp,← add_assoc b,← sub_eq_add_neg]
  have hh := center_shift b c e hc he
  linarith only [mul_le_mul_of_nonneg_left hh hn.le,
    mul_nonneg (mul_nonneg hn.le (sq_nonneg (P-1/2))) (sq_nonneg (D-d))]

def absorb_log_stmt : Prop := ∀ b v y : ℝ, 0 ≤ b → 0 < v → 0 ≤ y →
    Real.log (1+b*y) ≤ Real.log (1+b/v) + v*y
theorem absorb_log : absorb_log_stmt := by
  intro b v y hb hv hy
  have hh : 1+b*y ≤ (1+b/v)*(1+v*y) := by
    field_simp
    linarith only [hb,mul_nonneg (sq_nonneg v) hy]
  have hh' := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity)] at hh'
  linarith only [hh',Real.log_le_sub_one_of_pos (show 0 < 1+v*y by positivity)]

/-! The same profile relates the stopping evidence to a weighted sum
of log likelihoods. Sums of centered samples are denoted by X and Y.
The drift identity allows arbitrary counts. -/

def winnerSlope {β : Type} [Fintype β] {g : β → ℝ} (D : Design g) :=
  ∑ i, rho D i*(D.a i*disp D i)

def rivalSlope {β : Type} [Fintype β] {g : β → ℝ} (D : Design g) (i : β) :=
  -(rho D i*disp D i)

def varianceRate {β : Type} [Fintype β] {g : β → ℝ} (D : Design g) :=
  W D * winnerSlope D^2 + ∑ i, ideal D i * rivalSlope D i^2

def trueLL {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (i : β) (s n X Y : ℝ) :=
  s*(D.a i*disp D i)^2/2+n*disp D i^2/2+X*(D.a i*disp D i)-Y*disp D i

def true_likelihood_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (i : β) (s n y a b : ℝ),
    trueLL D i s n (s*(a-y)) (n*(b-(y-g i))) =
    s*gain a (center D y i) (y-center D y i) +
    n*gain b (center D y i) (y-g i-center D y i)
theorem true_likelihood : true_likelihood_stmt := by
  intro β _ g D i s n y a b
  unfold trueLL gain center
  rw [← (drift D i).2.1,(drift D i).2.2]
  ring

def evidence_drift_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (s X : ℝ) (n Y : β → ℝ),
    ∑ i, rho D i * trueLL D i s (n i) X (Y i) =
    rate D*(s+∑ i, n i) + winnerSlope D*X + ∑ i, rivalSlope D i*Y i
theorem evidence_drift : evidence_drift_stmt := by
  intro β _ g D s X n Y
  calc
    _ = ∑ i, (rho D i*(D.a i*disp D i)^2/2*s + rate D*n i +
        rho D i*(D.a i*disp D i)*X + rivalSlope D i*Y i) := by
      apply sum_congr rfl
      intro i _
      unfold trueLL rivalSlope
      linear_combination n i*(drift D i).1
    _ = _ := by
      simp only [sum_add_distrib,← sum_mul,← mul_sum,winnerSlope]
      rw [leader_drift D]
      ring

def variance_positive_stmt : Prop := ∀ {β : Type} [Fintype β] [Nonempty β] {g : β → ℝ}
    (D : Design g), 0 < winnerSlope D ∧ (∀ i, rivalSlope D i < 0) ∧ 0 < varianceRate D
theorem variance_positive : variance_positive_stmt := by
  intro β _ _ g D
  have h (i) := design_positive D i
  have ht : 0 < winnerSlope D := sum_pos (fun i _ =>
    mul_pos (h i).1 (mul_pos (D.ap i) (h i).2.1)) univ_nonempty
  refine ⟨ht,fun i => neg_neg_of_pos (mul_pos (h i).1 (h i).2.1),?_⟩
  exact add_pos_of_pos_of_nonneg (mul_pos (weight_positive D).1 (pow_pos ht 2))
    (sum_nonneg fun i _ => mul_nonneg (h i).2.2.le (sq_nonneg _))

def cost_remainder_stmt : Prop := ∀ s n a b y z q : ℝ, 0 < s → 0 < n →
    cost s n a b - (s*gain a q (y-q) + n*gain b q (z-q)) =
      (s*(a-y)^2+n*(b-z)^2)/2 - (s+n)*((s*a+n*b)/(s+n)-q)^2/2
theorem cost_remainder : cost_remainder_stmt := by
  intro s n a b y z q hs hn
  rw [cost_weight _ _ a b hs hn]
  have hp := add_pos hs hn
  unfold weight gain
  field_simp
  ring

/-! Comparison at a random decision time. If A is the event of a
correct answer, the integral of exp(-Z_i) on A is bounded by the
comparison law's error budget. A single weighted test avoids a factor
equal to the number of competitors in the probability bound. -/

def mixed_test_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ}
    (D : Design g) (Z : β → ℝ) (t : ℝ), (∑ i, rho D i*Z i) ≤ t →
    Real.exp (-t) ≤ ∑ i, rho D i*Real.exp (-Z i)
theorem mixed_test : mixed_test_stmt := by
  intro β _ g D Z t ht
  have hh (i) : Real.exp (-t)*(rho D i*(t+1)-rho D i*Z i) ≤ rho D i*Real.exp (-Z i) := by
    have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-Z i)) (Real.exp_pos (-t)).le
    rw [← Real.exp_add,show -t+(t-Z i) = -Z i by ring] at hu
    linarith only [mul_le_mul_of_nonneg_left hu (design_positive D i).1.le]
  apply le_trans _ (sum_le_sum (s := univ) fun i _ => hh i)
  rw [← mul_sum,sum_sub_distrib,← sum_mul,(share D).2,one_mul]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)

def comparison_tail_stmt : Prop := ∀ {β Ω : Type} [Fintype β] {g : β → ℝ} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Design g) (A : Set Ω)
    (Z : β → Ω → ℝ) (L u : ℝ), MeasurableSet A → (∀ i, Measurable (Z i)) →
    (∀ i, IntegrableOn (fun ω => Real.exp (-(Z i ω))) A P) →
    (∀ i, (∫ ω in A, Real.exp (-(Z i ω)) ∂P) ≤ Real.exp (-L)) →
    P.real {ω | ω ∈ A ∧ ∑ i, rho D i*Z i ω ≤ L-u} ≤ Real.exp (-u)
theorem comparison_tail : comparison_tail_stmt := by
  intro β Ω _ g _ P _ D A Z L u ha hm hi hr
  let B := {ω | ω ∈ A ∧ ∑ i, rho D i*Z i ω ≤ L-u}
  have hb : MeasurableSet B := ha.inter (measurableSet_le
    (Finset.measurable_fun_sum _ fun i _ => (hm i).const_mul _) measurable_const)
  have hs : B ⊆ A := fun _ h => h.1
  have ht (i) : (∫ ω in B, Real.exp (-(Z i ω)) ∂P) ≤ Real.exp (-L) := by
    apply le_trans _ (hr i)
    exact setIntegral_mono_set (hi i) (Eventually.of_forall (fun _ => (Real.exp_pos _).le))
      (Eventually.of_forall fun ω => @hs ω)
  have hf (i) (_ : i ∈ univ) :
      Integrable (fun ω => rho D i*Real.exp (-(Z i ω))) (P.restrict B) :=
    ((hi i).mono_set hs).const_mul _
  have hk : (∫ _ in B, Real.exp (-(L-u)) ∂P) ≤ Real.exp (-L) := by
    calc
      _ ≤ ∫ ω in B, ∑ i, rho D i*Real.exp (-(Z i ω)) ∂P :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (integrable_finset_sum _ hf)
          hb (fun ω h => mixed_test D (fun i => Z i ω) _ h.2)
      _ ≤ _ := by
        rw [integral_finset_sum _ hf]
        simp_rw [integral_const_mul]
        apply (sum_le_sum (s := univ) fun i _ =>
          mul_le_mul_of_nonneg_left (ht i) (design_positive D i).1.le).trans
        rw [← sum_mul,(share D).2,one_mul]
  rw [setIntegral_const,smul_eq_mul] at hk
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (-(L-u)))).mp
  rw [← Real.exp_add,show -u + -(L-u) = -L by ring]
  exact hk

def early_comparison_stmt : Prop := ∀ {β Ω : Type} [Fintype β] {g : β → ℝ} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Design g) (A : Set Ω)
    (Z : β → Ω → ℝ) (τ M M₀ : Ω → ℝ) (L u t r : ℝ),
    MeasurableSet A → (∀ i, Measurable (Z i)) → P.real Aᶜ ≤ Real.exp (-L) →
    (∀ i, IntegrableOn (fun ω => Real.exp (-(Z i ω))) A P) →
    (∀ i, (∫ ω in A, Real.exp (-(Z i ω)) ∂P) ≤ Real.exp (-L)) →
    (∀ ω, ω ∈ A → ∑ i, rho D i*Z i ω = rate D*τ ω+M ω) →
    P.real {ω | τ ω ≤ t} ≤ Real.exp (-L) + Real.exp (-u) +
      P.real {ω | τ ω ≤ t ∧ r < M ω-M₀ ω} +
      P.real {ω | L-u-r-rate D*t < M₀ ω}
theorem early_comparison : early_comparison_stmt := by
  intro β Ω _ g _ P _ D A Z τ M M₀ L u t r ha hm he hi hr hx
  let B := {ω | ω ∈ A ∧ ∑ i, rho D i*Z i ω ≤ L-u}
  let C := {ω | τ ω ≤ t ∧ r < M ω-M₀ ω}
  let F := {ω | L-u-r-rate D*t < M₀ ω}
  have hs : {ω | τ ω ≤ t} ⊆ Aᶜ ∪ B ∪ C ∪ F := by
    intro ω ht
    change τ ω ≤ t at ht
    by_cases h : ω ∈ A
    · by_cases hb : ∑ i, rho D i*Z i ω ≤ L-u
      · exact Or.inl (Or.inl (Or.inr ⟨h,hb⟩))
      rcases le_or_gt (M ω-M₀ ω) r with hd|hd
      · right
        change L-u-r-rate D*t < M₀ ω
        linarith only [hd,hx ω h,hb,mul_le_mul_of_nonneg_left ht (weight_positive D).2.le]
      · exact Or.inl (Or.inr ⟨ht,hd⟩)
    exact Or.inl (Or.inl (Or.inl h))
  have hb : P.real B ≤ Real.exp (-u) := comparison_tail P D A Z L u ha hm hi hr
  apply (measureReal_mono (μ := P) hs).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add_right
  apply (measureReal_union_le _ _).trans
  apply add_le_add_right
  exact (measureReal_union_le _ _).trans (add_le_add he hb)

def reference_variance_stmt : Prop := ∀ {β : Type} [Fintype β] {g : β → ℝ} (D : Design g)
    (t : ℝ) (s : ℕ) (n : β → ℕ), (s:ℝ) ≤ t*W D → t*W D ≤ s+1 →
    (∀ i, (n i:ℝ) ≤ t*ideal D i) → (∀ i, t*ideal D i ≤ n i+1) →
    let V := s*winnerSlope D^2+∑ i, n i*rivalSlope D i^2
    V ≤ t*varianceRate D ∧
    t*varianceRate D ≤ V+(winnerSlope D^2+∑ i, rivalSlope D i^2)
theorem reference_variance : reference_variance_stmt := by
  intro β _ g D t s n hl hu hd hh
  dsimp only
  unfold varianceRate
  rw [mul_add,← mul_assoc,mul_sum]
  simp_rw [← mul_assoc t (ideal D _)]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _))
  have hf := add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg (winnerSlope D)))
    (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right (hh i)
      (sq_nonneg (rivalSlope D i)))
  simp_rw [add_mul,one_mul,sum_add_distrib] at hf
  linarith only [hf]

/-! Direct statement in terms of the observed rewards and the first
permanent round. A single exponential tail bound works for every tie
choice, even if the choices are made differently on different paths. -/

def permanent_tail_stmt : Prop := ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (E : ℕ → Set Ω) (c : ℝ),
    (∀ t, MeasurableSet (E t)) → 0 < c →
    (∫⁻ ω, exponentialStamp k E c ω ∂P) < ⊤ →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      P.real {ω | (n:ℝ≥0∞) < firstPermanent k E ω} ≤ C*Real.exp (-(c*n))
theorem permanent_tail : permanent_tail_stmt := by
  intro Ω _ P _ k E c hm hc ht
  let I := ∫⁻ ω, exponentialStamp k E c ω ∂P
  refine ⟨I.toReal+1,by positivity,?_⟩
  intro n
  let S := {ω | (n:ℝ≥0∞) < firstPermanent k E ω}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (permanent_measurable k E hm)
  have he : S.indicator (fun _ => ENNReal.ofReal (Real.exp (c*n))) ≤ exponentialStamp k E c := by
    intro ω
    by_cases hw : ω ∈ S
    · rw [Set.indicator_of_mem hw]
      obtain ⟨j,hj⟩ := lt_iSup_iff.mp (show (n:ℝ≥0∞) < firstPermanent k E ω from hw)
      have hk : n < stamp k E j ω := by exact_mod_cast hj
      apply le_iSup_of_le j
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk.le) hc.le))
    rw [Set.indicator_of_notMem hw]
    exact zero_le _
  have hu := lintegral_mono (μ := P) he
  rw [lintegral_indicator_const hs] at hu
  have hv : ENNReal.ofReal (Real.exp (c*n)*P.real S) ≤ I := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hu
  have hh := (ENNReal.ofReal_le_iff_le_toReal ht.ne).mp hv
  change Real.exp (c*n)*P.real S ≤ I.toReal at hh
  change P.real S ≤ _
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  linarith

def first_delay_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [DecidableEq β]
    [Nontrivial β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : β → ℝ) (o : β) (Y : β → ℕ → Ω → ℝ),
    Function.Injective μ → winner μ o → (∀ i s, Measurable (Y i s)) →
    (∀ i, iIndepFun (Y i) P) → (∀ i s, P.map (Y i s)=gaussianReal (μ i) 1) →
    (∀ ω, ∃ p, rule (empirical Y ω) 0 p) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ p : Ω → Trace β, (∀ ω, rule (empirical Y ω) 0 (p ω)) →
    (∫⁻ ω, N₀ p o ω ∂P) < ⊤ ∧
    (∀ n : ℕ, P.real {ω | (n:ℝ≥0∞) < N₀ p o ω} ≤ C*Real.exp (-(c*n))) ∧
    ∀ ω n, N₀ p o ω ≤ (turn β n:ℝ≥0∞) ↔ ∀ t ≥ n, (p ω).B t=o ∧
      ∀ i, Real.sqrt ((turn β t:ℝ)/Fintype.card β) ≤ (p ω).N t i
theorem first_delay : first_delay_stmt := by
  intro β Ω _ _ _ _ P _ μ o Y hi ho hm hn hg
  obtain ⟨h1,h2⟩ := centered_law P μ Y hm hn hg
  let X := centered μ Y
  obtain ⟨a,e,T,_,he,h⟩ := common_obstruction P μ 0 o X hi ho le_rfl (tape_mgf P X h1 h2)
  let E (t : ℕ) := toMeasurable P (obstruction X μ 0 o a t)
  let k := Fintype.card β
  have ht := transient_moments P k T E e he h
  obtain ⟨C,hC,hb⟩ := permanent_tail P k E _ (fun _ => measurableSet_toMeasurable _ _)
    (by positivity) ht.2
  refine ⟨fun ω => trace_exists _ _,e/8,C,by positivity,hC,?_⟩
  intro p hp
  have hd (ω) : N₀ p o ω ≤ firstPermanent k E ω := by
    apply iSup_mono
    intro t
    apply Nat.cast_le.mpr
    apply stamp_order k (misses p o) E _ t ω
    intro j w hw
    exact subset_toMeasurable P _ ⟨p w,centered_rule μ Y 0 w _ (hp w),fun hf => hw hf.1⟩
  exact ⟨(lintegral_mono hd).trans_lt ht.1,fun n =>
    (measureReal_mono (μ := P) (fun ω hw => lt_of_lt_of_le hw (hd ω))).trans (hb n),
    sufficient_iff p o⟩

def measurable_delay_stmt : Prop := ∀ {β Ω : Type} [Fintype β] [MeasurableSpace Ω]
    (p : Ω → Trace β) (o : β), (∀ t, MeasurableSet {ω | (p ω).B t=o}) →
    (∀ t i, Measurable (fun ω => (p ω).N t i)) → Measurable (N₀ p o)
theorem measurable_delay : measurable_delay_stmt := by
  intro β Ω _ _ p o hb hn
  apply permanent_measurable
  intro t
  have hm (i : β) : MeasurableSet {ω |
      Real.sqrt ((turn β t:ℝ)/Fintype.card β) ≤ ((p ω).N t i:ℝ)} :=
    measurableSet_le measurable_const ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp (hn t i))
  have hh := (hb t).inter (MeasurableSet.iInter hm)
  simp only [← Set.setOf_forall] at hh
  exact hh.compl

end

end TopTwo

-- Public statement comparisons and dependency reports.
example : TopTwo.pair_exists_stmt := TopTwo.pair_exists
#print axioms TopTwo.pair_exists
example : TopTwo.trace_exists_stmt := TopTwo.trace_exists
#print axioms TopTwo.trace_exists
example : TopTwo.bump_monotone_stmt := TopTwo.bump_monotone
#print axioms TopTwo.bump_monotone
example : TopTwo.bump_total_stmt := TopTwo.bump_total
#print axioms TopTwo.bump_total
example : TopTwo.counts_total_stmt := TopTwo.counts_total
#print axioms TopTwo.counts_total
example : TopTwo.counts_mono_stmt := TopTwo.counts_mono
#print axioms TopTwo.counts_mono
example : TopTwo.counts_range_stmt := TopTwo.counts_range
#print axioms TopTwo.counts_range
example : TopTwo.challenger_balance_stmt := TopTwo.challenger_balance
#print axioms TopTwo.challenger_balance
example : TopTwo.leader_balance_stmt := TopTwo.leader_balance
#print axioms TopTwo.leader_balance
example : TopTwo.weight_limits_stmt := TopTwo.weight_limits
#print axioms TopTwo.weight_limits
example : TopTwo.cost_weight_stmt := TopTwo.cost_weight
#print axioms TopTwo.cost_weight
example : TopTwo.three_terms_stmt := TopTwo.three_terms
#print axioms TopTwo.three_terms
example : TopTwo.index_ceiling_stmt := TopTwo.index_ceiling
#print axioms TopTwo.index_ceiling
example : TopTwo.index_floor_stmt := TopTwo.index_floor
#print axioms TopTwo.index_floor
example : TopTwo.bounds_exist_stmt := TopTwo.bounds_exist
#print axioms TopTwo.bounds_exist
example : TopTwo.envelope_at_time_stmt := TopTwo.envelope_at_time
#print axioms TopTwo.envelope_at_time
example : TopTwo.reversed_pair_stmt := TopTwo.reversed_pair
#print axioms TopTwo.reversed_pair
example : TopTwo.barrier_bounds_stmt := TopTwo.barrier_bounds
#print axioms TopTwo.barrier_bounds
example : TopTwo.barrier_swapped_stmt := TopTwo.barrier_swapped
#print axioms TopTwo.barrier_swapped
example : TopTwo.challenger_barrier_stmt := TopTwo.challenger_barrier
#print axioms TopTwo.challenger_barrier
example : TopTwo.tier_order_stmt := TopTwo.tier_order
#print axioms TopTwo.tier_order
example : TopTwo.scale_mono_stmt := TopTwo.scale_mono
#print axioms TopTwo.scale_mono
example : TopTwo.scale_base_stmt := TopTwo.scale_base
#print axioms TopTwo.scale_base
example : TopTwo.scale_step_stmt := TopTwo.scale_step
#print axioms TopTwo.scale_step
example : TopTwo.leader_barrier_stmt := TopTwo.leader_barrier
#print axioms TopTwo.leader_barrier
example : TopTwo.control_step_stmt := TopTwo.control_step
#print axioms TopTwo.control_step
example : TopTwo.control_path_stmt := TopTwo.control_path
#print axioms TopTwo.control_path
example : TopTwo.constant_pos_stmt := TopTwo.constant_pos
#print axioms TopTwo.constant_pos
example : TopTwo.barrier_uniform_stmt := TopTwo.barrier_uniform
#print axioms TopTwo.barrier_uniform
example : TopTwo.forced_counts_stmt := TopTwo.forced_counts
#print axioms TopTwo.forced_counts
example : TopTwo.exponents_exist_stmt := TopTwo.exponents_exist
#print axioms TopTwo.exponents_exist
example : TopTwo.correct_if_large_stmt := TopTwo.correct_if_large
#print axioms TopTwo.correct_if_large
example : TopTwo.deterministic_exploration_stmt := TopTwo.deterministic_exploration
#print axioms TopTwo.deterministic_exploration
example : TopTwo.floor_threshold_stmt := TopTwo.floor_threshold
#print axioms TopTwo.floor_threshold
example : TopTwo.gaussian_mgf_stmt := TopTwo.gaussian_mgf
#print axioms TopTwo.gaussian_mgf
example : TopTwo.tape_mgf_stmt := TopTwo.tape_mgf
#print axioms TopTwo.tape_mgf
example : TopTwo.two_tails_stmt := TopTwo.two_tails
#print axioms TopTwo.two_tails
example : TopTwo.estimate_tail_stmt := TopTwo.estimate_tail
#print axioms TopTwo.estimate_tail
example : TopTwo.path_tail_stmt := TopTwo.path_tail
#print axioms TopTwo.path_tail
example : TopTwo.quantitative_tail_stmt := TopTwo.quantitative_tail
#print axioms TopTwo.quantitative_tail
example : TopTwo.first_permanent_iff_stmt := TopTwo.first_permanent_iff
#print axioms TopTwo.first_permanent_iff
example : TopTwo.sufficient_iff_stmt := TopTwo.sufficient_iff
#print axioms TopTwo.sufficient_iff
example : TopTwo.measurable_charge_stmt := TopTwo.measurable_charge
#print axioms TopTwo.measurable_charge
example : TopTwo.finite_penalty_stmt := TopTwo.finite_penalty
#print axioms TopTwo.finite_penalty
example : TopTwo.charge_bound_stmt := TopTwo.charge_bound
#print axioms TopTwo.charge_bound
example : TopTwo.summable_charge_stmt := TopTwo.summable_charge
#print axioms TopTwo.summable_charge
example : TopTwo.transient_moments_stmt := TopTwo.transient_moments
#print axioms TopTwo.transient_moments
example : TopTwo.exponential_transient_stmt := TopTwo.exponential_transient
#print axioms TopTwo.exponential_transient
example : TopTwo.stamp_order_stmt := TopTwo.stamp_order
#print axioms TopTwo.stamp_order
example : TopTwo.gaussian_bold_stmt := TopTwo.gaussian_bold
#print axioms TopTwo.gaussian_bold
example : TopTwo.finite_mean_exact_stmt := TopTwo.finite_mean_exact
#print axioms TopTwo.finite_mean_exact
example : TopTwo.permanent_measurable_stmt := TopTwo.permanent_measurable
#print axioms TopTwo.permanent_measurable
example : TopTwo.common_obstruction_stmt := TopTwo.common_obstruction
#print axioms TopTwo.common_obstruction
example : TopTwo.common_transient_stmt := TopTwo.common_transient
#print axioms TopTwo.common_transient
example : TopTwo.centered_law_stmt := TopTwo.centered_law
#print axioms TopTwo.centered_law
example : TopTwo.empirical_identity_stmt := TopTwo.empirical_identity
#print axioms TopTwo.empirical_identity
example : TopTwo.centered_rule_stmt := TopTwo.centered_rule
#print axioms TopTwo.centered_rule
example : TopTwo.unforced_exploration_stmt := TopTwo.unforced_exploration
#print axioms TopTwo.unforced_exploration
example : TopTwo.increments_add_stmt := TopTwo.increments_add
#print axioms TopTwo.increments_add
example : TopTwo.increment_mgf_stmt := TopTwo.increment_mgf
#print axioms TopTwo.increment_mgf
example : TopTwo.radius_sq_stmt := TopTwo.radius_sq
#print axioms TopTwo.radius_sq
example : TopTwo.radius_step_stmt := TopTwo.radius_step
#print axioms TopTwo.radius_step
example : TopTwo.block_end_tail_stmt := TopTwo.block_end_tail
#print axioms TopTwo.block_end_tail
example : TopTwo.missed_piece_stmt := TopTwo.missed_piece
#print axioms TopTwo.missed_piece
example : TopTwo.dyadic_factor_stmt := TopTwo.dyadic_factor
#print axioms TopTwo.dyadic_factor
example : TopTwo.maximal_tail_stmt := TopTwo.maximal_tail
#print axioms TopTwo.maximal_tail
example : TopTwo.measurable_tame_stmt := TopTwo.measurable_tame
#print axioms TopTwo.measurable_tame
example : TopTwo.tame_bound_stmt := TopTwo.tame_bound
#print axioms TopTwo.tame_bound
example : TopTwo.tame_tail_stmt := TopTwo.tame_tail
#print axioms TopTwo.tame_tail
example : TopTwo.normal_lower_stmt := TopTwo.normal_lower
#print axioms TopTwo.normal_lower
example : TopTwo.measurable_isolated_stmt := TopTwo.measurable_isolated
#print axioms TopTwo.measurable_isolated
example : TopTwo.isolated_sharp_stmt := TopTwo.isolated_sharp
#print axioms TopTwo.isolated_sharp
example : TopTwo.available_rival_stmt := TopTwo.available_rival
#print axioms TopTwo.available_rival
example : TopTwo.rival_score_stmt := TopTwo.rival_score
#print axioms TopTwo.rival_score
example : TopTwo.isolated_means_stmt := TopTwo.isolated_means
#print axioms TopTwo.isolated_means
example : TopTwo.rare_scale_bound_stmt := TopTwo.rare_scale_bound
#print axioms TopTwo.rare_scale_bound
example : TopTwo.moment_floor_stmt := TopTwo.moment_floor
#print axioms TopTwo.moment_floor
example : TopTwo.exponent_unbounded_stmt := TopTwo.exponent_unbounded
#print axioms TopTwo.exponent_unbounded
example : TopTwo.log_score_stmt := TopTwo.log_score
#print axioms TopTwo.log_score
example : TopTwo.log_blocked_stmt := TopTwo.log_blocked
#print axioms TopTwo.log_blocked
example : TopTwo.log_stays_hidden_stmt := TopTwo.log_stays_hidden
#print axioms TopTwo.log_stays_hidden
example : TopTwo.log_hidden_delay_stmt := TopTwo.log_hidden_delay
#print axioms TopTwo.log_hidden_delay
example : TopTwo.coefficient_slack_stmt := TopTwo.coefficient_slack
#print axioms TopTwo.coefficient_slack
example : TopTwo.two_squares_stmt := TopTwo.two_squares
#print axioms TopTwo.two_squares
example : TopTwo.deep_limit_stmt := TopTwo.deep_limit
#print axioms TopTwo.deep_limit
example : TopTwo.normal_charge_stmt := TopTwo.normal_charge
#print axioms TopTwo.normal_charge
example : TopTwo.moment_obstruction_stmt := TopTwo.moment_obstruction
#print axioms TopTwo.moment_obstruction
example : TopTwo.tied_example_stmt := TopTwo.tied_example
#print axioms TopTwo.tied_example
example : TopTwo.infinite_moments_plain_stmt := TopTwo.infinite_moments_plain
#print axioms TopTwo.infinite_moments_plain
example : TopTwo.root_continuous_stmt := TopTwo.root_continuous
#print axioms TopTwo.root_continuous
example : TopTwo.root_above_stmt := TopTwo.root_above
#print axioms TopTwo.root_above
example : TopTwo.design_root_stmt := TopTwo.design_root
#print axioms TopTwo.design_root
example : TopTwo.root_strict_stmt := TopTwo.root_strict
#print axioms TopTwo.root_strict
example : TopTwo.unique_root_stmt := TopTwo.unique_root
#print axioms TopTwo.unique_root
example : TopTwo.design_exists_stmt := TopTwo.design_exists
#print axioms TopTwo.design_exists
example : TopTwo.weight_positive_stmt := TopTwo.weight_positive
#print axioms TopTwo.weight_positive
example : TopTwo.design_positive_stmt := TopTwo.design_positive
#print axioms TopTwo.design_positive
example : TopTwo.share_stmt := TopTwo.share
#print axioms TopTwo.share
example : TopTwo.equal_targets_stmt := TopTwo.equal_targets
#print axioms TopTwo.equal_targets
example : TopTwo.equalized_stmt := TopTwo.equalized
#print axioms TopTwo.equalized
example : TopTwo.drift_stmt := TopTwo.drift
#print axioms TopTwo.drift
example : TopTwo.leader_drift_stmt := TopTwo.leader_drift
#print axioms TopTwo.leader_drift
example : TopTwo.pair_defect_stmt := TopTwo.pair_defect
#print axioms TopTwo.pair_defect
example : TopTwo.total_defect_stmt := TopTwo.total_defect
#print axioms TopTwo.total_defect
example : TopTwo.near_optimal_stmt := TopTwo.near_optimal
#print axioms TopTwo.near_optimal
example : TopTwo.optimal_iff_stmt := TopTwo.optimal_iff
#print axioms TopTwo.optimal_iff
example : TopTwo.target_anchor_stmt := TopTwo.target_anchor
#print axioms TopTwo.target_anchor
example : TopTwo.target_witness_stmt := TopTwo.target_witness
#print axioms TopTwo.target_witness
example : TopTwo.foil_slope_stmt := TopTwo.foil_slope
#print axioms TopTwo.foil_slope
example : TopTwo.foil_slope_lower_stmt := TopTwo.foil_slope_lower
#print axioms TopTwo.foil_slope_lower
example : TopTwo.selected_bound_stmt := TopTwo.selected_bound
#print axioms TopTwo.selected_bound
example : TopTwo.compare_coordinates_stmt := TopTwo.compare_coordinates
#print axioms TopTwo.compare_coordinates
example : TopTwo.compare_roots_stmt := TopTwo.compare_roots
#print axioms TopTwo.compare_roots
example : TopTwo.power_margin_stmt := TopTwo.power_margin
#print axioms TopTwo.power_margin
example : TopTwo.ratio_stability_stmt := TopTwo.ratio_stability
#print axioms TopTwo.ratio_stability
example : TopTwo.uniform_root_stmt := TopTwo.uniform_root
#print axioms TopTwo.uniform_root
example : TopTwo.uniform_ratio_stmt := TopTwo.uniform_ratio
#print axioms TopTwo.uniform_ratio
example : TopTwo.gap_stability_stmt := TopTwo.gap_stability
#print axioms TopTwo.gap_stability
example : TopTwo.window_range_stmt := TopTwo.window_range
#print axioms TopTwo.window_range
example : TopTwo.window_mono_stmt := TopTwo.window_mono
#print axioms TopTwo.window_mono
example : TopTwo.last_change_stmt := TopTwo.last_change
#print axioms TopTwo.last_change
example : TopTwo.lower_anchor_stmt := TopTwo.lower_anchor
#print axioms TopTwo.lower_anchor
example : TopTwo.switch_norm_stmt := TopTwo.switch_norm
#print axioms TopTwo.switch_norm
example : TopTwo.upper_anchor_stmt := TopTwo.upper_anchor
#print axioms TopTwo.upper_anchor
example : TopTwo.last_challenger_stmt := TopTwo.last_challenger
#print axioms TopTwo.last_challenger
example : TopTwo.progress_bound_stmt := TopTwo.progress_bound
#print axioms TopTwo.progress_bound
example : TopTwo.enough_room_stmt := TopTwo.enough_room
#print axioms TopTwo.enough_room
example : TopTwo.cost_nonneg_stmt := TopTwo.cost_nonneg
#print axioms TopTwo.cost_nonneg
example : TopTwo.current_overshoot_stmt := TopTwo.current_overshoot
#print axioms TopTwo.current_overshoot
example : TopTwo.target_motion_stmt := TopTwo.target_motion
#print axioms TopTwo.target_motion
example : TopTwo.last_pull_bound_stmt := TopTwo.last_pull_bound
#print axioms TopTwo.last_pull_bound
example : TopTwo.one_deficit_stmt := TopTwo.one_deficit
#print axioms TopTwo.one_deficit
example : TopTwo.normalize_counts_stmt := TopTwo.normalize_counts
#print axioms TopTwo.normalize_counts
example : TopTwo.window_tracking_stmt := TopTwo.window_tracking
#print axioms TopTwo.window_tracking
example : TopTwo.count_increments_stmt := TopTwo.count_increments
#print axioms TopTwo.count_increments
example : TopTwo.error_change_stmt := TopTwo.error_change
#print axioms TopTwo.error_change
example : TopTwo.variation_from_sums_stmt := TopTwo.variation_from_sums
#print axioms TopTwo.variation_from_sums
example : TopTwo.scale_exists_stmt := TopTwo.scale_exists
#print axioms TopTwo.scale_exists
example : TopTwo.tracking_stmt := TopTwo.tracking
#print axioms TopTwo.tracking
example : TopTwo.design_lower_stmt := TopTwo.design_lower
#print axioms TopTwo.design_lower
example : TopTwo.relative_secant_stmt := TopTwo.relative_secant
#print axioms TopTwo.relative_secant
example : TopTwo.inverse_secant_stmt := TopTwo.inverse_secant
#print axioms TopTwo.inverse_secant
example : TopTwo.center_strict_stmt := TopTwo.center_strict
#print axioms TopTwo.center_strict
example : TopTwo.center_fraction_stmt := TopTwo.center_fraction
#print axioms TopTwo.center_fraction
example : TopTwo.center_above_stmt := TopTwo.center_above
#print axioms TopTwo.center_above
example : TopTwo.log_gaussian_stmt := TopTwo.log_gaussian
#print axioms TopTwo.log_gaussian
example : TopTwo.null_factor_stmt := TopTwo.null_factor
#print axioms TopTwo.null_factor
example : TopTwo.null_payoff_stmt := TopTwo.null_payoff
#print axioms TopTwo.null_payoff
example : TopTwo.likelihood_profile_stmt := TopTwo.likelihood_profile
#print axioms TopTwo.likelihood_profile
example : TopTwo.profile_cost_stmt := TopTwo.profile_cost
#print axioms TopTwo.profile_cost
example : TopTwo.profiled_upper_stmt := TopTwo.profiled_upper
#print axioms TopTwo.profiled_upper
example : TopTwo.center_shift_stmt := TopTwo.center_shift
#print axioms TopTwo.center_shift
example : TopTwo.feasible_slice_stmt := TopTwo.feasible_slice
#print axioms TopTwo.feasible_slice
example : TopTwo.profiled_lower_stmt := TopTwo.profiled_lower
#print axioms TopTwo.profiled_lower
example : TopTwo.absorb_log_stmt := TopTwo.absorb_log
#print axioms TopTwo.absorb_log
example : TopTwo.true_likelihood_stmt := TopTwo.true_likelihood
#print axioms TopTwo.true_likelihood
example : TopTwo.evidence_drift_stmt := TopTwo.evidence_drift
#print axioms TopTwo.evidence_drift
example : TopTwo.variance_positive_stmt := TopTwo.variance_positive
#print axioms TopTwo.variance_positive
example : TopTwo.cost_remainder_stmt := TopTwo.cost_remainder
#print axioms TopTwo.cost_remainder
example : TopTwo.mixed_test_stmt := TopTwo.mixed_test
#print axioms TopTwo.mixed_test
example : TopTwo.comparison_tail_stmt := TopTwo.comparison_tail
#print axioms TopTwo.comparison_tail
example : TopTwo.early_comparison_stmt := TopTwo.early_comparison
#print axioms TopTwo.early_comparison
example : TopTwo.reference_variance_stmt := TopTwo.reference_variance
#print axioms TopTwo.reference_variance
example : TopTwo.permanent_tail_stmt := TopTwo.permanent_tail
#print axioms TopTwo.permanent_tail
example : TopTwo.first_delay_stmt := TopTwo.first_delay
#print axioms TopTwo.first_delay
example : TopTwo.measurable_delay_stmt := TopTwo.measurable_delay
#print axioms TopTwo.measurable_delay

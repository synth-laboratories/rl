import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

import Mathlib.Tactic.FinCases

/-! Tropical potentials, scenario certificates and the expression of a
binary expectation by shared affine uncertainty. All payoffs and
potentials here are finite reals. -/

open Finset
open scoped Classical

namespace RobustTropical
noncomputable section

structure ReplyGraph (S A : Type) where
  next : S → A → S
  cost : S → A → ℝ

inductive Walk {S A : Type} (G : ReplyGraph S A) (U : Finset S) :
    S → S → ℝ → Prop
  | stop (i : S) : Walk G U i i 0
  | step {i j : S} {v : ℝ} (a : A) (hi : i ∈ U)
      (tail : Walk G U (G.next i a) j v) : Walk G U i j (G.cost i a + v)

def sound {S A : Type} [Fintype S] (G : ReplyGraph S A) :=
  ∀ i w, Walk G univ i i w → 0 ≤ w

def potential {S A : Type} (G : ReplyGraph S A) (x : S → ℝ) :=
  ∀ i a, x i ≤ G.cost i a + x (G.next i a)

def walk_bound_stmt : Prop :=
  ∀ {S A : Type} (G : ReplyGraph S A) (U : Finset S) (x : S → ℝ),
    potential G x → ∀ i j w, Walk G U i j w → x i ≤ w + x j

theorem walk_bound : walk_bound_stmt := by
  intro S A G U x hx i j w p
  induction p with
  | stop => simp
  | @step i j v a _ _ ih =>
    have h := hx i a
    linarith

def no_negative_cycle_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (G : ReplyGraph S A) (x : S → ℝ),
    potential G x → sound G

theorem no_negative_cycle : no_negative_cycle_stmt := by
  intro S A _ G x h i w p
  linarith [walk_bound G univ x h i i w p]

def enlarge_walk_stmt : Prop :=
  ∀ {S A : Type} (G : ReplyGraph S A) (U V : Finset S),
    U ⊆ V → ∀ i j w, Walk G U i j w → Walk G V i j w

theorem enlarge_walk : enlarge_walk_stmt := by
  intro S A G U V sub i j w p
  induction p with
  | stop => exact .stop _
  | step a hi _ ih => exact .step a (sub hi) ih

def last_visit_stmt : Prop :=
  ∀ {S A : Type} (G : ReplyGraph S A) (U : Finset S) (z i j : S) (w : ℝ),
    Walk G U i j w → Walk G (U.erase z) i j w ∨
      ∃ (a : A) (c d : ℝ), Walk G U i z c ∧
        Walk G (U.erase z) (G.next z a) j d ∧ w = c + (G.cost z a + d)

theorem last_visit : last_visit_stmt := by
  intro S A G U z i j w p
  induction p with
  | stop => exact Or.inl (.stop _)
  | @step i j v a hi _ ih =>
    rcases ih with gone | ⟨b, c, d, path, tail, hv⟩
    · by_cases e : i = z
      · subst i
        exact Or.inr ⟨a, 0, v, .stop _, gone, (zero_add _).symm⟩
      · exact Or.inl (.step a (mem_erase.mpr ⟨e, hi⟩) gone)
    · exact Or.inr ⟨b, G.cost i a + c, d, .step a hi path, tail, by rw [hv, add_assoc]⟩

def finite_floor_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (G : ReplyGraph S A) (M : ℝ), 0 ≤ M →
    (∀ i a, -M ≤ G.cost i a) → sound G →
    ∀ (U : Finset S) i j w, Walk G U i j w → -(U.card : ℝ) * M ≤ w

theorem finite_floor : finite_floor_stmt := by
  intro S A _ G M hm hcost good U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro i j w p
    rcases last_visit G U i i j w p with gone | ⟨a, c, d, cycle, path, eq⟩
    · cases gone with
      | stop => exact mul_nonpos_of_nonpos_of_nonneg (by simp) hm
      | step a hi _ => exact (notMem_erase _ _ hi).elim
    · have hc := good i c (enlarge_walk G U univ (subset_univ _) i i c cycle)
      by_cases hi : i ∈ U
      · have hd := ih _ (erase_ssubset hi) _ j d path
        have e : (U.card : ℝ) = ((U.erase i).card : ℝ) + 1 := by
          exact_mod_cast (card_erase_add_one hi).symm
        rw [e]
        linarith [hcost i a]
      · cases p with
        | stop => exact mul_nonpos_of_nonpos_of_nonneg (by simp) hm
        | step b hin _ => exact (hi hin).elim

section Plain
variable {S A : Type} [Fintype S]

def costs (G : ReplyGraph S A) (i : S) : Set ℝ :=
  {c | ∃ j, Walk G univ i j c}

def floorCost (G : ReplyGraph S A) (i : S) := sInf (costs G i)

def floor_finite_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (G : ReplyGraph S A),
    sound G → ∀ i, BddBelow (costs G i) ∧ (costs G i).Nonempty

theorem floor_finite : floor_finite_stmt := by
  intro S A _ _ G good i
  let M := ∑ j, ∑ a, |G.cost j a|
  have h : 0 ≤ M :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hc (k : S) (a : A) : -M ≤ G.cost k a := by
    have e : |G.cost k a| ≤ M := calc
      _ ≤ ∑ b, |G.cost k b| := single_le_sum (f := fun b => |G.cost k b|)
        (fun _ _ => abs_nonneg _) (mem_univ a)
      _ ≤ M := single_le_sum (f := fun j => ∑ b, |G.cost j b|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k)
    exact (abs_le.mp e).1
  refine ⟨⟨-((univ : Finset S).card : ℝ) * M, ?_⟩, 0, i, .stop _⟩
  rintro w ⟨j, p⟩
  exact finite_floor G M h hc good univ i j w p

def walk_potential_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (G : ReplyGraph S A),
    sound G → potential G (floorCost G)

theorem walk_potential : walk_potential_stmt := by
  intro S A _ _ G good i a
  have h := (floor_finite G good i).1
  rw [← sub_le_iff_le_add']
  apply le_csInf (floor_finite G good (G.next i a)).2
  rintro w ⟨j, p⟩
  rw [sub_le_iff_le_add']
  exact csInf_le h ⟨j, Walk.step a (mem_univ _) p⟩

def difference_constraints_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (G : ReplyGraph S A),
    (∃ x, potential G x) ↔ sound G

theorem difference_constraints : difference_constraints_stmt := by
  intro S A _ _ G
  exact ⟨fun ⟨x, h⟩ => no_negative_cycle G x h, fun h => ⟨_, walk_potential G h⟩⟩

def selected (w : S → A → S → ℝ) (σ : S → A → S) : ReplyGraph S A :=
  ⟨σ, fun i a => w i a (σ i a)⟩

def tropical_equivalence_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    (J : S → A → Finset S) (w : S → A → S → ℝ),
    (∃ x : S → ℝ, ∀ i a, ∃ j ∈ J i a, x i ≤ w i a j + x j) ↔
      ∃ σ : S → A → S, (∀ i a, σ i a ∈ J i a) ∧ sound (selected w σ)

theorem tropical_equivalence : tropical_equivalence_stmt := by
  intro S A _ _ J w
  constructor
  · rintro ⟨x, h⟩
    choose σ hl hw using h
    exact ⟨σ, hl, no_negative_cycle (selected w σ) x hw⟩
  · rintro ⟨σ, hl, good⟩
    exact ⟨floorCost (selected w σ), fun i a =>
      ⟨σ i a, hl i a, walk_potential (selected w σ) good i a⟩⟩

def threshold_walk_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (G : ReplyGraph S A) (x : S → ℝ),
    potential G x → ∃ M : ℝ, ∀ i j w, Walk G univ i j w → -M ≤ w

theorem threshold_walk : threshold_walk_stmt := by
  intro S A _ G x h
  refine ⟨2 * ∑ i, |x i|, ?_⟩
  intro i j w p
  have bound (k : S) : |x k| ≤ ∑ t, |x t| :=
    single_le_sum (f := fun t => |x t|) (fun _ _ => abs_nonneg _) (mem_univ k)
  linarith [(abs_le.mp (bound i)).1, (abs_le.mp (bound j)).2, walk_bound G univ x h i j w p]

end Plain

/-! The lower certificate is a family of weighted replies.
The upper certificate contains a closed set and one scenario per state
in that set. -/

structure Instance (S A Z : Type) where
  successors : S → A → Finset S
  w : S → A → Z → S → ℝ

section Bounds
variable {S A Z : Type}

def validOn (G : Instance S A Z) (U : Set Z) (x : S → ℝ) (l : ℝ) :=
  ∀ i a z, z ∈ U → ∃ j ∈ G.successors i a, l + x i ≤ G.w i a z j + x j

structure Upper (G : Instance S A Z) (l : ℝ) (I : Finset S)
    (a : S → A) (z : S → Z) (h : S → ℝ) : Prop where
  occupied : I.Nonempty
  closed : ∀ i ∈ I, G.successors i (a i) ⊆ I
  bound : ∀ i ∈ I, ∀ j ∈ G.successors i (a i), G.w i (a i) (z i) j + h j ≤ l + h i

def obstruction_stmt : Prop :=
  ∀ {S A Z : Type} {G : Instance S A Z} {l : ℝ} {I : Finset S}
    {a : S → A} {z : S → Z} {h : S → ℝ}, Upper G l I a z h →
    ∀ (x : S → ℝ) (m : ℝ), validOn G (↑(I.image z)) x m → m ≤ l

theorem obstruction : obstruction_stmt := by
  intro S A Z G l I a z h upper x m feasible
  obtain ⟨i, hi, best⟩ := exists_max_image I (fun j => x j - h j) upper.occupied
  obtain ⟨j, hj, step⟩ := feasible i (a i) (z i) (mem_image_of_mem z hi)
  have h1 := best j (upper.closed i hi hj)
  have h2 := upper.bound i hi j hj
  linarith

def sparse_certificate_stmt : Prop :=
  ∀ {S A Z : Type} [Fintype S] {G : Instance S A Z} {l : ℝ} {I : Finset S}
    {a : S → A} {z : S → Z} {h : S → ℝ} {x : S → ℝ},
    Upper G l I a z h → validOn G Set.univ x l →
    ∃ U : Finset Z, U.card ≤ Fintype.card S ∧ validOn G (↑U) x l ∧
      (∀ y m, validOn G (↑U) y m → m ≤ l) ∧ (∀ y m, validOn G Set.univ y m → m ≤ l)

theorem sparse_certificate : sparse_certificate_stmt := by
  intro S A Z _ G l I a z h x upper lower
  refine ⟨I.image z, card_image_le.trans (card_le_univ I), ?_, obstruction upper, ?_⟩
  · exact fun i b u _ => lower i b u (Set.mem_univ _)
  · intro y m q
    exact obstruction upper y m (fun i b u _ => q i b u (Set.mem_univ _))

def mix (J : Finset S) (p x : S → ℝ) := ∑ j ∈ J, p j * x j

structure Response (G : Instance S A Z) (i : S) (a : A) where
  p : S → ℝ
  r : ℝ
  pos : ∀ j ∈ G.successors i a, 0 ≤ p j
  total : ∑ j ∈ G.successors i a, p j = 1
  minorant : ∀ z, r ≤ mix (G.successors i a) p (G.w i a z)

def dual_weak_stmt : Prop :=
  ∀ {S K V : Type} [Fintype K] [Fintype V] (J : Finset S) (p w : S → ℝ)
    (d : S → V → ℝ) (b y : K → ℝ) (z : V → ℝ) (C : K → V → ℝ),
    (∀ k, 0 ≤ y k) → (∀ k, ∑ v, C k v * z v ≤ b k) →
    (∀ v, (∑ k, y k * C k v) + (∑ j ∈ J, p j * d j v) = 0) →
    (∑ j ∈ J, p j * w j) - (∑ k, b k * y k) ≤
      ∑ j ∈ J, p j * (w j + ∑ v, d j v * z v)

theorem dual_weak : dual_weak_stmt := by
  intro S K V _ _ J p w d b y z C hy hz hd
  have h : ∑ k, (∑ v, C k v * z v) * y k ≤ ∑ k, b k * y k :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hz k) (hy k)
  have balance :
      (∑ k, (∑ v, C k v * z v) * y k) + (∑ j ∈ J, p j * ∑ v, d j v * z v) = 0 := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm, sum_comm (s := J), ← sum_add_distrib]
    refine sum_eq_zero fun v _ => ?_
    have e := congrArg (fun q : ℝ => q * z v) (hd v)
    simp only [add_mul, sum_mul, zero_mul] at e
    simp only [mul_comm, mul_left_comm] at e ⊢
    exact e
  simp only [mul_add, sum_add_distrib]
  linarith

def weighted_reply_stmt : Prop :=
  ∀ {S A Z : Type} {G : Instance S A Z} {i : S} {a : A} (q : Response G i a)
    (x : S → ℝ) (c : ℝ), c ≤ q.r + mix (G.successors i a) q.p x →
    ∀ z, ∃ j ∈ G.successors i a, c ≤ G.w i a z j + x j

theorem weighted_reply : weighted_reply_stmt := by
  intro S A Z G i a q x c hc z
  have hp : (G.successors i a).Nonempty := by
    by_contra he
    have e := q.total
    rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty] at e
    exact zero_ne_one e
  obtain ⟨k, hk, maxk⟩ := exists_max_image _ (fun j => G.w i a z j + x j) hp
  refine ⟨k, hk, ?_⟩
  calc
    _ ≤ mix (G.successors i a) q.p (G.w i a z) + mix (G.successors i a) q.p x :=
      hc.trans (add_le_add_right (q.minorant z) _)
    _ = ∑ j ∈ G.successors i a, q.p j * (G.w i a z j + x j) := by
      simp only [mix, mul_add, sum_add_distrib]
    _ ≤ ∑ j ∈ G.successors i a, q.p j * (G.w i a z k + x k) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (maxk j hj) (q.pos j hj)
    _ = _ := by rw [← sum_mul, q.total, one_mul]

end Bounds

section Expansion

open Filter
open scoped Topology

def first_two_stmt : Prop :=
  ∀ (t u v : ℕ → ℝ) (a b c d : ℝ),
    (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
    Tendsto u atTop (𝓝 c) → Tendsto v atTop (𝓝 d) →
    (∀ k, a + t k * u k ≤ b + t k * v k) →
    a ≤ b ∧ (a = b → c ≤ d)

theorem first_two : first_two_stmt := by
  intro t u v a b c d ht hz hu hv h
  constructor
  · have h1 : Tendsto (fun k => a + t k * u k) atTop (𝓝 a) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := a) (f := atTop)).add (hz.mul hu)
    have h2 : Tendsto (fun k => b + t k * v k) atTop (𝓝 b) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := b) (f := atTop)).add (hz.mul hv)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall h)
  · rintro rfl
    exact le_of_tendsto_of_tendsto hu hv (Eventually.of_forall fun k =>
      le_of_mul_le_mul_left (le_of_add_le_add_left (h k)) (ht k))

def mix_limit_stmt : Prop :=
  ∀ {S : Type} (J : Finset S) (p : S → ℝ) (U : ℕ → S → ℝ) (h : S → ℝ),
    (∀ i, Tendsto (fun k => U k i) atTop (𝓝 (h i))) →
    Tendsto (fun k => mix J p (U k)) atTop (𝓝 (mix J p h))

theorem mix_limit : mix_limit_stmt := by
  intro S J p U h hu
  unfold mix
  induction J using Finset.induction_on with
  | empty => simp only [sum_empty]; exact tendsto_const_nhds
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    exact (tendsto_const_nhds.mul (hu i)).add ih

def discounted_coeff_stmt : Prop :=
  ∀ {S : Type} (J : Finset S) (p g u : S → ℝ) (r t : ℝ),
    t * r + (1-t) * mix J p (fun j => g j + t * u j) =
      mix J p g + t * (r + (1-t) * mix J p u - mix J p g)

theorem discounted_coeff : discounted_coeff_stmt := by
  intro S J p g u r t
  have h : mix J p (fun j => g j + t * u j) = mix J p g + t * mix J p u := by
    simp only [mix, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [h]
  ring

def reply_expansion_stmt : Prop :=
  ∀ {S : Type} (i : S) (J : Finset S) (p g h : S → ℝ)
    (r : ℝ) (t : ℕ → ℝ) (U : ℕ → S → ℝ),
    (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
    (∀ j, Tendsto (fun k => U k j) atTop (𝓝 (h j))) →
    (∀ k, g i + t k * U k i ≤ t k * r +
      (1-t k) * mix J p (fun j => g j + t k * U k j)) →
    g i ≤ mix J p g ∧ (g i = mix J p g → g i + h i ≤ r + mix J p h)

theorem reply_expansion : reply_expansion_stmt := by
  intro S i J p g h r t U ht hz hu sel
  have lim : Tendsto (fun k => r + (1 - t k) * mix J p (U k) - mix J p g)
      atTop (𝓝 (r + mix J p h - mix J p g)) := by
    have hh := ((tendsto_const_nhds (x := r)).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub hz).mul
        (mix_limit J p U h hu))).sub (tendsto_const_nhds (x := mix J p g))
    simpa only [sub_zero, one_mul] using hh
  simp_rw [discounted_coeff J p g] at sel
  obtain ⟨low, eq⟩ := first_two t _ _ _ _ _ _ ht hz (hu i) lim sel
  exact ⟨low, fun e => by linarith [eq e]⟩

def scenario_expansion_stmt : Prop :=
  ∀ (a b c d w : ℝ) (t u v r : ℕ → ℝ),
    (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
    Tendsto u atTop (𝓝 c) → Tendsto v atTop (𝓝 d) → Tendsto r atTop (𝓝 w) →
    (∀ k, t k * r k + (1 - t k) * (b + t k * v k) ≤ a + t k * u k) →
    b ≤ a ∧ (a = b → w + d ≤ a + c)

theorem scenario_expansion : scenario_expansion_stmt := by
  intro a b c d w t u v r ht hz hu hv hw sel
  have lim : Tendsto (fun k => r k + (1 - t k) * v k - b) atTop (𝓝 (w + d - b)) := by
    have h := (hw.add (((tendsto_const_nhds (x := (1:ℝ))).sub hz).mul hv)).sub
      (tendsto_const_nhds (x := b))
    simpa only [sub_zero, one_mul] using h
  have test (k : ℕ) : b + t k * (r k + (1 - t k) * v k - b) ≤ a + t k * u k := by
    linarith [sel k]
  obtain ⟨up, eq⟩ := first_two t _ _ _ _ _ _ ht hz lim hu test
  exact ⟨up, fun e => by linarith [eq e.symm]⟩

end Expansion

section Lifting

open Filter
open scoped Topology

def liftAmount (d k : ℝ) := if 0 < d then max 0 (k/d) else 0

def shift_lemma_stmt : Prop :=
  ∀ (d k L : ℝ), 0 ≤ d → (d = 0 → k ≤ 0) → liftAmount d k ≤ L → k ≤ L*d

theorem shift_lemma : shift_lemma_stmt := by
  intro d k L h z bound
  obtain e | p := eq_or_lt_of_le h
  · simpa only [← e, mul_zero] using z e.symm
  · rw [liftAmount, if_pos p] at bound
    exact (div_le_iff₀ p).mp ((le_max_right _ _).trans bound)

def uniform_lift_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (d k : S → A → ℝ),
    (∀ i a, 0 ≤ d i a) → (∀ i a, d i a = 0 → k i a ≤ 0) →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i a, k i a ≤ L * d i a

theorem uniform_lift : uniform_lift_stmt := by
  intro S A _ _ d k hd hk
  let amt := fun i a => liftAmount (d i a) (k i a)
  have hp (i : S) (a : A) : 0 ≤ amt i a := by
    unfold amt liftAmount
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hs (i : S) : 0 ≤ ∑ a, amt i a := sum_nonneg fun a _ => hp i a
  refine ⟨∑ i, ∑ a, amt i a, sum_nonneg fun i _ => hs i, ?_⟩
  intro i a
  apply shift_lemma _ _ _ (hd i a) (hk i a)
  exact (single_le_sum (f := amt i) (fun b _ => hp i b) (mem_univ a)).trans
    (single_le_sum (f := fun j => ∑ b, amt j b) (fun j _ => hs j) (mem_univ i))

def mix_shift_stmt : Prop :=
  ∀ {S : Type} (J : Finset S) (p g h : S → ℝ) (L : ℝ),
    mix J p (fun i => h i + L * g i) = mix J p h + L * mix J p g

theorem mix_shift : mix_shift_stmt := by
  intro S J p g h L
  simp only [mix, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

def lower_vector_stmt : Prop :=
  ∀ {S A Z : Type} [Fintype S] [Fintype A] (G : Instance S A Z)
    (q : ∀ i a, Response G i a) (g h : S → ℝ) (l : ℝ),
    (∀ i, l ≤ g i) →
    (∀ i a, g i ≤ mix (G.successors i a) (q i a).p g ∧
      (g i = mix (G.successors i a) (q i a).p g →
        g i + h i ≤ (q i a).r + mix (G.successors i a) (q i a).p h)) →
    ∃ L : ℝ, 0 ≤ L ∧ validOn G Set.univ (fun i => h i + L * g i) l

theorem lower_vector : lower_vector_stmt := by
  intro S A Z _ _ G q g h l low cmp
  let d i a := mix (G.successors i a) (q i a).p g - g i
  let k i a := l + h i - ((q i a).r + mix (G.successors i a) (q i a).p h)
  have hd (i : S) (a : A) : 0 ≤ d i a := sub_nonneg.mpr (cmp i a).1
  have hk (i : S) (a : A) (e : d i a = 0) : k i a ≤ 0 :=
    sub_nonpos.mpr ((add_le_add_right (low i) _).trans
      ((cmp i a).2 (sub_eq_zero.mp e).symm))
  obtain ⟨L, pos, lift⟩ := uniform_lift d k hd hk
  refine ⟨L, pos, ?_⟩
  intro i a z _
  apply weighted_reply (q i a) (fun j => h j + L * g j) _ _ z
  rw [mix_shift]
  have hl := lift i a
  unfold d k at hl
  linarith

def upper_region_stmt : Prop :=
  ∀ {S A Z : Type} [Fintype S] (G : Instance S A Z)
    (a : S → A) (z : S → Z) (g h : S → ℝ) (s : S),
    (∀ i, g s ≤ g i) →
    (∀ i, ∀ j ∈ G.successors i (a i),
      g j ≤ g i ∧ (g i = g j → G.w i (a i) (z i) j + h j ≤ g i + h i)) →
    Upper G (g s) (univ.filter (fun i => g i = g s)) a z h

theorem upper_region : upper_region_stmt := by
  intro S A Z _ G a z g h s low sel
  refine ⟨⟨s, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, ?_, ?_⟩
  · intro i hi j hj
    have e := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, le_antisymm ((sel i j hj).1.trans e.le) (low j)⟩
  · intro i hi j hj
    have e := (mem_filter.mp hi).2
    have eq := le_antisymm (e.le.trans (low j)) (sel i j hj).1
    rw [← e]
    exact (sel i j hj).2 eq

end Lifting

section LimitCertificate

open Filter
open scoped Topology

/-- Normalized discounted values have the form g + t * U. For the
upper bound take a convergent subsequence of the minimizing scenarios.
Only convergence of their finitely many payoffs is required. -/
structure DiscountData {S A Z : Type} (G : Instance S A Z) where
  g : S → ℝ
  h : S → ℝ
  t : ℕ → ℝ
  U : ℕ → S → ℝ
  q : ∀ i a, Response G i a
  row : S → A
  scenario : ℕ → S → Z
  limit : S → Z
  pos : ∀ k, 0 < t k
  zero : Tendsto t atTop (𝓝 0)
  bias : ∀ i, Tendsto (fun k => U k i) atTop (𝓝 (h i))
  converge : ∀ i, ∀ j ∈ G.successors i (row i),
    Tendsto (fun k => G.w i (row i) (scenario k i) j) atTop
      (𝓝 (G.w i (row i) (limit i) j))
  lower : ∀ i a k, g i + t k * U k i ≤ t k * (q i a).r +
    (1 - t k) * mix (G.successors i a) (q i a).p (fun j => g j + t k * U k j)
  upper : ∀ i, ∀ j ∈ G.successors i (row i), ∀ k,
    t k * G.w i (row i) (scenario k i) j +
      (1 - t k) * (g j + t k * U k j) ≤ g i + t k * U k i

def optimal_margin_stmt : Prop :=
  ∀ {S A Z : Type} [Fintype S] [Fintype A] [Nonempty S] (G : Instance S A Z)
    (D : DiscountData G),
    ∃ (l : ℝ) (x : S → ℝ) (U : Finset Z),
      (∀ i, l ≤ D.g i) ∧ (∃ s, l = D.g s) ∧ validOn G Set.univ x l ∧
      U.card ≤ Fintype.card S ∧ validOn G (↑U) x l ∧
      (∀ y m, validOn G (↑U) y m → m ≤ l) ∧ (∀ y m, validOn G Set.univ y m → m ≤ l)

theorem optimal_margin : optimal_margin_stmt := by
  intro S A Z _ _ _ G D
  obtain ⟨s, _, hs⟩ := exists_min_image univ D.g univ_nonempty
  have low (i : S) := hs i (mem_univ _)
  obtain ⟨L, _, lower⟩ := lower_vector G D.q D.g D.h (D.g s) low fun i a =>
    reply_expansion i (G.successors i a) (D.q i a).p D.g D.h (D.q i a).r D.t D.U
      D.pos D.zero D.bias (D.lower i a)
  have upper := upper_region G D.row D.limit D.g D.h s low fun i j hj =>
    scenario_expansion (D.g i) (D.g j) (D.h i) (D.h j) _ D.t
      (fun k => D.U k i) (fun k => D.U k j) _
      D.pos D.zero (D.bias i) (D.bias j) (D.converge i j hj) (D.upper i j hj)
  obtain ⟨U, card, smaller, opt, allOpt⟩ := sparse_certificate upper lower
  exact ⟨D.g s, _, U, low, ⟨s, rfl⟩, lower, card, smaller, opt, allOpt⟩

def helly_test_stmt : Prop :=
  ∀ {S A Z : Type} [Fintype S] [Fintype A] [Nonempty S] (G : Instance S A Z),
    DiscountData G → ∀ m,
    ((∃ x, validOn G Set.univ x m) ↔
      ∀ U : Finset Z, U.card ≤ Fintype.card S → ∃ y, validOn G (↑U) y m)

theorem helly_test : helly_test_stmt := by
  intro S A Z _ _ _ G D m
  constructor
  · rintro ⟨x, h⟩ U _
    exact ⟨x, fun i a z _ => h i a z (Set.mem_univ _)⟩
  · intro small
    obtain ⟨l, x, U, _, _, full, card, _, up, _⟩ := optimal_margin G D
    obtain ⟨y, hy⟩ := small U card
    have bound := up y m hy
    refine ⟨x, ?_⟩
    intro i a z hz
    obtain ⟨j, hj, h⟩ := full i a z hz
    exact ⟨j, hj, (add_le_add_right bound _).trans h⟩

end LimitCertificate

/-! Sharpness. Coordinates 0 to n-1 form a directed cycle. We
write its potential as a path of length n with equal endpoints. -/

section Sharp

def simplex (n : ℕ) (z : ℕ → ℝ) :=
  (∀ i < n, 0 ≤ z i) ∧ ∑ i ∈ range n, z i = 1

def cycleWeight (n : ℕ) (i : ℕ) (z : ℕ → ℝ) :=
  1 - (1 + 1 / (n : ℝ)) * z i

def cycleValid (n : ℕ) (S : Set (ℕ → ℝ)) (x : ℕ → ℝ) (r : ℝ) :=
  x n = x 0 ∧ ∀ i < n, ∀ z ∈ S,
    r + x i ≤ cycleWeight n i z + x (i+1)

def scenario_sum_stmt : Prop :=
  ∀ (n : ℕ) (S : Finset (ℕ → ℝ)), (∀ z ∈ S, simplex n z) →
    (∑ i ∈ range n, ∑ z ∈ S, z i) = (S.card : ℝ)

theorem scenario_sum : scenario_sum_stmt := by
  intro n S hs
  rw [sum_comm]
  calc
    _ = ∑ _z ∈ S, (1 : ℝ) := sum_congr rfl (fun z h => (hs z h).2)
    _ = _ := by simp

def path_mean_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ w : ℕ → ℝ,
    ∃ (x : ℕ → ℝ) (l : ℝ), x n = x 0 ∧
      l * n = ∑ i ∈ range n, w i ∧ ∀ i, l + x i = w i + x (i+1)

theorem path_mean : path_mean_stmt := by
  intro n hn w
  let l := (∑ i ∈ range n, w i) / (n : ℝ)
  have e : l * n = ∑ i ∈ range n, w i :=
    div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  let x := fun j => ∑ i ∈ range j, (l - w i)
  refine ⟨x, l, ?_, e, ?_⟩
  · simp only [x, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, range_zero, sum_empty,
      Nat.cast_zero, zero_mul]
    linarith
  · intro i
    simp only [x, sum_range_succ]
    ring

def few_scenarios_stmt : Prop :=
  ∀ n : ℕ, 1 < n → ∀ S : Finset (ℕ → ℝ),
    (∀ z ∈ S, simplex n z) → S.card < n →
    ∃ x, cycleValid n (↑S) x (1 / (n : ℝ)^2)

theorem few_scenarios : few_scenarios_stmt := by
  intro n hn S hS hcard
  have np : 0 < n := lt_trans Nat.zero_lt_one hn
  have hr : (0 : ℝ) < n := by exact_mod_cast np
  have cp : 0 < 1 + 1 / (n : ℝ) := by positivity
  let w := fun i => 1 - (1 + 1 / (n : ℝ)) * ∑ z ∈ S, z i
  obtain ⟨x, l, e, scale, step⟩ := path_mean n np w
  have lower : 1 / (n : ℝ)^2 ≤ l := by
    apply le_of_mul_le_mul_right _ hr
    rw [scale]
    simp only [w, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      ← mul_sum, scenario_sum n S hS]
    have lc : (S.card : ℝ) ≤ n - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast hcard
    calc
      _ = (n : ℝ) - (1 + 1 / n) * (n - 1) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left lc cp.le) _
  refine ⟨x, e, ?_⟩
  intro i hi z hz
  have major : z i ≤ ∑ y ∈ S, y i :=
    single_le_sum (f := fun y : ℕ → ℝ => y i) (fun y hy => (hS y hy).1 i hi) hz
  have le : w i ≤ cycleWeight n i z :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left major cp.le) 1
  exact ((add_le_add_right lower (x i)).trans_eq (step i)).trans
    (add_le_add_right le _)

def basisScenario (i : ℕ) (j : ℕ) : ℝ := if j = i then 1 else 0

def simplex_basis_stmt : Prop :=
  ∀ n i : ℕ, i < n → simplex n (basisScenario i)

theorem simplex_basis : simplex_basis_stmt := by
  intro n i hi
  constructor
  · intro j _
    unfold basisScenario
    split <;> norm_num
  · simp [basisScenario, hi]

def full_scenarios_stmt : Prop :=
  ∀ n : ℕ, 1 < n →
    cycleValid n {z | simplex n z} (fun _ => 0) (-(1 / (n : ℝ))) ∧
    ∀ x l, cycleValid n {z | simplex n z} x l → l ≤ -(1 / (n : ℝ))

theorem full_scenarios : full_scenarios_stmt := by
  intro n hn
  have np : 0 < n := lt_trans Nat.zero_lt_one hn
  have hr : (0 : ℝ) < n := by exact_mod_cast np
  constructor
  · refine ⟨rfl, ?_⟩
    intro i hi z hz
    have h1 : simplex n z := hz
    have up : z i ≤ 1 := (single_le_sum (f := z)
      (fun j hj => h1.1 j (mem_range.mp hj)) (mem_range.mpr hi)).trans h1.2.le
    unfold cycleWeight
    linarith [mul_le_mul_of_nonneg_left up (show 0 ≤ 1 + 1 / (n : ℝ) by positivity)]
  · rintro x l ⟨e, b⟩
    have h (i : ℕ) (hi : i ∈ range n) : l + 1 / (n : ℝ) ≤ x (i+1) - x i := by
      have hh := b i (mem_range.mp hi) (basisScenario i)
        (simplex_basis n i (mem_range.mp hi))
      simp only [cycleWeight, basisScenario, if_true, mul_one] at hh
      linarith
    have hh := sum_le_sum h
    rw [sum_range_sub x, e, sub_self, sum_const, card_range, nsmul_eq_mul] at hh
    have hnz := nonpos_of_mul_nonpos_right hh hr
    linarith

end Sharp

section Interval

def mean_le_max_stmt : Prop :=
  ∀ a b p : ℝ, 0 ≤ p → p ≤ 1 → (1-p)*a + p*b ≤ max a b

theorem mean_le_max : mean_le_max_stmt := by
  intro a b p hp hu
  have x := mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr hu)
  have y := mul_le_mul_of_nonneg_left (le_max_right a b) hp
  linarith

def binary_chance_stmt : Prop :=
  ∀ p u v y H : ℝ, 0 ≤ p → p ≤ 1 → |u| ≤ H → |v| ≤ H →
    ((∀ s ∈ Set.Icc (-2*H) (2*H), y ≤ max (u+p*s) (v-(1-p)*s)) ↔
      y ≤ (1-p)*u + p*v)

theorem binary_chance : binary_chance_stmt := by
  intro p u v y H hp hu eu ev
  obtain ⟨u1, u2⟩ := abs_le.mp eu
  obtain ⟨v1, v2⟩ := abs_le.mp ev
  constructor
  · intro h
    have k := h (v-u) ⟨by linarith, by linarith⟩
    rw [show u+p*(v-u) = (1-p)*u+p*v by ring,
        show v-(1-p)*(v-u) = (1-p)*u+p*v by ring, max_self] at k
    exact k
  · intro h s _
    refine h.trans ?_
    calc
      _ = (1-p)*(u+p*s)+p*(v-(1-p)*s) := by ring
      _ ≤ _ := mean_le_max _ _ _ hp hu

def clipping_matters_stmt : Prop :=
  (∀ s ∈ Set.Icc (-2 : ℝ) 2, 8 ≤ max ((1/2 : ℝ)*s) (9-(1/2 : ℝ)*s)) ∧
    (9/2 : ℝ) < 8

theorem clipping_matters : clipping_matters_stmt := by
  refine ⟨fun s h => le_max_of_le_right ?_, by norm_num⟩
  linarith [h.2]

def pair_cross_stmt : Prop :=
  ∀ u a v b y : ℝ, a < 0 → 0 < b → (y-v)/b ≤ (y-u)/a →
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (1-p)*a+p*b = 0 ∧
      ∀ s : ℝ, y ≤ (1-p)*(u+a*s) + p*(v+b*s)

theorem pair_cross : pair_cross_stmt := by
  intro u a v b y ha hb le
  have pos : 0 < b-a := by linarith
  have order : (y-v)*a ≥ (y-u)*b := by
    have t := (le_div_iff_of_neg ha).mp le
    field_simp at t
    linarith
  refine ⟨-a/(b-a), div_nonneg (neg_nonneg.mpr ha.le) pos.le,
    (div_le_iff₀ pos).mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · intro s
    field_simp
    linarith

def one_or_two_stmt : Prop :=
  ∀ {J : Type} [Fintype J] (b d : J → ℝ) (l u y : ℝ), l ≤ u →
    ((∀ s ∈ Set.Icc l u, ∃ j, y ≤ b j + d j*s) ↔
     (∃ j, y ≤ b j + d j*l ∧ y ≤ b j + d j*u) ∨
      ∃ i j, d i < 0 ∧ 0 < d j ∧ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
        (1-p)*d i+p*d j = 0 ∧
        ∀ s : ℝ, y ≤ (1-p)*(b i+d i*s) + p*(b j+d j*s))

theorem one_or_two : one_or_two_stmt := by
  intro J _ b d l u y lu
  constructor
  · intro cover
    by_cases single : ∃ j, y ≤ b j + d j*l ∧ y ≤ b j + d j*u
    · exact Or.inl single
    right
    obtain ⟨i, hi⟩ := cover l ⟨le_rfl, lu⟩
    obtain ⟨j, hj⟩ := cover u ⟨lu, le_rfl⟩
    have lo : d i < 0 := by
      by_contra! h
      exact single ⟨i, hi, hi.trans (add_le_add_left (mul_le_mul_of_nonneg_left lu h) _)⟩
    have up : 0 < d j := by
      by_contra! h
      exact single ⟨j, hj.trans (add_le_add_left (mul_le_mul_of_nonpos_left lu h) _), hj⟩
    let cut k := (y - b k) / d k
    obtain ⟨m, hm, hm'⟩ := exists_max_image (univ.filter (fun k => d k < 0))
      cut ⟨i, mem_filter.mpr ⟨mem_univ _, lo⟩⟩
    obtain ⟨n, hn, hn'⟩ := exists_min_image (univ.filter (fun k => 0 < d k))
      cut ⟨j, mem_filter.mpr ⟨mem_univ _, up⟩⟩
    have xl : l ≤ cut m := by
      apply le_trans _ (hm' i (mem_filter.mpr ⟨mem_univ _, lo⟩))
      exact (le_div_iff_of_neg lo).mpr (by linarith)
    have xu : cut n ≤ u := by
      apply le_trans (hn' j (mem_filter.mpr ⟨mem_univ _, up⟩))
      exact (div_le_iff₀ up).mpr (by linarith)
    have neg := (mem_filter.mp hm).2
    have pos := (mem_filter.mp hn).2
    refine ⟨m, n, neg, pos, pair_cross _ _ _ _ _ neg pos ?_⟩
    change cut n ≤ cut m
    by_contra! gap
    let s := (cut n + cut m)/2
    have ml : cut m < s := by unfold s; linarith
    have nu : s < cut n := by unfold s; linarith
    obtain ⟨k, hk⟩ := cover s ⟨xl.trans ml.le, nu.le.trans xu⟩
    rcases lt_trichotomy (d k) 0 with h | h | h
    · have e : s ≤ cut k := (le_div_iff_of_neg h).mpr (by linarith)
      exact ml.not_ge (e.trans (hm' k (mem_filter.mpr ⟨mem_univ _, h⟩)))
    · rw [h, zero_mul, add_zero] at hk
      exact single ⟨k, by simpa only [h, zero_mul, add_zero] using hk,
        by simpa only [h, zero_mul, add_zero] using hk⟩
    · have e : cut k ≤ s := (div_le_iff₀ h).mpr (by linarith)
      exact nu.not_ge ((hn' k (mem_filter.mpr ⟨mem_univ _, h⟩)).trans e)
  · rintro (⟨i, hl, hu⟩ | ⟨i, j, _, _, p, hp, hp', _, mix⟩) s hs
    · refine ⟨i, ?_⟩
      rcases le_total (d i) 0 with h | h
      · exact hu.trans (add_le_add_left (mul_le_mul_of_nonpos_left hs.2 h) _)
      · exact hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left hs.1 h) _)
    · rcases le_max_iff.mp ((mix s).trans (mean_le_max _ _ _ hp hp')) with hi | hj
      · exact ⟨i, hi⟩
      · exact ⟨j, hj⟩

end Interval

section Trees

inductive Tree
  | leaf (v : ℝ)
  | fork (p : ℝ) (u v : Tree)

def bounded (H : ℝ) : Tree → Prop
  | .leaf v => |v| ≤ H
  | .fork p u v => 0 ≤ p ∧ p ≤ 1 ∧ bounded H u ∧ bounded H v

def expectation : Tree → ℝ
  | .leaf v => v
  | .fork p u v => (1-p) * expectation u + p * expectation v

def encoded (H : ℝ) : Tree → ℝ → Prop
  | .leaf v, y => y ≤ v
  | .fork p left right, y =>
    ∃ u v, |u| ≤ H ∧ |v| ≤ H ∧ encoded H left u ∧ encoded H right v ∧
      ∀ s ∈ Set.Icc (-2*H) (2*H), y ≤ max (u+p*s) (v-(1-p)*s)

def tree_bounds_stmt : Prop :=
  ∀ H : ℝ, ∀ T : Tree, bounded H T → |expectation T| ≤ H

theorem tree_bounds : tree_bounds_stmt := by
  intro H T
  induction T with
  | leaf x => exact id
  | fork p u v left right =>
    rintro ⟨hp, hu, hx, hy⟩
    have lx := abs_le.mp (left hx)
    have ry := abs_le.mp (right hy)
    rw [expectation, abs_le]
    have hp' := sub_nonneg.mpr hu
    constructor
    · linarith [mul_le_mul_of_nonneg_left lx.1 hp', mul_le_mul_of_nonneg_left ry.1 hp]
    · linarith [mul_le_mul_of_nonneg_left lx.2 hp', mul_le_mul_of_nonneg_left ry.2 hp]

def encode_tree_stmt : Prop :=
  ∀ H : ℝ, ∀ T : Tree, bounded H T → ∀ y, encoded H T y ↔ y ≤ expectation T

theorem encode_tree : encode_tree_stmt := by
  intro H T
  induction T with
  | leaf x => intro _ y; rfl
  | fork p left right ih jh =>
    rintro ⟨hp, hu, hl, hr⟩ y
    rw [encoded, expectation]
    constructor
    · rintro ⟨u, v, uH, vH, h, k, z⟩
      exact ((binary_chance p u v y H hp hu uH vH).mp z).trans
        (add_le_add (mul_le_mul_of_nonneg_left ((ih hl u).mp h) (sub_nonneg.mpr hu))
          (mul_le_mul_of_nonneg_left ((jh hr v).mp k) hp))
    · intro e
      have uH := tree_bounds H left hl
      have vH := tree_bounds H right hr
      exact ⟨expectation left, expectation right, uH, vH, (ih hl _).mpr le_rfl,
        (jh hr _).mpr le_rfl, (binary_chance p _ _ y H hp hu uH vH).mpr e⟩

def game_threshold_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (T : (S → ℝ) → S → ℝ) (v : S → ℝ) (β : ℝ),
    β < 1 → T v = v →
    (∀ x y d, 0 ≤ d → (∀ i, x i ≤ y i + d) → ∀ i, T x i ≤ T y i + β*d) →
    ∀ s τ, (τ ≤ v s ↔ ∃ x : S → ℝ, τ ≤ x s ∧ ∀ i, x i ≤ T x i)

theorem game_threshold : game_threshold_stmt := by
  intro S _ T v β lt fixed shift s τ
  constructor
  · exact fun e => ⟨v, e, fun i => (congrFun fixed i).ge⟩
  · rintro ⟨x, test, sub⟩
    apply test.trans
    by_contra! bad
    obtain ⟨j, _, h⟩ := exists_max_image univ
      (fun i => x i - v i) ⟨s, mem_univ _⟩
    have pos : 0 < x j - v j := (sub_pos.mpr bad).trans_le (h s (mem_univ _))
    have bound := shift x v (x j - v j) pos.le
      (fun i => by linarith [h i (mem_univ _)]) j
    rw [fixed] at bound
    linarith [sub j, mul_lt_of_lt_one_left pos lt]

def compare_starts_stmt : Prop :=
  ∀ γ a b : ℝ, 0 < γ → (0 ≤ γ * ((1/2) * a + (1/2) * (-b)) ↔ b ≤ a)

theorem compare_starts : compare_starts_stmt := by
  intro γ a b h
  rw [mul_nonneg_iff_of_pos_left h]
  constructor <;> intro e <;> linarith

end Trees

/-! A uniform sign test after factoring out all initial zero coefficients. -/

section Signs

def remainder (p : List ℝ) (t : ℝ) : ℝ :=
  p.foldr (fun c z => c + t * z) 0

def tail_bound_stmt : Prop :=
  ∀ (p : List ℝ) (M t : ℝ), 0 ≤ M → 0 ≤ t → t ≤ 1/2 →
    (∀ c ∈ p, |c| ≤ M) → |remainder p t| ≤ 2*M

theorem tail_bound : tail_bound_stmt := by
  intro p M t hM ht up
  induction p with
  | nil => intro _; simpa [remainder] using hM
  | cons c p ih =>
    intro b
    have e := ih (fun a ha => b a (List.mem_cons_of_mem _ ha))
    change |c + t * remainder p t| ≤ _
    calc
      _ ≤ |c| + |t * remainder p t| := abs_add_le _ _
      _ = |c| + t * |remainder p t| := by rw [abs_mul, abs_of_nonneg ht]
      _ ≤ M + 1/2 * (2*M) :=
        add_le_add (b c List.mem_cons_self) (mul_le_mul up e (abs_nonneg _) (by norm_num))
      _ = _ := by ring

def first_sign_stmt : Prop :=
  ∀ (p : List ℝ) (a t M : ℝ) (k : ℕ), 0 < t → t ≤ 1/2 → 0 ≤ M →
    2*t*M < 1 → 1 ≤ |a| → (∀ c ∈ p, |c| ≤ M) →
    (0 < t^k * remainder (a :: p) t ↔ 0 < a) ∧
    (t^k * remainder (a :: p) t < 0 ↔ a < 0)

theorem first_sign : first_sign_stmt := by
  intro p a t M k ht up hM small ha b
  have h : |t * remainder p t| < 1 := by
    rw [abs_mul, abs_of_pos ht]
    have h1 := mul_le_mul_of_nonneg_left (tail_bound p M t hM ht.le up b) ht.le
    linarith
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  change (0 < t^k * (a + t * remainder p t) ↔ 0 < a) ∧
    (t^k * (a + t * remainder p t) < 0 ↔ a < 0)
  have neg_iff (x : ℝ) : t^k * x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using
      (mul_lt_mul_iff_right₀ (pow_pos ht k) : t^k * x < t^k * 0 ↔ x < 0)
  rw [mul_pos_iff_of_pos_left (pow_pos ht k), neg_iff]
  rcases le_total 0 a with pos | neg
  · rw [abs_of_nonneg pos] at ha
    constructor <;> constructor <;> intro _ <;> linarith
  · rw [abs_of_nonpos neg] at ha
    constructor <;> constructor <;> intro _ <;> linarith

def two_plies_stmt : Prop :=
  ∀ (η M : ℝ), 0 < η → η < 1/4 → 0 ≤ M → 4*η*M < 1 →
    let t := 1 - (1-η)^2
    0 < t ∧ t ≤ 1/2 ∧ 2*t*M < 1

theorem two_plies : two_plies_stmt := by
  intro η M hp up m small
  dsimp
  have e : 1 - (1-η)^2 ≤ 2*η := by nlinarith [sq_nonneg η]
  refine ⟨?_, by linarith, ?_⟩
  · nlinarith
  · linarith [mul_le_mul_of_nonneg_right e m]

end Signs

end

end RobustTropical

-- Public statement comparisons and dependency reports.
example : RobustTropical.walk_bound_stmt := RobustTropical.walk_bound
#print axioms RobustTropical.walk_bound
example : RobustTropical.no_negative_cycle_stmt := RobustTropical.no_negative_cycle
#print axioms RobustTropical.no_negative_cycle
example : RobustTropical.enlarge_walk_stmt := RobustTropical.enlarge_walk
#print axioms RobustTropical.enlarge_walk
example : RobustTropical.last_visit_stmt := RobustTropical.last_visit
#print axioms RobustTropical.last_visit
example : RobustTropical.finite_floor_stmt := RobustTropical.finite_floor
#print axioms RobustTropical.finite_floor
example : RobustTropical.floor_finite_stmt := RobustTropical.floor_finite
#print axioms RobustTropical.floor_finite
example : RobustTropical.walk_potential_stmt := RobustTropical.walk_potential
#print axioms RobustTropical.walk_potential
example : RobustTropical.difference_constraints_stmt := RobustTropical.difference_constraints
#print axioms RobustTropical.difference_constraints
example : RobustTropical.tropical_equivalence_stmt := RobustTropical.tropical_equivalence
#print axioms RobustTropical.tropical_equivalence
example : RobustTropical.threshold_walk_stmt := RobustTropical.threshold_walk
#print axioms RobustTropical.threshold_walk
example : RobustTropical.obstruction_stmt := RobustTropical.obstruction
#print axioms RobustTropical.obstruction
example : RobustTropical.sparse_certificate_stmt := RobustTropical.sparse_certificate
#print axioms RobustTropical.sparse_certificate
example : RobustTropical.dual_weak_stmt := RobustTropical.dual_weak
#print axioms RobustTropical.dual_weak
example : RobustTropical.weighted_reply_stmt := RobustTropical.weighted_reply
#print axioms RobustTropical.weighted_reply
example : RobustTropical.first_two_stmt := RobustTropical.first_two
#print axioms RobustTropical.first_two
example : RobustTropical.mix_limit_stmt := RobustTropical.mix_limit
#print axioms RobustTropical.mix_limit
example : RobustTropical.discounted_coeff_stmt := RobustTropical.discounted_coeff
#print axioms RobustTropical.discounted_coeff
example : RobustTropical.reply_expansion_stmt := RobustTropical.reply_expansion
#print axioms RobustTropical.reply_expansion
example : RobustTropical.scenario_expansion_stmt := RobustTropical.scenario_expansion
#print axioms RobustTropical.scenario_expansion
example : RobustTropical.shift_lemma_stmt := RobustTropical.shift_lemma
#print axioms RobustTropical.shift_lemma
example : RobustTropical.uniform_lift_stmt := RobustTropical.uniform_lift
#print axioms RobustTropical.uniform_lift
example : RobustTropical.mix_shift_stmt := RobustTropical.mix_shift
#print axioms RobustTropical.mix_shift
example : RobustTropical.lower_vector_stmt := RobustTropical.lower_vector
#print axioms RobustTropical.lower_vector
example : RobustTropical.upper_region_stmt := RobustTropical.upper_region
#print axioms RobustTropical.upper_region
example : RobustTropical.optimal_margin_stmt := RobustTropical.optimal_margin
#print axioms RobustTropical.optimal_margin
example : RobustTropical.helly_test_stmt := RobustTropical.helly_test
#print axioms RobustTropical.helly_test
example : RobustTropical.scenario_sum_stmt := RobustTropical.scenario_sum
#print axioms RobustTropical.scenario_sum
example : RobustTropical.path_mean_stmt := RobustTropical.path_mean
#print axioms RobustTropical.path_mean
example : RobustTropical.few_scenarios_stmt := RobustTropical.few_scenarios
#print axioms RobustTropical.few_scenarios
example : RobustTropical.simplex_basis_stmt := RobustTropical.simplex_basis
#print axioms RobustTropical.simplex_basis
example : RobustTropical.full_scenarios_stmt := RobustTropical.full_scenarios
#print axioms RobustTropical.full_scenarios
example : RobustTropical.mean_le_max_stmt := RobustTropical.mean_le_max
#print axioms RobustTropical.mean_le_max
example : RobustTropical.binary_chance_stmt := RobustTropical.binary_chance
#print axioms RobustTropical.binary_chance
example : RobustTropical.clipping_matters_stmt := RobustTropical.clipping_matters
#print axioms RobustTropical.clipping_matters
example : RobustTropical.pair_cross_stmt := RobustTropical.pair_cross
#print axioms RobustTropical.pair_cross
example : RobustTropical.one_or_two_stmt := RobustTropical.one_or_two
#print axioms RobustTropical.one_or_two
example : RobustTropical.tree_bounds_stmt := RobustTropical.tree_bounds
#print axioms RobustTropical.tree_bounds
example : RobustTropical.encode_tree_stmt := RobustTropical.encode_tree
#print axioms RobustTropical.encode_tree
example : RobustTropical.game_threshold_stmt := RobustTropical.game_threshold
#print axioms RobustTropical.game_threshold
example : RobustTropical.compare_starts_stmt := RobustTropical.compare_starts
#print axioms RobustTropical.compare_starts
example : RobustTropical.tail_bound_stmt := RobustTropical.tail_bound
#print axioms RobustTropical.tail_bound
example : RobustTropical.first_sign_stmt := RobustTropical.first_sign
#print axioms RobustTropical.first_sign
example : RobustTropical.two_plies_stmt := RobustTropical.two_plies
#print axioms RobustTropical.two_plies

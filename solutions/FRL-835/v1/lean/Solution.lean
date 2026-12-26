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
# Private decision rules for stochastic experts

Finite laws, pointwise output probabilities and explicit likelihood orders.
Costs are real valued. Sections use separate types for inputs, actions and
hidden assignments. Averages are finite sums unless specified otherwise.
-/

open Finset Filter Topology

namespace PrivateExperts

noncomputable section

def law {I : Type} [Fintype I] (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def risk {I : Type} [Fintype I] (w g : I → ℝ) : ℝ := ∑ i, w i * g i

def Z {I : Type} [Fintype I] (s : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, Real.exp (-(t * s i))

def choice {I : Type} [Fintype I] (s : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  Real.exp (-(t * s i)) / Z s t

def partition_pos_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s : I → ℝ) (t : ℝ), 0 < Z s t

theorem partition_pos : partition_pos_stmt := by
  intro I _ _ s t
  exact sum_pos (fun i _ => Real.exp_pos _) univ_nonempty

def choice_law_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s : I → ℝ) (t : ℝ),
    law (choice s t) ∧ ∀ i, 0 < choice s t i

theorem choice_law : choice_law_stmt := by
  intro I _ _ s t
  have hz := partition_pos s t
  have hp (i : I) : 0 < choice s t i := div_pos (Real.exp_pos _) hz
  refine ⟨⟨fun i => (hp i).le, ?_⟩, hp⟩
  simp only [choice, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hz.ne'

def tilted_ratio_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (s : I → ℝ) (t : ℝ) (i j : I),
    choice s t i = Real.exp (t * (s j - s i)) * choice s t j

theorem tilted_ratio : tilted_ratio_stmt := by
  intro I _ s t i j
  unfold choice
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

def choice_private_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s r : I → ℝ) (e : ℝ), 0 ≤ e →
    (∀ i, |s i - r i| ≤ 1) →
    ∀ i, choice s (e/2) i ≤ Real.exp e * choice r (e/2) i

theorem choice_private : choice_private_stmt := by
  intro I _ _ s r e he h i
  have h1 : Real.exp (-(e/2 * s i)) ≤ Real.exp (e/2) * Real.exp (-(e/2 * r i)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg he (sub_nonneg.mpr (abs_le.mp (h i)).1)]
  have h2 : Z r (e/2) ≤ Real.exp (e/2) * Z s (e/2) := by
    unfold Z
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg he (sub_nonneg.mpr (abs_le.mp (h j)).2)]
  unfold choice
  rw [← mul_div_assoc, div_le_div_iff₀ (partition_pos _ _) (partition_pos _ _)]
  have h3 := mul_le_mul h1 h2 (partition_pos _ _).le
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hee : Real.exp e = Real.exp (e/2) * Real.exp (e/2) := by
    rw [← Real.exp_add, show e / 2 + e / 2 = e by ring]
  rw [hee]
  exact h3.trans_eq (by ring)

def single_block_stmt : Prop :=
  ∀ {B I : Type} [Fintype B], ∀ (a b : B → I → ℝ) (r : B) (e : ℝ),
    (∀ q i, 0 ≤ a q i) → (∀ q, q ≠ r → ∀ i, a q i = b q i) →
    (∀ i, a r i ≤ Real.exp e * b r i) →
    ∀ out : B → I, (∏ q, a q (out q)) ≤ Real.exp e * ∏ q, b q (out q)

theorem single_block : single_block_stmt := by
  classical
  intro B I _ a b r e hpos h hpriv out
  have ho : (∏ q ∈ univ.erase r, a q (out q)) = ∏ q ∈ univ.erase r, b q (out q) :=
    prod_congr rfl fun q hq => h q (mem_erase.mp hq).1 _
  rw [← mul_prod_erase univ (fun q => a q (out q)) (mem_univ r),
    ← mul_prod_erase univ (fun q => b q (out q)) (mem_univ r), ← ho, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpriv _) (prod_nonneg fun q _ => hpos q _)

def private_mixture_stmt : Prop :=
  ∀ {A : Type} [Fintype A], ∀ (w x y : A → ℝ) (e : ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, x i ≤ Real.exp e * y i) →
    risk w x ≤ Real.exp e * risk w y

theorem private_mixture : private_mixture_stmt := by
  intro A _ w x y e hw h
  unfold risk
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

/-! Exchange of two labels and the finite Bayes inequality. -/

def bern (u : ℝ) (n k : ℕ) : ℝ := u^k * (1-u)^(n-k)

def likelihood_order_stmt : Prop :=
  ∀ (u v : ℝ) (n a b : ℕ), 0 ≤ u → u ≤ v → v ≤ 1 → a ≤ b → b ≤ n →
    bern v n a * bern u n b ≤ bern u n a * bern v n b

theorem likelihood_order : likelihood_order_stmt := by
  intro u v n a b hu huv hv hab hbn
  have hv' := hu.trans huv
  have hu' : 0 ≤ 1-u := by linarith
  have hv1 : 0 ≤ 1-v := by linarith
  have h : (u*(1-v))^(b-a) ≤ (v*(1-u))^(b-a) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  let c := (v^a * u^a) * ((1-v)^(n-b) * (1-u)^(n-b))
  have hc : 0 ≤ c := by unfold c; positivity
  have h1 (x : ℝ) : x^b = x^a * x^(b-a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  have h2 (x : ℝ) : x^(n-a) = x^(n-b) * x^(b-a) := by
    rw [← pow_add, show n-b+(b-a) = n-a by omega]
  have h3 := mul_le_mul_of_nonneg_left h hc
  unfold c at h3
  rw [mul_pow, mul_pow] at h3
  unfold bern
  rw [h1 u, h1 v, h2 (1-u), h2 (1-v)]
  convert h3 using 1 <;> ring

def pair_posterior_stmt : Prop :=
  ∀ {A : Type} [Fintype A], ∀ (swap : A ≃ A) (L x y : A → ℝ),
    (∀ a, x (swap a) = y a) → (∀ a, y (swap a) = x a) →
    (∀ a, x a ≤ y a → L (swap a) ≤ L a) →
    (∀ a, swap (swap a) = a) → risk L x ≤ risk L y

theorem pair_posterior : pair_posterior_stmt := by
  intro A _ swap L x y hx hy hl hs
  let f := fun a => L a * (y a - x a)
  have h (a : A) : 0 ≤ f a + f (swap a) := by
    unfold f
    rw [hx, hy]
    rcases le_total (x a) (y a) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hl a h)) (sub_nonneg.mpr h)]
    · have h2 := hl (swap a) (by rw [hx, hy]; exact h)
      rw [hs] at h2
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h)]
  have hc := sum_nonneg (s := univ) (fun a _ => h a)
  rw [sum_add_distrib, Equiv.sum_comp] at hc
  have hf : (∑ a, f a) = risk L y - risk L x := by
    simp only [f, mul_sub, sum_sub_distrib, risk]
  rw [hf] at hc
  linarith

def cross_order_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (w v g : I → ℝ),
    (∀ i j, 0 ≤ (w i * v j - v i * w j) * (g j - g i)) →
    risk w g * (∑ i, v i) ≤ risk v g * (∑ i, w i)

theorem cross_order : cross_order_stmt := by
  intro I _ w v g h
  have h1 (i j : I) :
      w i * g i * v j + v i * (w j * g j) ≤ v i * g i * w j + w i * (v j * g j) := by
    linarith only [h i j]
  have hs := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h1 i j))
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum] at hs
  unfold risk
  linarith only [hs]

def swap_bayes_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s v g : I → ℝ) (e : ℝ), law v →
    (∀ i j, s i ≤ s j → g i ≤ g j) →
    (∀ i j, s i ≤ s j → v i ≤ Real.exp (e * (s j - s i)) * v j) →
    risk (choice s e) g ≤ risk v g

theorem swap_bayes : swap_bayes_stmt := by
  intro I _ _ s v g e hv hg h
  let w := choice s e
  have hw : law w := (choice_law s e).1
  have h1 (i j : I) (hs : s i ≤ s j) : 0 ≤ w i * v j - v i * w j := by
    have ha := mul_le_mul_of_nonneg_right (h i j hs) (hw.1 j)
    have hb : w i = Real.exp (e * (s j - s i)) * w j := tilted_ratio s e i j
    rw [hb]
    linarith only [ha]
  have h2 (i j : I) : 0 ≤ (w i * v j - v i * w j) * (g j - g i) := by
    rcases le_total (s i) (s j) with hs | hs
    · exact mul_nonneg (h1 i j hs) (sub_nonneg.mpr (hg i j hs))
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [h1 j i hs])
        (sub_nonpos.mpr (hg j i hs))
  have hm := cross_order w v g h2
  rwa [hw.2, hv.2, mul_one, mul_one] at hm

/-! A row coupling with exactly the count difference as its edit budget. -/

def RowPrivate {R V : Type} (e : ℝ) (f : (R → V) → ℝ) : Prop :=
  ∀ (x y : R → V) (r : R), (∀ q, q ≠ r → x q = y q) → f x ≤ Real.exp e * f y

def group_bound_stmt : Prop :=
  ∀ {R V : Type}, ∀ (e : ℝ) (f : (R → V) → ℝ), RowPrivate e f →
    ∀ (s : Finset R) (x y : R → V), (∀ q, q ∉ s → x q = y q) →
      f x ≤ Real.exp (e * s.card) * f y

theorem group_bound : group_bound_stmt := by
  classical
  intro R V e f hf s
  induction s using Finset.induction_on with
  | empty =>
    intro x y h
    have hxy : x = y := funext (fun q => h q (notMem_empty q))
    simp [hxy]
  | @insert r s hr ih =>
    intro x y h
    let z := fun q => if q = r then y q else x q
    have h1 := hf x z r (by intro q hq; simp [z, hq])
    have h2 : f z ≤ Real.exp (e * s.card) * f y := by
      apply ih
      intro q hq
      by_cases hqr : q = r
      · simp [z, hqr]
      · simpa [z, hqr] using h q (by simp [hqr, hq])
    rw [card_insert_of_notMem hr, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_comm, Real.exp_add, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

def exchange_rows_stmt : Prop :=
  ∀ {R : Type}, ∀ (X Y : Finset R), Disjoint X Y → X.card = Y.card →
    ∃ p : Equiv.Perm R, (∀ q ∈ X, p q ∈ Y) ∧ (∀ q ∈ Y, p q ∈ X) ∧
      ∀ q, q ∉ X → q ∉ Y → p q = q

theorem exchange_rows : exchange_rows_stmt := by
  classical
  intro R X Y h e
  let v := Finset.equivOfCardEq e
  let f := fun q : R =>
    if hx : q ∈ X then (v ⟨q, hx⟩).val
    else if hy : q ∈ Y then (v.symm ⟨q, hy⟩).val else q
  have fx (q : X) : f q.val = (v q).val := by simp [f, q.property]
  have fy (q : Y) : f q.val = (v.symm q).val := by
    simp [f, q.property, disjoint_left.mp h.symm q.property]
  have fi : Function.Involutive f := by
    intro q
    by_cases hx : q ∈ X
    · rw [fx ⟨q, hx⟩, fy, Equiv.symm_apply_apply]
    by_cases hy : q ∈ Y
    · rw [fy ⟨q, hy⟩, fx, Equiv.apply_symm_apply]
    simp [f, hx, hy]
  refine ⟨Function.Involutive.toPerm f fi, ?_, ?_, ?_⟩
  · intro q hq
    change f q ∈ Y
    rw [fx ⟨q, hq⟩]
    exact (v ⟨q, hq⟩).property
  · intro q hq
    change f q ∈ X
    rw [fy ⟨q, hq⟩]
    exact (v.symm ⟨q, hq⟩).property
  · intro q hx hy
    change f q = q
    simp [f, hx, hy]

def cols {R : Type} (A B : Finset R) (q : R) : Prop × Prop := (q ∈ A, q ∈ B)

def pair_transport_stmt : Prop :=
  ∀ {R : Type}, ∀ (A B : Finset R), A.card ≤ B.card →
    ∃ (p : Equiv.Perm R) (edits : Finset R), edits.card = B.card - A.card ∧
      ∀ q, q ∉ edits → cols A B q = cols B A (p q)

theorem pair_transport : pair_transport_stmt := by
  classical
  intro R A B h
  let X := A \ B
  let Y := B \ A
  have hx : X.card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
  have hy : Y.card + (A ∩ B).card = B.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter B A
  obtain ⟨D, hd, hD⟩ := exists_subset_card_eq (show X.card ≤ Y.card by omega)
  have hn : Disjoint X D := by
    apply disjoint_left.mpr
    intro q hq hq'
    exact (mem_sdiff.mp hq).2 (mem_sdiff.mp (hd hq')).1
  obtain ⟨p, hp, hq, hf⟩ := exchange_rows X D hn hD.symm
  refine ⟨p, Y \ D, ?_, ?_⟩
  · rw [card_sdiff_of_subset hd]
    omega
  intro q hne
  by_cases h1 : q ∈ X
  · obtain ⟨a,b⟩ := mem_sdiff.mp h1
    obtain ⟨c,d⟩ := mem_sdiff.mp (hd (hp q h1))
    simp [cols, a,b,c,d]
  by_cases h2 : q ∈ D
  · obtain ⟨a,b⟩ := mem_sdiff.mp (hd h2)
    obtain ⟨c,d⟩ := mem_sdiff.mp (hq q h2)
    simp [cols, a,b,c,d]
  have h3 : q ∉ Y := fun hY => hne (mem_sdiff.mpr ⟨hY, h2⟩)
  rw [hf q h1 h2]
  have he : q ∈ A ↔ q ∈ B :=
    ⟨fun ha => by_contra fun hb => h1 (mem_sdiff.mpr ⟨ha,hb⟩),
     fun hb => by_contra fun ha => h3 (mem_sdiff.mpr ⟨hb,ha⟩)⟩
  simp [cols, he]

def orbit {R : Type} [Fintype R] [DecidableEq R]
    (A B : Finset R) (f : (R → Prop × Prop) → ℝ) : ℝ :=
  ∑ q : Equiv.Perm R, f (fun x => cols A B (q x))

def orbit_private_stmt : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R], ∀ (A B : Finset R) (e : ℝ)
      (f : (R → Prop × Prop) → ℝ), RowPrivate e f → A.card ≤ B.card →
    orbit A B f ≤ Real.exp (e * ((B.card : ℝ) - A.card)) * orbit B A f

theorem orbit_private : orbit_private_stmt := by
  intro R _ _ A B e f hf hab
  obtain ⟨p, s, hs, he⟩ := pair_transport A B hab
  let term (q : Equiv.Perm R) := f (fun x => cols B A (q x))
  have hr : orbit B A f = ∑ q : Equiv.Perm R, term (p * q) :=
    (Equiv.sum_comp (Equiv.mulLeft p) term).symm
  rw [hr, mul_sum]
  apply sum_le_sum
  intro q _
  let u := s.map q.symm.toEmbedding
  have h : ∀ x, x ∉ u → cols A B (q x) = cols B A ((p*q) x) := by
    intro x hx
    exact he (q x) (by simpa [u, mem_map_equiv] using hx)
  have hx := group_bound e f hf u (fun x => cols A B (q x))
    (fun x => cols B A ((p*q) x)) h
  have hc : u.card = B.card - A.card := by rw [show u = _ from rfl, card_map, hs]
  rw [hc, Nat.cast_sub hab] at hx
  exact hx

def colder_better_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s g : I → ℝ) (t r : ℝ), t ≤ r →
    (∀ i j, s i ≤ s j → g i ≤ g j) →
    risk (choice s r) g ≤ risk (choice s t) g

theorem colder_better : colder_better_stmt := by
  intro I _ _ s g t r h hg
  apply swap_bayes s _ g r (choice_law _ _).1 hg
  intro i j hs
  rw [tilted_ratio s t i j]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hs)))
    ((choice_law s t).1.1 j)

/-! A privacy amplification inequality and the large-parameter comparison. -/

def subsample_stmt : Prop :=
  ∀ a b d q c : ℝ, 0 ≤ a → 0 ≤ d → 0 ≤ q → q ≤ 1 → 1 ≤ c →
    b ≤ c * a → b ≤ c * d →
    (1-q)*a + q*b ≤ (1+q*(c-1))*((1-q)*a + q*d)

theorem subsample : subsample_stmt := by
  intro a b d q c _ _ hq hq' hc ha hd
  have h : b-d ≤ (c-1)*((1-q)*a+q*d) := by
    rcases le_total a d with h | h
    · have h1 : a ≤ (1-q)*a+q*d := by nlinarith
      linarith only [ha, h, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc)]
    · have h1 : d ≤ (1-q)*a+q*d := by nlinarith
      linarith only [hd, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc)]
  linarith only [mul_le_mul_of_nonneg_left h hq]

def amplification_budget_stmt : Prop :=
  ∀ q e : ℝ, 0 ≤ q → q ≤ 1/32 → 0 ≤ e → e ≤ 1 →
    1 + q*(Real.exp (2*e)-1) ≤ Real.exp (e/2)

theorem amplification_budget : amplification_budget_stmt := by
  intro q e hq hq1 he he1
  have ha : Real.exp 1 ≤ 4 := by
    have hm := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at hm
    have hb : Real.exp (1/2) ≤ 2 := by
      have hs := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1/2) (Real.exp_pos (1/2))).mp
        (by linarith)
      norm_num at hs
      exact hs
    rw [show (1:ℝ) = (1/2)+(1/2) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1/2)]
  have h2 : Real.exp 2 ≤ 16 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (2:ℝ))
    (sub_nonneg.mpr he1) he (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm e (2:ℝ)] at hc
  have h3 : Real.exp (2*e) - 1 ≤ 15*e := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hq
  nlinarith [Real.add_one_le_exp (e/2)]

def miss_budget_stmt : Prop :=
  ∀ N n k : ℝ, 0 < N → 0 ≤ n → 256*n ≤ N → k ≤ 7*N/8 + 2*n →
    0 < N-k ∧ n/(N-k) ≤ 1/8

theorem miss_budget : miss_budget_stmt := by
  intro N n k hN _ hnk hk
  have h : 0 < N-k := by linarith
  exact ⟨h, (div_le_iff₀ h).mpr (by linarith)⟩

def flip_update_stmt : Prop :=
  ∀ x y u v q : ℝ, 0 ≤ q → q ≤ 1/8 → 0 ≤ v → v ≤ y → x ≤ u → u ≤ x+y →
    x ≤ (1-q)*x+q*u ∧ (1-q)*x+q*u ≤ x+y/8 ∧
    (7/8)*y ≤ (1-q)*y+q*v ∧ (1-q)*y+q*v ≤ y

theorem flip_update : flip_update_stmt := by
  intro x y u v q hq hq1 hv hv1 hu hy
  have h0 := hv.trans hv1
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

def flip_path_stmt : Prop :=
  ∀ (x y : ℕ → ℝ) (d : ℕ) (e : ℝ), 1 ≤ e → x 0 = y 0 →
    (∀ k, k < d → 0 ≤ y (k+1) ∧ x k ≤ x (k+1) ∧ x (k+1) ≤ x k + y k/8 ∧
      (7/8)*y k ≤ y (k+1) ∧ y (k+1) ≤ y k) →
    y d ≤ x d ∧ x d ≤ Real.exp ((e/2)*d) * y d

theorem flip_path : flip_path_stmt := by
  intro x y d e he h0
  induction d with
  | zero => intro _; simp [h0]
  | succ d ih =>
    intro h
    obtain ⟨ha,hb⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨hc,hd,hh,hj,hk⟩ := h d (by omega)
    refine ⟨by linarith, ?_⟩
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_assoc]
    have hf : 9/8 * y d ≤ Real.exp (e/2) * y (d+1) := by
      have hg : 9/7 ≤ Real.exp (e/2) := by linarith [Real.add_one_le_exp (e/2)]
      nlinarith
    have hg := mul_le_mul_of_nonneg_left hf (Real.exp_pos (e/2*d)).le
    linarith

def distant_counts_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s : I → ℝ) (i j : I) (n d e : ℝ),
    (∀ k, 0 ≤ s k ∧ s k ≤ n) → 0 ≤ e → 2*n ≤ d →
    choice s e i ≤ Real.exp (e/2*d) * choice s e j

theorem distant_counts : distant_counts_stmt := by
  intro I _ _ s i j n d e h he hd
  rw [tilted_ratio s e i j]
  apply mul_le_mul_of_nonneg_right _ ((choice_law _ _).1.1 j)
  apply Real.exp_le_exp.mpr
  have hf : s j - s i ≤ d/2 := by linarith [(h i).1,(h j).2]
  linarith only [mul_le_mul_of_nonneg_left hf he]

def LowOrder {I : Type} (w v s : I → ℝ) (a : ℝ) : Prop :=
  ∀ i j, s i ≤ s j → s i ≤ a → v i*w j ≤ w i*v j

def tail_cost {I : Type} (s g : I → ℝ) (a : ℝ) (i : I) : ℝ :=
  if s i ≤ a then 0 else g i

def tail_mass_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (w v s : I → ℝ) (a : ℝ),
    law w → law v → LowOrder w v s a →
    risk w (tail_cost s (fun _ => 1) a) ≤ risk v (tail_cost s (fun _ => 1) a)

theorem tail_mass : tail_mass_stmt := by
  intro I _ w v s a hw hv h
  let g := tail_cost s (fun _ => 1) a
  have h1 (i j : I) : 0 ≤ (w i * v j - v i * w j) * (g j - g i) := by
    by_cases hi : s i ≤ a <;> by_cases hj : s j ≤ a
    · simp [g, tail_cost, hi, hj]
    · simp only [g, tail_cost, if_neg hj, if_pos hi]
      linarith only [h i j (by linarith) hi]
    · simp only [g, tail_cost, if_neg hi, if_pos hj]
      linarith only [h j i (by linarith) hj]
    · simp [g, tail_cost, hi, hj]
  have h2 := cross_order w v g h1
  rwa [hv.2, hw.2, mul_one, mul_one] at h2

def tail_risk_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (w v s g : I → ℝ) (a : ℝ), law w → law v →
    LowOrder w v s a → (∀ i, 0 ≤ g i) → (∀ i j, s i ≤ s j → g i ≤ g j) →
    risk w g ≤ risk v g + risk w (tail_cost s g a)

theorem tail_risk : tail_risk_stmt := by
  intro I _ w v s g a hw hv ho hg hm
  let e := tail_cost s g a
  have he (i : I) : 0 ≤ e i := by
    unfold e tail_cost
    split
    · exact le_rfl
    · exact hg _
  have h1 (i j : I) (hs : s i ≤ s j) :
      w i * g i * v j + v i * (w j * g j) ≤
      v i * g i * w j + w i * (v j * g j) + w i * e i * v j + v i * (w j * e j) := by
    by_cases hi : s i ≤ a
    · have h2 := mul_nonneg (sub_nonneg.mpr (ho i j hs hi)) (sub_nonneg.mpr (hm i j hs))
      have h3 := mul_nonneg (mul_nonneg (hw.1 i) (he i)) (hv.1 j)
      have h4 := mul_nonneg (hv.1 i) (mul_nonneg (hw.1 j) (he j))
      linarith only [h2,h3,h4]
    · have hj : ¬ s j ≤ a := fun h => hi (hs.trans h)
      simp only [e, tail_cost, if_neg hi, if_neg hj]
      linarith only [mul_nonneg (mul_nonneg (hv.1 i) (hg i)) (hw.1 j),
        mul_nonneg (hw.1 i) (mul_nonneg (hv.1 j) (hg j))]
  have h2 (i j : I) :
      w i * g i * v j + v i * (w j * g j) ≤
      v i * g i * w j + w i * (v j * g j) + w i * e i * v j + v i * (w j * e j) := by
    rcases le_total (s i) (s j) with h | h
    · exact h1 i j h
    · linarith only [h1 j i h]
  have ht := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h2 i j))
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hw.2, hv.2] at ht
  change risk w g ≤ risk v g + risk w e
  unfold risk
  linarith only [ht]

/-! Smoothing a decreasing log-concave array by a binomial law.
The recursion is expectation over one independent bit at a time. -/

def mix (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1-p) * a k + p * a (k+1)

def average (a : ℕ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, _, k => a k
  | n+1, p, k => mix p (average a n p) k

def ratioOrder (a b : ℕ → ℝ) : Prop :=
  ∀ k, a k * b (k+1) ≤ a (k+1) * b k

def shape (a : ℕ → ℝ) : Prop :=
  (∀ k, 0 < a k) ∧ (∀ k, a (k+1) ≤ a k) ∧ ratioOrder a (fun k => a (k+1))

def mix_pos_stmt : Prop :=
  ∀ (p : ℝ) (a : ℕ → ℝ), 0 ≤ p → p ≤ 1 → (∀ k, 0 < a k) →
    ∀ k, 0 < mix p a k

theorem mix_pos : mix_pos_stmt := by
  intro p a hp hq ha k
  unfold mix
  rcases hp.eq_or_lt with h|h
  · subst p
    simpa using ha k
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hq) (ha k).le)
      (mul_pos h (ha (k+1)))

def ratio_chain_stmt : Prop :=
  ∀ a b c : ℕ → ℝ, (∀ k, 0 < a k) → (∀ k, 0 < b k) → (∀ k, 0 < c k) →
    ratioOrder a b → ratioOrder b c → ratioOrder a c

theorem ratio_chain : ratio_chain_stmt := by
  intro a b c ha hb hc h1 h2 k
  apply le_of_mul_le_mul_left _ (hb (k+1))
  linarith only [mul_le_mul_of_nonneg_left (h2 k) (ha (k+1)).le,
    mul_le_mul_of_nonneg_right (h1 k) (hc (k+1)).le]

def ratio_mixing_stmt : Prop :=
  ∀ (p : ℝ) (a b : ℕ → ℝ), 0 ≤ p → p ≤ 1 →
    (∀ k, 0 < a k) → (∀ k, 0 < b k) → ratioOrder a b →
    ratioOrder (mix p a) (mix p b)

theorem ratio_mixing : ratio_mixing_stmt := by
  intro p a b hp hq ha hb h k
  have hk : a k * b (k+1+1) ≤ a (k+1+1) * b k := by
    apply le_of_mul_le_mul_left _ (hb (k+1))
    linarith only [mul_le_mul_of_nonneg_left (h (k+1)) (hb k).le,
      mul_le_mul_of_nonneg_right (h k) (hb (k+1+1)).le]
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (h k) (sq_nonneg (1-p)),
    mul_le_mul_of_nonneg_left (h (k+1)) (sq_nonneg p),
    mul_le_mul_of_nonneg_left hk (mul_nonneg hp (sub_nonneg.mpr hq))]

def average_shape_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (p : ℝ) (n : ℕ), shape a → 0 ≤ p → p ≤ 1 → shape (average a n p)

theorem average_shape : average_shape_stmt := by
  intro a p n ha hp hq
  induction n with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨hs,hd,hc⟩ := ih
    refine ⟨mix_pos p _ hp hq hs, ?_, ?_⟩
    · intro k
      exact add_le_add (mul_le_mul_of_nonneg_left (hd k) (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left (hd (k+1)) hp)
    · exact ratio_mixing p _ (fun k => average a n p (k+1)) hp hq hs (fun k => hs (k+1)) hc

def average_order_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (p q : ℝ) (n : ℕ), shape a → 0 ≤ p → p ≤ q → q ≤ 1 →
    ratioOrder (average a n p) (average a n q)

theorem average_order : average_order_stmt := by
  intro a p q n ha hp h hq
  induction n with
  | zero =>
    intro k
    exact le_of_eq (mul_comm _ _)
  | succ n ih =>
    have hu := average_shape a p n ha hp (h.trans hq)
    have hv := average_shape a q n ha (hp.trans h) hq
    have h1 := ratio_mixing p _ _ hp (h.trans hq) hu.1 hv.1 ih
    refine ratio_chain _ (mix p (average a n q)) _
      (mix_pos p _ hp (h.trans hq) hu.1) (mix_pos p _ hp (h.trans hq) hv.1)
      (mix_pos q _ (hp.trans h) hq hv.1) h1 ?_
    intro k
    change mix p (average a n q) k * mix q (average a n q) (k+1) ≤
      mix p (average a n q) (k+1) * mix q (average a n q) k
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (hv.2.2 k) (sub_nonneg.mpr h)]

def slopeFactor (a : ℕ → ℝ) (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (average a n p k - average a n p (k+1)) / average a (n+1) p k

def binomial_derivative_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (n k : ℕ) (p : ℝ),
    HasDerivAt (fun u => average a (n+1) u k)
      (((n:ℝ)+1) * (average a n p (k+1) - average a n p k)) p

theorem binomial_derivative : binomial_derivative_stmt := by
  intro a n
  induction n with
  | zero =>
    intro k p
    have h := (((hasDerivAt_id' p).const_sub 1).mul_const (a k)).add
      ((hasDerivAt_id' p).mul_const (a (k+1)))
    apply h.congr_deriv
    simp [average]
    ring
  | succ n ih =>
    intro k p
    have h := (((hasDerivAt_id' p).const_sub 1).mul (ih k p)).add
      ((hasDerivAt_id' p).mul (ih (k+1) p))
    apply h.congr_deriv
    simp only [average, mix, Nat.cast_succ]
    ring

def slope_order_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (n k : ℕ) (p q : ℝ), shape a → 0 ≤ p → p ≤ q → q ≤ 1 →
    0 ≤ slopeFactor a n p k ∧ slopeFactor a n p k ≤ slopeFactor a n q k

theorem slope_order : slope_order_stmt := by
  intro a n k p q ha hp h hq
  have u := average_shape a p n ha hp (h.trans hq)
  have v := average_shape a q n ha (hp.trans h) hq
  have u' := (average_shape a p (n+1) ha hp (h.trans hq)).1 k
  have v' := (average_shape a q (n+1) ha (hp.trans h) hq).1 k
  refine ⟨div_nonneg (sub_nonneg.mpr (u.2.1 k)) u'.le, ?_⟩
  unfold slopeFactor
  rw [div_le_div_iff₀ u' v']
  simp only [average, mix]
  have h1 := average_order a p q n ha hp h hq k
  have h2 := mul_nonneg (sub_nonneg.mpr h)
    (mul_nonneg (sub_nonneg.mpr (u.2.1 k)) (sub_nonneg.mpr (v.2.1 k)))
  linarith only [h1,h2]

def slope_integral_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (n k : ℕ) (u v : ℝ), shape a → 0 ≤ u → u ≤ v → v ≤ 1 →
    Real.log (average a (n+1) u k) - Real.log (average a (n+1) v k) ≤
      ((n:ℝ)+1) * slopeFactor a n v k * (v-u)

theorem slope_integral : slope_integral_stmt := by
  intro a n k u v ha hu huv hv
  rcases huv.eq_or_lt with hh|hh
  · simp [hh]
  let F (p : ℝ) := -Real.log (average a (n+1) p k)
  let D (p : ℝ) := ((n:ℝ)+1) * slopeFactor a n p k
  have hd (p : ℝ) (hp : p ∈ Set.Icc u v) : HasDerivAt F (D p) p := by
    have hpos := (average_shape a p (n+1) ha (hu.trans hp.1) (hp.2.trans hv)).1 k
    apply ((binomial_derivative a n k p).log hpos.ne').neg.congr_deriv
    unfold D slopeFactor
    ring
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope F D hh
    (fun p hp => (hd p hp).continuousAt.continuousWithinAt)
    (fun p hp => hd p (Set.Ioo_subset_Icc_self hp))
  have hb : D c ≤ D v :=
    mul_le_mul_of_nonneg_left (slope_order a n k c v ha
      (hu.trans hc.1.le) hc.2.le hv).2 (by positivity)
  rw [heq, div_le_iff₀ (sub_pos.mpr hh)] at hb
  unfold F D at hb
  linarith only [hb]

/-! Moment bounds under a monotone tilt. -/

def average_const_stmt : Prop :=
  ∀ (c p : ℝ) (n k : ℕ), average (fun _ => c) n p k = c

theorem average_const : average_const_stmt := by
  intro c p n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [average, mix, ih]
    ring

def average_linear_stmt : Prop :=
  ∀ (a b : ℕ → ℝ) (u v p : ℝ) (n k : ℕ),
    average (fun i => u * a i + v * b i) n p k =
    u * average a n p k + v * average b n p k

theorem average_linear : average_linear_stmt := by
  intro a b u v p n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [average, mix, ih]
    ring

def average_compare_stmt : Prop :=
  ∀ (a b : ℕ → ℝ) (p : ℝ) (n k : ℕ), 0 ≤ p → p ≤ 1 →
    (∀ i, k ≤ i → i ≤ k+n → a i ≤ b i) → average a n p k ≤ average b n p k

theorem average_compare : average_compare_stmt := by
  intro a b p n
  induction n with
  | zero =>
    intro k _ _ h
    exact h k le_rfl le_rfl
  | succ n ih =>
    intro k hp hq h
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih k hp hq (fun i h1 h2 => h i h1 (by omega)))
        (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (ih (k+1) hp hq (fun i h1 h2 => h i (by omega) (by omega))) hp)

def increment_average_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (p : ℝ) (n k : ℕ),
    average (fun i => a (i+1)) n p k = average a n p (k+1)

theorem increment_average : increment_average_stmt := by
  intro a p n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [average, mix, ih]

def tilt_covariance_stmt : Prop :=
  ∀ (a b : ℕ → ℝ) (p : ℝ) (n k : ℕ), 0 ≤ p → p ≤ 1 →
    (∀ i, a (i+1) ≤ a i) → (∀ i, b i ≤ b (i+1)) →
    average (fun i => a i*b i) n p k ≤ average a n p k * average b n p k

theorem tilt_covariance : tilt_covariance_stmt := by
  intro a b p n
  induction n with
  | zero => intros; exact le_rfl
  | succ n ih =>
    intro k hp hq ha hb
    have hu := average_compare (fun i => a (i+1)) a p n k hp hq (fun i _ _ => ha i)
    have hv := average_compare b (fun i => b (i+1)) p n k hp hq (fun i _ _ => hb i)
    rw [increment_average] at hu hv
    have hc := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq))
      (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
    simp only [average, mix]
    linarith only [hc, mul_le_mul_of_nonneg_left (ih k hp hq ha hb) (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left (ih (k+1) hp hq ha hb) hp]

def average_square_stmt : Prop :=
  ∀ (p x : ℝ) (n k : ℕ), average (fun i => ((i:ℝ)-x)^2) n p k =
    ((k:ℝ)+n*p-x)^2 + n*p*(1-p)

theorem average_square : average_square_stmt := by
  intro p x n
  induction n with
  | zero =>
    intro k
    simp [average]
  | succ n ih =>
    intro k
    simp only [average, mix, ih, Nat.cast_succ]
    ring

def weighted_shift_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (p : ℝ) (n k : ℕ),
    average (fun i => (i:ℝ)*a i) (n+1) p k =
      k * average a (n+1) p k + ((n:ℝ)+1)*p * average a n p (k+1)

theorem weighted_shift : weighted_shift_stmt := by
  intro a p n
  induction n with
  | zero =>
    intro k
    simp only [average, mix, Nat.cast_zero, Nat.cast_succ]
    ring
  | succ n ih =>
    intro k
    rw [average]
    unfold mix
    rw [ih, ih]
    simp only [average, mix, Nat.cast_succ]
    ring

def mean_shift_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (p : ℝ) (n : ℕ), shape a → 0 ≤ p → p ≤ 1 →
    average (fun i => (((n:ℝ)+1)*p - i)*a i) (n+1) p 0 =
      ((n:ℝ)+1)*p*(1-p)*slopeFactor a n p 0 * average a (n+1) p 0

theorem mean_shift : mean_shift_stmt := by
  intro a p n ha hp hq
  have hz := (average_shape a p (n+1) ha hp hq).1 0
  have h0 : (fun i => (((n:ℝ)+1)*p - i)*a i) =
      fun i => (((n:ℝ)+1)*p) * a i + (-1) * ((i:ℝ)*a i) := by
    funext i
    ring
  rw [h0, average_linear a (fun i => (i:ℝ)*a i), weighted_shift]
  unfold slopeFactor
  rw [mul_assoc (((n:ℝ)+1)*p*(1-p)) _ (average a (n+1) p 0), div_mul_cancel₀ _ hz.ne']
  simp only [Nat.cast_zero, average, mix]
  ring

def excursion_stmt : Prop :=
  ∀ (p : ℝ) (N : ℕ), 0 < N → 0 ≤ p → p ≤ 1 →
    average (fun i => max ((i:ℝ)-N*p) 0) N p 0 ≤ Real.sqrt N

theorem excursion : excursion_stmt := by
  intro p N hN hp hq
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  let t := Real.sqrt N
  have ht : 0 < t := Real.sqrt_pos_of_pos hN'
  have ht2 : t^2 = N := Real.sq_sqrt hN'.le
  let b := fun i : ℕ => max ((i:ℝ)-N*p) 0
  let c := fun i : ℕ => ((i:ℝ)-N*p)^2
  have hs := average_compare (fun i => (2*t)*b i+0*(0:ℝ)) (fun i => 1*c i+1*(N:ℝ))
    p N 0 hp hq (by
      intro i _ _
      dsimp only [b, c]
      rw [max_def]
      split
      · nlinarith [sq_nonneg ((i:ℝ)-N*p)]
      · nlinarith [sq_nonneg ((i:ℝ)-N*p-t)])
  rw [average_linear b (fun _ => 0), average_linear c (fun _ => (N:ℝ)), average_const,
    average_const] at hs
  unfold c at hs
  rw [average_square] at hs
  simp only [Nat.cast_zero, zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, one_mul, add_zero] at hs
  change average b N p 0 ≤ t
  apply le_of_mul_le_mul_left _ ht
  linarith only [hs, ht2, mul_le_mul_of_nonneg_left
    (show p*(1-p) ≤ 1 by nlinarith [sq_nonneg (p-1/2)]) hN'.le]

def lowPart (a : ℕ → ℝ) (i : ℕ) : ℝ := if a i ≤ 9/10 then a i else 0

def sharpSteps (a : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ i, c * lowPart a i ≤ a i - a (i+1) ∧
    c * lowPart a (i+1) ≤ a i - a (i+1)

def low_mass_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (c p : ℝ) (n : ℕ), shape a → sharpSteps a c →
    0 < c → 0 ≤ p → p ≤ 1 → slopeFactor a n p 0 < c/2 →
    2 * average (lowPart a) (n+1) p 0 < average a (n+1) p 0

theorem low_mass : low_mass_stmt := by
  intro a c p n ha hs hc hp hq hh
  have hz := (average_shape a p (n+1) ha hp hq).1 0
  have h1 := average_compare
    (fun i => c*(lowPart a i)+0*(0:ℝ))
    (fun i => 1*a i + (-1)*a (i+1)) p n 0 hp hq
    (by intro i _ _; linarith only [(hs i).1])
  have h2 := average_compare
    (fun i => c*(lowPart a (i+1))+0*(0:ℝ))
    (fun i => 1*a i + (-1)*a (i+1)) p n 0 hp hq
    (by intro i _ _; linarith only [(hs i).2])
  rw [average_linear (lowPart a) (fun _ => 0), average_linear a (fun i => a (i+1)),
    increment_average] at h1
  rw [average_linear (fun i => lowPart a (i+1)) (fun _ => 0),
    average_linear a (fun i => a (i+1)), increment_average, increment_average] at h2
  have h3 : c * average (lowPart a) (n+1) p 0 ≤ average a n p 0 - average a n p (0+1) := by
    rw [average]
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left h2 hp]
  have h4 := (div_lt_iff₀ hz).mp hh
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [h3,h4]

def locate_plateau_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (c p : ℝ) (n : ℕ), shape a → sharpSteps a c → 0 < c →
    0 ≤ p → p ≤ 1 → slopeFactor a n p 0 < c/2 →
    ∃ k, 9/10 < a k ∧ ((n:ℝ)+1)*p - k ≤
      2*(((n:ℝ)+1)*slopeFactor a n p 0 + Real.sqrt ((n:ℝ)+1))

theorem locate_plateau : locate_plateau_stmt := by
  intro a c p n ha hs hc hp hq hh
  let N := (n:ℝ)+1
  let h := slopeFactor a n p 0
  let F := average a (n+1) p 0
  let R := 2*(N*h + Real.sqrt N)
  let B (i : ℕ) := max ((i:ℝ)-N*p) 0
  have hN : 0 < N := by unfold N; positivity
  have hF : 0 < F := (average_shape a p (n+1) ha hp hq).1 0
  have hh' : 0 ≤ h := (slope_order a n 0 p p ha hp le_rfl hq).1
  have hR : 0 < R := by unfold R; positivity
  have h1 : average (fun i => a i * B i) (n+1) p 0 ≤ F * Real.sqrt N := by
    have hm (i : ℕ) : B i ≤ B (i+1) := by
      apply max_le_max _ le_rfl
      rw [Nat.cast_succ]
      linarith
    have he := excursion p (n+1) (Nat.succ_pos _) hp hq
    rw [Nat.cast_succ] at he
    exact (tilt_covariance a B p (n+1) 0 hp hq ha.2.1 hm).trans
      (mul_le_mul_of_nonneg_left he hF.le)
  have h2 : average (fun i => (N*p - i)*a i) (n+1) p 0 ≤ N*h*F := by
    have ht : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (p-1/2)]
    have hy : N*p*(1-p)*h*F ≤ N*h*F := by
      linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ N*h*F by positivity)]
    exact (mean_shift a p n ha hp hq).le.trans hy
  by_contra hn
  have h3 (i : ℕ) : R*a i + (-R)*lowPart a i ≤ 1*((N*p-i)*a i) + 1*(a i*B i) := by
    have hleft := ha.1 i
    have hr : (i:ℝ)-N*p ≤ B i := le_max_left _ _
    have hr' : 0 ≤ B i := le_max_right _ _
    by_cases h0 : a i ≤ 9/10
    · rw [lowPart, if_pos h0]
      linarith only [mul_le_mul_of_nonneg_right hr hleft.le]
    · have ht : R ≤ N*p-i := le_of_not_ge (fun hl => hn ⟨i, lt_of_not_ge h0, hl⟩)
      rw [lowPart, if_neg h0]
      linarith only [mul_le_mul_of_nonneg_right ht hleft.le, mul_nonneg hleft.le hr']
  have hb := average_compare (fun i => R*a i+(-R)*lowPart a i)
    (fun i => 1*((N*p-i)*a i)+1*(a i*B i)) p (n+1) 0 hp hq (fun i _ _ => h3 i)
  rw [average_linear a (lowPart a), average_linear (fun i => (N*p-i)*a i)
    (fun i => a i*B i)] at hb
  have hlow : 2*average (lowPart a) (n+1) p 0 < F := low_mass a c p n ha hs hc hp hq hh
  have hfinal := mul_lt_mul_of_pos_left hlow hR
  change R*F + _ ≤ _ at hb
  unfold R at hb hfinal
  linarith only [hb, h1, h2, hfinal]

def shifted_plateau_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (p : ℝ) (N k : ℕ), shape a → 0 ≤ p → p ≤ 1 →
    0 < N → 9/10 < a k → (p = 0 ∨ N*p + 3*Real.sqrt N ≤ k) →
    4/5 ≤ average a N p 0

theorem shifted_plateau : shifted_plateau_stmt := by
  intro a p N k ha hp hq hN hk h
  have hd := antitone_nat_of_succ_le ha.2.1
  rcases h with hh|hh
  · subst p
    have h0 (n : ℕ) : average a n 0 0 = a 0 := by
      induction n with
      | zero => rfl
      | succ m ih => simp [average, mix, ih]
    rw [h0]
    linarith [hd (Nat.zero_le k)]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let b (i : ℕ) := ((i:ℝ)-N*p)^2
  have h1 (i : ℕ) : 9*N*1 + (-1)*b i ≤ (10*N)*a i + 0*0 := by
    unfold b
    rcases le_or_gt i k with hi|hi
    · have h2 : (9/10:ℝ) ≤ a i := hk.le.trans (hd hi)
      nlinarith [sq_nonneg ((i:ℝ)-N*p)]
    · have hi' : (k:ℝ) < i := by exact_mod_cast hi
      have ht : 3*Real.sqrt N ≤ (i:ℝ)-N*p := by linarith
      have ht2 := pow_le_pow_left₀ (by positivity) ht 2
      linarith only [ht2, Real.sq_sqrt hn.le, mul_pos hn (ha.1 i)]
  have h2 := average_compare (fun i => 9*N*(1:ℝ)+(-1)*b i)
    (fun i => (10*N)*a i+0*0) p N 0 hp hq (fun i _ _ => h1 i)
  rw [average_linear (fun _ => 1) b, average_linear a (fun _ => 0), average_const,
    average_const] at h2
  unfold b at h2
  rw [average_square] at h2
  simp only [Nat.cast_zero, zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, add_zero] at h2
  apply le_of_mul_le_mul_left _ hn
  linarith only [h2, mul_le_mul_of_nonneg_left
    (show p*(1-p) ≤ 1 by nlinarith [sq_nonneg (p-1/2)]) hn.le]

def plateau_displacement_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (c p : ℝ) (n : ℕ), shape a → sharpSteps a c → 0 < c →
    0 ≤ p → p ≤ 1 → slopeFactor a n p 0 < c/2 →
    ∃ u, 0 ≤ u ∧ u ≤ p ∧ 4/5 ≤ average a (n+1) u 0 ∧
      p-u ≤ 2*slopeFactor a n p 0 + 5/Real.sqrt ((n:ℝ)+1)

theorem plateau_displacement : plateau_displacement_stmt := by
  intro a c p n ha hs hc hp hq hh
  let N := (n:ℝ)+1
  let h := slopeFactor a n p 0
  let t := Real.sqrt N
  let u := max 0 (p - (2*h + 5/t))
  have hn : 0 < N := by unfold N; positivity
  have ht : 0 < t := Real.sqrt_pos_of_pos hn
  have hh' : 0 ≤ h := (slope_order a n 0 p p ha hp le_rfl hq).1
  have hu : 0 ≤ u := le_max_left _ _
  have hup : u ≤ p := max_le hp (sub_le_self _ (by positivity))
  obtain ⟨k,hk,hk'⟩ := locate_plateau a c p n ha hs hc hp hq hh
  refine ⟨u, hu, hup, shifted_plateau a u (n+1) k ha hu (hup.trans hq)
    (Nat.succ_pos _) hk ?_, ?_⟩
  · by_cases hu0 : u = 0
    · exact Or.inl hu0
    right
    have he : u = p - (2*h + 5/t) := max_eq_right (le_of_not_ge fun hle =>
      hu0 (max_eq_left hle))
    have ht2 : t^2 = N := Real.sq_sqrt hn.le
    have hm : N*(5/t) = 5*t := by
      rw [← ht2]
      field_simp
    rw [Nat.cast_succ]
    change N*u+3*t ≤ (k:ℝ)
    change N*p-(k:ℝ) ≤ 2*(N*h+t) at hk'
    rw [he]
    linarith only [hk',hm]
  · change p-u ≤ 2*h+5/t
    linarith only [show p - (2*h + 5/t) ≤ u from le_max_right _ _]

def tail_algebra_stmt : Prop :=
  ∀ N z y h : ℝ, 0 < N → 0 < z → z ≤ 1/2 → 4/5 ≤ y → 0 ≤ h →
    Real.log y - Real.log z ≤ N*h*(2*h + 5/Real.sqrt N) →
    Real.sqrt (N*Real.log (1/z)) ≤ 13*(N*h)

theorem tail_algebra : tail_algebra_stmt := by
  intro N z y h hN hz hz' hy hh he
  have hy' : 0 < y := by linarith
  let X := Real.sqrt N * h
  have hX : 0 ≤ X := by unfold X; positivity
  have hX2 : X^2 = N*h^2 := by
    unfold X
    rw [mul_pow, Real.sq_sqrt hN.le]
  have hnm : N*h*(5/Real.sqrt N) = 5*X := by
    unfold X
    have hsq := Real.sq_sqrt hN.le
    have hr := Real.sqrt_pos_of_pos hN
    field_simp
    linarith only [congrArg (fun x : ℝ => x*h) hsq]
  have h1 : Real.log y - Real.log z ≤ 2*X^2 + 5*X := by
    linarith only [hX2, hnm, he]
  have h2 : 3/8 ≤ Real.log y - Real.log z := by
    have ha := Real.log_le_sub_one_of_pos (div_pos hz hy')
    rw [Real.log_div hz.ne' hy'.ne'] at ha
    have hb : z/y ≤ 5/8 := by
      rw [div_le_iff₀ hy']
      linarith
    linarith
  have h3 : 1/16 ≤ X := by
    by_contra! hf
    nlinarith [h2.trans h1]
  have h4 : Real.log (1/z) ≤ 169*X^2 := by
    have ha := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hy')
    have hb : 1/y ≤ 5/4 := by
      rw [div_le_iff₀ hy']
      linarith
    rw [Real.log_div one_ne_zero hy'.ne'] at ha
    rw [Real.log_div one_ne_zero hz.ne']
    nlinarith only [h1, ha, hb, mul_le_mul_of_nonneg_left h3 hX,
      pow_le_pow_left₀ (by norm_num) h3 2]
  rw [hX2] at h4
  rw [Real.sqrt_le_left (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h4 hN.le]

def sharp_slope_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (c p : ℝ) (n : ℕ), shape a → sharpSteps a c → 0 < c →
    0 ≤ p → p ≤ 1 → average a (n+1) p 0 ≤ 1/2 →
    let N := (n:ℝ)+1
    let z := average a (n+1) p 0
    min (c/2) (1/13) * z * min N (Real.sqrt (N * Real.log (1/z))) ≤
      -deriv (fun v => average a (n+1) v 0) p

theorem sharp_slope : sharp_slope_stmt := by
  intro a c p n ha hs hc hp hq hz
  let N := (n:ℝ)+1
  let z := average a (n+1) p 0
  let h := slopeFactor a n p 0
  have hn : 0 < N := by unfold N; positivity
  have hpos : 0 < z := (average_shape a p (n+1) ha hp hq).1 0
  have hh : 0 ≤ h := (slope_order a n 0 p p ha hp le_rfl hq).1
  let f := min (c/2) (1/13)
  let R := Real.sqrt (N * Real.log (1/z))
  have hf : 0 ≤ f := le_min (by positivity) (by norm_num)
  have hr : f * min N R ≤ N*h := by
    rcases lt_or_ge h (c/2) with hl|hl
    · obtain ⟨u,hu,hup,hy,hd⟩ := plateau_displacement a c p n ha hs hc hp hq hl
      have he : Real.log (average a (n+1) u 0) - Real.log z ≤ N*h*(2*h+5/Real.sqrt N) :=
        (slope_integral a n 0 u p ha hu hup hq).trans
          (mul_le_mul_of_nonneg_left hd (mul_nonneg hn.le hh))
      have hg : R ≤ 13*(N*h) := tail_algebra N z _ h hn hpos hz hy hh he
      have hr := mul_le_mul_of_nonneg_left (min_le_right N R) hf
      have hrf := mul_le_mul_of_nonneg_right (show f ≤ 1/13 from min_le_right _ _)
        (show 0 ≤ R from Real.sqrt_nonneg _)
      linarith only [hg,hr,hrf]
    · have hr := mul_le_mul_of_nonneg_left (min_le_left N R) hf
      have hrf := mul_le_mul_of_nonneg_right ((show f ≤ c/2 from min_le_left _ _).trans hl) hn.le
      linarith only [hr,hrf]
  have ht : h * z = average a n p 0 - average a n p (0+1) := div_mul_cancel₀ _ hpos.ne'
  change f*z*min N R ≤ _
  rw [(binomial_derivative a n 0 p).deriv]
  change _ ≤ -(N * _)
  linarith only [mul_le_mul_of_nonneg_right hr hpos.le, congrArg (fun x : ℝ => N*x) ht]

/-! Sharp steps and log-concavity of the two exponential-race arrays. -/

def leftCDF (s : ℝ) := 1 - Real.exp (-(Real.exp s))
def leftSlope (s : ℝ) := Real.exp s / (Real.exp (Real.exp s)-1)

def race_derivative_stmt : Prop :=
  ∀ s : ℝ, 0 < leftCDF s ∧
    HasDerivAt (fun y => Real.log (leftCDF y)) (leftSlope s) s

theorem race_derivative : race_derivative_stmt := by
  intro s
  have ht : 0 < leftCDF s :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))
  have hp : 1 < Real.exp (Real.exp s) := Real.one_lt_exp_iff.mpr (Real.exp_pos _)
  have hx := ((hasDerivAt_id' s).exp.neg.exp.const_sub 1)
  refine ⟨ht, ?_⟩
  have hl := hx.log ht.ne'
  apply hl.congr_deriv
  change - (Real.exp (-(Real.exp s)) * -(Real.exp s * 1)) /
    (1 - Real.exp (-(Real.exp s))) = leftSlope s
  unfold leftSlope
  rw [Real.exp_neg]
  have hE := Real.exp_pos (Real.exp s)
  have he := sub_pos.mpr hp
  have hne : 0 < 1 - (Real.exp (Real.exp s))⁻¹ := by
    rwa [← Real.exp_neg]
  rw [div_eq_div_iff hne.ne' he.ne']
  field_simp

def race_slope_stmt : Prop :=
  ∀ x y : ℝ, x ≤ y → leftSlope y ≤ leftSlope x

theorem race_slope : race_slope_stmt := by
  intro x y h
  let a := Real.exp x
  let b := Real.exp y
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr h
  have hu : 0 ≤ a/b := div_nonneg ha.le hb.le
  have hv : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have hh := convexOn_exp.2 (Set.mem_univ b) (Set.mem_univ (0:ℝ)) hu hv (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ a hb.ne', Real.exp_zero,
    mul_one] at hh
  have h1 := mul_le_mul_of_nonneg_right hh hb.le
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hq := sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)
  change b/(Real.exp b-1) ≤ a/(Real.exp a-1)
  rw [div_le_div_iff₀ hq hp]
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hb.ne', sub_mul,
    div_mul_cancel₀ _ hb.ne'] at h1
  linarith only [h1]

def race_concavity_stmt : Prop :=
  ∀ s t : ℝ, 0 < t →
    leftCDF s * leftCDF (s-t-t) ≤ leftCDF (s-t) * leftCDF (s-t)

theorem race_concavity : race_concavity_stmt := by
  intro s t ht
  let f (x : ℝ) := Real.log (leftCDF x)
  have hd (x : ℝ) : HasDerivAt f (leftSlope x) x := (race_derivative x).2
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f leftSlope
    (show s-t-t < s-t by linarith) hc.continuousOn (fun x _ => hd x)
  obtain ⟨v,hv,hf⟩ := exists_hasDerivAt_eq_slope f leftSlope
    (show s-t < s by linarith) hc.continuousOn (fun x _ => hd x)
  have ha := race_slope u v (hu.2.trans hv.1).le
  rw [hf, he, show s-(s-t) = t by ring, show s-t-(s-t-t)=t by ring,
    div_le_div_iff_of_pos_right ht] at ha
  have h1 := (race_derivative s).1
  have h2 := (race_derivative (s-t)).1
  have h3 := (race_derivative (s-t-t)).1
  rw [← Real.log_le_log_iff (mul_pos h1 h3) (mul_pos h2 h2),
    Real.log_mul h1.ne' h3.ne', Real.log_mul h2.ne' h2.ne']
  unfold f at ha
  linarith only [ha]

def race_drop_stmt : Prop :=
  ∀ x y z : ℝ, 0 ≤ z → z ≤ 1 → z ≤ 4*(y-x) →
    z/5 * Real.exp (-x) ≤ Real.exp (-x) - Real.exp (-y)

theorem race_drop : race_drop_stmt := by
  intro x y z hz hz' h
  have h1 : 0 ≤ 1-z/5 := by linarith
  have h2 : 1 ≤ (1-z/5)*(1+(y-x)) := by
    nlinarith [mul_le_mul_of_nonneg_left h h1]
  have h3 : 1 ≤ (1-z/5)*Real.exp (y-x) := by
    linarith only [h2, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) h1]
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-y)).le
  rw [mul_assoc, ← Real.exp_add, show y-x + -y = -x by ring] at h4
  linarith only [h4]

def race_neighbors_stmt : Prop :=
  ∀ x y : ℝ, 0 < x → 11*x ≤ 8*y →
    let u := Real.exp (-x)
    let v := Real.exp (-y)
    v ≤ u ∧
    (∀ z, 0 ≤ z → z ≤ 1-v → z ≤ 1 → 1/10 ≤ u → z/100 ≤ u-v) ∧
    (v ≤ 9/10 → u/100 ≤ u-v)

theorem race_neighbors : race_neighbors_stmt := by
  intro x y hx h
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have h2 := Real.add_one_le_exp (-y)
  refine ⟨h1,?_,?_⟩
  · intro z hz hz' hz'' hh
    have hd := race_drop x y z hz (by linarith) (by linarith)
    nlinarith only [hd, mul_le_mul_of_nonneg_left hh hz, hz]
  · intro hv
    have hd := race_drop x y (1/10) (by norm_num) (by norm_num) (by linarith)
    linarith only [hd, Real.exp_pos (-x)]

def leftTail (s t : ℝ) (k : ℕ) := leftCDF (s-t*k)
def rightTail (s t : ℝ) (k : ℕ) := Real.exp (-(Real.exp (s+t*k)))

def left_conditions_stmt : Prop :=
  ∀ s t : ℝ, 3/8 ≤ t → shape (leftTail s t) ∧ sharpSteps (leftTail s t) (1/100)

theorem left_conditions : left_conditions_stmt := by
  intro s t ht
  let a := leftTail s t
  have hp (k : ℕ) : 0 < a k := (race_derivative (s-t*k)).1
  have hh (k : ℕ) : a (k+1) ≤ a k ∧
      (a k ≤ 9/10 → a k / 100 ≤ a k - a (k+1)) ∧
      (a (k+1) ≤ 9/10 → a (k+1)/100 ≤ a k - a (k+1)) := by
    let x := Real.exp (s-t*(↑(k+1):ℝ))
    let y := Real.exp (s-t*k)
    have hx : 0 < x := Real.exp_pos _
    have hy : y = x * Real.exp t := by
      unfold x y
      rw [← Real.exp_add, Nat.cast_succ]
      congr 1
      ring
    obtain ⟨h1,h2,_⟩ := race_neighbors x y hx (by
      rw [hy]
      nlinarith [Real.add_one_le_exp t])
    have he : a (k+1) ≤ a k := sub_le_sub_left h1 1
    have h3 (z : ℝ) (hz : 0 < z) (hu : z ≤ a k) (hv : a (k+1) ≤ 9/10) :
        z/100 ≤ a k - a (k+1) := by
      have hu' : z ≤ 1-Real.exp (-y) := hu
      have hv' : 1-Real.exp (-x) ≤ 9/10 := hv
      have h4 := h2 z hz.le hu' (by linarith [Real.exp_pos (-y)]) (by linarith)
      change z/100 ≤ (1-Real.exp (-y)) - (1-Real.exp (-x))
      linarith only [h4]
    exact ⟨he, fun h => h3 _ (hp k) le_rfl (he.trans h), h3 _ (hp (k+1)) he⟩
  refine ⟨⟨hp,fun k => (hh k).1,?_⟩,?_⟩
  · intro k
    simp only [leftTail, Nat.cast_succ, mul_add, mul_one, ← sub_sub]
    exact race_concavity _ _ (by linarith)
  · intro k
    obtain ⟨h1,h2,h3⟩ := hh k
    change (1:ℝ)/100*lowPart a k ≤ a k - a (k+1) ∧
      (1:ℝ)/100*lowPart a (k+1) ≤ a k - a (k+1)
    constructor
    · unfold lowPart
      split
      next h => linarith only [h2 h]
      next => linarith only [h1]
    · unfold lowPart
      split
      next h => linarith only [h3 h]
      next => linarith only [h1]

def right_conditions_stmt : Prop :=
  ∀ s t : ℝ, 3/8 ≤ t → shape (rightTail s t) ∧ sharpSteps (rightTail s t) (1/100)

theorem right_conditions : right_conditions_stmt := by
  intro s t ht
  let a := rightTail s t
  let x (k : ℕ) := Real.exp (s+t*k)
  have hx (k : ℕ) : 0 < x k := Real.exp_pos _
  have he (k : ℕ) : x (k+1) = x k * Real.exp t := by
    unfold x
    rw [← Real.exp_add, Nat.cast_succ]
    congr 1
    ring
  have hh (k : ℕ) : a (k+1) ≤ a k ∧ (a (k+1) ≤ 9/10 → a k/100 ≤ a k - a (k+1)) := by
    have h := race_neighbors (x k) (x (k+1)) (hx k) (by
      rw [he]
      nlinarith [hx k, Real.add_one_le_exp t])
    exact ⟨h.1,h.2.2⟩
  refine ⟨⟨fun k => Real.exp_pos _,fun k => (hh k).1,?_⟩,?_⟩
  · intro k
    change Real.exp (-(x k))*Real.exp (-(x (k+1+1))) ≤
      Real.exp (-(x (k+1)))*Real.exp (-(x (k+1)))
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, he (k+1), he k]
    linarith only [mul_nonneg (hx k).le (sq_nonneg (Real.exp t-1))]
  · intro k
    obtain ⟨h1,h2⟩ := hh k
    change (1:ℝ)/100*lowPart a k ≤ a k - a (k+1) ∧
      (1:ℝ)/100*lowPart a (k+1) ≤ a k - a (k+1)
    constructor
    · unfold lowPart
      split
      next h => linarith only [h2 (h1.trans h)]
      next => linarith only [h1]
    · unfold lowPart
      split
      next h => linarith only [h2 h, h1]
      next => linarith only [h1]

def cdfSlope (N z : ℝ) := z * min N (Real.sqrt (N*Real.log (1/z)))

def race_isoperimetry_stmt : Prop :=
  ∀ (s t p : ℝ) (n : ℕ) (a : ℕ → ℝ), 3/8 ≤ t → 0 ≤ p → p ≤ 1 →
    (a = leftTail s t ∨ a = rightTail s t) → average a (n+1) p 0 ≤ 1/2 →
    cdfSlope ((n:ℝ)+1) (average a (n+1) p 0) / 200 ≤
      -deriv (fun v => average a (n+1) v 0) p

theorem race_isoperimetry : race_isoperimetry_stmt := by
  intro s t p n a ht hp hq h hz
  have ha : shape a ∧ sharpSteps a (1/100) := by
    rcases h with rfl|rfl
    · exact left_conditions s t ht
    · exact right_conditions s t ht
  have hm := sharp_slope a _ p n ha.1 ha.2 (by norm_num) hp hq hz
  dsimp only at hm
  rw [min_eq_left (by norm_num : (1:ℝ)/100/2 ≤ 1/13)] at hm
  unfold cdfSlope
  linarith only [hm]

/-! The other side of the transport comparison. -/

def negative_mgf_stmt : Prop :=
  ∀ p t : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ t →
    (1-p) + p * Real.exp (-t) ≤ Real.exp (t^2-t*p)

theorem negative_mgf : negative_mgf_stmt := by
  intro p t hp hq ht
  have h1 : Real.exp (-t) ≤ 1-t+t^2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t)
      (show 0 ≤ 1-t+t^2 by nlinarith [sq_nonneg (t-1/2)])
    linarith only [h2, pow_nonneg ht 3]
  linarith only [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_right hq (sq_nonneg t),
    Real.add_one_le_exp (t^2-t*p)]

def mgf_induction_stmt : Prop :=
  ∀ (p t x : ℝ) (n k : ℕ), 0 ≤ p → p ≤ 1 → 0 ≤ t →
    average (fun i => Real.exp (x-t*i)) n p k ≤
      Real.exp (x-t*k + n*(t^2-t*p))

theorem mgf_induction : mgf_induction_stmt := by
  intro p t x n
  induction n with
  | zero => intro k _ _ _; simp [average]
  | succ n ih =>
    intro k hp hq ht
    have h1 := add_le_add
      (mul_le_mul_of_nonneg_left (ih k hp hq ht) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (ih (k+1) hp hq ht) hp)
    apply h1.trans
    let a := x-t*k + n*(t^2-t*p)
    rw [Nat.cast_succ, Nat.cast_succ,
      show x-t*(↑k+1)+n*(t^2-t*p) = a + (-t) by unfold a; ring,
      show x-t*k+((n:ℝ)+1)*(t^2-t*p) = a+(t^2-t*p) by unfold a; ring,
      Real.exp_add a (-t), Real.exp_add a (t^2-t*p)]
    change (1-p)*Real.exp a + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left (negative_mgf p t hp hq ht) (Real.exp_pos a).le]

def centered (a : ℕ → ℝ) (N : ℕ) (p : ℝ) :=
  average (fun i => (N*p-i)*a i) N p 0

def tilted_mgf_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (N : ℕ) (p t : ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
    0 ≤ p → p ≤ 1 → 0 ≤ t → 0 < average a N p 0 →
    t * centered a N p ≤
      average a N p 0 * (N*t^2 + Real.log (1 / average a N p 0))

theorem tilted_mgf : tilted_mgf_stmt := by
  intro a N p t ha hp hq ht hz
  let z := average a N p 0
  let x := Real.log z - N*(t^2-t*p)
  let u := 1+Real.log z-N*t^2
  have step (i : ℕ) : u*a i+t*((N*p-i)*a i) ≤ Real.exp (x-t*i) := by
    have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-t*i)) (ha i).1
    have he := mul_le_mul_of_nonneg_right (ha i).2 (Real.exp_pos (x-t*i)).le
    have heq : u*a i+t*((N*p-i)*a i) = a i * ((x-t*i)+1) := by
      unfold u x
      ring
    linarith only [heq,hd,he]
  have hm := average_compare (fun i => u*a i+t*((N*p-i)*a i))
    (fun i => Real.exp (x-t*i)) p N 0 hp hq (fun i _ _ => step i)
  rw [average_linear a (fun i => (N*p-i)*a i)] at hm
  have hr := hm.trans (mgf_induction p t x N 0 hp hq ht)
  rw [Nat.cast_zero, mul_zero, sub_zero, show x+N*(t^2-t*p) = Real.log z by unfold x; ring,
    Real.exp_log hz] at hr
  rw [one_div, Real.log_inv]
  unfold centered
  unfold u z at hr
  linarith only [hr]

def rate_optimizer_stmt : Prop :=
  ∀ N z m : ℝ, 0 < N → 0 < z → z ≤ 1/2 → m ≤ z*N →
    (∀ t : ℝ, 0 ≤ t → t*m ≤ z*(N*t^2+Real.log (1/z))) →
    m ≤ 2 * cdfSlope N z

theorem rate_optimizer : rate_optimizer_stmt := by
  intro N z m hN hz hz' hm h
  have hl : 0 < Real.log (1/z) :=
    Real.log_pos ((one_lt_div hz).mpr (by linarith))
  let r := Real.sqrt (N*Real.log (1/z))
  have hr : 0 < r := Real.sqrt_pos_of_pos (mul_pos hN hl)
  have hr2 : r^2 = N*Real.log (1/z) := Real.sq_sqrt (by positivity)
  have h1 := h (r/N) (by positivity)
  field_simp at h1
  have h2 : m ≤ 2*(z*r) := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [h1, congrArg (fun x : ℝ => z*x) hr2]
  unfold cdfSlope
  rcases le_total N r with hu|hu
  · rw [min_eq_left hu]
    linarith only [hm,mul_pos hz hN]
  · rw [min_eq_right hu]
    exact h2

def centered_derivative_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (N : ℕ) (p : ℝ),
    centered a N p = p*(1-p)*(-deriv (fun u => average a N u 0) p)

theorem centered_derivative : centered_derivative_stmt := by
  intro a N p
  cases N with
  | zero =>
    simp [centered, average]
  | succ n =>
    have h0 : (fun i : ℕ => (((n+1:ℕ):ℝ)*p - i)*a i) =
        fun i => (((n:ℝ)+1)*p) * a i + (-1) * ((i:ℝ)*a i) := by
      funext i
      rw [Nat.cast_succ]
      ring
    unfold centered
    rw [h0, average_linear a (fun i => (i:ℝ)*a i), weighted_shift,
      (binomial_derivative a n 0 p).deriv]
    simp only [Nat.cast_zero, average, mix]
    ring

def reference_slope_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (n : ℕ) (p : ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
    1/4 ≤ p → p ≤ 3/4 → 0 < average a n p 0 → average a n p 0 ≤ 1/2 →
    -deriv (fun v => average a n v 0) p ≤ 12 * cdfSlope n (average a n p 0)

theorem reference_slope : reference_slope_stmt := by
  intro a n p ha hp hq hz hz'
  have hp' : 0 ≤ p := by linarith
  have hq' : p ≤ 1 := by linarith
  by_cases hn : n = 0
  · subst n
    simp [average, cdfSlope]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm : centered a n p ≤ average a n p 0 * n := by
    have h1 := average_compare (fun i => (n*p-i)*a i) (fun i => (n:ℝ)*a i+0*0)
      p n 0 hp' hq' (by
        intro i _ _
        dsimp only
        have hle : n*p-(i:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
        linarith only [mul_le_mul_of_nonneg_right hle (ha i).1])
    rw [average_linear a (fun _ => 0)] at h1
    unfold centered
    linarith only [h1]
  have he := rate_optimizer n (average a n p 0) (centered a n p) hn' hz hz' hm
    (fun t ht => tilted_mgf a n p t ha hp' hq' ht hz)
  rw [centered_derivative] at he
  have hpos : 0 ≤ cdfSlope n (average a n p 0) :=
    mul_nonneg hz.le (le_min hn'.le (Real.sqrt_nonneg _))
  have hpd : 1/6 ≤ p*(1-p) := by nlinarith
  rcases le_total 0 (-deriv (fun v => average a n v 0) p) with h|h
  · linarith only [he,mul_le_mul_of_nonneg_right hpd h]
  · linarith only [h,hpos]

/-! Direct single-crossing argument at fixed score thresholds. -/

def mirror_stmt : Prop :=
  ∀ (a b : ℕ → ℝ) (n i j : ℕ) (p : ℝ),
    (∀ r, r ≤ n → a (i+r) + b (j+(n-r)) = 1) →
    average a n p i + average b n (1-p) j = 1

theorem mirror : mirror_stmt := by
  intro a b n
  induction n with
  | zero =>
    intro i j p h
    simpa only [average, Nat.sub_zero, Nat.add_zero] using h 0 le_rfl
  | succ n ih =>
    intro i j p h
    have h1 := ih i (j+1) p (by
      intro r hr
      rw [show j+1+(n-r) = j+(n+1-r) by omega]
      exact h r (by omega))
    have h2 := ih (i+1) j p (by
      intro r hr
      rw [show i+1+r = i+(r+1) by omega, show n-r = n+1-(r+1) by omega]
      exact h (r+1) (by omega))
    simp only [average, mix]
    linarith only [congrArg (fun x : ℝ => (1-p)*x) h1,
      congrArg (fun x : ℝ => p*x) h2]

def experiment (a : ℕ → ℝ) (n : ℕ) (p : ℝ) := average a n p 0

def experiment_smooth_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (n : ℕ), Differentiable ℝ (experiment a n)

theorem experiment_smooth : experiment_smooth_stmt := by
  intro a n p
  cases n with
  | zero => exact (hasDerivAt_const p (a 0)).differentiableAt
  | succ n => exact (binomial_derivative a n 0 p).differentiableAt

def mirror_identity_stmt : Prop :=
  ∀ (a b : ℕ → ℝ) (n : ℕ) (p : ℝ), (∀ i, i ≤ n → a i + b (n-i) = 1) →
    experiment b n (1-p) = 1-experiment a n p ∧
    deriv (experiment b n) (1-p) = deriv (experiment a n) p

theorem mirror_identity : mirror_identity_stmt := by
  intro a b n p h
  have he (x : ℝ) : experiment b n (1-x) = 1-experiment a n x := by
    have hh := mirror a b n 0 0 x (by simpa using h)
    unfold experiment
    linarith only [hh]
  have ha := ((experiment_smooth a n) p).hasDerivAt.const_sub 1
  have hb := ((experiment_smooth b n) (1-p)).hasDerivAt.comp p
    ((hasDerivAt_id' p).const_sub 1)
  change HasDerivAt (fun x => experiment b n (1-x)) (deriv (experiment b n) (1-p)*(-1)) p at hb
  rw [show (fun x => experiment b n (1-x)) = fun x => 1-experiment a n x from funext he] at hb
  have hh := hb.unique ha
  exact ⟨he p, by linarith only [hh]⟩

def race_mirror_stmt : Prop :=
  ∀ (s t : ℝ) (N : ℕ) (i : ℕ), i ≤ N →
    leftTail s t i + rightTail (s-t*N) t (N-i) = 1

theorem race_mirror : race_mirror_stmt := by
  intro s t N i hi
  unfold leftTail leftCDF rightTail
  rw [Nat.cast_sub hi, show s-t*N+t*(N-(i:ℝ)) = s-t*i by ring]
  ring

def scale_gap_stmt : Prop :=
  ∀ N n z : ℝ, 0 < N → 0 ≤ n → 6250000*n ≤ N → 0 < z → z ≤ 1/2 →
    12 * cdfSlope n z < cdfSlope N z / 200

theorem scale_gap : scale_gap_stmt := by
  intro N n z hN hn h hz hz'
  let L := Real.log (1/z)
  have hl : 0 < L := Real.log_pos ((one_lt_div hz).mpr (by linarith))
  have hs : 2500 * Real.sqrt (n*L) ≤ Real.sqrt (N*L) := by
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hl.le)
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6250000),
      show Real.sqrt 6250000 = 2500 by
        rw [show (6250000:ℝ) = 2500^2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  have hm : 2500 * min n (Real.sqrt (n*L)) ≤ min N (Real.sqrt (N*L)) := by
    apply le_min
    · linarith [min_le_left n (Real.sqrt (n*L))]
    · linarith only [hs, min_le_right n (Real.sqrt (n*L))]
  have hpos : 0 < min N (Real.sqrt (N*L)) := lt_min hN (by positivity)
  unfold cdfSlope
  unfold L at hm hpos
  linarith only [mul_le_mul_of_nonneg_left hm hz.le, mul_pos hz hpos]

def lower_cross_stmt : Prop :=
  ∀ (s t p q : ℝ) (N n : ℕ) (a b : ℕ → ℝ),
    3/8 ≤ t → 0 ≤ p → p ≤ 1 → 1/4 ≤ q → q ≤ 3/4 → 0 < N →
    6250000*n ≤ N → (a = leftTail s t ∨ a = rightTail s t) →
    (∀ i, 0 ≤ b i ∧ b i ≤ 1) → experiment a N p = experiment b n q →
    experiment a N p ≤ 1/2 → deriv (experiment a N) p < deriv (experiment b n) q

theorem lower_cross : lower_cross_stmt := by
  intro s t p q N n a b ht hp hp' hq hq' hN hsize ha hb h hz
  cases N with
  | zero => omega
  | succ N =>
    have hsize' : (6250000:ℝ)*n ≤ ((N+1:ℕ):ℝ) := by exact_mod_cast hsize
    have hsh : shape a := by
      rcases ha with rfl|rfl
      · exact (left_conditions s t ht).1
      · exact (right_conditions s t ht).1
    have hz0 : 0 < experiment a (N+1) p := (average_shape a p _ hsh hp hp').1 _
    have h1 := race_isoperimetry s t p N a ht hp hp' ha hz
    have h2 := reference_slope b n q hb hq hq' (hz0.trans_eq h) (h.ge.trans hz)
    have h3 := scale_gap _ _ _ (by positivity) (by positivity) hsize' hz0 hz
    rw [Nat.cast_succ] at h3
    unfold experiment at h ⊢
    unfold experiment at h3
    rw [← h] at h2
    linarith only [h1,h2,h3]

def crossing_slope_stmt : Prop :=
  ∀ (s t p q : ℝ) (N n : ℕ) (b : ℕ → ℝ),
    3/8 ≤ t → 0 ≤ p → p ≤ 1 → 1/4 ≤ q → q ≤ 3/4 → 0 < N →
    6250000*n ≤ N → (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
    experiment (leftTail s t) N p = experiment b n q →
    deriv (experiment (leftTail s t) N) p < deriv (experiment b n) q

theorem crossing_slope : crossing_slope_stmt := by
  intro s t p q N n b ht hp hp' hq hq' hN hsize hb h
  rcases le_total (experiment (leftTail s t) N p) (1/2) with hz|hz
  · exact lower_cross s t p q N n _ b ht hp hp' hq hq' hN hsize (.inl rfl) hb h hz
  · let a := rightTail (s-t*N) t
    let c := fun i => 1 - b (n-i)
    have hc (i : ℕ) : 0 ≤ c i ∧ c i ≤ 1 :=
      ⟨sub_nonneg.mpr (hb _).2, sub_le_self _ (hb _).1⟩
    have hm (i : ℕ) (hi : i ≤ n) : b i + c (n-i) = 1 := by
      unfold c
      rw [Nat.sub_sub_self hi]
      ring
    obtain ⟨h1,h2⟩ := mirror_identity (leftTail s t) a N p (race_mirror s t N)
    obtain ⟨h3,h4⟩ := mirror_identity b c n q hm
    rw [← h2, ← h4]
    exact lower_cross (s-t*N) t (1-p) (1-q) N n a c ht
      (by linarith) (by linarith) (by linarith) (by linarith) hN hsize
      (.inr rfl) hc (by rw [h1,h3,h]) (by linarith only [h1,hz])

def downward_crossing_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x y : ℝ), Continuous f → x ≤ y → f x ≤ 0 →
    (∀ u ∈ Set.Icc x y, f u = 0 → ∃ d, d < 0 ∧ HasDerivAt f d u) → f y ≤ 0

theorem downward_crossing : downward_crossing_stmt := by
  intro f x y hf hxy hx hd
  by_contra! hy
  let S := Set.Icc x y ∩ {u | f u = 0}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hxy hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f x) (f y) from ⟨hx,hy.le⟩)
  obtain ⟨u,⟨hu,he⟩,hm⟩ := hs.exists_isGreatest ⟨z,hz,hz'⟩
  change f u = 0 at he
  have huy : u < y := lt_of_le_of_ne hu.2 (by intro e; rw [e] at he; linarith)
  obtain ⟨d,hd',hd''⟩ := hd u hu he
  have hlim := hd''.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd')
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < y-u :=
    (eventually_lt_nhds (sub_pos.mpr huy)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr',hr''⟩ := (hpos.and (hlt.and hlim)).exists
  change r⁻¹ • (f (u+r) - f u) < 0 at hr''
  rw [smul_eq_mul, he, sub_zero] at hr''
  have hneg : f (u+r) < 0 := by
    by_contra! hnon
    exact (not_le.mpr hr'') (mul_nonneg (inv_nonneg.mpr hr.le) hnon)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc (show u+r ≤ y by linarith) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (u+r)) (f y) from ⟨hneg.le,hy.le⟩)
  have hg : v ≤ u := hm (show v ∈ S from ⟨⟨by linarith [hu.1,hv.1],hv.2⟩,hv'⟩)
  linarith [hv.1]

def binomial_crossing_stmt : Prop :=
  ∀ (s t p x y : ℝ) (N n : ℕ) (b : ℕ → ℝ),
    3/8 ≤ t → 0 ≤ p → p+y ≤ 1 → 0 ≤ x → x ≤ y → y ≤ 1/4 → 0 < N →
    6250000*n ≤ N → (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
    experiment (leftTail s t) N (p+x) ≤ experiment b n (1/4+x) →
    experiment (leftTail s t) N (p+y) ≤ experiment b n (1/4+y)

theorem binomial_crossing : binomial_crossing_stmt := by
  intro s t p x y N n b ht hp hp' hx hy hz hN hsize hb h
  let A := experiment (leftTail s t) N
  let B := experiment b n
  let f := fun d => A (p+d) - B (1/4+d)
  have hA : Differentiable ℝ A := experiment_smooth _ _
  have hB : Differentiable ℝ B := experiment_smooth _ _
  have hf : Continuous f :=
    (hA.continuous.comp (continuous_const.add continuous_id)).sub
      (hB.continuous.comp (continuous_const.add continuous_id))
  refine sub_nonpos.mp (downward_crossing f x y hf hy (sub_nonpos.mpr h) ?_)
  intro u hu h0
  have ha : deriv A (p+u) < deriv B (1/4+u) :=
    crossing_slope s t (p+u) (1/4+u) N n b ht (by linarith [hu.1])
      (by linarith [hu.2]) (by linarith [hu.1]) (by linarith [hu.2])
      hN hsize hb (sub_eq_zero.mp h0)
  refine ⟨_, sub_neg.mpr ha, ?_⟩
  have hdA := (hA (p+u)).hasDerivAt.comp u ((hasDerivAt_id' u).const_add p)
  have hdB := (hB (1/4+u)).hasDerivAt.comp u ((hasDerivAt_id' u).const_add (1/4))
  rw [mul_one] at hdA hdB
  exact hdA.sub hdB

def strict_averages_stmt : Prop :=
  ∀ (a b : ℕ → ℝ) (p : ℝ) (n k : ℕ), 0 ≤ p → p ≤ 1 →
    (∀ i, a i < b i) → average a n p k < average b n p k

theorem strict_averages : strict_averages_stmt := by
  intro a b p n
  induction n with
  | zero => intro k _ _ h; exact h k
  | succ n ih =>
    intro k hp hq h
    have h1 := ih k hp hq h
    have h2 := ih (k+1) hp hq h
    simp only [average, mix]
    rcases hp.eq_or_lt with h0|h0
    · simpa [h0.symm] using h1
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hq))
        (mul_lt_mul_of_pos_left h2 h0)

def jitter (x : ℝ) (i : ℕ) : ℝ := max 0 (min 1 (x-i))

def transported_winner_stmt : Prop :=
  ∀ {I : Type}, ∀ (t p : ℝ) (N n : ℕ) (d x s : I → ℝ) (i j : I),
    3/8 ≤ t → 0 ≤ p → (∀ k, p+d k ≤ 1) → (∀ k, 0 ≤ d k ∧ d k ≤ 1/4) →
    0 < N → 6250000*n ≤ N →
    (∀ k, experiment (leftTail (s k) t) N (p+d k) =
      experiment (jitter (x k)) n (1/4+d k)) →
    (∀ k, x i ≤ x k) → (∀ k, k ≠ j → s j < s k) → d j ≤ d i

theorem transported_winner : transported_winner_stmt := by
  intro I t p N n d x s i j ht hp hq hd hN hsize he hi hj
  by_contra! h
  have hij : i ≠ j := by intro hij; rw [hij] at h; exact lt_irrefl _ h
  have h1 : experiment (leftTail (s j) t) N (p+d j) <
      experiment (leftTail (s i) t) N (p+d j) := by
    apply strict_averages _ _ _ _ _ (add_nonneg hp (hd j).1) (hq j)
    intro m
    unfold leftTail leftCDF
    exact sub_lt_sub_left (Real.exp_lt_exp.mpr
      (neg_lt_neg (Real.exp_lt_exp.mpr (sub_lt_sub_right (hj i hij) _)))) _
  have h2 := binomial_crossing (s i) t p (d i) (d j) N n (jitter (x i))
    ht hp (hq j) (hd i).1 h.le (hd j).2 hN hsize
    (fun k => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) (he i).le
  have h3 : experiment (jitter (x i)) n (1/4+d j) ≤
      experiment (jitter (x j)) n (1/4+d j) := by
    apply average_compare _ _ _ _ _ (by linarith [(hd j).1]) (by linarith [(hd j).2])
    intro k _ _
    exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right (hi j) _))
  exact (not_le.mpr h1) (h2.trans (h3.trans_eq (he j).symm))

/-! Summation over blocks of size 2 M, 4 M, … and the privacy lower bound. -/

def block_sum_stmt : Prop :=
  ∀ (r a err : ℕ → ℝ) (C M : ℝ) (J : ℕ), 0 ≤ C → 0 ≤ M → 0 ≤ r 0 →
    (∀ j < J, ∀ n : ℕ, n ≤ 2 * 2^j → a j ≤ C*r n + err j) →
    (∑ j ∈ range J, 4*M*(2:ℝ)^j*a j) ≤
      4*M*C*(∑ n ∈ range (2^J), r n) + ∑ j ∈ range J, 4*M*(2:ℝ)^j*err j

theorem block_sum : block_sum_stmt := by
  intro r a err C M J hc hm h0
  induction J with
  | zero =>
    intro _
    simp only [sum_range_zero, pow_zero, sum_range_one, add_zero]
    positivity
  | succ J ih =>
    intro h
    have prev := ih (fun j hj => h j (by omega))
    have h1 := sum_le_sum (s := range (2^J))
      (fun n hn => h J (Nat.lt_succ_self _) (2^J+n) (by have := mem_range.mp hn; omega))
    rw [sum_const, sum_add_distrib, sum_const, card_range, ← mul_sum] at h1
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    rw [sum_range_succ, sum_range_succ, show (2:ℕ)^(J+1) = 2^J+2^J by rw [pow_succ]; omega,
      sum_range_add]
    linarith only [prev,mul_le_mul_of_nonneg_left h1 hm]

def fast_decay_stmt : Prop :=
  ∀ x b : ℝ, 0 < x → 0 < b → x*Real.exp (-(b*x)) ≤ 4/(b^2*x)

theorem fast_decay : fast_decay_stmt := by
  intro x b hx hb
  have h1 : b*x/2 ≤ Real.exp (b*x/2) := by linarith [Real.add_one_le_exp (b*x/2)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [sq (Real.exp _), ← Real.exp_add, show b*x/2+b*x/2=b*x by ring] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [h2]

def decay_series_stmt : Prop :=
  ∀ (b M : ℝ) (J : ℕ), 0 < b → 0 < M →
    (∑ j ∈ range J, M*2^j*Real.exp (-(b*(M*2^j)))) ≤ 8/(b^2*M)

theorem decay_series : decay_series_stmt := by
  intro b M J hb hm
  let f := fun j : ℕ => 8/(b^2*(M*2^j))
  have h1 (j : ℕ) : M*2^j*Real.exp (-(b*(M*2^j))) ≤ f j - f (j+1) := by
    apply (fast_decay _ _ (by positivity) hb).trans_eq
    unfold f
    rw [pow_succ]
    field_simp
    ring
  have h2 := sum_le_sum (s := range J) (fun j _ => h1 j)
  rw [sum_range_sub'] at h2
  exact h2.trans ((sub_le_self _ (show 0 ≤ f J by unfold f; positivity)).trans_eq
    (by simp [f]))

def log_drop_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s x : I → ℝ) (e : ℝ),
    Real.log (Z s e) - Real.log (Z (fun i => s i + x i) e) ≤ e*risk (choice s e) x

theorem log_drop : log_drop_stmt := by
  intro I _ _ s x e
  let y := fun i => s i+x i
  let D := Real.log (Z s e) - Real.log (Z y e)
  have step (i : I) :
      (D+1)*choice s e i - e*(choice s e i*x i) ≤ choice y e i := by
    have h1 : choice s e i * Real.exp (D-e*x i) = choice y e i := by
      unfold choice D
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log (partition_pos _ _),
        Real.exp_log (partition_pos _ _)]
      have he : -(e*y i) = -(e*s i)-e*x i := by unfold y; ring
      rw [he, Real.exp_sub]
      have h0 := partition_pos s e
      have h2 := partition_pos y e
      field_simp
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (D-e*x i))
      ((choice_law s e).1.1 i)
    linarith only [h1,h2]
  have ht := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, (choice_law y e).1.2,
    (choice_law s e).1.2] at ht
  change D ≤ e*risk (choice s e) x
  unfold risk
  linarith only [ht]

def privacy_telescope_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s x : ℕ → I → ℝ) (T : ℕ) (e : ℝ),
    (∀ i, s 0 i = 0) → (∀ t < T, ∀ i, s (t+1) i = s t i + x t i) →
    Real.log (Fintype.card I) - Real.log (Z (s T) e) ≤
      e * (∑ t ∈ range T, risk (choice (s t) e) (x t))

theorem privacy_telescope : privacy_telescope_stmt := by
  intro I _ _ s x T e hz h
  have h1 (t : ℕ) (ht : t ∈ range T) :
      Real.log (Z (s t) e) - Real.log (Z (s (t+1)) e) ≤
      e * risk (choice (s t) e) (x t) := by
    rw [funext (h t (mem_range.mp ht))]
    exact log_drop _ _ _
  have h2 := sum_le_sum h1
  rw [sum_range_sub' (fun t => Real.log (Z (s t) e)), ← mul_sum] at h2
  have hc : Z (s 0) e = Fintype.card I := by simp [Z, hz]
  rwa [hc] at h2

/-! Fixed-profile lower bounds. -/

def second_moment_stmt : Prop :=
  ∀ u v d m : ℝ, 0 < m → m ≤ v → v ≤ 1/2 → |u-v| ≤ d →
    u^2/v + (1-u)^2/(1-v) ≤ Real.exp (2*d^2/m)

theorem second_moment : second_moment_stmt := by
  intro u v d m hm hv hv' hd
  have h0 := hm.trans_le hv
  have h1 : 0 < 1-v := by linarith
  have h2 : u^2/v+(1-u)^2/(1-v) = 1+(u-v)^2/(v*(1-v)) := by
    field_simp
    ring
  rw [h2, add_comm]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [add_le_add_iff_right, div_le_div_iff₀ (by positivity) hm]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hs
  have ht : m ≤ 2*v*(1-v) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hs hm.le, mul_le_mul_of_nonneg_left ht (sq_nonneg d)]

def rare_event_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (w r a : I → ℝ) (q B : ℝ),
    (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
    risk w a ≤ q → risk w (fun i => r i ^ 2) ≤ B →
    (risk w (fun i => r i * a i))^2 ≤ q * B

theorem rare_event : rare_event_stmt := by
  intro I _ w r a q B hw ha hq hb
  let p := risk w (fun i => r i*a i)
  let v := risk w a
  let b := risk w (fun i => r i^2)
  have hv : 0 ≤ v := sum_nonneg fun i _ => mul_nonneg (hw i) (ha i).1
  have hq' : 0 ≤ q := hv.trans hq
  have hs (t : ℝ) : 2*t*p ≤ b+t^2*v := by
    have h1 (i : I) : 2*t*(w i*(r i*a i)) ≤ w i*r i^2 + t^2*(w i*a i) := by
      have h2 := mul_nonneg (ha i).1 (sq_nonneg (r i-t))
      have h3 := mul_nonneg (sub_nonneg.mpr (ha i).2) (sq_nonneg (r i))
      linarith only [mul_nonneg (hw i) h2, mul_nonneg (hw i) h3]
    have h2 := sum_le_sum (s := univ) (fun i _ => h1 i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
    exact h2
  have h3 : p^2 ≤ v*b := by
    rcases hv.eq_or_lt with hh|hh
    · have hp : p = 0 := by
        have h1 (i : I) : w i * a i = 0 := by
          have h2 : w i * a i ≤ v :=
            single_le_sum (f := fun j => w j*a j)
              (fun j _ => mul_nonneg (hw j) (ha j).1) (mem_univ i)
          exact le_antisymm (h2.trans hh.ge) (mul_nonneg (hw i) (ha i).1)
        apply sum_eq_zero
        intro i _
        rw [mul_left_comm, h1, mul_zero]
      simp [hp,← hh]
    · have hl := hs (p/v)
      field_simp at hl
      linarith only [hl]
  have hb' : 0 ≤ b := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  exact h3.trans (mul_le_mul hq hb hb' hq')

def rank_price_stmt : Prop :=
  ∀ P T d m J : ℝ, 0 < m → 0 < J → 128*T*d^2 ≤ m*Real.log J →
    P^2 ≤ (1/J)*Real.exp (4*T*d^2/m) → P ≤ Real.exp (-31*Real.log J/64)

theorem rank_price : rank_price_stmt := by
  intro P T d m J hm hj ht hp
  have h1 : P^2 ≤ Real.exp (-31*Real.log J/64)^2 := by
    apply hp.trans
    rw [one_div, ← Real.exp_log hj, Real.log_exp, ← Real.exp_neg, ← Real.exp_add,
      sq (Real.exp _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    field_simp
    linarith only [ht]
  nlinarith [Real.exp_pos (-31*Real.log J/64)]

def useful_scales_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (use : ℕ → Prop) [DecidablePred use] (L : ℕ),
    0 ≤ a 0 → a L = 0 → (∀ k < L, 0 ≤ a (k+1)) →
    (∀ k < L, ¬use k → 4*a k ≤ a (k+1)) →
    3 * ∑ k ∈ range L, a k ≤ 4 * ∑ k ∈ range L, if use k then a k else 0

theorem useful_scales : useful_scales_stmt := by
  intro a use _ L h0 he h hu
  have hh (k : ℕ) (hk : k < L) :
      4*a k ≤ a (k+1) + 4*(if use k then a k else 0) := by
    split
    next => linarith only [h k hk]
    next hn => linarith only [hu k hk hn]
  have hr := sum_le_sum (s := range L) (fun k hk => hh k (mem_range.mp hk))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hr
  have ht := sum_range_sub a L
  rw [sum_sub_distrib, he] at ht
  linarith only [hr,ht,h0]

def geometric_charge_stmt : Prop :=
  ∀ (d : ℕ → ℝ) (x : ℝ) (L : ℕ), 0 ≤ x → (∀ k, 0 ≤ d k) →
    (∀ k, 16*d (k+1) = d k) →
    15*(∑ k ∈ range L, if d k/16 < x then d k else 0) ≤ 256*x

theorem geometric_charge : geometric_charge_stmt := by
  intro d x L hx hd h
  let F (k : ℕ) := min x (d k/16)
  have h1 (k : ℕ) : 15*(if d k/16 < x then d k else 0) ≤ 256*(F k - F (k+1)) := by
    unfold F
    have h2 : d (k+1) ≤ d k := by linarith [hd (k+1),h k]
    split
    next hh =>
      rw [min_eq_right hh.le, min_eq_right (by linarith : d (k+1)/16 ≤ x)]
      linarith [h k]
    next hh =>
      rw [min_eq_left (le_of_not_gt hh)]
      linarith [min_le_left x (d (k+1)/16)]
  have h2 := sum_le_sum (s := range L) (fun k _ => h1 k)
  rw [← mul_sum, ← mul_sum, sum_range_sub'] at h2
  linarith only [h2, show F 0 ≤ x from min_le_left _ _,
    show 0 ≤ F L from le_min hx (div_nonneg (hd _) (by norm_num))]

/-! A one-step proof of the partition bound. For r ≥ 0 use
r exp(-r) ≤ 1 - exp(-r). Negative r requires no tail estimate. -/

def Z_order_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (d : I → ℝ) (v u : ℝ),
    (∀ i, 0 ≤ d i) → v ≤ u → Z d u ≤ Z d v

theorem Z_order : Z_order_stmt := by
  intro I _ d v u hd h
  apply sum_le_sum
  intro i _
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (hd i)))

def partition_charge_stmt : Prop :=
  ∀ (r s w q : ℝ), 0 ≤ w → 0 ≤ q → 0 ≤ s → r ≤ s →
    w ≤ q * Real.exp (-r) → r*w ≤ q - q*Real.exp (-s)

theorem partition_charge : partition_charge_stmt := by
  intro r s w q hw hq hs hr h
  rcases le_total r 0 with h0|h0
  · have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    linarith only [mul_nonpos_of_nonpos_of_nonneg h0 hw, mul_le_mul_of_nonneg_left h1 hq]
  · have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) (Real.exp_pos (-r)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have h2 := Real.exp_le_exp.mpr (neg_le_neg hr)
    linarith only [mul_le_mul_of_nonneg_left h h0, mul_le_mul_of_nonneg_left h1 hq,
      mul_le_mul_of_nonneg_left h2 hq]

def partition_gap_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (d w : I → ℝ) (t a : ℝ),
    (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ 1 →
    0 ≤ t → 0 ≤ a → (∀ i, w i ≤ Real.exp (a-3*t*d i/4) / Z d (2*t)) →
    t * risk w d ≤ 8 * (a + Real.log (Z d (t/2)) - Real.log (Z d (2*t)))

theorem partition_gap : partition_gap_stmt := by
  intro I _ _ d w t a hd hw hsum ht ha h
  let A := Z d (t/2)
  let B := Z d (2*t)
  have hA : 0 < A := partition_pos _ _
  have hB : 0 < B := partition_pos _ _
  have hAB : B ≤ A := Z_order d _ _ hd (by linarith)
  let D := a + Real.log A - Real.log B
  have hD : 0 ≤ D := by unfold D; linarith [Real.log_le_log hB hAB]
  let q := choice d (t/2)
  have hq : law q := (choice_law _ _).1
  have charge (i : I) : t/4*(w i*d i)-D*w i ≤ q i - (B/A)*choice d (2*t) i := by
    let r := t*d i/4-D
    let s := 3*t*d i/2
    have h1 : Real.exp (a-3*t*d i/4) / B = q i * Real.exp (-r) := by
      change _ = Real.exp (-(t/2*d i))/A * Real.exp (-r)
      rw [show -r = (Real.log A - Real.log B) + (a-t*d i/4) by unfold r D; ring,
        Real.exp_add, Real.exp_sub (Real.log A) (Real.log B), Real.exp_log hA, Real.exp_log hB,
        show a-3*t*d i/4 = -(t/2*d i)+(a-t*d i/4) by ring, Real.exp_add]
      field_simp
    have h2 : q i * Real.exp (-s) = (B/A)*choice d (2*t) i := by
      change Real.exp (-(t/2*d i))/A * Real.exp (-s) = (B/A)*(Real.exp (-(2*t*d i))/B)
      rw [show -(2*t*d i) = -(t/2*d i)+(-s) by unfold s; ring, Real.exp_add]
      field_simp
    have hx := mul_nonneg ht (hd i)
    have h3 := partition_charge r s (w i) (q i) (hw i) (hq.1 i)
      (by unfold s; linarith) (by unfold s r; linarith) ((h i).trans_eq h1)
    rw [← h2]
    unfold r at h3
    linarith only [h3]
  have hs := sum_le_sum (s := univ) (fun i _ => charge i)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hq.2,
    (choice_law _ _).1.2] at hs
  have hlog := Real.log_le_sub_one_of_pos (div_pos hB hA)
  rw [Real.log_div hB.ne' hA.ne'] at hlog
  change t*risk w d ≤ 8*D
  unfold risk
  have hw' := mul_le_mul_of_nonneg_left hsum hD
  unfold D at hs hw' ⊢
  linarith only [hs,hlog,hw',ha]

def two_step_budget_stmt : Prop :=
  ∀ (F : ℕ → ℝ) (J : ℕ),
    ∑ j ∈ range J, (F j - F (j+2)) = F 0 + F 1 - F J - F (J+1)

theorem two_step_budget : two_step_budget_stmt := by
  intro F J
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; ring

def log_budget_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (d : I → ℝ) (b : ℝ) (J : ℕ) (i : I),
    0 ≤ b → d i = 0 → (∀ j, 0 ≤ d j) →
    (∑ j ∈ range J, (Real.log (Z d (b*2^j/2)) - Real.log (Z d (2*(b*2^j))))) ≤
      2*Real.log (Fintype.card I)

theorem log_budget : log_budget_stmt := by
  intro I _ d b J i hb hi hd
  let F (j : ℕ) := Real.log (Z d (b*2^j/2))
  have hl (j : ℕ) : 0 ≤ F j := by
    apply Real.log_nonneg
    have h1 := single_le_sum (s := univ) (f := fun k => Real.exp (-(b*2^j/2*d k)))
      (fun k _ => (Real.exp_pos _).le) (mem_univ i)
    simpa [Z,hi] using h1
  have hu (j : ℕ) : F j ≤ Real.log (Fintype.card I) := by
    letI : Nonempty I := ⟨i⟩
    have hh := Real.log_le_log (partition_pos _ _)
      (Z_order d 0 (b*2^j/2) hd (by positivity))
    have hz : Z d 0 = Fintype.card I := by simp [Z]
    rwa [hz] at hh
  have ht (j : ℕ) : Real.log (Z d (2*(b*2^j))) = F (j+2) := by
    unfold F
    rw [pow_add]
    ring_nf
  simp_rw [ht]
  change (∑ j ∈ range J, (F j - F (j+2))) ≤ _
  rw [two_step_budget]
  linarith only [hu 0, hu 1, hl J, hl (J+1)]

def empirical_weights_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s d : I → ℝ) (t u : ℝ),
    (∀ i, 0 ≤ d i) → 0 ≤ t → (∀ i, |s i-t*d i| ≤ t*d i/4+u) →
    ∀ i, choice s 1 i ≤ Real.exp (2*u-3*t*d i/4) / Z d (2*t)

theorem empirical_weights : empirical_weights_stmt := by
  intro I _ _ s d t u hd ht h i
  unfold choice
  rw [div_le_div_iff₀ (partition_pos _ _) (partition_pos _ _)]
  unfold Z
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [(abs_le.mp (h i)).1, (abs_le.mp (h j)).2, mul_nonneg ht (hd j)]

def empirical_cost_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (d : I → ℝ) (b : ℝ) (J : ℕ) (i : I)
      (s : ℕ → I → ℝ) (u : ℕ → ℝ), 0 ≤ b → d i = 0 → (∀ k, 0 ≤ d k) →
    (∀ j < J, 0 ≤ u j) →
    (∀ j < J, ∀ k, |s j k - b*2^j*d k| ≤ b*2^j*d k/4 + u j) →
    (∑ j ∈ range J, b*2^j*risk (choice (s j) 1) d) ≤
      16 * (Real.log (Fintype.card I) + ∑ j ∈ range J, u j)

theorem empirical_cost : empirical_cost_stmt := by
  intro I _ d b J i s u hb hi hd hu h
  letI : Nonempty I := ⟨i⟩
  let H (j : ℕ) := Real.log (Z d (b*2^j/2)) - Real.log (Z d (2*(b*2^j)))
  have h1 (j : ℕ) (hj : j ∈ range J) :
      b*2^j*risk (choice (s j) 1) d ≤ 16*u j + 8*H j := by
    have hm := mem_range.mp hj
    have ht : 0 ≤ b*2^j := by positivity
    have hq := (choice_law (s j) 1).1
    have hw := empirical_weights (s j) d _ _ hd ht (h j hm)
    have hh := partition_gap _ _ _ _ hd hq.1 hq.2.le ht (by linarith [hu j hm]) hw
    unfold H
    linarith only [hh]
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
  unfold H at h2
  linarith only [h2,log_budget d b J i hb hi hd]

def penalty (b r N x : ℝ) := b*x+(r-b)*max 0 (x-N/4)

def penalty_bound_stmt : Prop :=
  ∀ b r N x y : ℝ, 0 ≤ b → b ≤ r → x-y ≤ 2 →
    penalty b r N x - penalty b r N y ≤ 2*r

theorem penalty_bound : penalty_bound_stmt := by
  intro b r N x y hb hr h
  have he : max 0 (x-N/4) ≤ max 0 (y-N/4) + 2 :=
    max_le (by linarith [le_max_left (0:ℝ) (y-N/4)])
      (by linarith [le_max_right (0:ℝ) (y-N/4)])
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left h hb]

def switched_private_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s z : I → ℝ) (i j : I) (b r N : ℝ),
    0 ≤ b → b ≤ r → (∀ k, s i ≤ s k) → (∀ k, z j ≤ z k) →
    (∀ k, |s k - z k| ≤ 1) → ∀ k,
      choice (fun l => penalty b r N (s l - s i)) 1 k ≤
        Real.exp (4*r)*choice (fun l => penalty b r N (z l - z j)) 1 k

theorem switched_private : switched_private_stmt := by
  intro I _ _ s z i j b r N hb hr hs hz h k
  let a l := penalty b r N (s l - s i)
  let c l := penalty b r N (z l - z j)
  have h1 (l : I) : a l - c l ≤ 2*r :=
    penalty_bound _ _ _ _ _ hb hr (by linarith [(abs_le.mp (h l)).2,(abs_le.mp (h i)).1,hz i])
  have h2 : c k - a k ≤ 2*r :=
    penalty_bound _ _ _ _ _ hb hr (by linarith [(abs_le.mp (h k)).1,(abs_le.mp (h j)).2,hs j])
  change choice a 1 k ≤ Real.exp (4*r)*choice c 1 k
  unfold choice
  rw [← mul_div_assoc, div_le_div_iff₀ (partition_pos _ _) (partition_pos _ _)]
  unfold Z
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro l _
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h1 l,h2]

def switched_tail_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (s : I → ℝ) (i k : I) (b r N : ℝ),
    0 ≤ N → 0 ≤ b → b ≤ r → 2*N/3 ≤ s k-s i →
    choice (fun l => penalty b r N (s l - s i)) 1 k ≤ Real.exp (-(5*r*N/12))

theorem switched_tail : switched_tail_stmt := by
  intro I _ s i k b r N hN hb hr hk
  let a l := penalty b r N (s l - s i)
  have hi : a i = 0 := by
    simp [a,penalty, max_eq_left (show - (N/4) ≤ 0 by linarith)]
  have hz : 1 ≤ Z a 1 := by
    have h1 := single_le_sum (s := univ) (f := fun j => Real.exp (-(1*a j)))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
    simpa [hi,Z] using h1
  have hd : 5*r*N/12 ≤ a k := by
    unfold a penalty
    rw [max_eq_right (by linarith : 0 ≤ s k-s i-N/4)]
    linarith only [mul_le_mul_of_nonneg_left hk (hb.trans hr), mul_nonneg hb hN]
  change choice a 1 k ≤ _
  apply (div_le_self (Real.exp_pos _).le hz).trans
  exact Real.exp_le_exp.mpr (by linarith)

def variance_price_stmt : Prop :=
  ∀ b p m d q : ℝ, 0 ≤ b → b ≤ 1/128 → 0 ≤ m → p ≤ 4*m → m ≤ d → 0 ≤ q →
    -b*(d-q)+b^2*(2*p+d+q) ≤ -(3*b*d/4) + 2*b*q

theorem variance_price : variance_price_stmt := by
  intro b p m d q hb hb' hm hp hd hq
  have h1 : 2*p+d+q ≤ 9*d+q := by linarith
  have h2 : b^2 ≤ b/128 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg b),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9*d+q by linarith),
    mul_nonneg hb (hm.trans hd),mul_nonneg hb hq]

def exp_quadratic_stmt : Prop :=
  ∀ x : ℝ, |x| ≤ 1 → Real.exp x ≤ 1+x+x^2

theorem exp_quadratic : exp_quadratic_stmt := by
  intro x hx
  have ht := (abs_le.mp (Real.exp_bound hx (by norm_num : 0 < 2))).2
  norm_num [sum_range_succ, Nat.factorial, sq_abs] at ht
  linarith [sq_nonneg x]

/-! The two-action replacement test. Here c is the reciprocal scale.
The formulas use the survival of the difference of two independent noises. -/

def lapTail (c x : ℝ) := (2+c*x)/4 * Real.exp (-(c*x))
def expTail (c x : ℝ) := Real.exp (-(c*x))/2

def two_records_stmt : Prop :=
  ∀ c : ℝ, 0 < c →
    Real.exp c * lapTail c 2 < lapTail c 0 ∧
    Real.exp c * expTail c 2 < expTail c 0

theorem two_records : two_records_stmt := by
  intro c hc
  have h1 := Real.add_one_lt_exp hc.ne'
  have h2 : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  have h3 : Real.exp c * Real.exp (-(c*2)) = (Real.exp c)⁻¹ := by
    rw [← Real.exp_add, show c + -(c*2) = -c by ring, Real.exp_neg]
  unfold lapTail expTail
  rw [mul_zero, neg_zero, Real.exp_zero, mul_left_comm, h3, ← mul_div_assoc, h3]
  constructor
  · rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  · rw [inv_eq_one_div, div_lt_iff₀ (by norm_num), div_lt_iff₀ (Real.exp_pos _)]
    linarith

def exponential_ratio_stmt : Prop :=
  ∀ c x : ℝ, expTail c x = Real.exp (2*c) * expTail c (x+2)

theorem exponential_ratio : exponential_ratio_stmt := by
  intro c x
  unfold expTail
  rw [← mul_div_assoc, ← Real.exp_add, show 2*c + -(c*(x+2)) = -(c*x) by ring]

def sharp_scale_stmt : Prop :=
  ∀ c e : ℝ, 0 < c →
    ((∀ x : ℝ, 0 ≤ x → lapTail c x ≤ Real.exp e * lapTail c (x+2)) ↔ 2*c ≤ e)

theorem sharp_scale : sharp_scale_stmt := by
  intro c e hc
  have he (x : ℝ) : lapTail c (x+2) = (2+c*(x+2))/4 * (Real.exp (-(c*x))/Real.exp (2*c)) := by
    unfold lapTail
    rw [← Real.exp_sub, show -(c*x)-2*c = -(c*(x+2)) by ring]
  constructor
  · intro h
    by_contra! hn
    have hpos : 0 < Real.exp (2*c) - Real.exp e := sub_pos.mpr (Real.exp_lt_exp.mpr hn)
    let x := 2*Real.exp e/(Real.exp (2*c)-Real.exp e)
    have hx : 0 ≤ x := by unfold x; positivity
    have h1 := h x hx
    rw [he] at h1
    unfold lapTail at h1
    rw [← mul_assoc, ← mul_div_assoc (Real.exp e * ((2+c*(x+2))/4)) _ (Real.exp (2*c)),
      le_div_iff₀ (Real.exp_pos _)] at h1
    have h2 : (2+c*x)*Real.exp (2*c) ≤ (2+c*(x+2))*Real.exp e := by
      apply le_of_mul_le_mul_left _ (Real.exp_pos (-(c*x)))
      linarith only [h1]
    have hh : x*(Real.exp (2*c)-Real.exp e) = 2*Real.exp e := div_mul_cancel₀ _ hpos.ne'
    linarith only [hpos,h2,congrArg (fun u : ℝ => c*u) hh]
  · intro h x hx
    have hp : 0 ≤ lapTail c (x+2) := by unfold lapTail; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hp)
    rw [he]
    have h1 : Real.exp (2*c) * ((2+c*(x+2))/4 * (Real.exp (-(c*x))/Real.exp (2*c))) =
        (2+c*(x+2))/4 * Real.exp (-(c*x)) := by field_simp
    rw [h1]
    unfold lapTail
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

def peak {I : Type} [Fintype I] [Nonempty I] (u d : I → ℝ) (t : ℝ) :=
  univ.sup' univ_nonempty (fun i => u i - t*d i)

def peak_order_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (u d : I → ℝ) (s t : ℝ),
    (∀ i, 0 ≤ d i) → s ≤ t → peak u d t ≤ peak u d s

theorem peak_order : peak_order_stmt := by
  intro I _ _ u d s t hd h
  apply sup'_le
  intro k hk
  apply le_trans _ (le_sup' (fun i => u i-s*d i) hk)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h (hd k)) _

def perturbation_step_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (u d s : I → ℝ) (N v : ℝ) (j : I),
    0 ≤ N → (∀ i, 0 ≤ d i) → (∀ i, u i - s i ≤ u j - s j) →
    (∀ i, |s i - N*d i| ≤ N*d i/8 + v) →
    3/8*N*d j ≤ peak u d (N/2) - peak u d (2*N) + 2*v

theorem perturbation_step : perturbation_step_stmt := by
  intro I _ _ u d s N v j hN hd hw he
  have hj : u j - N/2*d j ≤ peak u d (N/2) :=
    le_sup' (fun i => u i-N/2*d i) (mem_univ j)
  have h1 : peak u d (2*N) ≤ u j-7/8*N*d j + 2*v := by
    apply sup'_le
    intro i _
    linarith only [(abs_le.mp (he i)).2, (abs_le.mp (he j)).1,
      hw i, mul_nonneg hN (hd i)]
  linarith only [hj,h1]

def perturbation_path_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (u d : I → ℝ) (s : ℕ → I → ℝ)
      (v : ℕ → ℝ) (w : ℕ → I) (J : ℕ) (o : I), d o = 0 → (∀ i, 0 ≤ d i) →
    (∀ k < J, ∀ i, u i - s k i ≤ u (w k) - s k (w k)) →
    (∀ k < J, ∀ i, |s k i - 2^k*d i| ≤ 2^k*d i/8 + v k) →
    (3/8) * (∑ k ∈ range J, (2:ℝ)^k*d (w k)) ≤
      2*(peak u d 0 - u o) + 2 * ∑ k ∈ range J, v k

theorem perturbation_path : perturbation_path_stmt := by
  intro I _ _ u d s v w J o ho hd hw he
  let F k := peak u d (2^(k:ℕ)/2)
  have hlo (k : ℕ) : u o ≤ F k := by
    have h1 := le_sup' (s := univ) (fun i => u i-2^k/2*d i) (mem_univ o)
    simpa [F,peak,ho] using h1
  have hhi (k : ℕ) : F k ≤ peak u d 0 := peak_order u d 0 _ hd (by positivity)
  have step (k : ℕ) (hk : k ∈ range J) :
      (3/8)*((2:ℝ)^k*d (w k)) ≤ (F k-F (k+2)) + 2*v k := by
    have h1 := perturbation_step u d (s k) (2^k) (v k) (w k) (by positivity)
      hd (hw k (mem_range.mp hk)) (he k (mem_range.mp hk))
    unfold F
    rw [show (2:ℝ)^(k+2)/2 = 2*2^k by rw [pow_add]; ring]
    linarith only [h1]
  have h := sum_le_sum step
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, two_step_budget] at h
  linarith only [h,hlo J,hlo (J+1),hhi 0,hhi 1]

/-! Comparison of winner distributions after conditioning on the maximum.
The order is the order of the scores' penalties, not of the true gaps. -/

def reverseRate (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else Real.exp (-x) / (2-Real.exp (-x))

def charge (a t : ℝ) := 2 * Real.exp (max 0 (-(a*t)))

def reverse_bounds_stmt : Prop :=
  ∀ x : ℝ, 0 < reverseRate x ∧ reverseRate x ≤ Real.exp (-(max 0 x)) ∧
    Real.exp (-(max 0 x)) ≤ 2*reverseRate x

theorem reverse_bounds : reverse_bounds_stmt := by
  intro x
  by_cases h : x ≤ 0
  · simp [reverseRate,h]
  · rw [reverseRate, if_neg h, max_eq_right (le_of_not_ge h)]
    have hp := Real.exp_pos (-x)
    have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_not_ge h))
    have hd : 0 < 2-Real.exp (-x) := by linarith
    refine ⟨div_pos hp hd, ?_, ?_⟩
    · rw [div_le_iff₀ hd]
      nlinarith
    · rw [← mul_div_assoc, le_div_iff₀ hd]
      nlinarith [sq_nonneg (Real.exp (-x))]

def level_cost_stmt : Prop :=
  ∀ t x y a : ℝ, 0 ≤ y → y ≤ x → 0 ≤ a → a ≤ 1 →
    -(max 0 (t+x)) + -(a*y) ≤ max 0 (-(a*t)) + -(max 0 (t+y)) + -(a*x)

theorem level_cost : level_cost_stmt := by
  intro t x y a hy h ha ha'
  rcases le_total 0 (t+y) with hh|hh
  · rw [max_eq_right hh, max_eq_right (by linarith : 0 ≤ t+x)]
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha'),
      le_max_left (0:ℝ) (-(a*t))]
  · rw [max_eq_left hh]
    have h1 : a*(t+x) ≤ max 0 (t+x) := by
      rcases le_total 0 (t+x) with h0|h0
      · exact (mul_le_of_le_one_left h0 ha').trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos ha h0).trans (le_max_left _ _)
    linarith only [h1,mul_nonneg ha hy,le_max_right (0:ℝ) (-(a*t))]

def laplace_comparison_stmt : Prop :=
  ∀ t x y a : ℝ, 0 ≤ y → y ≤ x → 0 ≤ a → a ≤ 1 →
    reverseRate (t+x) * Real.exp (-(a*y)) ≤
      charge a t * (reverseRate (t+y)*Real.exp (-(a*x)))

theorem laplace_comparison : laplace_comparison_stmt := by
  intro t x y a hy h ha ha'
  have h0 := Real.exp_le_exp.mpr (level_cost t x y a hy h ha ha')
  rw [Real.exp_add, Real.exp_add, Real.exp_add] at h0
  have h1 := (reverse_bounds (t+x)).2.1
  have h2 := (reverse_bounds (t+y)).2.2
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(a*y))).le
  have h4 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (max 0 (-(a*t)))).le)
    (Real.exp_pos (-(a*x))).le
  unfold charge
  linarith only [h0,h3,h4]

def matched_order_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (p w s g : I → ℝ) (C : ℝ), law p → law w →
    1 ≤ C → (∀ i, 0 ≤ g i) → (∀ i j, s i ≤ s j → g i ≤ g j) →
    (∀ i j, s j ≤ s i → p i*w j ≤ C*(p j*w i)) → risk p g ≤ C*risk w g

theorem matched_order : matched_order_stmt := by
  intro I _ p w s g C hp hw hC hg ho h
  have he (i j : I) (hh : s j ≤ s i) :
      p i*g i*w j + w i*(p j*g j) ≤ C*(w i*g i*p j + p i*(w j*g j)) := by
    have h1 := mul_le_mul_of_nonneg_right (h i j hh) (sub_nonneg.mpr (ho j i hh))
    have h2 := mul_nonneg (sub_nonneg.mpr hC)
      (mul_nonneg (add_nonneg (mul_nonneg (hp.1 i) (hw.1 j))
        (mul_nonneg (hp.1 j) (hw.1 i))) (hg j))
    linarith only [h1,h2]
  have h1 (i j : I) :
      p i*g i*w j + w i*(p j*g j) ≤ C*(w i*g i*p j + p i*(w j*g j)) := by
    rcases le_total (s j) (s i) with hh|hh
    · exact he i j hh
    · linarith only [he j i hh]
  have h2 := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h1 i j))
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hp.2, hw.2] at h2
  unfold risk
  linarith only [h2]

def laplace_winner_stmt : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I], ∀ (s g : I → ℝ) (a t : ℝ),
    (∀ i, 0 ≤ s i) → (∀ i, 0 ≤ g i) → (∀ i j, s i ≤ s j → g i ≤ g j) →
    0 ≤ a → a ≤ 1 →
    let p := fun i => reverseRate (t+s i) / ∑ j, reverseRate (t+s j)
    law p ∧ risk p g ≤ charge a t * risk (choice s a) g

theorem laplace_winner : laplace_winner_stmt := by
  intro I _ _ s g a t hs hg ho ha ha'
  let H := ∑ i, reverseRate (t+s i)
  let p := fun i => reverseRate (t+s i)/H
  have hH : 0 < H := sum_pos (fun i _ => (reverse_bounds _).1) univ_nonempty
  have hp : law p := by
    refine ⟨fun i => div_nonneg (reverse_bounds _).1.le hH.le, ?_⟩
    simp only [p,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hH.ne'
  have hc : 1 ≤ charge a t := by
    unfold charge
    linarith only [Real.one_le_exp_iff.mpr (le_max_left (0:ℝ) (-(a*t)))]
  refine ⟨hp, matched_order p _ s g _ hp (choice_law _ _).1 hc hg ho ?_⟩
  intro i j h
  have h1 := laplace_comparison t (s i) (s j) a (hs j) h ha ha'
  have hZ := partition_pos s a
  unfold p choice
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 (mul_nonneg hH.le hZ.le)

def scaled_cut_stmt : Prop :=
  ∀ N n k u v e : ℝ, 0 < N → 0 ≤ n → 256*n ≤ N → k ≤ 7*N/8+3*n →
    1 ≤ e → 0 ≤ u → 0 ≤ v → u ≤ n → 3*n ≤ v →
    n/(N-k) ≤ 1/8 ∧ 9/7 < Real.exp (3*e/8) ∧ e*u ≤ 3*e/8*v

theorem scaled_cut : scaled_cut_stmt := by
  intro N n k u v e hN hn hs hk he _ _ hu hv
  have h : 0 < N-k := by linarith
  refine ⟨(div_le_iff₀ h).mpr (by linarith),?_,?_⟩
  · linarith [Real.add_one_le_exp (3*e/8)]
  · have h1 : u ≤ 3*v/8 := by linarith
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ e by linarith)]

def exponential_comparison_stmt : Prop :=
  ∀ Z z M : ℝ, 0 < Z → 0 < z → z ≤ 1 → 0 ≤ M → M ≤ 1 →
    (Z-z)*M ≤ 1 → z*M ≤ 2*(z/Z)

theorem exponential_comparison : exponential_comparison_stmt := by
  intro Z z M hZ hz hz' hm hm' h
  have h1 : Z*M ≤ 2 := by linarith only [h, mul_le_mul hz' hm' hm zero_le_one]
  rw [← mul_div_assoc, le_div_iff₀ hZ]
  linarith only [mul_le_mul_of_nonneg_left h1 hz.le]

/-! Saturation at a deterministic optimum. The survival of a zero count is
(1 - gap)^t. These estimates isolate its cost from the privacy term. -/

def survival {I : Type} [Fintype I] (d : I → ℝ) (t : ℕ) :=
  ∑ i, (1-d i)^t

def survival_difference_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (d : I → ℝ) (t : ℕ),
    (∑ i, d i*(1-d i)^t) = survival d t - survival d (t+1)

theorem survival_difference : survival_difference_stmt := by
  intro I _ d t
  unfold survival
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

def saturation_floor_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (d : I → ℝ) (o : I) (t : ℕ),
    d o = 0 → (∀ i, 0 ≤ d i ∧ d i ≤ 7/8) →
    1 ≤ survival d t ∧
      Real.log (survival d t) - Real.log (survival d (t+1)) ≤
        16*((∑ i, d i*(1-d i)^t) / (2*survival d t))

theorem saturation_floor : saturation_floor_stmt := by
  intro I _ d o t ho hd
  let A := survival d t
  let B := survival d (t+1)
  have hp (i : I) : 0 ≤ 1-d i := by linarith [(hd i).2]
  have ha : 1 ≤ A := by
    have hu := single_le_sum (s := univ) (f := fun i => (1-d i)^t)
      (fun i _ => pow_nonneg (hp i) t) (mem_univ o)
    simpa [A,survival,ho] using hu
  have hb : A ≤ 8*B := by
    unfold A B survival
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (hd i).2 (pow_nonneg (hp i) t)]
  have hab : B ≤ A := by
    unfold B A survival
    apply sum_le_sum
    intro i _
    rw [pow_succ]
    linarith only [mul_nonneg (hd i).1 (pow_nonneg (hp i) t)]
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  refine ⟨ha,?_⟩
  rw [survival_difference]
  change Real.log A - Real.log B ≤ 16*((A-B)/(2*A))
  rw [← Real.log_div hA.ne' hB.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hA hB)).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hab)]

def perfect_profile_stmt : Prop :=
  ∀ {I : Type} [Fintype I], ∀ (d : I → ℝ) (o : I) (t : ℕ), d o = 0 →
    (∀ i, i ≠ o → d i = 1) → 0 < t → survival d t = 1

theorem perfect_profile : perfect_profile_stmt := by
  intro I _ d o t ho h ht
  unfold survival
  rw [sum_eq_single o]
  · simp [ho]
  · intro j _ hj
    simp [h j hj, zero_pow ht.ne']
  · intro h0
    exact (h0 (mem_univ o)).elim

def retained_ranks_stmt : Prop :=
  ∀ (K J r : ℝ), 0 < J → 1 ≤ r → r^4 = K → 4*J^2 < K → 1 ≤ J →
    J ≤ 2*(K-J)/r

theorem retained_ranks : retained_ranks_stmt := by
  intro K J r hj hr he hk hj1
  have hu : J ≤ K/4 := by nlinarith
  have hv : 2*J < r^2 := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (sq_nonneg r) h 2
    nlinarith
  have hw : r ≤ r^2 := by nlinarith
  rw [le_div_iff₀ (by linarith : 0 < r)]
  have hx := mul_le_mul hw hv.le (by linarith) (sq_nonneg _)
  linarith only [hx,he,hu,show 0 < K by nlinarith]

end

end PrivateExperts

-- Public statement comparisons and dependency reports.
example : PrivateExperts.partition_pos_stmt := PrivateExperts.partition_pos
#print axioms PrivateExperts.partition_pos
example : PrivateExperts.choice_law_stmt := PrivateExperts.choice_law
#print axioms PrivateExperts.choice_law
example : PrivateExperts.tilted_ratio_stmt := PrivateExperts.tilted_ratio
#print axioms PrivateExperts.tilted_ratio
example : PrivateExperts.choice_private_stmt := PrivateExperts.choice_private
#print axioms PrivateExperts.choice_private
example : PrivateExperts.single_block_stmt := PrivateExperts.single_block
#print axioms PrivateExperts.single_block
example : PrivateExperts.private_mixture_stmt := PrivateExperts.private_mixture
#print axioms PrivateExperts.private_mixture
example : PrivateExperts.likelihood_order_stmt := PrivateExperts.likelihood_order
#print axioms PrivateExperts.likelihood_order
example : PrivateExperts.pair_posterior_stmt := PrivateExperts.pair_posterior
#print axioms PrivateExperts.pair_posterior
example : PrivateExperts.cross_order_stmt := PrivateExperts.cross_order
#print axioms PrivateExperts.cross_order
example : PrivateExperts.swap_bayes_stmt := PrivateExperts.swap_bayes
#print axioms PrivateExperts.swap_bayes
example : PrivateExperts.group_bound_stmt := PrivateExperts.group_bound
#print axioms PrivateExperts.group_bound
example : PrivateExperts.exchange_rows_stmt := PrivateExperts.exchange_rows
#print axioms PrivateExperts.exchange_rows
example : PrivateExperts.pair_transport_stmt := PrivateExperts.pair_transport
#print axioms PrivateExperts.pair_transport
example : PrivateExperts.orbit_private_stmt := PrivateExperts.orbit_private
#print axioms PrivateExperts.orbit_private
example : PrivateExperts.colder_better_stmt := PrivateExperts.colder_better
#print axioms PrivateExperts.colder_better
example : PrivateExperts.subsample_stmt := PrivateExperts.subsample
#print axioms PrivateExperts.subsample
example : PrivateExperts.amplification_budget_stmt := PrivateExperts.amplification_budget
#print axioms PrivateExperts.amplification_budget
example : PrivateExperts.miss_budget_stmt := PrivateExperts.miss_budget
#print axioms PrivateExperts.miss_budget
example : PrivateExperts.flip_update_stmt := PrivateExperts.flip_update
#print axioms PrivateExperts.flip_update
example : PrivateExperts.flip_path_stmt := PrivateExperts.flip_path
#print axioms PrivateExperts.flip_path
example : PrivateExperts.distant_counts_stmt := PrivateExperts.distant_counts
#print axioms PrivateExperts.distant_counts
example : PrivateExperts.tail_mass_stmt := PrivateExperts.tail_mass
#print axioms PrivateExperts.tail_mass
example : PrivateExperts.tail_risk_stmt := PrivateExperts.tail_risk
#print axioms PrivateExperts.tail_risk
example : PrivateExperts.mix_pos_stmt := PrivateExperts.mix_pos
#print axioms PrivateExperts.mix_pos
example : PrivateExperts.ratio_chain_stmt := PrivateExperts.ratio_chain
#print axioms PrivateExperts.ratio_chain
example : PrivateExperts.ratio_mixing_stmt := PrivateExperts.ratio_mixing
#print axioms PrivateExperts.ratio_mixing
example : PrivateExperts.average_shape_stmt := PrivateExperts.average_shape
#print axioms PrivateExperts.average_shape
example : PrivateExperts.average_order_stmt := PrivateExperts.average_order
#print axioms PrivateExperts.average_order
example : PrivateExperts.binomial_derivative_stmt := PrivateExperts.binomial_derivative
#print axioms PrivateExperts.binomial_derivative
example : PrivateExperts.slope_order_stmt := PrivateExperts.slope_order
#print axioms PrivateExperts.slope_order
example : PrivateExperts.slope_integral_stmt := PrivateExperts.slope_integral
#print axioms PrivateExperts.slope_integral
example : PrivateExperts.average_const_stmt := PrivateExperts.average_const
#print axioms PrivateExperts.average_const
example : PrivateExperts.average_linear_stmt := PrivateExperts.average_linear
#print axioms PrivateExperts.average_linear
example : PrivateExperts.average_compare_stmt := PrivateExperts.average_compare
#print axioms PrivateExperts.average_compare
example : PrivateExperts.increment_average_stmt := PrivateExperts.increment_average
#print axioms PrivateExperts.increment_average
example : PrivateExperts.tilt_covariance_stmt := PrivateExperts.tilt_covariance
#print axioms PrivateExperts.tilt_covariance
example : PrivateExperts.average_square_stmt := PrivateExperts.average_square
#print axioms PrivateExperts.average_square
example : PrivateExperts.weighted_shift_stmt := PrivateExperts.weighted_shift
#print axioms PrivateExperts.weighted_shift
example : PrivateExperts.mean_shift_stmt := PrivateExperts.mean_shift
#print axioms PrivateExperts.mean_shift
example : PrivateExperts.excursion_stmt := PrivateExperts.excursion
#print axioms PrivateExperts.excursion
example : PrivateExperts.low_mass_stmt := PrivateExperts.low_mass
#print axioms PrivateExperts.low_mass
example : PrivateExperts.locate_plateau_stmt := PrivateExperts.locate_plateau
#print axioms PrivateExperts.locate_plateau
example : PrivateExperts.shifted_plateau_stmt := PrivateExperts.shifted_plateau
#print axioms PrivateExperts.shifted_plateau
example : PrivateExperts.plateau_displacement_stmt := PrivateExperts.plateau_displacement
#print axioms PrivateExperts.plateau_displacement
example : PrivateExperts.tail_algebra_stmt := PrivateExperts.tail_algebra
#print axioms PrivateExperts.tail_algebra
example : PrivateExperts.sharp_slope_stmt := PrivateExperts.sharp_slope
#print axioms PrivateExperts.sharp_slope
example : PrivateExperts.race_derivative_stmt := PrivateExperts.race_derivative
#print axioms PrivateExperts.race_derivative
example : PrivateExperts.race_slope_stmt := PrivateExperts.race_slope
#print axioms PrivateExperts.race_slope
example : PrivateExperts.race_concavity_stmt := PrivateExperts.race_concavity
#print axioms PrivateExperts.race_concavity
example : PrivateExperts.race_drop_stmt := PrivateExperts.race_drop
#print axioms PrivateExperts.race_drop
example : PrivateExperts.race_neighbors_stmt := PrivateExperts.race_neighbors
#print axioms PrivateExperts.race_neighbors
example : PrivateExperts.left_conditions_stmt := PrivateExperts.left_conditions
#print axioms PrivateExperts.left_conditions
example : PrivateExperts.right_conditions_stmt := PrivateExperts.right_conditions
#print axioms PrivateExperts.right_conditions
example : PrivateExperts.race_isoperimetry_stmt := PrivateExperts.race_isoperimetry
#print axioms PrivateExperts.race_isoperimetry
example : PrivateExperts.negative_mgf_stmt := PrivateExperts.negative_mgf
#print axioms PrivateExperts.negative_mgf
example : PrivateExperts.mgf_induction_stmt := PrivateExperts.mgf_induction
#print axioms PrivateExperts.mgf_induction
example : PrivateExperts.tilted_mgf_stmt := PrivateExperts.tilted_mgf
#print axioms PrivateExperts.tilted_mgf
example : PrivateExperts.rate_optimizer_stmt := PrivateExperts.rate_optimizer
#print axioms PrivateExperts.rate_optimizer
example : PrivateExperts.centered_derivative_stmt := PrivateExperts.centered_derivative
#print axioms PrivateExperts.centered_derivative
example : PrivateExperts.reference_slope_stmt := PrivateExperts.reference_slope
#print axioms PrivateExperts.reference_slope
example : PrivateExperts.mirror_stmt := PrivateExperts.mirror
#print axioms PrivateExperts.mirror
example : PrivateExperts.experiment_smooth_stmt := PrivateExperts.experiment_smooth
#print axioms PrivateExperts.experiment_smooth
example : PrivateExperts.mirror_identity_stmt := PrivateExperts.mirror_identity
#print axioms PrivateExperts.mirror_identity
example : PrivateExperts.race_mirror_stmt := PrivateExperts.race_mirror
#print axioms PrivateExperts.race_mirror
example : PrivateExperts.scale_gap_stmt := PrivateExperts.scale_gap
#print axioms PrivateExperts.scale_gap
example : PrivateExperts.lower_cross_stmt := PrivateExperts.lower_cross
#print axioms PrivateExperts.lower_cross
example : PrivateExperts.crossing_slope_stmt := PrivateExperts.crossing_slope
#print axioms PrivateExperts.crossing_slope
example : PrivateExperts.downward_crossing_stmt := PrivateExperts.downward_crossing
#print axioms PrivateExperts.downward_crossing
example : PrivateExperts.binomial_crossing_stmt := PrivateExperts.binomial_crossing
#print axioms PrivateExperts.binomial_crossing
example : PrivateExperts.strict_averages_stmt := PrivateExperts.strict_averages
#print axioms PrivateExperts.strict_averages
example : PrivateExperts.transported_winner_stmt := PrivateExperts.transported_winner
#print axioms PrivateExperts.transported_winner
example : PrivateExperts.block_sum_stmt := PrivateExperts.block_sum
#print axioms PrivateExperts.block_sum
example : PrivateExperts.fast_decay_stmt := PrivateExperts.fast_decay
#print axioms PrivateExperts.fast_decay
example : PrivateExperts.decay_series_stmt := PrivateExperts.decay_series
#print axioms PrivateExperts.decay_series
example : PrivateExperts.log_drop_stmt := PrivateExperts.log_drop
#print axioms PrivateExperts.log_drop
example : PrivateExperts.privacy_telescope_stmt := PrivateExperts.privacy_telescope
#print axioms PrivateExperts.privacy_telescope
example : PrivateExperts.second_moment_stmt := PrivateExperts.second_moment
#print axioms PrivateExperts.second_moment
example : PrivateExperts.rare_event_stmt := PrivateExperts.rare_event
#print axioms PrivateExperts.rare_event
example : PrivateExperts.rank_price_stmt := PrivateExperts.rank_price
#print axioms PrivateExperts.rank_price
example : PrivateExperts.useful_scales_stmt := PrivateExperts.useful_scales
#print axioms PrivateExperts.useful_scales
example : PrivateExperts.geometric_charge_stmt := PrivateExperts.geometric_charge
#print axioms PrivateExperts.geometric_charge
example : PrivateExperts.Z_order_stmt := PrivateExperts.Z_order
#print axioms PrivateExperts.Z_order
example : PrivateExperts.partition_charge_stmt := PrivateExperts.partition_charge
#print axioms PrivateExperts.partition_charge
example : PrivateExperts.partition_gap_stmt := PrivateExperts.partition_gap
#print axioms PrivateExperts.partition_gap
example : PrivateExperts.two_step_budget_stmt := PrivateExperts.two_step_budget
#print axioms PrivateExperts.two_step_budget
example : PrivateExperts.log_budget_stmt := PrivateExperts.log_budget
#print axioms PrivateExperts.log_budget
example : PrivateExperts.empirical_weights_stmt := PrivateExperts.empirical_weights
#print axioms PrivateExperts.empirical_weights
example : PrivateExperts.empirical_cost_stmt := PrivateExperts.empirical_cost
#print axioms PrivateExperts.empirical_cost
example : PrivateExperts.penalty_bound_stmt := PrivateExperts.penalty_bound
#print axioms PrivateExperts.penalty_bound
example : PrivateExperts.switched_private_stmt := PrivateExperts.switched_private
#print axioms PrivateExperts.switched_private
example : PrivateExperts.switched_tail_stmt := PrivateExperts.switched_tail
#print axioms PrivateExperts.switched_tail
example : PrivateExperts.variance_price_stmt := PrivateExperts.variance_price
#print axioms PrivateExperts.variance_price
example : PrivateExperts.exp_quadratic_stmt := PrivateExperts.exp_quadratic
#print axioms PrivateExperts.exp_quadratic
example : PrivateExperts.two_records_stmt := PrivateExperts.two_records
#print axioms PrivateExperts.two_records
example : PrivateExperts.exponential_ratio_stmt := PrivateExperts.exponential_ratio
#print axioms PrivateExperts.exponential_ratio
example : PrivateExperts.sharp_scale_stmt := PrivateExperts.sharp_scale
#print axioms PrivateExperts.sharp_scale
example : PrivateExperts.peak_order_stmt := PrivateExperts.peak_order
#print axioms PrivateExperts.peak_order
example : PrivateExperts.perturbation_step_stmt := PrivateExperts.perturbation_step
#print axioms PrivateExperts.perturbation_step
example : PrivateExperts.perturbation_path_stmt := PrivateExperts.perturbation_path
#print axioms PrivateExperts.perturbation_path
example : PrivateExperts.reverse_bounds_stmt := PrivateExperts.reverse_bounds
#print axioms PrivateExperts.reverse_bounds
example : PrivateExperts.level_cost_stmt := PrivateExperts.level_cost
#print axioms PrivateExperts.level_cost
example : PrivateExperts.laplace_comparison_stmt := PrivateExperts.laplace_comparison
#print axioms PrivateExperts.laplace_comparison
example : PrivateExperts.matched_order_stmt := PrivateExperts.matched_order
#print axioms PrivateExperts.matched_order
example : PrivateExperts.laplace_winner_stmt := PrivateExperts.laplace_winner
#print axioms PrivateExperts.laplace_winner
example : PrivateExperts.scaled_cut_stmt := PrivateExperts.scaled_cut
#print axioms PrivateExperts.scaled_cut
example : PrivateExperts.exponential_comparison_stmt := PrivateExperts.exponential_comparison
#print axioms PrivateExperts.exponential_comparison
example : PrivateExperts.survival_difference_stmt := PrivateExperts.survival_difference
#print axioms PrivateExperts.survival_difference
example : PrivateExperts.saturation_floor_stmt := PrivateExperts.saturation_floor
#print axioms PrivateExperts.saturation_floor
example : PrivateExperts.perfect_profile_stmt := PrivateExperts.perfect_profile
#print axioms PrivateExperts.perfect_profile
example : PrivateExperts.retained_ranks_stmt := PrivateExperts.retained_ranks
#print axioms PrivateExperts.retained_ranks

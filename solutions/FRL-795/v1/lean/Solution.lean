import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! FIFO replay in continuing tasks. All readouts in the permutation results
are obtained at a query column. The indicated score convention uses a
row denominator, even when the blank query is exactly zero. -/

open Finset
open scoped Classical
open Filter Topology

namespace Contextual
noncomputable section

abbrev Tokens (I J : Type) := I → J → ℝ

section Layers
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def project (w : K → J → ℝ) (x : J → ℝ) (k : K) : ℝ := ∑ j, w k j * x j

def score (k q : K → J → ℝ) (z : Tokens I J) (i r : I) : ℝ :=
  ∑ l, project k (z i) l * project q (z r) l

def denom (row : Bool) (s : I → I → ℝ) (i r : I) : ℝ :=
  if row then ∑ l, Real.exp (s i l) else ∑ l, Real.exp (s l r)

def weight (row : Bool) (s : I → I → ℝ) (i r : I) : ℝ :=
  Real.exp (s i r) / denom row s i r

structure Head (J K : Type) where
  key : K → J → ℝ
  query : K → J → ℝ
  value : J → J → ℝ

def layer (row : Bool) (h : Head J K) (z : Tokens I J) (r : I) (j : J) : ℝ :=
  z r j + ∑ i, project h.value (z i) j * weight row (score h.key h.query z) i r

def stack (row : Bool) (hs : List (Head J K)) (z : Tokens I J) : Tokens I J :=
  hs.foldl (fun x h => layer row h x) z

def positive_denom_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (row : Bool) (s : I → I → ℝ) (i r : I), 0 < denom row s i r

theorem positive_denom : positive_denom_stmt := by
  intro I _ row s i r
  have h : Nonempty I := ⟨i⟩
  unfold denom
  split <;> exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

def covariant_weights_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (row : Bool) (s : I → I → ℝ) (e : Equiv.Perm I)
    (i r : I), weight row (fun j l => s (e j) (e l)) i r = weight row s (e i) (e r)

theorem covariant_weights : covariant_weights_stmt := by
  intro I _ row s e i r
  unfold weight denom
  split
  · rw [Equiv.sum_comp e (fun l => Real.exp (s (e i) l))]
  · rw [Equiv.sum_comp e (fun l => Real.exp (s l (e r)))]

def covariant_head_stmt : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (row : Bool)
    (h : Head J K) (z : Tokens I J) (e : Equiv.Perm I),
    layer row h (z ∘ e) = layer row h z ∘ e

theorem covariant_head : covariant_head_stmt := by
  intro I J K _ _ _ row h z e
  funext r j
  simp only [Function.comp_apply,layer]
  congr 1
  rw [← Equiv.sum_comp e (fun i => project h.value (z i) j *
    weight row (score h.key h.query z) i (e r))]
  exact sum_congr rfl fun i _ => congrArg (project h.value (z (e i)) j * ·)
    (covariant_weights I row (score h.key h.query z) e i r)

omit [Fintype K] in
lemma project_neg (w : K → J → ℝ) (x : J → ℝ) (k : K) :
    project w (-x) k = -project w x k := by
  simp [project,sum_neg_distrib]

def odd_head_stmt : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (row : Bool)
    (h : Head J K) (z : Tokens I J), layer row h (-z) = -layer row h z

theorem odd_head : odd_head_stmt := by
  intro I J K _ _ _ row h z
  have same : score h.key h.query (-z) = score h.key h.query z := by
    funext i r
    simp [score,project_neg]
  funext i j
  simp only [Pi.neg_apply,layer,same,project_neg,neg_mul,sum_neg_distrib]
  ring

def symmetries_stmt : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (row : Bool)
    (hs : List (Head J K)) (z : Tokens I J) (e : Equiv.Perm I),
    stack row hs (z ∘ e) = stack row hs z ∘ e ∧ stack row hs (-z) = -stack row hs z

theorem symmetries : symmetries_stmt := by
  intro I J K _ _ _ row hs z e
  induction hs generalizing z with
  | nil => exact ⟨rfl,rfl⟩
  | cons h hs ih =>
    simp only [stack,List.foldl_cons,covariant_head I J K,odd_head I J K]
    exact ih (layer row h z)

def mixed_obstruction_stmt : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (row : Bool)
    (hs : List (Head J K)) (z : Tokens I J) (e : Equiv.Perm I) (r : I), e r = r →
    (stack row hs (z ∘ e) r = stack row hs z r) ∧
    (z ∘ e = -z → ∀ j, stack row hs z r j = 0)

theorem mixed_obstruction : mixed_obstruction_stmt := by
  intro I J K _ _ _ row hs z e r hr
  obtain ⟨c,o⟩ := symmetries I J K row hs z e
  have a : stack row hs (z ∘ e) r = stack row hs z r := by rw [c,Function.comp_apply,hr]
  refine ⟨a,?_⟩
  intro hs' j
  rw [hs',o] at a
  have : -stack row hs z r j = stack row hs z r j := congrFun a j
  linarith

end Layers

/-! Query coefficients. Slots include the blank query. -/

def coeff (p l t : ℝ) : ℝ := p*t/(l+t+p*t^2) - l*t/(p+t+l*t^2)
def scaleHom (n t : ℝ) := n/(1+n*t)
def shape (n t : ℝ) := (1-t^2)^2 / (t*(n+t)*(1+n*t))
def slope (p l : ℝ) := p/l-l/p

def flip_sign_stmt : Prop := ∀ p l t : ℝ, coeff l p t = -coeff p l t

theorem flip_sign : flip_sign_stmt := by
  intro p l t
  unfold coeff
  ring

def homogeneous_response_stmt : Prop :=
  ∀ p t : ℝ, 0 ≤ p → 0 < t → coeff p 0 t = scaleHom p t

theorem homogeneous_response : homogeneous_response_stmt := by
  intro p t hp ht
  unfold coeff scaleHom
  have h : 0 < 1+p*t := by positivity
  have h' : 0 < t+p*t^2 := by positivity
  simp only [zero_add,zero_mul,zero_div,sub_zero]
  field_simp

def softmax_formula_stmt : Prop :=
  ∀ p l t : ℝ, 0 ≤ p → 0 ≤ l → 0 < t →
    p/(p*t+l/t+1) - l/(l*t+p/t+1) = coeff p l t ∧
    coeff p l t = t*(p-l)*(p+l+t)/((l+t+p*t^2)*(p+t+l*t^2))

theorem softmax_formula : softmax_formula_stmt := by
  intro p l t hp hl ht
  unfold coeff
  have f (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) :
      x/(x*t+y/t+1) = x*t/(y+t+x*t^2) := by
    have h : 0 < x*t+y/t+1 := by positivity
    have h' : 0 < y+t+x*t^2 := by positivity
    field_simp
    ring
  constructor
  · rw [f p l hp hl, f l p hl hp]
  have h : 0 < l+t+p*t^2 := by positivity
  have h' : 0 < p+t+l*t^2 := by positivity
  field_simp
  ring

def majority_stmt : Prop :=
  ∀ p l t : ℝ, 0 ≤ p → 0 ≤ l → 0 < t →
    (0 < coeff p l t ↔ l < p) ∧ (coeff p l t = 0 ↔ p = l)

theorem majority : majority_stmt := by
  intro p l t hp hl ht
  rw [(softmax_formula p l t hp hl ht).2]
  let m := t*(p+l+t)/((l+t+p*t^2)*(p+t+l*t^2))
  have h : 0 < m := by unfold m; positivity
  rw [show t*(p-l)*(p+l+t)/((l+t+p*t^2)*(p+t+l*t^2)) = m*(p-l)
    by unfold m; ring]
  simp [mul_pos_iff_of_pos_left h,h.ne',sub_pos,sub_eq_zero]

def cauchy_kernel_stmt : Prop :=
  ∀ p l t : ℝ, 0 ≤ p → 0 ≤ l → 0 < t →
    coeff p l t = ((p-l)/(1+(p+l)*t))/(1+p*l*shape (p+l) t)

theorem cauchy_kernel : cauchy_kernel_stmt := by
  intro p l t hp hl ht
  rw [(softmax_formula p l t hp hl ht).2]
  have pos : 0 < 1+(p+l)*t := by positivity
  have p1 : 0 < 1+p*l*shape (p+l) t := by unfold shape; positivity
  have p2 : 0 < (l+t+p*t^2)*(p+t+l*t^2) := by positivity
  rw [div_eq_div_iff p2.ne' p1.ne']
  unfold shape
  have s : 0 < p+l+t := by positivity
  field_simp
  ring

def shape_order_stmt : Prop :=
  ∀ n t u : ℝ, 0 ≤ n → 0 < t → t < u → u < 1 → 0 < shape n u ∧ shape n u < shape n t

theorem shape_order : shape_order_stmt := by
  intro n t u hn ht htu hu
  have hu0 := ht.trans htu
  have a : 0 < 1-u^2 := by nlinarith
  have b : 1-u^2 < 1-t^2 := by nlinarith
  unfold shape
  refine ⟨by positivity,?_⟩
  apply lt_of_lt_of_le (b := (1-t^2)^2 / (u*(n+u)*(1+n*u)))
  · exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  · gcongr

def distinct_nodes_stmt : Prop :=
  ∀ n p q : ℝ, n/2 < p → p < q → q*(n-q) < p*(n-p)

theorem distinct_nodes : distinct_nodes_stmt := by
  intro n p q hp hq
  nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < p+q-n by linarith)]

/-! Partial fraction interpolation by elimination. This argument also gives
coefficients over any finite choice of distinct nodes and positive poles. -/

def interpolate (S : Finset ℝ) (s v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ S, v j/(1+x*s j)

lemma pivot_identity (x z a b u : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hb : 0 < b)
    (hab : a ≠ b) :
    ((1+x*a) * ((u*(1+z*b)/(a-b))/(1+x*b)) -
      (1+z*a) * ((u*(1+z*b)/(a-b))/(1+z*b))) =
    (x-z) * (u/(1+x*b)) := by
  have hp : 0 < 1+x*b := by positivity
  have hq : 0 < 1+z*b := by positivity
  have hne := sub_ne_zero.mpr hab
  field_simp
  ring

def interpolation_stmt : Prop :=
  ∀ (S : Finset ℝ) (s : ℝ → ℝ), (∀ j ∈ S, 0 ≤ j) → (∀ j ∈ S, 0 < s j) →
    Set.InjOn s (S : Set ℝ) → ∀ y : ℝ → ℝ, ∃ v : ℝ → ℝ,
    ∀ x ∈ S, interpolate S s v x = y x

theorem interpolation : interpolation_stmt := by
  intro S s
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ y
    exact ⟨fun _ => 0, by simp⟩
  | @insert z S hz ih =>
    intro nonneg pos inj y
    have sub : ∀ j ∈ S, j ∈ insert z S := fun _ hj => mem_insert_of_mem hj
    have small : Set.InjOn s (S : Set ℝ) := fun _ hi _ hj e =>
      inj (sub _ hi) (sub _ hj) e
    have zz := mem_insert_self z S
    have z0 := nonneg z zz
    have pz := pos z zz
    let t (x : ℝ) := ((1+x*s z)*y x - (1+z*s z)*y z)/(x-z)
    obtain ⟨u,hu⟩ := ih (fun j hj => nonneg j (sub j hj))
      (fun j hj => pos j (sub j hj)) small t
    let v (j : ℝ) := u j*(1+z*s j)/(s z-s j)
    let c := (1+z*s z)*(y z-interpolate S s v z)
    let w (j : ℝ) := if j=z then c else v j
    have main (x : ℝ) (hx : 0 ≤ x) :
        (1+x*s z)*interpolate (insert z S) s w x =
          c + (1+x*s z)*interpolate S s v x := by
      have h : 0 < 1+x*s z := by positivity
      unfold interpolate
      rw [sum_insert hz,mul_add,show w z = c by simp [w],mul_div_cancel₀ _ h.ne']
      congr 2
      exact sum_congr rfl fun j hj => by
        have ne : j ≠ z := by rintro rfl; contradiction
        simp [w,ne]
    refine ⟨w,?_⟩
    intro x hx
    have x0 := nonneg x hx
    have hp : 0 < 1+x*s z := by positivity
    apply mul_left_cancel₀ hp.ne'
    rw [main x x0]
    rcases mem_insert.mp hx with rfl|hx
    · unfold c
      ring
    have hne : x ≠ z := by rintro rfl; contradiction
    have step : (1+x*s z)*interpolate S s v x - (1+z*s z)*interpolate S s v z =
        (x-z)*interpolate S s u x := by
      unfold interpolate
      rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl ?_
      intro j hj
      have e : s z ≠ s j := by
        intro eq
        have a : z = j := inj zz (sub j hj) eq
        exact hz (a.symm ▸ hj)
      exact pivot_identity x z (s z) (s j) (u j) x0 z0 (pos j (sub j hj)) e
    rw [hu x hx] at step
    unfold t at step
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hne)] at step
    unfold c
    linarith

def loc (n p : ℝ) := p*(n-p)
def node (x : ℝ) := 1/(2+x)

lemma node_range (x : ℝ) (hx : 0 ≤ x) : 0 < node x ∧ node x < 1 := by
  unfold node
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma node_strict (n x y : ℝ) (hn : 0 ≤ n) (hx : 0 ≤ x) (hxy : x < y) :
    shape n (node x) < shape n (node y) := by
  have ne : node y < node x := by
    unfold node
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact (shape_order n _ _ hn (node_range _ (hx.trans hxy.le)).1 ne
    (node_range _ hx).2).2

lemma loc_injective (n p q : ℝ) (hp : n/2 < p) (hq : n/2 < q)
    (e : loc n p = loc n q) : p=q := by
  rcases lt_trichotomy p q with a|a|a
  · exact False.elim ((distinct_nodes n p q hp a).ne e.symm)
  · exact a
  · exact False.elim ((distinct_nodes n q p hq a).ne e)

def finite_span_stmt : Prop :=
  ∀ (n : ℝ) (P : Finset ℝ) (f : ℝ → ℝ), 0 < n →
    (∀ p ∈ P, n/2 < p ∧ p ≤ n) →
    ∃ v : ℝ → ℝ, (P.image (loc n)).card = P.card ∧
      ∀ p ∈ P, (∑ x ∈ P.image (loc n), v x * coeff p (n-p) (node x)) = f p

theorem finite_span : finite_span_stmt := by
  intro n P f hn hp
  let S := P.image (loc n)
  have nonneg (x : ℝ) (hx : x ∈ S) : 0 ≤ x := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := hp p hp'
    exact mul_nonneg (by linarith) (sub_nonneg.mpr b)
  have pos (x : ℝ) (hx : x ∈ S) : 0 < shape n (node x) := by
    obtain ⟨a,b⟩ := node_range x (nonneg x hx)
    have c : 0 < 1-(node x)^2 := by nlinarith
    unfold shape
    positivity
  have inj : Set.InjOn (fun x => shape n (node x)) (S : Set ℝ) := by
    intro x hx y hy e
    rcases lt_trichotomy x y with a|a|a
    · exact False.elim ((node_strict _ _ _ hn.le (nonneg _ hx) a).ne e)
    · exact a
    · exact False.elim ((node_strict _ _ _ hn.le (nonneg _ hy) a).ne e.symm)
  have pi : Set.InjOn (loc n) (P : Set ℝ) := fun p h q k =>
    loc_injective n p q (hp p h).1 (hp q k).1
  let g := Function.invFunOn (loc n) (P : Set ℝ)
  have left : ∀ p ∈ P, g (loc n p) = p := fun p h => pi.leftInvOn_invFunOn h
  let target (x : ℝ) := f (g x)/(2*g x - n)
  obtain ⟨v,hv⟩ := interpolation S (fun x => shape n (node x)) nonneg pos inj target
  refine ⟨fun x => v x * (1+n*node x),card_image_of_injOn pi,?_⟩
  intro p h
  have m := hv (loc n p) (mem_image_of_mem (loc n) h)
  obtain ⟨a,b⟩ := hp p h
  have ne : 2*p-n ≠ 0 := by linarith
  have last : (2*p-n)*interpolate S (fun x => shape n (node x)) v (loc n p) = f p := by
    rw [m]
    unfold target
    rw [left p h,mul_div_cancel₀ _ ne]
  refine Eq.trans ?_ last
  unfold interpolate
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  have hx0 := (node_range x (nonneg x hx)).1
  rw [cauchy_kernel p (n-p) (node x) (by linarith) (by linarith) hx0,
    show p+(n-p) = n by ring]
  have h0 : 0 < 1+n*node x := by positivity
  unfold loc
  have h2 : 0 < 1+p*(n-p)*shape n (node x) := by
    have := pos x hx
    have pl : 0 < p := by linarith
    have lp := sub_nonneg.mpr b
    positivity
  field_simp
  ring

/-! A residual stack reads a signed difference unchanged at every layer.
Both the score and the value projections are actual layer weights. -/

abbrev Width := Fin 3
abbrev One := Fin 1
def diffRow (j : Width) : ℝ := if j=0 then -1 else if j=2 then 1 else 0
def tracked (z : Width → ℝ) := z 2 - z 0

def extractor (h v : ℝ) : Head Width One where
  key := fun _ => diffRow
  query := fun _ j => h * diffRow j
  value := fun i j => if i = 1 then 0 else v*diffRow j

def readHead (v : ℝ → ℝ) (x : ℝ) := extractor (Real.log (node x)) (v x)

def projection_rules_stmt : Prop :=
  ∀ (z : Width → ℝ) (h v : ℝ),
    project (extractor h v).key z 0 = tracked z ∧
    project (extractor h v).query z 0 = h*tracked z ∧
    project (extractor h v).value z 0 = v*tracked z ∧
    project (extractor h v).value z 2 = v*tracked z

theorem projection_rules : projection_rules_stmt := by
  intro z h v
  refine ⟨?_,?_,?_,?_⟩ <;> simp [project,extractor,diffRow,tracked,Width,Fin.sum_univ_succ] <;> ring

section Buffers
variable {I : Type} [Fintype I]
def seqOf (z : Tokens I Width) (i : I) := tracked (z i)

def countSign (f : I → ℝ) (s : ℝ) : ℝ := ((univ.filter (fun i => f i = s)).card : ℝ)

def signData (f : I → ℝ) (r : I) : Prop :=
  f r = 0 ∧ ∀ i, i ≠ r → f i = 1 ∨ f i = -1

def preserved_signal_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (h v : ℝ) (z : Tokens I Width),
    seqOf (layer true (extractor h v) z) = seqOf z

theorem preserved_signal : preserved_signal_stmt := by
  intro I _ h v z
  funext r
  have hp (i : I) :
      project (extractor h v).value (z i) 2 = project (extractor h v).value (z i) 0 :=
    (projection_rules (z i) h v).2.2.2.trans (projection_rules (z i) h v).2.2.1.symm
  simp only [seqOf,tracked,layer,hp]
  ring

omit [Fintype I] in
lemma extractor_dot (h v : ℝ) (z : Tokens I Width) (i j : I) :
    score (extractor h v).key (extractor h v).query z i j =
      seqOf z i * (h * seqOf z j) := by
  unfold score
  rw [Fintype.sum_unique]
  exact congrArg₂ (·*·) (projection_rules (z i) h v).1 (projection_rules (z j) h v).2.1

lemma split_signs (f : I → ℝ) (r : I) (a : signData f r) (g : ℝ → ℝ) :
    ∑ i, g (f i) = countSign f 1 * g 1 + countSign f (-1) * g (-1) + g 0 := by
  have e (i : I) : g (f i) =
      (if f i = 1 then g 1 else 0) + (if f i = -1 then g (-1) else 0) +
      if i = r then g 0 else 0 := by
    by_cases h : i=r
    · simp [h,a.1]
    rcases a.2 i h with b|b <;> norm_num [h,b]
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
  simp [countSign]

def sign_count_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → ℝ) (r : I), signData f r →
    countSign f 1 + countSign f (-1) + 1 = (Fintype.card I : ℝ)

theorem sign_count : sign_count_stmt := by
  intro I _ f r a
  simpa using (split_signs f r a (fun _ => (1:ℝ))).symm

def zero_column_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → ℝ) (r : I), signData f r →
    ∀ (v t : ℝ), 0 < t →
    (∑ i, v*f i * weight true (fun a b => f a * (Real.log t * f b)) i r) =
       v * coeff (countSign f 1) (countSign f (-1)) t

theorem zero_column : zero_column_stmt := by
  intro I _ f r a v t ht
  let p := countSign f 1
  let l := countSign f (-1)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hl : 0 ≤ l := Nat.cast_nonneg _
  let g (x : ℝ) := v*x*(1/(p*Real.exp (x*Real.log t) +
    l*Real.exp (-(x*Real.log t)) + 1))
  have rep (i : I) :
      v*f i * weight true (fun a b => f a * (Real.log t * f b)) i r = g (f i) := by
    have d := split_signs f r a (fun y => Real.exp (f i * (Real.log t*y)))
    simp only [mul_one,mul_neg,mul_zero,Real.exp_zero] at d
    simp only [weight,denom,if_true,d,a.1,mul_zero,Real.exp_zero]
    rfl
  simp_rw [rep]
  rw [split_signs f r a g,← (softmax_formula p l t hp hl ht).1]
  change p*g 1 + l*g (-1) + g 0 = _
  simp only [g,one_mul,neg_mul,mul_neg,mul_zero,zero_mul,mul_one,
    Real.exp_neg,Real.exp_log ht,← div_eq_mul_inv]
  rw [div_inv_eq_mul,add_comm (p/t) (l*t)]
  ring

end Buffers

def stack_readout_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (v : ℝ → ℝ) (xs : List ℝ) (z : Tokens I Width)
     (r : I), signData (seqOf z) r → (∀ x ∈ xs, 0 ≤ x) →
    stack true (xs.map (readHead v)) z r 2 = z r 2 +
      (xs.map (fun x => v x * coeff (countSign (seqOf z) 1)
        (countSign (seqOf z) (-1)) (node x))).sum

lemma layer_read (I : Type) [Fintype I] (v : ℝ → ℝ) (x : ℝ) (z : Tokens I Width)
    (r : I) (a : signData (seqOf z) r) (hx : 0 ≤ x) :
    layer true (readHead v x) z r 2 = z r 2 + v x *
      coeff (countSign (seqOf z) 1) (countSign (seqOf z) (-1)) (node x) := by
  have k := zero_column I (seqOf z) r a (v x) _ (node_range x hx).1
  rw [layer,← k]
  have h : score (readHead v x).key (readHead v x).query z =
      fun i j => seqOf z i * (Real.log (node x) * seqOf z j) :=
    funext fun i => funext fun j => extractor_dot _ _ _ i j
  rw [h]
  congr 1
  exact sum_congr rfl fun i _ => congrArg (· * _)
    (projection_rules (z i) (Real.log (node x)) (v x)).2.2.2

theorem stack_readout : stack_readout_stmt := by
  intro I _ v xs z r a pos
  induction xs generalizing z with
  | nil => simp [stack]
  | cons x xs ih =>
    have x0 := pos x List.mem_cons_self
    have c : seqOf (layer true (readHead v x) z) = seqOf z :=
      preserved_signal I _ _ _
    have d := ih (layer true (readHead v x) z) (by rwa [c])
      (fun u h => pos u (List.mem_cons_of_mem _ h))
    rw [c,layer_read I v x z r a x0] at d
    simp only [List.map_cons,List.sum_cons,stack,List.foldl_cons] at d ⊢
    rw [d,add_assoc]

def upper (n : ℕ) : Finset ℝ := (Icc (n/2+1) n).image (fun i : ℕ => (i : ℝ))

lemma upper_size (n : ℕ) : (upper n).card = (n+1)/2 := by
  rw [upper,card_image_of_injective _ Nat.cast_injective,Nat.card_Icc]
  omega

lemma upper_range (n : ℕ) (p : ℝ) (hp : p ∈ upper n) : (n:ℝ)/2 < p ∧ p ≤ (n:ℝ) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  have h : n < i*2 := by omega
  exact ⟨(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast h),
    by exact_mod_cast up⟩

lemma to_upper {I : Type} [Fintype I] (f : I → ℝ) (s : ℝ) (n : ℕ)
    (a : (n:ℝ)/2 < countSign f s) (b : countSign f s ≤ (n:ℝ)) :
    countSign f s ∈ upper n := by
  let i := (univ.filter fun j => f j = s).card
  have h : (n:ℝ) < (i:ℝ)*2 := (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mp a
  have k : n < i * 2 := by exact_mod_cast h
  have m : i ≤ n := by change (i : ℝ) ≤ n at b; exact_mod_cast b
  exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨by omega,m⟩,rfl⟩

def all_odd_rules_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : ℝ → ℝ → ℝ, (∀ p l, f l p = -f p l) →
    ∃ hs : List (Head Width One), hs.length = (n+1)/2 ∧
      ∀ (I : Type) [Fintype I], Fintype.card I = n+1 →
      ∀ (z : Tokens I Width) (r : I), signData (seqOf z) r → z r 2 = 0 →
        stack true hs z r 2 = f (countSign (seqOf z) 1) (countSign (seqOf z) (-1))

theorem all_odd_rules : all_odd_rules_stmt := by
  intro n hn f odd
  let S := (upper n).image (loc (n:ℝ))
  obtain ⟨v,c,fit⟩ := finite_span (n:ℝ) (upper n) (fun p => f p (n-p))
    (by exact_mod_cast hn) (upper_range n)
  refine ⟨S.toList.map (readHead v),?_,?_⟩
  · rw [List.length_map,Finset.length_toList]
    exact c.trans (upper_size n)
  intro I _ card z r a h0
  have pos : ∀ x ∈ S.toList, 0 ≤ x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_toList.mp hx)
    obtain ⟨b,d⟩ := upper_range n _ hp
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (sub_nonneg.mpr d)
  rw [stack_readout I v S.toList z r a pos,h0,zero_add,sum_map_toList]
  let p := countSign (seqOf z) 1
  let l := countSign (seqOf z) (-1)
  have total : p+l = n := by
    have m := sign_count I _ r a
    rw [card,Nat.cast_add,Nat.cast_one] at m
    exact add_right_cancel m
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hl : 0 ≤ l := Nat.cast_nonneg _
  change (∑ x ∈ S, v x * coeff p l (node x)) = f p l
  rcases lt_trichotomy l p with b|b|b
  · have mi : p ∈ upper n := to_upper (seqOf z) 1 n (by change (n:ℝ)/2 < p; linarith)
      (by change p ≤ (n:ℝ); linarith)
    have e : (n:ℝ)-p=l := by linarith
    simpa only [e] using fit p mi
  · rw [b]
    have b1 : f p p = 0 := by linarith [odd p p]
    simp [coeff,b1]
  · have mi : l ∈ upper n := to_upper (seqOf z) (-1) n (by change (n:ℝ)/2 < l; linarith)
      (by change l ≤ (n:ℝ); linarith)
    have e : (n:ℝ)-l=p := by linarith
    have fl : (∑ x ∈ S, v x * coeff l p (node x)) = f l p := by
      simpa only [e] using fit l mi
    calc
      _ = -(∑ x ∈ S, v x * coeff l p (node x)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun x _ => by rw [flip_sign p l,mul_neg,neg_neg]
      _ = _ := by rw [fl,odd p l,neg_neg]

/-! Total variation of the predictions across successive visits to a bag.
The alternating problem is indexed by the number of interior observations,
so the two endpoints are always present. -/

def phase (i : ℕ) : ℝ := (-1:ℝ)^i

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]
@[simp] lemma phase_next (i : ℕ) : phase (i+1) = -phase i := by simp [phase,pow_succ]

lemma phase_cases (i : ℕ) : phase i = 1 ∨ phase i = -1 := by
  induction i with
  | zero => simp
  | succ i ih => rcases ih with h|h <;> simp [h]

lemma phase_sq (i : ℕ) : phase i ^ 2 = 1 := by
  rcases phase_cases i with e|e <;> norm_num [e]

lemma phase_sum (m : ℕ) :
    (∑ i ∈ range m, phase (i+1)) = (phase m-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,phase_next]; ring

def totalVar (m : ℕ) (z : ℕ → ℝ) := ∑ i ∈ range (m+1), |z i-z (i+1)|
def pairing (m : ℕ) (u z : ℕ → ℝ) := ∑ i ∈ range (m+1), u i*(z i-z (i+1))
def sse (m : ℕ) (y z : ℕ → ℝ) := ∑ i ∈ range (m+2), (y i-z i)^2
def alternating (d : ℝ) (i : ℕ) := phase i * d

def divergence_stmt : Prop :=
  ∀ (m : ℕ) (u z : ℕ → ℝ), pairing m u z =
    u 0*z 0 + (∑ i ∈ range m, (u (i+1)-u i)*z (i+1)) - u m*z (m+1)

theorem divergence : divergence_stmt := by
  intro m u z
  unfold pairing
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ _ (m+1),ih,sum_range_succ]
    ring

def budget_support_stmt : Prop :=
  ∀ (m : ℕ) (ν : ℝ) (u z : ℕ → ℝ),
    (∀ i ≤ m, |u i| ≤ ν) → pairing m u z ≤ ν*totalVar m z

theorem budget_support : budget_support_stmt := by
  intro m ν u z h
  unfold pairing totalVar
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have hu := h i (Nat.le_of_lt_succ (mem_range.mp hi))
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

lemma split_ends (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m+2), f i = f 0 + (∑ i ∈ range m, f (i+1)) + f (m+1) := by
  rw [sum_range_succ _ (m+1),sum_range_succ' _ m]
  ring

def restrict_dual_stmt : Prop :=
  ∀ (m : ℕ) (y z u : ℕ → ℝ), u 0 = y 0-z 0 →
    (∀ i < m, u (i+1)-u i = y (i+1)-z (i+1)) →
    -u m = y (m+1)-z (m+1) →
    ∀ w : ℕ → ℝ, (∑ i ∈ range (m+2), (y i-z i)*w i) = pairing m u w

theorem restrict_dual : restrict_dual_stmt := by
  intro m y z u h0 h hm w
  rw [split_ends,divergence m u w,h0,sub_eq_add_neg (_ + _) (u m * w (m+1)),← neg_mul,hm]
  congr 2
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

def optimal (m : ℕ) (d b E : ℝ) : Prop :=
  ∃ z : ℕ → ℝ, totalVar m z ≤ b ∧ sse m (alternating d) z = E ∧
    ∀ w : ℕ → ℝ, totalVar m w ≤ b → E + sse m z w ≤ sse m (alternating d) w

def dual_optimal_stmt : Prop :=
  ∀ (m : ℕ) (d b ν : ℝ) (z u : ℕ → ℝ),
    0 ≤ ν → totalVar m z ≤ b → (∀ i ≤ m, |u i| ≤ ν) →
    u 0 = alternating d 0-z 0 →
    (∀ i < m, u (i+1)-u i = alternating d (i+1)-z (i+1)) →
    -u m = alternating d (m+1)-z (m+1) →
    pairing m u z = ν*b → optimal m d b (sse m (alternating d) z)

theorem dual_optimal : dual_optimal_stmt := by
  intro m d b ν z u hn hz hu h0 h hm hp
  refine ⟨z,hz,rfl,?_⟩
  intro w hw
  have a := restrict_dual m (alternating d) z u h0 h hm
  have e : sse m (alternating d) w = sse m (alternating d) z + sse m z w +
      2*(pairing m u z - pairing m u w) := by
    rw [← a z,← a w]
    unfold sse
    rw [← sum_add_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have r := (budget_support m ν u w hu).trans (mul_le_mul_of_nonneg_left hw hn)
  rw [e,hp]
  linarith

def arch (m : ℕ) (a h c : ℝ) (i : ℕ) :=
  if i = 0 ∨ i = m+1 then phase i*a else phase i*h+c

lemma arch_left (m : ℕ) (a h c : ℝ) : arch m a h c 0 = a := by simp [arch]
lemma arch_right (m : ℕ) (a h c : ℝ) : arch m a h c (m+1) = -phase m*a := by
  simp [arch]
lemma arch_mid {m i : ℕ} (a h c : ℝ) (hi : i < m) :
    arch m a h c (i+1) = phase (i+1)*h+c := by
  rw [arch,if_neg (by omega)]

def curve_loss_stmt : Prop :=
  ∀ (m : ℕ) (a h c d : ℝ), sse m (alternating d) (arch m a h c) =
    2*(d-a)^2 + (m:ℝ)*((d-h)^2+c^2) + (1-phase m)*(d-h)*c

theorem curve_loss : curve_loss_stmt := by
  intro m a h c d
  have mid : (∑ i ∈ range m, (alternating d (i+1) - arch m a h c (i+1))^2) =
      ∑ i ∈ range m, (((d-h)^2+c^2)-phase (i+1)*(2*(d-h)*c)) := by
    refine sum_congr rfl ?_
    intro i hi
    rw [arch_mid _ _ _ (mem_range.mp hi),alternating]
    rcases phase_cases (i+1) with e|e <;> rw [e] <;> ring
  unfold sse
  rw [split_ends,mid,arch_left,arch_right,sum_sub_distrib,sum_const,
    card_range,nsmul_eq_mul,← sum_mul,phase_sum,alternating,alternating,phase_zero,phase_next]
  rcases phase_cases m with e|e <;> rw [e] <;> ring

def switched_support_stmt : Prop :=
  ∀ (m : ℕ) (a h c : ℝ), pairing m phase (arch m a h c) =
    2*a + 2*(m:ℝ)*h+(phase m-1)*c

theorem switched_support : switched_support_stmt := by
  intro m a h c
  have mid : (∑ i ∈ range m, (phase (i+1)-phase i)* arch m a h c (i+1)) =
      ∑ i ∈ range m, (2*h+phase (i+1)*(2*c)) := by
    refine sum_congr rfl ?_
    intro i hi
    rw [arch_mid _ _ _ (mem_range.mp hi),phase_next]
    rcases phase_cases i with e|e <;> rw [e] <;> ring
  rw [divergence m,mid,arch_left,arch_right,phase_zero,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul,← sum_mul,phase_sum]
  rcases phase_cases m with e|e <;> rw [e] <;> ring

lemma signed_edges {m : ℕ} {a h c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (ha : c ≤ a)
    (i : ℕ) (hi : i ≤ m) :
    |arch m a h c i - arch m a h c (i+1)| =
      phase i*(arch m a h c i - arch m a h c (i+1)) := by
  suffices 0 ≤ phase i*(arch m a h c i - arch m a h c (i+1)) by
    have hu : |phase i|=1 := by rcases phase_cases i with e|e <;> simp [e]
    rw [← abs_of_nonneg this,abs_mul,hu,one_mul]
  unfold arch
  have n : i ≠ m+1 := by omega
  simp only [n,or_false,Nat.succ_ne_zero,false_or,Nat.succ.injEq,phase_next]
  split_ifs <;> rcases phase_cases i with e|e <;> rw [e] <;> linarith

def curve_variation_stmt : Prop :=
  ∀ (m : ℕ) (a h c : ℝ), 0 ≤ h → 0 ≤ c → c ≤ a →
    totalVar m (arch m a h c) = 2*a + 2*(m:ℝ)*h+(phase m-1)*c

theorem curve_variation : curve_variation_stmt := by
  intro m a h c hh hc ha
  rw [← switched_support m]
  exact sum_congr rfl fun i hi => signed_edges hh hc ha i (Nat.le_of_lt_succ (mem_range.mp hi))

def prices (d ν h c : ℝ) (i : ℕ) :=
  ν + (phase i-1)*(d-h)/2 - (i:ℝ)*c

lemma prices_first (d ν h c : ℝ) : prices d ν h c 0 = ν := by simp [prices]

lemma prices_step (d ν h c : ℝ) (i : ℕ) :
    prices d ν h c (i+1) - prices d ν h c i = phase (i+1)*(d-h)-c := by
  simp only [prices,phase_next,Nat.cast_add,Nat.cast_one]
  ring

def price_range_stmt : Prop :=
  ∀ (m : ℕ) (d ν h c : ℝ), 0 ≤ ν → h ≤ d → d-h ≤ 2*ν → 0 ≤ c →
    (phase m = 1 → c = 0) → prices d ν h c m = phase m * ν →
    ∀ i ≤ m, |prices d ν h c i| ≤ ν

theorem price_range : price_range_stmt := by
  intro m d ν h c hn hd lo hc he last i hi
  have lm : (i:ℝ)*c ≤ (m:ℝ)*c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hc
  have il : 0 ≤ (i:ℝ)*c := by positivity
  rw [abs_le]
  unfold prices at last ⊢
  rcases phase_cases m with a|a
  · have e := he a
    rcases phase_cases i with b|b <;> rw [e,b] <;> constructor <;> linarith
  · rw [a] at last
    rcases phase_cases i with b|b <;> rw [b] <;> constructor <;> linarith

def edge_contact_stmt : Prop :=
  ∀ (m : ℕ) (d a ν h c : ℝ), 0 ≤ h → 0 ≤ c → c ≤ a →
    prices d ν h c m = phase m * ν → (h = 0 ∨ (c = 0 ∧ d-h=2*ν)) →
    pairing m (prices d ν h c) (arch m a h c) = ν*totalVar m (arch m a h c)

theorem edge_contact : edge_contact_stmt := by
  intro m d a ν h c hh hc ha last active
  unfold pairing totalVar
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have lo := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [signed_edges hh hc ha i lo,← mul_assoc]
  by_cases e : i = m
  · rw [e,last,mul_comm (phase m) ν]
  by_cases z : i = 0
  · rw [z,prices_first,phase_zero,mul_one]
  rcases active with ht|⟨ct,et⟩
  · have ii : i ≠ m+1 := by omega
    rw [arch_mid a h c (lt_of_le_of_ne lo e)]
    simp [arch,ii,z,ht]
  · unfold prices
    rw [ct,et]
    ring

lemma certify_curve (m : ℕ) (d a ν h c b E : ℝ) (hn : 0 ≤ ν) (hh : 0 ≤ h)
    (hd : h ≤ d) (lo : d-h ≤ 2*ν) (hc : 0 ≤ c) (ha : c ≤ a)
    (he : phase m = 1 → c = 0) (eno : ν = d-a)
    (last : prices d ν h c m = phase m * ν)
    (active : h = 0 ∨ (c = 0 ∧ d-h=2*ν))
    (budget : 2*a + 2*(m:ℝ)*h+(phase m-1)*c = b)
    (loss : 2*(d-a)^2 + (m:ℝ)*((d-h)^2+c^2) + (1-phase m)*(d-h)*c = E) :
    optimal m d b E := by
  rw [← loss,← curve_loss m]
  have eq := (curve_variation m a h c hh hc ha).trans budget
  apply dual_optimal m d b ν _ (prices d ν h c) hn eq.le
    (price_range m _ _ _ _ hn hd lo hc he last)
  · rw [prices_first,arch_left,alternating,phase_zero,one_mul,eno]
  · intro i hi
    rw [prices_step,arch_mid a h c hi,alternating]
    ring
  · rw [last,arch_right,alternating,phase_next,eno]
    ring
  · rw [edge_contact m _ _ _ _ _ hh hc ha last active,eq]

def small_even_stmt : Prop :=
  ∀ m : ℕ, phase m = 1 → ∀ d b : ℝ, 0 ≤ b → b ≤ d →
    optimal m d b (2*(d-b/2)^2+(m:ℝ)*d^2)

theorem small_even : small_even_stmt := by
  intro m hm d b hb bd
  apply certify_curve m d (b/2) (d-b/2) 0 0 b _ (by linarith) le_rfl
    (by linarith) (by linarith) le_rfl (by linarith) (fun _ => rfl) rfl
  · simp [prices,hm]
  · exact Or.inl rfl
  · ring
  · ring

def small_odd_stmt : Prop :=
  ∀ m : ℕ, phase m = -1 → ∀ d b : ℝ, 0 ≤ b → b ≤ d →
    let c := (d-b)/((m:ℝ)+2)
    optimal m d b (2*(d-(c+b/2))^2+(m:ℝ)*(d^2+c^2)+2*d*c)

theorem small_odd : small_odd_stmt := by
  intro m hm d b hb bd c
  have cn : 0 ≤ c := div_nonneg (sub_nonneg.mpr bd) (by positivity)
  have den : ((m:ℝ)+2)*c = d-b := mul_div_cancel₀ _ (by positivity)
  have en : 2*c ≤ d-b := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) cn]
  apply certify_curve m d (c+b/2) (d-(c+b/2)) 0 c b _ (by linarith) le_rfl
    (by linarith) (by linarith) cn (by linarith) (by intro e; linarith) rfl
  · unfold prices
    rw [hm]
    linarith
  · exact Or.inl rfl
  · rw [hm]
    ring
  · rw [hm]
    ring

def large_budget_stmt : Prop :=
  ∀ (m : ℕ) (d b : ℝ), 0 ≤ d → d ≤ b → b ≤ 2*d*((m:ℝ)+1) →
    let ν := (2*d*((m:ℝ)+1)-b)/(4*(m:ℝ)+2)
    optimal m d b ((4*(m:ℝ)+2)*ν^2)

theorem large_budget : large_budget_stmt := by
  intro m d b hd hb lo ν
  have den : 0 < 4*(m:ℝ)+2 := by positivity
  have hn : 0 ≤ ν := div_nonneg (sub_nonneg.mpr lo) den.le
  have e : (4*(m:ℝ)+2)*ν = 2*d*((m:ℝ)+1)-b := mul_div_cancel₀ _ den.ne'
  have ub : ν ≤ d/2 := (div_le_iff₀ den).mpr (by nlinarith)
  apply certify_curve m d (d-ν) ν (d-2*ν) 0 b _ hn (by linarith)
    (by linarith) (by linarith) le_rfl (by linarith) (fun _ => rfl) (by ring)
  · unfold prices
    ring
  · exact Or.inr ⟨rfl,by ring⟩
  · linarith
  · ring

def free_tracking_stmt : Prop :=
  ∀ (m : ℕ) (d b : ℝ), 0 ≤ d → 2*d*((m:ℝ)+1) ≤ b → optimal m d b 0

theorem free_tracking : free_tracking_stmt := by
  intro m d b hd h
  refine ⟨alternating d,?_,?_,?_⟩
  · have k : alternating d = arch m d d 0 := by
      funext i
      simp [alternating,arch]
    rw [k,curve_variation m _ _ _ hd le_rfl hd]
    linarith
  · simp [sse]
  · intro w _
    rw [zero_add]

def curveValue (m : ℕ) (d b : ℝ) :=
  if b ≤ d then
    let c := if phase m = 1 then 0 else (d-b)/((m:ℝ)+2)
    2*(d-(c+b/2))^2+(m:ℝ)*(d^2+c^2)+2*d*c
  else if 2*d*((m:ℝ)+1) ≤ b then 0
  else (4*(m:ℝ)+2)*((2*d*((m:ℝ)+1)-b)/(4*(m:ℝ)+2))^2

def exact_cost_stmt : Prop :=
  ∀ (m : ℕ) (d b : ℝ), 0 ≤ d → 0 ≤ b → optimal m d b (curveValue m d b)

theorem exact_cost : exact_cost_stmt := by
  intro m d b hd hb
  unfold curveValue
  by_cases e : b ≤ d
  · rw [if_pos e]
    rcases phase_cases m with h|h
    · simpa [h] using small_even m h d b hb e
    · simpa [h,show (-1:ℝ) ≠ 1 by norm_num] using small_odd m h d b hb e
  · rw [if_neg e]
    split
    · exact free_tracking m d b hd (by assumption)
    · exact large_budget m d b hd (by linarith) (by linarith)

/-! A common bound on the sup change between successive functions pays
for variation along every selected subsequence. -/

def room {X : Type} (T : ℕ) (g : ℕ → X → ℝ) (b : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ t, 0 ≤ a t) ∧
    (∀ t < T, ∀ x, |g t x-g (t+1) x| ≤ a t) ∧ ∑ i ∈ range T, a i ≤ b

lemma step_span {X : Type} {T : ℕ} {g : ℕ → X → ℝ} {a : ℕ → ℝ}
    (h : ∀ t < T, ∀ x, |g t x-g (t+1) x| ≤ a t)
    (x : X) (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ T) :
    |g r x-g s x| ≤ (∑ i ∈ range s, a i) - ∑ i ∈ range r, a i := by
  induction s, hrs using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have e := h k hs x
    have p := ih (by omega)
    rw [sum_range_succ]
    linarith [abs_sub_le (g r x) (g k x) (g (k+1) x)]

def visits_stmt : Prop :=
  ∀ (X : Type) (T m : ℕ) (g : ℕ → X → ℝ) (b : ℝ), room T g b →
    ∀ (x : X) (τ : ℕ → ℕ), Monotone τ → τ (m+1) ≤ T →
      totalVar m (fun i => g (τ i) x) ≤ b

theorem visits : visits_stmt := by
  intro X T m g b cost x τ hτ endT
  obtain ⟨a,ha,step,cap⟩ := cost
  let R (i : ℕ) := ∑ k ∈ range (τ i), a k
  have e : totalVar m (fun i => g (τ i) x) ≤ ∑ i ∈ range (m+1), (R (i+1)-R i) := by
    apply sum_le_sum
    intro i h
    exact step_span step x _ _ (hτ (Nat.le_succ _)) ((hτ (mem_range.mp h)).trans endT)
  rw [sum_range_sub R] at e
  have low : 0 ≤ R 0 := sum_nonneg fun i _ => ha i
  have hi : R (m+1) ≤ ∑ k ∈ range T, a k :=
    sum_le_sum_of_subset_of_nonneg (range_mono endT) fun i _ _ => ha i
  linarith

def variation_price_stmt : Prop :=
  ∀ (X : Type) (T m : ℕ) (g : ℕ → X → ℝ) (b d : ℝ), 0 ≤ d → 0 ≤ b →
    room T g b → ∀ (x : X) (τ : ℕ → ℕ), Monotone τ → τ (m+1) ≤ T →
      curveValue m d b ≤ sse m (alternating d) (fun i => g (τ i) x)

theorem variation_price : variation_price_stmt := by
  intro X T m g b d hd hb cost x τ hτ endT
  obtain ⟨z,_,_,o⟩ := exact_cost m d b hd hb
  exact (le_add_of_nonneg_right (show 0 ≤ sse m z (fun i => g (τ i) x) from
    sum_nonneg fun _ _ => sq_nonneg _)).trans
      (o _ (visits X T m g b cost x τ hτ endT))

/-! In every changed task a visit to a complementary pair of mixed bags
first has the old majority and then the new one. The oriented coordinate
is the value of an odd rule on the negative-majority member. -/

def pairedCost {X : Type} (m : ℕ) (d : ℝ) (s : ℕ → ℝ) (τ : X → ℕ → ℕ)
    (g : ℕ → X → ℝ) (x : X) :=
  ∑ i ∈ range (m+2), (d*s (i/2) - phase i*s (i/2)*g (τ x i) x)^2

def paired_reduction_stmt : Prop :=
  ∀ (X : Type) (m : ℕ) (d : ℝ) (s : ℕ → ℝ) (τ : X → ℕ → ℕ) (g : ℕ → X → ℝ),
    (∀ k, s k = 1 ∨ s k = -1) → ∀ x, pairedCost m d s τ g x =
      sse m (alternating d) (fun i => g (τ x i) x)

theorem paired_reduction : paired_reduction_stmt := by
  intro X m d s τ g hs x
  unfold pairedCost sse alternating
  refine sum_congr rfl ?_
  intro i _
  rcases hs (i/2) with e|e <;> rcases phase_cases i with p|p <;> rw [e,p] <;> ring

def paired_bound_stmt : Prop :=
  ∀ (X : Type) (A : Finset X) (T m : ℕ) (d b : ℝ) (s : ℕ → ℝ) (τ : X → ℕ → ℕ)
    (g : ℕ → X → ℝ), 0 ≤ d → 0 ≤ b → (∀ k, s k = 1 ∨ s k = -1) →
    (∀ x ∈ A, Monotone (τ x) ∧ τ x (m+1) ≤ T) → room T g b →
    (A.card:ℝ)*curveValue m d b ≤ ∑ x ∈ A, pairedCost m d s τ g x

theorem paired_bound : paired_bound_stmt := by
  intro X A T m d b s τ g hd hb hs ht cost
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [paired_reduction X m d s τ g hs x]
  exact variation_price X T m g b d hd hb cost x _ (ht x hx).1 (ht x hx).2

def paired_attainment_stmt : Prop :=
  ∀ (X : Type) (A : Finset X) (T m : ℕ) (d b : ℝ) (s : ℕ → ℝ) (τ : X → ℕ → ℕ),
    0 ≤ d → 0 ≤ b → (∀ k, s k = 1 ∨ s k = -1) →
    ∀ c : ℕ → ℕ, Monotone c → c T ≤ m+1 → (∀ x ∈ A, ∀ i < m+2, c (τ x i) = i) →
    ∃ g : ℕ → X → ℝ, room T g b ∧
      (∑ x ∈ A, pairedCost m d s τ g x) = (A.card:ℝ)*curveValue m d b

theorem paired_attainment : paired_attainment_stmt := by
  intro X A T m d b s τ hd hb hs c hc ht hf
  obtain ⟨z,hz,eq,_⟩ := exact_cost m d b hd hb
  let k : ℕ → Unit → ℝ := fun j _ => z j
  have e : room (m+1) k b := ⟨fun i => |z i-z (i+1)|, fun _ => abs_nonneg _,
    fun _ _ _ => le_rfl,hz⟩
  let g : ℕ → X → ℝ := fun t _ => z (c t)
  refine ⟨g,?_,?_⟩
  · refine ⟨fun i => |z (c i)-z (c (i+1))|,fun _ => abs_nonneg _,
      fun _ _ _ => le_rfl,?_⟩
    cases T with
    | zero => simpa using hb
    | succ t => exact visits Unit (m+1) t k b e () c hc ht
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro x hx
  rw [paired_reduction X m d s τ g hs x,← eq]
  unfold sse
  exact sum_congr rfl fun i hi => by simp only [g,hf x hx i (mem_range.mp hi)]

/-! Both layers of a flattened ReLU network. First the exact SGD identities
at matching gates. Then a pathwise theorem for one neuron per ordered
prompt, in normalized coordinates. -/

def relu (x : ℝ) := max x 0
def gate (x : ℝ) : ℝ := if 0 < x then 1 else 0

def wholeUpdate (b u c η e : ℝ) : ℝ := b - η*e*c*u
def outUpdate (b u η e : ℝ) : ℝ := u - η*e*b

def two_layer_step_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (b u : J → ℝ) (c η e : ℝ),
    let b' (j : J) := wholeUpdate (b j) (u j) c η e
    let u' (j : J) := outUpdate (b j) (u j) η e
    let p := ∑ j, b j * u j
    (∑ j, b' j*u' j) = p-η*e*((∑ j, (b j)^2)+c*(∑ j, (u j)^2)-η*c*e*p) ∧
    ∀ i j, b' i*b' j - c*u' i*u' j =
      (1-c*η^2*e^2)*(b i*b j - c*u i*u j)

theorem two_layer_step : two_layer_step_stmt := by
  intro J _ b u c η e b' u' p
  constructor
  · unfold p
    rw [mul_sum (s := univ) (f := fun j => (u j)^2),
      mul_sum (s := univ) (f := fun j => b j*u j),← sum_add_distrib,
      ← sum_sub_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j _
    unfold b' u' wholeUpdate outUpdate
    ring
  · intro i j
    unfold b' u' wholeUpdate outUpdate
    ring

structure Pair where
  x : ℝ
  y : ℝ

def originPair : Pair := ⟨1,0⟩
def D (p : Pair) := p.x^2-p.y^2
def amp (p : Pair) := p.x^2+p.y^2
def err (r : ℝ) (p : Pair) := (1-r*p.x*p.y)/2

def change (r α I : ℝ) (p : Pair) := 2*α*(err r p-I)
def move (r α I : ℝ) (p : Pair) : Pair :=
  ⟨p.x + change r α I p*p.y,p.y + change r α I p*p.x⟩

def admissible (r α : ℝ) : Prop := 0 < α ∧ 4*r*α ≤ 1
def bounded (r : ℝ) (p : Pair) : Prop :=
  1/2 ≤ D p ∧ D p ≤ 1 ∧ 0 < p.x ∧ 0 ≤ err r p ∧ err r p ≤ 1

def gain (r α I : ℝ) (p : Pair) := r*amp p+change r α I p*(1-2*err r p)

def pair_step_stmt : Prop :=
  ∀ (p : Pair) (r α I : ℝ),
    let t := change r α I p
    let q := move r α I p
    D q = (1-t^2)*D p ∧ amp q = (1+t^2)*amp p + 4*t*p.x*p.y ∧
    q.x+q.y = (1+t)*(p.x+p.y) ∧
    err r q = err r p + α*gain r α I p*(I-err r p)

theorem pair_step : pair_step_stmt := by
  intro p r α I
  simp only [move,gain,change,D,amp,err]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

def initial_bounds_stmt : Prop := ∀ r : ℝ, bounded r originPair ∧ D originPair = 1

theorem initial_bounds : initial_bounds_stmt := by
  intro r
  norm_num [bounded,originPair,D,err]

/-! The scale r is B²/(sqrt(c) d), α is the physical step times
sqrt(c) d, and y is the oriented readout times sqrt(c)/B. -/

def normalized_layers_stmt : Prop :=
  ∀ (p : Pair) (B d s σ η I : ℝ), 0 < B → 0 < d → 0 < σ → s^2 = 1 →
    let r := B^2/(σ*d)
    let α := η*σ*d
    let b := B*p.x
    let u := s*B*p.y/σ
    let e := b*u - d*s*(1-2*I)
    let q := move r α I p
    wholeUpdate b u (σ^2) η e = B*q.x ∧ outUpdate b u η e = s*B*q.y/σ ∧
    (b*u-d*s)^2 = 4*d^2*(err r p)^2

theorem normalized_layers : normalized_layers_stmt := by
  intro p B d s σ η I hB hd hσ hs
  simp only [wholeUpdate,outUpdate,move,change,err]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination (norm := ring) (-(p.y * η * (B^2 * p.x * p.y -
      d*σ*(1 - 2*I)))) * hs
  · field_simp
    ring
  · rw [show B*p.x*(s*B*p.y/σ)-d*s = s*(B^2*p.x*p.y/σ-d) by ring,mul_pow,hs]
    field_simp
    ring

def pair_shape_stmt : Prop :=
  ∀ (r : ℝ) (p : Pair), 4 ≤ r → bounded r p →
    1/2 ≤ p.x^2 ∧ p.x^2 ≤ 9/8 ∧ p.y^2 ≤ 1/8 ∧
    1/2 ≤ amp p ∧ amp p ≤ 5/4 ∧
    |p.x-1| ≤ 1/2 ∧ 1/4 ≤ p.x+p.y ∧ p.x+p.y ≤ 2

theorem pair_shape : pair_shape_stmt := by
  intro r p hr hp
  obtain ⟨a,b,c,m,l⟩ := hp
  unfold D at a b
  unfold err at m l
  have low : 1/2 ≤ p.x^2 := by linarith [sq_nonneg p.y]
  have up : p.x*p.y ≤ 1/4 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right hr
      (show 0 ≤ p.x*p.y by linarith)]
  have lo : -1/4 ≤ p.x*p.y := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonpos_right hr
      (show p.x*p.y ≤ 0 by linarith)]
  have sq : (p.x*p.y)^2 ≤ 1/16 := by nlinarith
  have small : p.y^2 ≤ 1/8 := by
    rw [mul_pow] at sq
    nlinarith [mul_le_mul_of_nonneg_right low (sq_nonneg p.y)]
  have xu : p.x^2 ≤ 9/8 := by linarith
  have lb : 2/3 ≤ p.x := by nlinarith
  have ub : p.x ≤ 3/2 := by nlinarith
  have yl : -3/8 ≤ p.y := by nlinarith
  have yu : p.y ≤ 3/8 := by nlinarith
  unfold amp
  exact ⟨low,xu,small,by linarith [sq_nonneg p.y],by linarith,
    abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma admissible_bounds {r α : ℝ} (hr : 4 ≤ r) (ha : admissible r α) :
    0 < α ∧ α ≤ 1/16 := by
  obtain ⟨x,y⟩ := ha
  exact ⟨x,by nlinarith⟩

def step_control_stmt : Prop :=
  ∀ (r α I : ℝ) (p : Pair), 4 ≤ r → admissible r α → I ∈ Set.Icc (0:ℝ) 1 →
    bounded r p → |change r α I p| ≤ 2*α ∧ |change r α I p| ≤ 1/8 ∧
      r/4 ≤ gain r α I p ∧ gain r α I p ≤ 2*r ∧
      0 < α*gain r α I p ∧ α*gain r α I p ≤ 1/2

theorem step_control : step_control_stmt := by
  intro r α I p hr ha hi hp
  obtain ⟨l,u⟩ := admissible_bounds hr ha
  obtain ⟨l',u'⟩ := hi
  obtain ⟨_,_,_,lo,up,_⟩ := pair_shape r p hr hp
  obtain ⟨_,_,_,a,b⟩ := hp
  have c : |change r α I p| ≤ 2*α := by
    rw [abs_le,change]
    constructor <;> nlinarith
  have t : |change r α I p| ≤ 1/8 := by linarith
  have sm : |1-2*err r p| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have y : |change r α I p*(1-2*err r p)| ≤ 1/8 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left sm (abs_nonneg (change r α I p))]
  obtain ⟨f,g⟩ := abs_le.mp y
  have gl : r/4 ≤ gain r α I p := by unfold gain; nlinarith
  have gu : gain r α I p ≤ 2*r := by unfold gain; nlinarith
  have gp : 0 < gain r α I p := by linarith
  refine ⟨c,t,gl,gu,mul_pos l gp,?_⟩
  nlinarith [ha.2]

def step_stable_stmt : Prop :=
  ∀ (r α I : ℝ) (p : Pair), 4 ≤ r → admissible r α → I ∈ Set.Icc (0:ℝ) 1 →
    bounded r p →
    let q := move r α I p
    D p - 4*α^2 ≤ D q ∧ D q ≤ D p ∧ 0 < q.x ∧
    0 ≤ err r q ∧ err r q ≤ 1 ∧ |err r q-err r p| ≤ 2*r*α

theorem step_stable : step_stable_stmt := by
  intro r α I p hr ha hi hp q
  obtain ⟨c,t,_,gu,gp,s⟩ := step_control r α I p hr ha hi hp
  obtain ⟨l,u⟩ := hi
  obtain ⟨ld,ud,px,le,ue⟩ := hp
  obtain ⟨xx,_,yy,_⟩ := pair_shape r p hr ⟨ld,ud,px,le,ue⟩
  obtain ⟨d,_,_,e⟩ := pair_step p r α I
  have high : 0 ≤ (change r α I p)^2*D p :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have sq : (change r α I p)^2 ≤ (2*α)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) c 2
  have small : (change r α I p)^2*D p ≤ 4*α^2 := by
    linarith only [sq,mul_le_mul_of_nonneg_left ud (sq_nonneg (change r α I p))]
  change D q = _ at d
  change err r q = _ at e
  refine ⟨by linarith only [d,small],by linarith only [d,high],?_,?_,?_,?_⟩
  · have y : |p.y| ≤ 1 := abs_le.mpr ⟨by nlinarith only [yy],by nlinarith only [yy]⟩
    have low : 1/2 ≤ p.x := by nlinarith only [px,xx]
    have m : |change r α I p*p.y| ≤ 1/8 := by
      rw [abs_mul]
      linarith only [t,mul_le_mul_of_nonneg_left y (abs_nonneg (change r α I p))]
    change 0 < p.x + change r α I p*p.y
    linarith only [low,(abs_le.mp m).1]
  · rw [e]
    linarith only [mul_nonneg gp.le l,mul_nonneg (show 0 ≤ 1-α*gain r α I p by linarith) le]
  · rw [e]
    linarith only [mul_le_mul_of_nonneg_left u gp.le,
      mul_le_mul_of_nonneg_left ue (show 0 ≤ 1-α*gain r α I p by linarith)]
  · rw [e,add_sub_cancel_left,abs_mul,abs_of_pos gp]
    have a : |I-err r p| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith only [mul_le_mul_of_nonneg_left a gp.le,mul_le_mul_of_nonneg_left gu ha.1.le]

def log_remainder_stmt : Prop :=
  ∀ t : ℝ, |t| ≤ 1/2 → 0 ≤ t-Real.log (1+t) ∧ t-Real.log (1+t) ≤ 2*t^2

theorem log_remainder : log_remainder_stmt := by
  intro t ht
  have x : 0 < 1+t := by linarith [(abs_le.mp ht).1]
  have a := Real.log_le_sub_one_of_pos x
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr x)
  rw [Real.log_inv] at b
  have e : (1+t)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ x).mpr
    (by linarith [(abs_le.mp ht).1])
  have k : t+((1+t)⁻¹-1) = t^2*(1+t)⁻¹ := by field_simp; ring
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg t)]

def massLog (p : Pair) := -Real.log (p.x+p.y)/2
def weightLog (r : ℝ) (p : Pair) := massLog p/2 + r*amp p/16

def primitive_range_stmt : Prop :=
  ∀ (r : ℝ) (p : Pair), 4 ≤ r → bounded r p →
    |massLog p| ≤ r ∧ |weightLog r p| ≤ r

theorem primitive_range : primitive_range_stmt := by
  intro r p hr hp
  obtain ⟨_,_,_,l,u,_,lo,hi⟩ := pair_shape r p hr hp
  have x : 0 < p.x+p.y := by linarith
  have a := Real.log_le_sub_one_of_pos x
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr x)
  rw [Real.log_inv] at b
  have c : (p.x+p.y)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ x).mpr (by linarith)
  unfold weightLog massLog
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith

def primitive_step_stmt : Prop :=
  ∀ (r α I : ℝ) (p : Pair), 4 ≤ r → admissible r α → I ∈ Set.Icc (0:ℝ) 1 →
    bounded r p →
    let q := move r α I p
    |massLog q - massLog p - α*(I-err r p)| ≤ r*α^2 ∧
    |weightLog r q-weightLog r p - α*(err r p*(I-err r p))| ≤ r*α^2

theorem primitive_step : primitive_step_stmt := by
  intro r α I p hr ha hi hp q
  let t := change r α I p
  obtain ⟨small,sm,_⟩ := step_control r α I p hr ha hi hp
  change |t| ≤ 1/8 at sm
  obtain ⟨_,_,_,al,au,_,l,_⟩ := pair_shape r p hr hp
  obtain ⟨_,ax,add,_⟩ := pair_step p r α I
  change q.x+q.y = (1+t)*(p.x+p.y) at add
  change amp q = (1+t^2)*amp p + 4*t*p.x*p.y at ax
  have x : 0 < 1+t := by linarith [(abs_le.mp sm).1]
  have y : 0 < p.x+p.y := by linarith
  have sq : t^2 ≤ 4*α^2 := by
    rw [← sq_abs,show 4*α^2 = (2*α)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) small _
  have log : massLog q - massLog p - α*(I-err r p) =
      (t - Real.log (1+t))/2 := by
    unfold massLog
    rw [add,Real.log_mul x.ne' y.ne']
    unfold t change
    ring
  have w : weightLog r q-weightLog r p-α*(err r p*(I-err r p)) =
      (massLog q-massLog p-α*(I-err r p))/2 + r*(t^2*amp p)/16 := by
    unfold weightLog
    rw [ax]
    unfold t change err
    ring
  obtain ⟨u,v⟩ := log_remainder t (by linarith)
  have ql : 0 ≤ r*(t^2*amp p) := by
    have z : 0 ≤ amp p := by linarith
    have rr : 0 ≤ r := by linarith
    positivity
  have qh : r*(t^2*amp p) ≤ r*(5*α^2) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left au (sq_nonneg t)]
  have k : 4*α^2 ≤ r*α^2 := mul_le_mul_of_nonneg_right hr (sq_nonneg α)
  rw [w,log]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [sq_nonneg α]

abbrev Rows (X : Type) := X → Pair
def learn {X : Type} (r α I : ℝ) (x : X) (p : Rows X) : Rows X :=
  fun y => if y=x then move r α I (p y) else p y

structure Course (X : Type) where
  r : ℝ
  rate : ℕ → ℝ
  visit : ℕ → X
  flip : ℕ → ℝ
  initScale : 4 ≤ r
  decreasing : Antitone rate
  allowed : ∀ j, admissible r (rate j)
  energy : ∀ t, 4*(∑ j ∈ range t, (rate j)^2) ≤ 1/2
  labels : ∀ j, flip j ∈ Set.Icc (0:ℝ) 1

def train {X : Type} (C : Course X) : ℕ → Rows X
  | 0 => fun _ => originPair
  | n+1 => learn C.r (C.rate n) (C.flip n) (C.visit n) (train C n)

def atVisit {X : Type} (C : Course X) (t : ℕ) := err C.r (train C t (C.visit t))

def invariant_stmt : Prop :=
  ∀ (X : Type) (C : Course X) (t : ℕ) (x : X),
    1-4*(∑ j ∈ range t, (C.rate j)^2) ≤ D (train C t x) ∧ bounded C.r (train C t x)

theorem invariant : invariant_stmt := by
  intro X C t x
  induction t with
  | zero =>
    obtain ⟨a,b⟩ := initial_bounds C.r
    exact ⟨by simp [train,b],a⟩
  | succ t ih =>
    obtain ⟨lo,hp⟩ := ih
    by_cases h : x=C.visit t
    · have e : train C (t+1) x = move C.r (C.rate t) (C.flip t) (train C t x) := by
        simp [train,learn,h]
      obtain ⟨a,b,c,f,g,_⟩ := step_stable C.r _ _ _ C.initScale (C.allowed t)
        (C.labels t) hp
      rw [e]
      have m := C.energy (t+1)
      rw [sum_range_succ] at m ⊢
      exact ⟨by linarith,by linarith,b.trans hp.2.1,c,f,g⟩
    · rw [train,learn,if_neg h,sum_range_succ]
      exact ⟨by linarith [sq_nonneg (C.rate t)],hp⟩

def actual_gates_stmt : Prop :=
  ∀ (X : Type) (C : Course X) (G B₀ : X → X → ℝ),
    (∀ x, B₀ x x = 1) → (∀ x y, x ≠ y → B₀ x y ≤ -1) →
    (∀ x, G x x = 1) → (∀ x y, |G x y| ≤ 1) →
    ∀ (t : ℕ) (x y : X),
      let b := B₀ x y + ((train C t x).x - 1)*G x y
      gate b = (if x=y then 1 else 0) ∧
      relu b = (if x=y then (train C t x).x else 0)

theorem actual_gates : actual_gates_stmt := by
  intro X C G B₀ diag off unit cross t x y b
  have k := (invariant X C t x).2
  obtain ⟨_,_,_,_,_,corr,_⟩ := pair_shape _ _ C.initScale k
  by_cases h : x=y
  · have e : b = (train C t x).x := by
      unfold b
      rw [← h,diag,unit]
      ring
    have pos := k.2.2.1
    rw [if_pos h,if_pos h,e,gate,if_pos pos,relu,max_eq_left pos.le]
    exact ⟨rfl,rfl⟩
  · have a := off x y h
    have c : |((train C t x).x-1)*G x y| ≤ 1/2 := by
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left (cross x y) (abs_nonneg ((train C t x).x-1))]
    have ne : b < 0 := by unfold b; linarith [(abs_le.mp c).2]
    simp only [if_neg h,gate,if_neg (not_lt.mpr ne.le),relu,max_eq_right ne.le,and_self]

def pre {X : Type} (C : Course X) (G B₀ : X → X → ℝ) (t : ℕ) (x y : X) :=
  B₀ x y + ((train C t x).x - 1)*G x y

def output {X : Type} [Fintype X] (C : Course X) (G B₀ : X → X → ℝ)
    (s : X → ℝ) (t : ℕ) (i : X) :=
  C.r * ∑ x, (train C t x).y * s x * relu (pre C G B₀ t x i)

structure Detector (X : Type) where
  start : X → X → ℝ
  gram : X → X → ℝ
  sign : X → ℝ
  diag : ∀ x, start x x = 1
  off : ∀ x y, x ≠ y → start x y ≤ -1
  unit : ∀ x, gram x x = 1
  cross : ∀ x y, |gram x y| ≤ 1
  signed : ∀ x, (sign x)^2 = 1

def net_eval_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C : Course X) (M : Detector X) (t : ℕ) (i : X),
    output C M.gram M.start M.sign t i =
      M.sign i*(1-2*err C.r (train C t i))

theorem net_eval : net_eval_stmt := by
  intro X _ C M t i
  have e (x : X) : relu (pre C M.gram M.start t x i) =
      if x=i then (train C t x).x else 0 :=
    (actual_gates X C _ _ M.diag M.off M.unit M.cross t x i).2
  simp [output,e,err]
  ring

def net_dynamics_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C : Course X) (M : Detector X) (t : ℕ),
    let i := C.visit t
    let residual := M.sign i*(1-2*C.flip t)-output C M.gram M.start M.sign t i
    let b := pre C M.gram M.start
    ∀ x y,
    b (t+1) x y = b t x y + C.rate t*residual*M.sign x *
      gate (b t x i)*(train C t x).y * M.gram x y ∧
    (train C (t+1) x).y =
      (train C t x).y + C.rate t*residual*M.sign x*relu (b t x i)

theorem net_dynamics : net_dynamics_stmt := by
  intro X _ C M t i residual b x y
  obtain ⟨g,l⟩ := actual_gates X C _ _ M.diag M.off M.unit M.cross t x i
  change gate (b t x i) = _ at g
  change relu (b t x i) = _ at l
  rw [g,l]
  by_cases a : x=i
  · have f : C.rate t*residual*M.sign x = change C.r (C.rate t) (C.flip t) (train C t x) := by
      unfold residual
      rw [net_eval X _ M t i,← a]
      unfold change
      linear_combination (norm := ring) 2*C.rate t*(err C.r (train C t x)-C.flip t) *
        M.signed x
    rw [f,if_pos a,if_pos a]
    have e : train C (t+1) x = move C.r (C.rate t) (C.flip t) (train C t x) := by
      rw [train,learn,if_pos a]
    unfold b pre
    rw [e]
    unfold move
    constructor <;> ring
  · have e : train C (t+1) x = train C t x := by rw [train,learn,if_neg a]
    simp [a,b,pre,e]

/-! Removing the learning-rate weights by summation by parts. -/

def remove_steps_stmt : Prop :=
  ∀ (α P h : ℕ → ℝ) (K R : ℝ), Antitone α → (∀ n, 0 < α n) →
    (∀ n, |P n| ≤ K) →
    (∀ n, |P (n+1)-P n-α n*h n| ≤ R*(α n)^2) →
    ∀ N, |∑ j ∈ range N, h j| ≤ 2*K/(α N) + R*∑ j ∈ range N, α j

theorem remove_steps : remove_steps_stmt := by
  intro α P h K R anti pos hp hs N
  let w (n : ℕ) := (α n)⁻¹
  have wn (n : ℕ) : 0 ≤ w n := (inv_pos.mpr (pos n)).le
  have pw (n : ℕ) : |P n*w n| ≤ K*w n := by
    rw [abs_mul,abs_of_nonneg (wn n)]
    exact mul_le_mul_of_nonneg_right (hp n) (wn n)
  have aux (n : ℕ) : |(∑ j ∈ range n, h j) - P n*w n| ≤
      K*w n + R*(∑ j ∈ range n, α j) := by
    induction n with
    | zero => simpa using pw 0
    | succ n ih =>
      have inc : 0 ≤ w (n+1)-w n :=
        sub_nonneg.mpr ((inv_le_inv₀ (pos n) (pos (n+1))).mpr (anti (Nat.le_succ _)))
      have e : |P (n+1)*(w (n+1)-w n)| ≤ K*(w (n+1)-w n) := by
        rw [abs_mul,abs_of_nonneg inc]
        exact mul_le_mul_of_nonneg_right (hp (n+1)) inc
      have step : |(P (n+1)-P n)*w n - h n| ≤ R*α n := by
        have m := mul_le_mul_of_nonneg_right (hs n) (wn n)
        nth_rw 1 [← abs_of_nonneg (wn n)] at m
        rw [← abs_mul] at m
        rw [show (P (n+1)-P n-α n*h n)*w n =
          (P (n+1)-P n)*w n - h n by
            unfold w
            have := pos n
            field_simp,
          show R*(α n)^2*w n = R*α n by
            unfold w
            have := pos n
            field_simp] at m
        exact m
      rw [sum_range_succ,sum_range_succ]
      obtain ⟨il,iu⟩ := abs_le.mp ih
      obtain ⟨el,eu⟩ := abs_le.mp e
      obtain ⟨sl,su⟩ := abs_le.mp step
      rw [abs_le]
      constructor <;> linarith
  have e := abs_le.mp (aux N)
  have k := abs_le.mp (pw N)
  rw [div_eq_mul_inv]
  change _ ≤ 2*K*w N + _
  rw [abs_le]
  constructor <;> linarith

def bank {X : Type} (C : Course X) (S : Finset X) (P : Pair → ℝ) (t : ℕ) :=
  ∑ x ∈ S, P (train C t x)

def paid {X : Type} (C : Course X) (S : Finset X) (f : ℕ → ℝ) (t : ℕ) :=
  if C.visit t ∈ S then f t else 0

def allowance {X : Type} (C : Course X) (S : Finset X) (N : ℕ) :=
  2*((S.card:ℝ)*C.r)/(C.rate N) + C.r*∑ j ∈ range N, C.rate j

lemma allowance_pos {X : Type} (C : Course X) (S : Finset X) (N : ℕ) :
    0 ≤ allowance C S N := by
  have a : 0 < C.r := by linarith [C.initScale]
  have b := (C.allowed N).1
  have v : 0 ≤ ∑ j ∈ range N, C.rate j := sum_nonneg fun j _ => (C.allowed j).1.le
  unfold allowance
  positivity

lemma bank_delta {X : Type} (C : Course X) (S : Finset X) (P : Pair → ℝ) (t : ℕ) :
    bank C S P (t+1)-bank C S P t =
    if C.visit t ∈ S then
      P (move C.r (C.rate t) (C.flip t) (train C t (C.visit t))) -
        P (train C t (C.visit t)) else 0 := by
  unfold bank
  rw [← sum_sub_distrib]
  by_cases h : C.visit t ∈ S
  · rw [if_pos h,sum_eq_single_of_mem (C.visit t) h]
    · simp [train,learn]
    · intro y _ ne
      simp [train,learn,ne]
  · rw [if_neg h]
    apply sum_eq_zero
    intro y hy
    have ne : y ≠ C.visit t := by rintro rfl; contradiction
    simp [train,learn,ne]

def path_moment_stmt : Prop :=
  ∀ (X : Type) (C : Course X) (S : Finset X) (P : Pair → ℝ) (f : ℕ → ℝ),
    (∀ p, bounded C.r p → |P p| ≤ C.r) →
    (∀ t, let p := train C t (C.visit t)
      |P (move C.r (C.rate t) (C.flip t) p)-P p - C.rate t*f t| ≤ C.r*(C.rate t)^2) →
    ∀ N, |∑ t ∈ range N, paid C S f t| ≤ allowance C S N

theorem path_moment : path_moment_stmt := by
  intro X C S P f hp hf N
  apply remove_steps C.rate (bank C S P) (paid C S f) _ _ C.decreasing
    (fun n => (C.allowed n).1) _ _ N
  · intro t
    unfold bank
    rw [← nsmul_eq_mul,← sum_const]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hp _ (invariant X C t x).2)
  · intro t
    rw [bank_delta,paid]
    split_ifs
    · exact hf t
    · have h : 0 < C.r := by linarith [C.initScale]
      rw [mul_zero,sub_zero,abs_zero]
      positivity

def mistaken {X : Type} (C : Course X) (N : ℕ) := ∑ j ∈ range N, C.flip j

def overfit {X : Type} (C : Course X) (N : ℕ) := ∑ j ∈ range N, (atVisit C j)^2

def moments_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C : Course X) (S : Finset X),
    (∀ j, C.visit j ∉ S → C.flip j = 0) → ∀ N,
      |mistaken C N - ∑ j ∈ range N, paid C S (atVisit C) j| ≤ allowance C S N ∧
      |(∑ j ∈ range N, C.flip j * atVisit C j) - overfit C N| ≤ allowance C univ N

theorem moments : moments_stmt := by
  intro X _ C S onlyS N
  constructor
  · have h := path_moment X C S massLog (fun t => C.flip t - atVisit C t)
      (fun p hp => (primitive_range C.r p C.initScale hp).1)
      (fun t => (primitive_step _ _ _ _ C.initScale (C.allowed t) (C.labels t)
        (invariant X C t (C.visit t)).2).1) N
    unfold mistaken
    rw [← sum_sub_distrib]
    have e (t : ℕ) : C.flip t - paid C S (atVisit C) t =
        paid C S (fun j => C.flip j - atVisit C j) t := by
      by_cases a : C.visit t ∈ S
      · simp [paid,a]
      · simp [paid,a,onlyS t a]
    simp_rw [e]
    exact h
  · have h := path_moment X C univ (weightLog C.r)
      (fun t => atVisit C t*(C.flip t-atVisit C t))
      (fun p hp => (primitive_range C.r p C.initScale hp).2)
      (fun t => (primitive_step _ _ _ _ C.initScale (C.allowed t) (C.labels t)
        (invariant X C t (C.visit t)).2).2) N
    unfold overfit
    rw [← sum_sub_distrib]
    have e (t : ℕ) : C.flip t*atVisit C t-(atVisit C t)^2 =
        paid C univ (fun j => atVisit C j*(C.flip j - atVisit C j)) t := by
      simp only [paid,mem_univ,if_true]
      ring
    simp_rw [e]
    exact h

def freq {X : Type} (C : Course X) (S : Finset X) (N : ℕ) :=
  ∑ j ∈ range N, paid C S (fun _ => 1) j

def selected_lower_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C : Course X) (S : Finset X),
    (∀ j, C.visit j ∉ S → C.flip j = 0) → ∀ N, 0 < freq C S N →
    (mistaken C N)^2/freq C S N - 2*allowance C S N ≤ overfit C N

theorem selected_lower : selected_lower_stmt := by
  intro X _ C S hf N pos
  let m := mistaken C N / freq C S N
  have a : 0 ≤ mistaken C N := sum_nonneg fun j _ => (C.labels j).1
  have b : mistaken C N ≤ freq C S N := by
    apply sum_le_sum
    intro j _
    unfold paid
    by_cases e : C.visit j ∈ S
    · rw [if_pos e]
      exact (C.labels j).2
    rw [if_neg e,hf j e]
  have m0 : 0 ≤ m := div_nonneg a pos.le
  have m1 : m ≤ 1 := (div_le_one pos).mpr b
  have point (j : ℕ) :
      2*m*paid C S (atVisit C) j - m^2*paid C S (fun _ => 1) j ≤
        (atVisit C j)^2 := by
    unfold paid
    split
    · nlinarith [sq_nonneg (atVisit C j-m)]
    · simp [sq_nonneg]
  have k := sum_le_sum (s := range N) fun j _ => point j
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at k
  change 2*m*(∑ j ∈ range N, paid C S (atVisit C) j)-m^2*freq C S N ≤ overfit C N at k
  have e : 2*m*mistaken C N - m^2*freq C S N = (mistaken C N)^2/freq C S N := by
    unfold m
    field_simp
    ring
  have v := (abs_le.mp (moments X C S hf N).1).2
  rw [← e]
  linarith only [k,mul_le_mul_of_nonneg_left v m0,
    mul_le_mul_of_nonneg_right m1 (allowance_pos C S N)]

def credit {X : Type} (C : Course X) (S : Finset X) (μ : ℝ)
    (bankroll : ℕ → X → ℝ) : Prop :=
  (∀ t x, bankroll t x ∈ Set.Icc (0:ℝ) 1) ∧
  (∀ t x, x ≠ C.visit t → bankroll (t+1) x = bankroll t x) ∧
  (∀ t, C.flip t - μ*paid C S (fun _ => 1) t ≤
    bankroll t (C.visit t)-bankroll (t+1) (C.visit t))

def saved {X : Type} [Fintype X] (C : Course X) (bankroll : ℕ → X → ℝ) (t : ℕ) :=
  ∑ x, bankroll t x * err C.r (train C t x)

def credit_step_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C : Course X) (S : Finset X) (μ : ℝ)
    (v : ℕ → X → ℝ), credit C S μ v → ∀ t,
    C.flip t*atVisit C t - μ*paid C S (atVisit C) t ≤
      saved C v t - saved C v (t+1) + 2*C.r*C.rate t

theorem credit_step : credit_step_stmt := by
  intro X _ C S μ v hv t
  let x := C.visit t
  have e : saved C v t - saved C v (t+1) =
      v t x * atVisit C t - v (t+1) x * err C.r (train C (t+1) x) := by
    unfold saved
    rw [← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ x)]
    · rfl
    · intro y _ hy
      have eq : train C (t+1) y = train C t y := by rw [train,learn,if_neg hy]
      rw [hv.2.1 t y hy,eq,sub_self]
  have a := (invariant X C t x).2
  have ht : train C (t+1) x = move C.r (C.rate t) (C.flip t) (train C t x) := by
    rw [train,learn,if_pos rfl]
  have u : |err C.r (train C (t+1) x)-atVisit C t| ≤ 2*C.r*C.rate t := by
    rw [ht]
    exact (step_stable _ _ _ _ C.initScale (C.allowed t) (C.labels t) a).2.2.2.2.2
  have l : 0 ≤ atVisit C t := a.2.2.2.1
  have d : paid C S (atVisit C) t = paid C S (fun _ => 1) t * atVisit C t := by
    unfold paid
    split <;> simp
  rw [d,e]
  have k := mul_le_mul_of_nonneg_right (hv.2.2 t) l
  have z := hv.1 (t+1) x
  have w : 0 ≤ 2*C.r*C.rate t := (abs_nonneg _).trans u
  have j := mul_le_mul_of_nonneg_left (abs_le.mp u).2 z.1
  have b := mul_le_mul_of_nonneg_right z.2 w
  change (C.flip t - μ*paid C S (fun _ => 1) t)*atVisit C t ≤ (v t x-v (t+1) x)*atVisit C t at k
  linarith only [j,k,b]

def selected_upper_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C : Course X) (S : Finset X) (μ : ℝ),
    (∀ j, C.visit j ∉ S → C.flip j = 0) → 0 ≤ μ →
    (∃ v, credit C S μ v) → ∀ N, overfit C N ≤
      μ*(mistaken C N + allowance C S N) + Fintype.card X +
        2*C.r*(∑ j ∈ range N, C.rate j) + allowance C univ N

theorem selected_upper : selected_upper_stmt := by
  intro X _ C S μ hf hm hv N
  obtain ⟨v,hv⟩ := hv
  have s := sum_le_sum (s := range N) fun j _ => credit_step X C S μ v hv j
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_range_sub' (saved C v),← mul_sum] at s
  have lo : 0 ≤ saved C v N := sum_nonneg fun x _ =>
    mul_nonneg (hv.1 N x).1 (invariant X C N x).2.2.2.2.1
  have hi : saved C v 0 ≤ (Fintype.card X:ℝ) := by
    refine le_trans (b := ∑ _x : X, (1:ℝ)) ?_ (by simp)
    apply sum_le_sum
    intro x _
    have a := (invariant X C 0 x).2.2.2.2
    exact (mul_le_mul_of_nonneg_right (hv.1 0 x).2 a.1).trans (by rw [one_mul]; exact a.2)
  obtain ⟨a,b⟩ := moments X C S hf N
  linarith only [s,lo,hi,(abs_le.mp b).1,mul_le_mul_of_nonneg_left (abs_le.mp a).1 hm]

def charge {X : Type} (C : Course X) (S : Finset X) (μ : ℝ) (t : ℕ) (x : X) :=
  if x=C.visit t then C.flip t-μ*paid C S (fun _ => 1) t else 0

def prefixCharge {X : Type} (C : Course X) (S : Finset X) (μ : ℝ) (t : ℕ) (x : X) :=
  ∑ j ∈ range t, charge C S μ j x

def owed {X : Type} (C : Course X) (S : Finset X) (μ : ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | t+1, x => max 0 (owed C S μ t x + charge C S μ t x)

def separated {X : Type} (C : Course X) (S : Finset X) (μ : ℝ) : Prop :=
  ∀ x i j, i ≤ j → prefixCharge C S μ j x - prefixCharge C S μ i x ≤ 1

lemma owed_pos {X : Type} (C : Course X) (S : Finset X) (μ : ℝ) (t : ℕ) (x : X) :
    0 ≤ owed C S μ t x := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact le_max_left _ _

lemma last_clear {X : Type} (C : Course X) (S : Finset X) (μ : ℝ) (t : ℕ) (x : X) :
    ∃ i ≤ t, owed C S μ t x = prefixCharge C S μ t x - prefixCharge C S μ i x := by
  induction t with
  | zero => exact ⟨0,le_rfl,by simp [owed]⟩
  | succ t ih =>
    obtain ⟨i,lo,step⟩ := ih
    rw [owed]
    rcases le_total 0 (owed C S μ t x + charge C S μ t x) with h|h
    · refine ⟨i,by omega,?_⟩
      rw [max_eq_right h,step]
      unfold prefixCharge
      rw [sum_range_succ]
      ring
    · exact ⟨t+1,le_rfl,by rw [max_eq_left h,sub_self]⟩

def spacing_credit_stmt : Prop :=
  ∀ (X : Type) (C : Course X) (S : Finset X) (μ : ℝ),
    separated C S μ → ∃ v, credit C S μ v

theorem spacing_credit : spacing_credit_stmt := by
  intro X C S μ sep
  refine ⟨fun t x => 1-owed C S μ t x,?_,?_,?_⟩
  · intro t x
    obtain ⟨i,le,e⟩ := last_clear C S μ t x
    have h : owed C S μ t x ≤ 1 := e.trans_le (sep x i t le)
    exact ⟨sub_nonneg.mpr h,sub_le_self _ (owed_pos C S μ t x)⟩
  · intro t x ne
    change 1-owed C S μ (t+1) x = 1-owed C S μ t x
    rw [owed,charge,if_neg ne,add_zero,max_eq_right (owed_pos C S μ t x)]
  · intro t
    change C.flip t - μ*paid C S (fun _ => 1) t ≤
      (1-owed C S μ t (C.visit t))-(1-owed C S μ (t+1) (C.visit t))
    rw [owed,charge,if_pos rfl]
    linarith [le_max_right (0:ℝ)
      (owed C S μ t (C.visit t)+(C.flip t-μ*paid C S (fun _ => 1) t))]

def postLoss {X : Type} [Fintype X] (C : Course X) (M : Detector X) (N : ℕ) :=
  ∑ j ∈ range N,
  (output C M.gram M.start M.sign (j+1) (C.visit (j+1))-M.sign (C.visit (j+1)))^2

def aligned_score_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C : Course X) (M : Detector X) (N : ℕ),
    postLoss C M N/4 = overfit C N + (atVisit C N)^2 - (atVisit C 0)^2

theorem aligned_score : aligned_score_stmt := by
  intro X _ C M N
  let f (j : ℕ) := (atVisit C j)^2
  have direct (t : ℕ) :
      (output C M.gram M.start M.sign t (C.visit t)-M.sign (C.visit t))^2 =
        4*f t := by
    rw [net_eval X C M t,show M.sign (C.visit t)*(1-2*err C.r (train C t (C.visit t))) -
        M.sign (C.visit t) = -2*M.sign (C.visit t)*atVisit C t by unfold atVisit; ring]
    rw [mul_pow,mul_pow,M.signed]
    unfold f
    ring
  unfold postLoss
  simp_rw [direct]
  rw [← mul_sum]
  have a : (∑ j ∈ range N, f (j+1)) + f 0 = overfit C N + f N :=
    (sum_range_succ' f N).symm.trans (sum_range_succ f N)
  change 4*(∑ j ∈ range N, f (j+1))/4 = overfit C N + f N - f 0
  linarith

def trained_bounds_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (C : Course X) (M : Detector X) (S : Finset X)
      (μ : ℝ), (∀ t, C.visit t ∉ S → C.flip t = 0) → 0 ≤ μ →
    separated C S μ → ∀ N, 0 < freq C S N →
    (mistaken C N)^2/freq C S N - 2*allowance C S N - 1 ≤ postLoss C M N/4 ∧
    postLoss C M N/4 ≤ μ*(mistaken C N + allowance C S N) + Fintype.card X +
        2*C.r*(∑ j ∈ range N, C.rate j) + allowance C univ N + 1

theorem trained_bounds : trained_bounds_stmt := by
  intro X _ C M S μ hf hm sep N pos
  have l := selected_lower X C S hf N pos
  have u := selected_upper X C S μ hf hm (spacing_credit X C S μ sep) N
  have k (i : ℕ) : (atVisit C i)^2 ≤ 1 := by
    have a := (invariant X C i (C.visit i)).2.2.2.2
    exact (pow_le_pow_left₀ a.1 a.2 2).trans (by norm_num)
  rw [aligned_score X C M N]
  exact ⟨by linarith [k 0,sq_nonneg (atVisit C N)],by linarith [k N,sq_nonneg (atVisit C 0)]⟩

def signedBit (b : Bool) : ℝ := if b then 1 else -1

lemma bit_unit (b : Bool) : (signedBit b)^2 = 1 := by cases b <;> norm_num [signedBit]

def align {X J : Type} [Fintype J] (bits : X → J → Bool) (x y : X) :=
  ∑ j, signedBit (bits x j)*signedBit (bits y j)

lemma align_same {X J : Type} [Fintype J] (bits : X → J → Bool) (x : X) :
    align bits x x = (Fintype.card J:ℝ) := by
  simp [align,← sq,bit_unit]

lemma align_bound {X J : Type} [Fintype J] (bits : X → J → Bool) (x y : X) :
    |align bits x y| ≤ (Fintype.card J:ℝ) := by
  unfold align
  apply (abs_sum_le_sum_abs _ _).trans
  have a (j : J) : |signedBit (bits x j)*signedBit (bits y j)| = 1 := by
    cases h : bits x j <;> cases g : bits y j <;> simp [signedBit]
  simp [a]

lemma mismatch {X J : Type} [Fintype J] (bits : X → J → Bool)
    (inj : Function.Injective bits) (x y : X) (ne : x ≠ y) :
    align bits x y ≤ (Fintype.card J:ℝ)-2 := by
  have h : ∃ j, bits x j ≠ bits y j := by
    by_contra! e
    exact ne (inj (funext e))
  obtain ⟨j,hj⟩ := h
  let f (k : J) := signedBit (bits x k)*signedBit (bits y k)
  have op : f j = -1 := by
    unfold f
    cases a : bits x j <;> cases b : bits y j <;> norm_num [signedBit] <;>
      simp [a,b] at hj
  have bound : (∑ k ∈ univ.erase j, f k) ≤ ∑ _k ∈ univ.erase j, (1:ℝ) := by
    refine sum_le_sum ?_
    intro k _
    unfold f
    cases bits x k <;> cases bits y k <;> norm_num [signedBit]
  have e := sum_erase_add _ f (mem_univ j)
  have b := sum_erase_add _ (fun _ => (1:ℝ)) (mem_univ j)
  rw [show (∑ _ : J, (1:ℝ)) = (Fintype.card J:ℝ) by simp] at b
  change (∑ k, f k) ≤ _
  linarith

def binaryBank {X J : Type} [Fintype J] (bits : X → J → Bool)
    (inj : Function.Injective bits) (last : J) : Detector X where
  start := fun x y => 2*align bits x y - (2*(Fintype.card J:ℝ)-1)
  gram := fun x y => (1+align bits x y)/(1+(Fintype.card J:ℝ))
  sign := fun x => signedBit (bits x last)
  diag := by intro x; rw [align_same]; ring
  off := by intro x y ne; linarith [mismatch bits inj x y ne]
  unit := by intro x; rw [align_same,div_self (by positivity)]
  cross := by
    intro x y
    have a := abs_le.mp (align_bound bits x y)
    rw [abs_div,abs_of_pos (show 0 < 1+(Fintype.card J:ℝ) by positivity),
      div_le_one (by positivity),abs_le]
    constructor <;> linarith
  signed := fun x => bit_unit _

/- An explicit sublinear reciprocal-step schedule, with a uniform energy
bound, gives actual courses for arbitrary sequences of binary prompts. -/

def span (t : ℕ) := Real.sqrt ((t:ℝ)+1)
def root (t : ℕ) := Real.sqrt (((t:ℝ)+1)*span t)
def small (t : ℕ) := 1 / (16*root t)

lemma span_pos (t : ℕ) : 0 < span t := by unfold span; positivity
lemma span_eq (t : ℕ) : (span t)^2 = (t:ℝ)+1 := Real.sq_sqrt (by positivity)
lemma root_pos (t : ℕ) : 0 < root t := by
  have := span_pos t
  unfold root
  positivity
lemma root_eq (t : ℕ) : (root t)^2 = ((t:ℝ)+1)*span t :=
  Real.sq_sqrt (mul_nonneg (by positivity) (span_pos t).le)

lemma rate_mono : Antitone small := by
  intro i j ij
  have h := root_pos i
  have a : span i ≤ span j := by
    unfold span
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right ij 1)
  have b : root i ≤ root j := Real.sqrt_le_sqrt
    (mul_le_mul (by exact_mod_cast Nat.add_le_add_right ij 1) a (span_pos i).le (by positivity))
  unfold small
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma rate_allowed (t : ℕ) : admissible 4 (small t) := by
  have := root_pos t
  refine ⟨by unfold small; positivity,?_⟩
  have a : small 0 = 1/16 := by norm_num [small,root,span]
  linarith [rate_mono (Nat.zero_le t)]

lemma energy_delta (t : ℕ) :
    4*(small t)^2 ≤ 1/(8*span t)-1/(8*span (t+1)) := by
  have s := span_pos t
  have u := span_pos (t+1)
  have v := root_pos t
  have d : (span (t+1))^2 = (span t)^2+1 := by rw [span_eq,span_eq]; push_cast; ring
  have d' : (span (t+1)-span t)*(span (t+1)+span t) = 1 := by nlinarith only [d]
  have hi : span (t+1) ≤ 2*span t := by
    nlinarith [span_eq t,show 0 ≤ (t:ℝ) by positivity]
  have re : (root t)^2 = (span t)^3 := by rw [root_eq,← span_eq]; ring
  have b : span (t+1)*(span (t+1)+span t) ≤ 8*(span t)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ span (t+1)+span t by positivity),
      mul_le_mul_of_nonneg_left hi s.le]
  have e : span (t+1) ≤ 8*(span t)^2*(span (t+1)-span t) := by
    have a := mul_le_mul_of_nonneg_right b (show 0 ≤ span (t+1)-span t by nlinarith)
    linarith only [a,congrArg (span (t+1)*·) d']
  unfold small
  field_simp
  rw [re]
  linarith only [mul_le_mul_of_nonneg_right e s.le]

def schedule_stmt : Prop := ∀ N : ℕ, 4*(∑ t ∈ range N, (small t)^2) ≤ 1/2 ∧
  (∑ t ∈ range N, small t) ≤ span N ∧ (root N)^4 = ((N:ℝ)+1)^3

theorem schedule : schedule_stmt := by
  intro N
  have b := sum_le_sum (s := range N) fun j _ => energy_delta j
  rw [← mul_sum,sum_range_sub' (fun t => 1/(8*span t))] at b
  have s := span_pos N
  have h : 4*(∑ t ∈ range N, (small t)^2) ≤ 1/2 := by
    rw [show span 0=1 by norm_num [span]] at b
    linarith [show 0 < 1/(8*span N) by positivity]
  refine ⟨h,?_,?_⟩
  · have k (t : ℕ) : 4*span N*small t ≤ 4*(span N)^2*(small t)^2+1 := by
      linarith [sq_nonneg (2*span N*small t-1)]
    have d := sum_le_sum (s := range N) fun t _ => k t
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at d
    apply le_of_mul_le_mul_left _ (show 0 < 4*span N by positivity)
    linarith only [d,mul_le_mul_of_nonneg_left h (sq_nonneg (span N)),span_eq N,sq_nonneg (span N)]
  · rw [show 4=2*2 by rfl,pow_mul,root_eq,mul_pow,span_eq]
    ring

def flipped {X : Type} (M : Detector X) (visit : ℕ → X) (t : ℕ) :=
  (1-M.sign (visit t)*M.sign (visit (t+1)))/2

def liveRun {X : Type} (M : Detector X) (visit : ℕ → X) : Course X where
  r := 4
  rate := small
  visit := visit
  flip := flipped M visit
  initScale := le_rfl
  decreasing := rate_mono
  allowed := rate_allowed
  energy := fun t => (schedule t).1
  labels := by
    intro t
    have a : (M.sign (visit t)*M.sign (visit (t+1)))^2 = 1 := by
      rw [mul_pow,M.signed,M.signed,one_mul]
    unfold flipped
    constructor <;> nlinarith

def live_target_stmt : Prop :=
  ∀ (X : Type) (M : Detector X) (visit : ℕ → X) (j : ℕ),
    let C := liveRun M visit
    M.sign (C.visit j)*(1-2*C.flip j) = M.sign (C.visit (j+1)) ∧
    (C.flip j = 0 ∨ C.flip j = 1)

theorem live_target : live_target_stmt := by
  intro X M visit j C
  change M.sign (visit j)*(1-2*flipped M visit j) = M.sign (visit (j+1)) ∧
    (flipped M visit j = 0 ∨ flipped M visit j = 1)
  unfold flipped
  constructor
  · linear_combination M.sign (visit (j+1))*M.signed (visit j)
  · have a : (M.sign (visit j)*M.sign (visit (j+1)))^2 = 1 := by
      rw [mul_pow,M.signed,M.signed,one_mul]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (a.trans (one_pow 2).symm) with h|h
    · left; linarith
    · right; linarith

def budget_bound_stmt : Prop :=
  ∀ (X : Type) (M : Detector X) (visit : ℕ → X) (S : Finset X) (N : ℕ),
    allowance (liveRun M visit) S N ≤ (128*S.card+4:ℝ)*root N

theorem budget_bound : budget_bound_stmt := by
  intro X M visit S N
  have a := span_pos N
  have b := root_pos N
  have z : 1 ≤ span N := by nlinarith [span_eq N,show 0 ≤ (N:ℝ) by positivity]
  have e : span N ≤ root N := by
    nlinarith [span_eq N,root_eq N,mul_le_mul_of_nonneg_left z
      (show 0 ≤ (N:ℝ)+1 by positivity)]
  change 2*((S.card:ℝ)*4)/(1/(16*root N)) + 4*(∑ j ∈ range N, small j) ≤ _
  rw [div_div_eq_mul_div,div_one]
  linarith [(schedule N).2.1]

def whole_run_stmt : Prop :=
  ∀ (X J : Type) [Fintype X] [Fintype J] (bits : X → J → Bool)
    (inj : Function.Injective bits) (last : J) (visit : ℕ → X),
    let M := binaryBank bits inj last
    let C := liveRun M visit
    ∀ (S : Finset X) (μ : ℝ),
    (∀ t, visit t ∉ S → C.flip t = 0) → 0 ≤ μ → separated C S μ →
      ∀ N, 0 < freq C S N →
      let K := (128*Fintype.card X+4:ℝ)*root N
      (mistaken C N)^2/freq C S N - 2*K - 1 ≤ postLoss C M N/4 ∧
      postLoss C M N/4 ≤ μ*(mistaken C N + K) + Fintype.card X +
        8*span N + K + 1

theorem whole_run : whole_run_stmt := by
  intro X J _ _ bits inj last visit M C S μ hf hm sep N pos K
  obtain ⟨l,u⟩ := trained_bounds X C M S μ hf hm sep N pos
  have a (T : Finset X) : allowance C T N ≤ K := by
    refine (budget_bound X M visit T N).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by linarith [show (T.card:ℝ) ≤ (Fintype.card X:ℝ) by exact_mod_cast T.card_le_univ])
      (root_pos N).le
  have v : 2*C.r*(∑ j ∈ range N, C.rate j) ≤ 8*span N := by
    change 2*(4:ℝ)*(∑ j ∈ range N, small j) ≤ _
    linarith [(schedule N).2.1]
  constructor
  · linarith only [l,a S]
  · linarith only [u,mul_le_mul_of_nonneg_left (a S) hm,a univ,v]

/- The trained, unmodified head. Unlike the special interpolation layers,
all matrices may be arbitrary. Only the last input coordinate is active. -/
def line (u : ℝ) (j : Width) := if j=2 then u else 0

lemma line_apply {K : Type} (W : K → Width → ℝ) (u : ℝ) (l : K) :
    project W (line u) l = W l 2 * u := by
  simp [project,line]

def prodCoord {K : Type} [Fintype K] (k q : K → ℝ) := ∑ l, k l * q l
def energyCoord {K : Type} [Fintype K] (k q : K → ℝ) := ∑ l, ((k l)^2+(q l)^2)
def disc {K : Type} [Fintype K] (k q : K → ℝ) := (energyCoord k q)^2-4*(prodCoord k q)^2

def head_eval_stmt : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K] (f : I → ℝ) (r : I), signData f r →
    ∀ M : Head Width K,
    let v := M.value 2 2
    let h := prodCoord (fun l => M.key l 2) (fun l => M.query l 2)
    let z := line ∘ f
    layer true M z r 2 = v*coeff (countSign f 1) (countSign f (-1)) (Real.exp h) ∧
    layer false M z r 2 = v*(countSign f 1-countSign f (-1))/(Fintype.card I : ℝ)

theorem head_eval : head_eval_stmt := by
  intro I K _ _ f r a M v h z
  have eq : score M.key M.query z = fun i j => f i * (h * f j) := by
    funext i j
    simp only [score,z,Function.comp_apply,line_apply,h,prodCoord,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have y : z r 2 = 0 := by simp [z,line,a.1]
  have u (i : I) : project M.value (z i) 2 = v*f i := line_apply _ _ _
  constructor
  · rw [layer,eq,y,zero_add]
    simp_rw [u]
    have e := zero_column I f r a v (Real.exp h) (Real.exp_pos h)
    rwa [Real.log_exp] at e
  · rw [layer,eq,y,zero_add]
    have e (i : I) : weight false (fun x y => f x * (h * f y)) i r =
        1 / (Fintype.card I : ℝ) := by simp [weight,denom,a.1]
    simp_rw [u,e]
    rw [split_signs f r a (fun x => v*x*(1/(Fintype.card I : ℝ)))]
    ring

def simultaneous {K : Type} (k q : K → ℝ) (u : ℝ) : K → ℝ :=
  fun l => k l - u * q l

def matrix_step_stmt : Prop :=
  ∀ (K : Type) [Fintype K] (k q : K → ℝ) (u : ℝ),
    let h := prodCoord k q
    let S := energyCoord k q
    let k' := simultaneous k q u
    let q' := simultaneous q k u
    prodCoord k' q' = h-u*S+u^2*h ∧
    energyCoord k' q' = (1+u^2)*S-4*u*h ∧
    disc k' q' = (1-u^2)^2 * disc k q

theorem matrix_step : matrix_step_stmt := by
  intro K _ k q u h S k' q'
  have m : prodCoord k' q' = h-u*S+u^2*h := by
    simp only [h,S,k',q',prodCoord,energyCoord,simultaneous,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have e : energyCoord k' q' = (1+u^2)*S-4*u*h := by
    simp only [h,S,k',q',prodCoord,energyCoord,simultaneous,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨m,e,?_⟩
  rw [disc,m,e,disc]
  unfold h S
  ring

def discriminant_stmt : Prop :=
  ∀ (K : Type) [Fintype K] (k q : K → ℝ), 0 ≤ disc k q ∧
    disc k q = (∑ l, (k l+q l)^2)*(∑ l, (k l-q l)^2) ∧
    ∀ u : ℝ, |u| ≤ 1 → disc (simultaneous k q u) (simultaneous q k u) ≤ disc k q

theorem discriminant : discriminant_stmt := by
  intro K _ k q
  have m : (∑ l, (k l+q l)^2) = energyCoord k q + 2*prodCoord k q := by
    rw [energyCoord,prodCoord,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have e : (∑ l, (k l-q l)^2) = energyCoord k q - 2*prodCoord k q := by
    rw [energyCoord,prodCoord,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have id : disc k q = (∑ l, (k l+q l)^2)*(∑ l, (k l-q l)^2) := by
    rw [m,e,disc]
    ring
  have pos : 0 ≤ disc k q := by rw [id]; positivity
  refine ⟨pos,id,?_⟩
  intro u hu
  rw [(matrix_step K k q u).2.2]
  have h : u^2 ≤ 1 := by nlinarith [sq_abs u,abs_nonneg u]
  exact mul_le_of_le_one_left pos (by nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h)])

def atom (p l t : ℝ) := p*t/(l+t+p*t^2)
def flux (p l t : ℝ) := p*(l-p*t^2)/(l+t+p*t^2)^2
def velocity (p l t : ℝ) := t*(flux p l t-flux l p t)
def damping (n t : ℝ) := n*t/(1+n*t)
def layerLoss (p l v y h : ℝ) := (v*coeff p l (Real.exp h) - y)^2/2

lemma atom_deriv (p l t : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ l) (ht : 0 < t) :
    HasDerivAt (atom p l) (flux p l t) t := by
  have pos : 0 < l+t+p*t^2 := by positivity
  have e := ((hasDerivAt_id' t).const_mul p).div
    (((hasDerivAt_id' t).const_add l).add (((hasDerivAt_id' t).pow 2).const_mul p)) pos.ne'
  unfold atom flux
  convert e using 1
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

def derivative_stmt : Prop :=
  ∀ p l h : ℝ, 0 ≤ p → 0 ≤ l →
  HasDerivAt (fun z => coeff p l (Real.exp z)) (velocity p l (Real.exp h)) h

theorem derivative : derivative_stmt := by
  intro p l h hp hl
  have f := (atom_deriv p l _ hp hl (Real.exp_pos h)).sub
    (atom_deriv l p _ hl hp (Real.exp_pos h))
  rw [velocity,mul_comm]
  exact f.comp h (Real.hasDerivAt_exp h)

def semiGradient_stmt : Prop :=
  ∀ p l v y h : ℝ, 0 ≤ p → 0 ≤ l →
    let t := Real.exp h
    let B := coeff p l t
    let a := v*B-y
    HasDerivAt (fun b => layerLoss p l b y h) (a*B) v ∧
    HasDerivAt (layerLoss p l v y) (a*v*velocity p l t) h

theorem semiGradient : semiGradient_stmt := by
  intro p l v y h hp hl t B a
  constructor
  · have e := ((((hasDerivAt_id' v).mul_const B).sub_const y).pow 2).div_const 2
    unfold layerLoss
    convert e using 1
    unfold a
    ring
  · have e := ((((derivative p l h hp hl).const_mul v).sub_const y).pow 2).div_const 2
    unfold layerLoss
    convert e using 1
    unfold a B t
    ring

def hom_motion_stmt : Prop :=
  ∀ n t : ℝ, 0 < n → 0 < t →
    velocity n 0 t = -damping n t*scaleHom n t ∧
    velocity 0 n t = damping n t*scaleHom n t

theorem hom_motion : hom_motion_stmt := by
  intro n t hn ht
  have p : 0 < 1+n*t := by positivity
  have e : 0 < t+n*t^2 := by positivity
  unfold velocity damping scaleHom flux
  simp only [zero_add,zero_mul,zero_div,sub_zero,zero_sub]
  constructor <;> field_simp

def drift (u B b v y : ℝ) := ((v*B-y)*v*b)/u + v*((v*B-y)*B)
def oneGain (n p l t : ℝ) :=
  (coeff p l t)^2 + coeff p l t * velocity p l t/damping n t

def cancellation_stmt : Prop :=
  ∀ n t : ℝ, 0 < n → 0 < t → ∀ p l v y : ℝ,
    drift (damping n t) (coeff n 0 t) (velocity n 0 t) v y = 0 ∧
    drift (damping n t) (coeff 0 n t) (velocity 0 n t) v y = 0 ∧
    drift (damping n t) (coeff p l t) (velocity p l t) v y +
      drift (damping n t) (coeff l p t) (velocity l p t) v y =
      2*v^2*oneGain n p l t

theorem cancellation : cancellation_stmt := by
  intro n t hn ht p l v y
  have a : 0 < damping n t := by unfold damping; positivity
  have e : velocity l p t = -velocity p l t := by unfold velocity; ring
  obtain ⟨h,k⟩ := hom_motion n t hn ht
  rw [h,k,flip_sign n 0,homogeneous_response n t hn.le ht,e,flip_sign p l]
  unfold drift oneGain
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

def atomRatio (p l t : ℝ) := p/(l+t+p*t^2)
def regularB (p l t : ℝ) := atomRatio p l t-atomRatio l p t
def regularV (n p l t : ℝ) := (flux p l t-flux l p t)*(1+n*t)/n
def regularJ (n p l t : ℝ) :=
  t*(regularB p l t)^2 + regularB p l t * regularV n p l t

def exact_slope_stmt : Prop :=
  ∀ n p l t : ℝ, 0 < n → 0 < t →
    coeff p l t = t * regularB p l t ∧
    velocity p l t / damping n t = regularV n p l t ∧
    oneGain n p l t = t*regularJ n p l t

theorem exact_slope : exact_slope_stmt := by
  intro n p l t hn ht
  have e : coeff p l t = t * regularB p l t := by
    unfold coeff regularB atomRatio
    ring
  have d : velocity p l t / damping n t = regularV n p l t := by
    rw [velocity,damping,div_div_eq_mul_div,regularV]
    field_simp
  refine ⟨e,d,?_⟩
  unfold oneGain regularJ
  rw [mul_div_assoc,d,e]
  ring

lemma regular_atom (p l : ℝ) (hl : 0 < l) :
    ContinuousAt (atomRatio p l) 0 ∧ ContinuousAt (flux p l) 0 ∧
      atomRatio p l 0 = p/l ∧ flux p l 0 = p/l := by
  have hn : l+0+p*(0:ℝ)^2 ≠ 0 := by simpa using hl.ne'
  have hc : ContinuousAt (fun t : ℝ => l+t+p*t^2) 0 :=
    (continuousAt_const.add continuousAt_id).add (continuousAt_const.mul (continuousAt_id.pow 2))
  refine ⟨continuousAt_const.div hc hn,?_,by simp [atomRatio],?_⟩
  · exact (continuousAt_const.mul
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2)))).div
        (hc.pow 2) (pow_ne_zero 2 hn)
  unfold flux
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero,add_zero]
  field_simp

def linear_drift_stmt : Prop :=
  ∀ n p l : ℝ, 0 < p → 0 < l →
    ContinuousAt (regularB p l) 0 ∧ regularB p l 0 = slope p l ∧
    ContinuousAt (regularJ n p l) 0 ∧ regularJ n p l 0 = (slope p l)^2/n

theorem linear_drift : linear_drift_stmt := by
  intro n p l hp hl
  obtain ⟨a,b,c,d⟩ := regular_atom p l hl
  obtain ⟨f,g,h,k⟩ := regular_atom l p hp
  have e : ContinuousAt (regularB p l) 0 := a.sub f
  have y : regularB p l 0 = slope p l := by rw [regularB,c,h,slope]
  have v : ContinuousAt (regularV n p l) 0 :=
    ((b.sub g).mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).div_const n
  refine ⟨e,y,(continuousAt_id.mul (e.pow 2)).add (e.mul v),?_⟩
  rw [regularJ,y,regularV,d,k,slope]
  ring

def mixedTotal {I : Type} [Fintype I] (n : ℝ) (p l : I → ℝ) (t : ℝ) :=
   ∑ i, regularJ n (p i) (l i) t
def mixedC {I : Type} [Fintype I] (p l : I → ℝ) := ∑ i, (slope (p i) (l i))^2

def strict_drift_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℝ) (p l : I → ℝ),
    0 < n → (∀ i, 0 < p i) → (∀ i, 0 < l i) → (∃ i, p i ≠ l i) →
      0 < mixedC p l ∧
      Tendsto (mixedTotal n p l) (𝓝 0) (𝓝 (mixedC p l/n)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), 0 < t →
        t*(mixedC p l/(2*n)) < ∑ i, oneGain n (p i) (l i) t

theorem strict_drift : strict_drift_stmt := by
  intro I _ n p l hn hp hl witness
  obtain ⟨i,ne⟩ := witness
  have h : slope (p i) (l i) ≠ 0 := by
    intro hz
    have e := (div_eq_div_iff (hl i).ne' (hp i).ne').mp (sub_eq_zero.mp hz)
    apply ne
    rcases lt_or_gt_of_ne ne with a|a <;> nlinarith [hp i,hl i]
  have hc : 0 < mixedC p l :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero h⟩
  have c : ContinuousAt (mixedTotal n p l) 0 := by
    unfold mixedTotal
    exact tendsto_finset_sum univ (fun j _ => (linear_drift n _ _ (hp j) (hl j)).2.2.1.tendsto)
  have e : mixedTotal n p l 0 = mixedC p l/n := by
    rw [mixedTotal,mixedC,sum_div]
    exact sum_congr rfl fun j _ => (linear_drift n _ _ (hp j) (hl j)).2.2.2
  have z : Tendsto (mixedTotal n p l) (𝓝 0) (𝓝 (mixedC p l/n)) := e ▸ c.tendsto
  have a : mixedC p l/(2*n) < mixedC p l/n := by
    exact div_lt_div_of_pos_left hc hn (by linarith)
  refine ⟨hc,z,?_⟩
  filter_upwards [z.eventually (lt_mem_nhds a)] with t hgt ht
  have b := mul_lt_mul_of_pos_left (show mixedC p l/(2*n) < mixedTotal n p l t from hgt) ht
  rw [mixedTotal,mul_sum] at b
  exact b.trans_eq (sum_congr rfl fun j _ => (exact_slope n _ _ t hn ht).2.2.symm)

def frozenValue {I : Type} [Fintype I] (p l : I → ℝ) (t v y : ℝ) :=
  ∑ i, (v * coeff (p i) (l i) t - y)*coeff (p i) (l i) t

def frozenDrift {I : Type} [Fintype I] (n : ℝ) (p l : I → ℝ) (t v y : ℝ) :=
  ∑ i, drift (damping n t) (coeff (p i) (l i) t) (velocity (p i) (l i) t) v y

def task_increment_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℝ) (p l : I → ℝ) (e : Equiv.Perm I),
    (∀ i, p (e i) = l i) → (∀ i, l (e i) = p i) →
    ∀ t v y : ℝ, 0 < n → 0 < t →
    (∑ i, coeff (p i) (l i) t) = 0 ∧
    frozenValue p l t v y = v * ∑ i, (coeff (p i) (l i) t)^2 ∧
    frozenDrift n p l t v y = v^2*t*mixedTotal n p l t

theorem task_increment : task_increment_stmt := by
  intro I _ n p l e a b t v y hn ht
  let f (i : I) := coeff (p i) (l i) t
  have h : (∑ i, f i) = 0 := by
    have k := Equiv.sum_comp e f
    have g (i : I) : f (e i) = -f i := by unfold f; rw [a,b,flip_sign]
    simp_rw [g] at k
    rw [sum_neg_distrib] at k
    linarith
  refine ⟨h,?_,?_⟩
  · change (∑ i, (v*f i-y)*f i) = v * ∑ i, (f i)^2
    have g (i : I) : (v*f i-y)*f i = v*(f i)^2-y*f i := by ring
    simp_rw [g]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,h,mul_zero,sub_zero]
  · let H (i : I) := drift (damping n t) (coeff (p i) (l i) t)
      (velocity (p i) (l i) t) v y
    have g (i : I) : H i + H (e i) = 2*v^2*t*regularJ n (p i) (l i) t := by
      unfold H
      rw [a,b,(cancellation n t hn ht _ _ v y).2.2,
        (exact_slope n _ _ t hn ht).2.2]
      ring
    have k : (∑ i, (H i+H (e i))) = ∑ i, 2*v^2*t*regularJ n (p i) (l i) t :=
      sum_congr rfl (fun i _ => g i)
    rw [sum_add_distrib,Equiv.sum_comp e H,← mul_sum] at k
    change (∑ i, H i) = v^2*t * (∑ i, regularJ n (p i) (l i) t)
    linarith only [k]

def rewardDrift (m n a c d v F : ℝ) :=
  d*a*(m-(n+1)*F) - ((m-(n-1)*F)*a^2+F*c)*v
def meanCurv (m n a c : ℝ) := ((2*m-n+1)*a^2+c)/2
def targetV (m n d : ℝ) := (1-2/(2*m-n+1))*d/n

def fair_flips_stmt : Prop :=
  ∀ m n a c d v : ℝ, 3 ≤ n → n ≤ m →
  (rewardDrift m n a c d v 0 + rewardDrift m n a c d v 1)/2 =
    -meanCurv m n a c * (v-targetV m n d) +
    (d*(2*m-n-1)*a*(n-a)/(2*n)-c*targetV m n d/2) ∧
  ∀ F : ℝ, 0 ≤ F → F ≤ 1 → 0 ≤ c →
    a^2 ≤ (m-(n-1)*F)*a^2+F*c

theorem fair_flips : fair_flips_stmt := by
  intro m n a c d v hn hm
  have pn : 0 < n := by linarith
  have ph : 0 < 2*m-n+1 := by linarith
  constructor
  · unfold rewardDrift meanCurv targetV
    have t : (2*m-n+1)*(1-2/(2*m-n+1)) = 2*m-n-1 := by
      field_simp
      ring
    generalize 1 - 2/(2*m-n+1) = x at t ⊢
    field_simp
    linear_combination -(a^2*d)*t
  · intro F hf uf hc
    have b : 1 ≤ m-(n-1)*F := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg a),mul_nonneg hf hc]

/- The scalar feedback iteration used for the value estimates. The
perturbation is a difference of partial sums, so cancellation survives
a sequence of changing contraction factors. -/

def productDecay (a : ℕ → ℝ) (N : ℕ) := ∏ i ∈ range N, (1-a i)
def response (a b s : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | t+1 => (1-a t)*response a b s x t + a t*b t + (s (t+1)-s t)

def contract_perturbed_stmt : Prop :=
  ∀ (a b s : ℕ → ℝ) (x B E : ℝ), (∀ i, a i ∈ Set.Icc (0:ℝ) 1) →
    (∀ i, |b i| ≤ B) → (∀ i, |s i| ≤ E) → ∀ N,
    0 ≤ productDecay a N ∧ productDecay a N ≤ Real.exp (-(∑ i ∈ range N, a i)) ∧
    |response a b s x N-s N| ≤
      productDecay a N*|x-s 0|+(1-productDecay a N)*(B+E)

theorem contract_perturbed : contract_perturbed_stmt := by
  intro a b s x B E ha hb hs N
  induction N with
  | zero => simp [productDecay,response]
  | succ N ih =>
    obtain ⟨pos,ub,z⟩ := ih
    have e : productDecay a (N+1) = productDecay a N*(1-a N) := prod_range_succ _ _
    have l := (ha N).1
    have q := sub_nonneg.mpr (ha N).2
    rw [e,sum_range_succ,neg_add,Real.exp_add]
    refine ⟨mul_nonneg pos q,mul_le_mul ub ?_ q (Real.exp_pos _).le,?_⟩
    · linarith [Real.add_one_le_exp (-a N)]
    rw [response]
    have h : |b N - s N| ≤ B+E :=
      (abs_sub _ _).trans (add_le_add (hb N) (hs N))
    have d := abs_add_le ((1-a N)*(response a b s x N-s N)) (a N*(b N-s N))
    rw [abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg q] at d
    rw [show (1-a N)*response a b s x N+a N*b N+(s (N+1)-s N)-s (N+1) =
      (1-a N)*(response a b s x N-s N)+a N*(b N-s N) by ring]
    exact d.trans (by linarith only [mul_le_mul_of_nonneg_left z q,mul_le_mul_of_nonneg_left h l])

def exponential_envelope_stmt : Prop :=
  ∀ (a b s : ℕ → ℝ) (x B E : ℝ), (∀ i, a i ∈ Set.Icc (0:ℝ) 1) →
    (∀ i, |b i| ≤ B) → (∀ i, |s i| ≤ E) → ∀ N,
    |response a b s x N| ≤ Real.exp (-(∑ i ∈ range N, a i)) * (|x|+E) + B + 2*E

theorem exponential_envelope : exponential_envelope_stmt := by
  intro a b s x B E ha hb hs N
  obtain ⟨pos,ub,z⟩ := contract_perturbed a b s x B E ha hb hs N
  have u : |x-s 0| ≤ |x|+E := (abs_sub _ _).trans (by linarith [hs 0])
  have h : 0 ≤ B+E := by linarith [hb 0,hs 0,abs_nonneg (b 0),abs_nonneg (s 0)]
  have e := mul_le_mul ub u (abs_nonneg _) (Real.exp_pos _).le
  linarith [abs_sub_abs_le_abs_sub (response a b s x N) (s N),hs N,mul_nonneg pos h]

def drift_budget_stmt : Prop :=
  ∀ (N : ℕ) (e v F L : ℕ → ℝ) (c b R E W : ℝ),
    0 ≤ b → 0 ≤ c → (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ F i) → (∀ i, c ≤ L i) →
    (b * ∑ i ∈ range N, e i) ≤ ∑ i ∈ range N, e i*|v i| →
    -(R) ≤ ∑ i ∈ range N, e i*(F i-1/2)*(v i)^2 →
    (∑ i ∈ range N, e i*F i*(v i)^2*L i) - E ≤ W →
    c*(b^2/2*(∑ i ∈ range N, e i)-R)-E ≤ W

theorem drift_budget : drift_budget_stmt := by
  intro N e v F L c b R E W hb hc he hf hl phi centered cost
  have cs (i : ℕ) : 2*b*(e i*|v i|)-b^2*e i ≤ e i*(v i)^2 := by
    have a := mul_nonneg (he i) (sq_nonneg (|v i|-b))
    rw [sub_sq,sq_abs] at a
    linarith only [a]
  have k := sum_le_sum (s := range N) fun i _ => cs i
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at k
  have u : b^2*(∑ i ∈ range N, e i) ≤ ∑ i ∈ range N, e i*(v i)^2 := by
    linarith only [k,mul_le_mul_of_nonneg_left phi hb]
  have d (i : ℕ) : e i*(F i-1/2)*(v i)^2 =
      e i*F i*(v i)^2-(1/2)*(e i*(v i)^2) := by ring
  simp_rw [d] at centered
  rw [sum_sub_distrib,← mul_sum] at centered
  have l : b^2/2*(∑ i ∈ range N, e i)-R ≤
      ∑ i ∈ range N, e i*F i*(v i)^2 := by linarith only [u,centered]
  refine le_trans (sub_le_sub ?_ le_rfl) cost
  refine (mul_le_mul_of_nonneg_left l hc).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hl i) (mul_nonneg (mul_nonneg (he i) (hf i)) (sq_nonneg _))

def scaleW (x : ℝ) := x^2*Real.log x

def derivativeW_stmt : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt scaleW (2*x*Real.log x+x) x

theorem derivativeW : derivativeW_stmt := by
  intro x hx
  have h := ((hasDerivAt_id' x).pow 2).mul (Real.hasDerivAt_log hx.ne')
  unfold scaleW
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

def log_ratio_stmt : Prop :=
  ∀ (G T : ℕ → ℝ) (c : ℝ), 0 < c → Tendsto G atTop atTop → Tendsto T atTop atTop →
    Tendsto (fun j => scaleW (G j)/T j) atTop (𝓝 c) →
    Tendsto (fun j => Real.log (T j)/Real.log (G j)) atTop (𝓝 2)

theorem log_ratio : log_ratio_stmt := by
  intro G T c hc hg ht h
  have u := Real.tendsto_log_atTop.comp hg
  have m : Tendsto (fun j => Real.log (Real.log (G j))/Real.log (G j))
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp u
  have q : Tendsto (fun j => Real.log (scaleW (G j)/T j)/Real.log (G j))
      atTop (𝓝 0) := (h.log hc.ne').div_atTop u
  have z : Tendsto (fun j => 2 + Real.log (Real.log (G j))/Real.log (G j) -
      Real.log (scaleW (G j)/T j)/Real.log (G j)) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).add m).sub q
  refine z.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_gt_atTop 0)] with j g t
  have v : 0 < G j := by linarith
  have w := Real.log_pos g
  have p : 0 < scaleW (G j) := mul_pos (by positivity) w
  rw [Real.log_div p.ne' t.ne',scaleW,Real.log_mul (by positivity) w.ne',Real.log_pow]
  push_cast
  field_simp
  ring

def sharpening_stmt : Prop :=
  ∀ (G T R t : ℕ → ℝ) (n C v : ℝ), 0 < n → 0 < C → v ≠ 0 →
    Tendsto G atTop atTop → Tendsto T atTop atTop → (∀ j, 0 < R j) →
    Tendsto (fun j => 2*n*R j*t j*G j) atTop (𝓝 1) →
    Tendsto (fun j => Real.log (G j)/R j) atTop (𝓝 1) →
    Tendsto (fun j => scaleW (G j)/T j) atTop (𝓝 (C*v^2/(2*n^2))) →
      Tendsto (fun j => (t j)^2*T j*Real.log (T j)) atTop (𝓝 (1/(C*v^2)))

theorem sharpening : sharpening_stmt := by
  intro G T R t n C v hn hc hv hg ht hr hg₁ hg₂ hw
  have pos : 0 < C*v^2/(2*n^2) := by positivity
  have u := log_ratio G T _ pos hg ht hw
  have e := (((hg₁.pow 2).mul (hg₂.pow 2)).mul u).div
    (hw.const_mul (4*n^2)) (by positivity)
  rw [show (1:ℝ)^2*1^2*2/(4*n^2*(C*v^2/(2*n^2))) = 1/(C*v^2) by
    field_simp
    ring] at e
  refine e.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_gt_atTop 0)] with j g t'
  have a : 0 < G j := by linarith
  have b := Real.log_pos g
  have r := hr j
  simp only [Pi.div_apply]
  unfold scaleW
  field_simp
  ring

/- Conditional square risks, distinguished by which side of the FIFO
push is scored. Here H is twice the homogeneous mass in a task. -/
def shrink (H : ℝ) := 1-2/H
def ordered (H d first last : ℝ) := d*((1-1/H)*last-first/H)

def homogeneous_bayes_stmt : Prop :=
  ∀ H d z : ℝ, 1 < H →
    ((H-1)*(z-d)^2+(z+d)^2)/H =
      (z-d*shrink H)^2 + 4*d^2*(1-1/H)/H ∧
    ((z-d*shrink H)^2 = 0 ↔ z = d*shrink H)

theorem homogeneous_bayes : homogeneous_bayes_stmt := by
  intro H d z h
  have u : 0 < H := by linarith
  constructor
  · unfold shrink
    field_simp
    ring
  · simp [sub_eq_zero]

def ordered_rule_stmt : Prop :=
  ∀ H d s z : ℝ,
    ordered H d s s = d*shrink H*s ∧ ordered H d (-s) s = d*s ∧
    ((z-d)^2+(z+d)^2)/2 = z^2+d^2

theorem ordered_rule : ordered_rule_stmt := by
  intro H d s z
  unfold ordered shrink
  refine ⟨?_,?_,?_⟩ <;> ring

def risk_table_stmt : Prop :=
  ∀ m n d : ℝ, 0 < d → 3 ≤ n → n ≤ m →
    let H := 2*m-n+1
    let ordinary := H/2*(d*shrink H-d)^2
    let blind := (ordinary+(n-1)/2*d^2)/(m*d^2)
    let aware := ordinary/(m*d^2)
    blind = (n-1)/(2*m)+2/(m*H) ∧ aware = 2/(m*H) ∧
    (d*shrink H-d)^2/d^2 = 4/H^2 ∧ aware < blind

theorem risk_table : risk_table_stmt := by
  intro m n d hd hn hm H ordinary blind aware
  have h : 0 < H := by unfold H; linarith
  have p : 0 < m := by linarith
  have a : blind = (n-1)/(2*m)+2/(m*H) := by
    unfold blind ordinary shrink
    field_simp
    ring
  have b : aware = 2/(m*H) := by
    unfold aware ordinary shrink
    field_simp
    ring
  refine ⟨a,b,?_,?_⟩
  · unfold shrink
    field_simp
    ring
  rw [a,b]
  exact lt_add_of_pos_left _ (div_pos (by linarith) (by positivity))

def chosen_action_stmt : Prop :=
  ∀ d γ a s f g η : ℝ, d*(1-γ) = 1 → a^2 = 1 →
    let r := a*s
    let Q := γ*d+(1-γ)*a*f
    a*r = s ∧
    η/(1-γ)^2 * (Q-(r+γ*d)) * ((1-γ)*a*g) = η*(f-d*s)*g

theorem chosen_action : chosen_action_stmt := by
  intro d γ a s f g η e h r Q
  have p : 1-γ ≠ 0 := by intro t; rw [t,mul_zero] at e; norm_num at e
  unfold Q r
  constructor
  · linear_combination s*h
  · rw [show γ*d+(1-γ)*a*f-(a*s+γ*d) = (1-γ)*a*(f-d*s) by
      linear_combination a*s*e]
    field_simp
    linear_combination η*g*(f-d*s)*h

def hidden_action_stmt : Prop :=
  ∀ d p z : ℝ, 1 ≤ max ((z-1)^2) ((z+1)^2) ∧ d/2 ≤ max (d*(1-p)) (d*p)

theorem hidden_action : hidden_action_stmt := by
  intro d p z
  constructor
  · nlinarith [le_max_left ((z-1)^2) ((z+1)^2),le_max_right ((z-1)^2) ((z+1)^2)]
  · linarith [le_max_left (d*(1-p)) (d*p),le_max_right (d*(1-p)) (d*p)]

/- Four-state shift. The mass is unnormalized by 7 times two to the
number of steps. Testing against an arbitrary function identifies the
whole joint law, including support at the endpoint of the window. -/

@[ext] structure Row where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def advance (p q : Row) : Row := ⟨2*q.b,2*q.c,2*q.d+p.a,p.a⟩
def stat : Row := ⟨2,2,2,1⟩
def bill (p : Row) := -p.a+p.b+p.c+p.d
def valueMean (p : Row) := (2*p.a+2*p.b+2*p.c+p.d)/7

def bellman (γ : ℝ) (p : Row) : Row :=
  ⟨-1+γ*(p.c+p.d)/2, 1+γ*p.a, 1+γ*p.b, 1+γ*p.c⟩

def stationary_stmt : Prop :=
  advance stat stat = (⟨4,4,4,2⟩ : Row) ∧
  ∀ γ d : ℝ, d*(1-γ)=1 → ∀ p : Row, bellman γ p = p → valueMean p = 3*d/7

theorem stationary : stationary_stmt := by
  constructor
  · ext <;> norm_num [advance,stat]
  intro γ d h p hp
  have e : valueMean p = 3/7 + γ*valueMean p := by
    conv => lhs; rw [← hp]
    simp only [valueMean,bellman]
    ring
  linear_combination d*e - valueMean p*h

def msve (p : Row) (x : ℝ) :=
  (2*(p.a-x)^2+2*(p.b-x)^2+2*(p.c-x)^2+(p.d-x)^2)/7

def stationary_risk_stmt : Prop :=
  ∀ p : Row, ∀ x δ : ℝ,
    msve p x = msve p (valueMean p) + (valueMean p-x)^2 ∧
    (δ ≤ x → x ≤ valueMean p → msve p x ≤ msve p (valueMean p)+(valueMean p-δ)^2)

theorem stationary_risk : stationary_risk_stmt := by
  intro p x δ
  have h : msve p x = msve p (valueMean p) + (valueMean p-x)^2 := by
    unfold msve valueMean
    ring
  refine ⟨h,?_⟩
  intro hx hy
  rw [h]
  nlinarith

def windowLaw : ℕ → (ℕ → ℝ) → Row
  | 0, f => ⟨2*f 0,2*f 0,2*f 0,f 0⟩
  | n+1, f => advance (windowLaw n f) (windowLaw n (fun k => f (k+1)))

lemma counts1 (f : ℕ → ℝ) :
    windowLaw 1 f =
      ⟨4*f 1, 4*f 1, 2*f 0+2*f 1, 2*f 0⟩ := by
  rw [windowLaw,windowLaw,windowLaw]
  ext <;> simp only [advance] <;> ring

lemma counts2 (f : ℕ → ℝ) :
    windowLaw 2 f =
      ⟨8*f 2, 4*f 1+4*f 2, 8*f 1, 4*f 1⟩ := by
  rw [windowLaw,counts1,counts1]
  ext <;> simp only [advance] <;> ring

lemma counts3 (f : ℕ → ℝ) :
    windowLaw 3 f =
      ⟨8*f 2+8*f 3, 16*f 2, 16*f 2, 8*f 2⟩ := by
  rw [windowLaw,counts2,counts2]
  ext <;> simp only [advance] <;> ring

lemma counts4 (f : ℕ → ℝ) :
    windowLaw 4 f =
      ⟨32*f 3, 32*f 3, 8*f 2+24*f 3, 8*f 2+8*f 3⟩ := by
  rw [windowLaw,counts3,counts3]
  ext <;> simp only [advance] <;> ring

lemma counts5 (f : ℕ → ℝ) :
    windowLaw 5 f =
      ⟨64*f 4, 16*f 3+48*f 4, 48*f 3+16*f 4, 32*f 3⟩ := by
  rw [windowLaw,counts4,counts4]
  ext <;> simp only [advance] <;> ring

lemma counts6 (f : ℕ → ℝ) :
    windowLaw 6 f =
      ⟨32*f 4+96*f 5, 96*f 4+32*f 5, 128*f 4, 64*f 4⟩ := by
  rw [windowLaw,counts5,counts5]
  ext <;> simp only [advance] <;> ring

lemma counts7 (f : ℕ → ℝ) :
    windowLaw 7 f =
      ⟨192*f 5+64*f 6, 256*f 5, 32*f 4+224*f 5, 32*f 4+96*f 5⟩ := by
  rw [windowLaw,counts6,counts6]
  ext <;> simp only [advance] <;> ring

lemma counts8 (f : ℕ → ℝ) :
    windowLaw 8 f =
      ⟨512*f 6, 64*f 5+448*f 6, 256*f 5+256*f 6, 192*f 5+64*f 6⟩ := by
  rw [windowLaw,counts7,counts7]
  ext <;> simp only [advance] <;> ring

lemma counts9 (f : ℕ → ℝ) :
    windowLaw 9 f =
      ⟨128*f 6+896*f 7, 512*f 6+512*f 7, 896*f 6+128*f 7, 512*f 6⟩ := by
  rw [windowLaw,counts8,counts8]
  ext <;> simp only [advance] <;> ring

lemma counts10 (f : ℕ → ℝ) :
    windowLaw 10 f =
      ⟨1024*f 7+1024*f 8, 1792*f 7+256*f 8, 128*f 6+1920*f 7, 128*f 6+896*f 7⟩ := by
  rw [windowLaw,counts9,counts9]
  ext <;> simp only [advance] <;> ring

lemma counts11 (f : ℕ → ℝ) :
    windowLaw 11 f =
      ⟨3584*f 8+512*f 9, 256*f 7+3840*f 8, 1280*f 7+2816*f 8, 1024*f 7+1024*f 8⟩ := by
  rw [windowLaw,counts10,counts10]
  ext <;> simp only [advance] <;> ring

def window_law_stmt : Prop := ∀ f : ℕ → ℝ,
    windowLaw 12 f =
      ⟨512*f 8+7680*f 9, 2560*f 8+5632*f 9, 5632*f 8+2560*f 9, 3584*f 8+512*f 9⟩

theorem window_law : window_law_stmt := by
  intro f
  rw [windowLaw,counts11,counts11]
  ext <;> simp only [advance] <;> ring

def signSlope (p : ℕ) := slope p (12-(p:ℝ))
def crossMoment := bill (windowLaw 12 signSlope)/(7*2^12)

def shift_moment_stmt : Prop :=
  signSlope 8 = 3/2 ∧ signSlope 9 = 8/3 ∧
    2*signSlope 8-signSlope 9 = 1/3 ∧ crossMoment = 115/168 ∧ 0 < crossMoment

theorem shift_moment : shift_moment_stmt := by
  norm_num [shift_moment_stmt,crossMoment,window_law signSlope,bill,signSlope,slope]

def complete_run_stmt : Prop :=
  ∀ p q r : ℕ, p ∈ ({8,9} : Finset ℕ) → q ∈ ({8,9} : Finset ℕ) →
    r ∈ ({8,9} : Finset ℕ) → ∀ z E : ℝ, 0 ≤ z → E ≤ 1/6 →
    1/6 ≤ signSlope p+signSlope q+z-signSlope r-E

theorem complete_run : complete_run_stmt := by
  intro p q r hp hq hr z E hz he
  simp only [mem_insert,mem_singleton] at hp hq hr
  obtain ⟨h,k,_⟩ := shift_moment
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    rcases hr with rfl|rfl <;> linarith

def walk (Z cost : ℕ → ℝ) (a b : ℝ) (N : ℕ) :=
  ∀ j < N, Z (j+1) + a*b*cost j ≤ Z j

def passage_bound_stmt : Prop :=
  ∀ (Z cost : ℕ → ℝ) (a b : ℝ), 0 < a → 0 < b →
    ∀ N, 0 < Z N → walk Z cost a b N →
      (∑ j ∈ range N, cost j) < Z 0 / (a*b)

theorem passage_bound : passage_bound_stmt := by
  intro Z cost a b ha hb N hz w
  have h := sum_le_sum (s := range N)
    (fun j hj => show a*b*cost j ≤ Z j-Z (j+1) by linarith [w j (mem_range.mp hj)])
  rw [← mul_sum,sum_range_sub'] at h
  rw [lt_div_iff₀ (by positivity : 0 < a*b),mul_comm]
  linarith

def finite_passage_stmt : Prop :=
  ∀ (Z cost : ℕ → ℝ) (a b : ℝ), 0 < a → 0 < b →
    Tendsto (fun N => ∑ j ∈ range N, cost j) atTop atTop →
    ∃ N, Z N ≤ 0 ∨ ¬ walk Z cost a b N

theorem finite_passage : finite_passage_stmt := by
  intro Z cost a b ha hb ht
  obtain ⟨N,h⟩ := (ht.eventually (eventually_ge_atTop (Z 0/(a*b)))).exists
  refine ⟨N,or_iff_not_imp_left.mpr (fun hz w => ?_)⟩
  exact (passage_bound Z cost a b ha hb N (lt_of_not_ge hz) w).not_ge h

/- Summation by parts with an arbitrary, possibly selected endpoint.
No independence is needed between endpoint, steps and increments. -/
def prefixSum (x : ℕ → ℝ) (N : ℕ) := ∑ i ∈ range N, x i
def integralSum (w x : ℕ → ℝ) (N : ℕ) := ∑ i ∈ range N, w i*x i

lemma shiftUpper (x w : ℕ → ℝ) (C : ℝ) (hx : ∀ i, prefixSum x i ≤ C)
    (hw : Antitone w) (N : ℕ) :
    integralSum w x N + w N*(C-prefixSum x N) ≤ w 0*C := by
  induction N with
  | zero => simp [integralSum,prefixSum]
  | succ N ih =>
    have b := mul_le_mul_of_nonneg_right (hw (Nat.le_succ N)) (sub_nonneg.mpr (hx (N+1)))
    simp only [integralSum,prefixSum,sum_range_succ] at ih b ⊢
    linarith only [ih,b]

lemma offsetUpper (x w : ℕ → ℝ) (C ε : ℝ) (hx : ∀ i, prefixSum x i ≤ C+i*ε)
    (hw : Antitone w) (hp : ∀ i, 0 ≤ w i) (N : ℕ) :
    integralSum w x N ≤ w 0*C+prefixSum w N*ε := by
  let z (i : ℕ) := x i-ε
  have h (i : ℕ) : prefixSum z i ≤ C := by
    have a := hx i
    simp [z,prefixSum,sum_sub_distrib] at a ⊢
    linarith
  have k := shiftUpper z w C h hw N
  have v : integralSum w z N ≤ w 0*C := by
    linarith only [k,mul_nonneg (hp N) (sub_nonneg.mpr (h N))]
  simp only [integralSum,z,mul_sub,sum_sub_distrib,← sum_mul] at v
  unfold integralSum prefixSum
  linarith

def weighted_prefix_stmt : Prop :=
  ∀ (x w : ℕ → ℝ) (C ε : ℝ), (∀ i, |prefixSum x i| ≤ C+i*ε) →
    Antitone w → (∀ i, 0 ≤ w i) → ∀ N,
    |integralSum w x N| ≤ w 0*C+prefixSum w N*ε

theorem weighted_prefix : weighted_prefix_stmt := by
  intro x w C ε hx hw hp N
  have h (i : ℕ) : prefixSum (-x) i ≤ C+i*ε := by
    rw [show prefixSum (-x) i = -prefixSum x i by simp [prefixSum]]
    exact (neg_le_abs _).trans (hx i)
  have q := offsetUpper (-x) w C ε h hw hp N
  rw [show integralSum w (-x) N = -integralSum w x N by simp [integralSum]] at q
  exact abs_le.mpr ⟨neg_le.mp q,offsetUpper x w C ε
    (fun i => (le_abs_self _).trans (hx i)) hw hp N⟩

lemma prefixSteady (x : ℕ → ℝ)
    (hx : Tendsto (fun i => prefixSum x i / (i:ℝ)) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |prefixSum x i| ≤ C+i*ε := by
  have ev := hx.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa using he))
  obtain ⟨M,h⟩ := eventually_atTop.1 (ev.and (eventually_gt_atTop 0))
  let C := ∑ i ∈ range M, |prefixSum x i|
  have p : 0 ≤ C := by unfold C; positivity
  refine ⟨C,p,fun i => ?_⟩
  rcases lt_or_ge i M with hi|hi
  · have u : |prefixSum x i| ≤ C :=
      single_le_sum (f := fun j => |prefixSum x j|) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)
    exact u.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨a,b⟩ := h i hi
  change |prefixSum x i/(i:ℝ)| < ε at a
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ i)] at a
  have l : (0:ℝ) < i := by exact_mod_cast b
  linarith [(div_lt_iff₀ l).mp a]

def selected_mean_stmt : Prop :=
  ∀ (x : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (N : ℕ → ℕ),
    Tendsto (fun i => prefixSum x i/(i:ℝ)) atTop (𝓝 0) →
    (∀ k, Antitone (w k)) → (∀ k j, 0 ≤ w k j) →
    (∀ k, w k 0 ≤ 1) → Tendsto (fun k => prefixSum (w k) (N k)) atTop atTop →
    Tendsto (fun k => integralSum (w k) x (N k)/prefixSum (w k) (N k)) atTop (𝓝 0)

theorem selected_mean : selected_mean_stmt := by
  intro x w N hx hw hp h1 ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hc,g⟩ := prefixSteady x hx (ε/2) (by positivity)
  filter_upwards [ht.eventually (eventually_gt_atTop (2*C/ε))] with k hk
  change 2*C/ε < prefixSum (w k) (N k) at hk
  have v : 0 < prefixSum (w k) (N k) := lt_of_le_of_lt (by positivity) hk
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos v,div_lt_iff₀ v]
  apply lt_of_le_of_lt (weighted_prefix x (w k) _ _ g (hw k) (hp k) (N k))
  linarith only [mul_le_mul_of_nonneg_right (h1 k) hc,(div_lt_iff₀ he).mp hk]

/- A family of stopped runs indexed by the age of the head. x is the
centered statistic on the common future path, and B is its mean before
centering. The local approximation is required only before the stop. -/
structure Segment (Z x : ℕ → ℝ) (a B α : ℝ) where
  z : ℕ → ℕ → ℝ
  w : ℕ → ℕ → ℝ
  stop : ℕ → ℕ
  error : ℕ → ℝ
  cap : ℝ
  pos : 0 < cap
  beginAt : ∀ k, z k 0 = Z k
  ends : Tendsto (fun k => z k (stop k)/Z k) atTop (𝓝 α)
  mono : ∀ k, Antitone (w k)
  good : ∀ k j, 0 ≤ w k j
  size : ∀ k, w k 0 ≤ 1
  vanish : Tendsto error atTop (𝓝 0)
  limit : ∀ k j, j < stop k → z k j-z k (j+1) ≤ cap*w k j
  approx : ∀ k j, j < stop k →
    |z k j-z k (j+1) - w k j * (a*(x j+B))| ≤ error k*w k j

def spent {Z x : ℕ → ℝ} {a B α : ℝ} (s : Segment Z x a B α) (k : ℕ) :=
  prefixSum (s.w k) (s.stop k)

def crossing_exposure_stmt : Prop :=
  ∀ (Z x : ℕ → ℝ) (a B α : ℝ) (s : Segment Z x a B α), α < 1 →
    Tendsto Z atTop atTop → Tendsto (spent s) atTop atTop

theorem crossing_exposure : crossing_exposure_stmt := by
  intro Z x a B α s hα ht
  have pos : 0 < (1-α)/2 := by linarith
  apply tendsto_atTop.mpr
  intro y
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (s.cap*y/((1-α)/2))),
    s.ends.eventually (gt_mem_nhds (show α < (1+α)/2 by linarith))] with k hk l u
  have b := sum_le_sum (s := range (s.stop k)) (fun j hj => s.limit k j (mem_range.mp hj))
  rw [sum_range_sub' (s.z k),s.beginAt,← mul_sum] at b
  apply le_of_mul_le_mul_left _ s.pos
  unfold spent prefixSum
  linarith only [b,(div_lt_iff₀ hk).mp u,(div_lt_iff₀ pos).mp l]

def stopped_error_stmt : Prop :=
  ∀ (Z x : ℕ → ℝ) (a B α : ℝ) (s : Segment Z x a B α) (k : ℕ),
    |Z k-s.z k (s.stop k) -
      (a*integralSum (s.w k) x (s.stop k) + a*B*spent s k)| ≤ s.error k*spent s k

theorem stopped_error : stopped_error_stmt := by
  intro Z x a B α s k
  let u j := s.z k j-s.z k (j+1)-s.w k j*(a*(x j+B))
  have b := (abs_sum_le_sum_abs u (range (s.stop k))).trans
    (sum_le_sum (fun j hj => s.approx k j (mem_range.mp hj)))
  have d (j : ℕ) : u j = s.z k j-s.z k (j+1)-(a*(s.w k j*x j)+a*B*s.w k j) := by
    unfold u
    ring
  simp_rw [d] at b
  rw [sum_sub_distrib,sum_range_sub' (s.z k),s.beginAt,
    sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at b
  exact b

def stopped_limit_stmt : Prop :=
  ∀ (Z x : ℕ → ℝ) (a B α : ℝ) (s : Segment Z x a B α), 0 < a → 0 < B → α < 1 →
    Tendsto Z atTop atTop → Tendsto (fun i => prefixSum x i/(i:ℝ)) atTop (𝓝 0) →
    Tendsto (fun k => spent s k / Z k) atTop (𝓝 ((1-α)/(a*B)))

theorem stopped_limit : stopped_limit_stmt := by
  intro Z x a B α s ha hb hα ht hx
  have hl := crossing_exposure Z x a B α s hα ht
  let m (k : ℕ) := integralSum (s.w k) x (s.stop k)
  let r (k : ℕ) := Z k-s.z k (s.stop k)
  have h : Tendsto (fun k => (r k - (a*m k+a*B*spent s k)) / spent s k)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hl.eventually (eventually_gt_atTop 0),
      s.vanish.eventually (gt_mem_nhds he)] with k hk he'
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hk,div_lt_iff₀ hk]
    exact (stopped_error Z x a B α s k).trans_lt (mul_lt_mul_of_pos_right he' hk)
  have p := selected_mean x s.w s.stop hx s.mono s.good s.size hl
  have q : Tendsto (fun k => r k/spent s k) atTop (𝓝 (a*B)) := by
    have e := h.add ((p.const_mul a).add_const (a*B))
    rw [mul_zero,zero_add,zero_add] at e
    refine e.congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with k hk
    change (r k - (a*m k+a*B*spent s k))/spent s k +
      (a*(m k/spent s k)+a*B) = r k/spent s k
    field_simp
    ring
  have e := (s.ends.const_sub 1).div q (mul_pos ha hb).ne'
  refine e.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop 0),
    q.eventually (lt_mem_nhds (mul_pos ha hb))] with k z c pos
  have d : 0 < r k := by linarith [(lt_div_iff₀ c).mp (show 0 < r k / spent s k from pos)]
  change (1-s.z k (s.stop k)/Z k)/(r k/spent s k) = spent s k/Z k
  rw [show 1-s.z k (s.stop k)/Z k = r k/Z k by unfold r; field_simp]
  field_simp

def total_passage_stmt : Prop :=
  ∀ (Z x U : ℕ → ℝ) (a B K : ℝ), 0 < a → 0 < B → 0 < K →
    Tendsto Z atTop atTop → Tendsto (fun i => prefixSum x i/(i:ℝ)) atTop (𝓝 0) →
    (∀ α : ℝ, 0 < α → α < 1 → ∃ s : Segment Z x a B α,
      ∀ᶠ k in atTop, |U k-spent s k| ≤ K*α*Z k) →
    Tendsto (fun k => U k/Z k) atTop (𝓝 (1/(a*B)))

theorem total_passage : total_passage_stmt := by
  intro Z x U a B K ha hb hk ht hx h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := K+1/(a*B)
  have hc : 0 < C := by unfold C; positivity
  let α := min (1/2) (ε/(3*C))
  have hα : 0 < α := by unfold α; positivity
  have hh : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have small := (le_div_iff₀ (by positivity : 0 < 3*C)).mp
    (show α ≤ ε/(3*C) from min_le_right _ _)
  obtain ⟨s,v⟩ := h α hα hh
  have l := stopped_limit Z x a B α s ha hb hh ht hx
  filter_upwards [ht.eventually (eventually_gt_atTop 0),v,
    Metric.tendsto_nhds.mp l (ε/3) (by positivity)] with k z b r
  rw [Real.dist_eq] at r ⊢
  have d : |U k/Z k-spent s k/Z k| ≤ K*α := by
    rw [← sub_div,abs_div,abs_of_pos z,div_le_iff₀ z]
    exact b
  rw [show (1-α)/(a*B) = 1/(a*B) - α*(1/(a*B)) by ring] at r
  have pos : 0 ≤ α*(1/(a*B)) := by positivity
  unfold C at small
  rw [abs_lt] at r ⊢
  rw [abs_le] at d
  constructor <;> linarith

def shape_limit_stmt : Prop :=
  ∀ (S R : ℕ → ℝ), Tendsto R atTop atTop → (∀ k, 0 < S k) →
    (∀ k, (S k)^2-4*(R k)^2 ∈ Set.Icc (0:ℝ) 1) →
    Tendsto (fun k => S k/(2*R k)) atTop (𝓝 1)

theorem shape_limit : shape_limit_stmt := by
  intro S R h hp hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.eventually (eventually_gt_atTop 1),
    h.eventually (eventually_gt_atTop (1/ε))] with k u v
  obtain ⟨b,c⟩ := hb k
  have e := (div_lt_iff₀ he).mp v
  have p := hp k
  have a : 2*R k ≤ S k := by nlinarith
  have d : S k < 2*R k+1 := by nlinarith
  have z : 0 < 2*R k := by linarith
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ z).mpr (by linarith))),
      sub_lt_iff_lt_add,div_lt_iff₀ z]
  linarith

def ageScale (T : ℝ) := Real.sqrt (T/Real.log T)
def startCost (S t : ℝ) := 1/(S*t)

def age_normalization_stmt : Prop :=
  ∀ (G T S R t : ℕ → ℝ) (n C v : ℝ), 0 < n → 0 < C → 0 < v →
    Tendsto G atTop atTop → Tendsto T atTop atTop → Tendsto R atTop atTop →
    (∀ k, 0 < S k) → (∀ k, 0 < t k) → (∀ k, (S k)^2-4*(R k)^2 ∈ Set.Icc (0:ℝ) 1) →
    Tendsto (fun k => 2*n*R k*t k*G k) atTop (𝓝 1) →
    Tendsto (fun k => scaleW (G k)/T k) atTop (𝓝 (C*v^2/(2*n^2))) →
    Tendsto (fun k => startCost (S k) (t k)) atTop atTop ∧
    Tendsto (fun k => startCost (S k) (t k)/ageScale (T k)) atTop (𝓝 (v*Real.sqrt C))

theorem age_normalization : age_normalization_stmt := by
  intro G T S R t n C v hn hc hv hg ht hr hs hp hb hq hw
  have u := log_ratio G T _ (by positivity) hg ht hw
  have e := shape_limit S R hr hs hb
  have z : Tendsto (fun k => startCost (S k) (t k)/G k) atTop (𝓝 n) := by
    have w := (tendsto_const_nhds (x := n)).div (e.mul hq) (by norm_num)
    rw [one_mul,div_one] at w
    refine w.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0),
      hg.eventually (eventually_gt_atTop 0)] with k r g
    have s := hs k
    have p := hp k
    simp only [Pi.div_apply]
    unfold startCost
    field_simp
  have i : Tendsto (fun k => startCost (S k) (t k)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [z.eventually (lt_mem_nhds (show n/2 < n by linarith)),
      hg.eventually (eventually_gt_atTop 0),
      hg.eventually (eventually_gt_atTop (y/(n/2)))] with k q g v'
    linarith only [(lt_div_iff₀ g).mp q,(div_lt_iff₀ (by positivity : 0 < n/2)).mp v']
  refine ⟨i,?_⟩
  have a : Tendsto (fun k => G k/ageScale (T k)) atTop (𝓝 (v*Real.sqrt C/n)) := by
    have l := (hw.mul u).sqrt
    rw [show C*v^2/(2*n^2)*2 = (v*Real.sqrt C/n)^2 by
      rw [div_pow,mul_pow,Real.sq_sqrt hc.le]
      field_simp,Real.sqrt_sq (by positivity)] at l
    refine l.congr' ?_
    filter_upwards [hg.eventually (eventually_gt_atTop 1),
      ht.eventually (eventually_gt_atTop 1)] with k g t'
    have pg : 0 < G k := by linarith
    have pt : 0 < T k := by linarith
    have lg := Real.log_pos g
    have lt' := Real.log_pos t'
    rw [show scaleW (G k)/T k * (Real.log (T k)/Real.log (G k)) =
      (G k/ageScale (T k))^2 by
      rw [scaleW,div_pow,ageScale,Real.sq_sqrt (by positivity)]
      field_simp,Real.sqrt_sq (by unfold ageScale; positivity)]
  have l := z.mul a
  rw [show n*(v*Real.sqrt C/n) = v*Real.sqrt C by field_simp] at l
  refine l.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with k g
  rw [div_mul_div_comm,mul_comm (G k),mul_div_mul_right _ _ g.ne']

/-- End-to-end deterministic implication for the two passage criteria.
It takes the window strong law, the pretraining asymptotics for G and W,
and the stopped local estimates with their residual cost bound as inputs. -/
def age_cost_stmt : Prop :=
  ∀ (G T S R t x U : ℕ → ℝ) (n C v d K : ℝ),
    0 < n → 0 < C → 0 < v → 0 < d → 0 < K →
    Tendsto G atTop atTop → Tendsto T atTop atTop → Tendsto R atTop atTop →
    (∀ k, 0 < S k) → (∀ k, 0 < t k) → (∀ k, (S k)^2-4*(R k)^2 ∈ Set.Icc (0:ℝ) 1) →
    Tendsto (fun k => 2*n*R k*t k*G k) atTop (𝓝 1) →
    Tendsto (fun k => scaleW (G k)/T k) atTop (𝓝 (C*v^2/(2*n^2))) →
    Tendsto (fun i => prefixSum x i/(i:ℝ)) atTop (𝓝 0) →
    let Z := fun k => startCost (S k) (t k)
    (∀ α : ℝ, 0 < α → α < 1 → ∃ s : Segment Z x (v*d) crossMoment α,
      ∀ᶠ k in atTop, |U k-spent s k| ≤ K*α*Z k) →
    Tendsto (fun k => U k/ageScale (T k)) atTop (𝓝 (168*Real.sqrt C/(115*d)))

theorem age_cost : age_cost_stmt := by
  intro G T S R t x U n C v d K hn hc hv hd hk hg ht hr hs hp hb hq hw hx Z h
  obtain ⟨hz,hl⟩ := age_normalization G T S R t n C v hn hc hv hg ht hr hs hp hb hq hw
  have hm := shift_moment.2.2.2
  have e := (total_passage Z x U (v*d) crossMoment K (by positivity) hm.2 hk hz hx h).mul hl
  rw [hm.1,show 1/(v*d*(115/168))*(v*Real.sqrt C) = 168*Real.sqrt C/(115*d)
    by field_simp] at e
  refine e.congr' (Eventually.of_forall fun k => ?_)
  have p : 0 < Z k := by dsimp [Z,startCost]; exact one_div_pos.mpr (mul_pos (hs k) (hp k))
  change U k/Z k*(Z k/ageScale (T k)) = _
  rw [div_mul_div_comm,mul_comm (Z k),mul_div_mul_right _ _ p.ne']

/- Deterministic convergence with a converging series of disturbances.
This covers both centered task increments and summable Taylor errors. -/
def tracking_stmt : Prop :=
  ∀ (a b s x : ℕ → ℝ) (c : ℝ), (∀ i, a i ∈ Set.Icc (0:ℝ) 1) →
    (∀ i, x (i+1) = (1-a i)*x i+a i*b i+(s (i+1)-s i)) →
    Tendsto (prefixSum a) atTop atTop → Tendsto b atTop (𝓝 0) →
    Tendsto s atTop (𝓝 c) → Tendsto x atTop (𝓝 0)

theorem tracking : tracking_stmt := by
  intro a b s x c ha h ht hb hs
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pos : 0 < ε/5 := by positivity
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hb _ pos).and
    (Metric.tendsto_nhds.mp hs _ pos))
  let A i := a (m+i)
  let B i := b (m+i)
  let S i := s (m+i)-c
  have u (i : ℕ) : |B i| ≤ ε/5 := by
    simpa [Real.dist_eq,B] using (hm _ (Nat.le_add_right m i)).1.le
  have v (i : ℕ) : |S i| ≤ ε/5 := by
    simpa [Real.dist_eq,S] using (hm _ (Nat.le_add_right m i)).2.le
  have e (j : ℕ) : x (m+j) = response A B S (x m) j := by
    induction j with
    | zero => simp [response]
    | succ j ih =>
      rw [← Nat.add_assoc,h,ih,response]
      unfold A B S
      rw [Nat.add_assoc]
      ring
  have q : Tendsto (prefixSum A) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [ht.eventually (eventually_ge_atTop (prefixSum a m+y))] with j hj
    have b' : prefixSum a j ≤ prefixSum a (m+j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) (fun i _ _ => (ha i).1)
    unfold prefixSum at b'
    rw [sum_range_add] at b'
    change prefixSum a j ≤ prefixSum a m + prefixSum A j at b'
    linarith
  have l := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp q)).mul_const
    (|x m|+ε/5)
  rw [zero_mul] at l
  obtain ⟨j,hj⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds pos))
  filter_upwards [eventually_ge_atTop (m+j)] with k hk
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  have w := exponential_envelope A B S (x m) _ _ (fun _ => ha _) u v r
  have z : Real.exp (-(∑ i ∈ range r, A i)) * (|x m|+ε/5) < ε/5 := hj r (by omega)
  rw [Real.dist_eq,sub_zero,e]
  linarith

def weighted_average_stmt : Prop :=
  ∀ (w x : ℕ → ℝ) (v : ℝ), (∀ i, 0 ≤ w i) →
    Tendsto (prefixSum w) atTop atTop → Tendsto x atTop (𝓝 v) →
    Tendsto (fun i => integralSum w x i/prefixSum w i) atTop (𝓝 v)

theorem weighted_average : weighted_average_stmt := by
  intro w x v hw ht hx
  let U i := integralSum w x i-prefixSum w i*v
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pos : 0 < ε/2 := by positivity
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx _ pos)
  have h (j : ℕ) (hj : m ≤ j) : |U j| ≤ |U m|+prefixSum w j*(ε/2) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have a : 0 ≤ prefixSum w m := sum_nonneg (fun i _ => hw i)
      exact le_add_of_nonneg_right (by positivity)
    | succ j hj ih =>
      have e : U (j+1) = U j+w j*(x j-v) := by
        simp only [U,integralSum,prefixSum,sum_range_succ]
        ring
      rw [e,prefixSum,sum_range_succ]
      have a := hm j hj
      rw [Real.dist_eq] at a
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (hw j)]
      unfold prefixSum at ih
      linarith only [ih,mul_le_mul_of_nonneg_left a.le (hw j)]
  filter_upwards [eventually_ge_atTop m,ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (|U m|/(ε/2)))] with k hk hp hu
  rw [Real.dist_eq,show integralSum w x k/prefixSum w k-v = U k/prefixSum w k by
    unfold U; field_simp,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  linarith only [h k hk,(div_lt_iff₀ pos).mp hu]

lemma massDiverges (w T : ℕ → ℝ) (r : ℝ) (hr : 0 < r) (ht : Tendsto T atTop atTop)
    (h : Tendsto (fun k => prefixSum w k/T k) atTop (𝓝 r)) :
    Tendsto (prefixSum w) atTop atTop := by
  apply tendsto_atTop.mpr
  intro y
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (y/(r/2))),
    h.eventually (lt_mem_nhds (show r/2 < r by linarith))] with k hp a b
  linarith only [(lt_div_iff₀ hp).mp b,(div_lt_iff₀ (by positivity : 0 < r/2)).mp a]

def normalized_path_stmt : Prop :=
  ∀ (w x T y e : ℕ → ℝ) (p c : ℝ), 0 < p →
    (∀ i, 0 ≤ w i) → Tendsto T atTop atTop →
    Tendsto (fun k => prefixSum w k/T k) atTop (𝓝 p) →
    Tendsto x atTop (𝓝 c) → Tendsto (fun k => e k/T k) atTop (𝓝 0) →
    (∀ i, y (i+1)-y i = w i*x i + (e (i+1)-e i)) →
    Tendsto (fun k => y k/T k) atTop (𝓝 (p*c))

theorem normalized_path : normalized_path_stmt := by
  intro w x T y e p c hp hw ht hr hx he h
  have g := massDiverges w T p hp ht hr
  have u := weighted_average w x c hw g hx
  have v := ((hr.mul u).add he).add ((tendsto_const_nhds (x := y 0-e 0)).div_atTop ht)
  rw [add_zero,add_zero] at v
  refine v.congr' ?_
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with k a
  have f := sum_congr (show range k = range k from rfl) (fun i _ => h i)
  rw [sum_range_sub y,sum_add_distrib,sum_range_sub e] at f
  change prefixSum w k/T k*(integralSum w x k/prefixSum w k)+e k/T k+(y 0-e 0)/T k = _
  rw [div_mul_div_comm,mul_comm (prefixSum w k),mul_div_mul_right _ _ a.ne',
    ← add_div,← add_div]
  exact congrArg (· / T k) (by unfold integralSum; linarith only [f])

/- Pathwise implications of the task-scale recursions. The stochastic
inputs concern weighted sums, never a conditional independence assertion
about a fitted readout. The lower bound needs no limit for the readout. -/
structure Training where
  step : ℕ → ℝ
  flip : ℕ → ℝ
  v : ℕ → ℝ
  scoreSignal : ℕ → ℝ
  curv : ℕ → ℝ
  noise : ℕ → ℝ
  G : ℕ → ℝ
  t : ℕ → ℝ
  L : ℕ → ℝ
  residual : ℕ → ℝ
  lo : ℝ
  cap : ℝ
  smallPos : 0 < lo
  largePos : 0 < cap
  rate : ∀ i, 0 ≤ step i
  infinite : Tendsto (prefixSum step) atTop atTop
  event : ∀ i, 0 ≤ flip i
  flipLaw : Tendsto (fun j => prefixSum (fun i => step i*flip i) j/prefixSum step j)
    atTop (𝓝 (1/2))
  centered : ∃ C : ℝ, ∀ j, -C ≤ ∑ i ∈ range j, step i*(flip i-1/2)*(v i)^2
  forcing : ∀ i, lo ≤ scoreSignal i
  curvature : ∀ i, lo ≤ curv i ∧ curv i ≤ cap
  relax : ∀ i, step i*curv i ≤ 1
  bounded : ∀ i, |v i| ≤ cap ∧ |noise i| ≤ cap
  convergence : ∃ z : ℝ, Tendsto noise atTop (𝓝 z)
  fit : ∀ i, v (i+1)-v i =
    step i*(scoreSignal i-curv i*v i)+(noise (i+1)-noise i)
  base : ∀ i, 1 ≤ G i
  gain : ∀ i, lo ≤ L i
  amp : ∀ i, 0 < t i ∧ t i*G i ≤ cap
  negligible : Tendsto (fun i => residual i/prefixSum step i) atTop (𝓝 0)
  growth : ∀ i, scaleW (G (i+1))-scaleW (G i) =
    step i*flip i*(v i)^2*L i+(residual (i+1)-residual i)

def force_mean_stmt : Prop :=
  ∀ A : Training, ∀ N, A.lo*prefixSum A.step N - 4*A.cap ≤
    A.cap * ∑ i ∈ range N, A.step i*|A.v i|

theorem force_mean : force_mean_stmt := by
  intro A N
  have h (i : ℕ) : A.lo*A.step i-A.cap*(A.step i*|A.v i|) ≤
      A.v (i+1)-A.v i-(A.noise (i+1)-A.noise i) := by
    rw [A.fit,add_sub_cancel_right]
    have p := A.smallPos.le.trans (A.curvature i).1
    have b := mul_le_mul (A.curvature i).2 (le_refl |A.v i|) (abs_nonneg _) A.largePos.le
    have e : A.lo-A.cap*|A.v i| ≤ A.scoreSignal i-A.curv i*A.v i :=
      sub_le_sub (A.forcing i)
        ((mul_le_mul_of_nonneg_left (le_abs_self _) p).trans b)
    linarith only [mul_le_mul_of_nonneg_left e (A.rate i)]
  have z := sum_le_sum (s := range N) (fun i _ => h i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
    sum_range_sub A.v,sum_range_sub A.noise] at z
  unfold prefixSum
  linarith only [z,(abs_le.mp (A.bounded N).1).2,(abs_le.mp (A.bounded 0).1).1,
    (abs_le.mp (A.bounded N).2).1,(abs_le.mp (A.bounded 0).2).2]

def amplitude_floor_stmt : Prop :=
  ∀ A : Training, ∃ b : ℝ, 0 < b ∧ ∀ᶠ N in atTop,
    b*prefixSum A.step N ≤ ∑ i ∈ range N, A.step i*|A.v i|

theorem amplitude_floor : amplitude_floor_stmt := by
  intro A
  have e := A.largePos
  have d := A.smallPos
  refine ⟨A.lo/(2*A.cap),by positivity,?_⟩
  filter_upwards [A.infinite.eventually (eventually_gt_atTop (8*A.cap/A.lo))] with N h
  apply le_of_mul_le_mul_left _ e
  rw [← mul_assoc,show A.cap*(A.lo/(2*A.cap)) = A.lo/2 by field_simp]
  linarith only [force_mean A N,(div_lt_iff₀ d).mp h]

def trained_growth_stmt : Prop :=
  ∀ A : Training, ∃ m : ℝ, 0 < m ∧ ∀ᶠ N in atTop,
    m*prefixSum A.step N ≤ scaleW (A.G N)

theorem trained_growth : trained_growth_stmt := by
  intro A
  obtain ⟨b,hb,z⟩ := amplitude_floor A
  obtain ⟨R,hr⟩ := A.centered
  let c := A.lo*b^2/4
  have d := A.smallPos
  have hc : 0 < c := by unfold c; positivity
  let a := A.lo*R+A.residual 0-scaleW (A.G 0)
  have l := ((tendsto_const_nhds (x := a)).div_atTop A.infinite).sub A.negligible
  rw [sub_zero] at l
  refine ⟨c,hc,?_⟩
  filter_upwards [z,A.infinite.eventually (eventually_gt_atTop 0),
    l.eventually (gt_mem_nhds hc)] with N y t h
  have w := sum_congr (show range N = range N from rfl) (fun i _ => A.growth i)
  rw [sum_range_sub (fun i => scaleW (A.G i)),sum_add_distrib,sum_range_sub A.residual] at w
  have g := drift_budget N A.step A.v A.flip A.L A.lo b R
    (A.residual 0-A.residual N-scaleW (A.G 0)) (scaleW (A.G N))
    hb.le d.le A.rate A.event A.gain y (hr N) (by linarith only [w])
  change a/prefixSum A.step N - A.residual N/prefixSum A.step N < c at h
  rw [← sub_div,div_lt_iff₀ t] at h
  unfold c a prefixSum at h
  unfold c prefixSum
  linarith only [g,h]

def parameter_escape_stmt : Prop :=
  ∀ A : Training, Tendsto A.G atTop atTop ∧ Tendsto A.t atTop (𝓝 0)

theorem parameter_escape : parameter_escape_stmt := by
  intro A
  obtain ⟨m,p,h⟩ := trained_growth A
  have l : Tendsto A.G atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [h,A.infinite.eventually (eventually_gt_atTop (y^3/m))] with N b t
    have e := Real.log_le_sub_one_of_pos (show 0 < A.G N by linarith [A.base N])
    have r : y^3 ≤ (A.G N)^3 := by
      unfold scaleW at b
      linarith only [b,(div_lt_iff₀ p).mp t,
        mul_le_mul_of_nonneg_left (show Real.log (A.G N) ≤ A.G N by linarith) (sq_nonneg (A.G N))]
    by_contra! z
    exact r.not_gt (pow_lt_pow_left₀ z (by linarith [A.base N]) (by decide))
  refine ⟨l,Metric.tendsto_nhds.mpr (fun ε he => ?_)⟩
  filter_upwards [l.eventually (eventually_gt_atTop (A.cap/ε))] with N b
  rw [Real.dist_eq,sub_zero,abs_of_pos (A.amp N).1]
  apply lt_of_mul_lt_mul_right _ (by linarith [A.base N] : 0 ≤ A.G N)
  linarith only [(A.amp N).2,(div_lt_iff₀ he).mp b]

def tracking_limit_stmt : Prop :=
  ∀ A : Training, ∀ z : ℝ,
    Tendsto (fun i => A.scoreSignal i/A.curv i) atTop (𝓝 z) →
    Tendsto A.v atTop (𝓝 z)

theorem tracking_limit : tracking_limit_stmt := by
  intro A z h
  let a := fun i => A.step i*A.curv i
  have hp (i : ℕ) : 0 < A.curv i := A.smallPos.trans_le (A.curvature i).1
  have step (i : ℕ) : a i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (A.rate i) (hp i).le,A.relax i⟩
  have ha : Tendsto (prefixSum a) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [A.infinite.eventually (eventually_gt_atTop (y/A.lo))] with N k
    apply ((div_lt_iff₀ A.smallPos).mp k).le.trans
    rw [prefixSum,sum_mul]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (A.curvature i).1 (A.rate i))
  obtain ⟨u,c⟩ := A.convergence
  have g := h.sub_const z
  rw [sub_self] at g
  have y := tracking a (fun i => A.scoreSignal i/A.curv i-z) A.noise
    (fun i => A.v i-z) u step (by
      intro i
      have e : A.step i*A.curv i*(A.scoreSignal i/A.curv i-z) =
          A.step i*A.scoreSignal i-A.step i*A.curv i*z := by
        have l := hp i
        field_simp
      unfold a
      rw [e]
      linarith only [A.fit i]) ha g c
  simpa using y.add_const z

def W_limit_stmt : Prop :=
  ∀ A : Training, ∀ z r : ℝ,
    Tendsto A.v atTop (𝓝 z) → Tendsto A.L atTop (𝓝 r) →
    Tendsto (fun k => scaleW (A.G k)/prefixSum A.step k) atTop (𝓝 (z^2*r/2))

theorem W_limit : W_limit_stmt := by
  intro A z r hz hr
  rw [show z^2*r/2 = (1/2)*(z^2*r) by ring]
  apply normalized_path (fun i => A.step i*A.flip i) (fun i => (A.v i)^2*A.L i)
    (prefixSum A.step) (fun i => scaleW (A.G i)) A.residual (1/2) (z^2*r)
    (by norm_num) (fun i => mul_nonneg (A.rate i) (A.event i)) A.infinite A.flipLaw
    ((hz.pow 2).mul hr) A.negligible
  intro i
  rw [A.growth]
  ring

def mixedEnergy {I : Type} [Fintype I] (p l : I → ℝ) (t : ℝ) :=
  ∑ i, (coeff (p i) (l i) t)^2

def asymptotic_response_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℝ) (p l : I → ℝ), 0 < n →
    (∀ i, 0 < p i) → (∀ i, 0 < l i) →
    ∀ t : ℕ → ℝ, (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun k => scaleHom n (t k)) atTop (𝓝 n) ∧
      (∀ i, Tendsto (fun k => coeff (p i) (l i) (t k)) atTop (𝓝 0)) ∧
      Tendsto (fun k => mixedEnergy p l (t k)) atTop (𝓝 0)

theorem asymptotic_response : asymptotic_response_stmt := by
  intro I _ n p l hn hp hl t ht h
  have c (i : I) : Tendsto (fun k => coeff (p i) (l i) (t k)) atTop (𝓝 0) := by
    have a := (linear_drift n _ _ (hp i) (hl i)).1
    have b := h.mul (a.tendsto.comp h)
    rw [zero_mul] at b
    exact b.congr' (Eventually.of_forall fun k => (exact_slope n _ _ _ hn (ht k)).1.symm)
  refine ⟨?_,c,?_⟩
  · simpa [scaleHom] using (tendsto_const_nhds (x := n)).div
      ((h.const_mul n).const_add 1) (by simp)
  · have g := tendsto_finset_sum univ (fun i _ => (c i).pow 2)
    simpa [mixedEnergy] using g

def mean_limit_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (m n d : ℝ) (p l : I → ℝ), 3 ≤ n → n ≤ m →
    (∀ i, 0 < p i) → (∀ i, 0 < l i) →
    ∀ A : Training,
    (∀ k, A.scoreSignal k = d*scaleHom n (A.t k)*(2*m-n-1)/2) →
    (∀ k, A.curv k = meanCurv m n (scaleHom n (A.t k)) (mixedEnergy p l (A.t k))) →
    Tendsto A.v atTop (𝓝 (targetV m n d))

theorem mean_limit : mean_limit_stmt := by
  intro I _ m n d p l hn hm hp hl A h g
  have r : 0 < n := by linarith
  have b : 0 < 2*m-n+1 := by linarith
  obtain ⟨a,_,v⟩ := asymptotic_response I n p l r hp hl A.t
    (fun k => (A.amp k).1) (parameter_escape A).2
  apply tracking_limit
  have e := (((a.const_mul d).mul_const (2*m-n-1)).div_const 2).div
    ((((a.pow 2).const_mul (2*m-n+1)).add v).div_const 2) (by positivity)
  rw [show d*n*(2*m-n-1)/2 / (((2*m-n+1)*n^2+0)/2) = targetV m n d by
    unfold targetV
    field_simp
    ring] at e
  exact e.congr' (Eventually.of_forall fun k => by dsimp only; rw [h,g]; rfl)

def potentials (A : Training) (R Q : ℕ → ℝ) (n : ℝ) : Prop :=
  (∀ i, 0 < R i) ∧ (∀ i, 0 < Q i) ∧ Tendsto R atTop atTop ∧
  Tendsto (fun i => 2*n*R i*A.t i*A.G i) atTop (𝓝 1) ∧
  Tendsto (fun i => Real.log (A.G i)/R i) atTop (𝓝 1) ∧
  Tendsto (fun i => Q i/A.G i) atTop (𝓝 1)

def potential_slope_stmt : Prop :=
  ∀ (A : Training) (R Q : ℕ → ℝ) (n : ℝ), 0 < n → potentials A R Q n →
    Tendsto (fun i => (2*Q i*Real.log (Q i)+Q i)*A.t i) atTop (𝓝 (1/n))

theorem potential_slope : potential_slope_stmt := by
  intro A R Q n hn h
  obtain ⟨hr,hq,r,t,g,b⟩ := h
  have p (i : ℕ) : 0 < A.G i := by linarith [A.base i]
  have d : Tendsto (fun i => Real.log (Q i)/R i) atTop (𝓝 1) := by
    have z := ((b.log one_ne_zero).div_atTop r).add g
    rw [zero_add] at z
    refine z.congr' (Eventually.of_forall fun i => ?_)
    rw [Real.log_div (hq i).ne' (p i).ne',← add_div,sub_add_cancel]
  have v := (tendsto_const_nhds (x := (1:ℝ))).div_atTop r
  have k := (((t.mul b).mul (d.add (v.div_const 2))).div_const n)
  rw [zero_div,add_zero,one_mul,one_mul] at k
  refine k.congr' (Eventually.of_forall fun i => ?_)
  have l := p i
  have a := hr i
  field_simp

def coefficient_limit_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℝ) (p l : I → ℝ), 0 < n →
    (∀ i, 0 < p i) → (∀ i, 0 < l i) → (∃ i, p i ≠ l i) →
    ∀ (A : Training) (R Q : ℕ → ℝ), potentials A R Q n →
    (∀ i, A.L i = (2*Q i*Real.log (Q i)+Q i)*A.t i*mixedTotal n p l (A.t i)) →
    0 < mixedC p l ∧ Tendsto A.L atTop (𝓝 (mixedC p l/n^2))

theorem coefficient_limit : coefficient_limit_stmt := by
  intro I _ n p l hn hp hl ne A R Q u h
  obtain ⟨pos,f,_⟩ := strict_drift I n p l hn hp hl ne
  have k := (potential_slope A R Q n hn u).mul (f.comp (parameter_escape A).2)
  rw [show 1/n*(mixedC p l/n) = mixedC p l/n^2 by ring] at k
  exact ⟨pos,k.congr' (Eventually.of_forall fun i => (h i).symm)⟩

/-- From the task equations, centered sums and local asymptotic estimates
to the limiting value, exact score scale and every full prompt output. -/
def trained_head_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (m n d : ℝ) (p l : I → ℝ),
    3 ≤ n → n ≤ m → 0 < d → (∀ i, 0 < p i) → (∀ i, 0 < l i) → (∃ i, p i ≠ l i) →
    ∀ (A : Training) (R Q : ℕ → ℝ), potentials A R Q n →
    (∀ i, A.L i = (2*Q i*Real.log (Q i)+Q i)*A.t i*mixedTotal n p l (A.t i)) →
    (∀ k, A.scoreSignal k = d*scaleHom n (A.t k)*(2*m-n-1)/2) →
    (∀ k, A.curv k = meanCurv m n (scaleHom n (A.t k)) (mixedEnergy p l (A.t k))) →
    let v := targetV m n d
    let T := prefixSum A.step
    Tendsto A.v atTop (𝓝 v) ∧
    Tendsto (fun k => scaleW (A.G k)/T k) atTop (𝓝 (mixedC p l*v^2/(2*n^2))) ∧
    Tendsto (fun k => (A.t k)^2*T k*Real.log (T k)) atTop (𝓝 (1/(mixedC p l*v^2))) ∧
    Tendsto (fun k => A.v k*coeff n 0 (A.t k)) atTop (𝓝 (d*shrink (2*m-n+1))) ∧
    (∀ i, Tendsto (fun k => A.v k*coeff (p i) (l i) (A.t k)) atTop (𝓝 0))

theorem trained_head : trained_head_stmt := by
  intro I _ m n d p l hn hm hd hp hl ne A R Q u h f g v T
  have pn : 0 < n := by linarith
  have ph : 2 < 2*m-n+1 := by linarith
  have pv : 0 < v := by
    have a : 0 < 1-2/(2*m-n+1) := sub_pos.mpr
      ((div_lt_iff₀ (by linarith : 0 < 2*m-n+1)).mpr (by linarith))
    unfold v targetV
    positivity
  obtain ⟨pos,t⟩ := coefficient_limit I n p l pn hp hl ne A R Q u h
  have fit := mean_limit I m n d p l hn hm hp hl A f g
  have w := W_limit A v (mixedC p l/n^2) fit t
  rw [show v^2*(mixedC p l/n^2)/2 = mixedC p l*v^2/(2*n^2) by ring] at w
  obtain ⟨a,b,_⟩ := asymptotic_response I n p l pn hp hl A.t
    (fun k => (A.amp k).1) (parameter_escape A).2
  obtain ⟨r,_,_,y,z,_⟩ := u
  refine ⟨fit,w,sharpening A.G T R A.t n _ v pn pos pv.ne' (parameter_escape A).1
      A.infinite r y z w,?_,?_⟩
  · have q := fit.mul a
    rw [show targetV m n d*n = d*shrink (2*m-n+1) by
      unfold targetV shrink
      field_simp] at q
    exact q.congr' (Eventually.of_forall fun k => by
      dsimp only
      rw [homogeneous_response n (A.t k) pn.le (A.amp k).1])
  · intro i
    simpa using fit.mul (b i)

/- Direct comparison along one common path. Coordinate zero is the
newest reward. k=0 denotes the initial task used to fill the buffer. -/
structure Replay where
  n : ℕ
  m : ℕ
  width : 3 ≤ n
  duration : n ≤ m
  bit : ℕ → Bool

abbrev Frame (P : Replay) := Fin P.n → Bool
def steady (P : Replay) (k : ℕ) : Frame P := fun _ => P.bit k
def window (P : Replay) (k h : ℕ) : Frame P :=
  fun j => if j.val < h then P.bit (k+1) else P.bit k
def buffer (P : Replay) (t : ℕ) : Frame P := window P (t/P.m) (t%P.m)
def newest (P : Replay) : Fin P.n := ⟨0,by have := P.width; omega⟩
def gates (P : Replay) := binaryBank (id : Frame P → Frame P) Function.injective_id (newest P)
def online (P : Replay) := liveRun (gates P) (buffer P)
def lead (P : Replay) := P.m-P.n
def stream (P : Replay) (t : ℕ) := buffer P (t-lead P)
def extended (P : Replay) : Course (Frame P) where
  r := 4
  rate := fun i => small (P.n+i)
  visit := stream P
  flip := flipped (gates P) (stream P)
  initScale := le_rfl
  decreasing := fun _ _ h => rate_mono (Nat.add_le_add_left h P.n)
  allowed := fun _ => rate_allowed _
  energy := by
    intro t
    apply le_trans _ (schedule t).1
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum fun j _ => pow_le_pow_left₀ (rate_allowed _).1.le
      (rate_mono (Nat.le_add_left j P.n)) 2
  labels := (liveRun (gates P) (stream P)).labels

lemma spent_rate (P : Replay) (N : ℕ) :
    (∑ i ∈ range N, (extended P).rate i) ≤ span N :=
  (sum_le_sum fun i _ => rate_mono (Nat.le_add_left i P.n)).trans (schedule N).2.1

lemma shifted_root (m N : ℕ) : root (m+N) ≤ ((m:ℝ)+1)*root N := by
  have p := root_pos N
  by_contra! h
  have e := pow_lt_pow_left₀ h (by positivity) (show 4 ≠ 0 by decide)
  rw [mul_pow,(schedule (m+N)).2.2,(schedule N).2.2,Nat.cast_add] at e
  have a : (m:ℝ)+N+1 ≤ ((m:ℝ)+1)*(N+1) := by nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  have b := pow_le_pow_left₀ (by positivity) a 3
  rw [mul_pow] at b
  have d : ((m:ℝ)+1)^3 ≤ ((m:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by simp) (by norm_num)
  exact e.not_ge (b.trans (mul_le_mul_of_nonneg_right d (by positivity)))
def swap (P : Replay) (k : ℕ) : ℝ := if P.bit k = P.bit (k+1) then 0 else 1
def changes (P : Replay) (K : ℕ) := prefixSum (swap P) K

lemma durationPos (P : Replay) : 0 < P.m := by have := P.width; have := P.duration; omega

lemma index_in_task (P : Replay) (k h : ℕ) (hh : h < P.m) :
    (P.m*k+h)/P.m = k ∧ (P.m*k+h)%P.m = h := by
  have e := durationPos P
  rw [Nat.mul_add_div e,Nat.div_eq_of_lt hh,Nat.add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hh]
  exact ⟨rfl,rfl⟩

lemma endFrame (P : Replay) (k h : ℕ) (hn : P.n ≤ h) :
    window P k h = steady P (k+1) := by
  funext j
  exact if_pos (j.isLt.trans_le hn)

lemma startFrame (P : Replay) (k : ℕ) : window P k 0 = steady P k := by
  funext j
  exact if_neg (by omega)

lemma atIndex (P : Replay) (k h : ℕ) (hh : h ≤ P.m) :
    buffer P (P.m*k+h) = window P k h := by
  rcases hh.eq_or_lt with e|e
  · subst h
    rw [endFrame P k _ P.duration,← Nat.mul_succ]
    have a := index_in_task P (k+1) 0 (durationPos P)
    rw [Nat.add_zero] at a
    rw [buffer,a.1,a.2,startFrame]
  obtain ⟨a,b⟩ := index_in_task P k h e
  rw [buffer,a,b]

def fifo_stmt : Prop :=
  ∀ (P : Replay) (k h : ℕ), h < P.m →
    buffer P (P.m*k+h+1) (newest P) = P.bit (k+1) ∧
    ∀ i j : Fin P.n, j.val = i.val+1 →
    buffer P (P.m*k+h+1) j = buffer P (P.m*k+h) i

theorem fifo : fifo_stmt := by
  intro P k h hh
  rw [Nat.add_assoc,atIndex _ _ _ hh,atIndex _ _ _ hh.le]
  refine ⟨if_pos (by simp [newest]),?_⟩
  intro i j e
  simp [window,e]

def departure_stmt : Prop :=
  ∀ (P : Replay) (k h : ℕ), h < P.m →
    (online P).visit (P.m*k+h) = window P k h ∧
    (online P).flip (P.m*k+h) = if h=0 then swap P k else 0

theorem departure : departure_stmt := by
  intro P k h hh
  refine ⟨atIndex _ _ _ hh.le,?_⟩
  change (1-signedBit (buffer P (P.m*k+h) (newest P))*
    signedBit (buffer P (P.m*k+h+1) (newest P)))/2 = _
  rw [(fifo P k h hh).1,atIndex P k h hh.le]
  by_cases e : h = 0
  · subst h
    rw [startFrame,if_pos rfl]
    unfold steady swap
    cases P.bit k <;> cases P.bit (k+1) <;> norm_num [signedBit]
  have u : window P k h (newest P) = P.bit (k+1) := if_pos (Nat.pos_of_ne_zero e)
  rw [u,if_neg e,← sq,bit_unit]
  norm_num

def blocksSum_stmt : Prop :=
  ∀ f : ℕ → ℝ, ∀ m K : ℕ, (∑ j ∈ range (m*K), f j) =
    ∑ k ∈ range K, ∑ h ∈ range m, f (m*k+h)

theorem blocksSum : blocksSum_stmt := by
  intro f m K
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ K]

def mistake_count_stmt : Prop :=
  ∀ (P : Replay) (K : ℕ), mistaken (online P) (P.m*K) = changes P K

theorem mistake_count : mistake_count_stmt := by
  intro P K
  rw [mistaken,blocksSum]
  refine sum_congr rfl ?_
  intro k _
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (durationPos P)),(departure P k 0 (durationPos P)).2,
    if_pos rfl]
  intro h b e
  rw [(departure P k h (mem_range.mp b)).2,if_neg e]

def clean (P : Replay) : Finset (Frame P) := univ.filter (fun x => ∀ i, x i = x (newest P))

lemma homogeneous (P : Replay) (k : ℕ) : steady P k ∈ clean P := by
  exact mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩

lemma paid_phase (P : Replay) (k h : ℕ) (hh : h < P.m) :
    paid (online P) (clean P) (fun _ => 1) (P.m*k+h) =
    1 - (if 1 ≤ h ∧ h < P.n then swap P k else 0) := by
  unfold paid
  rw [(departure P k h hh).1]
  by_cases z : h=0
  · subst h
    rw [startFrame,if_pos (homogeneous P k),if_neg (by omega),sub_zero]
  rcases le_or_gt P.n h with g|g
  · rw [endFrame _ _ _ g,if_pos (homogeneous P _),if_neg (by omega),sub_zero]
  rw [if_pos (show 1 ≤ h ∧ h < P.n by omega),swap]
  by_cases e : P.bit k = P.bit (k+1)
  · have a : window P k h = steady P k := by
      funext i
      simp [window,steady,e]
    rw [a,if_pos (homogeneous P k),if_pos e,sub_zero]
  have ne : window P k h ∉ clean P := by
    intro y
    have u := (mem_filter.mp y).2 ⟨h,g⟩
    simp [window,newest,show 0 < h by omega] at u
    exact e u
  rw [if_neg ne,if_neg e,sub_self]

lemma splitPhases (P : Replay) (f : ℕ → ℝ) :
    (∑ h ∈ range P.m, f h) =
      f 0 + (∑ r ∈ range (P.n-1), f (r+1)) + ∑ r ∈ range (P.m-P.n), f (P.n+r) := by
  have a := sum_range_add f P.n (P.m-P.n)
  rw [Nat.add_sub_of_le P.duration] at a
  have b := sum_range_succ' f (P.n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ P.n by have := P.width; omega)] at b
  rw [a,b,add_comm _ (f 0)]

def pure_count_stmt : Prop :=
  ∀ (P : Replay) (K : ℕ),
    freq (online P) (clean P) (P.m*K) = (P.m:ℝ)*K-(P.n-1:ℕ)*changes P K

theorem pure_count : pure_count_stmt := by
  intro P K
  rw [freq,blocksSum]
  have e (k : ℕ) : (∑ h ∈ range P.m,
      paid (online P) (clean P) (fun _ => 1) (P.m*k+h)) =
      (P.m:ℝ)-(P.n-1:ℕ)*swap P k := by
    have p : (∑ h ∈ range P.m, if 1 ≤ h ∧ h < P.n then swap P k else 0) =
        (P.n-1:ℕ)*swap P k := by
      rw [splitPhases P]
      have r : (∑ i ∈ range (P.n-1), if 1 ≤ i+1 ∧ i+1 < P.n then swap P k else 0)
          = ∑ _i ∈ range (P.n-1), swap P k := by
        exact sum_congr rfl (fun i hi => if_pos (by have := mem_range.mp hi; omega))
      rw [r]
      simp
    have y := sum_congr (show range P.m = range P.m from rfl)
      (fun i hi => paid_phase P k i (mem_range.mp hi))
    rw [sum_sub_distrib,p] at y
    simpa using y
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum]
  simp [changes,prefixSum,mul_comm]

def cleanSpan (P : Replay) := P.m-P.n+1
def price (P : Replay) : ℝ := 1/(cleanSpan P:ℝ)

lemma price_pos (P : Replay) : 0 < price P := by unfold price cleanSpan; positivity

lemma price_eq (P : Replay) : ((P.m-P.n:ℕ):ℝ)*price P = 1-price P := by
  have h : (0:ℝ) < (P.m-P.n:ℕ)+1 := by positivity
  unfold price cleanSpan
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  ring

def fund (P : Replay) (k h : ℕ) (x : Frame P) : ℝ :=
  if h=0 then (if x=steady P k then ((P.m-P.n:ℕ):ℝ)*price P else 0)
  else (if x=steady P (k+1) then ((h-P.n:ℕ):ℝ)*price P else 0)

def funds (P : Replay) (t : ℕ) := fund P (t/P.m) (t%P.m)

lemma fundsIndex (P : Replay) (k h : ℕ) (hh : h ≤ P.m) :
    funds P (P.m*k+h) = fund P k h := by
  rcases hh.eq_or_lt with g|g
  · subst h
    rw [← Nat.mul_succ]
    have a := index_in_task P (k+1) 0 (durationPos P)
    rw [Nat.add_zero] at a
    rw [funds,a.1,a.2]
    funext x
    simp [fund,(durationPos P).ne']
  obtain ⟨a,b⟩ := index_in_task P k h g
  rw [funds,a,b]

lemma fund_range (P : Replay) (k h : ℕ) (hh : h ≤ P.m) (x : Frame P) :
    fund P k h x ∈ Set.Icc (0:ℝ) 1 := by
  have d := price_pos P
  have a : ((h-P.n:ℕ):ℝ)*price P ≤ ((P.m-P.n:ℕ):ℝ)*price P :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hh P.n) d.le
  have b := price_eq P
  unfold fund
  split_ifs <;> constructor <;> (first | positivity | linarith)

lemma fund_still (P : Replay) (k h : ℕ) (x : Frame P) (ne : x ≠ window P k h) :
    fund P k (h+1) x = fund P k h x := by
  have d := P.width
  by_cases z : h=0
  · subst h
    rw [startFrame] at ne
    simp [fund,ne,show 1-P.n = 0 by omega]
  rcases le_or_gt P.n h with g|g
  · rw [endFrame _ _ _ g] at ne
    simp [fund,ne,z]
  simp [fund,z,show h+1-P.n = 0 by omega,show h-P.n = 0 by omega]

lemma uncharged (P : Replay) (t : ℕ) (ne : (online P).visit t ∉ clean P) :
    (online P).flip t = 0 := by
  let k := t/P.m
  let h := t%P.m
  have u : P.m*k+h = t := Nat.div_add_mod t P.m
  have e : h < P.m := Nat.mod_lt t (durationPos P)
  rw [← u,(departure P k h e).1] at ne
  rw [← u,(departure P k h e).2]
  apply if_neg
  intro a
  rw [a,startFrame] at ne
  exact ne (homogeneous P k)

lemma fund_pay (P : Replay) (k h : ℕ) (hh : h < P.m) :
    (online P).flip (P.m*k+h)-price P*paid (online P) (clean P) (fun _ => 1) (P.m*k+h) ≤
      fund P k h (window P k h)-fund P k (h+1) (window P k h) := by
  rw [(departure P k h hh).2,paid,(departure P k h hh).1]
  have d := P.width
  have a := price_pos P
  by_cases z : h=0
  · subst h
    have u : swap P k ≤ 1 := by unfold swap; split <;> norm_num
    simp only [startFrame,if_pos (homogeneous P k),fund,if_true,
      Nat.succ_ne_zero,if_false,show 0+1-P.n = 0 by omega,Nat.cast_zero,zero_mul,
      ite_self,price_eq,sub_zero,mul_one]
    linarith
  rw [if_neg z]
  rcases lt_or_ge h P.n with g|g
  · have u : fund P k (h+1) (window P k h) = 0 := by
      simp [fund,show h+1-P.n = 0 by omega]
    rw [u,sub_zero]
    apply le_trans _ (fund_range P k h hh.le _).1
    split <;> linarith
  rw [endFrame _ _ _ g,if_pos (homogeneous P _)]
  have e : ((h+1-P.n:ℕ):ℝ) = (h-P.n:ℕ)+1 := by
    rw [show h+1-P.n = (h-P.n)+1 by omega,Nat.cast_add,Nat.cast_one]
  simp [fund,z,e]
  linarith

def trained_credit_stmt : Prop :=
  ∀ P : Replay, credit (online P) (clean P) (price P) (funds P)

theorem trained_credit : trained_credit_stmt := by
  intro P
  refine ⟨fun t x => fund_range P _ _ (Nat.mod_lt t (durationPos P)).le x,?_,?_⟩
  · intro t x ne
    let k := t/P.m
    let h := t%P.m
    have u : P.m*k+h = t := Nat.div_add_mod t P.m
    have e : h < P.m := Nat.mod_lt t (durationPos P)
    rw [← u,(departure P k h e).1] at ne
    rw [← u,Nat.add_assoc,fundsIndex _ _ _ e,fundsIndex _ _ _ e.le]
    exact fund_still P k h x ne
  intro t
  let k := t/P.m
  let h := t%P.m
  have u : P.m*k+h = t := Nat.div_add_mod t P.m
  have e : h < P.m := Nat.mod_lt t (durationPos P)
  rw [← u,Nat.add_assoc,fundsIndex _ _ _ e,fundsIndex _ _ _ e.le,(departure P k h e).1]
  exact fund_pay P k h e

/- Train on the initial task too. Its first n padded steps are silent.
The remaining m-n steps on the full homogeneous prompt are real updates
before the scored horizon, with the original global schedule. -/
lemma streamed (P : Replay) (t : ℕ) :
    (extended P).visit (lead P+t) = (online P).visit t ∧
    (extended P).flip (lead P+t) = (online P).flip t := by
  have v (i : ℕ) : stream P (lead P+i) = buffer P i := by simp [stream]
  refine ⟨v t,?_⟩
  change flipped (gates P) (stream P) (lead P+t) = flipped (gates P) (buffer P) t
  rw [flipped,flipped,Nat.add_assoc,v,v]

lemma initial_buffer (P : Replay) : buffer P 0 = steady P 0 := by
  simpa [startFrame] using atIndex P 0 0 (Nat.zero_le P.m)

lemma trained_before (P : Replay) (j : ℕ) (h : j < lead P) :
    (extended P).visit j = steady P 0 ∧ (extended P).flip j = 0 := by
  have v (i : ℕ) (hi : i ≤ lead P) : stream P i = steady P 0 := by
    rw [stream,Nat.sub_eq_zero_of_le hi,initial_buffer]
  refine ⟨v j h.le,?_⟩
  change flipped (gates P) (stream P) j = 0
  rw [flipped,v _ h.le,v _ h,← sq,(gates P).signed]
  norm_num

lemma extended_clean (P : Replay) (t : ℕ) (ne : (extended P).visit t ∉ clean P) :
    (extended P).flip t = 0 := by
  rcases lt_or_ge t (lead P) with e|e
  · exact (trained_before P t e).2
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [(streamed P s).1] at ne
  exact (streamed P s).2.trans (uncharged P s ne)

lemma extended_count (P : Replay) (K : ℕ) :
    mistaken (extended P) (lead P+P.m*K) = changes P K ∧
    freq (extended P) (clean P) (lead P+P.m*K) =
      (lead P:ℝ)+freq (online P) (clean P) (P.m*K) := by
  constructor
  · rw [mistaken,sum_range_add,sum_eq_zero (fun i hi => (trained_before P i (mem_range.mp hi)).2),
      zero_add,← mistake_count,mistaken]
    exact sum_congr rfl fun i _ => (streamed P i).2
  unfold freq
  rw [sum_range_add]
  congr 1
  · have q : (∑ i ∈ range (lead P), paid (extended P) (clean P) (fun _ => 1) i) =
        ∑ _i ∈ range (lead P), (1:ℝ) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [paid,(trained_before P i (mem_range.mp hi)).1,if_pos (homogeneous P 0)]
    simpa using q
  exact sum_congr rfl fun i _ => by rw [paid,paid,(streamed P i).1]

lemma extended_credit (P : Replay) :
    ∃ v, credit (extended P) (clean P) (price P) v := by
  obtain ⟨b,c,d⟩ := trained_credit P
  let v t := funds P (t-lead P)
  have a (j : ℕ) : v (lead P+j) = funds P j := by simp [v]
  have f (j : ℕ) (hj : j < lead P) : v (j+1) = v j := by
    unfold v
    rw [Nat.sub_eq_zero_of_le hj,Nat.sub_eq_zero_of_le hj.le]
  refine ⟨v,fun _ _ => b _ _,?_,?_⟩
  · intro t x ne
    rcases lt_or_ge t (lead P) with u|u
    · rw [f t u]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [(streamed P s).1] at ne
    rw [Nat.add_assoc,a,a]
    exact c s x ne
  intro t
  rcases lt_or_ge t (lead P) with u|u
  · rw [f t u,sub_self,(trained_before P t u).2,paid,
      (trained_before P t u).1,if_pos (homogeneous P 0)]
    linarith [price_pos P]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [Nat.add_assoc,a,a,(streamed P s).2,paid,(streamed P s).1]
  exact d s

def pureTotal (P : Replay) (K : ℕ) := (P.m:ℝ)*K-(P.n-1:ℕ)*changes P K
lemma covered (P : Replay) (K : ℕ) (hk : 0 < K) : 0 < pureTotal P K := by
  change 0 < (P.m:ℝ)*K-(P.n-1:ℕ)*changes P K
  rw [← pure_count]
  apply sum_pos'
  · intro i _
    unfold paid
    split <;> norm_num
  refine ⟨0,mem_range.mpr (Nat.mul_pos (durationPos P) hk),?_⟩
  have a : (online P).visit 0 = steady P 0 := by
    simpa [startFrame] using (departure P 0 0 (durationPos P)).1
  rw [paid,a,if_pos (homogeneous P 0)]
  norm_num

def sizeTerm (P : Replay) : ℝ := (128*Fintype.card (Frame P)+4)*((P.m:ℝ)+1)
def timeLoss (P : Replay) (N : ℕ) := postLoss (extended P) (gates P) N
def reluLoss (P : Replay) (K : ℕ) :=
  timeLoss P (lead P+P.m*K)-timeLoss P (lead P)
def debit (P : Replay) (N : ℕ) :=
  price P*(sizeTerm P*root N) + Fintype.card (Frame P) +
    8*((P.m:ℝ)+1)*span N + sizeTerm P*root N+1
def warmCost (P : Replay) := (2:ℝ)*(lead P:ℝ)+1

lemma extended_time (P : Replay) (N : ℕ) :
    (∑ i ∈ range (lead P+N), (extended P).rate i) ≤ ((P.m:ℝ)+1)*span N := by
  apply (spent_rate P _).trans
  have d : ((lead P+N:ℕ):ℝ)+1 ≤ ((P.m:ℝ)+1)^2*((N:ℝ)+1) := by
    have a : (lead P:ℝ) ≤ P.m := by exact_mod_cast (Nat.sub_le P.m P.n)
    rw [Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) P.m,Nat.cast_nonneg (α := ℝ) N,
      mul_nonneg (sq_nonneg (P.m:ℝ)) (Nat.cast_nonneg (α := ℝ) N)]
  have r := Real.sqrt_le_sqrt d
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at r
  exact r

lemma maximal_bill (P : Replay) (S : Finset (Frame P)) (N : ℕ) :
    allowance (extended P) S (lead P+N) ≤ sizeTerm P*root N := by
  have s := span_pos N
  have d : span N ≤ root N := by
    have u : 1 ≤ span N := by nlinarith [span_eq N,Nat.cast_nonneg (α := ℝ) N]
    nlinarith [span_eq N,root_eq N,root_pos N,mul_le_mul_of_nonneg_left u
      (show 0 ≤ (N:ℝ)+1 by positivity)]
  have b : (S.card:ℝ)*root (P.m+N) ≤
      (Fintype.card (Frame P):ℝ)*(((P.m:ℝ)+1)*root N) :=
    mul_le_mul (by exact_mod_cast S.card_le_univ) (shifted_root _ _)
      (root_pos _).le (by positivity)
  have h : (extended P).rate (lead P+N) = 1/(16*root (P.m+N)) := by
    change small (P.n+(lead P+N)) = _
    rw [← Nat.add_assoc,lead,Nat.add_sub_of_le P.duration]
    rfl
  unfold allowance sizeTerm
  rw [show (extended P).r = 4 from rfl,h,div_div_eq_mul_div,div_one]
  linarith only [mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ) ≤ P.m+1),b,extended_time P N]

lemma loss_shift (P : Replay) (N : ℕ) :
    timeLoss P (lead P+N)/4 - timeLoss P (lead P)/4 =
      overfit (extended P) (lead P+N)+(atVisit (extended P) (lead P+N))^2-
        (∑ j ∈ range (lead P), (atVisit (extended P) (j+1))^2)-(atVisit (extended P) 0)^2 := by
  let C := extended P
  have s := (sum_range_succ' (fun i => (atVisit C i)^2) (lead P)).symm.trans
    (sum_range_succ (fun i => (atVisit C i)^2) (lead P))
  have u : (∑ j ∈ range (lead P), (atVisit C (j+1))^2)+(atVisit C 0)^2 =
      overfit C (lead P)+(atVisit C (lead P))^2 := s
  unfold timeLoss
  rw [aligned_score,aligned_score]
  unfold C at u
  linarith only [u]

lemma rational_margin (m h u : ℝ) (hu : 0 ≤ u) (hh : 0 < h)
    (a : 0 ≤ m) (b : m ≤ h) : m^2/h-u ≤ m^2/(u+h) := by
  have p : 0 < u+h := by positivity
  have r : m^2 ≤ h*(u+h) := by nlinarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left r hu]

def fifo_training_stmt : Prop :=
  ∀ (P : Replay) (K : ℕ), 0 < K →
    (changes P K)^2/pureTotal P K - 2*(sizeTerm P*root (P.m*K))-warmCost P ≤ reluLoss P K/4 ∧
    reluLoss P K/4 ≤ price P * changes P K + debit P (P.m*K)

theorem fifo_training : fifo_training_stmt := by
  intro P K hk
  let N := P.m*K
  let C := extended P
  let S := clean P
  let T := lead P+N
  obtain ⟨b,c⟩ := extended_count P K
  change mistaken C T = changes P K at b
  rw [pure_count] at c
  change freq C S T = (lead P:ℝ)+pureTotal P K at c
  have y := covered P K hk
  have a : 0 < freq C S T := by rw [c]; positivity
  have l := selected_lower (Frame P) C S (extended_clean P) T a
  have u := selected_upper (Frame P) C S (price P) (extended_clean P) (price_pos P).le
    (extended_credit P) T
  rw [b,c] at l
  rw [b] at u
  have f (t : ℕ) : (atVisit C t)^2 ≤ 1 := by
    have z := (invariant (Frame P) C t (C.visit t)).2.2.2.2
    unfold atVisit
    nlinarith [z.1,z.2]
  have p : 2*C.r*(∑ j ∈ range T, C.rate j) ≤ 8*((P.m:ℝ)+1)*span N := by
    change 2*(4:ℝ)*(∑ j ∈ range (lead P+N), (extended P).rate j) ≤ _
    linarith [extended_time P N]
  have e : reluLoss P K/4 = overfit C T+(atVisit C T)^2-
      (∑ j ∈ range (lead P), (atVisit C (j+1))^2)-(atVisit C 0)^2 := by
    rw [reluLoss,sub_div]
    exact loss_shift P N
  have v : allowance C S T ≤ sizeTerm P*root N := maximal_bill P S N
  have w : allowance C univ T ≤ sizeTerm P*root N := maximal_bill P univ N
  rw [e]
  constructor
  · have q : changes P K ≤ pureTotal P K := by
      rw [show pureTotal P K = freq (online P) S N from (pure_count P K).symm,
        ← mistake_count]
      apply sum_le_sum
      intro i _
      unfold paid
      split
      · exact ((online P).labels i).2
      next r => exact (uncharged P i r).le
    have hp : 0 ≤ changes P K := by rw [← b]; exact sum_nonneg fun i _ => (C.labels i).1
    have r := rational_margin (changes P K) (pureTotal P K) (lead P) (by positivity) y hp q
    have t := sum_le_sum (s := range (lead P)) (fun j _ => f (j+1))
    rw [sum_const,card_range,nsmul_eq_mul,mul_one] at t
    change _ - 2*(sizeTerm P*root N)-warmCost P ≤ _
    unfold warmCost
    linarith only [l,v,f 0,sq_nonneg (atVisit C T),t,r]
  change _ ≤ price P*changes P K+debit P N
  unfold debit
  have h : 0 ≤ ∑ j ∈ range (lead P), (atVisit C (j+1))^2 := by positivity
  linarith only [u,p,w,mul_le_mul_of_nonneg_left v (price_pos P).le,f T,sq_nonneg (atVisit C 0),h]

/- Arbitrary matrix paths, depth and head dimension. No relationship
between the path and the realized task sequence is assumed. -/
def tokens (P : Replay) (x : Frame P) : Tokens (Option (Fin P.n)) Width
  | none => line 0
  | some j => line (signedBit (x j))

def predict {J : Type} [Fintype J] (P : Replay) (row : Bool)
    (H : List (Head Width J)) (x : Frame P) :=
  stack row H (tokens P x) none 2

lemma lineNeg (v : ℝ) : line (-v) = -line v := by
  funext j
  simp [line]
  split <;> simp

lemma token_reverse (P : Replay) (k h : ℕ) (ne : P.bit k ≠ P.bit (k+1)) :
    tokens P (window P k h) ∘ (Equiv.optionCongr Fin.revPerm) =
      -tokens P (window P k (P.n-h)) := by
  have a : signedBit (P.bit k) = -signedBit (P.bit (k+1)) := by
    cases p : P.bit k <;> cases q : P.bit (k+1) <;> norm_num [signedBit] <;>
      simp [p,q] at ne
  have b : signedBit (P.bit (k+1)) = -signedBit (P.bit k) := by linarith
  funext j
  cases j with
  | none =>
    change line 0 = -line 0
    simpa using lineNeg 0
  | some i =>
    change line (signedBit (window P k h i.rev)) = -line (signedBit (window P k (P.n-h) i))
    have v : i.rev.val = P.n-(i.val+1) := rfl
    by_cases u : i.val < P.n-h
    · rw [window,window,if_pos u,if_neg (by omega : ¬ i.rev.val < h),a,lineNeg]
    rw [window,window,if_neg u,if_pos (by omega : i.rev.val < h),b,lineNeg]

def reversed_answer_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (P : Replay) (row : Bool) (H : List (Head Width J))
    (k h : ℕ), P.bit k ≠ P.bit (k+1) →
    predict P row H (window P k h) = -predict P row H (window P k (P.n-h))

theorem reversed_answer : reversed_answer_stmt := by
  intro J _ P row H k h ne
  let I := Option (Fin P.n)
  let e : Equiv.Perm I := Equiv.optionCongr Fin.revPerm
  have a := (symmetries I Width J row H (tokens P (window P k h)) e).1
  rw [show tokens P (window P k h) ∘ e = -tokens P (window P k (P.n-h))
        from token_reverse P k h ne,(symmetries I Width J row H _ e).2] at a
  exact congrFun (congrFun a.symm none) 2

def movementPair_stmt : Prop :=
  ∀ s q p b : ℝ, s^2 = 1 → |p+q| ≤ b →
    2-2*b ≤ (p-s)^2+(q-s)^2

theorem movementPair : movementPair_stmt := by
  intro s q p b hs h
  have a : |s| = 1 := by
    nlinarith [abs_nonneg s,sq_abs s]
  have e := le_abs_self (s*(p+q))
  rw [abs_mul,a,one_mul] at e
  nlinarith [sq_nonneg p,sq_nonneg q]

def attentionPath {J : Type} [Fintype J] (P : Replay) (row : Bool)
    (H : ℕ → List (Head Width J)) (t : ℕ) := predict P row (H t)

def stepLoss (P : Replay) (g : ℕ → Frame P → ℝ) (t : ℕ) :=
  (g t (buffer P (t+1))-signedBit (buffer P (t+1) (newest P)))^2

def evaluation (P : Replay) (K : ℕ) (g : ℕ → Frame P → ℝ) :=
  ∑ t ∈ range (P.m*K), stepLoss P g t

def localCost (P : Replay) (k : ℕ) (a : ℕ → ℝ) := ∑ j ∈ range P.m, a (P.m*k+j)

lemma local_span (P : Replay) (g : ℕ → Frame P → ℝ) (a : ℕ → ℝ) (k : ℕ)
    (ha : ∀ i, 0 ≤ a i)
    (move : ∀ j < P.m-1, ∀ x, |g (P.m*k+j) x - g (P.m*k+j+1) x| ≤ a (P.m*k+j))
    (x : Frame P) (i j : ℕ) (hi : i < P.m) (hj : j < P.m) :
    |g (P.m*k+i) x-g (P.m*k+j) x| ≤ localCost P k a := by
  have one (r s : ℕ) (hrs : r ≤ s) (hs : s < P.m) :
      |g (P.m*k+r) x-g (P.m*k+s) x| ≤ localCost P k a := by
    have b := step_span (T := P.m-1) (g := fun v => g (P.m*k+v)) (a := fun v => a (P.m*k+v))
      (fun t ht y => by dsimp only; rw [← Nat.add_assoc]; exact move t ht y) x r s hrs (by omega)
    apply b.trans
    apply le_trans (sub_le_self _ (sum_nonneg fun _ _ => ha _))
    exact sum_le_sum_of_subset_of_nonneg (range_mono hs.le) (fun _ _ _ => ha _)
  rcases le_total i j with e|e
  · exact one i j e hj
  rw [abs_sub_comm]
  exact one j i e hi

def local_obstruction_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (P : Replay) (row : Bool) (H : ℕ → List (Head Width J))
    (k : ℕ) (a : ℕ → ℝ), (∀ i, 0 ≤ a i) →
    let g := attentionPath P row H
    (∀ j < P.m-1, ∀ x, |g (P.m*k+j) x - g (P.m*k+j+1) x| ≤ a (P.m*k+j)) →
    (P.n-1:ℕ)*(swap P k - localCost P k a) ≤
      ∑ j ∈ range P.m, stepLoss P g (P.m*k+j)

theorem local_obstruction : local_obstruction_stmt := by
  intro J _ P row H k a ha g move
  let f j := stepLoss P g (P.m*k+j)
  have fpos j : 0 ≤ f j := sq_nonneg _
  have n := P.width
  have m := P.duration
  by_cases e : P.bit k = P.bit (k+1)
  · rw [swap,if_pos e]
    apply le_trans _ (sum_nonneg fun i _ => fpos i)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (sum_nonneg fun _ _ => ha _))
  rw [swap,if_neg e]
  have step (j : ℕ) (hj : j < P.m) :
      f j = (g (P.m*k+j) (window P k (j+1))-signedBit (P.bit (k+1)))^2 := by
    unfold f stepLoss
    rw [(fifo P k j hj).1,Nat.add_assoc (P.m*k),atIndex _ _ _ hj]
  have pair (j : ℕ) (hj : j < P.n-1) :
      2-2*localCost P k a ≤ f j+f (P.n-2-j) := by
    let i := P.n-2-j
    have hi : i < P.m := by unfold i; omega
    have b : i+1 = P.n-(j+1) := by unfold i; omega
    change _ ≤ f j+f i
    have u : j < P.m := by omega
    rw [step j u,step i hi,b]
    apply movementPair _ _ _ _ (bit_unit _)
    have p : g (P.m*k+j) (window P k (j+1)) =
        -g (P.m*k+j) (window P k (P.n-(j+1))) :=
      reversed_answer J P row _ k (j+1) e
    rw [p,neg_add_eq_sub]
    exact local_span P g a k ha move _ i j hi u
  have w := sum_le_sum (s := range (P.n-1)) (fun j hj => pair j (mem_range.mp hj))
  have flip : (∑ j ∈ range (P.n-1), f (P.n-2-j)) = ∑ j ∈ range (P.n-1), f j := by
    have d := sum_flip (n := P.n-2) f
    rwa [show P.n-2+1 = P.n-1 by omega] at d
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,flip] at w
  have r : (∑ j ∈ range (P.n-1), f j) ≤ ∑ j ∈ range P.m, f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => fpos j)
  change _ ≤ ∑ j ∈ range P.m, f j
  linarith only [w,r]

def fifo_attention_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (P : Replay) (row : Bool) (H : ℕ → List (Head Width J))
    (K : ℕ) (B : ℝ),
    let g := attentionPath P row H
    room (P.m*K-1) g B → (P.n-1:ℕ)*(changes P K-B) ≤ evaluation P K g

theorem fifo_attention : fifo_attention_stmt := by
  intro J _ P row H K B g h
  obtain ⟨a,ha,move,cap⟩ := h
  let b (t : ℕ) := if t < P.m*K-1 then a t else 0
  have hb (t : ℕ) : 0 ≤ b t := by unfold b; split; exact ha t; exact le_rfl
  have block (k : ℕ) (hk : k < K) : (P.n-1:ℕ)*(swap P k-localCost P k b) ≤
      ∑ j ∈ range P.m, stepLoss P g (P.m*k+j) := by
    refine local_obstruction J P row H k b hb ?_
    intro j hj x
    have t := Nat.mul_le_mul_left P.m hk
    rw [Nat.mul_succ] at t
    have e : P.m*k+j < P.m*K-1 := by omega
    rw [show b (P.m*k+j) = a (P.m*k+j) from if_pos e]
    exact move _ e x
  have q := sum_le_sum (s := range K) (fun k hk => block k (mem_range.mp hk))
  rw [← mul_sum,sum_sub_distrib] at q
  have v : (∑ k ∈ range K, localCost P k b) ≤ B := by
    unfold localCost
    rw [← blocksSum b P.m K]
    apply le_trans _ cap
    have eq : (∑ i ∈ range (P.m*K-1), b i) = ∑ i ∈ range (P.m*K-1), a i :=
      sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
    rw [← eq]
    apply le_of_eq
    symm
    exact sum_subset (range_mono (by omega)) fun i _ hi => if_neg (mt mem_range.mpr hi)
  rw [evaluation,blocksSum]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left v _) (by positivity)).trans q

def direct_gap_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (P : Replay) (row : Bool) (H : ℕ → List (Head Width J))
    (K : ℕ) (B : ℝ), 0 < K →
    let g := attentionPath P row H
    room (P.m*K-1) g B →
    (((P.n-1:ℕ):ℝ)-4*price P)*changes P K - (P.n-1:ℕ)*B - 4*debit P (P.m*K) ≤
      evaluation P K g - reluLoss P K

theorem direct_gap : direct_gap_stmt := by
  intro J _ P row H K B hk g h
  have p : (P.n-1:ℕ)*(changes P K-B) ≤ evaluation P K g :=
    fifo_attention J P row H K B h
  linarith only [p,(fifo_training P K hk).2]

def vanishing_bill_stmt : Prop :=
  ∀ P : Replay, Tendsto (fun j : ℕ => span j/(j:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun j : ℕ => root j/(j:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun j : ℕ => debit P j/(j:ℝ)) atTop (𝓝 0)

theorem vanishing_bill : vanishing_bill_stmt := by
  intro P
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have v := (tendsto_const_nhds (x := (1:ℝ))).div_atTop h
  have l : Tendsto (fun j : ℕ => ((j:ℝ)+1)/(j:ℝ)) atTop (𝓝 1) := by
    have a := v.const_add 1
    rw [add_zero] at a
    refine a.congr' ?_
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with j hj
    rw [add_div,div_self hj.ne']
  have s : Tendsto (fun j : ℕ => span j/(j:ℝ)) atTop (𝓝 0) := by
    have a := (l.mul v).sqrt
    rw [mul_zero,Real.sqrt_zero] at a
    refine a.congr' (Eventually.of_forall fun j => ?_)
    rw [div_mul_div_comm,mul_one,← sq,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    rfl
  have r : Tendsto (fun j : ℕ => root j/(j:ℝ)) atTop (𝓝 0) := by
    have a := (l.mul s).sqrt
    rw [mul_zero,Real.sqrt_zero] at a
    refine a.congr' (Eventually.of_forall fun j => ?_)
    have k := span_pos j
    rw [div_mul_div_comm,← sq,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    rfl
  refine ⟨s,r,?_⟩
  have b := r.const_mul (sizeTerm P)
  have c := (tendsto_const_nhds (x := (Fintype.card (Frame P):ℝ))).div_atTop h
  have g := ((((b.const_mul (price P)).add c).add (s.const_mul (8*((P.m:ℝ)+1)))).add b).add v
  simp only [mul_zero,add_zero] at g
  refine g.congr' (Eventually.of_forall fun j => ?_)
  unfold debit
  ring

def elapsed (P : Replay) (K : ℕ) : ℝ := (P.m*K:ℕ)
lemma elapsedLimit (P : Replay) : Tendsto (fun K => P.m*K) atTop atTop := by
  apply tendsto_atTop.mpr
  intro y
  filter_upwards [eventually_ge_atTop y] with k hk
  exact hk.trans (Nat.le_mul_of_pos_left _ (durationPos P))

def gap_coef_stmt : Prop :=
  ∀ P : Replay, 0 < ((P.n-1:ℕ):ℝ) - 4*price P ↔ 4 < (P.n-1)*cleanSpan P

theorem gap_coef : gap_coef_stmt := by
  intro P
  have h : 0 < (cleanSpan P:ℝ) := by unfold cleanSpan; positivity
  rw [sub_pos,price,← mul_div_assoc,mul_one,div_lt_iff₀ h]
  norm_cast

/-- A fixed margin between all sufficiently long horizons. The two
horizons can be chosen independently, as needed for limsup vs liminf. -/
def strict_separation_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (P : Replay) (row : Bool) (H : ℕ → List (Head Width J))
    (B : ℕ → ℝ) (ρ : ℝ), 4 < (P.n-1)*cleanSpan P → 0 < ρ →
    Tendsto (fun K => changes P K / elapsed P K) atTop (𝓝 ρ) →
    Tendsto (fun K => B K / elapsed P K) atTop (𝓝 0) →
    let g := attentionPath P row H
    (∀ K, room (P.m*K-1) g (B K)) →
    4*price P*ρ < ((P.n-1:ℕ):ℝ)*ρ ∧
    ∀ lo hi : ℝ, 4*price P*ρ < lo → lo < hi → hi < ((P.n-1:ℕ):ℝ)*ρ →
      ∃ k : ℕ, ∀ j l : ℕ, k ≤ j → k ≤ l →
        reluLoss P j/elapsed P j < lo ∧ lo < hi ∧ hi < evaluation P l g/elapsed P l

theorem strict_separation : strict_separation_stmt := by
  intro J _ P row H B ρ windowGap pos frequency movement g fits
  have gap : 4*price P*ρ < ((P.n-1:ℕ):ℝ)*ρ :=
    mul_lt_mul_of_pos_right (sub_pos.mp ((gap_coef P).mpr windowGap)) pos
  refine ⟨gap,?_⟩
  intro lo hi a b c
  have r : Tendsto (fun K => debit P (P.m*K) / elapsed P K) atTop (𝓝 0) :=
    (vanishing_bill P).2.2.comp (elapsedLimit P)
  have u := (frequency.const_mul (4*price P)).add (r.const_mul 4)
  rw [mul_zero,add_zero] at u
  have d := (frequency.sub movement).const_mul ((P.n-1:ℕ):ℝ)
  rw [sub_zero] at d
  obtain ⟨k,h⟩ := eventually_atTop.mp
    (((u.eventually (gt_mem_nhds a)).and (d.eventually (lt_mem_nhds c))).and
      (eventually_gt_atTop 0))
  refine ⟨k,?_⟩
  intro j l hj hl
  have p (i : ℕ) (v : k ≤ i) : 0 < elapsed P i := by
    unfold elapsed
    exact_mod_cast Nat.mul_pos (durationPos P) (h i v).2
  refine ⟨?_,b,?_⟩
  · have z := (h j hj).1.1
    have e := (fifo_training P j (h j hj).2).2
    rw [div_lt_iff₀ (p j hj)]
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_lt_iff₀ (p j hj)] at z
    linarith only [e,z]
  · have z := (h l hl).1.2
    have e : (P.n-1:ℕ)*(changes P l-B l) ≤ evaluation P l g :=
      fifo_attention J P row H l (B l) (fits l)
    rw [← sub_div,← mul_div_assoc,lt_div_iff₀ (p l hl)] at z
    exact (lt_div_iff₀ (p l hl)).mpr (z.trans_le e)

/- The stationary benchmark is a *single fixed list* of learned layer
shapes, with no movement, that realizes the best zero-budget mixed loss
simultaneously for every possible task stream of the given width. -/
lemma recorded (P : Replay) (x : Frame P) (j : Fin P.n) :
    seqOf (tokens P x) (some j) = signedBit (x j) := by
  simp [seqOf,tokens,tracked,line,show (0:Width) ≠ 2 by decide]

lemma recorded_blank (P : Replay) (x : Frame P) : seqOf (tokens P x) none = 0 := by
  norm_num [seqOf,tokens,tracked,line]

lemma recorded_signs (P : Replay) (x : Frame P) : signData (seqOf (tokens P x)) none := by
  refine ⟨recorded_blank P x,?_⟩
  intro i hi
  cases i with
  | none => exact False.elim (hi rfl)
  | some j =>
    rw [recorded]
    cases x j <;> simp [signedBit]

def unanimity (p l : ℝ) : ℝ := (if l=0 then 1 else 0)-(if p=0 then 1 else 0)

lemma missing_bit (P : Replay) (x : Frame P) (b : Bool) :
    countSign (seqOf (tokens P x)) (signedBit b) = 0 ↔ ∀ i, x i ≠ b := by
  rw [countSign,Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff]
  constructor
  · intro h i e
    exact h (mem_univ (some i)) (by rw [recorded,e])
  intro h i _
  cases i with
  | none =>
    rw [recorded_blank]
    cases b <;> norm_num [signedBit]
  | some j =>
    rw [recorded]
    intro e
    apply h j
    generalize x j = c at e ⊢
    cases c <;> cases b <;> first | rfl | norm_num [signedBit] at e

def unanimity_head_stmt : Prop :=
  ∀ P : Replay, ∃ H : List (Head Width One), H.length = (P.n+1)/2 ∧ ∀ x : Frame P,
    predict P true H x = if x ∈ clean P then signedBit (x (newest P)) else 0

theorem unanimity_head : unanimity_head_stmt := by
  intro P
  have n := P.width
  obtain ⟨H,h,fit⟩ := all_odd_rules P.n (by omega) unanimity
    (fun p l => by unfold unanimity; ring)
  refine ⟨H,h,?_⟩
  intro x
  have f := missing_bit P x false
  have t := missing_bit P x true
  norm_num [signedBit] at f t
  rw [predict,fit _ (by simp) _ _ (recorded_signs P x) (by simp [tokens,line]),unanimity]
  by_cases a : x ∈ clean P
  · rw [if_pos a]
    have u := (mem_filter.mp a).2
    cases b : x (newest P)
    · have hf : ¬ (∀ j, x j = true) := by intro y; have a' := y (newest P); simp [b] at a'
      have ht : ∀ j, x j = false := fun j => (u j).trans b
      rw [if_neg (mt f.mp hf),if_pos (t.mpr ht)]
      norm_num [signedBit]
    · have ht : ¬ (∀ j, x j = false) := by intro y; have a' := y (newest P); simp [b] at a'
      have hf : ∀ j, x j = true := fun j => (u j).trans b
      rw [if_pos (f.mpr hf),if_neg (mt t.mp ht)]
      norm_num [signedBit]
  have no (b : Bool) (v : ∀ i, x i = b) : False :=
    a (mem_filter.mpr ⟨mem_univ _,fun j => (v j).trans (v _).symm⟩)
  rw [if_neg a,if_neg (mt f.mp (no true)),if_neg (mt t.mp (no false)),sub_self]

def stationary_optimum_stmt : Prop :=
  ∀ P : Replay, ∃ H : List (Head Width One), H.length = (P.n+1)/2 ∧ ∀ K,
    let g := attentionPath P true (fun _ => H)
    room (P.m*K-1) g 0 ∧ evaluation P K g = (P.n-1:ℕ)*changes P K ∧
    ∀ (J : Type) [Fintype J] (row : Bool) (W : ℕ → List (Head Width J)),
      room (P.m*K-1) (attentionPath P row W) 0 →
      evaluation P K g ≤ evaluation P K (attentionPath P row W)

theorem stationary_optimum : stationary_optimum_stmt := by
  intro P
  obtain ⟨H,len,fit⟩ := unanimity_head P
  refine ⟨H,len,?_⟩
  intro K g
  let f := paid (online P) (clean P) (fun _ => 1)
  have pure (k : ℕ) : f (P.m*k) = 1 := by
    have a : (online P).visit (P.m*k) = steady P k := by
      simpa [startFrame] using (departure P k 0 (durationPos P)).1
    unfold f paid
    rw [a,if_pos (homogeneous P k)]
  have initial : f 0 = 1 := by simpa using pure 0
  have e (j : ℕ) : stepLoss P g j = 1-f (j+1) := by
    simp only [stepLoss,g,attentionPath,fit,f,paid,online,liveRun]
    by_cases m : buffer P (j+1) ∈ clean P <;> simp [m,bit_unit]
  have b := (sum_range_succ' f (P.m*K)).symm.trans (sum_range_succ f (P.m*K))
  rw [initial,pure] at b
  have v : evaluation P K g = (P.n-1:ℕ)*changes P K := by
    unfold evaluation
    simp_rw [e]
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_mul]
    have u : (∑ j ∈ range (P.m*K), f j) = (P.m:ℝ)*K-(P.n-1:ℕ)*changes P K :=
      pure_count P K
    linarith only [u,b]
  refine ⟨⟨fun _ => 0,fun _ => le_rfl,fun _ _ _ => by simp [g,attentionPath],by simp⟩,v,?_⟩
  intro J _ row W cost
  rw [v]
  simpa using fifo_attention J P row W K 0 cost

lemma changes_all (P : Replay) (a : ∀ k, P.bit k ≠ P.bit (k+1)) (K : ℕ) :
    changes P K = (K:ℝ) := by
  have v (i : ℕ) : swap P i = 1 := if_neg (a i)
  simp [changes,prefixSum,v]

lemma all_homogeneous_mass (P : Replay) (a : ∀ k, P.bit k ≠ P.bit (k+1)) (K : ℕ) :
    pureTotal P K = (cleanSpan P:ℝ)*K := by
  rw [pureTotal,changes_all P a,cleanSpan,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub P.duration,Nat.cast_sub (show 1 ≤ P.n by have := P.width; omega),Nat.cast_one]
  ring

def all_switches_stmt : Prop :=
  ∀ P : Replay, (∀ k, P.bit k ≠ P.bit (k+1)) →
    Tendsto (fun k => reluLoss P k / elapsed P k) atTop (𝓝 (4*price P/P.m)) ∧
    ∃ H : List (Head Width One), H.length = (P.n+1)/2 ∧
      Tendsto (fun k => evaluation P k (attentionPath P true (fun _ => H)) / elapsed P k)
        atTop (𝓝 (((P.n-1:ℕ):ℝ)/P.m))

theorem all_switches : all_switches_stmt := by
  intro P h
  obtain ⟨H,len,y⟩ := stationary_optimum P
  have p : 0 < (P.m:ℝ) := by exact_mod_cast durationPos P
  have a : 0 < (cleanSpan P:ℝ) := by unfold cleanSpan; positivity
  have z : Tendsto (fun k : ℕ => (k:ℝ)/elapsed P k) atTop (𝓝 (1/(P.m:ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k e
    have g : 0 < (k:ℝ) := by exact_mod_cast e
    rw [elapsed,Nat.cast_mul]
    field_simp
  refine ⟨?_,H,len,?_⟩
  · have u := (vanishing_bill P).2.1.comp (elapsedLimit P)
    have b := (vanishing_bill P).2.2.comp (elapsedLimit P)
    have v : Tendsto (fun k => warmCost P/elapsed P k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (elapsedLimit P))
    have l := (((z.const_mul (price P)).sub (u.const_mul (2*sizeTerm P))).sub v).const_mul 4
    have r := ((z.const_mul (price P)).add b).const_mul 4
    simp only [mul_zero,sub_zero,add_zero] at l r
    rw [show 4*price P/(P.m:ℝ) = 4*(price P*(1/(P.m:ℝ))) by ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l r ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k e
      have g : 0 < (k:ℝ) := by exact_mod_cast e
      have d := (fifo_training P k e).1
      rw [changes_all P h,all_homogeneous_mass P h,
        show (k:ℝ)^2/((cleanSpan P:ℝ)*k) = price P*k by unfold price; field_simp] at d
      have v' : 0 < elapsed P k := by rw [elapsed,Nat.cast_mul]; positivity
      change 4*(price P*((k:ℝ)/elapsed P k)-2*sizeTerm P*(root (P.m*k)/elapsed P k)-
        warmCost P/elapsed P k) ≤ _
      rw [← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div,← mul_div_assoc,
        div_le_div_iff_of_pos_right v']
      linarith only [d]
    · filter_upwards [eventually_gt_atTop 0] with k e
      have d := (fifo_training P k e).2
      rw [changes_all P h] at d
      have v' : 0 < elapsed P k := by rw [elapsed,Nat.cast_mul]; positivity
      change _ ≤ 4*(price P*((k:ℝ)/elapsed P k)+debit P (P.m*k)/elapsed P k)
      rw [← mul_div_assoc,← add_div,← mul_div_assoc,div_le_div_iff_of_pos_right v']
      linarith only [d]
  · have l := z.const_mul ((P.n-1:ℕ):ℝ)
    rw [show ((P.n-1:ℕ):ℝ)/(P.m:ℝ) = ((P.n-1:ℕ):ℝ)*(1/(P.m:ℝ)) by ring]
    refine l.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [(y k).2.1,changes_all P h,mul_div_assoc]

/- Coordinate realization of the normalized detector dynamics. The
scalar r below is the Euclidean length of the bias-augmented input,
distinct from the dimensionless scale field Course.r, which is four. -/
structure Units (P : Replay) where
  d : ℝ
  r : ℝ
  B : ℝ
  pos : 0 < d
  norm : 0 < r
  scale : 0 < B
  length : r^2 = 1+(P.n:ℝ)
  initial : B^2 = 4*r*d

def calibrated (P : Replay) (d : ℝ) (hd : 0 < d) : Units P where
  d := d
  r := Real.sqrt (1+(P.n:ℝ))
  B := Real.sqrt (4*Real.sqrt (1+(P.n:ℝ))*d)
  pos := hd
  norm := by positivity
  scale := by positivity
  length := Real.sq_sqrt (by positivity)
  initial := Real.sq_sqrt (by positivity)

abbrev VectorIn (P : Replay) := Fin P.n → ℝ

@[ext] structure Dense (P : Replay) where
  weight : Frame P → VectorIn P
  bias : Frame P → ℝ
  readout : Frame P → ℝ

def bitInput {P : Replay} (x : Frame P) : VectorIn P := fun j => signedBit (x j)

def densePre {P : Replay} (M : Dense P) (x : Frame P) (z : VectorIn P) :=
  M.bias x + ∑ j, M.weight x j*z j

def denseOut {P : Replay} (M : Dense P) (z : VectorIn P) :=
  ∑ x, M.readout x * relu (densePre M x z)

def gradientStep {P : Replay} (M : Dense P) (z : VectorIn P) (y η : ℝ) : Dense P :=
  let q := η*(y-denseOut M z)
  let a x := q*M.readout x*gate (densePre M x z)
  ⟨fun x j => M.weight x j+a x*z j,fun x => M.bias x+a x,
    fun x => M.readout x+q*relu (densePre M x z)⟩

def reweight (P : Replay) (t : ℕ) (x : Frame P) := (train (extended P) t x).x-1

def parameters (P : Replay) (U : Units P) (t : ℕ) : Dense P where
  weight := fun x j => U.B*(2+reweight P t x/U.r^2)*signedBit (x j)
  bias := fun x => U.B*(1-2*(P.n:ℝ)+reweight P t x/U.r^2)
  readout := fun x => U.B/U.r*(gates P).sign x*(train (extended P) t x).y

def hidden (P : Replay) := pre (extended P) (gates P).gram (gates P).start
def forecast (P : Replay) := output (extended P) (gates P).gram (gates P).start (gates P).sign

def dense_hidden_stmt : Prop :=
  ∀ (P : Replay) (U : Units P) (t : ℕ) (x y : Frame P),
    densePre (parameters P U t) x (bitInput y) = U.B * hidden P t x y

theorem dense_hidden : dense_hidden_stmt := by
  intro P U t x y
  let S := ∑ j, signedBit (x j)*signedBit (y j)
  have a : (gates P).start x y = 2*S-(2*(P.n:ℝ)-1) := by
    simp [gates,binaryBank,align,S]
  have b : (gates P).gram x y = (1+S)/U.r^2 := by
    simp [gates,binaryBank,align,S,U.length]
  simp only [densePre,parameters,bitInput,hidden,pre,a,b,mul_assoc,← mul_sum]
  simp only [reweight,S]
  ring

lemma scaleGate (x b : ℝ) (h : 0 < b) :
    gate (b*x) = gate x ∧ relu (b*x) = b * relu x := by
  constructor
  · simp [gate,mul_pos_iff_of_pos_left h]
  unfold relu
  rcases le_total 0 x with p|p
  · rw [max_eq_left p,max_eq_left (mul_nonneg h.le p)]
  rw [max_eq_right p,max_eq_right (mul_nonpos_of_nonneg_of_nonpos h.le p),mul_zero]

def dense_output_stmt : Prop :=
  ∀ (P : Replay) (U : Units P) (t : ℕ) (y : Frame P),
    denseOut (parameters P U t) (bitInput y) = U.d*forecast P t y

theorem dense_output : dense_output_stmt := by
  intro P U t y
  unfold denseOut forecast output
  rw [mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [dense_hidden,(scaleGate _ _ U.scale).2]
  change U.B/U.r*(gates P).sign x*(train (extended P) t x).y*(U.B*relu (hidden P t x y)) =
    U.d*(4*((train (extended P) t x).y*(gates P).sign x*relu (hidden P t x y)))
  have p := U.norm
  field_simp
  rw [U.initial]
  ring

def seenError (P : Replay) (t : ℕ) := (gates P).sign (stream P (t+1))-forecast P t (stream P t)
def rawRate (P : Replay) (U : Units P) (j : ℕ) := small j/(U.r*U.d)
def deltaH (P : Replay) (U : Units P) (t : ℕ) (x : Frame P) :=
  rawRate P U (P.n+t)*(U.d*seenError P t)*
    (parameters P U t).readout x * gate (densePre (parameters P U t) x (bitInput (stream P t)))

lemma onlineDynamics (P : Replay) (t : ℕ) (x : Frame P) :
    reweight P (t+1) x - reweight P t x =
      small (P.n+t)*seenError P t*(gates P).sign x*
        gate (hidden P t x (stream P t))*(train (extended P) t x).y ∧
    (train (extended P) (t+1) x).y = (train (extended P) t x).y+
      small (P.n+t)*seenError P t*(gates P).sign x*relu (hidden P t x (stream P t)) := by
  obtain ⟨a,b⟩ := net_dynamics (Frame P) (extended P) (gates P) t x x
  have e : (gates P).sign ((extended P).visit t)*(1-2*(extended P).flip t)-
      forecast P t ((extended P).visit t) = seenError P t := by
    exact congrArg (· - forecast P t (stream P t))
      (live_target _ (gates P) (stream P) t).1
  unfold forecast at e
  rw [e,(gates P).unit,mul_one] at a
  rw [e] at b
  refine ⟨?_,b⟩
  have u (j : ℕ) : pre (extended P) (gates P).gram (gates P).start j x x =
      1+reweight P j x := by rw [pre,(gates P).unit,(gates P).diag,mul_one,reweight]
  rw [u (t+1),u t] at a
  exact sub_eq_iff_eq_add.mpr (by
    rw [add_comm _ (reweight P t x)]
    exact add_left_cancel (a.trans (add_assoc _ _ _)))

lemma affineChange (P : Replay) (U : Units P) (t : ℕ) (x : Frame P) :
    U.B*(reweight P (t+1) x - reweight P t x)/U.r^2 = deltaH P U t x ∧
    (x ≠ stream P t → deltaH P U t x = 0) := by
  unfold deltaH
  rw [dense_hidden,(scaleGate _ _ U.scale).1]
  constructor
  · rw [(onlineDynamics P t x).1]
    have p := U.norm
    have d := U.pos
    simp only [rawRate,parameters]
    field_simp
  intro ne
  have e : gate (hidden P t x (stream P t)) = 0 :=
    (actual_gates _ (extended P) _ _ (gates P).diag (gates P).off (gates P).unit
      (gates P).cross t x (stream P t)).1.trans (if_neg ne)
  rw [e,mul_zero]

def raw_sgd_stmt : Prop :=
  ∀ (P : Replay) (U : Units P) (t : ℕ),
  parameters P U (t+1) =
    gradientStep (parameters P U t) (bitInput (stream P t))
      (U.d*(gates P).sign (stream P (t+1))) (rawRate P U (P.n+t))

theorem raw_sgd : raw_sgd_stmt := by
  intro P U t
  have q : U.d*(gates P).sign (stream P (t+1))-
      denseOut (parameters P U t) (bitInput (stream P t)) = U.d*seenError P t := by
    rw [dense_output,seenError,mul_sub]
  unfold gradientStep
  rw [q]
  apply Dense.ext
  · funext x j
    change (parameters P U (t+1)).weight x j = (parameters P U t).weight x j+
      deltaH P U t x*signedBit (stream P t j)
    have v : deltaH P U t x*signedBit (stream P t j) = deltaH P U t x*signedBit (x j) := by
      by_cases e : x = stream P t
      · rw [e]
      rw [(affineChange P U t x).2 e,zero_mul,zero_mul]
    rw [v,← (affineChange P U t x).1]
    simp only [parameters]
    ring
  · funext x
    change (parameters P U (t+1)).bias x = (parameters P U t).bias x+deltaH P U t x
    rw [← (affineChange P U t x).1]
    simp only [parameters]
    ring
  funext x
  dsimp only
  rw [dense_hidden,(scaleGate _ _ U.scale).2]
  simp only [parameters,rawRate,(onlineDynamics P t x).2]
  have p := U.norm
  have d := U.pos
  have s := (gates P).signed x
  field_simp
  ring_nf
  rw [s]
  ring

def paddedIn (P : Replay) (t : ℕ) : VectorIn P :=
  fun j => if j.val < t then signedBit (P.bit 0) else 0

def padding_margin_stmt : Prop :=
  ∀ (P : Replay) (U : Units P) (t : ℕ), t < P.n → ∀ x : Frame P,
    densePre (parameters P U 0) x (paddedIn P t) ≤ -U.B

theorem padding_margin : padding_margin_stmt := by
  intro P U t ht x
  have p := U.scale
  let i : Fin P.n := ⟨t,ht⟩
  let f (j : Fin P.n) := (parameters P U 0).weight x j * paddedIn P t j
  have h (j : Fin P.n) : f j ≤ 2*U.B := by
    simp only [f,parameters,reweight,train,originPair,sub_self,zero_div,add_zero,paddedIn]
    split
    · cases x j <;> cases P.bit 0 <;> norm_num [signedBit] <;> linarith
    rw [mul_zero]
    positivity
  have e : f i = 0 := by simp [f,paddedIn,i]
  have s := sum_le_sum (s := univ.erase i) (fun j _ => h j)
  rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub (show 1 ≤ P.n by have := P.width; omega),Nat.cast_one] at s
  have q := sum_erase_add _ f (mem_univ i)
  rw [e,add_zero] at q
  change (parameters P U 0).bias x + (∑ j, f j) ≤ _
  simp only [parameters,reweight,train,originPair,sub_self,zero_div,add_zero]
  linarith only [q,s]

def warm_start_stmt : Prop :=
  ∀ (P : Replay) (U : Units P) (t : ℕ), t < P.n → ∀ y η : ℝ,
    gradientStep (parameters P U 0) (paddedIn P t) y η = parameters P U 0

theorem warm_start : warm_start_stmt := by
  intro P U t ht y η
  have f (x : Frame P) : relu (densePre (parameters P U 0) x (paddedIn P t)) = 0 :=
    max_eq_right (by linarith [padding_margin P U t ht x,U.scale])
  have g x : (parameters P U 0).readout x = 0 := by simp [parameters,train,originPair]
  apply Dense.ext <;> funext x <;> simp [gradientStep,g,f]

def rawInput (P : Replay) (t : ℕ) : VectorIn P :=
  if t < P.n then paddedIn P t else bitInput (stream P (t-P.n))

def rawLabel (P : Replay) (t : ℕ) :=
  if t < P.n then signedBit (P.bit 0) else (gates P).sign (stream P (t-P.n+1))

def rawTrain (P : Replay) (U : Units P) : ℕ → Dense P
  | 0 => parameters P U 0
  | t+1 => gradientStep (rawTrain P U t) (rawInput P t) (U.d*rawLabel P t) (rawRate P U t)

def unbroken_sgd_stmt : Prop :=
  ∀ (P : Replay) (U : Units P) (j : ℕ), rawTrain P U j = parameters P U (j-P.n)

theorem unbroken_sgd : unbroken_sgd_stmt := by
  intro P U j
  induction j with
  | zero => simp [rawTrain]
  | succ j ih =>
    rw [rawTrain,ih]
    rcases lt_or_ge j P.n with e|e
    · rw [rawInput,if_pos e,Nat.sub_eq_zero_of_le e.le,Nat.sub_eq_zero_of_le e,
        warm_start P U j e]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [rawInput,rawLabel,if_neg (not_lt.mpr e),if_neg (not_lt.mpr e),Nat.add_sub_cancel_left,
      Nat.add_assoc,Nat.add_sub_cancel_left]
    exact (raw_sgd P U t).symm

def raw_sequence_stmt : Prop :=
  ∀ P : Replay,
    (∀ t, t < P.m → rawInput P t = paddedIn P t ∧ rawLabel P t = signedBit (P.bit 0)) ∧
    (∀ k h : ℕ, h < P.m →
      rawInput P (P.m+(P.m*k+h)) = bitInput (window P k h) ∧
      rawLabel P (P.m+(P.m*k+h)) = signedBit (P.bit (k+1)))

theorem raw_sequence : raw_sequence_stmt := by
  intro P
  constructor
  · intro t ht
    by_cases e : t < P.n
    · simp [rawInput,rawLabel,e]
    have u : t-P.n < lead P := by unfold lead; omega
    have a (i : ℕ) (hi : i ≤ lead P) : stream P i = steady P 0 := by
      rw [stream,Nat.sub_eq_zero_of_le hi,initial_buffer]
    rw [rawInput,rawLabel,if_neg e,if_neg e,a _ u.le,a _ u]
    refine ⟨?_,rfl⟩
    funext j
    exact (if_pos (j.isLt.trans_le (Nat.le_of_not_gt e))).symm
  intro k h hh
  have m := P.duration
  have e : ¬ P.m+(P.m*k+h) < P.n := by omega
  have a : P.m+(P.m*k+h)-P.n = lead P+(P.m*k+h) := by unfold lead; omega
  have b (j : ℕ) : stream P (lead P+j) = buffer P j := by simp [stream]
  rw [rawInput,rawLabel,if_neg e,if_neg e,a,Nat.add_assoc (lead P),b,b,atIndex P k h hh.le]
  exact ⟨rfl,congrArg signedBit (fifo P k h hh).1⟩

def tested (P : Replay) (U : Units P) (K : ℕ) :=
  ∑ t ∈ range (P.m*K),
    (denseOut (rawTrain P U (P.m+t+1)) (rawInput P (P.m+t+1))-U.d*rawLabel P (P.m+t))^2

def measured_error_stmt : Prop :=
  ∀ (P : Replay) (U : Units P) (K : ℕ), tested P U K = U.d^2*reluLoss P K

theorem measured_error : measured_error_stmt := by
  intro P U K
  have m := P.duration
  unfold tested reluLoss timeLoss postLoss
  rw [sum_range_add,add_sub_cancel_left,mul_sum]
  refine sum_congr rfl ?_
  intro t _
  have a : P.m+t-P.n = lead P+t := by unfold lead; omega
  have b : P.m+t+1-P.n = lead P+t+1 := by unfold lead; omega
  rw [unbroken_sgd,rawInput,if_neg (by omega),rawLabel,if_neg (by omega),a,b,dense_output,
    ← mul_sub,mul_pow]
  rfl

def sgd_vs_attention_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (P : Replay) (U : Units P) (row : Bool)
    (H : ℕ → List (Head Width J)) (B : ℕ → ℝ) (ρ : ℝ),
    4 < (P.n-1)*cleanSpan P → 0 < ρ →
    Tendsto (fun K => changes P K / elapsed P K) atTop (𝓝 ρ) →
    Tendsto (fun K => B K / elapsed P K) atTop (𝓝 0) →
    let g := attentionPath P row H
    (∀ K, room (P.m*K-1) g (B K)) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∀ j l : ℕ, k ≤ j → k ≤ l →
      tested P U j/(U.d^2*elapsed P j) + ε < evaluation P l g/elapsed P l

theorem sgd_vs_attention : sgd_vs_attention_stmt := by
  intro J _ P U row H B ρ windowGap pos frequency movement g fits
  obtain ⟨gap,claim⟩ :=
    strict_separation J P row H B ρ windowGap pos frequency movement fits
  obtain ⟨lo,u,h⟩ := exists_between gap
  obtain ⟨hi,b,c⟩ := exists_between h
  obtain ⟨k,v⟩ := claim lo hi u b c
  refine ⟨hi-lo,sub_pos.mpr b,k,?_⟩
  intro j l hj hl
  obtain ⟨p,_,q⟩ := v j l hj hl
  rw [measured_error,mul_div_mul_left _ _ (pow_ne_zero 2 U.pos.ne')]
  change _ < evaluation P l (attentionPath P row H)/elapsed P l
  linarith only [p,q]

/- The recurrent register is indexed by age. These robustness estimates
permit changing the entire last recurrent row and small leakage on all
other inputs. Saturation, not a stop-gradient intervention, protects
the stored coordinates. -/
def hard (M x : ℝ) := max (-M) (min M x)

lemma hard_range (M x : ℝ) (h : 0 ≤ M) : |hard M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma locks (M x : ℝ) (b : Bool) (h : 0 < M) (hx : M < signedBit b*x) :
    hard M x = M*signedBit b ∧ HasDerivAt (hard M) 0 x := by
  cases b
  · norm_num [signedBit] at hx ⊢
    have v : hard M =ᶠ[𝓝 x] fun _ => -M := by
      filter_upwards [gt_mem_nhds (show x < -M by linarith)] with y p
      rw [hard,min_eq_right (by linarith : y ≤ M),max_eq_left p.le]
    exact ⟨v.eq_of_nhds, (hasDerivAt_const x (-M)).congr_of_eventuallyEq v⟩
  · norm_num [signedBit] at hx ⊢
    have v : hard M =ᶠ[𝓝 x] fun _ => M := by
      filter_upwards [lt_mem_nhds hx] with y p
      rw [hard,min_eq_left p.le,max_eq_right (by linarith)]
    exact ⟨v.eq_of_nhds,(hasDerivAt_const x M).congr_of_eventuallyEq v⟩

def interior_derivative_stmt : Prop :=
  ∀ M x : ℝ, |x| < M → hard M x = x ∧ HasDerivAt (hard M) 1 x

theorem interior_derivative : interior_derivative_stmt := by
  intro M x h
  have e : hard M =ᶠ[𝓝 x] fun y => y := by
    filter_upwards [gt_mem_nhds (abs_lt.mp h).2,lt_mem_nhds (abs_lt.mp h).1] with y a b
    rw [hard,min_eq_right a.le,max_eq_right b.le]
  exact ⟨e.eq_of_nhds,(hasDerivAt_id' x).congr_of_eventuallyEq e⟩

structure Register where
  n : ℕ
  M : ℝ
  pos : 0 < M
  inputs : ℕ → Bool
  perturb : ℕ → ℕ → ℝ
  interior : ∀ t j, j < n → |perturb t j| < M

def memory (A : Register) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | t+1, 0 => hard A.M (3*A.M*signedBit (A.inputs t)+A.perturb t 0)
  | t+1, j+1 => hard A.M (2*memory A t j+A.perturb t (j+1))

def rawCell (A : Register) (t : ℕ) : ℕ → ℝ
  | 0 => 3*A.M*signedBit (A.inputs t)+A.perturb t 0
  | j+1 => 2*memory A t j+A.perturb t (j+1)

def register_history_stmt : Prop :=
  ∀ A : Register, ∀ j t, j < A.n → j ≤ t →
    memory A (t+1) j = A.M*signedBit (A.inputs (t-j)) ∧
    HasDerivAt (hard A.M) 0 (rawCell A t j)

theorem register_history : register_history_stmt := by
  intro A j
  have p := A.pos
  induction j with
  | zero =>
    intro t hj _
    have e := abs_lt.mp (A.interior t 0 hj)
    rw [memory,rawCell,Nat.sub_zero]
    apply locks _ _ _ p
    cases A.inputs t <;> norm_num [signedBit] <;> linarith
  | succ j ih =>
    intro t hj ht
    cases t with
    | zero => omega
    | succ t =>
      have a := (ih t (by omega) (by omega)).1
      have e := abs_lt.mp (A.interior (t+1) (j+1) hj)
      rw [memory,rawCell,a,Nat.succ_sub_succ_eq_sub]
      apply locks _ _ _ p
      cases A.inputs (t-j) <;> norm_num [signedBit] <;> linarith

def queryDrive (A : Register) (w : Fin A.n → ℝ) := ∑ j, w j*memory A A.n j
def registerOutput (A : Register) (w : Fin A.n → ℝ) := hard A.M (queryDrive A w)
def stored (A : Register) (j : Fin A.n) := signedBit (A.inputs (A.n-1-j.val))

def terminal_register_stmt : Prop :=
  ∀ (A : Register) (w : Fin A.n → ℝ), |queryDrive A w| < A.M →
    registerOutput A w = ∑ j, A.M*w j*stored A j ∧ ∀ j : Fin A.n,
    memory A A.n j = A.M*stored A j ∧ HasDerivAt (hard A.M) 0 (rawCell A (A.n-1) j)

theorem terminal_register : terminal_register_stmt := by
  intro A w h
  have v (j : Fin A.n) := register_history A j.val (A.n-1) j.isLt (by omega)
  have g (j : Fin A.n) : memory A A.n j = A.M*stored A j := by
    have b := (v j).1
    rw [Nat.sub_add_cancel (show 1 ≤ A.n from Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt))] at b
    exact b
  refine ⟨?_,fun j => ⟨g j,(v j).2⟩⟩
  rw [registerOutput,(interior_derivative _ _ h).1,queryDrive]
  exact sum_congr rfl fun j _ => by rw [g]; ring

def slopeRow (A : Register) (w : Fin A.n → ℝ) (j : Fin A.n) (z : ℝ) :=
  fun i => w i+if i=j then z else 0

def query_partial_stmt : Prop :=
  ∀ (A : Register) (w : Fin A.n → ℝ), |queryDrive A w| < A.M →
    ∀ (y : ℝ) (j : Fin A.n),
      HasDerivAt (fun z => (registerOutput A (slopeRow A w j z)-y)^2/2)
        ((registerOutput A w-y)*A.M*stored A j) 0

theorem query_partial : query_partial_stmt := by
  intro A w h y j
  have b (z : ℝ) : queryDrive A (slopeRow A w j z) =
      queryDrive A w+z*memory A A.n j := by
    simp [queryDrive,slopeRow,add_mul,sum_add_distrib,ite_mul]
  have d := ((hasDerivAt_id' (0:ℝ)).mul_const (memory A A.n j)).const_add (queryDrive A w)
  rw [one_mul] at d
  have v := (interior_derivative A.M _ h).2
  have r : HasDerivAt (hard A.M) 1 (queryDrive A w+0*memory A A.n j) := by simpa using v
  have e := (((r.comp (0:ℝ) d).sub_const y).pow 2).div_const 2
  rw [((terminal_register A w h).2 j).1] at e
  simp only [registerOutput,b,((terminal_register A w h).2 j).1]
  convert e using 1
  simp only [Function.comp_apply,zero_mul,add_zero]
  ring

def projected_step_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (s w : I → ℝ), (∀ i, (s i)^2 = 1) →
    ∀ (M η y r : ℝ), 0 < r → r^2 = Fintype.card I →
    let z := ∑ i, M*w i*s i
    let u := fun i => s i/r
    let β := fun i => M*w i
    (∑ i, (u i)^2) = 1 ∧
    ∀ i, M*(w i-η*((z-y)*M*s i)) =
      β i + η*M^2*r^2*(y/r-(∑ j, β j*u j))*u i

theorem projected_step : projected_step_stmt := by
  intro I _ s w hs M η y r hr h z u β
  have e : (∑ j, β j*u j) = z/r := by
    simp only [β,u,z,← mul_div_assoc,← sum_div]
  constructor
  · simp only [u,div_pow,hs,← sum_div,sum_const,card_univ,nsmul_eq_mul,mul_one,← h]
    exact div_self (by positivity)
  intro i
  rw [e]
  unfold u β
  field_simp
  ring

def cutValue {n : ℕ} (w : Fin n → ℝ) (k : ℕ) :=
  ∑ i, w i * (if i.val < k then (1:ℝ) else -1)

lemma cut_delta {n : ℕ} (w : Fin n → ℝ) (j : Fin n) :
    cutValue w (j.val+1)-cutValue w j.val = 2*w j := by
  rw [cutValue,cutValue,← sum_sub_distrib,sum_eq_single j]
  · rw [if_pos (by omega),if_neg (by omega)]
    ring
  · intro i _ ne
    have e : i.val ≠ j.val := fun h => ne (Fin.ext h)
    simp only [show (i.val < j.val+1) ↔ (i.val < j.val) by omega,sub_self]
  simp

def cut_basis_stmt : Prop :=
  ∀ (n : ℕ) (w v : Fin n → ℝ), (∀ k, 1 ≤ k → k ≤ n → cutValue w k = cutValue v k) → w = v

theorem cut_basis : cut_basis_stmt := by
  intro n w v g
  have h (u : Fin n → ℝ) : cutValue u 0 = -cutValue u n := by
    have e (i : Fin n) : i.val < n := i.isLt
    simp [cutValue,e,sum_neg_distrib]
  funext i
  have a : cutValue w i.val = cutValue v i.val := by
    rcases Nat.eq_zero_or_pos i.val with e|e
    · rw [e,h,h,g n (by omega) le_rfl]
    exact g i.val e i.isLt.le
  have b := g (i.val+1) (by omega) i.isLt
  linarith only [a,b,cut_delta w i,cut_delta v i]

def oldest (P : Replay) : Fin P.n := ⟨P.n-1,by have := P.width; omega⟩
def endpointRule (P : Replay) (d H : ℝ) (j : Fin P.n) :=
  (if j=newest P then d*(1-1/H) else 0) - (if j=oldest P then d/H else 0)

def cut_fit_stmt : Prop :=
  ∀ (P : Replay) (d H : ℝ), cutValue (endpointRule P d H) P.n = d*shrink H ∧
  ∀ k : ℕ, 1 ≤ k → k < P.n → cutValue (endpointRule P d H) k = d

theorem cut_fit : cut_fit_stmt := by
  intro P d H
  have b (k : ℕ) : cutValue (endpointRule P d H) k =
      d*(1-1/H)*(if 0<k then 1 else -1)-d/H*(if P.n-1<k then 1 else -1) := by
    simp only [cutValue,endpointRule,sub_mul,ite_mul,zero_mul,sum_sub_distrib]
    simp [newest,oldest]
  have n := P.width
  constructor
  · rw [b,if_pos (by omega),if_pos (by omega),shrink]
    ring
  intro k hk kn
  rw [b,if_pos (by omega),if_neg (by omega)]
  ring

def covariance (P : Replay) (H : ℝ) (u v : Fin P.n → ℝ) :=
  H*(cutValue u P.n-cutValue v P.n)^2+
  ∑ i ∈ range (P.n-1), (cutValue u (i+1)-cutValue v (i+1))^2

def covariance_pos_stmt : Prop :=
  ∀ (P : Replay) (H : ℝ), 0 < H → ∀ u v : Fin P.n → ℝ, u ≠ v → 0 < covariance P H u v

theorem covariance_pos : covariance_pos_stmt := by
  intro P H h u v ne
  by_contra! e
  apply ne
  apply cut_basis
  intro k hk kn
  have a : 0 ≤ ∑ i ∈ range (P.n-1), (cutValue u (i+1)-cutValue v (i+1))^2 := by positivity
  unfold covariance at e
  rcases kn.eq_or_lt with b|b
  · subst k
    by_contra y
    exact e.not_gt (add_pos_of_pos_of_nonneg
      (mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr y))) a)
  have p := single_le_sum
    (f := fun i => (cutValue u (i+1)-cutValue v (i+1))^2)
    (fun _ _ => sq_nonneg _) (show k-1 ∈ range (P.n-1) from mem_range.mpr (by omega))
  dsimp only at p
  rw [Nat.sub_add_cancel hk] at p
  nlinarith [mul_nonneg h.le (sq_nonneg (cutValue u P.n-cutValue v P.n))]

def taskRisk (P : Replay) (H d : ℝ) (u : Fin P.n → ℝ) :=
  ((H-1)*(cutValue u P.n-d)^2+(cutValue u P.n+d)^2+
    ∑ i ∈ range (P.n-1), (cutValue u (i+1)-d)^2)/2

def register_optimum_stmt : Prop :=
  ∀ (P : Replay) (H d : ℝ), 1 < H →
    let v := endpointRule P d H
    ∀ u : Fin P.n → ℝ, taskRisk P H d u = 2*d^2*(1-1/H)+covariance P H u v/2 ∧
    (u ≠ v → taskRisk P H d v < taskRisk P H d u)

theorem register_optimum : register_optimum_stmt := by
  intro P H d h v u
  have p : 0 < H := by linarith
  have a (w : Fin P.n → ℝ) : taskRisk P H d w =
      2*d^2*(1-1/H)+covariance P H w v/2 := by
    have g : (∑ i ∈ range (P.n-1), (cutValue w (i+1)-cutValue v (i+1))^2) =
        ∑ i ∈ range (P.n-1), (cutValue w (i+1)-d)^2 := by
      apply sum_congr rfl
      intro i hi
      have b := mem_range.mp hi
      rw [show cutValue v (i+1) = d from (cut_fit P d H).2 _ (by omega) (by omega)]
    rw [taskRisk,covariance,g,show cutValue v P.n = d*shrink H from (cut_fit P d H).1]
    unfold shrink
    field_simp
    ring
  refine ⟨a u,fun ne => ?_⟩
  rw [a u,a v,show covariance P H v v = 0 by simp [covariance]]
  linarith [covariance_pos P H p u v ne]

def relaxed_projection_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (w a : I → ℝ), (∑ i, (a i)^2) = 1 →
    ∀ y ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
    let gap := y - ∑ i, w i*a i
    let u := fun i => w i+ρ*gap*a i
    (∑ i, u i*a i) = y-(1-ρ)*gap ∧
    (∑ i, (u i)^2) ≤ (∑ i, (w i)^2)+ρ*y^2

theorem relaxed_projection : relaxed_projection_stmt := by
  intro I _ w a ha y ρ hp h gap u
  have e (i : I) : u i*a i = w i*a i+ρ*gap*(a i)^2 := by unfold u; ring
  have b (i : I) : (u i)^2 = (w i)^2+2*ρ*gap*(w i*a i)+(ρ*gap)^2*(a i)^2 := by
    unfold u
    ring
  have z : (∑ i, w i*a i) = y-gap := by unfold gap; ring
  constructor
  · simp_rw [e]
    rw [sum_add_distrib,← mul_sum,ha,z]
    ring
  simp_rw [b]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,ha,z]
  linarith only [mul_nonneg hp (sq_nonneg (y-gap)),
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr h)) (sq_nonneg gap)]

/- Smooth scalar recurrence, written in the variable z = exp (-2*u).
The rational expression extends to z = 0, where the first derivative
remembers only the previous sign. -/
def tanhReal (x : ℝ) := (1-Real.exp (-2*x))/(1+Real.exp (-2*x))
def curve (z : ℝ) := (1-z)/(1+z)
def smoothCell (w z x h : ℝ) := x*curve (z*Real.exp (-2*x*w*h))

lemma curve_inv (b : ℝ) (hb : 0 < b) : curve (1/b) = -curve b := by
  have h : 0 < 1+b := by positivity
  have l : 0 < 1+1/b := by positivity
  unfold curve
  field_simp
  ring

def smooth_encoding_stmt : Prop :=
  ∀ (x : Bool) (u w h : ℝ),
    tanhReal (u*signedBit x+w*h) = smoothCell w (Real.exp (-2*u)) (signedBit x) h

theorem smooth_encoding : smooth_encoding_stmt := by
  intro x u w h
  have e (s t : ℝ) : tanhReal (s+t) = curve (Real.exp (-2*s)*Real.exp (-2*t)) := by
    rw [tanhReal,mul_add,Real.exp_add,curve]
  cases x
  · simp only [signedBit,Bool.false_eq_true,if_false,mul_neg,mul_one,smoothCell,neg_mul,one_mul]
    rw [e,← Real.exp_add,← Real.exp_add,
      show -2 * -u + -2*(w*h) = -(-2*u+ - -2*w*h) by ring,Real.exp_neg,← one_div]
    convert curve_inv (Real.exp (-2*u + - -2*w*h)) (Real.exp_pos _) using 1
    ring_nf
  · norm_num [signedBit,smoothCell]
    rw [e]
    ring_nf

def tanhSlope (x : ℝ) := 4*Real.exp (-2*x)/(1+Real.exp (-2*x))^2

lemma curve_diff (z : ℝ) (h : 1+z ≠ 0) : HasDerivAt curve (-2/(1+z)^2) z := by
  have e := ((hasDerivAt_id' z).const_sub 1).div ((hasDerivAt_id' z).const_add 1) h
  unfold curve
  convert e using 1
  ring

def tanh_diff_stmt : Prop := ∀ x : ℝ, 0 < tanhSlope x ∧ HasDerivAt tanhReal (tanhSlope x) x

theorem tanh_diff : tanh_diff_stmt := by
  intro x
  have h := ((hasDerivAt_id' x).const_mul (-2)).exp
  have e := (curve_diff (Real.exp (-2*x)) (by positivity)).comp x h
  constructor
  · unfold tanhSlope
    positivity
  change HasDerivAt (curve ∘ fun t : ℝ => Real.exp (-2*t)) _ x
  unfold tanhSlope
  convert e using 1
  ring

lemma smooth_diff (x w : ℝ) (f : ℝ → ℝ) (a : ℝ) (h : HasDerivAt f a 0) :
    HasDerivAt (fun z => smoothCell w z x (f z)) (-2*x*Real.exp (-2*x*w*f 0)) 0 := by
  have d := (hasDerivAt_id' (0:ℝ)).mul ((h.const_mul (-2*x*w)).exp)
  have e := ((curve_diff (0*Real.exp (-2*x*w*f 0)) (by norm_num)).comp (0:ℝ) d).const_mul x
  unfold smoothCell
  convert e using 1
  simp
  ring

def smoothState (s : ℕ → Bool) (w : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | t+1, z => smoothCell w z (signedBit (s t)) (smoothState s w t z)

def smoothAnswer (s : ℕ → Bool) (w : ℝ) (n : ℕ) (z : ℝ) :=
  tanhReal (w*smoothState s w n z)

def smooth_state_stmt : Prop :=
  ∀ (s : ℕ → Bool) (w : ℝ) (t : ℕ),
    smoothState s w (t+1) 0 = signedBit (s t) ∧
    HasDerivAt (smoothState s w (t+1))
      (-2*signedBit (s t)*Real.exp (-2*signedBit (s t)*w*smoothState s w t 0)) 0

theorem smooth_state : smooth_state_stmt := by
  intro s w t
  induction t with
  | zero =>
    constructor
    · simp [smoothState,smoothCell,curve]
    exact smooth_diff _ _ (smoothState s w 0) 0 (hasDerivAt_const _ _)
  | succ t ih =>
    constructor
    · rw [smoothState]
      simp [smoothCell,curve]
    exact smooth_diff _ _ _ _ ih.2

def expansion (w s : ℝ) := -2*w*tanhSlope w*Real.exp (-2*w*s)

def smooth_expansion_stmt : Prop :=
  ∀ (s : ℕ → Bool) (w : ℝ) (t : ℕ), s (t+1) = true →
    smoothAnswer s w (t+2) 0 = tanhReal w ∧
    HasDerivAt (smoothAnswer s w (t+2)) (expansion w (signedBit (s t))) 0

theorem smooth_expansion : smooth_expansion_stmt := by
  intro s w t h
  obtain ⟨a,b⟩ := smooth_state s w (t+1)
  have p : signedBit (s (t+1)) = 1 := by simp [signedBit,h]
  rw [p] at a
  rw [p,(smooth_state s w t).1] at b
  have e : w*smoothState s w (t+2) 0 = w := by rw [a,mul_one]
  constructor
  · rw [smoothAnswer,e]
  have u : HasDerivAt tanhReal (tanhSlope w) (w*smoothState s w (t+2) 0) :=
    by rw [e]; exact (tanh_diff w).2
  have v := u.comp 0 (b.const_mul w)
  unfold smoothAnswer expansion
  convert v using 1
  simp only [mul_one]
  ring

def homogeneousSlope (ζ w : ℝ) := 8*ζ^2*w*Real.exp (-2*w)
def excessSlope (ζ w s : ℝ) :=
  -4*ζ^2*expansion w s - homogeneousSlope ζ w*tanhSlope w
def signedSinh (x : ℝ) := (Real.exp x-Real.exp (-x))/2

def smooth_residual_stmt : Prop :=
  ∀ ζ w : ℝ, 0 < ζ → w ≠ 0 →
    excessSlope ζ w 1 = 0 ∧
    excessSlope ζ w (-1) = 16*ζ^2*w*tanhSlope w*signedSinh (2*w) ∧
    0 < excessSlope ζ w (-1)

theorem smooth_residual : smooth_residual_stmt := by
  intro ζ w hζ hw
  have e : excessSlope ζ w (-1) = 16*ζ^2*w*tanhSlope w*signedSinh (2*w) := by
    unfold excessSlope expansion homogeneousSlope signedSinh
    rw [show -2*w*(-1) = 2*w by ring,show -(2*w) = -2*w by ring]
    ring
  refine ⟨?_,e,?_⟩
  · unfold excessSlope expansion homogeneousSlope
    rw [mul_one (-2*w)]
    ring
  rw [e,show 16*ζ^2*w*tanhSlope w*signedSinh (2*w) =
    16*ζ^2*tanhSlope w*(w*signedSinh (2*w)) by ring]
  apply mul_pos (mul_pos (by positivity) (tanh_diff w).1)
  rcases lt_or_gt_of_ne hw with a|a
  · exact mul_pos_of_neg_of_neg a
      (div_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num))
  exact mul_pos a (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num))

/- Vanishing one-step changes suffice even if there is no limit of
the functions themselves. The finite domain allows a common envelope. -/
def travel {X : Type} [Fintype X] (g : ℕ → X → ℝ) (j : ℕ) :=
  ∑ x, |g j x-g (j+1) x|

def small_travel_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℕ → X → ℝ),
    (∀ x, Tendsto (fun j => g (j+1) x-g j x) atTop (𝓝 0)) →
    (∀ N, room (N-1) g (prefixSum (travel g) N)) ∧
    Tendsto (fun N => prefixSum (travel g) N/(N:ℝ)) atTop (𝓝 0)

theorem small_travel : small_travel_stmt := by
  intro X _ g h
  have p i : 0 ≤ travel g i := sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · intro N
    refine ⟨travel g,p,?_,?_⟩
    · intro t _ x
      exact single_le_sum (f := fun y => |g t y-g (t+1) y|)
        (fun _ _ => abs_nonneg _) (mem_univ x)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun _ _ _ => p _)
  have e (x : X) : Tendsto (fun j => |g j x-g (j+1) x|) atTop (𝓝 0) := by
    have d := (h x).abs
    rw [abs_zero] at d
    exact d.congr' (Eventually.of_forall fun _ => abs_sub_comm _ _)
  have a : Tendsto (travel g) atTop (𝓝 0) := by
    simpa [travel] using tendsto_finset_sum univ (fun i _ => e i)
  have q : Tendsto (prefixSum (fun _ => 1)) atTop atTop := by
    unfold prefixSum
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  have y := weighted_average (fun _ => 1) (travel g) 0 (fun _ => zero_le_one) q a
  simpa [integralSum,prefixSum] using y

def settling_gap_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (P : Replay) (U : Units P) (row : Bool)
    (H : ℕ → List (Head Width J)) (ρ : ℝ),
    4 < (P.n-1)*cleanSpan P → 0 < ρ →
    Tendsto (fun K => changes P K / elapsed P K) atTop (𝓝 ρ) →
    let g := attentionPath P row H
    (∀ x, Tendsto (fun t => g (t+1) x - g t x) atTop (𝓝 0)) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∀ j l : ℕ, k ≤ j → k ≤ l →
      tested P U j/(U.d^2*elapsed P j) + ε < evaluation P l g/elapsed P l

theorem settling_gap : settling_gap_stmt := by
  intro J _ P U row H ρ windowGap pos frequency g h
  obtain ⟨r,e⟩ := small_travel (Frame P) g h
  exact sgd_vs_attention J P U row H (fun k => prefixSum (travel g) (P.m*k)) ρ
    windowGap pos frequency (e.comp (elapsedLimit P)) (fun k => r (P.m*k))

def alternatingBits : ℕ → Bool
  | 0 => false
  | k+1 => !(alternatingBits k)

def exampleStream : Replay := ⟨3,5,by decide,by decide,alternatingBits⟩

def concrete_gap_stmt : Prop :=
  ∀ (d : ℝ) (hd : 0 < d),
    let U := calibrated exampleStream d hd
    Tendsto (fun k => tested exampleStream U k/(d^2*elapsed exampleStream k))
      atTop (𝓝 (4/15)) ∧
    (∃ H : List (Head Width One), H.length = 2 ∧
      Tendsto (fun k => evaluation exampleStream k (attentionPath exampleStream true (fun _ => H)) /
          elapsed exampleStream k) atTop (𝓝 (2/5))) ∧
    ∀ (J : Type) [Fintype J] (row : Bool) (H : ℕ → List (Head Width J)),
      let g := attentionPath exampleStream row H
      (∀ x, Tendsto (fun t => g (t+1) x-g t x) atTop (𝓝 0)) →
      ∃ k : ℕ, ∀ i j : ℕ, k ≤ i → k ≤ j →
        tested exampleStream U i/(d^2*elapsed exampleStream i) < 3/10 ∧
        7/20 < evaluation exampleStream j g/elapsed exampleStream j

theorem concrete_gap : concrete_gap_stmt := by
  intro d hd U
  let P := exampleStream
  have c : ∀ k, P.bit k ≠ P.bit (k+1) := by
    intro k
    change alternatingBits k ≠ alternatingBits (k+1)
    rw [alternatingBits]
    cases alternatingBits k <;> decide
  obtain ⟨u,H,len,y⟩ := all_switches P c
  have a (j : ℕ) : tested P U j/(d^2*elapsed P j) = reluLoss P j/elapsed P j := by
    rw [measured_error,show U.d = d from rfl,mul_div_mul_left _ _ (pow_ne_zero 2 hd.ne')]
  have e : 4*price P/(P.m:ℝ) = 4/15 ∧ ((P.n-1:ℕ):ℝ)/P.m = 2/5 := by
    norm_num [price,cleanSpan,P,exampleStream]
  rw [e.1] at u
  rw [e.2] at y
  refine ⟨u.congr' (Eventually.of_forall fun j => (a j).symm),⟨H,by simpa [P,exampleStream] using len,y⟩,?_⟩
  intro J _ row F g h
  have t : Tendsto (fun K => changes P K / elapsed P K) atTop (𝓝 (1/5)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have p : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [changes_all P c,elapsed,Nat.cast_mul,show P.m = 5 from rfl]
    norm_num
    field_simp
  obtain ⟨r,v⟩ := small_travel (Frame P) g h
  have z := (strict_separation J P row F (fun k => prefixSum (travel g) (P.m*k)) (1/5)
    (by decide) (by norm_num) t (v.comp (elapsedLimit P)) (fun k => r (P.m*k))).2
    (3/10) (7/20) (by norm_num [price,cleanSpan,P,exampleStream]) (by norm_num)
    (by norm_num [P,exampleStream])
  obtain ⟨k,b⟩ := z
  exact ⟨k,fun i j hi hj => ⟨(a i).trans_lt (b i j hi hj).1,(b i j hi hj).2.2⟩⟩

end

end Contextual

-- Public statement comparisons and dependency reports.
example : Contextual.positive_denom_stmt := Contextual.positive_denom
#print axioms Contextual.positive_denom
example : Contextual.covariant_weights_stmt := Contextual.covariant_weights
#print axioms Contextual.covariant_weights
example : Contextual.covariant_head_stmt := Contextual.covariant_head
#print axioms Contextual.covariant_head
example : Contextual.odd_head_stmt := Contextual.odd_head
#print axioms Contextual.odd_head
example : Contextual.symmetries_stmt := Contextual.symmetries
#print axioms Contextual.symmetries
example : Contextual.mixed_obstruction_stmt := Contextual.mixed_obstruction
#print axioms Contextual.mixed_obstruction
example : Contextual.flip_sign_stmt := Contextual.flip_sign
#print axioms Contextual.flip_sign
example : Contextual.homogeneous_response_stmt := Contextual.homogeneous_response
#print axioms Contextual.homogeneous_response
example : Contextual.softmax_formula_stmt := Contextual.softmax_formula
#print axioms Contextual.softmax_formula
example : Contextual.majority_stmt := Contextual.majority
#print axioms Contextual.majority
example : Contextual.cauchy_kernel_stmt := Contextual.cauchy_kernel
#print axioms Contextual.cauchy_kernel
example : Contextual.shape_order_stmt := Contextual.shape_order
#print axioms Contextual.shape_order
example : Contextual.distinct_nodes_stmt := Contextual.distinct_nodes
#print axioms Contextual.distinct_nodes
example : Contextual.interpolation_stmt := Contextual.interpolation
#print axioms Contextual.interpolation
example : Contextual.finite_span_stmt := Contextual.finite_span
#print axioms Contextual.finite_span
example : Contextual.projection_rules_stmt := Contextual.projection_rules
#print axioms Contextual.projection_rules
example : Contextual.preserved_signal_stmt := Contextual.preserved_signal
#print axioms Contextual.preserved_signal
example : Contextual.sign_count_stmt := Contextual.sign_count
#print axioms Contextual.sign_count
example : Contextual.zero_column_stmt := Contextual.zero_column
#print axioms Contextual.zero_column
example : Contextual.stack_readout_stmt := Contextual.stack_readout
#print axioms Contextual.stack_readout
example : Contextual.all_odd_rules_stmt := Contextual.all_odd_rules
#print axioms Contextual.all_odd_rules
example : Contextual.divergence_stmt := Contextual.divergence
#print axioms Contextual.divergence
example : Contextual.budget_support_stmt := Contextual.budget_support
#print axioms Contextual.budget_support
example : Contextual.restrict_dual_stmt := Contextual.restrict_dual
#print axioms Contextual.restrict_dual
example : Contextual.dual_optimal_stmt := Contextual.dual_optimal
#print axioms Contextual.dual_optimal
example : Contextual.curve_loss_stmt := Contextual.curve_loss
#print axioms Contextual.curve_loss
example : Contextual.switched_support_stmt := Contextual.switched_support
#print axioms Contextual.switched_support
example : Contextual.curve_variation_stmt := Contextual.curve_variation
#print axioms Contextual.curve_variation
example : Contextual.price_range_stmt := Contextual.price_range
#print axioms Contextual.price_range
example : Contextual.edge_contact_stmt := Contextual.edge_contact
#print axioms Contextual.edge_contact
example : Contextual.small_even_stmt := Contextual.small_even
#print axioms Contextual.small_even
example : Contextual.small_odd_stmt := Contextual.small_odd
#print axioms Contextual.small_odd
example : Contextual.large_budget_stmt := Contextual.large_budget
#print axioms Contextual.large_budget
example : Contextual.free_tracking_stmt := Contextual.free_tracking
#print axioms Contextual.free_tracking
example : Contextual.exact_cost_stmt := Contextual.exact_cost
#print axioms Contextual.exact_cost
example : Contextual.visits_stmt := Contextual.visits
#print axioms Contextual.visits
example : Contextual.variation_price_stmt := Contextual.variation_price
#print axioms Contextual.variation_price
example : Contextual.paired_reduction_stmt := Contextual.paired_reduction
#print axioms Contextual.paired_reduction
example : Contextual.paired_bound_stmt := Contextual.paired_bound
#print axioms Contextual.paired_bound
example : Contextual.paired_attainment_stmt := Contextual.paired_attainment
#print axioms Contextual.paired_attainment
example : Contextual.two_layer_step_stmt := Contextual.two_layer_step
#print axioms Contextual.two_layer_step
example : Contextual.pair_step_stmt := Contextual.pair_step
#print axioms Contextual.pair_step
example : Contextual.initial_bounds_stmt := Contextual.initial_bounds
#print axioms Contextual.initial_bounds
example : Contextual.normalized_layers_stmt := Contextual.normalized_layers
#print axioms Contextual.normalized_layers
example : Contextual.pair_shape_stmt := Contextual.pair_shape
#print axioms Contextual.pair_shape
example : Contextual.step_control_stmt := Contextual.step_control
#print axioms Contextual.step_control
example : Contextual.step_stable_stmt := Contextual.step_stable
#print axioms Contextual.step_stable
example : Contextual.log_remainder_stmt := Contextual.log_remainder
#print axioms Contextual.log_remainder
example : Contextual.primitive_range_stmt := Contextual.primitive_range
#print axioms Contextual.primitive_range
example : Contextual.primitive_step_stmt := Contextual.primitive_step
#print axioms Contextual.primitive_step
example : Contextual.invariant_stmt := Contextual.invariant
#print axioms Contextual.invariant
example : Contextual.actual_gates_stmt := Contextual.actual_gates
#print axioms Contextual.actual_gates
example : Contextual.net_eval_stmt := Contextual.net_eval
#print axioms Contextual.net_eval
example : Contextual.net_dynamics_stmt := Contextual.net_dynamics
#print axioms Contextual.net_dynamics
example : Contextual.remove_steps_stmt := Contextual.remove_steps
#print axioms Contextual.remove_steps
example : Contextual.path_moment_stmt := Contextual.path_moment
#print axioms Contextual.path_moment
example : Contextual.moments_stmt := Contextual.moments
#print axioms Contextual.moments
example : Contextual.selected_lower_stmt := Contextual.selected_lower
#print axioms Contextual.selected_lower
example : Contextual.credit_step_stmt := Contextual.credit_step
#print axioms Contextual.credit_step
example : Contextual.selected_upper_stmt := Contextual.selected_upper
#print axioms Contextual.selected_upper
example : Contextual.spacing_credit_stmt := Contextual.spacing_credit
#print axioms Contextual.spacing_credit
example : Contextual.aligned_score_stmt := Contextual.aligned_score
#print axioms Contextual.aligned_score
example : Contextual.trained_bounds_stmt := Contextual.trained_bounds
#print axioms Contextual.trained_bounds
example : Contextual.schedule_stmt := Contextual.schedule
#print axioms Contextual.schedule
example : Contextual.live_target_stmt := Contextual.live_target
#print axioms Contextual.live_target
example : Contextual.budget_bound_stmt := Contextual.budget_bound
#print axioms Contextual.budget_bound
example : Contextual.whole_run_stmt := Contextual.whole_run
#print axioms Contextual.whole_run
example : Contextual.head_eval_stmt := Contextual.head_eval
#print axioms Contextual.head_eval
example : Contextual.matrix_step_stmt := Contextual.matrix_step
#print axioms Contextual.matrix_step
example : Contextual.discriminant_stmt := Contextual.discriminant
#print axioms Contextual.discriminant
example : Contextual.derivative_stmt := Contextual.derivative
#print axioms Contextual.derivative
example : Contextual.semiGradient_stmt := Contextual.semiGradient
#print axioms Contextual.semiGradient
example : Contextual.hom_motion_stmt := Contextual.hom_motion
#print axioms Contextual.hom_motion
example : Contextual.cancellation_stmt := Contextual.cancellation
#print axioms Contextual.cancellation
example : Contextual.exact_slope_stmt := Contextual.exact_slope
#print axioms Contextual.exact_slope
example : Contextual.linear_drift_stmt := Contextual.linear_drift
#print axioms Contextual.linear_drift
example : Contextual.strict_drift_stmt := Contextual.strict_drift
#print axioms Contextual.strict_drift
example : Contextual.task_increment_stmt := Contextual.task_increment
#print axioms Contextual.task_increment
example : Contextual.fair_flips_stmt := Contextual.fair_flips
#print axioms Contextual.fair_flips
example : Contextual.contract_perturbed_stmt := Contextual.contract_perturbed
#print axioms Contextual.contract_perturbed
example : Contextual.exponential_envelope_stmt := Contextual.exponential_envelope
#print axioms Contextual.exponential_envelope
example : Contextual.drift_budget_stmt := Contextual.drift_budget
#print axioms Contextual.drift_budget
example : Contextual.derivativeW_stmt := Contextual.derivativeW
#print axioms Contextual.derivativeW
example : Contextual.log_ratio_stmt := Contextual.log_ratio
#print axioms Contextual.log_ratio
example : Contextual.sharpening_stmt := Contextual.sharpening
#print axioms Contextual.sharpening
example : Contextual.homogeneous_bayes_stmt := Contextual.homogeneous_bayes
#print axioms Contextual.homogeneous_bayes
example : Contextual.ordered_rule_stmt := Contextual.ordered_rule
#print axioms Contextual.ordered_rule
example : Contextual.risk_table_stmt := Contextual.risk_table
#print axioms Contextual.risk_table
example : Contextual.chosen_action_stmt := Contextual.chosen_action
#print axioms Contextual.chosen_action
example : Contextual.hidden_action_stmt := Contextual.hidden_action
#print axioms Contextual.hidden_action
example : Contextual.stationary_stmt := Contextual.stationary
#print axioms Contextual.stationary
example : Contextual.stationary_risk_stmt := Contextual.stationary_risk
#print axioms Contextual.stationary_risk
example : Contextual.window_law_stmt := Contextual.window_law
#print axioms Contextual.window_law
example : Contextual.shift_moment_stmt := Contextual.shift_moment
#print axioms Contextual.shift_moment
example : Contextual.complete_run_stmt := Contextual.complete_run
#print axioms Contextual.complete_run
example : Contextual.passage_bound_stmt := Contextual.passage_bound
#print axioms Contextual.passage_bound
example : Contextual.finite_passage_stmt := Contextual.finite_passage
#print axioms Contextual.finite_passage
example : Contextual.weighted_prefix_stmt := Contextual.weighted_prefix
#print axioms Contextual.weighted_prefix
example : Contextual.selected_mean_stmt := Contextual.selected_mean
#print axioms Contextual.selected_mean
example : Contextual.crossing_exposure_stmt := Contextual.crossing_exposure
#print axioms Contextual.crossing_exposure
example : Contextual.stopped_error_stmt := Contextual.stopped_error
#print axioms Contextual.stopped_error
example : Contextual.stopped_limit_stmt := Contextual.stopped_limit
#print axioms Contextual.stopped_limit
example : Contextual.total_passage_stmt := Contextual.total_passage
#print axioms Contextual.total_passage
example : Contextual.shape_limit_stmt := Contextual.shape_limit
#print axioms Contextual.shape_limit
example : Contextual.age_normalization_stmt := Contextual.age_normalization
#print axioms Contextual.age_normalization
example : Contextual.age_cost_stmt := Contextual.age_cost
#print axioms Contextual.age_cost
example : Contextual.tracking_stmt := Contextual.tracking
#print axioms Contextual.tracking
example : Contextual.weighted_average_stmt := Contextual.weighted_average
#print axioms Contextual.weighted_average
example : Contextual.normalized_path_stmt := Contextual.normalized_path
#print axioms Contextual.normalized_path
example : Contextual.force_mean_stmt := Contextual.force_mean
#print axioms Contextual.force_mean
example : Contextual.amplitude_floor_stmt := Contextual.amplitude_floor
#print axioms Contextual.amplitude_floor
example : Contextual.trained_growth_stmt := Contextual.trained_growth
#print axioms Contextual.trained_growth
example : Contextual.parameter_escape_stmt := Contextual.parameter_escape
#print axioms Contextual.parameter_escape
example : Contextual.tracking_limit_stmt := Contextual.tracking_limit
#print axioms Contextual.tracking_limit
example : Contextual.W_limit_stmt := Contextual.W_limit
#print axioms Contextual.W_limit
example : Contextual.asymptotic_response_stmt := Contextual.asymptotic_response
#print axioms Contextual.asymptotic_response
example : Contextual.mean_limit_stmt := Contextual.mean_limit
#print axioms Contextual.mean_limit
example : Contextual.potential_slope_stmt := Contextual.potential_slope
#print axioms Contextual.potential_slope
example : Contextual.coefficient_limit_stmt := Contextual.coefficient_limit
#print axioms Contextual.coefficient_limit
example : Contextual.trained_head_stmt := Contextual.trained_head
#print axioms Contextual.trained_head
example : Contextual.fifo_stmt := Contextual.fifo
#print axioms Contextual.fifo
example : Contextual.departure_stmt := Contextual.departure
#print axioms Contextual.departure
example : Contextual.blocksSum_stmt := Contextual.blocksSum
#print axioms Contextual.blocksSum
example : Contextual.mistake_count_stmt := Contextual.mistake_count
#print axioms Contextual.mistake_count
example : Contextual.pure_count_stmt := Contextual.pure_count
#print axioms Contextual.pure_count
example : Contextual.trained_credit_stmt := Contextual.trained_credit
#print axioms Contextual.trained_credit
example : Contextual.fifo_training_stmt := Contextual.fifo_training
#print axioms Contextual.fifo_training
example : Contextual.reversed_answer_stmt := Contextual.reversed_answer
#print axioms Contextual.reversed_answer
example : Contextual.movementPair_stmt := Contextual.movementPair
#print axioms Contextual.movementPair
example : Contextual.local_obstruction_stmt := Contextual.local_obstruction
#print axioms Contextual.local_obstruction
example : Contextual.fifo_attention_stmt := Contextual.fifo_attention
#print axioms Contextual.fifo_attention
example : Contextual.direct_gap_stmt := Contextual.direct_gap
#print axioms Contextual.direct_gap
example : Contextual.vanishing_bill_stmt := Contextual.vanishing_bill
#print axioms Contextual.vanishing_bill
example : Contextual.gap_coef_stmt := Contextual.gap_coef
#print axioms Contextual.gap_coef
example : Contextual.strict_separation_stmt := Contextual.strict_separation
#print axioms Contextual.strict_separation
example : Contextual.unanimity_head_stmt := Contextual.unanimity_head
#print axioms Contextual.unanimity_head
example : Contextual.stationary_optimum_stmt := Contextual.stationary_optimum
#print axioms Contextual.stationary_optimum
example : Contextual.all_switches_stmt := Contextual.all_switches
#print axioms Contextual.all_switches
example : Contextual.dense_hidden_stmt := Contextual.dense_hidden
#print axioms Contextual.dense_hidden
example : Contextual.dense_output_stmt := Contextual.dense_output
#print axioms Contextual.dense_output
example : Contextual.raw_sgd_stmt := Contextual.raw_sgd
#print axioms Contextual.raw_sgd
example : Contextual.padding_margin_stmt := Contextual.padding_margin
#print axioms Contextual.padding_margin
example : Contextual.warm_start_stmt := Contextual.warm_start
#print axioms Contextual.warm_start
example : Contextual.unbroken_sgd_stmt := Contextual.unbroken_sgd
#print axioms Contextual.unbroken_sgd
example : Contextual.raw_sequence_stmt := Contextual.raw_sequence
#print axioms Contextual.raw_sequence
example : Contextual.measured_error_stmt := Contextual.measured_error
#print axioms Contextual.measured_error
example : Contextual.sgd_vs_attention_stmt := Contextual.sgd_vs_attention
#print axioms Contextual.sgd_vs_attention
example : Contextual.interior_derivative_stmt := Contextual.interior_derivative
#print axioms Contextual.interior_derivative
example : Contextual.register_history_stmt := Contextual.register_history
#print axioms Contextual.register_history
example : Contextual.terminal_register_stmt := Contextual.terminal_register
#print axioms Contextual.terminal_register
example : Contextual.query_partial_stmt := Contextual.query_partial
#print axioms Contextual.query_partial
example : Contextual.projected_step_stmt := Contextual.projected_step
#print axioms Contextual.projected_step
example : Contextual.cut_basis_stmt := Contextual.cut_basis
#print axioms Contextual.cut_basis
example : Contextual.cut_fit_stmt := Contextual.cut_fit
#print axioms Contextual.cut_fit
example : Contextual.covariance_pos_stmt := Contextual.covariance_pos
#print axioms Contextual.covariance_pos
example : Contextual.register_optimum_stmt := Contextual.register_optimum
#print axioms Contextual.register_optimum
example : Contextual.relaxed_projection_stmt := Contextual.relaxed_projection
#print axioms Contextual.relaxed_projection
example : Contextual.smooth_encoding_stmt := Contextual.smooth_encoding
#print axioms Contextual.smooth_encoding
example : Contextual.tanh_diff_stmt := Contextual.tanh_diff
#print axioms Contextual.tanh_diff
example : Contextual.smooth_state_stmt := Contextual.smooth_state
#print axioms Contextual.smooth_state
example : Contextual.smooth_expansion_stmt := Contextual.smooth_expansion
#print axioms Contextual.smooth_expansion
example : Contextual.smooth_residual_stmt := Contextual.smooth_residual
#print axioms Contextual.smooth_residual
example : Contextual.small_travel_stmt := Contextual.small_travel
#print axioms Contextual.small_travel
example : Contextual.settling_gap_stmt := Contextual.settling_gap
#print axioms Contextual.settling_gap
example : Contextual.concrete_gap_stmt := Contextual.concrete_gap
#print axioms Contextual.concrete_gap

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false

namespace FrontierRL.Predict
noncomputable section
open Finset

structure Kernel (S T : Type) [Fintype T] where
  p : S → T → ℝ
  nonneg : ∀ i j, 0 ≤ p i j
  total : ∀ i, ∑ j, p i j = 1

-- K is the behavior kernel at the chosen lag, with its actual invariant law.
-- No need to assume the existence of a one-step root of K.
structure Pair (S : Type) [Fintype S] where
  K : Kernel S S
  μ : S → ℝ
  pos : ∀ i, 0 < μ i
  prob : ∑ i, μ i = 1
  inv : ∀ j, ∑ i, μ i * K.p i j = μ j

variable {S A Z : Type} [Fintype S] [Fintype Z]

def rev (D : Pair S) (i j : S) : ℝ := D.μ j * D.K.p j i / D.μ i

def twins (D : Pair S) (i j : S) : Prop :=
  D.K.p i = D.K.p j ∧ rev D i = rev D j

def shares (E : Kernel S Z) (i j : S) : Prop :=
  ∃ z, 0 < E.p i z ∧ 0 < E.p j z

def mass (D : Pair S) (E : Kernel S Z) (x : Z) : ℝ :=
  ∑ i, D.μ i * E.p i x

def joint (D : Pair S) (E : Kernel S Z) (x y : Z) : ℝ :=
  ∑ i, ∑ j, D.μ i * D.K.p i j * E.p i x * E.p j y

-- Lean's real logarithm is zero at zero. Impossible cells contribute zero.
def info (D : Pair S) (E : Kernel S Z) : ℝ :=
  ∑ x, ∑ y, joint D E x y * Real.log (joint D E x y / (mass D E x * mass D E y))

def maximizes (D : Pair S) (E : Kernel S Z) : Prop :=
  ∀ F : Kernel S Z, info D F ≤ info D E

def expectation (P : A → Kernel S S) (v : S → ℝ) (i : S) (a : A) : ℝ :=
  ∑ j, (P a).p i j * v j

variable [Fintype A] [Nonempty A]

-- Value on arrival includes the reward at that state.
def bellman (P : A → Kernel S S) (γ : ℝ) (r v : S → ℝ) (i : S) : ℝ :=
  r i + γ * univ.sup' univ_nonempty (expectation P v i)

def universal (P : A → Kernel S S) (γ : ℝ) (i j : S) : Prop :=
  ∀ r v : S → ℝ, bellman P γ r v = v →
    ∀ a, expectation P v i a = expectation P v j a

def fixedPoints : Prop :=
  ∀ (S A : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : A → Kernel S S) (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ r, ∃! v, bellman P γ r v = v

def optimum : Prop :=
  ∀ (S Z : Type) [Fintype S] [Fintype Z] (D : Pair S) (E : Kernel S Z),
    Fintype.card S ≤ Fintype.card Z →
      (maximizes D E ↔ ∀ i j, shares E i j → twins D i j)

def criterion : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [Fintype Z]
    (D : Pair S) (P : A → Kernel S S) (γ : ℝ),
    0 ≤ γ → γ < 1 → Fintype.card S ≤ Fintype.card Z →
      ((∀ E : Kernel S Z, maximizes D E → ∀ i j, E.p i = E.p j → universal P γ i j) ↔
       (∀ i j, twins D i j → ∀ a, (P a).p i = (P a).p j))

end
end FrontierRL.Predict
namespace FrontierRL.Predict
noncomputable section
open Finset

private def tangent (u m : ℝ) := u * Real.log u - u * Real.log m + m - u

private theorem tangent_test {u m : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    0 ≤ tangent u m ∧ (tangent u m = 0 ↔ u = m) := by
  unfold tangent
  rcases hu.eq_or_lt with h|h
  · rw [← h]
    constructor
    · linarith
    · constructor <;> intro hx <;> linarith
  by_cases he : u = m
  · subst u
    simp
  have ne : m/u ≠ 1 := by
    intro heq
    exact he ((div_eq_one_iff_eq h.ne').mp heq).symm
  have lt := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hm h) ne) h
  rw [Real.log_div hm.ne' h.ne',mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at lt
  exact ⟨by linarith, iff_of_false (by linarith) he⟩

variable {I : Type} [Fintype I]

private def aggregate (w f : I → ℝ) :=
  (∑ i, w i * f i) * Real.log ((∑ i, w i * f i) / ∑ i, w i)

private def slack (w f : I → ℝ) :=
  (∑ i, w i * (f i * Real.log (f i))) - aggregate w f

private def same (w f : I → ℝ) : Prop :=
  ∀ i j, 0 < w i → 0 < w j → f i = f j

private theorem common (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : same w f) (i : I) (hi : 0 < w i) :
    f i = (∑ j, w j * f j) / ∑ j, w j := by
  have hsum : 0 < ∑ j, w j := sum_pos' (fun j _ => hw j) ⟨i,mem_univ _,hi⟩
  apply (eq_div_iff hsum.ne').mpr
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rcases (hw j).eq_or_lt with hj|hj
  · rw [← hj, mul_zero,zero_mul]
  · rw [hc i j hi hj, mul_comm]

private theorem logSum (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ slack w f ∧ (slack w f = 0 ↔ same w f) := by
  have hsum : 0 ≤ ∑ i, w i * f i :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))
  rcases hsum.eq_or_lt with hzero|hpos
  · have hz (i : I) : w i * f i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (hf j))).mp
        hzero.symm i (mem_univ _)
    have eq : slack w f = 0 := by
      unfold slack aggregate
      rw [← hzero, zero_mul, sub_zero]
      exact sum_eq_zero (fun i _ => by rw [← mul_assoc,hz i,zero_mul])
    have val (i : I) (hi : 0 < w i) : f i = 0 := (mul_eq_zero.mp (hz i)).resolve_left hi.ne'
    exact ⟨eq.ge, iff_of_true eq (fun i j hi hj => (val i hi).trans (val j hj).symm)⟩
  have hden : 0 < ∑ i, w i := by
    by_contra! h
    have eq := le_antisymm h (sum_nonneg (fun i _ => hw i))
    have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp eq
    have z : ∑ i, w i * f i = 0 := sum_eq_zero (fun i _ => by rw [h0 i (mem_univ _),zero_mul])
    exact hpos.ne' z
  let m := (∑ i, w i * f i) / ∑ i, w i
  have hm : 0 < m := div_pos hpos hden
  have eq : slack w f = ∑ i, w i * tangent (f i) m := by
    have e : m * ∑ i, w i = ∑ i, w i * f i := div_mul_cancel₀ _ hden.ne'
    calc
      slack w f = (∑ i, w i * (f i * Real.log (f i))) -
          (∑ i, w i * f i) * Real.log m + m*(∑ i, w i) - (∑ i, w i * f i) := by
            rw [e,add_sub_cancel_right]
            rfl
      _ = _ := by
        rw [sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        unfold tangent
        ring
  have point (i : I) := tangent_test (hf i) hm
  have hn (i : I) (_ : i ∈ univ) := mul_nonneg (hw i) (point i).1
  rw [eq]
  refine ⟨sum_nonneg hn, ?_⟩
  rw [sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro all i j hi hj
    have hval (s : I) (hs : 0 < w s) : f s = m :=
      (point s).2.mp ((mul_eq_zero.mp (all s (mem_univ _))).resolve_left hs.ne')
    exact (hval i hi).trans (hval j hj).symm
  · intro hc i _
    rcases (hw i).eq_or_lt with h|h
    · rw [← h,zero_mul]
    · rw [(point i).2.mpr (common w f hw hc i h),mul_zero]

end
end FrontierRL.Predict
namespace FrontierRL.Predict
noncomputable section
open Finset
variable {S Z : Type} [Fintype S] [Fintype Z]

private def weight (D : Pair S) (E : Kernel S Z) (z : Z × Z) (u : S × S) : ℝ :=
  D.μ u.1 * E.p u.1 z.1 * (D.μ u.2 * E.p u.2 z.2)

private def density (D : Pair S) (u : S × S) : ℝ := D.K.p u.1 u.2 / D.μ u.2

private def raw (D : Pair S) : ℝ :=
  ∑ u : S × S, D.μ u.1 * D.μ u.2 * (density D u * Real.log (density D u))

private theorem nonnegative (D : Pair S) (E : Kernel S Z) (z : Z × Z) (u : S × S) :
    0 ≤ weight D E z u :=
  mul_nonneg (mul_nonneg (D.pos _).le (E.nonneg _ _))
    (mul_nonneg (D.pos _).le (E.nonneg _ _))

private theorem positive (D : Pair S) (E : Kernel S Z) (x y : Z) (i j : S) :
    0 < weight D E (x,y) (i,j) ↔ 0 < E.p i x ∧ 0 < E.p j y := by
  change 0 < D.μ i * E.p i x * (D.μ j * E.p j y) ↔ _
  constructor
  · intro h
    constructor
    · by_contra! bad
      rw [le_antisymm bad (E.nonneg _ _),mul_zero,zero_mul] at h
      exact lt_irrefl _ h
    · by_contra! bad
      rw [le_antisymm bad (E.nonneg _ _),mul_zero,mul_zero] at h
      exact lt_irrefl _ h
  · rintro ⟨hx,hy⟩
    exact mul_pos (mul_pos (D.pos _) hx) (mul_pos (D.pos _) hy)

private theorem collapsed (D : Pair S) (E : Kernel S Z) :
    ∑ z : Z × Z, aggregate (weight D E z) (density D) = info D E := by
  have num (x y : Z) : (∑ u, weight D E (x,y) u * density D u) = joint D E x y := by
    rw [Fintype.sum_prod_type]
    unfold joint
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [weight,density]
    have h := (D.pos j).ne'
    field_simp
  have den (x y : Z) : (∑ u, weight D E (x,y) u) = mass D E x * mass D E y := by
    rw [Fintype.sum_prod_type]
    unfold mass
    rw [sum_mul_sum]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [aggregate, num, den, info]

private theorem comparison (D : Pair S) (E : Kernel S Z) :
    info D E ≤ raw D ∧
    (info D E = raw D ↔ ∀ z : Z × Z, same (weight D E z) (density D)) := by
  have parts (u : S × S) : (∑ z, weight D E z u) = D.μ u.1 * D.μ u.2 := by
    rw [Fintype.sum_prod_type]
    simp only [weight]
    rw [← sum_mul_sum,← mul_sum,← mul_sum,E.total,E.total,mul_one,mul_one]
  have eq : (∑ z, slack (weight D E z) (density D)) = raw D - info D E := by
    unfold slack
    rw [sum_sub_distrib, collapsed, sum_comm]
    unfold raw
    congr 1
    apply sum_congr rfl
    intro u _
    rw [← sum_mul,parts]
  have res (z : Z × Z) :=
    logSum (weight D E z) (density D) (nonnegative D E z)
      (fun u => div_nonneg (D.K.nonneg _ _) (D.pos _).le)
  refine ⟨sub_nonneg.mp (eq ▸ sum_nonneg (s := univ) (fun z _ => (res z).1)),?_⟩
  rw [eq_comm,← sub_eq_zero,← eq,sum_eq_zero_iff_of_nonneg (fun z _ => (res z).1)]
  simp only [mem_univ,forall_const]
  exact forall_congr' (fun z => (res z).2)

end
end FrontierRL.Predict
namespace FrontierRL.Predict
noncomputable section
open Finset

variable {S Z : Type} [Fintype S] [Fintype Z]

omit [Fintype S] in
private theorem emits (E : Kernel S Z) (i : S) : ∃ x, 0 < E.p i x := by
  by_contra! h
  have hz : ∑ x, E.p i x = 0 :=
    sum_eq_zero (fun x _ => le_antisymm (h x) (E.nonneg _ _))
  rw [E.total] at hz
  exact one_ne_zero hz

private theorem twinRows (D : Pair S) (i j : S) :
    twins D i j ↔
    (∀ k, density D (i,k) = density D (j,k)) ∧
    (∀ k, density D (k,i) = density D (k,j)) := by
  have den (k i : S) : D.μ k * density D (k,i) = rev D i k := by
    simp only [density,rev,mul_div_assoc]
  constructor
  · rintro ⟨h,hr⟩
    constructor
    · intro k
      simp only [density,h]
    · intro k
      apply mul_left_cancel₀ (D.pos k).ne'
      rw [den,den,hr]
  · rintro ⟨h,hr⟩
    constructor
    · funext k
      have eq := h k
      simp only [density] at eq
      exact (div_left_inj' (D.pos k).ne').mp eq
    · funext k
      rw [← den,← den,hr]

private theorem full (D : Pair S) (E : Kernel S Z) :
    info D E = raw D ↔ ∀ i j, shares E i j → twins D i j := by
  rw [(comparison D E).2]
  constructor
  · rintro h i j ⟨x,hi,hj⟩
    rw [twinRows]
    constructor
    · intro k
      obtain ⟨y,hy⟩ := emits E k
      exact h (x,y) (i,k) (j,k) ((positive D E x y i k).mpr ⟨hi,hy⟩)
        ((positive D E x y j k).mpr ⟨hj,hy⟩)
    · intro k
      obtain ⟨y,hy⟩ := emits E k
      exact h (y,x) (k,i) (k,j) ((positive D E y x k i).mpr ⟨hy,hi⟩)
        ((positive D E y x k j).mpr ⟨hy,hj⟩)
  · rintro h ⟨x,y⟩ ⟨i,j⟩ ⟨a,b⟩ p q
    obtain ⟨hi,hj⟩ := (positive D E x y i j).mp p
    obtain ⟨ha,hb⟩ := (positive D E x y a b).mp q
    exact (((twinRows D i a).mp (h i a ⟨x,hi,ha⟩)).1 j).trans
      (((twinRows D j b).mp (h j b ⟨y,hj,hb⟩)).2 a)

private def code (f : S → Z) : Kernel S Z := by
  classical
  exact ⟨fun i z => if f i = z then 1 else 0,
    fun i z => by dsimp only; split <;> norm_num, fun i => by simp⟩

omit [Fintype S] in
private theorem code_eq (f : S → Z) (i j : S) (h : f i = f j) :
    (code f).p i = (code f).p j := by
  funext z
  simp only [code]
  rw [h]

omit [Fintype S] in
private theorem commonCode (f : S → Z) (i j : S) (h : shares (code f) i j) :
    f i = f j := by
  classical
  obtain ⟨z,hi,hj⟩ := h
  have zi : f i = z := by
    by_contra he
    simp [code,he] at hi
  have zj : f j = z := by
    by_contra he
    simp [code,he] at hj
  exact zi.trans zj.symm

theorem checkedOptimum : optimum := by
  intro S Z _ _ D E hcard
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  have eq : info D (code f) = raw D := by
    apply (full D (code f)).mpr
    intro i j h
    obtain rfl := f.injective (commonCode f i j h)
    exact ⟨rfl,rfl⟩
  rw [← full D E]
  constructor
  · intro best
    exact le_antisymm (comparison D E).1 (eq ▸ best (code f))
  · intro he F
    rw [he]
    exact (comparison D F).1

end
end FrontierRL.Predict
namespace FrontierRL.Predict
noncomputable section
open Finset

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]

private theorem slide (P : A → Kernel S S) (γ : ℝ) (hγ : 0 ≤ γ)
    (r v w : S → ℝ) (d : ℝ) (h : ∀ j, v j ≤ w j + d) (i : S) :
    bellman P γ r v i ≤ bellman P γ r w i + γ*d := by
  have step (a : A) : expectation P v i a ≤ expectation P w i a + d := by
    calc
      _ ≤ ∑ j, (P a).p i j * (w j + d) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) ((P a).nonneg i j))
      _ = _ := by
        simp only [expectation, mul_add,sum_add_distrib,← sum_mul,(P a).total,one_mul]
  have cmp : univ.sup' univ_nonempty (expectation P v i) ≤
      univ.sup' univ_nonempty (expectation P w i) + d := by
    apply sup'_le
    intro a ha
    exact (step a).trans (add_le_add_right (le_sup' (expectation P w i) ha) d)
  unfold bellman
  linarith only [mul_le_mul_of_nonneg_left cmp hγ]

private theorem constantValue (P : A → Kernel S S) (γ : ℝ) (r : S → ℝ) (b : ℝ) (i : S) :
    bellman P γ r (fun _ => b) i = r i + γ*b := by
  unfold bellman
  obtain ⟨a,_,h⟩ := exists_mem_eq_sup' univ_nonempty (expectation P (fun _ => b) i)
  rw [h]
  simp only [expectation,← sum_mul,(P a).total,one_mul]

private theorem maximal [Nonempty S] (P : A → Kernel S S) (γ : ℝ)
    (hγ : 0 ≤ γ) (lt : γ < 1) (r : S → ℝ)
    (v w : S → ℝ) (hv : bellman P γ r v = v) (hw : bellman P γ r w = w) (j : S) :
    v j ≤ w j := by
  obtain ⟨i,_,best⟩ := exists_max_image univ (fun t => v t - w t) univ_nonempty
  have ge (t : S) : v t ≤ w t + (v i - w i) := by
    have ht : v t - w t ≤ v i - w i := best t (mem_univ _)
    linarith
  have c := slide P γ hγ r v w (v i - w i) ge i
  rw [hv,hw] at c
  have h : v i ≤ w i := by
    by_contra! high
    linarith only [c,mul_lt_mul_of_pos_right lt (sub_pos.mpr high)]
  linarith [ge j]

end
end FrontierRL.Predict
namespace FrontierRL.Predict
noncomputable section
open Finset

-- The coordinate suprema of all bounded lower solutions give a fixed point.
theorem checkedFixed : fixedPoints := by
  intro S A _ _ _ _ P γ hγ lt r
  obtain ⟨k,_,hmax⟩ := exists_max_image univ (fun i => |r i|) univ_nonempty
  let M := |r k| / (1-γ)
  have hp : 0 < 1-γ := sub_pos.mpr lt
  have hn : 0 ≤ M := div_nonneg (abs_nonneg _) hp.le
  have eq : M*(1-γ) = |r k| := div_mul_cancel₀ _ hp.ne'
  have hr (i : S) : -|r k| ≤ r i ∧ r i ≤ |r k| :=
    abs_le.mp (hmax i (mem_univ i))
  let B := bellman P γ r
  have mono (u v : S → ℝ) (h : ∀ j, u j ≤ v j) (i : S) : B u i ≤ B v i := by
    simpa [B] using slide P γ hγ r u v 0 (fun j => by simpa using h j) i
  have under (i : S) : -M ≤ B (fun _ => -M) i := by
    unfold B
    rw [constantValue]
    linarith only [eq,(hr i).1]
  have over (i : S) : B (fun _ => M) i ≤ M := by
    unfold B
    rw [constantValue]
    linarith only [eq,(hr i).2]
  let lo := fun v : S → ℝ => (∀ j, v j ≤ M) ∧ ∀ j, v j ≤ B v j
  let T := fun i : S => {z : ℝ | ∃ v, lo v ∧ z = v i}
  have nonempty (i : S) : (T i).Nonempty :=
    ⟨-M, (fun _ => -M), ⟨fun _ => neg_le_self hn,under⟩,rfl⟩
  have ceiling (i : S) : ∀ z ∈ T i, z ≤ M := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv.1 i
  let v := fun i => sSup (T i)
  have upper (i : S) : v i ≤ M := csSup_le (nonempty i) (ceiling i)
  have high (w : S → ℝ) (hw : lo w) (i : S) : w i ≤ v i :=
    le_csSup (s := T i) ⟨M,fun _ => ceiling i _⟩ ⟨w,hw,rfl⟩
  have lower (i : S) : v i ≤ B v i := by
    apply csSup_le (nonempty i)
    rintro _ ⟨w,hw,rfl⟩
    exact (hw.2 i).trans (mono w v (high w hw) i)
  have next : lo (B v) :=
    ⟨fun i => (mono _ (fun _ => M) upper i).trans (over i),mono _ _ lower⟩
  have fixed : bellman P γ r v = v :=
    funext (fun i => le_antisymm (high _ next i) (lower i))
  refine ⟨v,fixed,?_⟩
  intro w hw
  exact funext (fun i => le_antisymm (maximal P γ hγ lt r w v hw fixed i)
    (maximal P γ hγ lt r v w fixed hw i))

end
end FrontierRL.Predict
namespace FrontierRL.Predict
noncomputable section
open Finset
variable {S A Z : Type} [Fintype S] [Fintype A] [Nonempty A] [Fintype Z]

-- Realize every prescribed vector by solving for its arrival rewards.
private theorem control (P : A → Kernel S S) (γ : ℝ) (i j : S) :
    universal P γ i j ↔ ∀ a, (P a).p i = (P a).p j := by
  classical
  constructor
  · intro h a
    funext k
    let v := fun s : S => if s = k then (1:ℝ) else 0
    let r := fun s => v s - γ * univ.sup' univ_nonempty (expectation P v s)
    have hv : bellman P γ r v = v := by
      funext s
      unfold bellman r
      ring
    simpa [expectation,v] using h r v hv a
  · intro eq r v _ a
    unfold expectation
    rw [eq a]

private theorem collapse (D : Pair S) (i j : S) (h : twins D i j)
    (n : Fintype.card S ≤ Fintype.card Z) :
    ∃ E : Kernel S Z, maximizes D E ∧ E.p i = E.p j := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le n
  let rep := fun s : S => if s = i then j else s
  let out := fun s => f (rep s)
  have covered (s : S) : twins D s (rep s) := by
    unfold rep
    by_cases e : s = i
    · subst s
      simpa using h
    · rw [if_neg e]
      exact ⟨rfl,rfl⟩
  have row : out i = out j := by
    by_cases e : j = i
    · rw [e]
    · simp [out,rep,e]
  refine ⟨code out, (checkedOptimum S Z D _ n).mpr ?_, code_eq _ _ _ row⟩
  intro x y shared
  have together : rep x = rep y := f.injective (commonCode out x y shared)
  obtain ⟨hx,rx⟩ := covered x
  obtain ⟨hy,ry⟩ := covered y
  rw [together] at hx rx
  exact ⟨hx.trans hy.symm,rx.trans ry.symm⟩

theorem checkedCriterion : criterion := by
  intro S A Z _ _ _ _ _ D P γ _ _ n
  constructor
  · intro safe i j h
    obtain ⟨E,hE,merged⟩ := collapse D i j h n
    exact (control P γ i j).mp (safe E hE i j merged)
  · intro ok E hE i j eq
    obtain ⟨x,hx⟩ := emits E i
    have shared : shares E i j := ⟨x,hx,by rw [← eq]; exact hx⟩
    exact (control P γ i j).mpr (ok i j ((checkedOptimum S Z D E n).mp hE i j shared))

end
end FrontierRL.Predict

set_option autoImplicit false
namespace FrontierRL.Returns
noncomputable section
open Finset Predict

variable {S A Z : Type} [Fintype S] [Fintype A]

-- State-action marginals after taking a fixed first action.
-- Index zero is the first rewarded state. Only the mass constraints
-- common to every possible continuation policy enter the upper bound.
structure Flow (P : A → Kernel S S) (i : S) (a : A) where
  w : ℕ → S → A → ℝ
  nn : ∀ n j b, 0 ≤ w n j b
  start : ∀ j, ∑ b, w 0 j b = (P a).p i j
  step : ∀ n j, ∑ b, w (n+1) j b = ∑ k, ∑ b, w n k b * (P b).p k j

variable {P : A → Kernel S S} {i : S} {a : A}

def mean (F : Flow P i a) (v : S → ℝ) (n : ℕ) : ℝ :=
  ∑ j, (∑ b, F.w n j b) * v j

def follows (F : Flow P i a) (π : S → A) : Prop :=
  ∀ n j b, b ≠ π j → F.w n j b = 0

def payoff (F : Flow P i a) (γ : ℝ) (r : S → ℝ) : ℝ :=
  ∑' n : ℕ, γ^n * mean F r n

def best (P : A → Kernel S S) (γ : ℝ) (r : S → ℝ) (i : S) (a : A) : ℝ :=
  sSup (Set.range (fun F : Flow P i a => payoff F γ r))

def verification : Prop :=
  ∀ (S A : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : A → Kernel S S) (γ : ℝ), 0 ≤ γ → γ < 1 →
    ∀ r v : S → ℝ, bellman P γ r v = v →
      ∃ π : S → A, ∀ i a,
        best P γ r i a = expectation P v i a ∧
        (∀ F : Flow P i a, Summable (fun n => γ^n * mean F r n) ∧
          payoff F γ r ≤ expectation P v i a) ∧
        (∃ F : Flow P i a, follows F π ∧ payoff F γ r = expectation P v i a)

def allRewards : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [Fintype Z]
    (D : Pair S) (P : A → Kernel S S) (γ : ℝ),
    0 ≤ γ → γ < 1 → Fintype.card S ≤ Fintype.card Z →
      ((∀ E : Kernel S Z, maximizes D E → ∀ i j, E.p i = E.p j →
          ∀ r a, best P γ r i a = best P γ r j a) ↔
       (∀ i j, twins D i j → ∀ a, (P a).p i = (P a).p j))

end
end FrontierRL.Returns
namespace FrontierRL.Returns
noncomputable section
open Finset Predict

variable {S A : Type} [Fintype S] [Fintype A]
variable {P : A → Kernel S S} {i : S} {a : A}

private theorem advance (F : Flow P i a) (v : S → ℝ) (n : ℕ) :
    mean F v (n+1) = ∑ k, ∑ b, F.w n k b * expectation P v k b := by
  unfold mean
  simp only [F.step, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [expectation,mul_sum,mul_assoc]

private theorem unitMass (F : Flow P i a) (n : ℕ) : ∑ j, ∑ b, F.w n j b = 1 := by
  induction n with
  | zero => simp only [F.start, (P a).total]
  | succ n ih =>
    have h := advance F (fun _ => 1) n
    simpa only [mean,expectation,mul_one,Kernel.total,ih] using h

private theorem fromPolicy (P : A → Kernel S S) (i : S) (a : A) (π : S → A) :
    ∃ F : Flow P i a, follows F π := by
  classical
  let d : ℕ → S → ℝ :=
    Nat.rec ((P a).p i) (fun _ prev j => ∑ k, prev k * (P (π k)).p k j)
  have nn (n : ℕ) (j : S) : 0 ≤ d n j := by
    induction n generalizing j with
    | zero => exact (P a).nonneg _ _
    | succ n ih =>
      change 0 ≤ ∑ k, d n k * (P (π k)).p k j
      exact sum_nonneg (fun k _ => mul_nonneg (ih _) ((P _).nonneg _ _))
  let w := fun n j b => if b = π j then d n j else 0
  have ok (n j b) : 0 ≤ w n j b := by
    unfold w
    split
    · exact nn n j
    · exact le_rfl
  have start (j : S) : ∑ b, w 0 j b = (P a).p i j := by
    simp [w,d]
  have step (n : ℕ) (j : S) :
      ∑ b, w (n+1) j b = ∑ k, ∑ b, w n k b * (P b).p k j := by
    simp only [w,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    rfl
  refine ⟨⟨w,ok,start,step⟩,?_⟩
  intro n j b hb
  exact if_neg hb

private theorem paid (F : Flow P i a) (r v : S → ℝ) (γ : ℝ) (n : ℕ) :
    mean F r n + γ * mean F v (n+1) =
      ∑ j, ∑ b, F.w n j b * (r j + γ * expectation P v j b) := by
  rw [advance]
  simp only [mean,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  ring

private theorem finite [Nonempty S] (F : Flow P i a) (r : S → ℝ)
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    Summable (fun n => γ^n * mean F r n) := by
  obtain ⟨k,_,largest⟩ := exists_max_image univ (fun j => |r j|) univ_nonempty
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ hlt).mul_right |r k|)
  intro n
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hγ]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ n)
  unfold mean
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (∑ b, F.w n j b) * |r k| := by
      apply sum_le_sum
      intro j hj
      have p : 0 ≤ ∑ b, F.w n j b := sum_nonneg (fun b _ => F.nn n j b)
      rw [abs_mul,abs_of_nonneg p]
      exact mul_le_mul_of_nonneg_left (largest j hj) p
    _ = _ := by rw [← sum_mul,unitMass,one_mul]

end
end FrontierRL.Returns
namespace FrontierRL.Returns
noncomputable section
open Finset Predict Filter

variable {S A : Type} [Fintype S] [Fintype A]
variable {P : A → Kernel S S} {i : S} {a : A}

private def total (F : Flow P i a) (r v : S → ℝ) (γ : ℝ) (n : ℕ) :=
  (∑ t ∈ range n, γ^t * mean F r t) + γ^n * mean F v n

private theorem first (F : Flow P i a) (r v : S → ℝ) (γ : ℝ) :
    total F r v γ 0 = expectation P v i a := by
  simp [total, expectation, mean, F.start]

private theorem increments (F : Flow P i a) (r v : S → ℝ) (γ : ℝ) (n : ℕ) :
    total F r v γ (n+1) - total F r v γ n =
    γ^n * (mean F r n + γ * mean F v (n+1) - mean F v n) := by
  unfold total
  rw [sum_range_succ,pow_succ]
  ring

private theorem limit [Nonempty S] (F : Flow P i a) (r v : S → ℝ) (γ : ℝ)
    (hγ : 0 ≤ γ) (lt : γ < 1) :
    Tendsto (total F r v γ) atTop (nhds (payoff F γ r)) := by
  have l := (finite F r γ hγ lt).hasSum.tendsto_sum_nat.add
    (finite F v γ hγ lt).tendsto_atTop_zero
  rw [add_zero] at l
  exact l

theorem checkedVerification : verification := by
  intro S A _ _ _ _ P γ hγ lt r v fix
  have one (j : S) (b : A) : r j + γ * expectation P v j b ≤ v j := by
    have h := congrFun fix j
    unfold bellman at h
    linarith only [h,mul_le_mul_of_nonneg_left
      (le_sup' (expectation P v j) (mem_univ b)) hγ]
  have chosen (j : S) : ∃ b, r j + γ * expectation P v j b = v j := by
    obtain ⟨b,_,he⟩ := exists_mem_eq_sup' univ_nonempty (expectation P v j)
    refine ⟨b,?_⟩
    rw [← he]
    exact congrFun fix _
  choose π opt using chosen
  refine ⟨π,?_⟩
  intro i a
  have all (F : Flow P i a) : payoff F γ r ≤ expectation P v i a := by
    apply le_of_tendsto' (limit F r v γ hγ lt)
    intro n
    induction n with
    | zero => exact (first F r v γ).le
    | succ n ih =>
      have h : mean F r n + γ * mean F v (n+1) ≤ mean F v n := by
        rw [paid]
        unfold mean
        apply sum_le_sum
        intro j _
        rw [sum_mul]
        exact sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (one j b) (F.nn n j b))
      have d := increments F r v γ n
      linarith only [d, ih, mul_nonpos_of_nonneg_of_nonpos
        (pow_nonneg hγ n) (sub_nonpos.mpr h)]
  obtain ⟨F,act⟩ := fromPolicy P i a π
  have wins : payoff F γ r = expectation P v i a := by
    refine le_antisymm (all F) ?_
    apply ge_of_tendsto' (limit F r v γ hγ lt)
    intro n
    induction n with
    | zero => exact (first F r v γ).ge
    | succ n ih =>
      have h : mean F r n + γ * mean F v (n+1) = mean F v n := by
        rw [paid]
        unfold mean
        apply sum_congr rfl
        intro j _
        rw [sum_mul]
        apply sum_congr rfl
        intro b _
        by_cases he : b = π j
        · rw [he,opt j]
        · rw [act n j b he,zero_mul,zero_mul]
      have d := increments F r v γ n
      rw [h,sub_self,mul_zero] at d
      linarith only [d,ih]
  refine ⟨?_,fun G => ⟨finite G r γ hγ lt,all G⟩, F, act,wins⟩
  have htop : IsGreatest (Set.range (fun G : Flow P i a => payoff G γ r)) (expectation P v i a) := by
    refine ⟨⟨F,wins⟩,?_⟩
    rintro _ ⟨G,rfl⟩
    exact all G
  exact htop.csSup_eq

theorem checkedAllRewards : allRewards := by
  intro S A Z _ _ _ _ _ D P γ hγ lt card
  rw [← checkedCriterion S A Z D P γ hγ lt card]
  constructor
  · intro safe E bestE i j eq r v fix a
    obtain ⟨_,checks⟩ := checkedVerification S A P γ hγ lt r v fix
    rw [← (checks i a).1,← (checks j a).1]
    exact safe E bestE i j eq r a
  · intro safe E bestE i j eq r a
    obtain ⟨v,fix,_⟩ := checkedFixed S A P γ hγ lt r
    obtain ⟨_,checks⟩ := checkedVerification S A P γ hγ lt r v fix
    rw [(checks i a).1,(checks j a).1]
    exact safe E bestE i j eq r v fix a

end
end FrontierRL.Returns
set_option autoImplicit false

namespace FrontierRL.Lag
noncomputable section
open Finset Predict Returns
open scoped Classical

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]

def behavior (P : A → Kernel S S) (π : Kernel S A) (i j : S) : ℝ :=
  ∑ a, π.p i a * (P a).p i j

structure Study (S A : Type) [Fintype S] [Fintype A] where
  P : A → Kernel S S
  π : Kernel S A
  μ : S → ℝ
  pos : ∀ i, 0 < μ i
  prob : ∑ i, μ i = 1
  inv : ∀ j, ∑ i, μ i * behavior P π i j = μ j

def power (B : S → S → ℝ) : ℕ → S → S → ℝ
  | 0 => fun i j => if i = j then 1 else 0
  | n+1 => fun i j => ∑ l, power B n i l * B l j

def forward (D : Study S A) := power (behavior D.P D.π)

def backward (D : Study S A) (k : ℕ) (i j : S) : ℝ :=
  D.μ j * forward D k j i / D.μ i

def tied (D : Study S A) (k : ℕ) (i j : S) : Prop :=
  forward D k i = forward D k j ∧ backward D k i = backward D k j

def marginal (D : Study S A) (E : Kernel S Z) (x : Z) : ℝ :=
  ∑ i, D.μ i * E.p i x

def endpoint (D : Study S A) (E : Kernel S Z) (k : ℕ) (x y : Z) : ℝ :=
  ∑ i, ∑ j, D.μ i * forward D k i j * E.p i x * E.p j y

def score (D : Study S A) (E : Kernel S Z) (k : ℕ) : ℝ :=
  ∑ x, ∑ y, endpoint D E k x y *
    Real.log (endpoint D E k x y / (marginal D E x * marginal D E y))

def optimal (D : Study S A) (E : Kernel S Z) (k : ℕ) : Prop :=
  ∀ G : Kernel S Z, score D G k ≤ score D E k

def atLag : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [Fintype Z]
    (D : Study S A) (k : ℕ) (γ : ℝ),
    0 ≤ γ → γ < 1 → Fintype.card S ≤ Fintype.card Z →
      ((∀ E : Kernel S Z, optimal D E k → ∀ i j, E.p i = E.p j →
          ∀ r a, best D.P γ r i a = best D.P γ r j a) ↔
       (∀ i j, tied D k i j → ∀ a, (D.P a).p i = (D.P a).p j))

-- A maximizer at a shorter lag remains one at any longer lag.
def nesting : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Fintype A] [Fintype Z]
    (D : Study S A) (E : Kernel S Z) (k m : ℕ), k ≤ m →
    Fintype.card S ≤ Fintype.card Z → optimal D E k → optimal D E m

-- Past n-1 the entire set of maximizers has stabilized. The scores may vary.
def cutoff : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Fintype A] [Fintype Z]
    (D : Study S A) (E : Kernel S Z) (k : ℕ),
    Fintype.card S - 1 ≤ k → Fintype.card S ≤ Fintype.card Z →
      (optimal D E k ↔ optimal D E (Fintype.card S - 1))

end
end FrontierRL.Lag
namespace FrontierRL.Lag
noncomputable section
open Finset Predict Returns
open scoped Classical
variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]

def move (D : Study S A) : Kernel S S where
  p := behavior D.P D.π
  nonneg i j := sum_nonneg fun a _ => mul_nonneg (D.π.nonneg i a) ((D.P a).nonneg i j)
  total i := by
    unfold behavior
    rw [sum_comm]
    simp only [← mul_sum, Kernel.total, mul_one]

theorem plus (B : S → S → ℝ) (n m : ℕ) (i j : S) :
    power B (n+m) i j = ∑ l, power B n i l * power B m l j := by
  induction m generalizing j with
  | zero => simp [power]
  | succ m ih =>
    rw [← Nat.add_assoc,power]
    simp only [ih, sum_mul]
    rw [sum_comm]
    simp only [power, mul_sum, mul_assoc]

theorem stochastic (B : Kernel S S) (k : ℕ) (i : S) :
    ∑ j, power B.p k i j = 1 := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    simp only [power]
    rw [sum_comm]
    simp only [← mul_sum, B.total, mul_one, ih]

def stage (D : Study S A) (k : ℕ) : Pair S where
  K := {
    p := forward D k
    nonneg i j := by
      unfold forward
      induction k generalizing j with
      | zero => simp only [power]; split <;> norm_num
      | succ k ih => exact sum_nonneg fun s _ => mul_nonneg (ih s) ((move D).nonneg s j)
    total := stochastic (move D) k
  }
  μ := D.μ
  pos := D.pos
  prob := D.prob
  inv j := by
    unfold forward
    induction k generalizing j with
    | zero => simp [power]
    | succ k ih =>
      simp only [power, mul_sum]
      rw [sum_comm]
      simp only [← mul_assoc, ← sum_mul, ih]
      exact D.inv j

def reverse (D : Study S A) : Kernel S S where
  p i j := D.μ j * behavior D.P D.π j i / D.μ i
  nonneg i j := div_nonneg
    (mul_nonneg (D.pos j).le ((move D).nonneg j i)) (D.pos i).le
  total i := by
    simp only [div_eq_mul_inv, ← sum_mul,D.inv,mul_inv_cancel₀ (D.pos i).ne']

theorem backwards (D : Study S A) (k : ℕ) :
    backward D k = power (reverse D).p k := by
  induction k with
  | zero =>
    funext i j
    by_cases h : i = j
    · subst j
      simp [backward,forward,power,(D.pos i).ne']
    · simp [backward,forward,power,h,Ne.symm h]
  | succ k ih =>
    funext i j
    rw [power,← ih]
    unfold backward forward
    rw [Nat.add_comm,plus]
    simp [power,mul_sum,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro l _
    simp only [reverse]
    have hp := (D.pos l).ne'
    field_simp

theorem checkedAtLag : atLag := by
  intro S A Z _ _ _ _ _ D k γ hγ lt card
  exact checkedAllRewards S A Z (stage D k) D.P γ hγ lt card

theorem optimal_iff (D : Study S A) (E : Kernel S Z) (k : ℕ)
    (card : Fintype.card S ≤ Fintype.card Z) :
    optimal D E k ↔ ∀ i j, shares E i j → tied D k i j :=
  checkedOptimum S Z (stage D k) E card

theorem later (B : S → S → ℝ) (k m : ℕ) (i j : S) (le : k ≤ m)
    (h : power B k i = power B k j) : power B m i = power B m j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  funext y
  rw [plus,plus,h]

theorem checkedNesting : nesting := by
  intro S A Z _ _ _ D E k m le card
  rw [optimal_iff D E k card,optimal_iff D E m card]
  intro bestE i j shares
  have h := bestE i j shares
  unfold tied forward at h ⊢
  rw [backwards] at h ⊢
  exact ⟨later _ k m i j le h.1, later _ k m i j le h.2⟩

end
end FrontierRL.Lag
namespace FrontierRL.Lag
noncomputable section
open Finset Predict Returns
open scoped Classical
variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]

-- Eliminate one coordinate and the first column of a triangular pairing.
omit [Fintype S] in
theorem triangular (n : ℕ) (s : Finset S) (U V : ℕ → S → ℝ)
    (diag : ∀ i, i < n → ∑ x ∈ s, U i x * V i x ≠ 0)
    (below : ∀ i j, j < i → i < n → ∑ x ∈ s, U i x * V j x = 0) :
    n ≤ s.card := by
  induction n generalizing s U V with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨p,hp,nz⟩ := exists_ne_zero_of_sum_ne_zero (diag 0 (Nat.succ_pos _))
    have pos : V 0 p ≠ 0 := right_ne_zero_of_mul nz
    let c := fun j => V (j+1) p / V 0 p
    let W := fun j x => V (j+1) x - c j * V 0 x
    have reduce (i j : ℕ) (hi : i < n) :
        ∑ x ∈ s.erase p, U (i+1) x * W j x = ∑ x ∈ s, U (i+1) x * V (j+1) x := by
      have eq := add_sum_erase s (fun x => U (i+1) x * W j x) hp
      have null : W j p = 0 := by simp [W,c,pos]
      simp only [null,mul_zero,zero_add] at eq
      rw [eq]
      have base := below (i+1) 0 (Nat.succ_pos _) (Nat.succ_lt_succ hi)
      calc
        _ = (∑ x ∈ s, U (i+1) x * V (j+1) x) - c j * ∑ x ∈ s, U (i+1) x * V 0 x := by
          rw [mul_sum,← sum_sub_distrib]
          apply sum_congr rfl
          intro x _
          unfold W
          ring
        _ = _ := by rw [base,mul_zero,sub_zero]
    rw [← card_erase_add_one hp]
    apply Nat.succ_le_succ
    apply ih _ (fun i => U (i+1)) W
    · intro i hi
      rw [reduce i i hi]
      exact diag _ (Nat.succ_lt_succ hi)
    · intro i j lt hi
      rw [reduce i j hi]
      exact below _ _ (Nat.succ_lt_succ lt) (Nat.succ_lt_succ hi)

end
end FrontierRL.Lag
namespace FrontierRL.Lag
noncomputable section
open Finset Predict Returns
open scoped Classical
variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]

-- A row difference killed at step m+1, but still seen at m, consumes
-- m+1 dimensions in the hyperplane of vectors whose sum vanishes.
private theorem last (B : Kernel S S) (i j z : S) (m : ℕ)
    (diff : power B.p m i z ≠ power B.p m j z)
    (dead : power B.p (m+1) i = power B.p (m+1) j) :
    m + 2 ≤ Fintype.card S := by
  let U := fun a x => power B.p a i x - power B.p a j x
  let V := fun b x => power B.p (m-b) x z
  have pair (a b : ℕ) :
      ∑ x, U a x * V b x =
        power B.p (a+(m-b)) i z - power B.p (a+(m-b)) j z := by
    rw [plus,plus,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sub_mul _ _ _
  let U' : ℕ → S → ℝ := fun a => Nat.casesOn (motive := fun _ => S → ℝ) a (power B.p 0 i) U
  let V' : ℕ → S → ℝ := fun b => Nat.casesOn (motive := fun _ => S → ℝ) b (fun _ => 1) V
  apply triangular (m+2) univ U' V'
  · intro a ha
    cases a with
    | zero =>
      change ∑ x, power B.p 0 i x * 1 ≠ 0
      simp [stochastic B]
    | succ a =>
      change ∑ x, U a x * V a x ≠ 0
      rw [pair, Nat.add_sub_of_le (by omega : a ≤ m)]
      exact sub_ne_zero.mpr diff
  · intro a b lt ha
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero =>
        change ∑ x, U a x * 1 = 0
        simp only [U,mul_one,sum_sub_distrib,stochastic,sub_self]
      | succ b =>
        change ∑ x, U a x * V b x = 0
        rw [pair,later B.p (m+1) (a+(m-b)) i j (by omega) dead,sub_self]

private theorem byCutoff (B : Kernel S S) (i j : S) (k : ℕ)
    (eq : power B.p k i = power B.p k j) :
    power B.p (Fintype.card S - 1) i = power B.p (Fintype.card S - 1) j := by
  have ex : ∃ n, power B.p n i = power B.p n j := ⟨k,eq⟩
  have endEq := Nat.find_spec ex
  apply later _ (Nat.find ex) _ i j _ endEq
  cases e : Nat.find ex with
  | zero => exact Nat.zero_le _
  | succ m =>
    have before := Nat.find_min ex (show m < Nat.find ex by omega)
    obtain ⟨z,hz⟩ := Function.ne_iff.mp before
    rw [e] at endEq
    have bound := last B i j z m hz endEq
    omega

theorem checkedCutoff : cutoff := by
  intro S A Z _ _ _ D E k le card
  refine ⟨?_,checkedNesting S A Z D E _ k le card⟩
  rw [optimal_iff D E k card,optimal_iff D E _ card]
  intro bestE i j shares
  have h := bestE i j shares
  unfold tied forward at h ⊢
  rw [backwards] at h ⊢
  exact ⟨byCutoff (move D) i j k h.1, byCutoff (reverse D) i j k h.2⟩

end
end FrontierRL.Lag

-- Public target comparisons and axiom reports.
example : FrontierRL.Predict.optimum := FrontierRL.Predict.checkedOptimum
#print axioms FrontierRL.Predict.checkedOptimum
example : FrontierRL.Predict.fixedPoints := FrontierRL.Predict.checkedFixed
#print axioms FrontierRL.Predict.checkedFixed
example : FrontierRL.Predict.criterion := FrontierRL.Predict.checkedCriterion
#print axioms FrontierRL.Predict.checkedCriterion
example : FrontierRL.Returns.verification := FrontierRL.Returns.checkedVerification
#print axioms FrontierRL.Returns.checkedVerification
example : FrontierRL.Returns.allRewards := FrontierRL.Returns.checkedAllRewards
#print axioms FrontierRL.Returns.checkedAllRewards
example : FrontierRL.Lag.atLag := FrontierRL.Lag.checkedAtLag
#print axioms FrontierRL.Lag.checkedAtLag
example : FrontierRL.Lag.nesting := FrontierRL.Lag.checkedNesting
#print axioms FrontierRL.Lag.checkedNesting
example : FrontierRL.Lag.cutoff := FrontierRL.Lag.checkedCutoff
#print axioms FrontierRL.Lag.checkedCutoff

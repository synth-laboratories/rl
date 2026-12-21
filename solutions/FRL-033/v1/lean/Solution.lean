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
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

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

namespace FrontierRL.Inverse
noncomputable section
open Finset Predict Returns

abbrev Table (S Z : Type) := S → Z → ℝ
abbrev Law (S A : Type) := S → A → S → ℝ
abbrev Grid (S Z : Type) (n : ℕ) := S → Z → Fin (n + 2)

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]

-- A lag of t + 1 takes action a first, then follows the behavior for t steps.
def steps (P : A → Kernel S S) (b : Kernel S A) : ℕ → A → S → S → ℝ
  | 0, a, i, j => (P a).p i j
  | t + 1, a, i, j => ∑ k, ∑ c, steps P b t a i k * b.p k c * (P c).p k j

def data (P : A → Kernel S S) (b : Kernel S A) (μ : S → ℝ) (t : ℕ) : Law S A :=
  fun i a j => μ i * b.p i a * steps P b t a i j

-- X is the present code and Y the later code. The two draws are independent
-- conditional on their states, including when both states coincide.
def axy (L : Law S A) (a : A) (x y : Z) (K : Table S Z) : ℝ :=
  ∑ i, ∑ j, L i a j * K i x * K j y

def ax (L : Law S A) (a : A) (x : Z) (K : Table S Z) : ℝ :=
  ∑ y, axy L a x y K

def xy (L : Law S A) (x y : Z) (K : Table S Z) : ℝ :=
  ∑ a, axy L a x y K

def present (L : Law S A) (x : Z) (K : Table S Z) : ℝ :=
  ∑ a, ax L a x K

-- Conditional information in nats, by the four-entropy identity.
def h (t : ℝ) : ℝ := -(t * Real.log t)

def score (L : Law S A) (K : Table S Z) : ℝ :=
  (∑ a, ∑ x, h (ax L a x K)) + (∑ x, ∑ y, h (xy L x y K)) -
  (∑ x, h (present L x K)) - ∑ a, ∑ x, ∑ y, h (axy L a x y K)

def preserves (Z : Type) [Fintype Z] (P : A → Kernel S S) (γ : ℝ) (L : Law S A) : Prop :=
  ∀ E : Kernel S Z, (∀ D : Kernel S Z, score L D.p ≤ score L E.p) →
    ∀ i j, E.p i = E.p j → ∀ r a, best P γ r i a = best P γ r j a

-- For a cell mass p, transfer a linear term from one endpoint to the other.
-- The factor log 2 keeps rational inputs in the rational span of logs.
def term (p : Table S Z → ℝ) (X Y : Table S Z) : ℝ :=
  h (p X) + (2 * Real.log 2 * (1 + p (fun _ _ => 2))) * (p X - p Y)

def bound (L : Law S A) (X Y : Table S Z) : ℝ :=
  (∑ a, ∑ x, term (ax L a x) X Y) + (∑ x, ∑ y, term (xy L x y) X Y) -
  (∑ x, term (present L x) Y X) - ∑ a, ∑ x, ∑ y, term (axy L a x y) Y X

-- The integer resolution is n + 1. Feasibility only checks row sums.
variable {n : ℕ}

def lo (C : Grid S Z n) : Table S Z := fun i x => (C i x).val / ((n : ℝ) + 1)
def hi (C : Grid S Z n) : Table S Z := fun i x => lo C i x + 1 / ((n : ℝ) + 1)

def feasible (C : Grid S Z n) : Prop :=
  ∀ i, (∑ x, lo C i x) ≤ 1 ∧ 1 ≤ ∑ x, hi C i x

def clash (P : A → Kernel S S) (C : Grid S Z n) : Prop :=
  ∃ i j, C i = C j ∧ ∃ a, (P a).p i ≠ (P a).p j

def certificate (Z : Type) [Fintype Z] (P : A → Kernel S S) (L : Law S A) : Prop :=
  ∃ (n : ℕ) (C : Grid S Z n), feasible C ∧
    ∀ D : Grid S Z n, feasible D → clash P D →
      bound L (hi D) (lo D) < bound L (lo C) (hi C)

def enclosure : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Fintype A] [Fintype Z]
    (L : Law S A), (∀ i a j, 0 ≤ L i a j) →
    ∀ (n : ℕ) (C : Grid S Z n) (E : Kernel S Z), lo C ≤ E.p → E.p ≤ hi C →
      bound L (lo C) (hi C) ≤ score L E.p ∧ score L E.p ≤ bound L (hi C) (lo C)

def controlTest : Prop :=
  ∀ (S A : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : A → Kernel S S) (γ : ℝ), 0 ≤ γ → γ < 1 → ∀ i j,
    ((∀ r a, best P γ r i a = best P γ r j a) ↔ ∀ a, (P a).p i = (P a).p j)

def criterion : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    [Fintype Z] [Nonempty Z] (P : A → Kernel S S) (γ : ℝ), 0 ≤ γ → γ < 1 →
    ∀ L : Law S A, (∀ i a j, 0 ≤ L i a j) →
      (preserves Z P γ L ↔ certificate Z P L)

def lagCriterion : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    [Fintype Z] [Nonempty Z] (P : A → Kernel S S) (γ : ℝ), 0 ≤ γ → γ < 1 →
    ∀ (b : Kernel S A) (μ : S → ℝ), (∀ i, 0 ≤ μ i) → ∀ t : ℕ,
      (preserves Z P γ (data P b μ t) ↔ certificate Z P (data P b μ t))

end
end FrontierRL.Inverse
namespace FrontierRL.Inverse
noncomputable section
open Finset Predict Returns Filter Topology

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z] {n : ℕ}

-- Both directions of the bound hold at t = 0. This avoids any
-- positivity assumptions on the individual code or transition cells.
private theorem smallEntropy (t : ℝ) (ht : 0 ≤ t) :
    |t * Real.log t| ≤ 2 * Real.sqrt t + t^2 := by
  have hs := Real.sqrt_nonneg t
  have ht2 := sq_nonneg t
  apply abs_le.mpr
  constructor
  · rcases ht.eq_or_lt with e | pos
    · subst t
      simp
    have hp := Real.sqrt_pos_of_pos pos
    have g := mul_le_mul_of_nonneg_right
      (Real.log_le_self (inv_nonneg.mpr hs)) ht
    rw [Real.log_inv, Real.log_sqrt ht] at g
    have eq : (Real.sqrt t)⁻¹ * t = Real.sqrt t := by
      calc
        _ = (Real.sqrt t)⁻¹ * (Real.sqrt t)^2 := by rw [Real.sq_sqrt ht]
        _ = _ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    rw [eq] at g
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_self ht) ht]

private theorem hCont : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    change Tendsto h (𝓝 0) (𝓝 (h 0))
    have zero : h 0 = 0 := by simp [h]
    rw [zero, tendsto_zero_iff_abs_tendsto_zero]
    have lim : Continuous (fun x : ℝ => 2 * Real.sqrt |x| + |x|^2) := by
      fun_prop
    have lim0 : Tendsto (fun x : ℝ => 2 * Real.sqrt |x| + |x|^2) (𝓝 0) (𝓝 0) := by
      simpa using lim.tendsto 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim0
      (fun x => abs_nonneg _) ?_
    intro x
    simpa only [Function.comp_apply, h, abs_neg, abs_mul, abs_abs, Real.log_abs]
      using smallEntropy |x| (abs_nonneg x)
  · exact (continuousAt_id.mul (Real.continuousAt_log ht)).neg

-- The secant slope of t log t on [x,y] is at most 1 + log y.
private theorem secant {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) :
    y * Real.log y - x * Real.log x ≤ (1 + y) * (y - x) := by
  have hxy : (1 + Real.log y) * (y - x) ≤ (1 + y) * (y - x) :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.log_le_self (hx.trans le)))
      (sub_nonneg.mpr le)
  refine le_trans ?_ hxy
  rcases hx.eq_or_lt with e | pos
  · subst x
    linarith
  have q := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos (pos.trans_le le) pos)) hx
  rw [Real.log_div (pos.trans_le le).ne' pos.ne', sub_mul (y / x),
    div_mul_cancel₀ _ pos.ne'] at q
  linarith

private theorem factor : 1 ≤ 2 * Real.log 2 := by
  have e := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at e
  linarith

private structure Regular (p : Table S Z → ℝ) : Prop where
  cont : Continuous p
  nn : ∀ X, 0 ≤ X → 0 ≤ p X
  mono : ∀ X Y, 0 ≤ X → X ≤ Y → p X ≤ p Y

omit [Fintype S] [Fintype Z] in
private theorem sumRegular {I : Type} [Fintype I] (p : I → Table S Z → ℝ)
    (reg : ∀ i, Regular (p i)) : Regular (fun X => ∑ i, p i X) where
  cont := continuous_finset_sum _ fun i _ => (reg i).cont
  nn X hx := sum_nonneg fun i _ => (reg i).nn X hx
  mono X Y hx le := sum_le_sum fun i _ => (reg i).mono X Y hx le

variable {L : Law S A} (hl : ∀ i a j, 0 ≤ L i a j)

include hl in
omit [Fintype A] [Fintype Z] in
private theorem axyRegular (a : A) (x y : Z) : Regular (axy L a x y) := by
  unfold axy
  apply sumRegular
  intro i
  apply sumRegular
  intro j
  constructor
  · fun_prop
  · exact fun X hx => mul_nonneg (mul_nonneg (hl i a j) (hx i x)) (hx j y)
  · intro X Y hx le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le i x) (hl i a j)) (le j y)
      (hx j y) (mul_nonneg (hl i a j) ((hx.trans le) i x))

include hl in
omit [Fintype A] in
private theorem axRegular (a : A) (x : Z) : Regular (ax L a x) :=
  sumRegular _ (fun y => axyRegular hl a x y)

include hl in
omit [Fintype Z] in
private theorem xyRegular (x y : Z) : Regular (xy L x y) :=
  sumRegular _ (fun a => axyRegular hl a x y)

include hl in
private theorem presentRegular (x : Z) : Regular (present L x) :=
  sumRegular _ (fun a => axRegular hl a x)

omit [Fintype S] [Fintype Z] in
private theorem termMono {p : Table S Z → ℝ} (reg : Regular p)
    {X Y U V : Table S Z} (hx : 0 ≤ X) (xu : X ≤ U) (hu : U ≤ fun _ _ => 2)
    (hv : 0 ≤ V) (vy : V ≤ Y) : term p X Y ≤ term p U V := by
  have p0 := reg.nn X hx
  have px := reg.mono X U hx xu
  have py := reg.mono V Y hv vy
  have pt := reg.mono U _ (hx.trans xu) hu
  let b := 2 * Real.log 2 * (1 + p (fun _ _ => 2))
  have big : 1 + p U ≤ b := by
    have t := (p0.trans px).trans pt
    exact (add_le_add le_rfl pt).trans
      (le_mul_of_one_le_left (by linarith) factor)
  have gain := (secant p0 px).trans
    (mul_le_mul_of_nonneg_right big (sub_nonneg.mpr px))
  have cost := mul_le_mul_of_nonneg_left py (show 0 ≤ b by linarith)
  change -(p X * Real.log (p X)) + b * (p X - p Y) ≤
    -(p U * Real.log (p U)) + b * (p U - p V)
  linarith only [gain, cost]

omit [Fintype S] [Fintype Z] in
private theorem termCont {p : Table S Z → ℝ} (reg : Regular p)
    {T : Type} [TopologicalSpace T] {X Y : T → Table S Z} (u : Continuous X)
    (v : Continuous Y) : Continuous (fun t => term p (X t) (Y t)) := by
  unfold term
  exact ((hCont.comp reg.cont).comp u).add
    (continuous_const.mul ((reg.cont.comp u).sub (reg.cont.comp v)))

include hl in
private theorem boundCont :
    Continuous (fun T : Table S Z × Table S Z => bound L T.1 T.2) := by
  unfold bound
  refine Continuous.sub (Continuous.sub (Continuous.add ?_ ?_) ?_) ?_
  · exact continuous_finset_sum _ fun a _ =>
      continuous_finset_sum _ fun x _ => termCont (axRegular hl a x) continuous_fst continuous_snd
  · exact continuous_finset_sum _ fun x _ =>
      continuous_finset_sum _ fun y _ => termCont (xyRegular hl x y) continuous_fst continuous_snd
  · exact continuous_finset_sum _ fun x _ =>
      termCont (presentRegular hl x) continuous_snd continuous_fst
  · exact continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun x _ =>
      continuous_finset_sum _ fun y _ => termCont (axyRegular hl a x y) continuous_snd continuous_fst

include hl in
private theorem boundMono {X Y U V : Table S Z}
    (hx : 0 ≤ X) (xu : X ≤ U) (hu : U ≤ fun _ _ => 2)
    (hv : 0 ≤ V) (vy : V ≤ Y) (hy : Y ≤ fun _ _ => 2) :
    bound L X Y ≤ bound L U V := by
  unfold bound
  refine sub_le_sub (sub_le_sub (add_le_add ?_ ?_) ?_) ?_
  · exact sum_le_sum fun a _ => sum_le_sum fun x _ =>
      termMono (axRegular hl a x) hx xu hu hv vy
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      termMono (xyRegular hl x y) hx xu hu hv vy
  · exact sum_le_sum fun x _ => termMono (presentRegular hl x) hv vy hy hx xu
  · exact sum_le_sum fun a _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
      termMono (axyRegular hl a x y) hv vy hy hx xu

private theorem diagonal (L : Law S A) (X : Table S Z) :
    bound L X X = score L X := by simp [bound, term, score]

end
end FrontierRL.Inverse
namespace FrontierRL.Inverse
noncomputable section
open Finset Predict Returns Filter Topology

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z] {n : ℕ}

-- Work in the finite-dimensional space of real arrays. The extra upper
-- bounds make compactness explicit and are automatic for stochastic rows.
private def space (S Z : Type) [Fintype Z] : Set (Table S Z) :=
  Set.Icc 0 (fun _ _ => 1) ∩ ⋂ i, {K | ∑ x, K i x = 1}

omit [Fintype S] in
private theorem compactSpace : IsCompact (space S Z) := by
  refine isCompact_Icc.inter_right (isClosed_iInter (fun i => isClosed_eq ?_ continuous_const))
  exact continuous_finset_sum _ (fun x _ => (continuous_apply x).comp (continuous_apply i))

omit [Fintype S] in
private theorem kernelMem (E : Kernel S Z) : E.p ∈ space S Z := by
  refine ⟨⟨E.nonneg, ?_⟩, Set.mem_iInter.mpr E.total⟩
  intro i x
  change E.p i x ≤ 1
  exact (single_le_sum (f := E.p i) (fun y _ => E.nonneg i y) (mem_univ x)).trans_eq
    (E.total i)

private def toKernel (K : Table S Z) (hk : K ∈ space S Z) : Kernel S Z :=
  ⟨K, hk.1.1, by have eq := Set.mem_iInter.mp hk.2; exact eq⟩

omit [Fintype S] in
private theorem inhabitedSpace [Nonempty Z] : (space S Z).Nonempty := by
  classical
  let x := Classical.arbitrary Z
  let E : Kernel S Z :=
    ⟨fun _ y => if y = x then 1 else 0, by intro i y; dsimp; split <;> norm_num, by simp⟩
  exact ⟨_, kernelMem E⟩

omit [Fintype S] [Fintype Z] in
private theorem lower (C : Grid S Z n) : 0 ≤ lo C := by
  intro i x
  change 0 ≤ ((C i x).val : ℝ) / ((n : ℝ) + 1)
  positivity

omit [Fintype S] [Fintype Z] in
private theorem upper (C : Grid S Z n) : hi C ≤ fun _ _ => 2 := by
  intro i x
  have d : (0:ℝ) < n + 1 := by positivity
  have b : ((C i x).val : ℝ) ≤ n + 1 := by exact_mod_cast (Nat.le_of_lt_succ (C i x).isLt)
  have u : lo C i x ≤ 1 := (div_le_iff₀ d).mpr (by simpa using b)
  have w : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ d).mpr (by simp)
  change lo C i x + 1 / ((n : ℝ) + 1) ≤ 2
  linarith

private def box (n : ℕ) (E : Kernel S Z) : Grid S Z n := fun i x =>
  ⟨⌊E.p i x * ((n : ℝ) + 1)⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    have le : E.p i x ≤ 1 := (kernelMem E).1.2 i x
    simpa using mul_le_mul_of_nonneg_right le (show 0 ≤ (n:ℝ) + 1 by positivity)⟩

omit [Fintype S] in
private theorem within (n : ℕ) (E : Kernel S Z) :
    lo (box n E) ≤ E.p ∧ E.p ≤ hi (box n E) := by
  have d : (0:ℝ) < n + 1 := by positivity
  constructor
  · intro i x
    exact (div_le_iff₀ d).mpr (Nat.floor_le (mul_nonneg (E.nonneg i x) d.le))
  · intro i x
    unfold hi lo
    rw [← add_div]
    exact (le_div_iff₀ d).mpr (Nat.lt_floor_add_one _).le

omit [Fintype S] in
private theorem boxFeasible (n : ℕ) (E : Kernel S Z) : feasible (box n E) := by
  intro i
  obtain ⟨l,u⟩ := within n E
  exact ⟨(sum_le_sum fun x _ => l i x).trans_eq (E.total i),
    (E.total i).ge.trans (sum_le_sum fun x _ => u i x)⟩

omit [Fintype S] in
private theorem boxSame (n : ℕ) (E : Kernel S Z) (i j : S) (eq : E.p i = E.p j) :
    box n E i = box n E j := by
  funext x
  apply Fin.ext
  change ⌊E.p i x * ((n : ℝ) + 1)⌋₊ = ⌊E.p j x * ((n : ℝ) + 1)⌋₊
  rw [eq]

-- Complete any feasible box by sharing its missing mass equally. The rule
-- is the same on every row, so it preserves every forbidden equality.
private def fill (C : Grid S Z n) : Table S Z := fun i x =>
  lo C i x + (1 - ∑ y, lo C i y) / Fintype.card Z

variable [Nonempty Z] {C : Grid S Z n}

omit [Fintype S] in
private theorem fillTotal (C : Grid S Z n) : ∀ i, ∑ x, fill C i x = 1 := by
  intro i
  have nz : (Fintype.card Z : ℝ) ≠ 0 := by positivity
  unfold fill
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ nz]
  ring

omit [Fintype S] in
private theorem fillIn (hc : feasible C) : lo C ≤ fill C ∧ fill C ≤ hi C := by
  have nz : 0 < (Fintype.card Z : ℝ) := by positivity
  constructor
  · exact fun i x => le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hc i).1) nz.le)
  · intro i x
    have u := (hc i).2
    unfold hi at u
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at u
    exact add_le_add le_rfl ((div_le_iff₀ nz).mpr (by linarith))

private def pick (C : Grid S Z n) (hc : feasible C) : Kernel S Z :=
  ⟨fill C, (lower C).trans (fillIn hc).1, fillTotal C⟩

omit [Fintype S] in
private theorem pickSame (hc : feasible C) (i j : S) (eq : C i = C j) :
    (pick C hc).p i = (pick C hc).p j := by
  funext x
  change fill C i x = fill C j x
  unfold fill lo
  rw [eq]

end
end FrontierRL.Inverse
namespace FrontierRL.Inverse
noncomputable section
open Finset Predict Returns Filter Topology

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z] {n : ℕ}


private def badSet (Z : Type) [Fintype Z] (P : A → Kernel S S) : Set (Table S Z) :=
  space S Z ∩ {K | ∃ i j, K i = K j ∧ ∃ a, (P a).p i ≠ (P a).p j}

omit [Fintype A] in
private theorem badCompact (P : A → Kernel S S) : IsCompact (badSet Z P) := by
  classical
  unfold badSet
  apply compactSpace.inter_right
  simp only [Set.setOf_exists]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  by_cases hdiff : ∃ a, (P a).p i ≠ (P a).p j
  · simp only [hdiff, and_true]
    exact isClosed_eq (continuous_apply i) (continuous_apply j)
  · simp [hdiff]

-- The endpoints converge even when the chosen feasible encoders move
-- between boxes. This also applies along any strictly increasing subsequence.
omit [Fintype S] [Fintype Z] in
private theorem endpoints (f : ℕ → ℕ) (hf : StrictMono f)
    (C : ∀ n, Grid S Z (f n)) (K : ℕ → Table S Z)
    (l : ∀ n, lo (C n) ≤ K n) (u : ∀ n, K n ≤ hi (C n))
    {X : Table S Z} (lim : Tendsto K atTop (𝓝 X)) :
    Tendsto (fun n => lo (C n)) atTop (𝓝 X) ∧
    Tendsto (fun n => hi (C n)) atTop (𝓝 X) := by
  have small : Tendsto (fun n => 1 / ((f n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hf.tendsto_atTop
  have pt (i : S) (x : Z) : Tendsto (fun n => K n i x) atTop (𝓝 (X i x)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) x
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro x
    have below := (pt i x).sub small
    rw [sub_zero] at below
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le below (pt i x)
      (fun n => sub_le_iff_le_add.mpr (u n i x)) (fun n => l n i x)
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro x
    have above := (pt i x).add small
    rw [add_zero] at above
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (pt i x) above
      (fun n => u n i x) (fun n => add_le_add (l n i x) le_rfl)

end
end FrontierRL.Inverse
namespace FrontierRL.Inverse
noncomputable section
open Finset Predict Returns Filter Topology

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z] {n : ℕ}

theorem checkedEnclosure : enclosure := by
  intro S A Z _ _ _ L hl n C E l u
  rw [← diagonal]
  have a := lower C
  have b := upper C
  exact ⟨boundMono hl a l (u.trans b) (a.trans l) u b,
    boundMono hl (a.trans l) u b a l (u.trans b)⟩

private theorem scoreCont {L : Law S A} (hl : ∀ i a j, 0 ≤ L i a j) :
    Continuous (score (Z := Z) L) := by
  have eq : score (Z := Z) L = fun X => bound L X X := funext fun X => (diagonal L X).symm
  rw [eq]
  have d : Continuous (fun K : Table S Z => (K, K)) := continuous_id.prodMk continuous_id
  have hc := (boundCont (Z := Z) hl).comp d
  exact hc

private theorem boundLimit {L : Law S A} (hl : ∀ i a j, 0 ≤ L i a j)
    {U V : ℕ → Table S Z} {X : Table S Z}
    (u : Tendsto U atTop (𝓝 X)) (v : Tendsto V atTop (𝓝 X)) :
    Tendsto (fun n => bound L (U n) (V n)) atTop (𝓝 (score L X)) := by
  rw [← diagonal]
  have both := u.prodMk_nhds v
  have lim := ((boundCont (Z := Z) hl).tendsto (X, X)).comp both
  exact lim

theorem checkedControl : controlTest := by
  intro S A _ _ _ _ P γ hγ lt i j
  rw [← Predict.control P γ i j]
  constructor
  · intro h r v fix a
    obtain ⟨_,checks⟩ := checkedVerification S A P γ hγ lt r v fix
    rw [← (checks i a).1, ← (checks j a).1, h r a]
  · intro h r a
    obtain ⟨v,fix,_⟩ := checkedFixed S A P γ hγ lt r
    obtain ⟨_,checks⟩ := checkedVerification S A P γ hγ lt r v fix
    rw [(checks i a).1, (checks j a).1, h r v fix a]

-- A certificate rules out all bad maximizers, including exact ties.
variable [Nonempty S] [Nonempty A] [Nonempty Z]
    {P : A → Kernel S S} {γ : ℝ} {L : Law S A}

private theorem sufficient (hγ : 0 ≤ γ) (lt : γ < 1) (hl : ∀ i a j, 0 ≤ L i a j)
    (cert : certificate Z P L) : preserves Z P γ L := by
  obtain ⟨n,C,hc,better⟩ := cert
  intro E opt i j same
  apply (checkedControl S A P γ hγ lt i j).mpr
  intro a
  by_contra diff
  have fail : clash P (box n E) := ⟨i,j,boxSame n E i j same,a,diff⟩
  have sep := better (box n E) (boxFeasible n E) fail
  have enc := checkedEnclosure S A Z L hl n
  have bestLower := (enc C (pick C hc) (fillIn hc).1 (fillIn hc).2).1
  have bestUpper := (enc (box n E) E (within n E).1 (within n E).2).2
  exact (not_le_of_gt sep) ((bestLower.trans (opt (pick C hc))).trans bestUpper)

-- If no resolution certifies the property, a limiting bad channel ties
-- the global optimum. Closedness of the forbidden equalities is essential.
private theorem necessary (hγ : 0 ≤ γ) (lt : γ < 1) (hl : ∀ i a j, 0 ≤ L i a j)
    (good : preserves Z P γ L) : certificate Z P L := by
  classical
  obtain ⟨X,hx,mx⟩ := (compactSpace (S := S) (Z := Z)).exists_isMaxOn
    inhabitedSpace (scoreCont hl).continuousOn
  let E := toKernel X hx
  let C := fun n => box n E
  by_contra fail
  have against (n : ℕ) : ∃ D : Grid S Z n, feasible D ∧ clash P D ∧
      bound L (lo (C n)) (hi (C n)) ≤ bound L (hi D) (lo D) := by
    by_contra none
    apply fail
    refine ⟨n,C n,boxFeasible n E,?_⟩
    intro D hd bad
    exact lt_of_not_ge fun ge => none ⟨D,hd,bad,ge⟩
  choose D claims using against
  let T := fun n => pick (D n) (claims n).1
  let K := fun n => (T n).p
  have mem (n : ℕ) : K n ∈ badSet Z P := by
    obtain ⟨i,j,eq,conflict⟩ := (claims n).2.1
    exact ⟨kernelMem (T n),i,j,pickSame (claims n).1 i j eq,conflict⟩
  obtain ⟨Y,hy,f,hf,lim⟩ := (badCompact P).tendsto_subseq mem
  have floorLim := endpoints f hf (fun n => C (f n)) (fun _ => E.p)
    (fun n => (within (f n) E).1) (fun n => (within (f n) E).2) tendsto_const_nhds
  have badLim := endpoints f hf (fun n => D (f n)) (K ∘ f)
    (fun n => (fillIn (claims (f n)).1).1) (fun n => (fillIn (claims (f n)).1).2) lim
  have winner : score L X ≤ score L Y :=
    le_of_tendsto_of_tendsto (boundLimit hl floorLim.1 floorLim.2)
      (boundLimit hl badLim.2 badLim.1) (Eventually.of_forall fun n => (claims (f n)).2.2)
  let B := toKernel Y hy.1
  have opt : ∀ F : Kernel S Z, score L F.p ≤ score L B.p :=
    fun F => (mx (kernelMem F)).trans winner
  obtain ⟨i,j,eq,a,diff⟩ := hy.2
  exact diff ((checkedControl S A P γ hγ lt i j).mp (good B opt i j eq) a)

theorem checkedCriterion : criterion := by
  intro S A Z _ _ _ _ _ _ P γ hγ lt L hl
  exact ⟨necessary hγ lt hl, sufficient hγ lt hl⟩

omit [Nonempty S] [Nonempty A] in
private theorem stepNonneg (P : A → Kernel S S) (b : Kernel S A) (t : ℕ) :
    ∀ a i j, 0 ≤ steps P b t a i j := by
  induction t with
  | zero => exact fun a i j => (P a).nonneg i j
  | succ t ih =>
    intro a i j
    rw [steps]
    exact sum_nonneg fun k _ => sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (ih a i k) (b.nonneg k c)) ((P c).nonneg k j)

theorem checkedLag : lagCriterion := by
  intro S A Z _ _ _ _ _ _ P γ hγ lt b μ hm t
  exact checkedCriterion S A Z P γ hγ lt _ fun i a j =>
    mul_nonneg (mul_nonneg (hm i) (b.nonneg i a)) (stepNonneg P b t a i j)

end
end FrontierRL.Inverse
set_option autoImplicit false

namespace FrontierRL.Rectangles
noncomputable section
open Finset Predict Inverse

-- t is the lagged state kernel and w gives the posterior of the action
-- given the two endpoints. At t = 0 any probability row can be used.
structure Experiment (S A : Type) [Fintype S] [Fintype A] where
  μ : S → ℝ
  pos : ∀ i, 0 < μ i
  t : Kernel S S
  w : S → Kernel S A

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]

def joint (D : Experiment S A) : Law S A :=
  fun i a j => D.μ i * D.t.p i j * (D.w i).p j a

def prior (D : Experiment S A) (i : S) (a : A) : ℝ :=
  ∑ j, D.t.p i j * (D.w i).p j a

-- u bounds reciprocal prior probabilities from above. v and r bound
-- reciprocal posterior and transition probabilities from below.
structure Scales (D : Experiment S A) where
  u : A → ℝ
  v : A → ℝ
  r : S → ℝ
  up : ∀ a, 0 < u a
  vp : ∀ a, 0 < v a
  rp : ∀ j, 0 < r j
  priorBound : ∀ i a, 1 ≤ u a * prior D i a
  postBound : ∀ i j a, v a * (D.w i).p j a ≤ 1
  transBound : ∀ i j, r j * D.t.p i j ≤ 1

variable {D : Experiment S A}

def cost (s : Scales D) (i k : S) : ℝ :=
  ∑ a, s.u a * (prior D i a - prior D k a)^2

def gain (s : Scales D) (i k : S) : ℝ :=
  ∑ a, ∑ j, s.v a * s.r j * (D.t.p i j * D.t.p k j) *
    ((D.w i).p j a - (D.w k).p j a)^2

def dominates (s : Scales D) : Prop := ∀ i k, cost s i k ≤ gain s i k

-- A row merger creates one nonsingleton block. The test compares
-- action posteriors only on positive cells within each ordered rectangle.
def aligned (D : Experiment S A) (R : S → S → Prop) : Prop :=
  (∀ i k, R i k → prior D i = prior D k) ∧
  (∀ i k j l, R i k → R j l → 0 < D.t.p i j → 0 < D.t.p k l →
    (D.w i).p j = (D.w k).p l)

def merge (i k p q : S) : Prop := p = q ∨ p = i ∧ q = k ∨ p = k ∧ q = i

def screen (D : Experiment S A) (P : A → Kernel S S) : Prop :=
  ∀ i k, aligned D (merge i k) → ∀ a, (P a).p i = (P a).p k

def reference (D : Experiment S A) : ℝ :=
  (∑ a, ∑ i, ∑ j, joint D i a j * Real.log ((D.w i).p j a)) -
    ∑ a, ∑ i, D.μ i * (prior D i a * Real.log (prior D i a))

def weight (D : Experiment S A) (E : Kernel S Z) (x : Z) (i : S) : ℝ :=
  D.μ i * E.p i x

def penalty (s : Scales D) (E : Kernel S Z) : ℝ :=
  ∑ x, (∑ i, ∑ k, weight D E x i * weight D E x k * (gain s i k - cost s i k)) /
    (4 * ∑ i, weight D E x i)

-- No alphabet-size or pairwise dominance hypothesis for this bound.
def stability : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Fintype A] [Fintype Z] (D : Experiment S A)
    (s : Scales D) (E : Kernel S Z),
    penalty s E ≤ reference D - score (joint D) E.p

def optima : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Fintype A] [Fintype Z] (D : Experiment S A)
    (s : Scales D), dominates s → Fintype.card S ≤ Fintype.card Z →
    ∀ E : Kernel S Z, ((∀ F : Kernel S Z, score (joint D) F.p ≤ score (joint D) E.p) ↔
      aligned D (shares E))

def pairTest : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    [Fintype Z] (P : A → Kernel S S) (γ : ℝ), 0 ≤ γ → γ < 1 →
    ∀ (D : Experiment S A) (s : Scales D), dominates s → Fintype.card S ≤ Fintype.card Z →
      (preserves Z P γ (joint D) ↔ screen D P)

end
end FrontierRL.Rectangles
namespace FrontierRL.Rectangles
noncomputable section
open Finset Filter Topology Inverse
open Predict (Kernel shares tangent tangent_test slack aggregate same logSum)

-- These scalar bounds use only the logarithm inequality and bisection.
-- In particular the upper estimate is strict away from the diagonal.
private theorem secant {x y c C : ℝ} (px : 0 < x) (xy : x < y)
    (cy : c * y ≤ 1) (Cx : 1 ≤ C * x) :
    c * (y - x) ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x < C * (y - x) := by
  have py := px.trans xy
  have hi := mul_lt_mul_of_pos_right (Real.log_lt_sub_one_of_pos
    (div_pos py px) (by intro eq; exact xy.ne' ((div_eq_one_iff_eq px.ne').mp eq))) px
  have lo := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos px py)) py.le
  rw [Real.log_div py.ne' px.ne', sub_mul (y / x), div_mul_cancel₀ _ px.ne'] at hi
  rw [Real.log_div px.ne' py.ne', sub_mul (x / y), div_mul_cancel₀ _ py.ne'] at lo
  constructor
  · apply le_of_mul_le_mul_right _ py
    linarith only [lo, mul_le_mul_of_nonneg_right cy (sub_nonneg.mpr xy.le)]
  · apply lt_of_mul_lt_mul_right _ px.le
    linarith only [hi, mul_le_mul_of_nonneg_right Cx (sub_nonneg.mpr xy.le)]

private def interval (c C x : ℝ) : Prop := 0 < x ∧ c * x ≤ 1 ∧ 1 ≤ C * x

private theorem cross {x y c C : ℝ} (hx : interval c C x) (hy : interval c C y)
    (ne : x ≠ y) :
    c * (x-y)^2 ≤ (x-y) * (Real.log x - Real.log y) ∧
    (x-y) * (Real.log x - Real.log y) < C * (x-y)^2 := by
  rcases ne.lt_or_gt with lt | gt
  · obtain ⟨l,u⟩ := secant hx.1 lt hy.2.1 hx.2.2
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr lt.le)]
    · linarith only [mul_lt_mul_of_pos_left u (sub_pos.mpr lt)]
  · obtain ⟨l,u⟩ := secant hy.1 gt hx.2.1 hy.2.2
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr gt.le)]
    · linarith only [mul_lt_mul_of_pos_left u (sub_pos.mpr gt)]

private theorem middle {x y c C : ℝ} (hx : interval c C x) (hy : interval c C y) :
    interval c C ((x + y) / 2) := by
  exact ⟨by linarith [hx.1,hy.1],by linarith [hx.2.1,hy.2.1],by linarith [hx.2.2,hy.2.2]⟩

private theorem splitTangent (x y z : ℝ) :
    tangent x y = tangent x z + tangent z y + (x-z) * (Real.log z - Real.log y) := by
  unfold tangent
  ring

private theorem halves (n : ℕ) {x y c C : ℝ} (hx : interval c C x) (hy : interval c C y) :
    (1 - (1/2 : ℝ)^n) * c * (x-y)^2 ≤ 2 * tangent x y ∧
    2 * tangent x y ≤ (1 + (1/2 : ℝ)^n) * C * (x-y)^2 := by
  by_cases ne : x = y
  · subst x
    simp [tangent]
  induction n generalizing x y with
  | zero =>
    have lower := (tangent_test hx.1.le hy.1).1
    have upper := (tangent_test hy.1.le hx.1).1
    have mid := (cross hx hy ne).2
    unfold tangent at *
    constructor <;> norm_num <;> linarith only [lower,upper,mid]
  | succ n ih =>
    have h₁ : x ≠ (x+y)/2 := by intro eq; apply ne; linarith
    have h₂ : (x+y)/2 ≠ y := by intro eq; apply ne; linarith
    have hz := middle hx hy
    obtain ⟨ll,lu⟩ := ih hx hz h₁
    obtain ⟨rl,ru⟩ := ih hz hy h₂
    obtain ⟨cl,cu⟩ := cross hz hy h₂
    rw [pow_succ,splitTangent x y ((x+y)/2)]
    constructor
    · linarith only [ll,rl,cl]
    · linarith only [lu,ru,cu]

private theorem quadratic {x y c C : ℝ} (hx : interval c C x) (hy : interval c C y) :
    c * (x-y)^2 ≤ 2 * tangent x y ∧ 2 * tangent x y ≤ C * (x-y)^2 := by
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have low := ((one.sub small).mul_const c).mul_const ((x-y)^2)
  have high := ((one.add small).mul_const C).mul_const ((x-y)^2)
  rw [sub_zero, one_mul] at low
  rw [add_zero, one_mul] at high
  exact ⟨le_of_tendsto low (Eventually.of_forall fun n => (halves n hx hy).1),
    ge_of_tendsto high (Eventually.of_forall fun n => (halves n hx hy).2)⟩

private theorem priorTangent {x y C : ℝ} (px : 0 < x) (py : 0 < y)
    (hx : 1 ≤ C * x) (hy : 1 ≤ C * y) :
    2 * tangent x y ≤ C * (x-y)^2 ∧ (2 * tangent x y = C * (x-y)^2 → x = y) := by
  have ax : interval 0 C x := ⟨px,by simp,hx⟩
  have ay : interval 0 C y := ⟨py,by simp,hy⟩
  refine ⟨(quadratic ax ay).2,?_⟩
  intro eq
  by_contra ne
  have hz := middle ax ay
  have lu := (quadratic ax hz).2
  have ru := (quadratic hz ay).2
  have cu := (cross hz ay (by intro e; apply ne; linarith)).2
  rw [splitTangent x y ((x+y)/2)] at eq
  linarith only [eq,lu,ru,cu]

private theorem postTangent {x y c : ℝ} (px : 0 ≤ x) (py : 0 < y)
    (hx : c * x ≤ 1) (hy : c * y ≤ 1) :
    c * (x-y)^2 ≤ 2 * tangent x y := by
  rcases px.eq_or_lt with eq | pos
  · subst x
    unfold tangent
    linarith [mul_le_mul_of_nonneg_right hy py.le]
  let C := max x⁻¹ y⁻¹
  have l : 1 ≤ C * x := by
    simpa only [inv_mul_cancel₀ pos.ne'] using
      mul_le_mul_of_nonneg_right (show x⁻¹ ≤ C from le_max_left _ _) pos.le
  have r : 1 ≤ C * y := by
    simpa only [inv_mul_cancel₀ py.ne'] using
      mul_le_mul_of_nonneg_right (show y⁻¹ ≤ C from le_max_right _ _) py.le
  exact (quadratic (show interval c C x from ⟨pos,hx,l⟩) ⟨py,hy,r⟩).1

end
end FrontierRL.Rectangles
namespace FrontierRL.Rectangles
noncomputable section
open Finset Filter Topology Inverse
open Predict (Kernel shares tangent tangent_test slack aggregate same logSum)

variable {I : Type} [Fintype I]

private def total (w : I → ℝ) := ∑ i, w i
private def mean (w f : I → ℝ) := (∑ i, w i * f i) / total w
private def variance (w f : I → ℝ) (m : ℝ) := ∑ i, w i * (f i - m)^2
private def pairs (w f : I → ℝ) := ∑ i, ∑ k, w i * w k * (f i - f k)^2

private theorem spread (w f : I → ℝ) (m : ℝ) :
    pairs w f = 2 * (total w * variance w f m -
      (∑ i, w i * (f i - m))^2) := by
  calc
    _ = total w * variance w f m + variance w f m * total w -
        (∑ i, w i * (f i - m)) * (∑ k, w k * (f k - m)) -
        (∑ i, w i * (f i - m)) * (∑ k, w k * (f k - m)) := by
      unfold total variance pairs
      simp only [sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by ring

private theorem meanTotal (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    mean w f * total w = ∑ i, w i * f i := by
  by_cases zero : total w = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp zero
    rw [zero, mul_zero]
    exact (sum_eq_zero (fun i _ => by rw [hz i (mem_univ _),zero_mul])).symm
  exact div_mul_cancel₀ _ zero

private theorem centered (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    pairs w f = 2 * total w * variance w f (mean w f) := by
  have step : ∑ i, w i * (f i - mean w f) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mul_comm (∑ i, w i), ← show total w = ∑ i, w i from rfl, meanTotal w f hw, sub_self]
  rw [spread w f (mean w f),step]
  ring

private theorem slackSum (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    slack w f = ∑ i, w i * tangent (f i) (mean w f) := by
  have eq := meanTotal w f hw
  calc
    _ = (∑ i, w i * (f i * Real.log (f i))) -
        (∑ i, w i * f i) * Real.log (mean w f) +
        mean w f * total w - (∑ i, w i * f i) := by
      rw [eq, add_sub_cancel_right]
      rfl
    _ = _ := by
      unfold total
      rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold tangent
      ring

private theorem priorBound (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (pos : 0 < C) (hf : ∀ i, 1 ≤ C * f i) :
    4 * total w * slack w f ≤ C * pairs w f ∧
      (4 * total w * slack w f = C * pairs w f → same w f) := by
  have wt : 0 ≤ total w := sum_nonneg (fun i _ => hw i)
  rw [centered w f hw]
  rcases wt.eq_or_lt with zero | pw
  · rw [← zero]
    have all := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp zero.symm
    simp only [mul_zero,zero_mul,le_refl,true_and,true_implies]
    exact fun i _ hi _ => absurd hi (not_lt.mpr (all i (mem_univ _)).le)
  have fm : 1 ≤ C * mean w f := by
    apply le_of_mul_le_mul_right _ pw
    rw [one_mul, mul_assoc, meanTotal w f hw, mul_sum]
    exact sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (hf i) (hw i)]
  have positive {x : ℝ} (gx : 1 ≤ C * x) : 0 < x := by
    by_contra! neg
    linarith [mul_nonpos_of_nonneg_of_nonpos pos.le neg]
  have each (i : I) := priorTangent (positive (hf i)) (positive fm) (hf i) fm
  let gap := fun i => w i * (C * (f i - mean w f)^2 - 2 * tangent (f i) (mean w f))
  have nonneg (i : I) (_ : i ∈ univ) := mul_nonneg (hw i) (sub_nonneg.mpr (each i).1)
  have g : ∑ i, gap i = C * variance w f (mean w f) - 2 * slack w f := by
    rw [slackSum w f hw]
    unfold variance
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold gap; ring
  have h : 0 ≤ ∑ i, gap i := sum_nonneg nonneg
  refine ⟨?_, ?_⟩
  · rw [g] at h
    linarith only [mul_nonneg pw.le h]
  · intro eq
    have z : total w * (∑ i, gap i) = 0 := by rw [g]; linarith only [eq]
    have all := (sum_eq_zero_iff_of_nonneg nonneg).mp ((mul_eq_zero.mp z).resolve_left pw.ne')
    have constant (i : I) (hi : 0 < w i) : f i = mean w f := by
      apply (each i).2
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (all i (mem_univ _))).resolve_left hi.ne')).symm
    exact fun i j hi hj => (constant i hi).trans (constant j hj).symm

private theorem postBound (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i)
    {c : ℝ} (cap : ∀ i, c * f i ≤ 1) :
    c * variance w f (mean w f) ≤ 2 * slack w f := by
  have wt : 0 ≤ total w := sum_nonneg (fun i _ => hw i)
  have m : 0 ≤ mean w f := div_nonneg
    (sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))) wt
  rw [slackSum w f hw]
  unfold variance
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with zero | pw
  · simp [← zero]
  have tw : 0 < total w := sum_pos' (fun i _ => hw i) ⟨i,mem_univ _,pw⟩
  rcases m.eq_or_lt with z | pm
  · have empty := meanTotal w f hw
    rw [← z, zero_mul] at empty
    have zz := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (hf j))).mp
      empty.symm i (mem_univ _)
    have fi := (mul_eq_zero.mp zz).resolve_left pw.ne'
    simp [← z, fi, tangent]
  have fm : c * mean w f ≤ 1 := by
    apply le_of_mul_le_mul_right _ tw
    rw [one_mul, mul_assoc, meanTotal w f hw, mul_sum]
    exact sum_le_sum fun j _ => by
      linarith only [mul_le_mul_of_nonneg_left (cap j) (hw j)]
  have h := postTangent (hf i) pm (cap i) fm
  linarith only [mul_le_mul_of_nonneg_left h pw.le]

-- A common center may be worse than the conditional mean on a subfamily.
-- Use its squared error to dominate the within-subfamily contrasts.
private theorem anyCenter (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) {r t : ℝ}
    (pr : 0 ≤ r) (cap : r * total w ≤ t) (m : ℝ) :
    r * pairs w f ≤ 2 * t * variance w f m := by
  have v : 0 ≤ variance w f m := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  rw [spread w f m]
  linarith only [mul_nonneg pr (sq_nonneg (∑ i, w i * (f i - m))),
    mul_le_mul_of_nonneg_right cap v]

end
end FrontierRL.Rectangles
namespace FrontierRL.Rectangles
noncomputable section
open Finset Filter Topology Inverse
open Predict (Kernel shares tangent tangent_test slack aggregate same logSum)

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]
    (D : Experiment S A) (E : Kernel S Z)
private def col (x : Z) (j i : S) := weight D E x i * D.t.p i j
private def cells (x y : Z) (p : S × S) := col D E x p.2 p.1 * E.p p.2 y
private def posterior (a : A) (p : S × S) := (D.w p.1).p p.2 a
private def start (a : A) (i : S) := prior D i a
private def bonus (x : Z) (a : A) := slack (weight D E x) (start D a)
private def loss (x : Z) (a : A) := ∑ y, slack (cells D E x y) (posterior D a)

private theorem pn (i : S) (a : A) : 0 ≤ prior D i a :=
  sum_nonneg fun j _ => mul_nonneg (D.t.nonneg i j) ((D.w i).nonneg j a)

private theorem wn (x : Z) (i : S) : 0 ≤ weight D E x i :=
  mul_nonneg (D.pos i).le (E.nonneg i x)

private theorem totalWeight (x : Z) : 0 ≤ total (weight D E x) :=
  sum_nonneg fun i _ => wn D E x i

private theorem colN (x : Z) (j i : S) : 0 ≤ col D E x j i :=
  mul_nonneg (wn D E x i) (D.t.nonneg i j)

private theorem cellsN (x y : Z) (p : S × S) : 0 ≤ cells D E x y p :=
  mul_nonneg (colN D E x p.2 p.1) (E.nonneg _ _)

private theorem nonnegBonus (x : Z) (a : A) : 0 ≤ bonus D E x a :=
  (logSum _ _ (wn D E x) (fun i => pn D i a)).1

private theorem nonnegLoss (x : Z) (a : A) : 0 ≤ loss D E x a :=
  sum_nonneg fun y _ =>
    (logSum _ _ (cellsN D E x y) (fun p => (D.w p.1).nonneg p.2 a)).1

private def rowPost (a : A) (j i : S) := (D.w i).p j a

variable (s : Scales D)

private def lossScale (x : Z) (a : A) : ℝ :=
  ∑ j, s.v a * s.r j * pairs (col D E x j) (rowPost D a j)

private def bonusScale (x : Z) (a : A) : ℝ :=
  s.u a * pairs (weight D E x) (start D a)

private theorem oneCode (x y : Z) (a : A) :
    (∑ j, E.p j y * (s.v a * s.r j * pairs (col D E x j) (rowPost D a j))) ≤
      4 * total (weight D E x) * slack (cells D E x y) (posterior D a) := by
  let m := mean (cells D E x y) (posterior D a)
  let V := total (weight D E x)
  have cond (j : S) : s.r j * total (col D E x j) ≤ V := by
    unfold total
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold col
    linarith only [mul_le_mul_of_nonneg_left (s.transBound i j) (wn D E x i)]
  have full := postBound (cells D E x y) (posterior D a) (cellsN D E x y)
    (fun p => (D.w p.1).nonneg p.2 a) (fun p => s.postBound p.1 p.2 a)
  calc
    _ ≤ 2 * V * (s.v a * variance (cells D E x y) (posterior D a) m) := by
      unfold variance
      rw [Fintype.sum_prod_type, sum_comm (f := fun i j =>
        cells D E x y (i,j) * (posterior D a (i,j) - m)^2),mul_sum,mul_sum]
      apply sum_le_sum
      intro j _
      have b := anyCenter (col D E x j) (rowPost D a j) (colN D E x j) (s.rp j).le (cond j) m
      have eq : (∑ i, cells D E x y (i,j) * (posterior D a (i,j) - m)^2) =
          E.p j y * variance (col D E x j) (rowPost D a j) m := by
        unfold variance
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp only [cells,posterior,rowPost]
        ring
      rw [eq]
      linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (E.nonneg j y) (s.vp a).le)]
    _ ≤ _ := by
      have wt : 0 ≤ V := totalWeight D E x
      change s.v a * variance _ _ m ≤ _ at full
      change _ ≤ 4 * V * _
      linarith only [mul_le_mul_of_nonneg_left full wt]

private theorem lossIneq (x : Z) (a : A) :
    lossScale D E s x a ≤ 4 * total (weight D E x) * loss D E x a := by
  unfold loss
  rw [mul_sum]
  have step := sum_le_sum (s := univ) fun y _ => oneCode D E s x y a
  rw [sum_comm] at step
  simpa only [← sum_mul,E.total,one_mul] using step

private theorem bonusIneq (x : Z) (a : A) :
    4 * total (weight D E x) * bonus D E x a ≤ bonusScale D E s x a ∧
    (4 * total (weight D E x) * bonus D E x a = bonusScale D E s x a →
      same (weight D E x) (start D a)) :=
  priorBound _ _ (wn D E x) (s.up a) (fun i => s.priorBound i a)

end
end FrontierRL.Rectangles
namespace FrontierRL.Rectangles
noncomputable section
open Finset Filter Topology Inverse
open Predict (Kernel shares tangent tangent_test slack aggregate same logSum)

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]
    (D : Experiment S A) (E : Kernel S Z)
variable (s : Scales D)

private theorem exchange (w : S → ℝ) (g : S → S → A → ℝ) :
    (∑ i, ∑ k, w i * w k * (∑ a, g i k a)) =
      ∑ a, ∑ i, ∑ k, w i * w k * g i k a := by
  simp only [mul_sum]
  rw [sum_comm (f := fun a i => ∑ k, w i * w k * g i k a)]
  exact sum_congr rfl fun i _ => sum_comm

private theorem gainSum (x : Z) :
    (∑ i, ∑ k, weight D E x i * weight D E x k * gain s i k) =
      ∑ a, lossScale D E s x a := by
  unfold gain
  rw [exchange]
  apply sum_congr rfl
  intro a _
  unfold lossScale
  simp only [pairs,mul_sum]
  rw [sum_comm (f := fun j i => ∑ k, s.v a * s.r j *
    (col D E x j i * col D E x j k * (rowPost D a j i - rowPost D a j k)^2))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  unfold rowPost col
  ring

private theorem costSum (x : Z) :
    (∑ i, ∑ k, weight D E x i * weight D E x k * cost s i k) =
      ∑ a, bonusScale D E s x a := by
  unfold cost
  rw [exchange]
  apply sum_congr rfl
  intro a _
  unfold bonusScale pairs start
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

private def contrast (x : Z) :=
  ∑ i, ∑ k, weight D E x i * weight D E x k * (gain s i k - cost s i k)

private theorem contrastEq (x : Z) :
    contrast D E s x = (∑ a, lossScale D E s x a) - ∑ a, bonusScale D E s x a := by
  rw [← gainSum, ← costSum]
  simp only [contrast,mul_sub,sum_sub_distrib]

private def diff (x : Z) := (∑ a, loss D E x a) - ∑ a, bonus D E x a

private theorem zeroPrior {x : Z} (zero : total (weight D E x) = 0) (a : A) :
    same (weight D E x) (start D a) := by
  intro i _ hi _
  have bad := (sum_eq_zero_iff_of_nonneg (fun i _ => wn D E x i)).mp zero i (mem_univ _)
  exact False.elim (hi.ne' bad)

private theorem sameBonus (x : Z) (a : A) :
    bonus D E x a = 0 ↔ same (weight D E x) (start D a) :=
  (logSum _ _ (wn D E x) (fun i => pn D i a)).2

private theorem residual (x : Z) :
    contrast D E s x / (4 * total (weight D E x)) ≤ diff D E x := by
  rcases (totalWeight D E x).eq_or_lt with z | p
  · rw [← z,mul_zero,div_zero]
    unfold diff
    simp only [fun a => (sameBonus D E x a).mpr (zeroPrior D E z.symm a),sum_const_zero,
      sub_zero]
    exact sum_nonneg fun a _ => nonnegLoss D E x a
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [contrastEq, mul_comm, diff, mul_sub, mul_sum, mul_sum]
    exact sub_le_sub (sum_le_sum fun a _ => lossIneq D E s x a)
      (sum_le_sum fun a _ => (bonusIneq D E s x a).1)

private theorem positiveContrast (dom : dominates s) (x : Z) : 0 ≤ contrast D E s x :=
  sum_nonneg fun i _ => sum_nonneg fun k _ => mul_nonneg
    (mul_nonneg (wn D E x i) (wn D E x k)) (sub_nonneg.mpr (dom i k))

private theorem diffN (dom : dominates s) (x : Z) : 0 ≤ diff D E x :=
  (div_nonneg (positiveContrast D E s dom x)
    (mul_nonneg (by norm_num) (totalWeight D E x))).trans (residual D E s x)

private theorem noTrade (dom : dominates s) (x : Z) (tie : diff D E x = 0) :
    (∀ a, same (weight D E x) (start D a)) ∧ (∀ a, loss D E x a = 0) := by
  have eq := sub_eq_zero.mp tie
  have common (a : A) : same (weight D E x) (start D a) := by
    apply (bonusIneq D E s x a).2
    let g := fun b => bonusScale D E s x b - 4 * total (weight D E x) * bonus D E x b
    have nn (b : A) (_ : b ∈ univ) : 0 ≤ g b := sub_nonneg.mpr (bonusIneq D E s x b).1
    have small : ∑ b, g b ≤ 0 := by
      unfold g
      rw [sum_sub_distrib, ← mul_sum, ← eq, mul_sum]
      have h := positiveContrast D E s dom x
      rw [contrastEq] at h
      exact sub_nonpos.mpr ((sub_nonneg.mp h).trans
        (sum_le_sum fun b _ => lossIneq D E s x b))
    have all := (sum_eq_zero_iff_of_nonneg nn).mp (le_antisymm small (sum_nonneg nn))
    exact (sub_eq_zero.mp (all a (mem_univ _))).symm
  have zero : ∑ a, loss D E x a = 0 := eq.trans
    (sum_eq_zero fun a _ => (sameBonus D E x a).mpr (common a))
  exact ⟨common,fun a =>
    (sum_eq_zero_iff_of_nonneg (fun b _ => nonnegLoss D E x b)).mp zero a (mem_univ _)⟩

end
end FrontierRL.Rectangles
namespace FrontierRL.Rectangles
noncomputable section
open Finset Filter Topology Inverse
open Predict (Kernel shares tangent tangent_test slack aggregate same logSum)

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]
    (D : Experiment S A) (E : Kernel S Z)
-- Expand the two log-sum gaps into the four entropies used by the
-- unconditional certificate. All zero marginal cases are included.
private theorem entropySum {I : Type} [Fintype I] (w : I → ℝ) (f : A → I → ℝ)
    (p : A → ℝ) (z : ℝ) (hw : ∀ i, 0 ≤ w i) (num : ∀ a, (∑ i, w i * f a i) = p a)
    (den : total w = z) (prob : (∑ a, p a) = z) :
    (∑ a, aggregate w (f a)) = h z - ∑ a, h (p a) := by
  have split (a : A) : aggregate w (f a) = -h (p a) - p a * Real.log z := by
    unfold aggregate
    rw [num, ← show total w = ∑ i, w i from rfl, den]
    by_cases empty : z = 0
    · have all := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp (den.trans empty)
      have zero : p a = 0 :=
        (num a).symm.trans (sum_eq_zero fun i _ => by rw [all i (mem_univ _), zero_mul])
      simp [zero,h]
    by_cases impossible : p a = 0
    · simp [impossible,h]
    rw [Real.log_div impossible empty]
    unfold h
    ring
  simp only [split, sum_sub_distrib, sum_neg_distrib, ← sum_mul, prob]
  unfold h
  ring

private theorem numXY (x y : Z) (a : A) :
    (∑ p, cells D E x y p * posterior D a p) = axy (joint D) a x y E.p := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [cells,col,weight,posterior,joint]
  ring

private theorem denSum {I : Type} [Fintype I] (w : I → ℝ) (f : A → I → ℝ)
    (p : A → ℝ) (num : ∀ a, (∑ i, w i * f a i) = p a)
    (rows : ∀ i, ∑ a, f a i = 1) : total w = ∑ a, p a := by
  simp only [← num]
  rw [sum_comm]
  simp only [← mul_sum,rows,mul_one,total]

private theorem denXY (x y : Z) : total (cells D E x y) = xy (joint D) x y E.p :=
  denSum _ _ _ (numXY D E x y) (fun p => (D.w p.1).total p.2)

private theorem collapseY (x : Z) (p : S × S) :
    ∑ y, cells D E x y p = col D E x p.2 p.1 := by
  simp only [cells,← mul_sum,E.total,mul_one]

private theorem numX (x : Z) (a : A) :
    (∑ i, weight D E x i * start D a i) = ax (joint D) a x E.p := by
  unfold ax
  simp only [← numXY]
  rw [sum_comm]
  simp only [← sum_mul,collapseY]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [col, posterior, start, prior, mul_sum, mul_assoc]

private theorem denX (x : Z) : total (weight D E x) = present (joint D) x E.p := by
  refine denSum _ _ _ (numX D E x) ?_
  intro i
  unfold start prior
  rw [sum_comm]
  simp only [← mul_sum, Kernel.total, mul_one]

private theorem cellTotals (p : S × S) :
    ∑ x, ∑ y, cells D E x y p = D.μ p.1 * D.t.p p.1 p.2 := by
  simp only [collapseY, col, weight, ← sum_mul, ← mul_sum, Kernel.total, mul_one]

private theorem byCode (x y : Z) :
    (∑ a, aggregate (cells D E x y) (posterior D a)) =
    h (xy (joint D) x y E.p) - ∑ a, h (axy (joint D) a x y E.p) :=
  entropySum _ _ _ _ (cellsN D E x y) (numXY D E x y) (denXY D E x y) rfl

private theorem byStart (x : Z) :
    (∑ a, aggregate (weight D E x) (start D a)) =
    h (present (joint D) x E.p) - ∑ a, h (ax (joint D) a x E.p) :=
  entropySum _ _ _ _ (wn D E x) (numX D E x) (denX D E x) rfl

-- Collect the information gain from knowing the present state and the
-- information loss from observing only the two codes.
private theorem sumBonus :
    (∑ x, ∑ a, bonus D E x a) =
    (∑ a, ∑ i, D.μ i * (prior D i a * Real.log (prior D i a))) -
    ((∑ x, h (present (joint D) x E.p)) - ∑ a, ∑ x, h (ax (joint D) a x E.p)) := by
  simp only [bonus,slack,sum_sub_distrib,byStart]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    simp only [← sum_mul,weight,← mul_sum,E.total,mul_one,start]
  · rw [sum_comm (f := fun x a => h (ax (joint D) a x E.p))]

private theorem rotate {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℝ) : (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  rw [sum_comm (f := fun k i => ∑ j, f i j k)]
  exact sum_congr rfl fun i _ => sum_comm

private theorem sumCells (a : A) :
    (∑ x, ∑ y, ∑ p, cells D E x y p * (posterior D a p * Real.log (posterior D a p))) =
    ∑ i, ∑ j, joint D i a j * Real.log ((D.w i).p j a) := by
  rw [rotate]
  simp only [← sum_mul, cellTotals]
  rw [Fintype.sum_prod_type]
  simp only [joint,posterior,mul_assoc]

private theorem sumLoss :
    (∑ x, ∑ a, loss D E x a) =
    (∑ a, ∑ i, ∑ j, joint D i a j * Real.log ((D.w i).p j a)) -
    ((∑ x, ∑ y, h (xy (joint D) x y E.p)) -
      ∑ a, ∑ x, ∑ y, h (axy (joint D) a x y E.p)) := by
  have order (x : Z) : (∑ a, loss D E x a) =
      ∑ y, ∑ a, slack (cells D E x y) (posterior D a) := sum_comm
  simp only [order,slack,sum_sub_distrib,byCode]
  congr 1
  · rw [rotate]
    exact sum_congr rfl fun a _ => sumCells D E a
  · rw [rotate (fun x y a => h (axy (joint D) a x y E.p))]

end
end FrontierRL.Rectangles
namespace FrontierRL.Rectangles
noncomputable section
open Finset Filter Topology Inverse
open Predict (Kernel shares tangent tangent_test slack aggregate same logSum)

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]
    (D : Experiment S A) (E : Kernel S Z)
private theorem decomposition :
    reference D - score (joint D) E.p = ∑ x, diff D E x := by
  unfold diff
  rw [sum_sub_distrib, sumLoss, sumBonus]
  unfold reference score
  ring

theorem checkedStability : stability := by
  intro S A Z _ _ _ D s E
  rw [decomposition]
  exact sum_le_sum fun x _ => residual D E s x

private theorem noLoss (x : Z) (a : A) :
    loss D E x a = 0 ↔ ∀ y, same (cells D E x y) (posterior D a) := by
  have point (y : Z) :=
    logSum (cells D E x y) (posterior D a) (cellsN D E x y)
      (fun p => (D.w p.1).nonneg p.2 a)
  unfold loss
  rw [sum_eq_zero_iff_of_nonneg (fun y _ => (point y).1)]
  simp only [mem_univ, forall_const]
  exact forall_congr' fun y => (point y).2

private theorem positiveWeight (x : Z) (i : S) :
    0 < weight D E x i ↔ 0 < E.p i x :=
  mul_pos_iff_of_pos_left (D.pos i)

private theorem positiveCell (x y : Z) (p : S × S) :
    0 < cells D E x y p ↔ 0 < E.p p.1 x ∧ 0 < D.t.p p.1 p.2 ∧ 0 < E.p p.2 y := by
  unfold cells col
  have iffPos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 < u * v ↔ 0 < u ∧ 0 < v := by
    rw [mul_pos_iff]
    simp [not_lt.mpr hu, not_lt.mpr hv]
  rw [iffPos (mul_nonneg (wn D E x p.1) (D.t.nonneg p.1 p.2)) (E.nonneg p.2 y),
    iffPos (wn D E x p.1) (D.t.nonneg _ _), positiveWeight, and_assoc]

private theorem alignedIff :
    aligned D (shares E) ↔
      (∀ x a, same (weight D E x) (start D a)) ∧ (∀ x a, loss D E x a = 0) := by
  constructor
  · rintro ⟨pri,post⟩
    constructor
    · intro x a i k hi hk
      exact congrFun (pri i k ⟨x,(positiveWeight D E x i).mp hi,
        (positiveWeight D E x k).mp hk⟩) a
    · intro x a
      apply (noLoss D E x a).mpr
      intro y p q hp hq
      obtain ⟨i,t,j⟩ := (positiveCell D E x y p).mp hp
      obtain ⟨k,u,l⟩ := (positiveCell D E x y q).mp hq
      exact congrFun (post _ _ _ _ ⟨x,i,k⟩ ⟨y,j,l⟩ t u) a
  · rintro ⟨pri,post⟩
    constructor
    · rintro i k ⟨x,hi,hk⟩
      exact funext fun a => pri x a i k ((positiveWeight D E x i).mpr hi)
        ((positiveWeight D E x k).mpr hk)
    · rintro i k j l ⟨x,hi,hk⟩ ⟨y,hj,hl⟩ t u
      funext a
      exact (noLoss D E x a).mp (post x a) y (i,j) (k,l)
        ((positiveCell D E x y (i,j)).mpr ⟨hi,t,hj⟩)
        ((positiveCell D E x y (k,l)).mpr ⟨hk,u,hl⟩)

private theorem comparison (s : Scales D) (dom : dominates s) :
    score (joint D) E.p ≤ reference D ∧
    (score (joint D) E.p = reference D ↔ aligned D (shares E)) := by
  have point (x : Z) (_ : x ∈ univ) := diffN D E s dom x
  have nn := sum_nonneg (s := univ) point
  rw [← decomposition] at nn
  refine ⟨sub_nonneg.mp nn,?_⟩
  rw [eq_comm,← sub_eq_zero,decomposition,sum_eq_zero_iff_of_nonneg point, alignedIff]
  constructor
  · intro all
    have h (x : Z) := noTrade D E s dom x (all x (mem_univ _))
    exact ⟨fun x => (h x).1, fun x => (h x).2⟩
  · rintro ⟨b,l⟩ x _
    unfold diff
    rw [sum_eq_zero (fun a _ => l x a),
      sum_eq_zero (fun a _ => (sameBonus D E x a).mpr (b x a)), sub_self]

end
end FrontierRL.Rectangles
namespace FrontierRL.Rectangles
noncomputable section
open Finset Filter Topology Inverse
open Predict (Kernel shares tangent tangent_test slack aggregate same logSum)

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]
    (D : Experiment S A) (E : Kernel S Z)
private theorem refineRelation {R T : S → S → Prop} (h : aligned D T)
    (sub : ∀ i k, R i k → T i k) : aligned D R :=
  ⟨fun i k r => h.1 i k (sub i k r),
   fun i k j l r u => h.2 i k j l (sub i k r) (sub j l u)⟩

theorem checkedOptima : optima := by
  intro S A Z _ _ _ D s dom card E
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  have perfect : aligned D (shares (Predict.code f)) := by
    have step (i k : S) (h : shares (Predict.code f) i k) : i = k :=
      f.injective (Predict.commonCode f i k h)
    constructor
    · intro i k r
      rw [step i k r]
    · intro i k j l r u _ _
      rw [step i k r, step j l u]
  have reach := (comparison D (Predict.code f) s dom).2.mpr perfect
  rw [← (comparison D E s dom).2]
  constructor
  · intro opt
    exact le_antisymm (comparison D E s dom).1 (reach.ge.trans (opt (Predict.code f)))
  · intro eq F
    exact (comparison D F s dom).1.trans_eq eq.symm

-- The alphabet permits every partition merging one pair. Conversely,
-- equal rows force all the overlaps in that partition.
omit [Fintype S] in
private theorem together (i k : S) (eq : E.p i = E.p k) :
    ∀ p q, merge i k p q → shares E p q := by
  have witness (p q : S) (e : E.p p = E.p q) : shares E p q := by
    obtain ⟨x,hx⟩ := Predict.emits E p
    exact ⟨x,hx,by rw [← e]; exact hx⟩
  intro p q m
  apply witness
  rcases m with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact eq
  · exact eq.symm

private theorem collapse (card : Fintype.card S ≤ Fintype.card Z) (i k : S)
    (ok : aligned D (merge i k)) :
    ∃ B : Kernel S Z, B.p i = B.p k ∧ aligned D (shares B) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  let rep := fun t => if t = i then k else t
  let out := fun t => f (rep t)
  refine ⟨Predict.code out,Predict.code_eq out i k ?_,refineRelation D ok ?_⟩
  · by_cases e : k = i
    · rw [e]
    · simp [out,rep,e]
  · intro p q h
    have eq : rep p = rep q := f.injective (Predict.commonCode out p q h)
    by_cases u : p = i <;> by_cases v : q = i
    · exact Or.inl (u.trans v.symm)
    · simp only [rep,if_pos u,if_neg v] at eq
      exact Or.inr (Or.inl ⟨u,eq.symm⟩)
    · simp only [rep,if_neg u,if_pos v] at eq
      exact Or.inr (Or.inr ⟨eq,v⟩)
    · simp only [rep,if_neg u,if_neg v] at eq
      exact Or.inl eq

theorem checkedPairTest : pairTest := by
  intro S A Z _ _ _ _ _ P γ hγ lt D s dom card
  constructor
  · intro good i k ok
    obtain ⟨B,eq,fine⟩ := collapse D card i k ok
    have opt := (checkedOptima S A Z D s dom card B).mpr fine
    exact (checkedControl S A P γ hγ lt i k).mp (good B opt i k eq)
  · intro test E opt i k eq
    have ok := (checkedOptima S A Z D s dom card E).mp opt
    exact (checkedControl S A P γ hγ lt i k).mpr
      (test i k (refineRelation D ok (together E i k eq)))

end
end FrontierRL.Rectangles
set_option autoImplicit false

namespace FrontierRL.Affinity
noncomputable section
open Finset Inverse Rectangles
open Predict (Kernel)

def overlap {S Z : Type} [Fintype Z] (E : Kernel S Z) (i k : S) : ℝ :=
  ∑ x, Real.sqrt (E.p i x * E.p k x)

def overlapTest : Prop :=
  ∀ (S A Z : Type) [Fintype S] [Fintype A] [Fintype Z]
    (D : Experiment S A), (∑ i, D.μ i) = 1 → ∀ s : Scales D, dominates s →
    ∀ E : Kernel S Z,
    (∑ i, ∑ k, D.μ i * D.μ k * (gain s i k - cost s i k) * (overlap E i k)^2 / 4) ≤
      reference D - score (Rectangles.joint D) E.p

-- In the binary example the behavior matches the state with probability
-- 5/8. The next state is false with probability 7/10 on a match
-- and 1/6 on a mismatch. The initial state is fair.
def binaryLaw (i a j : Bool) : ℝ :=
  (1/2) * (if a = i then 5/8 else 3/8) *
    (if a = i then (if j then 3/10 else 7/10) else (if j then 5/6 else 1/6))

def binaryTest : Prop :=
  ∀ (Z : Type) [Fintype Z], 2 ≤ Fintype.card Z →
    ∃ B : Kernel Bool Z, ∀ E : Kernel Bool Z,
      (7/192) * (overlap E false true)^2 ≤ score binaryLaw B.p - score binaryLaw E.p

end
end FrontierRL.Affinity
namespace FrontierRL.Affinity
noncomputable section
open Finset Inverse Rectangles
open Predict (Kernel)

variable {S A Z : Type} [Fintype S] [Fintype A] [Fintype Z]

private def mass (D : Experiment S A) (E : Kernel S Z) (x : Z) := ∑ i, weight D E x i

private theorem cs (D : Experiment S A) (prob : (∑ i, D.μ i) = 1)
    (E : Kernel S Z) (i k : S) :
    (overlap E i k)^2 ≤ ∑ x, E.p i x * E.p k x / mass D E x := by
  have nn (x : Z) (p : S) (_ : p ∈ univ) : 0 ≤ weight D E x p :=
    mul_nonneg (D.pos p).le (E.nonneg p x)
  have pos (x : Z) (_ : x ∈ univ) : 0 ≤ mass D E x := sum_nonneg (nn x)
  have total : ∑ x, mass D E x = 1 := by
    unfold mass
    rw [sum_comm]
    simp only [weight,← mul_sum,E.total,mul_one,prob]
  let w := fun x => E.p i x * E.p k x
  have pw (x : Z) : 0 ≤ w x := mul_nonneg (E.nonneg i x) (E.nonneg k x)
  have identity (x : Z) (_ : x ∈ univ) :
      (Real.sqrt (w x))^2 = mass D E x * (w x / mass D E x) := by
    rw [Real.sq_sqrt (pw x)]
    by_cases zero : mass D E x = 0
    · have all := (sum_eq_zero_iff_of_nonneg (nn x)).mp zero
      have z := (mul_eq_zero.mp (all i (mem_univ _))).resolve_left (D.pos _).ne'
      simp [w,z,zero]
    rw [mul_div_cancel₀ _ zero]
  have step := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ pos
    (fun x hx => div_nonneg (pw x) (pos x hx)) identity
  rw [total,one_mul] at step
  exact step

private theorem singleBound (D : Experiment S A) (prob : (∑ i, D.μ i) = 1)
    (s : Scales D) (dom : dominates s) (E : Kernel S Z) (i k : S) :
    D.μ i * D.μ k * (gain s i k - cost s i k) * (overlap E i k)^2 / 4 ≤
    ∑ x, weight D E x i * weight D E x k * (gain s i k - cost s i k) / (4 * mass D E x) := by
  have nn := mul_nonneg (mul_nonneg (D.pos i).le (D.pos k).le) (sub_nonneg.mpr (dom i k))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cs D prob E i k) nn) (show (0 : ℝ) ≤ 4 by norm_num)).trans_eq ?_
  rw [mul_sum, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun x _ => by
    unfold weight
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem checkedOverlap : overlapTest := by
  intro S A Z _ _ _ D prob s dom E
  apply le_trans _ (checkedStability S A Z D s E)
  refine (sum_le_sum (fun i _ => sum_le_sum (fun k _ =>
    singleBound D prob s dom E i k))).trans_eq ?_
  rw [Rectangles.rotate]
  simp only [mass,penalty,div_eq_mul_inv, sum_mul]

-- Posterior match probabilities are 7/8 after false and 3/8 after true.
private def model : Experiment Bool Bool where
  μ _ := 1/2
  pos _ := by norm_num
  t := ⟨fun _ _ => 1/2, by intros; norm_num, by intro i; norm_num [Fintype.sum_bool]⟩
  w i :=
    ⟨fun j a => if a = i then (if j then 3/8 else 7/8) else (if j then 5/8 else 1/8),
      by intro j a; cases i <;> cases j <;> cases a <;> norm_num,
      by intro j; cases i <;> cases j <;> norm_num [Fintype.sum_bool]⟩

private def scales : Scales model where
  u _ := 8/3
  v _ := 1
  r _ := 2
  up _ := by norm_num
  vp _ := by norm_num
  rp _ := by norm_num
  priorBound := by
    intro i a
    cases i <;> cases a <;> norm_num [prior,model,Fintype.sum_bool]
  postBound := by
    intro i j a
    cases i <;> cases j <;> cases a <;> norm_num [model]
  transBound := by intros; norm_num [model]

private theorem agrees : Rectangles.joint model = binaryLaw := by
  funext i a j
  cases i <;> cases a <;> cases j <;> norm_num [Rectangles.joint,model,binaryLaw]

private theorem margin (i k : Bool) :
    gain scales i k - cost scales i k = if i = k then 0 else 7/24 := by
  cases i <;> cases k <;> norm_num [gain, cost, prior, scales, model, Fintype.sum_bool]

theorem checkedBinary : binaryTest := by
  intro Z _ card
  have dom : dominates scales := by
    intro i k
    apply sub_nonneg.mp
    rw [margin]
    split <;> norm_num
  have enough : Fintype.card Bool ≤ Fintype.card Z := by simpa using card
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enough
  let B := Predict.code f
  have perfect : aligned model (Predict.shares B) := by
    have step (i k : Bool) (h : Predict.shares B i k) : i = k :=
      f.injective (Predict.commonCode f i k h)
    constructor
    · intro i k r
      rw [step i k r]
    · intro i k j l r u _ _
      rw [step i k r, step j l u]
  have hit := (Rectangles.comparison model B scales dom).2.mpr perfect
  refine ⟨B,?_⟩
  intro E
  have prob : (∑ i, model.μ i) = 1 := by norm_num [model, Fintype.sum_bool]
  have bound := checkedOverlap Bool Bool Z model prob scales dom E
  have swap : overlap E true false = overlap E false true :=
    sum_congr rfl fun x _ => by rw [mul_comm]
  rw [← agrees, hit]
  apply le_trans _ bound
  simp only [Fintype.sum_bool,margin,swap]
  norm_num [model]
  linarith

end
end FrontierRL.Affinity

-- Public target comparisons and axiom reports.
example : FrontierRL.Inverse.enclosure := FrontierRL.Inverse.checkedEnclosure
#print axioms FrontierRL.Inverse.checkedEnclosure
example : FrontierRL.Inverse.controlTest := FrontierRL.Inverse.checkedControl
#print axioms FrontierRL.Inverse.checkedControl
example : FrontierRL.Inverse.criterion := FrontierRL.Inverse.checkedCriterion
#print axioms FrontierRL.Inverse.checkedCriterion
example : FrontierRL.Inverse.lagCriterion := FrontierRL.Inverse.checkedLag
#print axioms FrontierRL.Inverse.checkedLag
example : FrontierRL.Rectangles.stability := FrontierRL.Rectangles.checkedStability
#print axioms FrontierRL.Rectangles.checkedStability
example : FrontierRL.Rectangles.optima := FrontierRL.Rectangles.checkedOptima
#print axioms FrontierRL.Rectangles.checkedOptima
example : FrontierRL.Rectangles.pairTest := FrontierRL.Rectangles.checkedPairTest
#print axioms FrontierRL.Rectangles.checkedPairTest
example : FrontierRL.Affinity.overlapTest := FrontierRL.Affinity.checkedOverlap
#print axioms FrontierRL.Affinity.checkedOverlap
example : FrontierRL.Affinity.binaryTest := FrontierRL.Affinity.checkedBinary
#print axioms FrontierRL.Affinity.checkedBinary

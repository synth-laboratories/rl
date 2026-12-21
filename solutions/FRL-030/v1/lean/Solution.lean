import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace FrontierRL.Excursion

abbrev State := Fin 4
abbrev Policy := State → Bool
abbrev Value := State → ℝ

structure World where
  reward : State → Bool → ℝ
  next : State → Bool → State

noncomputable def step (m : World) (γ : ℝ) (v : Value) (s : State) (a : Bool) : ℝ :=
  m.reward s a + γ * v (m.next s a)

def Evaluates (m : World) (γ : ℝ) (π : Policy) (v : Value) : Prop :=
  ∀ s, v s = step m γ v s (π s)

-- Both values are taken immediately before sampling the next mode.
def Switches (m : World) (γ β lam : ℝ) (μ π : Policy) (u w : Value) : Prop :=
  let q := (1 - lam) * β
  (∀ s, u s = β * step m γ u s (π s) + (1-β) * step m γ w s (μ s)) ∧
  (∀ s, w s = q * step m γ u s (π s) + (1-q) * step m γ w s (μ s))

def Greedy (m : World) (γ : ℝ) (u : Value) (g : Policy) : Prop :=
  ∀ s a, step m γ u s a ≤ step m γ u s (g s)

-- Strict comparisons give a unique greedy action. Requiring both existence
-- and uniqueness of each value pair avoids relying on a selected fixed point.
def badUpdate : Prop :=
  ∀ (γ β lam : ℝ), 0 < γ → γ < 1 → 0 < β → β < 1 → 0 < lam → lam < 1 →
  ∃ (m : World) (μ π g : Policy) (v u w d : Value),
    Evaluates m γ μ v ∧ (∀ v', Evaluates m γ μ v' → v' = v) ∧
    (∀ s, v s ≤ step m γ v s (π s)) ∧
    Switches m γ β lam μ π u w ∧
    (∀ u' w', Switches m γ β lam μ π u' w' → u' = u ∧ w' = w) ∧
    (∀ s, v s ≤ u s) ∧
    Greedy m γ u g ∧ (∀ g', Greedy m γ u g' → g' = g) ∧
    Evaluates m γ g d ∧ (∀ d', Evaluates m γ g d' → d' = d) ∧
    (∃ s, d s < v s)

end FrontierRL.Excursion

namespace FrontierRL.Excursion
noncomputable section

-- Comparison by maximizing a signed difference. No assumption of iterative convergence.
private theorem maximumPrinciple {γ : ℝ} (hg : γ < 1) (f g : Value)
    (bound : ∀ d : ℝ, (∀ s, f s ≤ d) → (∀ s, g s ≤ d) →
      (∀ s, f s ≤ γ*d) ∧ (∀ s, g s ≤ γ*d)) :
    (∀ s, f s ≤ 0) ∧ (∀ s, g s ≤ 0) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ _⟩
  let d := max (f x) (g y)
  have a : ∀ s, f s ≤ d := fun s => le_trans (hx s (Finset.mem_univ _)) (le_max_left _ _)
  have b : ∀ s, g s ≤ d := fun s => le_trans (hy s (Finset.mem_univ _)) (le_max_right _ _)
  obtain ⟨ha,hb⟩ := bound d a b
  have hd : d ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge (max_le (ha x) (hb y))) (by nlinarith : γ*d < d)
  exact ⟨fun s => le_trans (a s) hd, fun s => le_trans (b s) hd⟩

private theorem compareValue {γ : ℝ} {m : World} {π : Policy} {v v' : Value}
    (lo : 0 < γ) (hi : γ < 1) (a : Evaluates m γ π v) (b : Evaluates m γ π v') :
    ∀ s, v s ≤ v' s := by
  have bound (d : ℝ) (h : ∀ s, v s - v' s ≤ d) (s : State) :
      v s - v' s ≤ γ*d := by
    rw [a s,b s]
    unfold step
    linarith only [mul_le_mul_of_nonneg_left (h (m.next s (π s))) lo.le]
  have e := maximumPrinciple hi (fun s => v s - v' s) (fun s => v s - v' s)
    (fun d h _ => ⟨bound d h, bound d h⟩)
  exact fun s => sub_nonpos.mp (e.1 s)

private theorem uniqueValue {γ : ℝ} {m : World} {π : Policy} {v : Value}
    (lo : 0 < γ) (hi : γ < 1) (a : Evaluates m γ π v) :
    ∀ v', Evaluates m γ π v' → v' = v := by
  intro v' b
  funext s
  exact le_antisymm (compareValue lo hi b a s) (compareValue lo hi a b s)

private theorem comparePair {γ β lam : ℝ} {m : World} {μ π : Policy} {u w u' w' : Value}
    (g0 : 0 < γ) (g1 : γ < 1) (b0 : 0 < β) (b1 : β < 1)
    (l0 : 0 < lam) (l1 : lam < 1)
    (a : Switches m γ β lam μ π u w) (b : Switches m γ β lam μ π u' w') :
    (∀ s, u s - u' s ≤ 0) ∧ (∀ s, w s - w' s ≤ 0) := by
  apply maximumPrinciple g1
  intro d hu hw
  have bd (s : State) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
      (p * step m γ u s (π s) + (1-p) * step m γ w s (μ s)) -
      (p * step m γ u' s (π s) + (1-p) * step m γ w' s (μ s)) ≤ γ*d := by
    have one := mul_le_mul_of_nonneg_left (hu (m.next s (π s))) (mul_nonneg p0 g0.le)
    have two := mul_le_mul_of_nonneg_left (hw (m.next s (μ s)))
      (mul_nonneg (sub_nonneg.mpr p1) g0.le)
    unfold step
    linarith only [one,two]
  constructor
  · intro s
    rw [a.1 s,b.1 s]
    exact bd s β b0.le b1.le
  · intro s
    rw [a.2 s,b.2 s]
    exact bd s _ (mul_nonneg (sub_nonneg.mpr l1.le) b0.le) (by nlinarith)

private def four {α : Type} (a b c d : α) (s : State) : α :=
  match s.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def base : Policy := fun _ => false
private def candidate : Policy := four false false true true
private def deploy : Policy := four true true false true

private def exampleWorld (K L R : ℝ) : World where
  reward := fun s a => if a then four (-L) R 0 K s else 0
  next := fun s a => if a then four 1 0 0 0 s else four 0 2 3 0 s

private theorem forced {γ : ℝ} {m : World} {u : Value} {g : Policy}
    (strict : ∀ s, step m γ u s (!(g s)) < step m γ u s (g s)) :
    Greedy m γ u g ∧ (∀ g', Greedy m γ u g' → g' = g) := by
  constructor
  · intro s a
    by_cases h : a = g s
    · exact le_of_eq (by rw [h])
    · have alt : ∀ a b : Bool, a ≠ b → a = !b := by decide
      rw [alt a (g s) h]
      exact (strict s).le
  · intro g' h
    funext s
    by_contra bad
    have alt : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have k := h s (g s)
    rw [alt _ _ bad] at k
    exact (strict s).not_ge k

-- Scaling the reward by a factor 3(1-γ²) removes all denominators from the witness.
theorem checkedBadUpdate : badUpdate := by
  intro γ β lam g0 g1 b0 b1 l0 l1
  let q := (1-lam)*β
  let a := γ^2 * q * (1-β)
  let b := a*(β-q)
  let z := 1-γ^2
  let K := 3*z
  let c := a*K
  let t := b*z
  let R := c + t
  let L := γ*(c+2*t)
  let D := -γ*b
  let m := exampleWorld K L R
  let v : Value := fun _ => 0
  let u : Value := four 0 (c+3*t) (γ*(1-β)*q*K) (β*K)
  let w : Value := four 0 (γ*(q*(γ*(1-β)*q*K)+(1-q)*(γ*(1-q)*q*K))) (γ*(1-q)*q*K) (q*K)
  let d : Value := four D (R + γ*D) (γ*(K+γ*D)) (K+γ*D)
  have qp : 0 < q := mul_pos (sub_pos.mpr l1) b0
  have dq : 0 < β-q := by unfold q; nlinarith
  have zp : 0 < z := by unfold z; nlinarith
  have ap : 0 < a := mul_pos (mul_pos (pow_pos g0 _) qp) (sub_pos.mpr b1)
  have bp : 0 < b := mul_pos ap dq
  have tp : 0 < t := mul_pos bp zp
  have kp : 0 < K := by unfold K; positivity
  have cp : 0 < c := mul_pos ap kp
  have ev : Evaluates m γ base v := by
    intro s
    simp [v, m, step, base, exampleWorld]
  have improve : ∀ s, v s ≤ step m γ v s (candidate s) := by
    intro s
    fin_cases s <;> norm_num [step, m, v, exampleWorld, candidate, four]
    exact kp.le
  have sw : Switches m γ β lam base candidate u w := by
    constructor <;> intro s <;> fin_cases s <;>
      norm_num [u,w,step,m,base,candidate,exampleWorld,four] <;>
      simp only [c, t, b, a, q, K, true_or] <;> ring
  have good : ∀ s, v s ≤ u s := by
    intro s
    fin_cases s <;> norm_num [v,u,four]
    · positivity
    · exact (mul_pos (mul_pos (mul_pos g0 (sub_pos.mpr b1)) qp) kp).le
    · positivity
  have strict : ∀ s, step m γ u s (!(deploy s)) < step m γ u s (deploy s) := by
    intro s
    fin_cases s <;> norm_num [step,m,exampleWorld,deploy,u,four]
    · unfold L
      nlinarith only [mul_pos g0 tp]
    · unfold R
      have ec : γ * (γ*(1-β)*q*K) = c := by unfold c a; ring
      linarith
    · positivity
    · exact kp
  obtain ⟨greedy, unique⟩ := forced strict
  have eg : Evaluates m γ deploy d := by
    intro s
    fin_cases s <;> norm_num [step,deploy,m,exampleWorld,d,four]
    unfold L R t z D
    ring
  refine ⟨m, base, candidate, deploy, v, u, w, d, ev, uniqueValue g0 g1 ev, improve,
    sw, ?_, good, greedy, unique, eg, uniqueValue g0 g1 eg, 0, ?_⟩
  · intro u' w' other
    obtain ⟨hu,hw⟩ := comparePair g0 g1 b0 b1 l0 l1 sw other
    obtain ⟨hu',hw'⟩ := comparePair g0 g1 b0 b1 l0 l1 other sw
    exact ⟨funext fun s => le_antisymm (sub_nonpos.mp (hu' s)) (sub_nonpos.mp (hu s)),
           funext fun s => le_antisymm (sub_nonpos.mp (hw' s)) (sub_nonpos.mp (hw s))⟩
  · change -γ*b < 0
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr g0) bp

end
end FrontierRL.Excursion
set_option autoImplicit false

namespace FrontierRL.Excursion

-- Target selection is now required to be greedy for the baseline.
-- Both greedy selections and all value functions must be unique.
def badIteration : Prop :=
  ∀ (γ β lam : ℝ), 0 < γ → γ < 1 → 0 < β → β < 1 → 0 < lam → lam < 1 →
  ∃ (m : World) (μ π g : Policy) (v u w d : Value),
    Evaluates m γ μ v ∧ (∀ v', Evaluates m γ μ v' → v' = v) ∧
    Greedy m γ v π ∧ (∀ π', Greedy m γ v π' → π' = π) ∧
    Switches m γ β lam μ π u w ∧
    (∀ u' w', Switches m γ β lam μ π u' w' → u' = u ∧ w' = w) ∧
    (∀ s, v s ≤ u s) ∧
    Greedy m γ u g ∧ (∀ g', Greedy m γ u g' → g' = g) ∧
    Evaluates m γ g d ∧ (∀ d', Evaluates m γ g d' → d' = d) ∧
    (∃ s, d s < v s)

end FrontierRL.Excursion
namespace FrontierRL.Excursion
noncomputable section

private def selected : Policy := four false true true true

private def iteratedWorld (K L R J : ℝ) : World where
  reward := fun s a => if a then four (-L) R J K s else 0
  next := fun s a => if a then four 1 0 0 0 s else four 0 2 3 0 s

-- The positive reward J forces the target to end the excursion at y.
-- R lies strictly between the two discounted continuations at y.
theorem checkedBadIteration : badIteration := by
  intro γ β lam g0 g1 b0 b1 l0 l1
  let q := (1-lam)*β
  let z := 1-γ^2
  let K := 8*z
  let J := 4*γ*q*z
  let Y := (2-β)*J
  let W := (2-q)*J
  let R := γ*(Y+W)/2
  let b := (1-β)*γ^2*q*(β-q)
  let L := γ*(R+b*z)
  let D := -γ*b
  let m := iteratedWorld K L R J
  let v : Value := fun _ => 0
  let u : Value := four 0 (R+2*b*z) Y (β*K)
  let w : Value := four 0 (q*R+(1-q)*γ*W) W (q*K)
  let d : Value := four D (R+γ*D) (γ*(K+γ*D)) (K+γ*D)
  have qp : 0 < q := mul_pos (sub_pos.mpr l1) b0
  have dq : 0 < β-q := by unfold q; nlinarith
  have zp : 0 < z := by unfold z; nlinarith
  have kp : 0 < K := by unfold K; positivity
  have jp : 0 < J := by unfold J; positivity
  have yp : 0 < Y := mul_pos (by linarith) jp
  have yw : Y < W := mul_lt_mul_of_pos_right (by linarith) jp
  have wp : 0 < W := yp.trans yw
  have rp : 0 < R := by unfold R; positivity
  have bp : 0 < b := by
    have hp : 0 < 1-β := by linarith
    unfold b
    positivity
  have lp : 0 < L := by unfold L; positivity
  have ev : Evaluates m γ base v := by
    intro s
    simp [v,m,step,base,iteratedWorld]
  have first : ∀ s, step m γ v s (!(selected s)) < step m γ v s (selected s) := by
    intro s
    fin_cases s <;> norm_num [step,m,iteratedWorld,selected,v,four]
    all_goals linarith
  have sw : Switches m γ β lam base selected u w := by
    constructor <;> intro s <;> fin_cases s <;>
      norm_num [u,w,step,m,base,selected,iteratedWorld,four] <;>
      simp only [R,Y,W,b,J,K,q,true_or] <;> ring
  have good : ∀ s, v s ≤ u s := by
    intro s
    fin_cases s <;> norm_num [v,u,four] <;> positivity
  have second : ∀ s, step m γ u s (!(deploy s)) < step m γ u s (deploy s) := by
    intro s
    fin_cases s <;> norm_num [step,m,iteratedWorld,deploy,u,four]
    · unfold L
      nlinarith only [mul_pos g0 (mul_pos bp zp)]
    · unfold R
      linarith only [mul_lt_mul_of_pos_left yw g0]
    · have h : q < 2*β := by linarith
      unfold J K
      linarith only [mul_lt_mul_of_pos_left h (mul_pos g0 zp)]
    · exact kp
  have eg : Evaluates m γ deploy d := by
    intro s
    fin_cases s <;> norm_num [step,deploy,m,iteratedWorld,d,four]
    unfold L z D
    ring
  refine ⟨m,base,selected,deploy,v,u,w,d,ev,uniqueValue g0 g1 ev,(forced first).1,
    (forced first).2,sw,?_,good,(forced second).1,(forced second).2,eg,
    uniqueValue g0 g1 eg,0,?_⟩
  · intro u' w' other
    obtain ⟨hu,hw⟩ := comparePair g0 g1 b0 b1 l0 l1 sw other
    obtain ⟨hu',hw'⟩ := comparePair g0 g1 b0 b1 l0 l1 other sw
    exact ⟨funext fun s => le_antisymm (sub_nonpos.mp (hu' s)) (sub_nonpos.mp (hu s)),
           funext fun s => le_antisymm (sub_nonpos.mp (hw' s)) (sub_nonpos.mp (hw s))⟩
  · change -γ*b < 0
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr g0) bp

end
end FrontierRL.Excursion

-- Public target comparisons and axiom reports.
example : FrontierRL.Excursion.badUpdate := FrontierRL.Excursion.checkedBadUpdate
#print axioms FrontierRL.Excursion.checkedBadUpdate
example : FrontierRL.Excursion.badIteration := FrontierRL.Excursion.checkedBadIteration
#print axioms FrontierRL.Excursion.checkedBadIteration

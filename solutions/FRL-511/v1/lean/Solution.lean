import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Robust511

open Finset
noncomputable section

def mix (ξ z x y : ℝ) := (ξ*x+z*y)/(ξ+z)

-- A Slater point repairs every affine row at once. The signed target can
-- range from -2H to 2H, hence the full 4H in the penalty.
theorem penalty {X I : Type} (objective : X → ℝ) (row : I → X → ℝ)
    (H ξ z B : ℝ) (x s y : X) (hH : 0 ≤ H) (hξ : 0 < ξ) (hz : 0 ≤ z)
    (hx : ∀ i, row i x ≤ z) (hs : ∀ i, row i s ≤ -ξ)
    (hm : ∀ i, row i y = mix ξ z (row i x) (row i s))
    (ho : objective y = mix ξ z (objective x) (objective s))
    (hr : objective x - objective s ≤ 4*H)
    (hb : ∀ a, (∀ i, row i a ≤ 0) → objective a ≤ B) :
    (∀ i, row i y ≤ 0) ∧ objective x - (4*H/ξ)*z ≤ B := by
  have ht : 0 < ξ+z := by linarith
  have hy : ∀ i, row i y ≤ 0 := by
    intro i
    rw [hm, mix, div_le_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_left (hx i) hξ.le, mul_le_mul_of_nonneg_left (hs i) hz]
  refine ⟨hy, le_trans ?_ (hb _ hy)⟩
  rw [ho, mix, le_div_iff₀ ht]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hξ.le hz),
    mul_nonneg hH (sq_nonneg z)]

-- A candidate row at the played point may miss the true maximum by τ.
-- Selecting the empirical maximizer with two errors of size 2τ costs 5τ.
theorem selection {g c a ce ae τ : ℝ} (h : g ≤ a+τ)
    (h1 : |ce-c| ≤ 2*τ) (h2 : |ae-a| ≤ 2*τ) (h3 : ae ≤ ce) :
    g-5*τ ≤ c := by
  linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]

theorem envelope {p p' g c c' μ τ : ℝ} (hμ : 0 ≤ μ)
    (ha : |p'-p| ≤ 2*τ) (hb : |c'-c| ≤ 2*τ) (hc : c ≤ g) :
    p-μ*g-2*(1+μ)*τ ≤ p'-μ*c' ∧
    (g-5*τ ≤ c → p'-μ*c' ≤ p-μ*g+(2+7*μ)*τ) := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  constructor
  · nlinarith
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h hμ]

-- Squared-distance inequality for a step whose squared projection error
-- in distance to a comparator is at most e.
theorem step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w v d y : E) (η e : ℝ) (hη : 0 ≤ η)
    (h : ‖v-y‖^2 ≤ ‖v-(w+η • d)‖^2 + e) :
    2*η*inner ℝ (v-w) d ≤ ‖v-w‖^2 - ‖v-y‖^2 + η^2*‖d‖^2 + e := by
  rw [← sub_sub, norm_sub_sq_real (v-w) (η • d), real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hη] at h
  linarith

theorem projection {E : Type} [NormedAddCommGroup E] (v u y : E)
    {e : ℝ} (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖u-y‖ ≤ e) :
    ‖v-y‖^2 ≤ ‖v-u‖^2 + 4*e := by
  have h1 : ‖v-y‖ + ‖v-u‖ ≤ 4 := by linarith [norm_sub_le v y,norm_sub_le v u]
  have h2 : ‖v-y‖ - ‖v-u‖ ≤ e := by
    have ht := (le_abs_self (‖v-y‖-‖v-u‖)).trans (abs_norm_sub_norm_le (v-y) (v-u))
    rw [sub_sub_sub_cancel_left] at ht
    exact ht.trans h
  linarith [mul_le_mul h2 h1 (by positivity) (show 0 ≤ e by linarith [norm_nonneg (u-y)])]

def average (n : ℕ) (l : ℕ → ℝ) := (∑ i ∈ range n, l i)/(n:ℝ)

-- Set n=m², R=H, η=1/(2(1+μ)m), budget=5H/m². Then
-- R+n*budget=6H ≤ η*n*ε. The comparators are fixed feasible optima.
theorem endpoint {n : ℕ} {R η budget ε B : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hR : R+n*budget ≤ η*n*ε)
    (E L U : ℕ → ℝ) (h0 : E 0 ≤ R) (hN : 0 ≤ E n)
    (hu : ∀ i ∈ range n, B-ε/2 ≤ U i)
    (hl : ∀ i ∈ range n, L i ≤ B+ε/2)
    (hstep : ∀ i ∈ range n, 2*η*(U i-L i)+(E (i+1)-E i) ≤ budget) :
    |average n L-B| ≤ ε := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 := sum_le_sum hu
  have h2 := sum_le_sum hl
  have h3 := sum_le_sum hstep
  rw [sum_const, card_range, nsmul_eq_mul] at h1 h2
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_range_sub, sum_const,
    card_range, nsmul_eq_mul] at h3
  rw [abs_le, average]
  constructor
  · have h4 : (n:ℝ)*(B-ε) ≤ ∑ i ∈ range n, L i := by
      apply le_of_mul_le_mul_left _ hη
      linarith [mul_le_mul_of_nonneg_left h1 hη.le]
    rw [le_sub_iff_add_le, le_div_iff₀ hn']
    linarith
  · have he : 0 ≤ ε := by
      by_contra! h
      have h4 : (n:ℝ)*(B-ε) ≤ ∑ i ∈ range n, L i := by
        apply le_of_mul_le_mul_left _ hη
        linarith [mul_le_mul_of_nonneg_left h1 hη.le]
      nlinarith
    rw [sub_le_iff_le_add, div_le_iff₀ hn']
    nlinarith

def center (upper negLower : ℝ) := (upper-negLower)/2
def radius (upper negLower : ℝ) := (upper+negLower)/2

theorem minimax {A : Set ℝ} {p q : ℝ} (hp : p ∈ A) (hq : -q ∈ A)
    (ha : ∀ x ∈ A, -q ≤ x ∧ x ≤ p) :
    (∀ x ∈ A, |center p q - x| ≤ radius p q) ∧
    ∀ y r : ℝ, (∀ x ∈ A, |y-x| ≤ r) → radius p q ≤ r := by
  constructor
  · intro x hx
    unfold center radius
    obtain ⟨hl,hu⟩ := ha x hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro y r hr
  unfold radius
  linarith [(abs_le.mp (hr p hp)).1,(abs_le.mp (hr (-q) hq)).2]

theorem recover {p q u v ε : ℝ} (h : -q ≤ p) (hu : |u-p| ≤ ε) (hv : |v-q| ≤ ε) :
    |max 0 (radius u v) - radius p q| ≤ ε ∧
    ∀ x, -q ≤ x → x ≤ p → |center u v - x| ≤ radius p q+ε := by
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  obtain ⟨h3,h4⟩ := abs_le.mp hv
  unfold center radius
  constructor
  · rcases le_total 0 ((u+v)/2) with h5 | h5
    · rw [max_eq_right h5,abs_le]
      constructor <;> linarith
    rw [max_eq_left h5,abs_le]
    constructor <;> linarith
  intro x hx hx'
  rw [abs_le]
  constructor <;> linarith

-- The reusable exploration calculation appears below.
end


example : ∀ {X I : Type} (objective : X → ℝ) (row : I → X → ℝ) (H ξ z B : ℝ) (x s y : X), 0 ≤ H → 0 < ξ → 0 ≤ z → (∀ i, row i x ≤ z) → (∀ i, row i s ≤ -ξ) → (∀ i, row i y = mix ξ z (row i x) (row i s)) → objective y = mix ξ z (objective x) (objective s) → objective x - objective s ≤ 4*H → (∀ a, (∀ i, row i a ≤ 0) → objective a ≤ B) → (∀ i, row i y ≤ 0) ∧ objective x - (4*H/ξ)*z ≤ B := FrontierRL.Robust511.penalty
#print axioms FrontierRL.Robust511.penalty
example : ∀ {g c a ce ae τ : ℝ}, g ≤ a+τ → |ce-c| ≤ 2*τ → |ae-a| ≤ 2*τ → ae ≤ ce → g-5*τ ≤ c := FrontierRL.Robust511.selection
#print axioms FrontierRL.Robust511.selection
example : ∀ {p p' g c c' μ τ : ℝ}, 0 ≤ μ → |p'-p| ≤ 2*τ → |c'-c| ≤ 2*τ → c ≤ g → p-μ*g-2*(1+μ)*τ ≤ p'-μ*c' ∧ (g-5*τ ≤ c → p'-μ*c' ≤ p-μ*g+(2+7*μ)*τ) := FrontierRL.Robust511.envelope
#print axioms FrontierRL.Robust511.envelope
example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w v d y : E) (η e : ℝ), 0 ≤ η → ‖v-y‖^2 ≤ ‖v-(w+η • d)‖^2 + e → 2*η*inner ℝ (v-w) d ≤ ‖v-w‖^2 - ‖v-y‖^2 + η^2*‖d‖^2 + e := FrontierRL.Robust511.step
#print axioms FrontierRL.Robust511.step
example : ∀ {E : Type} [NormedAddCommGroup E] (v u y : E) {e : ℝ}, ‖v‖ ≤ 1 → ‖u‖ ≤ 1 → ‖y‖ ≤ 1 → ‖u-y‖ ≤ e → ‖v-y‖^2 ≤ ‖v-u‖^2 + 4*e := FrontierRL.Robust511.projection
#print axioms FrontierRL.Robust511.projection
example : ∀ {n : ℕ} {R η budget ε B : ℝ}, 0 < n → 0 < η → R+n*budget ≤ η*n*ε → ∀ E L U : ℕ → ℝ, E 0 ≤ R → 0 ≤ E n → (∀ i ∈ range n, B-ε/2 ≤ U i) → (∀ i ∈ range n, L i ≤ B+ε/2) → (∀ i ∈ range n, 2*η*(U i-L i)+(E (i+1)-E i) ≤ budget) → |average n L-B| ≤ ε := FrontierRL.Robust511.endpoint
#print axioms FrontierRL.Robust511.endpoint
example : ∀ {A : Set ℝ} {p q : ℝ}, p ∈ A → -q ∈ A → (∀ x ∈ A, -q ≤ x ∧ x ≤ p) → (∀ x ∈ A, |center p q - x| ≤ radius p q) ∧ ∀ y r : ℝ, (∀ x ∈ A, |y-x| ≤ r) → radius p q ≤ r := FrontierRL.Robust511.minimax
#print axioms FrontierRL.Robust511.minimax
example : ∀ {p q u v ε : ℝ}, -q ≤ p → |u-p| ≤ ε → |v-q| ≤ ε → |max 0 (radius u v) - radius p q| ≤ ε ∧ ∀ x, -q ≤ x → x ≤ p → |center u v - x| ≤ radius p q+ε := FrontierRL.Robust511.recover
#print axioms FrontierRL.Robust511.recover
end FrontierRL.Robust511

namespace FrontierRL.Robust511
open Finset Real

noncomputable section

-- A move kernel and its induced state laws. A Markov projection also describes
-- the marginal laws of a history-dependent competitor.
variable {S A : Type} [Fintype S] [Fintype A] {n : ℕ} {s₀ : S}
variable {P : ℕ → S → A → S → ℝ}
abbrev QFun (S A : Type) := ℕ → S → A → ℝ

structure Flow (n : ℕ) (s₀ : S) (P : ℕ → S → A → S → ℝ) where
  state : ℕ → S → ℝ
  policy : ℕ → S → A → ℝ
  sp : ∀ h s, 0 ≤ state h s
  pp : ∀ h s a, 0 ≤ policy h s a
  sm : ∀ h, ∑ s, state h s = 1
  pm : ∀ h s, ∑ a, policy h s a = 1
  start : ∀ v : S → ℝ, ∑ s, state 0 s * v s = v s₀
  flow : ∀ h < n, ∀ y, state (h+1) y = ∑ s, state h s * ∑ a, policy h s a * P h s a y

def stage (x : Flow n s₀ P) (r : QFun S A) (h : ℕ) :=
  ∑ s, x.state h s * ∑ a, x.policy h s a * r h s a

def J (x : Flow n s₀ P) (r : QFun S A) := ∑ h ∈ range n, stage x r h

def val (x : Flow n s₀ P) (V : ℕ → S → ℝ) (h : ℕ) := ∑ s, x.state h s * V h s

def backup (P : ℕ → S → A → S → ℝ) (V : ℕ → S → ℝ) (h : ℕ) (s : S) (a : A) :=
  ∑ y, P h s a y * V (h+1) y

def excess (P : ℕ → S → A → S → ℝ) (V : ℕ → S → ℝ) (r : QFun S A) : QFun S A :=
  fun h s a => r h s a + backup P V h s a - V h s

lemma next_state (x : Flow n s₀ P) (V : ℕ → S → ℝ) {h : ℕ} (hh : h < n) :
    stage x (backup P V) h = val x V (h+1) := by
  unfold stage backup val
  simp_rw [x.flow h hh,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (f := fun y s => ∑ a, x.state h s * (x.policy h s a *
    (P h s a y * V (h + 1) y)))]
  refine sum_congr rfl ?_
  intro s _
  rw [sum_comm]

lemma single_excess (x : Flow n s₀ P) (V : ℕ → S → ℝ) (r : QFun S A)
    {h : ℕ} (hh : h < n) :
    stage x (excess P V r) h = stage x r h + (val x V (h+1) - val x V h) := by
  rw [← next_state x V hh]
  unfold stage excess val
  have hv (s : S) : ∑ a, x.policy h s a * V h s = V h s := by rw [← sum_mul,x.pm,one_mul]
  simp_rw [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,hv,mul_sub,mul_add,sum_sub_distrib,
    sum_add_distrib]
  rw [← add_sub_assoc]

theorem telescope (x : Flow n s₀ P) (V : ℕ → S → ℝ) (r : QFun S A)
    (hend : ∀ s, V n s = 0) : J x (excess P V r) = J x r - V 0 s₀ := by
  have e1 : val x V n = 0 := by simp [val,hend]
  have e0 : val x V 0 = V 0 s₀ := x.start _
  unfold J
  rw [sum_congr rfl (fun h h' => single_excess x V r (mem_range.mp h')),
    sum_add_distrib, sum_range_sub, e1, e0]
  ring

lemma stage_mono (x : Flow n s₀ P) (r b : QFun S A) {h : ℕ}
    (he : ∀ s a, 0 < x.policy h s a → r h s a ≤ b h s a) :
    stage x r h ≤ stage x b h := by
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (x.sp h s)
  refine sum_le_sum ?_
  intro a _
  rcases (x.pp h s a).eq_or_lt with ha|ha
  · rw [← ha,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (he s a ha) ha.le

lemma J_mono (x : Flow n s₀ P) (r b : QFun S A)
    (he : ∀ h < n, ∀ s a, 0 < x.policy h s a → r h s a ≤ b h s a) :
    J x r ≤ J x b := sum_le_sum (fun h hh => stage_mono x r b (he h (mem_range.mp hh)))

lemma J_affine (x : Flow n s₀ P) (r : QFun S A) (u v : ℝ) :
    J x (fun h s a => u * r h s a + v) = u * J x r + n * v := by
  have hs (h : ℕ) : stage x (fun h s a => u * r h s a + v) h = u * stage x r h + v := by
    have h1 (s : S) :
        ∑ a, x.policy h s a * (u * r h s a + v) =
          u * (∑ a, x.policy h s a * r h s a) + v := by
      simp_rw [mul_add,mul_left_comm (x.policy h s _) u,sum_add_distrib,← mul_sum,← sum_mul,
        x.pm,one_mul]
    unfold stage
    simp_rw [h1,mul_add,mul_left_comm (x.state h _) u,sum_add_distrib,← mul_sum,← sum_mul,
      x.sm,one_mul]
  unfold J
  simp_rw [hs,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]

-- The planning and evaluation errors are in the same occupancy metric.
theorem policy_gap (x y : Flow n s₀ P) (V : ℕ → S → ℝ) (r b : QFun S A)
    (hend : ∀ s, V n s = 0) (ρ ℓ : ℝ)
    (hx : J x b ≤ ρ) (hy : J y b ≤ ρ)
    (hi : ∀ h < n, ∀ s a, excess P V r h s a ≤ b h s a)
    (hp : ∀ h < n, ∀ s a, 0 < y.policy h s a → -b h s a - ℓ ≤ excess P V r h s a) :
    J x r - J y r ≤ 2*ρ+n*ℓ := by
  have h1 := J_mono x (excess P V r) b fun h hh s a _ => hi h hh s a
  have h2 := J_mono y (fun h s a => (-1) * b h s a + (-ℓ)) (excess P V r) (by
    intro h hh s a ha
    linarith [hp h hh s a ha])
  rw [telescope x V r hend] at h1
  rw [J_affine, telescope y V r hend] at h2
  linarith

theorem evaluate (x : Flow n s₀ P) (V : ℕ → S → ℝ) (r b : QFun S A)
    (hend : ∀ s, V n s = 0) (ρ : ℝ) (hx : J x b ≤ ρ)
    (hi : ∀ h < n, ∀ s, |∑ a, x.policy h s a * excess P V r h s a| ≤
      ∑ a, x.policy h s a * b h s a) :
    |J x r - V 0 s₀| ≤ ρ := by
  rw [← telescope x V r hend]
  apply le_trans _ hx
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro h hh
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro s _
  rw [abs_mul, abs_of_nonneg (x.sp _ _)]
  exact mul_le_mul_of_nonneg_left (hi h (mem_range.mp hh) s) (x.sp h s)


-- Greedy optimism and the simultaneous uncertainty budget.
theorem exploration (x y : Flow n s₀ P) (V : ℕ → S → ℝ) (f z : QFun S A)
    (hend : ∀ s, V n s = 0) (c ζ : ℝ)
    (hi : ∀ h < n, ∀ s a, excess P V f h s a ≤ 0)
    (hg : ∀ h < n, ∀ s a, 0 < y.policy h s a → -2*(c+ζ*z h s a) ≤ excess P V f h s a)
    (hf : ∀ h < n, ∀ s a, f h s a ≤ c+ζ*z h s a) :
    J x f ≤ 3*(n*c + ζ * J y z) := by
  have h1 := J_mono x (excess P V f) (fun h s a => (0:ℝ) * z h s a + 0) (by
    intro h hh s a _
    linarith [hi h hh s a])
  have h2 := J_mono y (fun h s a => (-2*ζ)*z h s a + (-2*c)) (excess P V f) (by
    intro h hh s a ha
    linarith [hg h hh s a ha])
  have h3 := J_mono y f (fun h s a => ζ * z h s a + c) (by
    intro h hh s a _
    linarith [hf h hh s a])
  rw [telescope x V f hend, J_affine] at h1
  rw [J_affine, telescope y V f hend] at h2
  rw [J_affine] at h3
  linarith

theorem final_data {N : ℕ} (k : ℕ → ℝ) {f H c ζ M : ℝ} (hn : 0 < N)
    (hz : 0 ≤ ζ) (hH : 0 ≤ H)
    (hk : ∑ i ∈ range N, k i ≤ 100*M^3)
    (he : ∀ i ∈ range N, f ≤ 2*H * (3*(H*c + ζ * k i))) :
    f ≤ 6*H*(H*c + 100*ζ*M^3/(N:ℝ)) := by
  have h1 := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,← mul_sum] at h1
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  field_simp
  linarith [mul_le_mul_of_nonneg_left hk (mul_nonneg hH hz)]

theorem enough_data {H d τ M N : ℝ} (hH : 0 < H) (hd : 0 < d)
    (ht : 0 < τ) (hm : 65536 ≤ M) (hmH : H ≤ M) (hmd : d ≤ M)
    (hn : M^20 ≤ N*τ^2) :
    6*H*(H*(τ/(128*H^3*d)) + 100*(32*H^3*d*M^6/τ)*M^3/N) ≤ τ/(8*H*d) := by
  have hM : 0 < M := by linarith
  have hN : 0 < N := pos_of_mul_pos_left (by linarith [show 0 < M^20 by positivity] :
    0 < N*τ^2) (sq_nonneg _)
  have h1 := mul_le_mul (pow_le_pow_left₀ hH.le hmH 5) (pow_le_pow_left₀ hd.le hmd 2)
    (sq_nonneg _) (show 0 ≤ M^5 by positivity)
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 65536) hm 4
  have h3 : 245760 * H^5 * d^2 * M^9 ≤ M^20 := by
    linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ M^9 by positivity),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ M^16 by positivity),show 0 ≤ M^16 by positivity]
  field_simp
  linarith

-- Smoothing the maximum gives a uniformly coverable evaluation class.
theorem normalize (w v : A → ℝ) (hv : ∀ a, 0 ≤ v a) {l : ℝ}
    (hl : 0 < l) (hw : l ≤ ∑ a, w a) (hs : l ≤ ∑ a, v a) :
    ∑ a, |w a / (∑ i, w i) - v a / (∑ i, v i)| ≤ 2 * (∑ a, |w a - v a|)/l := by
  let W := ∑ a, w a
  let B := ∑ a, v a
  have hp : 0 < W := hl.trans_le hw
  have hq : 0 < B := hl.trans_le hs
  have hl' : |B-W| ≤ ∑ a, |w a-v a| := by
    rw [abs_sub_comm]
    unfold W B
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hbound : (∑ a, |w a / W - v a / B|) * W ≤ 2 * ∑ a, |w a - v a| := by
    rw [sum_mul]
    calc
      _ ≤ ∑ a, (|w a - v a| + v a * (|B-W|/B)) := by
        refine sum_le_sum ?_
        intro a _
        rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp,
          show (w a/W - v a/B)*W = (w a-v a) + v a*((B-W)/B) by field_simp; ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_div,abs_of_nonneg (hv a),abs_of_pos hq]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul]
        change (∑ a, |w a-v a|) + B * (|B-W|/B) ≤ _
        rw [mul_div_cancel₀ _ hq.ne']
        linarith
  exact (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left hw
    (sum_nonneg fun _ _ => abs_nonneg _)).trans hbound)


-- The two action-mean contrasts u,v form orthonormal coordinates x,y.
-- The rank-two reduction makes the lower-bound witness independent of d.
def admissiblePair (t x y : ℝ) : Prop := x^2+y^2 ≤ 1 ∧ x + t*y ≤ 0

theorem radius_separation {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/8) {p q : ℝ}
    (hp : ∀ x y, admissiblePair (8*ε) x y → x ≤ p)
    (hq : ∀ x y, admissiblePair (8*ε) x y → -q ≤ x) :
    1/2 + 2*ε < radius p q := by
  have hlo : admissiblePair (8*ε) (-1) 0 := by norm_num [admissiblePair]
  have hhi : admissiblePair (8*ε) (24*ε/5) (-3/5) := by
    unfold admissiblePair
    have ht : (8*ε)^2 ≤ 1 := by nlinarith
    exact ⟨by linarith,by linarith⟩
  unfold radius
  linarith [hp _ _ hhi,hq _ _ hlo]

lemma kl_term {a b : ℝ} (ha : 0 < a) (hb : 1/8 ≤ b) :
    a * log (a/b) ≤ (a-b) + 8*(a-b)^2 := by
  have hb' : 0 < b := by linarith
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hb')) ha.le
  apply ht.trans
  field_simp
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (a-b))]

theorem kl_sum (f g : A → ℝ) (hf : ∀ a, 0 < f a) (hg : ∀ a, 1/8 ≤ g a)
    (h : ∑ a, f a = ∑ a, g a) (e : ℝ) (he : ∑ a, (f a - g a)^2 = e^2) :
    ∑ a, f a * log (f a/g a) ≤ 8*e^2 := by
  have ht := sum_le_sum (s := univ) (fun a _ => kl_term (hf a) (hg a))
  rwa [sum_add_distrib, sum_sub_distrib, ← mul_sum, he, h, sub_self, zero_add] at ht

theorem sample_lower {ε ξ δ N : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4)
    (hi : (1-2*δ) * log ((1-δ)/δ) ≤ N * (8*(8*ξ*ε)^2)) :
    log (1/δ) ≤ 2048 * N * ξ^2 * ε^2 := by
  have h : 1/δ ≤ ((1-δ)/δ)^2 := by
    field_simp
    nlinarith
  have hh := log_le_log (by positivity) h
  rw [log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hp : 0 ≤ log ((1-δ)/δ) := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  linarith [mul_le_mul_of_nonneg_right hu hp]

end


example : ∀ {S A : Type} [Fintype S] [Fintype A] {n : ℕ} {s₀ : S} {P : ℕ → S → A → S → ℝ} (x : Flow n s₀ P) (V : ℕ → S → ℝ) (r : QFun S A), (∀ s, V n s = 0) → J x (excess P V r) = J x r - V 0 s₀ := FrontierRL.Robust511.telescope
#print axioms FrontierRL.Robust511.telescope
example : ∀ {S A : Type} [Fintype S] [Fintype A] {n : ℕ} {s₀ : S} {P : ℕ → S → A → S → ℝ} (x y : Flow n s₀ P) (V : ℕ → S → ℝ) (r b : QFun S A), (∀ s, V n s = 0) → ∀ ρ ℓ : ℝ, J x b ≤ ρ → J y b ≤ ρ → (∀ h < n, ∀ s a, excess P V r h s a ≤ b h s a) → (∀ h < n, ∀ s a, 0 < y.policy h s a → -b h s a - ℓ ≤ excess P V r h s a) → J x r - J y r ≤ 2*ρ+n*ℓ := FrontierRL.Robust511.policy_gap
#print axioms FrontierRL.Robust511.policy_gap
example : ∀ {S A : Type} [Fintype S] [Fintype A] {n : ℕ} {s₀ : S} {P : ℕ → S → A → S → ℝ} (x : Flow n s₀ P) (V : ℕ → S → ℝ) (r b : QFun S A), (∀ s, V n s = 0) → ∀ ρ : ℝ, J x b ≤ ρ → (∀ h < n, ∀ s, |∑ a, x.policy h s a * excess P V r h s a| ≤ ∑ a, x.policy h s a * b h s a) → |J x r - V 0 s₀| ≤ ρ := FrontierRL.Robust511.evaluate
#print axioms FrontierRL.Robust511.evaluate
example : ∀ {S A : Type} [Fintype S] [Fintype A] {n : ℕ} {s₀ : S} {P : ℕ → S → A → S → ℝ} (x y : Flow n s₀ P) (V : ℕ → S → ℝ) (f z : QFun S A), (∀ s, V n s = 0) → ∀ c ζ : ℝ, (∀ h < n, ∀ s a, excess P V f h s a ≤ 0) → (∀ h < n, ∀ s a, 0 < y.policy h s a → -2*(c+ζ*z h s a) ≤ excess P V f h s a) → (∀ h < n, ∀ s a, f h s a ≤ c+ζ*z h s a) → J x f ≤ 3*(n*c + ζ * J y z) := FrontierRL.Robust511.exploration
#print axioms FrontierRL.Robust511.exploration
example : ∀ {N : ℕ} (k : ℕ → ℝ) {f H c ζ M : ℝ}, 0 < N → 0 ≤ ζ → 0 ≤ H → (∑ i ∈ range N, k i ≤ 100*M^3) → (∀ i ∈ range N, f ≤ 2*H * (3*(H*c + ζ * k i))) → f ≤ 6*H*(H*c + 100*ζ*M^3/(N:ℝ)) := FrontierRL.Robust511.final_data
#print axioms FrontierRL.Robust511.final_data
example : ∀ {H d τ M N : ℝ}, 0 < H → 0 < d → 0 < τ → 65536 ≤ M → H ≤ M → d ≤ M → M^20 ≤ N*τ^2 → 6*H*(H*(τ/(128*H^3*d)) + 100*(32*H^3*d*M^6/τ)*M^3/N) ≤ τ/(8*H*d) := FrontierRL.Robust511.enough_data
#print axioms FrontierRL.Robust511.enough_data
example : ∀ {A : Type} [Fintype A] (w v : A → ℝ), (∀ a, 0 ≤ v a) → ∀ {l : ℝ}, 0 < l → l ≤ ∑ a, w a → l ≤ ∑ a, v a → ∑ a, |w a / (∑ i, w i) - v a / (∑ i, v i)| ≤ 2 * (∑ a, |w a - v a|)/l := FrontierRL.Robust511.normalize
#print axioms FrontierRL.Robust511.normalize
example : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/8 → ∀ {p q : ℝ}, (∀ x y, admissiblePair (8*ε) x y → x ≤ p) → (∀ x y, admissiblePair (8*ε) x y → -q ≤ x) → 1/2 + 2*ε < radius p q := FrontierRL.Robust511.radius_separation
#print axioms FrontierRL.Robust511.radius_separation
example : ∀ {A : Type} [Fintype A] (f g : A → ℝ), (∀ a, 0 < f a) → (∀ a, 1/8 ≤ g a) → (∑ a, f a = ∑ a, g a) → ∀ e : ℝ, (∑ a, (f a - g a)^2 = e^2) → ∑ a, f a * log (f a/g a) ≤ 8*e^2 := FrontierRL.Robust511.kl_sum
#print axioms FrontierRL.Robust511.kl_sum
example : ∀ {ε ξ δ N : ℝ}, 0 < δ → δ ≤ 1/4 → (1-2*δ) * log ((1-δ)/δ) ≤ N * (8*(8*ξ*ε)^2) → log (1/δ) ≤ 2048 * N * ξ^2 * ε^2 := FrontierRL.Robust511.sample_lower
#print axioms FrontierRL.Robust511.sample_lower

end FrontierRL.Robust511

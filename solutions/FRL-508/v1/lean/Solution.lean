import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace FrontierRL.Model508

open Set Polynomial Filter Topology

-- X includes unreachable kernels. Only the selected models must be reachable.
variable {X I : Type} (J : X → I → ℝ) (ok : X → Prop)

def Paths : Prop :=
  ∀ x y, ok x → ∃ f : ℝ → X, f 0 = x ∧ f 1 = y ∧
    (∀ t ∈ Ioo (0:ℝ) 1, ok (f t)) ∧
    (∀ i, ContinuousAt (fun t => J (f t) i) 0) ∧
    ∀ i j, ∃ p : Polynomial ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      (J (f t) i = J (f t) j ↔ p.IsRoot t)

def active (i j : I) := ∃ y, J y i ≠ J y j
def spread (x : X) := ∃ i j, J x i < J x j
def keeps (x y : X) := ∀ i j, J x i < J x j → J y i < J y j

def frontier : Prop :=
  ∃ x, ok x ∧ spread J x ∧ ∃ i j, active J i j ∧ J x i = J x j

def pair : Prop :=
  ∃ x y, ok x ∧ ok y ∧ spread J x ∧ spread J y ∧
    (∀ i j, 0 ≤ (J x i - J x j) * (J y i - J y j)) ∧
    ¬(∀ i j, J x i ≤ J x j ↔ J y i ≤ J y j)

variable {J ok}

lemma breaks {x y : X} (ha : ok x) (_hb : ok y)
    (hs : spread J x) (_ht : spread J y)
    (hn : ∀ i j, 0 ≤ (J x i - J x j) * (J y i - J y j))
    {i j : I} (h : J x i ≤ J x j) (h' : ¬J y i ≤ J y j) :
    frontier J ok := by
  have strict := lt_of_not_ge h'
  refine ⟨x, ha, hs, i, j, ⟨y, ne_of_gt strict⟩, h.antisymm ?_⟩
  by_contra! hl
  exact (not_lt_of_ge (hn i j)) (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr strict))

theorem necessity (h : pair J ok) : frontier J ok := by
  obtain ⟨x,y,hx,hy,hs,ht,hn,hd⟩ := h
  by_contra he
  apply hd
  intro i j
  constructor
  · intro a
    by_contra b
    exact he (breaks hx hy hs ht hn a b)
  · intro a
    by_contra b
    exact he (breaks hy hx ht hs (fun l r => by rw [mul_comm]; apply hn) a b)

variable [Fintype I]

theorem break_one (h : Paths J ok) {x : X} (hx : ok x) {i j : I}
    (ha : active J i j) : ∃ y, ok y ∧ keeps J x y ∧ J y i ≠ J y j := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨f,h0,h1,hv,hc,hp⟩ := h x z hx
  obtain ⟨p,he⟩ := hp i j
  have hp' : p ≠ 0 := by
    intro hzero
    apply hz
    rw [← h1, he 1 ⟨zero_le_one,le_rfl⟩, IsRoot.def, hzero]
    simp
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, J x i < J x j → J (f t) i < J (f t) j := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases hh : J x a < J x b
    · have ha' : J (f 0) a < J (f 0) b := by rwa [h0]
      exact ((hc a).eventually_lt (hc b) ha').mono (fun _ v _ => v)
    exact Eventually.of_forall (fun _ hbad => (hh hbad).elim)
  obtain ⟨l,u,⟨hl,hu⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨t,⟨ht,hlt⟩,hne⟩ :=
    (Ioo_infinite (lt_min hu zero_lt_one)).exists_notMem_finite
      (Polynomial.finite_setOf_isRoot hp')
  obtain ⟨ht',ht1⟩ := lt_min_iff.mp hlt
  refine ⟨f t,hv t ⟨ht,ht1⟩,hh ⟨hl.trans ht,ht'⟩,?_⟩
  intro eq
  exact hne ((he t ⟨ht.le,ht1.le⟩).mp eq)

theorem full_refinement (h : Paths J ok) {x : X} (hx : ok x) :
    ∃ y, ok y ∧ keeps J x y ∧ ∀ i j, active J i j → J y i ≠ J y j := by
  classical
  have aux (s : Finset (I × I)) : ∃ y, ok y ∧ keeps J x y ∧
      ∀ p ∈ s, active J p.1 p.2 → J y p.1 ≠ J y p.2 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨x, hx, fun _ _ e => e, ?_⟩
      simp
    | @insert p s _ ih =>
      obtain ⟨y,hy,ky,hs⟩ := ih
      by_cases ha : active J p.1 p.2
      · obtain ⟨z,hz,kz,hd⟩ := break_one h hy ha
        refine ⟨z,hz,fun i j e => kz i j (ky i j e), ?_⟩
        intro q hq hactive
        rcases Finset.mem_insert.mp hq with rfl|hmem
        · exact hd
        rcases lt_or_gt_of_ne (hs q hmem hactive) with lt|gt
        · exact ne_of_lt (kz _ _ lt)
        · exact ne_of_gt (kz _ _ gt)
      refine ⟨y,hy,ky,?_⟩
      intro q hq hactive
      rcases Finset.mem_insert.mp hq with rfl|hmem
      · exact (ha hactive).elim
      exact hs q hmem hactive
  obtain ⟨y,hy,hk,hs⟩ := aux Finset.univ
  exact ⟨y,hy,hk,fun i j => hs (i,j) (Finset.mem_univ _)⟩

theorem criterion (h : Paths J ok) : pair J ok ↔ frontier J ok := by
  refine ⟨necessity, ?_⟩
  rintro ⟨x,hx,⟨a,b,hab⟩,i,j,ha,he⟩
  obtain ⟨y,hy,hk,hd⟩ := full_refinement h hx
  refine ⟨x,y,hx,hy,⟨a,b,hab⟩,⟨a,b,hk _ _ hab⟩,?_,?_⟩
  · intro l r
    rcases lt_trichotomy (J x l) (J x r) with lt|eq|gt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lt.le)
        (sub_nonpos.mpr (hk _ _ lt).le)
    · simp [eq]
    · exact mul_nonneg (sub_nonneg.mpr gt.le) (sub_nonneg.mpr (hk _ _ gt).le)
  intro equiv
  exact hd i j ha (le_antisymm ((equiv i j).mp he.le) ((equiv j i).mp he.ge))

example : ∀ {X I : Type} {J : X → I → ℝ} {ok : X → Prop}, pair J ok → frontier J ok := FrontierRL.Model508.necessity
#print axioms FrontierRL.Model508.necessity
example : ∀ {X I : Type} {J : X → I → ℝ} {ok : X → Prop} [Fintype I], Paths J ok → ∀ {x : X}, ok x → ∀ {i j : I}, active J i j → ∃ y, ok y ∧ keeps J x y ∧ J y i ≠ J y j := FrontierRL.Model508.break_one
#print axioms FrontierRL.Model508.break_one
example : ∀ {X I : Type} {J : X → I → ℝ} {ok : X → Prop} [Fintype I], Paths J ok → ∀ {x : X}, ok x → ∃ y, ok y ∧ keeps J x y ∧ ∀ i j, active J i j → J y i ≠ J y j := FrontierRL.Model508.full_refinement
#print axioms FrontierRL.Model508.full_refinement
example : ∀ {X I : Type} {J : X → I → ℝ} {ok : X → Prop} [Fintype I], Paths J ok → (pair J ok ↔ frontier J ok) := FrontierRL.Model508.criterion
#print axioms FrontierRL.Model508.criterion

end FrontierRL.Model508

namespace FrontierRL.Model508
open Matrix Polynomial Set Filter Topology

noncomputable section

-- Explicit stationary finite discounted MDPs. Kernels used as algebraic probes
-- need not be reachable. Both final witnesses satisfy graph reachability.
structure Kernel (S A : Type) [Fintype S] where
  p : S → A → S → ℝ
  nn : ∀ s a t, 0 ≤ p s a t
  total : ∀ s a, ∑ t, p s a t = 1

structure Task (S A I : Type) [Fintype S] [Fintype A] where
  μ : S → ℝ
  initial : ∀ s, 0 ≤ μ s
  mass : ∑ s, μ s = 1
  π : I → S → A → ℝ
  nn : ∀ i s a, 0 ≤ π i s a
  plays : ∀ i s, ∑ a, π i s a = 1
  r : S → A → ℝ
  γ : ℝ
  lo : 0 ≤ γ
  hi : γ < 1

variable {S A I : Type} [Fintype S] [Fintype A]
variable (d : Task S A I) (P Q : Kernel S A)

def legal (P : Kernel S A) : Prop :=
  ∀ t, ∃ s, 0 < d.μ s ∧ Relation.ReflTransGen (fun i j => ∃ a, 0 < P.p i a j) s t

def reward (i : I) (s : S) := ∑ a, d.π i s a * d.r s a

def averaged (i : I) : Matrix S S ℝ := Matrix.of fun s t => ∑ a, d.π i s a * P.p s a t

lemma avg_nn (i : I) (s t : S) : 0 ≤ averaged d P i s t :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (d.nn i s a) (P.nn s a t))

lemma avg_one (i : I) (s : S) : ∑ t, averaged d P i s t = 1 := by
  unfold averaged
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,P.total,mul_one,d.plays]

variable [DecidableEq S]

def system (i : I) : Matrix S S ℝ := 1 - d.γ • averaged d P i

lemma system_apply (i : I) (v : S → ℝ) (s : S) :
    (system d P i *ᵥ v) s = v s - d.γ * (∑ t, averaged d P i s t * v t) := by
  rw [system,sub_mulVec,one_mulVec,smul_mulVec]
  rfl

lemma nonsingular (i : I) : IsUnit (system d P i).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  let w := x-y
  have hzero : (system d P i) *ᵥ w = 0 := by rw [show w = x-y by rfl,mulVec_sub,h,sub_self]
  ext j
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ (fun k => |w k|) ⟨j,Finset.mem_univ _⟩
  have he : w s = d.γ * (∑ t, averaged d P i s t * w t) := by
    apply sub_eq_zero.mp
    rw [← system_apply,hzero]
    rfl
  have hmax : |∑ t, averaged d P i s t * w t| ≤ |w s| := by
    have ht := Finset.sum_le_sum (s := Finset.univ)
      (fun a ha => mul_le_mul_of_nonneg_left (hs a ha) (avg_nn d P i s a))
    rw [← Finset.sum_mul,avg_one,one_mul] at ht
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [abs_mul,abs_of_nonneg (avg_nn d P i s _)] using ht
  have hbound : |w s| ≤ d.γ * |w s| := calc
    _ = d.γ * |∑ t, averaged d P i s t * w t| := by
      conv => lhs; rw [he,abs_mul,abs_of_nonneg d.lo]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax d.lo
  have hj : |w j| ≤ 0 := le_trans (hs j (Finset.mem_univ _)) (by
    by_contra! hp
    exact (not_lt_of_ge hbound) (mul_lt_of_lt_one_left hp d.hi))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hj)

def V (i : I) := (system d P i)⁻¹ *ᵥ reward d i

def result (i : I) := ∑ s, d.μ s * V d P i s

lemma V_eq (i : I) : (system d P i) *ᵥ V d P i = reward d i := by
  rw [V,mulVec_mulVec,Matrix.mul_nonsing_inv _ (nonsingular d P i),one_mulVec]

theorem bellman (i : I) (s : S) : V d P i s = reward d i s +
    d.γ * ∑ a, d.π i s a * ∑ t, P.p s a t * V d P i t := by
  have h := system_apply d P i (V d P i) s
  rw [V_eq] at h
  unfold averaged at h
  simp only [of_apply, Finset.sum_mul,mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.mul_sum] at h
  linarith

theorem characterize (i : I) (v : S → ℝ)
    (h : ∀ s, v s = reward d i s + d.γ * ∑ a, d.π i s a * ∑ t, P.p s a t * v t) :
    V d P i = v := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (nonsingular d P i))
  rw [V_eq]
  ext s
  rw [system_apply]
  simp only [averaged, of_apply, Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  linarith [h s]

def cap (t : ℝ) := min 1 (max 0 t)

lemma cap_mem (t : ℝ) : cap t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma cap_eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : cap t = t := by
  rw [cap,max_eq_right ht.1,min_eq_right ht.2]

def segment (t : ℝ) : Kernel S A where
  p s a y := (1-cap t)*P.p s a y + cap t * Q.p s a y
  nn s a y := add_nonneg (mul_nonneg (sub_nonneg.mpr (cap_mem t).2) (P.nn _ _ _))
    (mul_nonneg (cap_mem t).1 (Q.nn _ _ _))
  total s a := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.mul_sum,P.total,Q.total]
    ring

omit [DecidableEq S] in
theorem accessible_segment (h : legal d P) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    legal d (segment P Q t) := by
  intro y
  obtain ⟨x,hx,he⟩ := h y
  refine ⟨x,hx,Relation.ReflTransGen.mono ?_ he⟩
  rintro u v ⟨a,ha⟩
  refine ⟨a,?_⟩
  rw [segment]
  simp only [cap_eq t ⟨ht.1.le,ht.2.le⟩]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) ha)
    (mul_nonneg ht.1.le (Q.nn _ _ _))


lemma affine_system (i : I) (t : ℝ) (s y : S) :
    system d (segment P Q t) i s y =
    (1-cap t) * system d P i s y + cap t * system d Q i s y := by
  have e : averaged d (segment P Q t) i s y =
      (1-cap t)*averaged d P i s y + cap t*averaged d Q i s y := by
    simp only [averaged,Matrix.of_apply,segment,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [system,Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,e]
  ring

def pol (i : I) : Matrix S S ℝ[X] := Matrix.of fun s y =>
  (1-X) * C (system d P i s y) + X * C (system d Q i s y)

def denom (i : I) : ℝ[X] := (pol d P Q i).det

def numer (i : I) : ℝ[X] :=
  ∑ s, C (d.μ s) * ∑ t, (pol d P Q i).adjugate s t * C (reward d i t)

lemma eval_pol (i : I) (t : ℝ) :
    (evalRingHom (cap t)).mapMatrix (pol d P Q i) = system d (segment P Q t) i := by
  ext s y
  rw [affine_system]
  simp [RingHom.mapMatrix_apply,pol]
  ring

lemma eval_den (i : I) (t : ℝ) :
    eval (cap t) (denom d P Q i) = (system d (segment P Q t) i).det := by
  change (evalRingHom (cap t)) (pol d P Q i).det = _
  rw [RingHom.map_det,eval_pol]

lemma den_ne (i : I) (t : ℝ) : eval (cap t) (denom d P Q i) ≠ 0 := by
  rw [eval_den]
  exact (nonsingular _ _ _).ne_zero

lemma eval_num (i : I) (t : ℝ) :
    eval (cap t) (numer d P Q i) =
      eval (cap t) (denom d P Q i) * result d (segment P Q t) i := by
  let M := system d (segment P Q t) i
  have he : (evalRingHom (cap t)).mapMatrix (pol d P Q i).adjugate = M.adjugate := by
    rw [RingHom.map_adjugate,eval_pol]
  have ha (s y : S) :
      (evalRingHom (cap t)) ((pol d P Q i).adjugate s y) = M.adjugate s y :=
    congrArg (fun a : Matrix S S ℝ => a s y) he
  have hv : M.adjugate *ᵥ reward d i = M.det • V d (segment P Q t) i := calc
    _ = M.adjugate *ᵥ (M *ᵥ V d (segment P Q t) i) :=
        congrArg (fun a => M.adjugate *ᵥ a) (V_eq _ _ _).symm
    _ = _ := by rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have hC' (x : ℝ) : evalRingHom (cap t) (C x) = x := by simp
  change evalRingHom (cap t) (numer d P Q i) = _
  rw [eval_den]
  simp only [numer,map_sum,map_mul,hC',ha,result,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [← Finset.mul_sum]
  change d.μ s * (M.adjugate *ᵥ reward d i) s =
    M.det * (d.μ s * V d (segment P Q t) i s)
  rw [hv,Pi.smul_apply,smul_eq_mul]
  ring

lemma eval_result (i : I) (t : ℝ) :
    result d (segment P Q t) i = eval (cap t) (numer d P Q i) / eval (cap t) (denom d P Q i) := by
  rw [eval_num,mul_div_cancel_left₀ _ (den_ne d P Q i t)]

lemma seg_continuous (i : I) : ContinuousAt (fun t => result d (segment P Q t) i) 0 := by
  have hc : Continuous cap := continuous_const.min (continuous_const.max continuous_id)
  simp_rw [eval_result]
  exact ((numer d P Q i).continuous.comp hc).continuousAt.div
    ((denom d P Q i).continuous.comp hc).continuousAt (den_ne _ _ _ _ _)

abbrev returns (U : Kernel S A) (i : I) := result d U i

theorem mdp_paths : Paths (returns d) (legal d) := by
  intro U W hu
  refine ⟨segment U W,?_,?_,fun t ht => accessible_segment d U W hu t ht,
    fun i => seg_continuous d U W i,?_⟩
  · cases U
    simp [segment,cap]
  · cases W
    simp [segment,cap]
  intro i j
  refine ⟨numer d U W i * denom d U W j - numer d U W j * denom d U W i,?_⟩
  intro t ht
  have hi := den_ne d U W i t
  have hj := den_ne d U W j t
  unfold returns
  rw [eval_result,eval_result, div_eq_div_iff hi hj,cap_eq _ ht, IsRoot.def,eval_sub,
    eval_mul,eval_mul,sub_eq_zero]


-- One deterministic reset per state identifies the full vector of one-step
-- rewards. One exceptional transition then detects each policy difference.
def deterministic (f : S → A → S) : Kernel S A where
  p s a t := if f s a = t then 1 else 0
  nn _ _ _ := by split <;> norm_num
  total s a := by simp

def reset (b : S) : Kernel S A := deterministic (fun _ _ => b)

lemma deterministic_eq (i : I) (f : S → A → S) (s : S) :
    V d (deterministic f) i s = reward d i s +
      d.γ * ∑ a, d.π i s a * V d (deterministic f) i (f s a) := by
  rw [bellman]
  simp [deterministic]

lemma reset_step (i : I) (b s : S) :
    V d (reset b) i s = reward d i s + d.γ * V d (reset b) i b := by
  unfold reset
  rw [deterministic_eq]
  simp_rw [← Finset.sum_mul,d.plays,one_mul]

def mean (i : I) := ∑ s, d.μ s * reward d i s

lemma reset_identity (i : I) (b : S) :
    (1-d.γ) * result d (reset b) i =
      (1-d.γ) * mean d i + d.γ * reward d i b := by
  have hh : result d (reset b) i = mean d i + d.γ * V d (reset b) i b := by
    unfold result mean
    rw [Finset.sum_congr rfl (fun s _ => congrArg (fun x => d.μ s * x) (reset_step d i b s))]
    simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,d.mass,one_mul]
  rw [hh]
  linarith [congrArg (fun x => d.γ*x) (reset_step d i b b)]

theorem reset_identifies (hg : 0 < d.γ) {i j : I}
    (he : ∀ b, result d (reset b) i = result d (reset b) j) : reward d i = reward d j := by
  have hh (b : S) : d.γ * (reward d i b - reward d j b) =
      (1-d.γ)*(mean d j - mean d i) := by
    have ht := reset_identity d i b
    rw [he b] at ht
    linarith [reset_identity d j b]
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun b _ => congrArg (fun x => d.μ b * x) (hh b))
  dsimp only at ht
  simp_rw [mul_left_comm (d.μ _) d.γ,mul_sub (d.μ _) (reward d i _) (reward d j _),
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, d.mass] at ht
  change d.γ * (mean d i - mean d j) = _ at ht
  ext b
  apply mul_left_cancel₀ hg.ne'
  have hm : mean d i = mean d j := by linarith
  have hb := hh b
  rw [hm] at hb
  linarith

variable [DecidableEq A]
def exception (b u : S) (a : A) : Kernel S A :=
  deterministic (fun s c => if s = b ∧ c = a then u else b)

lemma special_step (i : I) (b u : S) (a : A) :
    V d (exception b u a) i b = reward d i b + d.γ *
    (V d (exception b u a) i b + d.π i b a *
      (V d (exception b u a) i u - V d (exception b u a) i b)) := by
  let v := V d (exception b u a) i
  have ht (c : A) : d.π i b c * v (if c = a then u else b) =
      d.π i b c * v b + if c = a then d.π i b c * (v u - v b) else 0 := by
    split <;> ring
  change v b = reward d i b + d.γ * (v b + d.π i b a * (v u-v b))
  have h := deterministic_eq d i (fun s c => if s = b ∧ c = a then u else b) b
  change v b = reward d i b + d.γ * ∑ c, d.π i b c * v (if b = b ∧ c = a then u else b) at h
  simp only [true_and,eq_self] at h
  simpa only [ht,Finset.sum_add_distrib,← Finset.sum_mul,d.plays,one_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using h

lemma other_step (i : I) (b u : S) (a : A) {s : S} (hs : s ≠ b) :
    V d (exception b u a) i s = reward d i s + d.γ * V d (exception b u a) i b := by
  unfold exception
  rw [deterministic_eq]
  simp [hs,← Finset.sum_mul,d.plays]


def extra (i : I) (b u : S) (a : A) := d.π i b a *
  (V d (exception b u a) i u - V d (exception b u a) i b)

lemma extra_eq (i : I) {b u : S} (a : A) (hu : u ≠ b) :
    extra d i b u a = d.π i b a * (reward d i u - reward d i b - d.γ * extra d i b u a) := by
  have ht := other_step d i b u a hu
  unfold extra
  congr 1
  linarith [special_step d i b u a]

lemma exceptional_return (i : I) (b u : S) (a : A) :
    (1-d.γ) * result d (exception b u a) i =
      (1-d.γ) * mean d i + d.γ*reward d i b +
      (d.γ^2 + (1-d.γ)*d.γ*d.μ b)*extra d i b u a := by
  let v := V d (exception b u a) i
  let z := extra d i b u a
  have ht : v b = reward d i b + d.γ * (v b + z) := special_step d i b u a
  have h1 (s : S) : v s = reward d i s + d.γ * v b + (if s = b then d.γ*z else 0) := by
    split
    · subst s; linarith
    · rename_i hs
      rw [add_zero]
      exact other_step d i b u a hs
  have hr : result d (exception b u a) i = mean d i + d.γ * v b + d.μ b * (d.γ * z) := by
    change ∑ s, d.μ s * v s = _
    rw [Finset.sum_congr rfl (fun s _ => congrArg (fun x => d.μ s * x) (h1 s))]
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul, d.mass,one_mul]
    simp [mean]
  rw [hr]
  change (1-d.γ)*(mean d i+d.γ*v b+d.μ b*(d.γ*z)) = _ + _*z
  linarith [congrArg (fun x => d.γ*x) ht]

theorem action_identifies (hg : 0 < d.γ) {i j : I} {b u : S} (a : A)
    (hr : reward d i = reward d j) (hu : reward d j u ≠ reward d j b)
    (he : result d (exception b u a) i = result d (exception b u a) j) :
    d.π i b a = d.π j b a := by
  have hn : u ≠ b := fun h => hu (congrArg _ h)
  have hpos : 0 < d.γ^2+(1-d.γ)*d.γ*d.μ b :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hg)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr d.hi.le) hg.le) (d.initial _))
  have hmean : mean d i = mean d j := by unfold mean; rw [hr]
  have h1 := exceptional_return d i b u a
  rw [he,hr,hmean] at h1
  have h2 := exceptional_return d j b u a
  have hz : extra d i b u a = extra d j b u a := by
    apply mul_left_cancel₀ hpos.ne'
    linarith
  have ha := extra_eq d i a hn
  rw [hr,hz] at ha
  have hb := extra_eq d j a hn
  have ht : reward d j u-reward d j b-d.γ*extra d j b u a ≠ 0 := by
    intro h
    rw [h,mul_zero] at hb
    apply hu
    rw [hb] at h
    linarith
  exact mul_right_cancel₀ ht (ha.symm.trans hb)

omit [DecidableEq S] [DecidableEq A] in
def forced (i j : I) : Prop :=
  d.π i = d.π j ∨ ∃ c : ℝ, (∀ b, reward d i b = c) ∧ ∀ b, reward d j b = c

omit [DecidableEq A] in
lemma fixed_constant (i : I) (c : ℝ) (h : ∀ s, reward d i s = c) :
    V d P i = fun _ => c / (1-d.γ) := by
  apply characterize
  intro s
  simp_rw [h, ← Finset.sum_mul, P.total, one_mul, ← Finset.sum_mul, d.plays, one_mul]
  have hh := sub_pos.mpr d.hi
  field_simp
  ring

omit [DecidableEq A] in
lemma forced_eq {i j : I} (h : forced d i j) : result d P i = result d P j := by
  have h1 : V d P i = V d P j := by
    rcases h with he|⟨c,hc,hd⟩
    · apply characterize
      intro s
      rw [bellman]
      unfold reward
      rw [he]
    rw [fixed_constant d P i c hc, fixed_constant d P j c hd]
  unfold result
  rw [h1]

def probesAgree (i j : I) : Prop :=
  (∀ b, result d (reset b) i = result d (reset b) j) ∧
  (∀ b u a, result d (exception b u a) i = result d (exception b u a) j)

theorem probes (hg : 0 < d.γ) (i j : I) : probesAgree d i j ↔ forced d i j := by
  refine ⟨?_,fun h => ⟨fun b => forced_eq d _ h, fun b u a => forced_eq d _ h⟩⟩
  rintro ⟨h1,h2⟩
  have hr := reset_identifies d hg h1
  by_cases same : d.π i = d.π j
  · exact Or.inl same
  right
  have hw : ∃ b a, d.π i b a ≠ d.π j b a := by
    by_contra! h
    exact same (funext fun b => funext fun a => h b a)
  obtain ⟨b,a,ha⟩ := hw
  have hc (u : S) : reward d j u = reward d j b := by
    by_contra hn
    exact ha (action_identifies d hg a hr hn (h2 _ _ _))
  exact ⟨reward d j b,by rw [hr]; exact hc,hc⟩

theorem active_iff (hg : 0 < d.γ) (i j : I) :
    active (returns d) i j ↔ ¬forced d i j := by
  refine ⟨?_,?_⟩
  · rintro ⟨P,h⟩ h'
    exact h (forced_eq d P h')
  intro h
  by_contra h'
  apply h
  apply (probes d hg i j).mp
  have ht (U : Kernel S A) : result d U i = result d U j := by
    by_contra hne
    exact h' ⟨U,hne⟩
  exact ⟨fun _ => ht _,fun _ _ _ => ht _⟩

omit [DecidableEq A] in
theorem zero_discount (he : d.γ = 0) : ¬pair (returns d) (legal d) := by
  have h (U : Kernel S A) (i : I) : returns d U i = mean d i := by
    have h1 (s : S) : V d U i s = reward d i s := by rw [bellman,he,zero_mul,add_zero]
    simp [returns,result,mean,h1]
  rintro ⟨U,W,_,_,_,_,_,hn⟩
  apply hn
  simp [h]

theorem structural [Fintype I] :
    pair (returns d) (legal d) ↔ 0 < d.γ ∧
      ∃ U, legal d U ∧ ∃ i j k, ¬forced d i j ∧
        result d U i = result d U j ∧ result d U i ≠ result d U k := by
  rcases d.lo.eq_or_lt with he|hg
  · exact iff_of_false (zero_discount d he.symm) (fun h => (lt_irrefl _) (he ▸ h.1))
  rw [criterion (mdp_paths d)]
  refine ⟨?_,?_⟩
  · rintro ⟨U,hu,⟨a,b,hlt⟩,i,j,ha,ht⟩
    have hneq : result d U a ≠ result d U b := ne_of_lt hlt
    refine ⟨hg,U,hu,i,j,?_⟩
    by_cases h : result d U i = result d U a
    · exact ⟨b,(active_iff d hg i j).mp ha,ht,h.trans_ne hneq⟩
    exact ⟨a,(active_iff d hg i j).mp ha,ht,h⟩
  rintro ⟨_,U,hu,i,j,k,hf,he,hne⟩
  refine ⟨U,hu,?_,i,j,(active_iff d hg i j).mpr hf,he⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,k,h⟩
  exact ⟨k,i,h⟩


-- Eliminate the global kernel. For each source state the row constraints
-- are linear. An edge is usable if some locally feasible row supports it.
structure Row (S A : Type) [Fintype S] where
  p : A → S → ℝ
  nn : ∀ a t, 0 ≤ p a t
  total : ∀ a, ∑ t, p a t = 1

def row (s : S) : Row S A where
  p := P.p s
  nn := P.nn s
  total := P.total s

def fits (i : I) (v : S → ℝ) (s : S) (r : Row S A) :=
  v s = reward d i s + d.γ * ∑ a, d.π i s a * ∑ t, r.p a t * v t

def localFit (i j k : I) (v w z : S → ℝ) (s : S) (r : Row S A) :=
  fits d i v s r ∧ fits d j w s r ∧ fits d k z s r

def edge (F : S → Row S A → Prop) (s t : S) :=
  ∃ r, F s r ∧ ∃ a, 0 < r.p a t

def graphOK (F : S → Row S A → Prop) :=
  (∀ s, ∃ r, F s r) ∧ ∀ t, ∃ s, 0 < d.μ s ∧ Relation.ReflTransGen (edge F) s t

def rowMix (x y : Row S A) : Row S A where
  p a t := (x.p a t + y.p a t)/2
  nn a t := div_nonneg (add_nonneg (x.nn _ _) (y.nn _ _)) (by norm_num)
  total a := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,x.total,y.total]
    norm_num

omit [DecidableEq S] [DecidableEq A] in
lemma mix_fits {i : I} {v : S → ℝ} {s : S} {x y : Row S A}
    (hx : fits d i v s x) (hy : fits d i v s y) : fits d i v s (rowMix x y) := by
  have half (a : A) :
      ∑ t, (rowMix x y).p a t * v t =
      (∑ t, x.p a t * v t) * (1/2) + (∑ t, y.p a t * v t) * (1/2) := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by simp only [rowMix]; ring)
  unfold fits at *
  simp_rw [half,mul_add,← mul_assoc _ _ ((1:ℝ)/2),Finset.sum_add_distrib,← Finset.sum_mul]
  linarith

omit [DecidableEq S] [DecidableEq A] [Fintype A] in
lemma covers (F : S → Row S A → Prop)
    (hconv : ∀ s x y, F s x → F s y → F s (rowMix x y))
    (s : S) (hs : ∃ r, F s r) (U : Finset S) :
    ∃ r, F s r ∧ ∀ t ∈ U, edge F s t → ∃ a, 0 < r.p a t := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨r,hr⟩ := hs
    exact ⟨r,hr,by simp⟩
  | @insert t U _ ih =>
    obtain ⟨r,hr,hu⟩ := ih
    by_cases ht : edge F s t
    · obtain ⟨b,hb,a,ha⟩ := ht
      refine ⟨rowMix r b, hconv s r b hr hb, ?_⟩
      intro y hy he
      rcases Finset.mem_insert.mp hy with e|e
      · subst y
        exact ⟨a,div_pos (add_pos_of_nonneg_of_pos (r.nn _ _) ha) (by norm_num)⟩
      obtain ⟨c,hc⟩ := hu y e he
      exact ⟨c,div_pos (add_pos_of_pos_of_nonneg hc (b.nn _ _)) (by norm_num)⟩
    refine ⟨r,hr,?_⟩
    intro y hy he
    rcases Finset.mem_insert.mp hy with e|e
    · subst y; contradiction
    exact hu y e he

omit [DecidableEq S] [DecidableEq A] in
theorem realize (F : S → Row S A → Prop)
    (hconv : ∀ s x y, F s x → F s y → F s (rowMix x y)) :
    graphOK d F ↔ ∃ U : Kernel S A, legal d U ∧ ∀ s, F s (row U s) := by
  constructor
  · rintro ⟨h,hr⟩
    have he (s : S) := covers F hconv s (h s) Finset.univ
    choose g hg hfull using he
    let U : Kernel S A := ⟨fun s => (g s).p,fun s => (g s).nn,fun s => (g s).total⟩
    refine ⟨U,?_,hg⟩
    intro t
    obtain ⟨s,hs,hst⟩ := hr t
    exact ⟨s,hs,Relation.ReflTransGen.mono
      (fun x y => hfull x y (Finset.mem_univ y)) hst⟩
  rintro ⟨U,hU,hr⟩
  refine ⟨fun s => ⟨row U s,hr s⟩,?_⟩
  intro t
  obtain ⟨s,hs,hst⟩ := hU t
  exact ⟨s,hs, Relation.ReflTransGen.mono
    (fun x _ h => ⟨row U x,hr x,h⟩) hst⟩

omit [DecidableEq A] in
theorem triple (i j k : I) (v w z : S → ℝ) :
    graphOK d (localFit d i j k v w z) ↔ ∃ U, legal d U ∧
      V d U i = v ∧ V d U j = w ∧ V d U k = z := by
  have hc : ∀ s x y, localFit d i j k v w z s x → localFit d i j k v w z s y →
      localFit d i j k v w z s (rowMix x y) :=
    fun _ _ _ hx hy => ⟨mix_fits d hx.1 hy.1, mix_fits d hx.2.1 hy.2.1,
      mix_fits d hx.2.2 hy.2.2⟩
  rw [realize d _ hc]
  constructor
  · rintro ⟨U,hu,hf⟩
    exact ⟨U,hu,characterize d U i v (fun s => (hf s).1),
      characterize d U j w (fun s => (hf s).2.1),characterize d U k z (fun s => (hf s).2.2)⟩
  rintro ⟨U,hu,rfl,rfl,rfl⟩
  exact ⟨U,hu,fun s => ⟨bellman d U i s,bellman d U j s,bellman d U k s⟩⟩

def candidate : Prop :=
  0 < d.γ ∧ ∃ i j k v w z, ¬forced d i j ∧ graphOK d (localFit d i j k v w z) ∧
    (∑ s, d.μ s * v s) = (∑ s, d.μ s * w s) ∧ (∑ s, d.μ s * v s) ≠ (∑ s, d.μ s * z s)

theorem model_criterion [Fintype I] : pair (returns d) (legal d) ↔ candidate d := by
  rw [structural d]
  constructor
  · rintro ⟨hg,U,hu,i,j,k,hij,he,hk⟩
    exact ⟨hg,i,j,k,V d U i,V d U j,V d U k,hij,(triple d i j k _ _ _).mpr
      ⟨U,hu,rfl,rfl,rfl⟩,he,hk⟩
  rintro ⟨hg,i,j,k,v,w,z,hij,hgraph,he,hk⟩
  obtain ⟨U,hu,rfl,rfl,rfl⟩ := (triple d i j k v w z).mp hgraph
  exact ⟨hg,U,hu,i,j,k,hij,he,hk⟩


-- The second-order boundary example in the manuscript.
def switchReturn (γ p q : ℝ) := γ*p / ((1-γ)*(1-γ+γ*(p+q)))

theorem quadratic {γ t : ℝ} (hg : 0 < γ) (hu : γ < 1) (ht : 0 < t) :
    switchReturn γ t t - switchReturn γ t (2*t) =
      t^2 * γ^2 / ((1-γ)*(1-γ+2*γ*t)*(1-γ+3*γ*t)) ∧
    switchReturn γ t (2*t) < switchReturn γ t t := by
  have h : 0 < 1-γ := sub_pos.mpr hu
  have he : switchReturn γ t t - switchReturn γ t (2*t) =
      t^2 * γ^2 / ((1-γ)*(1-γ+2*γ*t)*(1-γ+3*γ*t)) := by
    unfold switchReturn
    field_simp
    ring
  exact ⟨he,sub_pos.mp (he.symm ▸ (by positivity : 0 < t^2 * γ^2 /
    ((1-γ)*(1-γ+2*γ*t)*(1-γ+3*γ*t))))⟩

end


example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) (P : Kernel S A) [DecidableEq S] (i : I) (s : S), V d P i s = reward d i s + d.γ * ∑ a, d.π i s a * ∑ t, P.p s a t * V d P i t := FrontierRL.Model508.bellman
#print axioms FrontierRL.Model508.bellman
example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) (P : Kernel S A) [DecidableEq S] (i : I) (v : S → ℝ), (∀ s, v s = reward d i s + d.γ * ∑ a, d.π i s a * ∑ t, P.p s a t * v t) → V d P i = v := FrontierRL.Model508.characterize
#print axioms FrontierRL.Model508.characterize
example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) [DecidableEq S], Paths (returns d) (legal d) := FrontierRL.Model508.mdp_paths
#print axioms FrontierRL.Model508.mdp_paths
example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) [DecidableEq S] [DecidableEq A] , 0 < d.γ → ∀ i j, probesAgree d i j ↔ forced d i j := FrontierRL.Model508.probes
#print axioms FrontierRL.Model508.probes
example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) [DecidableEq S] [DecidableEq A] , 0 < d.γ → ∀ i j, active (returns d) i j ↔ ¬forced d i j := FrontierRL.Model508.active_iff
#print axioms FrontierRL.Model508.active_iff
example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) [DecidableEq S] [DecidableEq A] [Fintype I], pair (returns d) (legal d) ↔ 0 < d.γ ∧ ∃ U, legal d U ∧ ∃ i j k, ¬forced d i j ∧ result d U i = result d U j ∧ result d U i ≠ result d U k := FrontierRL.Model508.structural
#print axioms FrontierRL.Model508.structural
example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) (F : S → Row S A → Prop), (∀ s x y, F s x → F s y → F s (rowMix x y)) → (graphOK d F ↔ ∃ U : Kernel S A, legal d U ∧ ∀ s, F s (row U s)) := FrontierRL.Model508.realize
#print axioms FrontierRL.Model508.realize
example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) [DecidableEq S] (i j k : I) (v w z : S → ℝ), graphOK d (localFit d i j k v w z) ↔ ∃ U, legal d U ∧ V d U i = v ∧ V d U j = w ∧ V d U k = z := FrontierRL.Model508.triple
#print axioms FrontierRL.Model508.triple
example : ∀ {S A I : Type} [Fintype S] [Fintype A] (d : Task S A I) [DecidableEq S] [DecidableEq A] [Fintype I], pair (returns d) (legal d) ↔ candidate d := FrontierRL.Model508.model_criterion
#print axioms FrontierRL.Model508.model_criterion
example : ∀ {γ t : ℝ}, 0 < γ → γ < 1 → 0 < t → switchReturn γ t t - switchReturn γ t (2*t) = t^2 * γ^2 / ((1-γ)*(1-γ+2*γ*t)*(1-γ+3*γ*t)) ∧ switchReturn γ t (2*t) < switchReturn γ t t := FrontierRL.Model508.quadratic
#print axioms FrontierRL.Model508.quadratic

end FrontierRL.Model508

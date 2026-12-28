import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
namespace FrontierRL.Shaping
noncomputable section

/- A configuration chooses one available edge in every state-action row.
   The active potentials are determined by the chosen equations. -/
def InjectiveRows {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ) : Prop :=
  ∀ (p : ∀ i, O i) (v : V), (∀ i, R i (p i) v = 0) → v = 0

def Axis {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (p : ∀ i, O i) (i : I) : Prop :=
  ∃ v : V, R i (p i) v ≠ 0 ∧ ∀ j, j ≠ i → R j (p j) v = 0

def Fits {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ) (p : ∀ i, O i) (v : V) : Prop :=
  ∀ i, R i (p i) v = F i (p i)

def Universal {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ) : Prop :=
  ∀ p : ∀ i, O i, ∃ v, Fits R F p v

def Potential {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ) : Prop :=
  ∃ v, ∀ i u, R i u v = F i u

def Marked {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (i : I) : Prop :=
  ∀ p, Axis R p i

theorem pinnedValue {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (inj : InjectiveRows R)
    (p : ∀ i, O i) (i : I) (h : ¬Axis R p i) (v w : V)
    (off : ∀ j, j ≠ i → R j (p j) v = R j (p j) w) : v = w := by
  have rest : ∀ j, j ≠ i → R j (p j) (v-w) = 0 := by
    intro j hj
    rw [map_sub,off j hj,sub_self]
  apply sub_eq_zero.mp
  apply inj p
  intro j
  by_cases eq : j = i
  · subst j
    by_contra bad
    exact h ⟨v-w,bad,rest⟩
  exact rest j eq

theorem axisAtReplacement {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (inj : InjectiveRows R)
    (p q : ∀ i, O i) (j : I) (off : ∀ k, k ≠ j → q k = p k)
    (v : V) (hv : R j (p j) v ≠ 0)
    (rest : ∀ k, k ≠ j → R k (p k) v = 0) :
    R j (q j) v ≠ 0 := by
  intro h
  have zero := inj q v (by
    intro k
    by_cases eq : k = j
    · subst k
      exact h
    rw [off k eq, rest k eq])
  exact hv (by rw [zero,map_zero])

theorem axisTransport {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (inj : InjectiveRows R)
    (p q : ∀ i, O i) (i j : I) (off : ∀ k, k ≠ j → q k = p k)
    (hi : Axis R p i) (hj : Axis R p j) : Axis R q i := by
  obtain ⟨v,hv,rest⟩ := hj
  have hq := axisAtReplacement R inj p q j off v hv rest
  by_cases eq : i = j
  · subst i
    refine ⟨v,hq,?_⟩
    intro k hk
    rw [off k hk,rest k hk]
  obtain ⟨w,hw,base⟩ := hi
  refine ⟨w - (R j (q j) w / R j (q j) v) • v, ?_, ?_⟩
  · rw [off i eq,map_sub,map_smul,rest i eq,smul_zero,sub_zero]
    exact hw
  intro k hk
  by_cases same : k = j
  · subst k
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hq,sub_self]
  rw [off k same,map_sub,map_smul,base k hk,rest k same,smul_zero,sub_self]

theorem axesOnSet {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (inj : InjectiveRows R)
    (s : Finset I) (p q : ∀ i, O i)
    (diff : ∀ j, p j ≠ q j → j ∈ s)
    (axes : ∀ j, p j ≠ q j → Axis R p j)
    (i : I) (hi : Axis R p i) : Axis R q i := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have same : p = q := by
      funext j
      by_contra h
      exact Finset.notMem_empty j (diff j h)
    rwa [← same]
  | @insert j s _ ih =>
    by_cases eq : p j = q j
    · apply ih p _ axes hi
      intro k hk
      have other : k ≠ j := by
        intro same
        subst k
        exact hk eq
      exact (Finset.mem_insert.mp (diff k hk)).resolve_left other
    let u := Function.update p j (q j)
    have off : ∀ k, k ≠ j → u k = p k := by
      intro k h
      exact Function.update_of_ne h _ _
    have old : ∀ k, u k ≠ q k → k ≠ j ∧ p k ≠ q k := by
      intro k hk
      have other : k ≠ j := by
        intro same
        subst k
        exact hk (Function.update_self _ _ _)
      exact ⟨other,by rwa [← off k other]⟩
    have step : ∀ k, Axis R p k → Axis R u k := by
      intro k h
      exact axisTransport R inj p u k j off h (axes j eq)
    apply ih u _ _ (step i hi)
    · intro k hk
      obtain ⟨other,prev⟩ := old k hk
      exact (Finset.mem_insert.mp (diff k prev)).resolve_left other
    intro k hk
    exact step k (axes k (old k hk).2)

theorem switchAtPinnedRow {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ) (inj : InjectiveRows R)
    (hu : Universal R F) (p q : ∀ i, O i) (i : I) (h : ¬Axis R p i)
    (off : ∀ j, j ≠ i → q j = p j) (v : V) (hv : Fits R F p v) :
    Fits R F q v := by
  obtain ⟨w,hw⟩ := hu q
  have eq : v = w := by
    apply pinnedValue R inj p i h
    intro j hj
    rw [hv j,← off j hj,hw j]
  exact eq.symm ▸ hw

theorem realizePinned {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ) (inj : InjectiveRows R)
    (hu : Universal R F) (v : V) (i : I)
    (q : ∀ j, O j) (hq : ¬Axis R q i)
    (s : Finset I) (p : ∀ j, O j) (hv : Fits R F p v)
    (diff : ∀ j, p j ≠ q j → j ∈ s) :
    ∀ a : O i, R i a v = F i a := by
  classical
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases hi : Axis R p i
    · have move : ∃ j, p j ≠ q j ∧ ¬Axis R p j := by
        by_contra! no
        exact hq (axesOnSet R inj s p q diff no i hi)
      obtain ⟨j,hj,pin⟩ := move
      let u := Function.update p j (q j)
      have off : ∀ k, k ≠ j → u k = p k := by
        intro k h
        exact Function.update_of_ne h _ _
      have fit := switchAtPinnedRow R F inj hu p u j pin off v hv
      apply ih (s.erase j) (Finset.erase_ssubset (diff j hj)) u fit
      intro k hk
      have other : k ≠ j := by
        intro same
        subst k
        exact hk (Function.update_self _ _ _)
      exact Finset.mem_erase.mpr ⟨other,diff k (by rwa [← off k other])⟩
    intro a
    have fit := switchAtPinnedRow R F inj hu p (Function.update p i a) i hi
      (fun _ hj => Function.update_of_ne hj _ _) v hv
    simpa only [Function.update_self] using fit i

theorem commonOnUnmarked {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    [Fintype I] (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ)
    (inj : InjectiveRows R) (hu : Universal R F) (p : ∀ i, O i) :
    ∃ v, Fits R F p v ∧ ∀ i, ¬Marked R i → ∀ a, R i a v = F i a := by
  classical
  obtain ⟨v,hv⟩ := hu p
  refine ⟨v,hv,?_⟩
  intro i hi
  obtain ⟨q,hq⟩ := not_forall.mp hi
  exact realizePinned R F inj hu v i q hq Finset.univ p hv
    (fun j _ => Finset.mem_univ j)

theorem fillMarked {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ) (v : V) (p : ∀ i, O i)
    (s : Finset I) (onAxes : ∀ i ∈ s, Axis R p i)
    (off : ∀ i ∉ s, R i (p i) v = F i (p i)) :
    ∃ w, Fits R F p w := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    exact ⟨v,fun i => off i (Finset.notMem_empty i)⟩
  | @insert i s _ ih =>
    obtain ⟨u,nonzero,rest⟩ := onAxes i (Finset.mem_insert_self i s)
    let c := (F i (p i) - R i (p i) v) / R i (p i) u
    apply ih (v + c • u) (fun j hj => onAxes j (Finset.mem_insert_of_mem hj))
    intro j hj
    rw [map_add,map_smul]
    by_cases same : j = i
    · subst j
      rw [smul_eq_mul]
      unfold c
      rw [div_mul_cancel₀ _ nonzero]
      ring
    rw [rest j same,smul_zero,add_zero]
    exact off j (by simpa only [Finset.mem_insert,not_or] using And.intro same hj)

theorem exactDecomposition {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    [Fintype I] (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ) (inj : InjectiveRows R)
    (p : ∀ i, O i) : Universal R F ↔
    ∃ v, ∀ i, ¬Marked R i → ∀ a, R i a v = F i a := by
  classical
  constructor
  · intro hu
    obtain ⟨v,_,h⟩ := commonOnUnmarked R F inj hu p
    exact ⟨v,h⟩
  rintro ⟨v,h⟩ q
  apply fillMarked R F v q (Finset.univ.filter (Marked R))
  · intro i hi
    exact (Finset.mem_filter.mp hi).2 q
  intro i hi
  exact h i (by simpa using hi) (q i)

theorem graphCriterion {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    [Fintype I] (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (inj : InjectiveRows R) (p : ∀ i, O i) :
    (∀ F, Universal R F → Potential R F) ↔
    ∀ i, Marked R i → ∀ a : O i, a = p i := by
  classical
  constructor
  · intro all i hi a
    by_contra ha
    let F : (j : I) → O j → ℝ := fun j b =>
      if j = i ∧ b ≠ p j then 1 else 0
    have hu : Universal R F := by
      apply (exactDecomposition R F inj p).mpr
      refine ⟨0,?_⟩
      intro j hj u
      have hne : j ≠ i := fun eq => hj (eq.symm ▸ hi)
      simp [F,hne]
    obtain ⟨v,hv⟩ := all F hu
    have zero : v = 0 := by
      apply inj p
      intro j
      rw [hv j]
      simp [F]
    have one := hv i a
    simp [zero,F,ha] at one
  intro cond F hu
  obtain ⟨v,base,h⟩ := commonOnUnmarked R F inj hu p
  refine ⟨v,?_⟩
  intro i a
  by_cases hi : Marked R i
  · rw [cond i hi a]
    exact base i
  exact h i hi a

/- Replace one pure row by any linear equation implied by all its pure
   equations. The joint kernel of the updated system must be zero. -/
theorem replaceEquation {I V A : Type} [AddCommGroup V] [Module ℝ V]
    (i : I) (R : I → V →ₗ[ℝ] ℝ) (f : I → ℝ)
    (r : A → V →ₗ[ℝ] ℝ) (g : A → ℝ) (u : A)
    (all : ∀ a, ∃ v, r a v = g a ∧ ∀ j, j ≠ i → R j v = f j)
    (blend : ∀ v, (∀ a, r a v = g a) → R i v = f i)
    (inj : ∀ v, (∀ j, R j v = 0) → v = 0) :
    ∃ v, ∀ j, R j v = f j := by
  classical
  obtain ⟨w,_,off⟩ := all u
  by_cases move : ∃ z, R i z ≠ 0 ∧ ∀ j, j ≠ i → R j z = 0
  · obtain ⟨z,hz,hrest⟩ := move
    refine ⟨w + ((f i - R i w) / R i z) • z, ?_⟩
    intro j
    rw [map_add,map_smul]
    by_cases hj : j = i
    · subst j
      rw [smul_eq_mul,div_mul_cancel₀ _ hz]
      ring
    rw [hrest j hj,smul_zero,add_zero,off j hj]
  refine ⟨w,?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    apply blend
    intro a
    obtain ⟨v,hv,hvoff⟩ := all a
    have rest : ∀ k, k ≠ i → R k (w-v) = 0 := by
      intro k hk
      rw [map_sub,off k hk,hvoff k hk,sub_self]
    have same : w = v := by
      apply sub_eq_zero.mp
      apply inj
      intro k
      by_cases hk : k = i
      · subst k
        by_contra h
        exact move ⟨w-v,h,rest⟩
      exact rest k hk
    rw [same,hv]
  exact off j hj

theorem blendConfigurations {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V]
    (R : (i : I) → O i → V →ₗ[ℝ] ℝ)
    (F : (i : I) → O i → ℝ)
    (B : I → V →ₗ[ℝ] ℝ) (d : I → ℝ)
    (possible : ∀ p : ∀ i, O i, ∃ v, ∀ i, R i (p i) v = F i (p i))
    (implied : ∀ i v, (∀ a, R i a v = F i a) → B i v = d i)
    (inj : ∀ (p : ∀ i, O i) (s : Finset I) (v : V), (∀ i ∈ s, B i v = 0) →
      (∀ i ∉ s, R i (p i) v = 0) → v = 0)
    (s : Finset I) (p : ∀ i, O i) :
    ∃ v, (∀ i ∈ s, B i v = d i) ∧ (∀ i ∉ s, R i (p i) v = F i (p i)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    obtain ⟨v,hv⟩ := possible p
    exact ⟨v,fun i hi => (Finset.notMem_empty i hi).elim,fun i _ => hv i⟩
  | @insert i s hi ih =>
    let G := fun j => if j ∈ insert i s then B j else R j (p j)
    let z := fun j => if j ∈ insert i s then d j else F j (p j)
    have full : ∀ v, (∀ j, G j v = 0) → v = 0 := by
      intro v hv
      apply inj p (insert i s)
      · intro j hj
        simpa only [G,if_pos hj] using hv j
      intro j hj
      simpa only [G,if_neg hj] using hv j
    have at_i : ∀ v, (∀ a, R i a v = F i a) → G i v = z i := by
      intro v hv
      simpa only [G,z,if_pos (Finset.mem_insert_self i s)] using implied i v hv
    have choices : ∀ a, ∃ v, R i a v = F i a ∧ ∀ j, j ≠ i → G j v = z j := by
      intro a
      obtain ⟨v,h1,h2⟩ := ih (Function.update p i a)
      refine ⟨v,by simpa only [Function.update_self] using h2 i hi,?_⟩
      intro j hj
      by_cases h : j ∈ s
      · have h' : j ∈ insert i s := Finset.mem_insert.mpr (Or.inr h)
        simpa only [G,z,if_pos h'] using h1 j h
      have h' : j ∉ insert i s := by simp [hj,h]
      simpa only [G,z,if_neg h',Function.update_of_ne hj] using h2 j h
    obtain ⟨v,hv⟩ := replaceEquation i G z (R i) (F i) (p i) choices at_i full
    refine ⟨v,?_,?_⟩
    · intro j hj
      simpa only [G,z,if_pos hj] using hv j
    intro j hj
    simpa only [G,z,if_neg hj] using hv j

def discountedEdge {S : Type} (c : ℝ) (s u : S) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v s - c * v u
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' z v := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

def expectedEdge {S A : Type} [Fintype A] (c : ℝ) (s : S)
    (out : A → S) (p : A → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a, p a • discountedEdge c s (out a)

theorem edgeExpectation {S A : Type} [Fintype A] (c : ℝ) (s : S)
    (out : A → S) (p : A → ℝ) (v : S → ℝ) :
    expectedEdge c s out p v = ∑ a, p a * (v s - c * v (out a)) := by
  simp only [expectedEdge,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem zeroExpectedEdge {S A : Type} [Fintype A] (c : ℝ) (s : S)
    (out : A → S) (p : A → ℝ) (v : S → ℝ) (nonneg : 0 ≤ c)
    (pos : ∀ a, 0 ≤ p a) (mass : ∑ a, p a = 1)
    (zero : expectedEdge c s out p v = 0)
    (M : ℝ) (bound : ∀ u, |v u| ≤ M) : |v s| ≤ c * M := by
  rw [edgeExpectation] at zero
  simp_rw [mul_sub] at zero
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul,sub_eq_zero] at zero
  rw [zero]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ a, p a * (c * M) := by
      exact Finset.sum_le_sum (fun a _ => by
        rw [abs_mul,abs_of_nonneg (pos a),abs_mul,abs_of_nonneg nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (bound _) nonneg) (pos a))
    _ = _ := by rw [← Finset.sum_mul,mass,one_mul]

theorem discountedUniqueness {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S)
    (P : (i : I) → O i → ℝ)
    (pos : ∀ i a, 0 ≤ P i a) (mass : ∀ i, ∑ a, P i a = 1)
    (p : ∀ i, O i) (rows : Finset I) (v : S → ℝ)
    (mixed : ∀ i ∈ rows, expectedEdge c (src i) (dst i) (P i) v = 0)
    (pure : ∀ i ∉ rows, discountedEdge c (src i) (dst i (p i)) v = 0) : v = 0 := by
  classical
  funext s
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun t => |v t|) ⟨s,Finset.mem_univ s⟩
  have bound : ∀ t, |v t| ≤ |v u| := fun t => hu t (Finset.mem_univ t)
  obtain ⟨i,hi⟩ := total u
  have step : |v (src i)| ≤ c * |v u| := by
    by_cases hr : i ∈ rows
    · exact zeroExpectedEdge c (src i) (dst i) (P i) v hc (pos i) (mass i)
        (mixed i hr) _ bound
    have eq : v (src i) - c * v (dst i (p i)) = 0 := pure i hr
    rw [sub_eq_zero.mp eq,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (bound _) hc
  rw [hi] at step
  have le : |v u| ≤ 0 := by
    by_contra! hm
    exact (not_lt.mpr step) (by simpa using mul_lt_mul_of_pos_right hc' hm)
  exact abs_nonpos_iff.mp ((bound s).trans le)

theorem pureKernelInjective {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S) :
    InjectiveRows (fun i a => discountedEdge c (src i) (dst i a)) := by
  classical
  intro p v hv
  let P := fun (i : I) (a : O i) => if a = p i then (1:ℝ) else 0
  have pos : ∀ i a, 0 ≤ P i a := by
    intro i a
    unfold P
    split <;> norm_num
  have mass : ∀ i, ∑ a, P i a = 1 := by
    intro i
    simp [P]
  apply discountedUniqueness c hc hc' src total dst P pos mass p ∅ v
  · intro i hi
    exact (Finset.notMem_empty i hi).elim
  exact fun i _ => hv i

def AllKernels {S I : Type} {O : I → Type} [∀ i, Fintype (O i)]
    (c : ℝ) (src : I → S) (dst : (i : I) → O i → S)
    (F : (i : I) → O i → ℝ) : Prop :=
  ∀ P : (i : I) → O i → ℝ, (∀ i a, 0 ≤ P i a) →
    (∀ i, ∑ a, P i a = 1) →
    ∃ v : S → ℝ, ∀ i, expectedEdge c (src i) (dst i) (P i) v = ∑ a, P i a * F i a

theorem deterministicSuffices {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S)
    (o : ∀ i, O i) (F : (i : I) → O i → ℝ) :
    AllKernels c src dst F ↔
      Universal (fun i a => discountedEdge c (src i) (dst i a)) F := by
  classical
  constructor
  · intro all p
    let P := fun (i : I) (a : O i) => if a = p i then (1:ℝ) else 0
    have pos : ∀ i a, 0 ≤ P i a := by
      intro i a
      unfold P
      split <;> norm_num
    have mass : ∀ i, ∑ a, P i a = 1 := by
      intro i
      simp [P]
    obtain ⟨v,h⟩ := all P pos mass
    refine ⟨v,?_⟩
    intro i
    change v (src i) - c * v (dst i (p i)) = F i (p i)
    simpa [edgeExpectation,P] using h i
  intro all P pos mass
  let B := fun i => expectedEdge c (src i) (dst i) (P i)
  let d := fun i => ∑ a, P i a * F i a
  have implies : ∀ i (v : S → ℝ),
      (∀ a, discountedEdge c (src i) (dst i a) v = F i a) → B i v = d i := by
    intro i v hv
    unfold B d
    rw [edgeExpectation]
    exact Finset.sum_congr rfl (fun a _ => congrArg (P i a * ·) (hv a))
  obtain ⟨v,h,_⟩ := blendConfigurations
    (fun i a => discountedEdge c (src i) (dst i a)) F B d all implies
    (discountedUniqueness c hc hc' src total dst P pos mass) Finset.univ o
  exact ⟨v,fun i => h i (Finset.mem_univ i)⟩

theorem invarianceGraph {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S)
    (o : ∀ i, O i) :
    (∀ F, AllKernels c src dst F →
      ∃ v : S → ℝ, ∀ i a, c * v (dst i a) - v (src i) = F i a) ↔
    ∀ i, (∀ p : ∀ j, O j, ∃ w : S → ℝ,
      w (src i) - c * w (dst i (p i)) ≠ 0 ∧
      ∀ j, j ≠ i → w (src j) - c * w (dst j (p j)) = 0) →
      ∀ a : O i, a = o i := by
  let R := fun i a => discountedEdge c (src i) (dst i a)
  have cond := graphCriterion R (pureKernelInjective c hc hc' src total dst) o
  constructor
  · intro h
    apply cond.mp
    intro F u
    obtain ⟨v,hv⟩ := h F ((deterministicSuffices c hc hc' src total dst o F).mpr u)
    refine ⟨-v,?_⟩
    intro i a
    change -v (src i) - c * -v (dst i a) = F i a
    rw [← hv i a]
    ring
  intro h F u
  have h' : ∀ i, Marked R i → ∀ a : O i, a = o i := h
  obtain ⟨v,hv⟩ := cond.mpr h' F ((deterministicSuffices c hc hc' src total dst o F).mp u)
  refine ⟨-v,?_⟩
  intro i a
  have eq : v (src i) - c * v (dst i a) = F i a := hv i a
  rw [← eq]
  simp only [Pi.neg_apply]
  ring

/- A nonnegative linear functional of row rewards is an occupancy
   measure. Its value on every potential test is prescribed by μ. -/
def Flow {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ)
    (D : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ r : I → ℝ, (∀ i, 0 ≤ r i) → 0 ≤ D r) ∧
    ∀ v, D (fun i => R i v) = ∑ s, μ s * v s

def Best {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ)
    (r : I → ℝ) (D : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  Flow R μ D ∧ ∀ H, Flow R μ H → H r ≤ D r

def Invariant {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ) : Prop :=
  ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → (∑ s, μ s) = 1 →
    ∀ r D, Best R μ (r + f) D ↔ Best R μ r D

theorem constantShift {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ)
    (v : S → ℝ) (hv : ∀ i, R i v = f i) :
    Invariant R f := by
  intro μ _ _ r D
  have const : ∀ H, Flow R μ H → H f = ∑ s, μ s * v s := by
    intro H admissible
    exact (congrArg H (funext hv)).symm.trans (admissible.2 v)
  constructor
  · rintro ⟨h,b⟩
    refine ⟨h,?_⟩
    intro H a
    have ineq := b H a
    rwa [map_add,map_add,const D h,const H a,add_le_add_iff_right] at ineq
  rintro ⟨h,b⟩
  refine ⟨h,?_⟩
  intro H a
  rw [map_add,map_add,const D h,const H a,add_le_add_iff_right]
  exact b H a

def SolvesRows {S I : Type} (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (p : S → I)
    (L : (I → ℝ) →ₗ[ℝ] (S → ℝ)) : Prop :=
  (∀ v, L (fun i => R i v) = v) ∧
  (∀ r s, R (p s) (L r) = r (p s)) ∧
  (∀ r : I → ℝ, (∀ i, 0 ≤ r i) → ∀ s, 0 ≤ L r s)

theorem policyInverse {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (p : S → I)
    (mono : ∀ v, (∀ s, 0 ≤ R (p s) v) → ∀ s, 0 ≤ v s) :
    ∃ L, SolvesRows R p L := by
  let A : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun s => R (p s)
  have inj : Function.Injective A := by
    intro v w he
    have pos : ∀ s, 0 ≤ R (p s) (v - w) := by
      intro s
      have h : R (p s) v = R (p s) w := congrFun he s
      rw [map_sub,h,sub_self]
    have neg : ∀ s, 0 ≤ R (p s) (w - v) := by
      intro s
      have h : R (p s) v = R (p s) w := congrFun he s
      rw [map_sub,h,sub_self]
    ext s
    exact le_antisymm (sub_nonneg.mp (mono (w-v) neg s)) (sub_nonneg.mp (mono (v-w) pos s))
  let E := LinearEquiv.ofBijective A ⟨inj,LinearMap.surjective_of_injective inj⟩
  let take : (I → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun s => LinearMap.proj (p s)
  let L := E.symm.toLinearMap.comp take
  have spec : ∀ r s, R (p s) (L r) = r (p s) := by
    intro r s
    exact congrFun (E.apply_symm_apply (take r)) s
  refine ⟨L,?_,spec,?_⟩
  · intro v
    exact E.symm_apply_apply v
  intro r hr
  apply mono
  intro s
  rw [spec]
  exact hr _

theorem policyAttains {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ)
    (inv : Invariant R f) (p : S → I) (L : (I → ℝ) →ₗ[ℝ] (S → ℝ))
    (sol : SolvesRows R p L) (s : S) (μ : S → ℝ) (nonneg : ∀ t, 0 ≤ μ t)
    (unit : ∑ t, μ t = 1) (point : ∀ v : S → ℝ, ∑ t, μ t * v t = v s) :
    Best R μ f ((LinearMap.proj s).comp L) := by
  let D : (I → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj s).comp L
  have adm : Flow R μ D := by
    refine ⟨fun r hr => sol.2.2 r hr s,?_⟩
    intro v
    change L (fun i => R i v) s = _
    rw [sol.1,point]
  have optimal : Best R μ 0 D := by
    refine ⟨adm,?_⟩
    intro H _
    rw [map_zero,map_zero]
  simpa using (inv μ nonneg unit 0 D).mpr optimal

theorem sameValue {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ)
    (inv : Invariant R f) (p q : S → I) (L K : (I → ℝ) →ₗ[ℝ] (S → ℝ))
    (lp : SolvesRows R p L) (kq : SolvesRows R q K) :
    L f = K f := by
  classical
  funext s
  let μ := fun t : S => if t = s then (1:ℝ) else 0
  have nonneg : ∀ t, 0 ≤ μ t := by
    intro t
    unfold μ
    split <;> norm_num
  have unit : ∑ t, μ t = 1 := by simp [μ]
  have point : ∀ v : S → ℝ, ∑ t, μ t * v t = v s := by
    intro v
    simp [μ]
  have left := policyAttains R f inv p L lp s μ nonneg unit point
  have right := policyAttains R f inv q K kq s μ nonneg unit point
  exact le_antisymm (right.2 _ left.1) (left.2 _ right.1)

theorem shiftIff {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ) (src : I → S)
    (total : Function.Surjective src)
    (mono : ∀ p : S → I, (∀ s, src (p s) = s) →
      ∀ v, (∀ s, 0 ≤ R (p s) v) → ∀ s, 0 ≤ v s) :
    Invariant R f ↔ ∃ v, ∀ i, R i v = f i := by
  classical
  constructor
  · intro h
    let p := Function.surjInv total
    have hp : ∀ s, src (p s) = s := Function.rightInverse_surjInv total
    obtain ⟨L,hl⟩ := policyInverse R p (mono p hp)
    refine ⟨L f,?_⟩
    intro i
    let q := Function.update p (src i) i
    have atI : q (src i) = i := by simp [q]
    have good : ∀ s, src (q s) = s := by
      intro s
      by_cases e : s = src i
      · rw [e,atI]
      rw [show q s = p s from Function.update_of_ne e _ _,hp]
    obtain ⟨K,hk⟩ := policyInverse R q (mono q good)
    rw [sameValue R f h p q L K hl hk]
    simpa only [atI] using hk.2.1 f (src i)
  rintro ⟨v,hv⟩
  exact constantShift R f v hv

theorem policyPositive {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (pos : ∀ i a, 0 ≤ P i a) (mass : ∀ i, ∑ a, P i a = 1)
    (p : S → I) (hp : ∀ s, src (p s) = s) (v : S → ℝ)
    (hv : ∀ s, 0 ≤ expectedEdge c (src (p s)) (dst (p s)) (P (p s)) v) :
    ∀ s, 0 ≤ v s := by
  classical
  intro s
  obtain ⟨u,_,small⟩ := Finset.exists_min_image Finset.univ v ⟨s,Finset.mem_univ s⟩
  have eq := hv u
  rw [edgeExpectation,hp] at eq
  have step : 0 ≤ v u - c * v u := by
    refine eq.trans ?_
    calc
      _ ≤ ∑ a, P (p u) a * (v u - c * v u) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
          (sub_le_sub_left (mul_le_mul_of_nonneg_left
            (small _ (Finset.mem_univ _)) hc) _) (pos _ _))
      _ = _ := by rw [← Finset.sum_mul,mass,one_mul]
  refine le_trans ?_ (small s (Finset.mem_univ s))
  by_contra! neg
  have hs : v u < c * v u := by simpa using mul_lt_mul_of_neg_right hc' neg
  exact (not_lt.mpr (sub_nonneg.mp step)) hs

def rewardAverage {I : Type} {O : I → Type} [∀ i, Fintype (O i)]
    (P F : (i : I) → O i → ℝ) (i : I) : ℝ :=
  ∑ a, P i a * F i a

def Preserves {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (src : I → S) (dst : (i : I) → O i → S)
    (F : (i : I) → O i → ℝ) : Prop :=
  ∀ P : (i : I) → O i → ℝ, (∀ i a, 0 ≤ P i a) →
    (∀ i, ∑ a, P i a = 1) →
    ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → (∑ s, μ s) = 1 →
    ∀ G D, Best (fun i => expectedEdge c (src i) (dst i) (P i)) μ (rewardAverage P (G + F)) D ↔
      Best (fun i => expectedEdge c (src i) (dst i) (P i)) μ (rewardAverage P G) D

theorem meanShift {I : Type} {O : I → Type} [∀ i, Fintype (O i)]
    (P G F : (i : I) → O i → ℝ) :
    rewardAverage P (G + F) = rewardAverage P G + rewardAverage P F := by
  funext i
  simp only [rewardAverage,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem fullShift {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S) (F : (i : I) → O i → ℝ) :
    Preserves c src dst F ↔ AllKernels c src dst F := by
  have rule : ∀ P : (i : I) → O i → ℝ, (∀ i a, 0 ≤ P i a) →
      (∀ i, ∑ a, P i a = 1) →
      (Invariant (fun i => expectedEdge c (src i) (dst i) (P i)) (rewardAverage P F) ↔
       ∃ v : S → ℝ, ∀ i, expectedEdge c (src i) (dst i) (P i) v = ∑ a, P i a * F i a) :=
    fun P pos mass => shiftIff _ _ src total (policyPositive c hc hc' src dst P pos mass)
  constructor
  · intro inv P pos mass
    apply (rule P pos mass).mp
    intro μ hμ unit r D
    let G := fun (i : I) (_ : O i) => r i
    have mean : rewardAverage P G = r := by
      funext i
      unfold rewardAverage G
      rw [← Finset.sum_mul,mass,one_mul]
    simpa only [meanShift,mean] using inv P pos mass μ hμ unit G D
  intro kernels P pos mass μ hμ unit G D
  rw [meanShift]
  exact (rule P pos mass).mpr (kernels P pos mass) μ hμ unit _ D

theorem gradientSafe {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (src : I → S) (dst : (i : I) → O i → S)
    (φ : S → ℝ) :
    Preserves c src dst (fun i a => c * φ (dst i a) - φ (src i)) := by
  intro P _ _ μ hμ unit G D
  rw [meanShift]
  apply constantShift (fun i => expectedEdge c (src i) (dst i) (P i)) _ (-φ) _ μ hμ unit
  intro i
  rw [edgeExpectation]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.neg_apply]
  ring

theorem optimalityCharacterization {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S) (o : ∀ i, O i) :
    (∀ F, Preserves c src dst F ↔
      ∃ v : S → ℝ, ∀ i a, c * v (dst i a) - v (src i) = F i a) ↔
    ∀ i, (∀ p : ∀ j, O j, ∃ w : S → ℝ,
      w (src i) - c * w (dst i (p i)) ≠ 0 ∧
      ∀ j, j ≠ i → w (src j) - c * w (dst j (p j)) = 0) →
      ∀ a : O i, a = o i := by
  rw [← invarianceGraph c hc hc' src total dst o]
  constructor
  · intro h F all
    exact (h F).mp ((fullShift c hc hc' src total dst F).mpr all)
  intro h F
  constructor
  · intro inv
    exact h F ((fullShift c hc hc' src total dst F).mp inv)
  rintro ⟨v,hv⟩
  rw [← show (fun i a => c * v (dst i a) - v (src i)) = F from
    funext (fun i => funext (hv i))]
  exact gradientSafe c src dst v

/- A stream records the state-action law before each transition.
   For R = source evaluation minus discounted expected next-state
   evaluation, paths satisfy the usual one-step marginal constraints. -/
def Law {I : Type} (d : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ f : I → ℝ, (∀ i, 0 ≤ f i) → 0 ≤ d f) ∧ d 1 = 1

def Legal {S I : Type} [Fintype S] (c : ℝ) (src : I → S)
    (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ) (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ t, Law (d t)) ∧
  (∀ v : S → ℝ, d 0 (fun i => v (src i)) = ∑ s, μ s * v s) ∧
  (∀ t (v : S → ℝ), d t (fun i => R i v) =
    d t (fun i => v (src i)) - c * d (t+1) (fun i => v (src i)))

def returns {I : Type} (c : ℝ) (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ)
    (r : I → ℝ) : ℝ := ∑' t, c ^ t * d t r

theorem lawBound {I : Type} (d : (I → ℝ) →ₗ[ℝ] ℝ)
    (h : Law d) (r : I → ℝ) (M : ℝ) (bound : ∀ i, |r i| ≤ M) : |d r| ≤ M := by
  have hc : d (M • (1 : I → ℝ)) = M := by rw [map_smul,h.2,smul_eq_mul,mul_one]
  have left := h.1 (M • (1 : I → ℝ) + r) (fun i => by
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    linarith [(abs_le.mp (bound i)).1])
  have right := h.1 (M • (1 : I → ℝ) - r) (fun i => by
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact sub_nonneg.mpr (abs_le.mp (bound i)).2)
  rw [map_add,hc] at left
  rw [map_sub,hc] at right
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem payoffSummable {I : Type} [Fintype I] (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) (h : ∀ t, Law (d t)) (r : I → ℝ) :
    Summable (fun t : ℕ => c ^ t * d t r) := by
  let M := ∑ i, |r i|
  have bound : ∀ i, |r i| ≤ M := by
    intro i
    exact Finset.single_le_sum (f := fun j => |r j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  apply summable_abs_iff.mp
  refine Summable.of_nonneg_of_le (fun t => abs_nonneg _) ?_
    ((summable_geometric_of_lt_one hc hc').mul_right M)
  intro t
  rw [abs_mul,abs_of_nonneg (pow_nonneg hc t)]
  exact mul_le_mul_of_nonneg_left (lawBound (d t) (h t) r M bound) (pow_nonneg hc t)

theorem discountedFlow {S I : Type} [Fintype S] (c : ℝ) (src : I → S)
    (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ) [Fintype I] (hc : 0 ≤ c) (hc' : c < 1)
    (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) (ok : Legal c src R μ d)
    (v : S → ℝ) :
    returns c d (fun i => R i v) = ∑ s, μ s * v s := by
  let g := fun i => v (src i)
  let b := fun n : ℕ => c ^ n * d n g
  have summable : Summable b := payoffSummable c hc hc' d ok.1 g
  have tail : Summable (fun n => b (n + 1)) := (summable_nat_add_iff 1).mpr summable
  have eq : (fun t : ℕ => c ^ t * d t (fun i => R i v)) = fun t => b t - b (t+1) := by
    funext t
    rw [ok.2.2]
    simp only [b,g,pow_succ]
    ring
  unfold returns
  rw [eq,summable.tsum_sub tail,summable.tsum_eq_zero_add,add_sub_cancel_right]
  simpa only [b,g,pow_zero,one_mul] using ok.2.1 v

def nextLaw {S I : Type} {O : I → Type} [∀ i, Fintype (O i)]
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (p : S → I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => ∑ a, P i a • LinearMap.proj (p (dst i a))

def play {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (p : S → I) (μ : S → ℝ) : ℕ → (I → ℝ) →ₗ[ℝ] ℝ
  | 0 => ∑ s, μ s • LinearMap.proj (p s)
  | t+1 => (play dst P p μ t).comp (nextLaw dst P p)

theorem playStart {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (p : S → I) (μ : S → ℝ) (r : I → ℝ) :
    play dst P p μ 0 r = ∑ s, μ s * r (p s) := by
  simp [play,LinearMap.sum_apply]

theorem playStep {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (p : S → I) (μ : S → ℝ) (r : I → ℝ) (t : ℕ) :
    play dst P p μ (t+1) r = play dst P p μ t (fun i => ∑ a, P i a * r (p (dst i a))) := by
  rw [play,LinearMap.comp_apply]
  apply congrArg (play dst P p μ t)
  funext i
  simp [nextLaw,LinearMap.sum_apply]

theorem playOnPolicy {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (p : S → I) (μ : S → ℝ) (r q : I → ℝ) (same : ∀ s, r (p s) = q (p s)) (t : ℕ) :
    play dst P p μ t r = play dst P p μ t q := by
  cases t with
  | zero => simp only [playStart,same]
  | succ t => simp only [playStep,same]

theorem playLaw {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (p : S → I) (μ : S → ℝ) (pos : ∀ i a, 0 ≤ P i a) (mass : ∀ i, ∑ a, P i a = 1)
    (hμ : ∀ s, 0 ≤ μ s) (unit : ∑ s, μ s = 1) (t : ℕ) :
    Law (play dst P p μ t) := by
  induction t with
  | zero =>
    constructor
    · intro r h
      rw [playStart]
      exact Finset.sum_nonneg (fun s _ => mul_nonneg (hμ s) (h _))
    simpa only [playStart,Pi.one_apply,mul_one] using unit
  | succ t h =>
    constructor
    · intro r hr
      rw [playStep]
      exact h.1 _ (fun i => Finset.sum_nonneg (fun a _ => mul_nonneg (pos i a) (hr _)))
    rw [playStep]
    simp_rw [Pi.one_apply,mul_one,mass]
    exact h.2

theorem playsAreLegal {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (p : S → I) (μ : S → ℝ) (c : ℝ) (src : I → S) (hp : ∀ s, src (p s) = s)
    (pos : ∀ i a, 0 ≤ P i a) (mass : ∀ i, ∑ a, P i a = 1)
    (hμ : ∀ s, 0 ≤ μ s) (unit : ∑ s, μ s = 1) :
    Legal c src (fun i => expectedEdge c (src i) (dst i) (P i)) μ (play dst P p μ) := by
  refine ⟨playLaw dst P p μ pos mass hμ unit,?_,?_⟩
  · intro v
    simp only [playStart,hp]
  intro t v
  rw [playStep]
  simp_rw [hp]
  change _ = _ - c • (play dst P p μ t (fun i => ∑ a, P i a * v (dst i a)))
  rw [← map_smul,← map_sub]
  apply congrArg (play dst P p μ t)
  funext i
  simp only [edgeExpectation,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul,Finset.mul_sum]
  exact congrArg (v (src i) - ·) (Finset.sum_congr rfl (fun a _ => by ring))

def OptimalStream {S I : Type} [Fintype S] (c : ℝ) (src : I → S)
    (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ) (r : I → ℝ) (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  Legal c src R μ d ∧ ∀ e, Legal c src R μ e → returns c e r ≤ returns c d r

def PathInvariant {S I : Type} [Fintype S] (c : ℝ) (src : I → S)
    (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ) : Prop :=
  ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → (∑ s, μ s) = 1 →
    ∀ r d, OptimalStream c src R μ (r + f) d ↔ OptimalStream c src R μ r d

theorem pathAdd {S I : Type} [Fintype S] (c : ℝ) (src : I → S)
    (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ) [Fintype I] (hc : 0 ≤ c) (hc' : c < 1)
    (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) (ok : Legal c src R μ d)
    (r f : I → ℝ) :
    returns c d (r + f) = returns c d r + returns c d f := by
  unfold returns
  simp_rw [map_add,mul_add]
  exact (payoffSummable c hc hc' d ok.1 r).tsum_add (payoffSummable c hc hc' d ok.1 f)

theorem streamSafe {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) [Fintype I] (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (src : I → S) (v : S → ℝ) :
    PathInvariant c src R (fun i => R i v) := by
  intro μ _ _ r d
  constructor
  · rintro ⟨h,b⟩
    refine ⟨h,?_⟩
    intro e a
    have le := b e a
    rwa [pathAdd c src R μ hc hc' e a,pathAdd c src R μ hc hc' d h,
      discountedFlow c src R μ hc hc' e a,discountedFlow c src R μ hc hc' d h,
      add_le_add_iff_right] at le
  rintro ⟨h,b⟩
  refine ⟨h,?_⟩
  intro e a
  rw [pathAdd c src R μ hc hc' e a,pathAdd c src R μ hc hc' d h,
    discountedFlow c src R μ hc hc' e a,discountedFlow c src R μ hc hc' d h,
    add_le_add_iff_right]
  exact b e a

theorem allTie {S I : Type} [Fintype S] (c : ℝ) (src : I → S)
    (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ) (f : I → ℝ) (inv : PathInvariant c src R f)
    (pos : ∀ s, 0 ≤ μ s) (unit : ∑ s, μ s = 1)
    (d e : ℕ → (I → ℝ) →ₗ[ℝ] ℝ)
    (hd : Legal c src R μ d) (he : Legal c src R μ e) :
    returns c d f = returns c e f := by
  have opt : ∀ q, Legal c src R μ q → OptimalStream c src R μ f q := by
    intro q hq
    have good : OptimalStream c src R μ 0 q := by
      refine ⟨hq,?_⟩
      intro z _
      simp [returns]
    simpa only [zero_add] using (inv μ pos unit 0 q).mpr good
  exact le_antisymm ((opt e he).2 d hd) ((opt d hd).2 e he)

theorem pureValue {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (p : S → I) (μ : S → ℝ) [Fintype I] (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (src : I → S) (hp : ∀ s, src (p s) = s)
    (pos : ∀ i a, 0 ≤ P i a) (mass : ∀ i, ∑ a, P i a = 1)
    (hμ : ∀ s, 0 ≤ μ s) (unit : ∑ s, μ s = 1)
    (r : I → ℝ) (v : S → ℝ)
    (hv : ∀ s, expectedEdge c (src (p s)) (dst (p s)) (P (p s)) v = r (p s)) :
    returns c (play dst P p μ) r = ∑ s, μ s * v s := by
  rw [← discountedFlow _ _ _ _ hc hc' _ (playsAreLegal dst P p μ c src hp pos mass hμ unit) v]
  unfold returns
  exact tsum_congr (fun t => congrArg (c ^ t * ·) (playOnPolicy dst P p μ _ _
    (fun s => (hv s).symm) t))

theorem fixedStreamIff {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ)
    (pos : ∀ i a, 0 ≤ P i a) (mass : ∀ i, ∑ a, P i a = 1) (f : I → ℝ) :
    PathInvariant c src (fun i => expectedEdge c (src i) (dst i) (P i)) f ↔
      ∃ v, ∀ i, expectedEdge c (src i) (dst i) (P i) v = f i := by
  classical
  let R := fun i => expectedEdge c (src i) (dst i) (P i)
  constructor
  · intro h
    let p := Function.surjInv total
    have hp : ∀ s, src (p s) = s := Function.rightInverse_surjInv total
    have step := policyPositive c hc hc' src dst P pos mass
    obtain ⟨L,hl⟩ := policyInverse R p (step p hp)
    refine ⟨L f,?_⟩
    intro i
    let q := Function.update p (src i) i
    have atI : q (src i) = i := by simp [q]
    have good : ∀ s, src (q s) = s := by
      intro s
      by_cases e : s = src i
      · rw [e,atI]
      rw [show q s = p s from Function.update_of_ne e _ _,hp]
    obtain ⟨K,hk⟩ := policyInverse R q (step q good)
    have equal : L f = K f := by
      funext s
      let μ := fun t : S => if t = s then (1:ℝ) else 0
      have nonneg : ∀ t, 0 ≤ μ t := by
        intro t
        unfold μ
        split <;> norm_num
      have unit : ∑ t, μ t = 1 := by simp [μ]
      have e := allTie c src R μ f h nonneg unit _ _
        (playsAreLegal dst P p μ c src hp pos mass nonneg unit)
        (playsAreLegal dst P q μ c src good pos mass nonneg unit)
      rw [pureValue dst P p μ c hc hc' src hp pos mass nonneg unit f (L f) (hl.2.1 f),
          pureValue dst P q μ c hc hc' src good pos mass nonneg unit f (K f) (hk.2.1 f)] at e
      simpa [μ] using e
    rw [equal]
    simpa only [atI] using hk.2.1 f (src i)
  rintro ⟨v,hv⟩
  rw [← funext hv]
  exact streamSafe R c hc hc' src v

def PolicyPreserving {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (src : I → S) (dst : (i : I) → O i → S)
    (F : (i : I) → O i → ℝ) : Prop :=
  ∀ P : (i : I) → O i → ℝ, (∀ i a, 0 ≤ P i a) →
    (∀ i, ∑ a, P i a = 1) →
    ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → (∑ s, μ s) = 1 →
    ∀ G d, OptimalStream c src (fun i => expectedEdge c (src i) (dst i) (P i)) μ
      (rewardAverage P (G + F)) d ↔
      OptimalStream c src (fun i => expectedEdge c (src i) (dst i) (P i)) μ (rewardAverage P G) d

theorem equivalentTests {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S) (F : (i : I) → O i → ℝ) :
    PolicyPreserving c src dst F ↔ Preserves c src dst F := by
  rw [fullShift c hc hc' src total dst]
  constructor
  · intro inv P pos mass
    apply (fixedStreamIff c hc hc' src total dst P pos mass (rewardAverage P F)).mp
    intro μ hμ unit r d
    let G := fun (i : I) (_ : O i) => r i
    have mean : rewardAverage P G = r := by
      funext i
      unfold rewardAverage G
      rw [← Finset.sum_mul,mass,one_mul]
    simpa only [meanShift,mean] using inv P pos mass μ hμ unit G d
  intro all P pos mass μ hμ unit G d
  rw [meanShift]
  exact (fixedStreamIff c hc hc' src total dst P pos mass (rewardAverage P F)).mpr
    (all P pos mass) μ hμ unit _ d

theorem universalSpace {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S) (o : ∀ i, O i)
    (F : (i : I) → O i → ℝ) :
    PolicyPreserving c src dst F ↔
    ∃ v : S → ℝ, ∀ i, ¬Marked (fun j a => discountedEdge c (src j) (dst j a)) i →
      ∀ a, v (src i) - c * v (dst i a) = F i a := by
  rw [equivalentTests c hc hc' src total dst,fullShift c hc hc' src total dst,
    deterministicSuffices c hc hc' src total dst o]
  exact exactDecomposition _ F (pureKernelInjective c hc hc' src total dst) o

theorem policyGraph {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)]
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) (src : I → S)
    (total : Function.Surjective src) (dst : (i : I) → O i → S) (o : ∀ i, O i) :
    (∀ F, PolicyPreserving c src dst F ↔
      ∃ v : S → ℝ, ∀ i a, c * v (dst i a) - v (src i) = F i a) ↔
    ∀ i, (∀ p : ∀ j, O j, ∃ w : S → ℝ,
      w (src i) - c * w (dst i (p i)) ≠ 0 ∧
      ∀ j, j ≠ i → w (src j) - c * w (dst j (p j)) = 0) →
      ∀ a : O i, a = o i := by
  simp_rw [equivalentTests c hc hc' src total dst]
  exact optimalityCharacterization c hc hc' src total dst o

end

-- Target comparisons and dependency checks.
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (_inj : InjectiveRows R) (p : ∀ i, O i) (i : I) (_h : ¬Axis R p i) (v w : V) (_off : ∀ j, j ≠ i → R j (p j) v = R j (p j) w), v = w := FrontierRL.Shaping.pinnedValue
#print axioms FrontierRL.Shaping.pinnedValue
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (_inj : InjectiveRows R) (p q : ∀ i, O i) (j : I) (_off : ∀ k, k ≠ j → q k = p k) (v : V) (_hv : R j (p j) v ≠ 0) (_rest : ∀ k, k ≠ j → R k (p k) v = 0), R j (q j) v ≠ 0 := FrontierRL.Shaping.axisAtReplacement
#print axioms FrontierRL.Shaping.axisAtReplacement
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (_inj : InjectiveRows R) (p q : ∀ i, O i) (i j : I) (_off : ∀ k, k ≠ j → q k = p k) (_hi : Axis R p i) (_hj : Axis R p j), Axis R q i := FrontierRL.Shaping.axisTransport
#print axioms FrontierRL.Shaping.axisTransport
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (_inj : InjectiveRows R) (s : Finset I) (p q : ∀ i, O i) (_diff : ∀ j, p j ≠ q j → j ∈ s) (_axes : ∀ j, p j ≠ q j → Axis R p j) (i : I) (_hi : Axis R p i), Axis R q i := FrontierRL.Shaping.axesOnSet
#print axioms FrontierRL.Shaping.axesOnSet
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (F : (i : I) → O i → ℝ) (_inj : InjectiveRows R) (_hu : Universal R F) (p q : ∀ i, O i) (i : I) (_h : ¬Axis R p i) (_off : ∀ j, j ≠ i → q j = p j) (v : V) (_hv : Fits R F p v), Fits R F q v := FrontierRL.Shaping.switchAtPinnedRow
#print axioms FrontierRL.Shaping.switchAtPinnedRow
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (F : (i : I) → O i → ℝ) (_inj : InjectiveRows R) (_hu : Universal R F) (v : V) (i : I) (q : ∀ j, O j) (_hq : ¬Axis R q i) (s : Finset I) (p : ∀ j, O j) (_hv : Fits R F p v) (_diff : ∀ j, p j ≠ q j → j ∈ s), ∀ a : O i, R i a v = F i a := FrontierRL.Shaping.realizePinned
#print axioms FrontierRL.Shaping.realizePinned
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (F : (i : I) → O i → ℝ) (_inj : InjectiveRows R) (_hu : Universal R F) (p : ∀ i, O i), ∃ v, Fits R F p v ∧ ∀ i, ¬Marked R i → ∀ a, R i a v = F i a := FrontierRL.Shaping.commonOnUnmarked
#print axioms FrontierRL.Shaping.commonOnUnmarked
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (F : (i : I) → O i → ℝ) (v : V) (p : ∀ i, O i) (s : Finset I) (_onAxes : ∀ i ∈ s, Axis R p i) (_off : ∀ i ∉ s, R i (p i) v = F i (p i)), ∃ w, Fits R F p w := FrontierRL.Shaping.fillMarked
#print axioms FrontierRL.Shaping.fillMarked
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (F : (i : I) → O i → ℝ) (_inj : InjectiveRows R) (_p : ∀ i, O i), Universal R F ↔ ∃ v, ∀ i, ¬Marked R i → ∀ a, R i a v = F i a := FrontierRL.Shaping.exactDecomposition
#print axioms FrontierRL.Shaping.exactDecomposition
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (_inj : InjectiveRows R) (p : ∀ i, O i), (∀ F, Universal R F → Potential R F) ↔ ∀ i, Marked R i → ∀ a : O i, a = p i := FrontierRL.Shaping.graphCriterion
#print axioms FrontierRL.Shaping.graphCriterion
example : ∀ {I V A : Type} [AddCommGroup V] [Module ℝ V] (i : I) (R : I → V →ₗ[ℝ] ℝ) (f : I → ℝ) (r : A → V →ₗ[ℝ] ℝ) (g : A → ℝ) (_u : A) (_all : ∀ a, ∃ v, r a v = g a ∧ ∀ j, j ≠ i → R j v = f j) (_blend : ∀ v, (∀ a, r a v = g a) → R i v = f i) (_inj : ∀ v, (∀ j, R j v = 0) → v = 0), ∃ v, ∀ j, R j v = f j := FrontierRL.Shaping.replaceEquation
#print axioms FrontierRL.Shaping.replaceEquation
example : ∀ {I : Type} {O : I → Type} {V : Type} [AddCommGroup V] [Module ℝ V] (R : (i : I) → O i → V →ₗ[ℝ] ℝ) (F : (i : I) → O i → ℝ) (B : I → V →ₗ[ℝ] ℝ) (d : I → ℝ) (_possible : ∀ p : ∀ i, O i, ∃ v, ∀ i, R i (p i) v = F i (p i)) (_implied : ∀ i v, (∀ a, R i a v = F i a) → B i v = d i) (_inj : ∀ (p : ∀ i, O i) (s : Finset I) (v : V), (∀ i ∈ s, B i v = 0) → (∀ i ∉ s, R i (p i) v = 0) → v = 0) (s : Finset I) (p : ∀ i, O i), ∃ v, (∀ i ∈ s, B i v = d i) ∧ (∀ i ∉ s, R i (p i) v = F i (p i)) := FrontierRL.Shaping.blendConfigurations
#print axioms FrontierRL.Shaping.blendConfigurations
example : ∀ {S A : Type} [Fintype A] (c : ℝ) (s : S) (out : A → S) (p : A → ℝ) (v : S → ℝ), expectedEdge c s out p v = ∑ a, p a * (v s - c * v (out a)) := FrontierRL.Shaping.edgeExpectation
#print axioms FrontierRL.Shaping.edgeExpectation
example : ∀ {S A : Type} [Fintype A] (c : ℝ) (s : S) (out : A → S) (p : A → ℝ) (v : S → ℝ) (_nonneg : 0 ≤ c) (_pos : ∀ a, 0 ≤ p a) (_mass : ∑ a, p a = 1) (_zero : expectedEdge c s out p v = 0) (M : ℝ) (_bound : ∀ u, |v u| ≤ M), |v s| ≤ c * M := FrontierRL.Shaping.zeroExpectedEdge
#print axioms FrontierRL.Shaping.zeroExpectedEdge
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (_pos : ∀ i a, 0 ≤ P i a) (_mass : ∀ i, ∑ a, P i a = 1) (p : ∀ i, O i) (rows : Finset I) (v : S → ℝ) (_mixed : ∀ i ∈ rows, expectedEdge c (src i) (dst i) (P i) v = 0) (_pure : ∀ i ∉ rows, discountedEdge c (src i) (dst i (p i)) v = 0), v = 0 := FrontierRL.Shaping.discountedUniqueness
#print axioms FrontierRL.Shaping.discountedUniqueness
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S), InjectiveRows (fun i a => discountedEdge c (src i) (dst i a)) := FrontierRL.Shaping.pureKernelInjective
#print axioms FrontierRL.Shaping.pureKernelInjective
example : ∀ {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (_o : ∀ i, O i) (F : (i : I) → O i → ℝ), AllKernels c src dst F ↔ Universal (fun i a => discountedEdge c (src i) (dst i a)) F := FrontierRL.Shaping.deterministicSuffices
#print axioms FrontierRL.Shaping.deterministicSuffices
example : ∀ {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (o : ∀ i, O i), (∀ F, AllKernels c src dst F → ∃ v : S → ℝ, ∀ i a, c * v (dst i a) - v (src i) = F i a) ↔ ∀ i, (∀ p : ∀ j, O j, ∃ w : S → ℝ, w (src i) - c * w (dst i (p i)) ≠ 0 ∧ ∀ j, j ≠ i → w (src j) - c * w (dst j (p j)) = 0) → ∀ a : O i, a = o i := FrontierRL.Shaping.invarianceGraph
#print axioms FrontierRL.Shaping.invarianceGraph
example : ∀ {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ) (v : S → ℝ) (_hv : ∀ i, R i v = f i), Invariant R f := FrontierRL.Shaping.constantShift
#print axioms FrontierRL.Shaping.constantShift
example : ∀ {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (p : S → I) (_mono : ∀ v, (∀ s, 0 ≤ R (p s) v) → ∀ s, 0 ≤ v s), ∃ L, SolvesRows R p L := FrontierRL.Shaping.policyInverse
#print axioms FrontierRL.Shaping.policyInverse
example : ∀ {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ) (_inv : Invariant R f) (p : S → I) (L : (I → ℝ) →ₗ[ℝ] (S → ℝ)) (_sol : SolvesRows R p L) (s : S) (μ : S → ℝ) (_nonneg : ∀ t, 0 ≤ μ t) (_unit : ∑ t, μ t = 1) (_point : ∀ v : S → ℝ, ∑ t, μ t * v t = v s), Best R μ f ((LinearMap.proj s).comp L) := FrontierRL.Shaping.policyAttains
#print axioms FrontierRL.Shaping.policyAttains
example : ∀ {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ) (_inv : Invariant R f) (p q : S → I) (L K : (I → ℝ) →ₗ[ℝ] (S → ℝ)) (_lp : SolvesRows R p L) (_kq : SolvesRows R q K), L f = K f := FrontierRL.Shaping.sameValue
#print axioms FrontierRL.Shaping.sameValue
example : ∀ {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (f : I → ℝ) (src : I → S) (_total : Function.Surjective src) (_mono : ∀ p : S → I, (∀ s, src (p s) = s) → ∀ v, (∀ s, 0 ≤ R (p s) v) → ∀ s, 0 ≤ v s), Invariant R f ↔ ∃ v, ∀ i, R i v = f i := FrontierRL.Shaping.shiftIff
#print axioms FrontierRL.Shaping.shiftIff
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (_pos : ∀ i a, 0 ≤ P i a) (_mass : ∀ i, ∑ a, P i a = 1) (p : S → I) (_hp : ∀ s, src (p s) = s) (v : S → ℝ) (_hv : ∀ s, 0 ≤ expectedEdge c (src (p s)) (dst (p s)) (P (p s)) v), ∀ s, 0 ≤ v s := FrontierRL.Shaping.policyPositive
#print axioms FrontierRL.Shaping.policyPositive
example : ∀ {I : Type} {O : I → Type} [∀ i, Fintype (O i)] (P G F : (i : I) → O i → ℝ), rewardAverage P (G + F) = rewardAverage P G + rewardAverage P F := FrontierRL.Shaping.meanShift
#print axioms FrontierRL.Shaping.meanShift
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (F : (i : I) → O i → ℝ), Preserves c src dst F ↔ AllKernels c src dst F := FrontierRL.Shaping.fullShift
#print axioms FrontierRL.Shaping.fullShift
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (src : I → S) (dst : (i : I) → O i → S) (φ : S → ℝ), Preserves c src dst (fun i a => c * φ (dst i a) - φ (src i)) := FrontierRL.Shaping.gradientSafe
#print axioms FrontierRL.Shaping.gradientSafe
example : ∀ {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (o : ∀ i, O i), (∀ F, Preserves c src dst F ↔ ∃ v : S → ℝ, ∀ i a, c * v (dst i a) - v (src i) = F i a) ↔ ∀ i, (∀ p : ∀ j, O j, ∃ w : S → ℝ, w (src i) - c * w (dst i (p i)) ≠ 0 ∧ ∀ j, j ≠ i → w (src j) - c * w (dst j (p j)) = 0) → ∀ a : O i, a = o i := FrontierRL.Shaping.optimalityCharacterization
#print axioms FrontierRL.Shaping.optimalityCharacterization
example : ∀ {I : Type} (d : (I → ℝ) →ₗ[ℝ] ℝ) (_h : Law d) (r : I → ℝ) (M : ℝ) (_bound : ∀ i, |r i| ≤ M), |d r| ≤ M := FrontierRL.Shaping.lawBound
#print axioms FrontierRL.Shaping.lawBound
example : ∀ {I : Type} [Fintype I] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) (_h : ∀ t, Law (d t)) (r : I → ℝ), Summable (fun t : ℕ => c ^ t * d t r) := FrontierRL.Shaping.payoffSummable
#print axioms FrontierRL.Shaping.payoffSummable
example : ∀ {S I : Type} [Fintype S] (c : ℝ) (src : I → S) (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ) [Fintype I] (_hc : 0 ≤ c) (_hc' : c < 1) (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) (_ok : Legal c src R μ d) (v : S → ℝ), returns c d (fun i => R i v) = ∑ s, μ s * v s := FrontierRL.Shaping.discountedFlow
#print axioms FrontierRL.Shaping.discountedFlow
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (p : S → I) (μ : S → ℝ) (r : I → ℝ), play dst P p μ 0 r = ∑ s, μ s * r (p s) := FrontierRL.Shaping.playStart
#print axioms FrontierRL.Shaping.playStart
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (p : S → I) (μ : S → ℝ) (r : I → ℝ) (t : ℕ), play dst P p μ (t+1) r = play dst P p μ t (fun i => ∑ a, P i a * r (p (dst i a))) := FrontierRL.Shaping.playStep
#print axioms FrontierRL.Shaping.playStep
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (p : S → I) (μ : S → ℝ) (r q : I → ℝ) (_same : ∀ s, r (p s) = q (p s)) (t : ℕ), play dst P p μ t r = play dst P p μ t q := FrontierRL.Shaping.playOnPolicy
#print axioms FrontierRL.Shaping.playOnPolicy
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (p : S → I) (μ : S → ℝ) (_pos : ∀ i a, 0 ≤ P i a) (_mass : ∀ i, ∑ a, P i a = 1) (_hμ : ∀ s, 0 ≤ μ s) (_unit : ∑ s, μ s = 1) (t : ℕ), Law (play dst P p μ t) := FrontierRL.Shaping.playLaw
#print axioms FrontierRL.Shaping.playLaw
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (p : S → I) (μ : S → ℝ) (c : ℝ) (src : I → S) (_hp : ∀ s, src (p s) = s) (_pos : ∀ i a, 0 ≤ P i a) (_mass : ∀ i, ∑ a, P i a = 1) (_hμ : ∀ s, 0 ≤ μ s) (_unit : ∑ s, μ s = 1), Legal c src (fun i => expectedEdge c (src i) (dst i) (P i)) μ (play dst P p μ) := FrontierRL.Shaping.playsAreLegal
#print axioms FrontierRL.Shaping.playsAreLegal
example : ∀ {S I : Type} [Fintype S] (c : ℝ) (src : I → S) (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ) [Fintype I] (_hc : 0 ≤ c) (_hc' : c < 1) (d : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) (_ok : Legal c src R μ d) (r f : I → ℝ), returns c d (r + f) = returns c d r + returns c d f := FrontierRL.Shaping.pathAdd
#print axioms FrontierRL.Shaping.pathAdd
example : ∀ {S I : Type} [Fintype S] (R : I → (S → ℝ) →ₗ[ℝ] ℝ) [Fintype I] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (v : S → ℝ), PathInvariant c src R (fun i => R i v) := FrontierRL.Shaping.streamSafe
#print axioms FrontierRL.Shaping.streamSafe
example : ∀ {S I : Type} [Fintype S] (c : ℝ) (src : I → S) (R : I → (S → ℝ) →ₗ[ℝ] ℝ) (μ : S → ℝ) (f : I → ℝ) (_inv : PathInvariant c src R f) (_pos : ∀ s, 0 ≤ μ s) (_unit : ∑ s, μ s = 1) (d e : ℕ → (I → ℝ) →ₗ[ℝ] ℝ) (_hd : Legal c src R μ d) (_he : Legal c src R μ e), returns c d f = returns c e f := FrontierRL.Shaping.allTie
#print axioms FrontierRL.Shaping.allTie
example : ∀ {S I : Type} {O : I → Type} [Fintype S] [∀ i, Fintype (O i)] (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (p : S → I) (μ : S → ℝ) [Fintype I] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_hp : ∀ s, src (p s) = s) (_pos : ∀ i a, 0 ≤ P i a) (_mass : ∀ i, ∑ a, P i a = 1) (_hμ : ∀ s, 0 ≤ μ s) (_unit : ∑ s, μ s = 1) (r : I → ℝ) (v : S → ℝ) (_hv : ∀ s, expectedEdge c (src (p s)) (dst (p s)) (P (p s)) v = r (p s)), returns c (play dst P p μ) r = ∑ s, μ s * v s := FrontierRL.Shaping.pureValue
#print axioms FrontierRL.Shaping.pureValue
example : ∀ {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (P : (i : I) → O i → ℝ) (_pos : ∀ i a, 0 ≤ P i a) (_mass : ∀ i, ∑ a, P i a = 1) (f : I → ℝ), PathInvariant c src (fun i => expectedEdge c (src i) (dst i) (P i)) f ↔ ∃ v, ∀ i, expectedEdge c (src i) (dst i) (P i) v = f i := FrontierRL.Shaping.fixedStreamIff
#print axioms FrontierRL.Shaping.fixedStreamIff
example : ∀ {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (F : (i : I) → O i → ℝ), PolicyPreserving c src dst F ↔ Preserves c src dst F := FrontierRL.Shaping.equivalentTests
#print axioms FrontierRL.Shaping.equivalentTests
example : ∀ {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (_o : ∀ i, O i) (F : (i : I) → O i → ℝ), PolicyPreserving c src dst F ↔ ∃ v : S → ℝ, ∀ i, ¬Marked (fun j a => discountedEdge c (src j) (dst j a)) i → ∀ a, v (src i) - c * v (dst i a) = F i a := FrontierRL.Shaping.universalSpace
#print axioms FrontierRL.Shaping.universalSpace
example : ∀ {S I : Type} {O : I → Type} [Fintype I] [Fintype S] [∀ i, Fintype (O i)] (c : ℝ) (_hc : 0 ≤ c) (_hc' : c < 1) (src : I → S) (_total : Function.Surjective src) (dst : (i : I) → O i → S) (o : ∀ i, O i), (∀ F, PolicyPreserving c src dst F ↔ ∃ v : S → ℝ, ∀ i a, c * v (dst i a) - v (src i) = F i a) ↔ ∀ i, (∀ p : ∀ j, O j, ∃ w : S → ℝ, w (src i) - c * w (dst i (p i)) ≠ 0 ∧ ∀ j, j ≠ i → w (src j) - c * w (dst j (p j)) = 0) → ∀ a : O i, a = o i := FrontierRL.Shaping.policyGraph
#print axioms FrontierRL.Shaping.policyGraph

end FrontierRL.Shaping

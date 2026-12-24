import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.ReinforceBonus594

open scoped BigOperators ENNReal NNReal
open MeasureTheory Finset

noncomputable section

-- Section 1: Measurable Space Helpers for Variable-Length Transcripts

def listEquivSigma (α : Type*) : List α ≃ Σ n : ℕ, Fin n → α where
  toFun l := ⟨l.length, fun i => l.get i⟩
  invFun p := List.ofFn p.2
  left_inv l := by simp
  right_inv p := by
    rcases p with ⟨n, f⟩
    refine Sigma.ext (by simp) (Function.hfunext (by simp) fun i j hij => ?_)
    have hval : i.1 = j.1 := (Fin.heq_ext_iff (by simp)).mp hij
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact heq_of_eq (congrArg f (Fin.ext (show (⟨i.1, _⟩ : Fin n).1 = j.1 from hval)))

lemma measurableSet_sigma_iff {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {s : Set (Σ i, β i)} :
    MeasurableSet s ↔ ∀ i : ι, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  show @MeasurableSet (Σ i, β i) (⨅ i, MeasurableSpace.map (Sigma.mk i) _) s ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

lemma measurable_sigma_iff {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {γ : Type*} [MeasurableSpace γ] {f : (Σ i, β i) → γ} :
    Measurable f ↔ ∀ i : ι, Measurable (fun x : β i => f ⟨i, x⟩) := by
  constructor
  · intro hf i s hs
    exact (measurableSet_sigma_iff.mp (hf hs)) i
  · intro hf s hs
    rw [measurableSet_sigma_iff]
    intro i
    exact hf i hs

lemma measurable_sigma_mk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (i : ι) :
    Measurable (Sigma.mk i : β i → Σ j, β j) :=
  fun _ hs => measurableSet_sigma_iff.mp hs i

lemma measurable_sigma_fst {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] :
    Measurable (Sigma.fst : (Σ j, β j) → ι) :=
  measurable_sigma_iff.mpr (fun _ => measurable_const)

lemma measurableEmbedding_sigma_mk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (i : ι) : MeasurableEmbedding (Sigma.mk i : β i → Σ j, β j) := by
  refine ⟨sigma_mk_injective, measurable_sigma_mk i, fun s hs => ?_⟩
  rw [measurableSet_sigma_iff]
  intro j
  by_cases hji : j = i
  · subst hji
    have heq : Sigma.mk j ⁻¹' (Sigma.mk j '' s) = s := Set.preimage_image_eq s sigma_mk_injective
    rw [heq]; exact hs
  · have heq : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Sigma.mk.inj_iff, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro _ _ h _
      exact hji h.symm
    rw [heq]; exact MeasurableSet.empty

lemma discreteMeasurableSpace_of_countable_singletons {α : Type*} [MeasurableSpace α] [Countable α]
    (h : ∀ x : α, MeasurableSet ({x} : Set α)) : DiscreteMeasurableSpace α := by
  refine ⟨fun s => ?_⟩
  have hs : s = ⋃ x ∈ s, ({x} : Set α) := by ext x; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) (fun x _ => h x)

lemma discreteMeasurableSpace_fin_pi {n : ℕ} {α : Type*} [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] : DiscreteMeasurableSpace (Fin n → α) := by
  refine discreteMeasurableSpace_of_countable_singletons (fun f => ?_)
  have hf : ({f} : Set (Fin n → α)) = ⋂ i : Fin n, (fun g : Fin n → α => g i) ⁻¹' {f i} := by
    ext g; simp [funext_iff]
  rw [hf]
  exact MeasurableSet.iInter (fun i => measurable_pi_apply i (.of_discrete))

instance instMeasurableSpaceList {α : Type*} [MeasurableSpace α] : MeasurableSpace (List α) :=
  MeasurableSpace.comap (listEquivSigma α) inferInstance

lemma discreteMeasurableSpace_list {α : Type*} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α] : DiscreteMeasurableSpace (List α) := by
  refine discreteMeasurableSpace_of_countable_singletons (fun l => ?_)
  have heq : ({l} : Set (List α)) = listEquivSigma α ⁻¹' {listEquivSigma α l} := by ext x; simp
  rw [heq]
  refine ⟨{listEquivSigma α l}, ?_, rfl⟩
  rw [measurableSet_sigma_iff]
  intro n
  haveI : DiscreteMeasurableSpace (Fin n → α) := discreteMeasurableSpace_fin_pi
  exact .of_discrete

lemma measurable_listEquivSigma {α : Type*} [MeasurableSpace α] :
    Measurable (listEquivSigma α) :=
  Measurable.of_comap_le le_rfl

lemma measurable_listEquivSigma_symm {α : Type*} [MeasurableSpace α] :
    Measurable (listEquivSigma α).symm := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  have heq : (listEquivSigma α).symm ⁻¹' (listEquivSigma α ⁻¹' t) = t := by
    ext p
    simp
  rw [heq]
  exact ht

lemma measurable_of_list_ofFn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : List α → β} (hf : ∀ n : ℕ, Measurable (fun v : Fin n → α => f (List.ofFn v))) :
    Measurable f := by
  have hcomp : Measurable (fun p : (Σ n : ℕ, Fin n → α) => f (List.ofFn p.2)) :=
    measurable_sigma_iff.mpr hf
  have heq : f = (fun p : (Σ n : ℕ, Fin n → α) => f (List.ofFn p.2)) ∘ listEquivSigma α := by
    funext l
    simp [listEquivSigma]
  rw [heq]
  exact hcomp.comp measurable_listEquivSigma

lemma measurable_to_list {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → List β} (hf : Measurable (fun a => listEquivSigma β (f a))) :
    Measurable f := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  exact hf ht

lemma measurable_of_discrete_index {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {idx : α → ι} (hidx : Measurable idx) {g : ι → α → β}
    (hg : ∀ i, Measurable (g i)) :
    Measurable (fun a => g (idx a) a) := by
  intro s hs
  have heq : (fun a => g (idx a) a) ⁻¹' s = ⋃ i : ι, (idx ⁻¹' {i}) ∩ (g i ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro ha
      exact ⟨idx a, rfl, ha⟩
    · rintro ⟨i, rfl, ha⟩
      exact ha
  rw [heq]
  exact MeasurableSet.iUnion (fun i => (hidx (measurableSet_singleton i)).inter (hg i hs))

lemma measurable_sigma_prod {ι : Type*} [Countable ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {γ : Type*} [MeasurableSpace γ] :
    Measurable (fun p : (Σ i, β i) × γ => (⟨p.1.1, (p.1.2, p.2)⟩ : Σ i, β i × γ)) := by
  intro s hs
  have hmem : ∀ i : ι, MeasurableSet ((@Sigma.mk ι (fun j => β j × γ) i) ⁻¹' s) :=
    fun i => (measurableSet_sigma_iff (β := fun j => β j × γ)).mp hs i
  have heq :
      (fun p : (Σ i, β i) × γ => (⟨p.1.1, (p.1.2, p.2)⟩ : Σ i, β i × γ)) ⁻¹' s =
        ⋃ i : ι, (Prod.map (Sigma.mk i) id) '' ((@Sigma.mk ι (fun j => β j × γ) i) ⁻¹' s) := by
    ext ⟨⟨j, b⟩, c⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists, Prod.map_apply,
      id_eq, Prod.mk.injEq, Sigma.mk.inj_iff]
    constructor
    · intro h
      exact ⟨j, b, c, h, ⟨rfl, HEq.rfl⟩, rfl⟩
    · rintro ⟨i, b', c', h, ⟨rfl, hb⟩, rfl⟩
      cases eq_of_heq hb
      exact h
  rw [heq]
  refine MeasurableSet.iUnion (fun i => ?_)
  have hemb : MeasurableEmbedding (Prod.map (Sigma.mk i : β i → Σ j, β j) (id : γ → γ)) :=
    (measurableEmbedding_sigma_mk i).prodMap MeasurableEmbedding.id
  exact hemb.measurableSet_image.mpr (hmem i)

lemma measurable_list_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : List α × β → γ}
    (hf : ∀ n : ℕ, Measurable (fun p : (Fin n → α) × β => f (List.ofFn p.1, p.2))) :
    Measurable f := by
  have h1 : Measurable (fun q : (Σ n : ℕ, (Fin n → α) × β) => f (List.ofFn q.2.1, q.2.2)) :=
    measurable_sigma_iff.mpr hf
  have h2 : Measurable (fun p : List α × β =>
      (⟨p.1.length, (fun i : Fin p.1.length => p.1.get i, p.2)⟩ : Σ n : ℕ, (Fin n → α) × β)) :=
    measurable_sigma_prod.comp (measurable_listEquivSigma.prodMap measurable_id)
  have heq : f = (fun q : (Σ n : ℕ, (Fin n → α) × β) => f (List.ofFn q.2.1, q.2.2)) ∘
      (fun p : List α × β => ⟨p.1.length, (fun i : Fin p.1.length => p.1.get i, p.2)⟩) := by
    funext ⟨l, b⟩
    simp
  rw [heq]
  exact h1.comp h2

lemma measurable_list_append_singleton {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : List α × α => p.1 ++ [p.2]) := by
  apply measurable_list_prod
  intro n
  apply measurable_to_list
  have hsnoc : Measurable (fun p : (Fin n → α) × α =>
      (⟨n + 1, Fin.snoc p.1 p.2⟩ : Σ m : ℕ, Fin m → α)) := by
    refine (measurable_sigma_mk (n + 1)).comp ?_
    rw [measurable_pi_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using measurable_snd
    · intro j
      simpa [Fin.snoc_castSucc] using (measurable_pi_apply j).comp measurable_fst
  convert hsnoc using 1
  funext ⟨v, x⟩
  refine Sigma.ext (by simp [listEquivSigma]) (Function.hfunext (by simp [listEquivSigma]) fun i j hij => ?_)
  have hval : i.1 = j.1 := (Fin.heq_ext_iff (by simp [listEquivSigma])).mp hij
  simp only [listEquivSigma, Equiv.coe_fn_mk, List.get_eq_getElem]
  revert hval
  refine Fin.lastCases ?_ ?_ j
  · intro hval
    have hi : i.1 = n := by simpa [Fin.last] using hval
    simp [hi, Fin.snoc_last]
  · intro k hval
    have hi : i.1 = k.1 := by simpa using hval
    have hlt : k.1 < (List.ofFn v).length := by simp [k.2]
    simp only [Fin.snoc_castSucc]
    have hlt' : i.1 < (List.ofFn v).length := by omega
    rw [List.getElem_append_left hlt', List.getElem_ofFn]
    exact heq_of_eq (congrArg v (Fin.ext (show (⟨i.1, _⟩ : Fin n).1 = k.1 from hi)))

lemma measurable_list_take {α : Type*} [MeasurableSpace α] (k : ℕ) :
    Measurable (fun l : List α => l.take k) := by
  apply measurable_of_list_ofFn
  intro n
  apply measurable_to_list
  have hm : Measurable (fun v : Fin n → α =>
      (⟨min k n, fun i : Fin (min k n) => v ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩⟩ :
        Σ m : ℕ, Fin m → α)) := by
    refine (measurable_sigma_mk (min k n)).comp ?_
    rw [measurable_pi_iff]
    intro i
    exact measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩ : Fin n)
  convert hm using 1
  funext v
  refine Sigma.ext (by simp [listEquivSigma]) (Function.hfunext (by simp [listEquivSigma]) fun i j hij => ?_)
  have hval : i.1 = j.1 := (Fin.heq_ext_iff (by simp [listEquivSigma])).mp hij
  simp only [listEquivSigma, Equiv.coe_fn_mk, List.get_eq_getElem, List.getElem_take,
    List.getElem_ofFn]
  exact heq_of_eq (congrArg v (Fin.ext (show (⟨i.1, _⟩ : Fin n).1 =
    (⟨j.1, lt_of_lt_of_le j.2 (min_le_right k n)⟩ : Fin n).1 from hval)))

lemma measurable_list_length {α : Type*} [MeasurableSpace α] :
    Measurable (fun l : List α => l.length) :=
  measurable_sigma_fst.comp measurable_listEquivSigma

-- Section 2: Finite Episodic Tabular MDP and Value Functions

structure TabularMDP (S A H : ℕ) where
  start : Fin S
  trans : Fin S → Fin A → Fin S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s' : Fin S, trans s a s' = 1
  rewardLaw : Fin S → Fin A → Measure ℝ
  rewardLaw_prob : ∀ s a, IsProbabilityMeasure (rewardLaw s a)
  rewardLaw_support : ∀ s a, ∀ᵐ x ∂(rewardLaw s a), x ∈ Set.Icc (0 : ℝ) 1

attribute [instance] TabularMDP.rewardLaw_prob

def TabularMDP.meanReward {S A H : ℕ} (M : TabularMDP S A H) (s : Fin S) (a : Fin A) : ℝ :=
  ∫ x, x ∂(M.rewardLaw s a)

lemma TabularMDP.integrable_id_rewardLaw {S A H : ℕ} (M : TabularMDP S A H)
    (s : Fin S) (a : Fin A) : Integrable (fun x : ℝ => x) (M.rewardLaw s a) := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [M.rewardLaw_support s a] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

lemma TabularMDP.meanReward_mem_Icc {S A H : ℕ} (M : TabularMDP S A H)
    (s : Fin S) (a : Fin A) : 0 ≤ M.meanReward s a ∧ M.meanReward s a ≤ 1 := by
  constructor
  · unfold TabularMDP.meanReward
    have h0 : ∫ _x : ℝ, (0 : ℝ) ∂(M.rewardLaw s a) = 0 := by simp
    rw [← h0]
    refine integral_mono_ae (integrable_const 0) (M.integrable_id_rewardLaw s a) ?_
    filter_upwards [M.rewardLaw_support s a] with x hx using hx.1
  · unfold TabularMDP.meanReward
    have h1 : ∫ _x : ℝ, (1 : ℝ) ∂(M.rewardLaw s a) = 1 := by simp
    rw [← h1]
    refine integral_mono_ae (M.integrable_id_rewardLaw s a) (integrable_const 1) ?_
    filter_upwards [M.rewardLaw_support s a] with x hx using hx.2

@[ext]
structure Traj (S A H : ℕ) where
  states : Fin (H + 1) → Fin S
  actions : Fin H → Fin A
deriving DecidableEq

def trajEquiv (S A H : ℕ) : Traj S A H ≃ (Fin (H + 1) → Fin S) × (Fin H → Fin A) where
  toFun τ := (τ.states, τ.actions)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeTraj (S A H : ℕ) : Fintype (Traj S A H) :=
  Fintype.ofEquiv _ (trajEquiv S A H).symm

instance instMeasurableSpaceTraj (S A H : ℕ) : MeasurableSpace (Traj S A H) := ⊤

instance instDiscreteMeasurableSpaceTraj (S A H : ℕ) : DiscreteMeasurableSpace (Traj S A H) :=
  ⟨fun _ => trivial⟩

abbrev MarkovPolicy (S A H : ℕ) := Fin H → Fin S → Fin A → ℝ

def IsValidPolicy {S A H : ℕ} (π : MarkovPolicy S A H) : Prop :=
  (∀ h s a, 0 ≤ π h s a) ∧ (∀ h s, ∑ a : Fin A, π h s a = 1)

def detToMarkov {S A H : ℕ} (d : Fin H → Fin S → Fin A) : MarkovPolicy S A H :=
  fun h s a => if a = d h s then 1 else 0

lemma detToMarkov_valid {S A H : ℕ} (d : Fin H → Fin S → Fin A) :
    IsValidPolicy (detToMarkov d) := by
  refine ⟨fun h s a => by unfold detToMarkov; split_ifs <;> norm_num, fun h s => ?_⟩
  simp [detToMarkov]

-- Prefix trajectories of length k <= H (for telescoping TV and occupancy identities)
@[ext]
structure PrefixTraj (S A : ℕ) (k : ℕ) where
  states : Fin (k + 1) → Fin S
  actions : Fin k → Fin A
deriving DecidableEq

def prefixTrajEquiv (S A k : ℕ) : PrefixTraj S A k ≃ (Fin (k + 1) → Fin S) × (Fin k → Fin A) where
  toFun τ := (τ.states, τ.actions)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePrefixTraj (S A k : ℕ) : Fintype (PrefixTraj S A k) :=
  Fintype.ofEquiv _ (prefixTrajEquiv S A k).symm

def prefixProb {S A H : ℕ} (M : TabularMDP S A H) (π : MarkovPolicy S A H) :
    (k : ℕ) → k ≤ H → PrefixTraj S A k → ℝ
  | 0, _, τ => if τ.states 0 = M.start then 1 else 0
  | k + 1, hk, τ =>
      let prev : PrefixTraj S A k :=
        ⟨fun i => τ.states i.castSucc, fun i => τ.actions i.castSucc⟩
      let h : Fin H := ⟨k, hk⟩
      prefixProb M π k (Nat.le_of_succ_le hk) prev *
        π h (τ.states (Fin.castSucc (Fin.last k))) (τ.actions (Fin.last k)) *
        M.trans (τ.states (Fin.castSucc (Fin.last k))) (τ.actions (Fin.last k))
          (τ.states (Fin.last (k + 1)))

def prefixSnocEquiv (S A k : ℕ) :
    PrefixTraj S A (k + 1) ≃ PrefixTraj S A k × Fin A × Fin S where
  toFun τ :=
    (⟨fun i => τ.states i.castSucc, fun i => τ.actions i.castSucc⟩,
      τ.actions (Fin.last k), τ.states (Fin.last (k + 1)))
  invFun p :=
    ⟨Fin.snoc p.1.states p.2.2, Fin.snoc p.1.actions p.2.1⟩
  left_inv τ := by
    ext i
    · refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j; simp [Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j; simp [Fin.snoc_castSucc]
  right_inv p := by
    rcases p with ⟨⟨ss, aa⟩, a, s⟩
    ext i
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_last]

lemma prefixProb_nonneg {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) :
    ∀ (k : ℕ) (hk : k ≤ H) (τ : PrefixTraj S A k), 0 ≤ prefixProb M π k hk τ
  | 0, _, τ => by
      unfold prefixProb
      split_ifs <;> norm_num
  | k + 1, hk, τ => by
      unfold prefixProb
      exact mul_nonneg (mul_nonneg (prefixProb_nonneg M hπ k (Nat.le_of_succ_le hk) _)
        (hπ.1 _ _ _)) (M.trans_nonneg _ _ _)

lemma prefixProb_sum_one {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) :
    ∀ (k : ℕ) (hk : k ≤ H), ∑ τ : PrefixTraj S A k, prefixProb M π k hk τ = 1
  | 0, _ => by
      let e : PrefixTraj S A 0 ≃ Fin S :=
        { toFun := fun τ => τ.states 0
          invFun := fun s => ⟨fun _ => s, fun i => Fin.elim0 i⟩
          left_inv := fun τ => by
            cases τ
            dsimp only
            congr 1
            · funext i; fin_cases i; rfl
            · funext i; exact Fin.elim0 i
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm]
      simp [e, prefixProb]
  | k + 1, hk => by
      rw [← Equiv.sum_comp (prefixSnocEquiv S A k).symm]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ prev : PrefixTraj S A k,
          ∑ p : Fin A × Fin S,
            prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, p)) =
            prefixProb M π k (Nat.le_of_succ_le hk) prev := by
        intro prev
        rw [Fintype.sum_prod_type]
        have hstep : ∀ a : Fin A,
            ∑ s' : Fin S,
              prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) =
              prefixProb M π k (Nat.le_of_succ_le hk) prev *
                π ⟨k, hk⟩ (prev.states (Fin.last k)) a := by
          intro a
          have hterm : ∀ s' : Fin S,
              prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) =
              prefixProb M π k (Nat.le_of_succ_le hk) prev *
                π ⟨k, hk⟩ (prev.states (Fin.last k)) a *
                M.trans (prev.states (Fin.last k)) a s' := by
            intro s'
            simp [prefixProb, prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
          simp_rw [hterm, ← Finset.mul_sum, M.trans_sum, mul_one]
        simp_rw [hstep, ← Finset.mul_sum, hπ.2, mul_one]
      simp_rw [hinner]
      exact prefixProb_sum_one M hπ k (Nat.le_of_succ_le hk)

def trajToPrefix {S A H : ℕ} (τ : Traj S A H) : PrefixTraj S A H :=
  ⟨τ.states, τ.actions⟩

def trajEquivPrefix (S A H : ℕ) : Traj S A H ≃ PrefixTraj S A H where
  toFun τ := ⟨τ.states, τ.actions⟩
  invFun τ := ⟨τ.states, τ.actions⟩
  left_inv _ := rfl
  right_inv _ := rfl

def trajProb {S A H : ℕ} (M : TabularMDP S A H) (π : MarkovPolicy S A H)
    (τ : Traj S A H) : ℝ :=
  (if τ.states 0 = M.start then 1 else 0) *
    ∏ h : Fin H, π h (τ.states h.castSucc) (τ.actions h) *
      M.trans (τ.states h.castSucc) (τ.actions h) (τ.states h.succ)

lemma prefixProb_eq_prod {S A H : ℕ} (M : TabularMDP S A H) (π : MarkovPolicy S A H) :
    ∀ (k : ℕ) (hk : k ≤ H) (τ : PrefixTraj S A k),
      prefixProb M π k hk τ =
        (if τ.states 0 = M.start then 1 else 0) *
          ∏ i : Fin k, π ⟨i.1, lt_of_lt_of_le i.2 hk⟩ (τ.states i.castSucc) (τ.actions i) *
            M.trans (τ.states i.castSucc) (τ.actions i) (τ.states i.succ)
  | 0, _, τ => by simp [prefixProb]
  | k + 1, hk, τ => by
      unfold prefixProb
      dsimp only
      rw [prefixProb_eq_prod M π k (Nat.le_of_succ_le hk), Fin.prod_univ_castSucc]
      have hcast : ∀ i : Fin k,
          (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := fun _ => rfl
      simp only [Fin.coe_castSucc, hcast, Fin.castSucc_zero, Fin.val_last, Fin.succ_last]
      ring

lemma trajProb_eq_prefixProb {S A H : ℕ} (M : TabularMDP S A H) (π : MarkovPolicy S A H)
    (τ : Traj S A H) : trajProb M π τ = prefixProb M π H le_rfl (trajToPrefix τ) := by
  rw [prefixProb_eq_prod]
  rfl

lemma trajProb_nonneg {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (τ : Traj S A H) : 0 ≤ trajProb M π τ := by
  rw [trajProb_eq_prefixProb]
  exact prefixProb_nonneg M hπ H le_rfl _

lemma trajProb_sum_one {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) : ∑ τ : Traj S A H, trajProb M π τ = 1 := by
  simp_rw [trajProb_eq_prefixProb]
  rw [← Equiv.sum_comp (trajEquivPrefix S A H).symm]
  exact prefixProb_sum_one M hπ H le_rfl

-- Restricting a full trajectory to a prefix of length k <= H
def trajPrefix {S A H : ℕ} (k : ℕ) (hk : k ≤ H) (τ : Traj S A H) : PrefixTraj S A k :=
  ⟨fun i => τ.states ⟨i.1, by omega⟩, fun i => τ.actions ⟨i.1, by omega⟩⟩

lemma sum_prefixProb_marginal {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) :
    ∀ (k : ℕ) (hk : k ≤ H) (f : PrefixTraj S A k → ℝ),
      ∑ τ : PrefixTraj S A H,
        prefixProb M π H le_rfl τ *
          f ⟨fun i => τ.states ⟨i.1, by omega⟩, fun i => τ.actions ⟨i.1, by omega⟩⟩ =
      ∑ τ₀ : PrefixTraj S A k, prefixProb M π k hk τ₀ * f τ₀ := by
  suffices hstep : ∀ (m : ℕ) (hm : m ≤ H) (k : ℕ) (hk : k ≤ m) (f : PrefixTraj S A k → ℝ),
      ∑ τ : PrefixTraj S A m,
        prefixProb M π m hm τ *
          f ⟨fun i => τ.states ⟨i.1, by omega⟩, fun i => τ.actions ⟨i.1, by omega⟩⟩ =
      ∑ τ₀ : PrefixTraj S A k, prefixProb M π k (le_trans hk hm) τ₀ * f τ₀ by
    intro k hk f
    exact hstep H le_rfl k hk f
  intro m
  induction m with
  | zero =>
    intro hm k hk f
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    apply Finset.sum_congr rfl
    intro τ _
    rfl
  | succ m ih =>
    intro hm k hk f
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · apply Finset.sum_congr rfl
      intro τ _
      rfl
    · have hk_le : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [← Equiv.sum_comp (prefixSnocEquiv S A m).symm, Fintype.sum_prod_type]
      have hcollapse : ∀ prev : PrefixTraj S A m,
          ∑ p : Fin A × Fin S,
            prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, p)) *
              f ⟨fun i => ((prefixSnocEquiv S A m).symm (prev, p)).states ⟨i.1, by omega⟩,
                 fun i => ((prefixSnocEquiv S A m).symm (prev, p)).actions ⟨i.1, by omega⟩⟩ =
          prefixProb M π m (Nat.le_of_succ_le hm) prev *
            f ⟨fun i => prev.states ⟨i.1, by omega⟩, fun i => prev.actions ⟨i.1, by omega⟩⟩ := by
        intro prev
        have hf_eq : ∀ p : Fin A × Fin S,
            (⟨fun i => ((prefixSnocEquiv S A m).symm (prev, p)).states ⟨i.1, by omega⟩,
              fun i => ((prefixSnocEquiv S A m).symm (prev, p)).actions ⟨i.1, by omega⟩⟩ :
                PrefixTraj S A k) =
            ⟨fun i => prev.states ⟨i.1, by omega⟩, fun i => prev.actions ⟨i.1, by omega⟩⟩ := by
          intro ⟨a, s'⟩
          congr 1
          · funext i
            have hi := i.isLt
            have hlt' : i.1 < m + 1 := by omega
            have heq : (⟨i.1, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨i.1, hlt'⟩ := rfl
            change Fin.snoc (α := fun _ => Fin S) prev.states s' ⟨i.1, by omega⟩ =
              prev.states ⟨i.1, hlt'⟩
            rw [heq, Fin.snoc_castSucc]
          · funext i
            have hi := i.isLt
            have hlt' : i.1 < m := by omega
            have heq : (⟨i.1, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1, hlt'⟩ := rfl
            change Fin.snoc (α := fun _ => Fin A) prev.actions a ⟨i.1, by omega⟩ =
              prev.actions ⟨i.1, hlt'⟩
            rw [heq, Fin.snoc_castSucc]
        simp_rw [hf_eq, ← Finset.sum_mul]
        congr 1
        rw [Fintype.sum_prod_type]
        have hstep1 : ∀ a : Fin A,
            ∑ s' : Fin S,
              prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) =
              prefixProb M π m (Nat.le_of_succ_le hm) prev *
                π ⟨m, hm⟩ (prev.states (Fin.last m)) a := by
          intro a
          have hterm : ∀ s' : Fin S,
              prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) =
              prefixProb M π m (Nat.le_of_succ_le hm) prev *
                π ⟨m, hm⟩ (prev.states (Fin.last m)) a *
                M.trans (prev.states (Fin.last m)) a s' := by
            intro s'
            simp [prefixProb, prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
          simp_rw [hterm, ← Finset.mul_sum, M.trans_sum, mul_one]
        simp_rw [hstep1, ← Finset.mul_sum, hπ.2, mul_one]
      simp_rw [hcollapse]
      exact ih (Nat.le_of_succ_le hm) k hk_le f

lemma sum_trajProb_marginal {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (k : ℕ) (hk : k ≤ H) (f : PrefixTraj S A k → ℝ) :
    ∑ τ : Traj S A H, trajProb M π τ * f (trajPrefix k hk τ) =
      ∑ τ₀ : PrefixTraj S A k, prefixProb M π k hk τ₀ * f τ₀ := by
  simp_rw [trajProb_eq_prefixProb]
  rw [← Equiv.sum_comp (trajEquivPrefix S A H).symm]
  exact sum_prefixProb_marginal M hπ k hk f

-- Stage-h state occupancy
def stateOcc {S A H : ℕ} (M : TabularMDP S A H) (π : MarkovPolicy S A H)
    (h : Fin H) (s : Fin S) : ℝ :=
  ∑ τ : Traj S A H, if τ.states h.castSucc = s then trajProb M π τ else 0

lemma stateOcc_eq_prefix {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (h : Fin H) (s : Fin S) :
    stateOcc M π h s =
      ∑ τ₀ : PrefixTraj S A h.1,
        if τ₀.states (Fin.last h.1) = s then prefixProb M π h.1 (Nat.le_of_lt h.2) τ₀ else 0 := by
  let ind : PrefixTraj S A h.1 → ℝ := fun τ₀ => if τ₀.states (Fin.last h.1) = s then 1 else 0
  have h1 : stateOcc M π h s =
      ∑ τ : Traj S A H, trajProb M π τ * ind (trajPrefix h.1 (Nat.le_of_lt h.2) τ) := by
    unfold stateOcc
    apply Finset.sum_congr rfl
    intro τ _
    have hidx : (⟨(Fin.last h.1).1, by omega⟩ : Fin (H + 1)) = h.castSucc := by
      ext; simp [Fin.last]
    simp only [ind, trajPrefix, hidx]
    split_ifs <;> simp
  rw [h1, sum_trajProb_marginal M hπ h.1 (Nat.le_of_lt h.2) ind]
  apply Finset.sum_congr rfl
  intro τ₀ _
  dsimp only [ind]
  split_ifs <;> simp

lemma stateOcc_nonneg {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (h : Fin H) (s : Fin S) : 0 ≤ stateOcc M π h s := by
  apply Finset.sum_nonneg
  intro τ _
  split_ifs
  · exact trajProb_nonneg M hπ τ
  · exact le_rfl

lemma stateOcc_sum_one {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (h : Fin H) : ∑ s : Fin S, stateOcc M π h s = 1 := by
  unfold stateOcc
  rw [Finset.sum_comm]
  have hinner : ∀ τ : Traj S A H,
      ∑ s : Fin S, (if τ.states h.castSucc = s then trajProb M π τ else 0) = trajProb M π τ := by
    intro τ
    simp
  simp_rw [hinner]
  exact trajProb_sum_one M hπ

lemma stateOcc_le_one {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (h : Fin H) (s : Fin S) : stateOcc M π h s ≤ 1 := by
  rw [← stateOcc_sum_one M hπ h]
  exact Finset.single_le_sum (fun s' _ => stateOcc_nonneg M hπ h s') (Finset.mem_univ s)

lemma stateOcc_zero {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (hH : 0 < H) (s : Fin S) :
    stateOcc M π ⟨0, hH⟩ s = if s = M.start then 1 else 0 := by
  rw [stateOcc_eq_prefix M hπ ⟨0, hH⟩ s]
  let e : PrefixTraj S A 0 ≃ Fin S :=
    { toFun := fun τ => τ.states 0
      invFun := fun s' => ⟨fun _ => s', fun i => Fin.elim0 i⟩
      left_inv := fun τ => by
        cases τ
        dsimp only
        congr 1
        · funext i; fin_cases i; rfl
        · funext i; exact Fin.elim0 i
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, prefixProb, Fin.last]
  by_cases hs : s = M.start
  · subst hs
    simp
  · have hzero : ∀ s' : Fin S, (if s' = s then if s' = M.start then (1 : ℝ) else 0 else 0) = 0 := by
      intro s'
      split_ifs with h1 h2
      · exact (hs (h1.symm.trans h2)).elim
      · rfl
      · rfl
    simp [hs, hzero]

lemma stateOcc_succ {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (k : ℕ) (hk : k + 1 < H) (s' : Fin S) :
    stateOcc M π ⟨k + 1, hk⟩ s' =
      ∑ s : Fin S, stateOcc M π ⟨k, Nat.lt_of_succ_lt hk⟩ s *
        ∑ a : Fin A, π ⟨k, Nat.lt_of_succ_lt hk⟩ s a * M.trans s a s' := by
  rw [stateOcc_eq_prefix M hπ ⟨k + 1, hk⟩ s']
  rw [← Equiv.sum_comp (prefixSnocEquiv S A k).symm, Fintype.sum_prod_type]
  have h1 : ∀ prev : PrefixTraj S A k,
      ∑ p : Fin A × Fin S,
        (if ((prefixSnocEquiv S A k).symm (prev, p)).states (Fin.last (k + 1)) = s' then
          prefixProb M π (k + 1) (Nat.le_of_lt hk) ((prefixSnocEquiv S A k).symm (prev, p))
        else 0) =
      prefixProb M π k (Nat.le_of_lt (Nat.lt_of_succ_lt hk)) prev *
        ∑ a : Fin A, π ⟨k, Nat.lt_of_succ_lt hk⟩ (prev.states (Fin.last k)) a *
          M.trans (prev.states (Fin.last k)) a s' := by
    intro prev
    rw [Fintype.sum_prod_type]
    have h2 : ∀ a : Fin A,
        ∑ s'' : Fin S,
          (if ((prefixSnocEquiv S A k).symm (prev, a, s'')).states (Fin.last (k + 1)) = s' then
            prefixProb M π (k + 1) (Nat.le_of_lt hk) ((prefixSnocEquiv S A k).symm (prev, a, s''))
          else 0) =
        prefixProb M π k (Nat.le_of_lt (Nat.lt_of_succ_lt hk)) prev *
          (π ⟨k, Nat.lt_of_succ_lt hk⟩ (prev.states (Fin.last k)) a *
            M.trans (prev.states (Fin.last k)) a s') := by
      intro a
      simp [prefixSnocEquiv, prefixProb, Fin.snoc_last, Fin.snoc_castSucc, mul_assoc]
    simp_rw [h2, ← Finset.mul_sum]
  simp_rw [h1]
  have hpart : ∀ prev : PrefixTraj S A k,
      prefixProb M π k (Nat.le_of_lt (Nat.lt_of_succ_lt hk)) prev *
        ∑ a : Fin A, π ⟨k, Nat.lt_of_succ_lt hk⟩ (prev.states (Fin.last k)) a *
          M.trans (prev.states (Fin.last k)) a s' =
      ∑ s : Fin S,
        (if prev.states (Fin.last k) = s then
          prefixProb M π k (Nat.le_of_lt (Nat.lt_of_succ_lt hk)) prev else 0) *
        ∑ a : Fin A, π ⟨k, Nat.lt_of_succ_lt hk⟩ s a * M.trans s a s' := by
    intro prev
    simp
  simp_rw [hpart]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul, stateOcc_eq_prefix M hπ ⟨k, Nat.lt_of_succ_lt hk⟩ s]

-- Value functions V and Q for any stage-state-action reward table
def VvalAux {S A H : ℕ} (M : TabularMDP S A H) (ρ : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) : (rem : ℕ) → rem ≤ H → Fin S → ℝ
  | 0, _, _ => 0
  | rem + 1, _, s =>
      let h : Fin H := ⟨H - (rem + 1), by omega⟩
      ∑ a : Fin A, π h s a *
        (ρ h s a + ∑ s' : Fin S, M.trans s a s' * VvalAux M ρ π rem (by omega) s')

def Vval {S A H : ℕ} (M : TabularMDP S A H) (ρ : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) (h : ℕ) (s : Fin S) : ℝ :=
  if hh : h ≤ H then VvalAux M ρ π (H - h) (by omega) s else 0

def Qval {S A H : ℕ} (M : TabularMDP S A H) (ρ : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  ρ h s a + ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (h.1 + 1) s'

lemma Vval_H {S A H : ℕ} (M : TabularMDP S A H) (ρ : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) (s : Fin S) : Vval M ρ π H s = 0 := by
  simp [Vval, VvalAux]

lemma Vval_eq_sum_Qval {S A H : ℕ} (M : TabularMDP S A H) (ρ : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) (h : Fin H) (s : Fin S) :
    Vval M ρ π h.1 s = ∑ a : Fin A, π h s a * Qval M ρ π h s a := by
  unfold Vval Qval
  have hle : h.1 ≤ H := Nat.le_of_lt h.2
  have hle1 : h.1 + 1 ≤ H := h.2
  simp only [hle, ↓reduceDIte]
  have hsub : H - h.1 = (H - (h.1 + 1)) + 1 := by omega
  have haux : ∀ (r : ℕ) (hr : r ≤ H) (heq : r = (H - (h.1 + 1)) + 1),
      VvalAux M ρ π r hr s =
        ∑ a : Fin A, π h s a *
          (ρ h s a + ∑ s' : Fin S, M.trans s a s' *
            if hh : h.1 + 1 ≤ H then VvalAux M ρ π (H - (h.1 + 1)) (by omega) s' else 0) := by
    intro r hr heq
    subst heq
    simp only [hle1, ↓reduceDIte]
    conv_lhs => unfold VvalAux
    dsimp only
    have hfin : (⟨H - (H - (h.1 + 1) + 1), by omega⟩ : Fin H) = h := by
      ext
      change H - (H - (h.1 + 1) + 1) = h.1
      omega
    rw [hfin]
  exact haux (H - h.1) (by omega) hsub

lemma Vval_bounds {S A H : ℕ} (M : TabularMDP S A H) {ρ : Fin H → Fin S → Fin A → ℝ}
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) {lo hi : ℝ}
    (hρ : ∀ h s a, lo ≤ ρ h s a ∧ ρ h s a ≤ hi) :
    ∀ (k : ℕ), k ≤ H → ∀ (s : Fin S),
      ((H - k : ℕ) : ℝ) * lo ≤ Vval M ρ π k s ∧ Vval M ρ π k s ≤ ((H - k : ℕ) : ℝ) * hi := by
  suffices hrem : ∀ (rem : ℕ), rem ≤ H → ∀ (s : Fin S),
      (rem : ℝ) * lo ≤ Vval M ρ π (H - rem) s ∧ Vval M ρ π (H - rem) s ≤ (rem : ℝ) * hi by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    have hsub : H - (H - k) = k := by omega
    rwa [hsub] at h1
  intro rem
  induction rem with
  | zero =>
    intro _ s
    simp [Vval_H]
  | succ rem ih =>
    intro hrem_le s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [show H - (rem + 1) = h.1 from rfl, Vval_eq_sum_Qval]
    have hQ : ∀ a : Fin A,
        ((rem + 1 : ℕ) : ℝ) * lo ≤ Qval M ρ π h s a ∧
        Qval M ρ π h s a ≤ ((rem + 1 : ℕ) : ℝ) * hi := by
      intro a
      unfold Qval
      rw [hstep]
      have hsum_lo : (rem : ℝ) * lo ≤ ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (H - rem) s' := by
        calc
          (rem : ℝ) * lo = ∑ s' : Fin S, M.trans s a s' * ((rem : ℝ) * lo) := by
            rw [← Finset.sum_mul, M.trans_sum, one_mul]
          _ ≤ ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (H - rem) s' :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left
              (ih (by omega) s').1 (M.trans_nonneg s a s'))
      have hsum_hi : ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (H - rem) s' ≤ (rem : ℝ) * hi := by
        calc
          ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (H - rem) s'
              ≤ ∑ s' : Fin S, M.trans s a s' * ((rem : ℝ) * hi) :=
            Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left
              (ih (by omega) s').2 (M.trans_nonneg s a s'))
          _ = (rem : ℝ) * hi := by rw [← Finset.sum_mul, M.trans_sum, one_mul]
      push_cast
      constructor <;> linarith [(hρ h s a).1, (hρ h s a).2]
    constructor
    · calc
        ((rem + 1 : ℕ) : ℝ) * lo = ∑ a : Fin A, π h s a * (((rem + 1 : ℕ) : ℝ) * lo) := by
          rw [← Finset.sum_mul, hπ.2, one_mul]
        _ ≤ ∑ a : Fin A, π h s a * Qval M ρ π h s a :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hQ a).1 (hπ.1 h s a))
    · calc
        ∑ a : Fin A, π h s a * Qval M ρ π h s a
            ≤ ∑ a : Fin A, π h s a * (((rem + 1 : ℕ) : ℝ) * hi) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hQ a).2 (hπ.1 h s a))
        _ = ((rem + 1 : ℕ) : ℝ) * hi := by rw [← Finset.sum_mul, hπ.2, one_mul]

lemma Qval_bounds {S A H : ℕ} (M : TabularMDP S A H) {ρ : Fin H → Fin S → Fin A → ℝ}
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) {lo hi : ℝ}
    (hρ : ∀ h s a, lo ≤ ρ h s a ∧ ρ h s a ≤ hi) (h : Fin H) (s : Fin S) (a : Fin A) :
    ((H - h.1 : ℕ) : ℝ) * lo ≤ Qval M ρ π h s a ∧
      Qval M ρ π h s a ≤ ((H - h.1 : ℕ) : ℝ) * hi := by
  unfold Qval
  have hvb := Vval_bounds M hπ hρ (h.1 + 1) h.2
  have hcast : ((H - h.1 : ℕ) : ℝ) = 1 + ((H - (h.1 + 1) : ℕ) : ℝ) := by
    have : H - h.1 = 1 + (H - (h.1 + 1)) := by omega
    exact_mod_cast this
  rw [hcast]
  have hsum_lo : ((H - (h.1 + 1) : ℕ) : ℝ) * lo ≤
      ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (h.1 + 1) s' := by
    calc
      ((H - (h.1 + 1) : ℕ) : ℝ) * lo =
          ∑ s' : Fin S, M.trans s a s' * (((H - (h.1 + 1) : ℕ) : ℝ) * lo) := by
        rw [← Finset.sum_mul, M.trans_sum, one_mul]
      _ ≤ ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (h.1 + 1) s' :=
        Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hvb s').1 (M.trans_nonneg s a s'))
  have hsum_hi : ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (h.1 + 1) s' ≤
      ((H - (h.1 + 1) : ℕ) : ℝ) * hi := by
    calc
      ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (h.1 + 1) s'
          ≤ ∑ s' : Fin S, M.trans s a s' * (((H - (h.1 + 1) : ℕ) : ℝ) * hi) :=
        Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hvb s').2 (M.trans_nonneg s a s'))
      _ = ((H - (h.1 + 1) : ℕ) : ℝ) * hi := by rw [← Finset.sum_mul, M.trans_sum, one_mul]
  constructor <;> linarith [(hρ h s a).1, (hρ h s a).2]

-- Expected reward sum along trajectories equals Vval at stage 0
lemma Vval_zero_eq_sum_stateOcc {S A H : ℕ} (M : TabularMDP S A H)
    (ρ : Fin H → Fin S → Fin A → ℝ) {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    Vval M ρ π 0 M.start =
      ∑ h : Fin H, ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a := by
  by_cases hH : H = 0
  · subst hH
    simp [Vval_H]
  · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
    suffices htail : ∀ (k : ℕ) (hk : k ≤ H),
        ∑ s : Fin S, (if hlt : k < H then stateOcc M π ⟨k, hlt⟩ s else 0) * Vval M ρ π k s =
          ∑ h : Fin H, if k ≤ h.1 then
            ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a
          else 0 by
      have h0 := htail 0 (Nat.zero_le H)
      simp only [hHpos, ↓reduceDIte, Nat.zero_le, ↓reduceIte] at h0
      have hlhs : ∑ s : Fin S, stateOcc M π ⟨0, hHpos⟩ s * Vval M ρ π 0 s =
          Vval M ρ π 0 M.start := by
        simp [stateOcc_zero M hπ hHpos]
      rw [← hlhs, h0]
    suffices hrem : ∀ (rem : ℕ) (hrem_le : rem ≤ H),
        let k := H - rem
        ∑ s : Fin S, (if hlt : k < H then stateOcc M π ⟨k, hlt⟩ s else 0) * Vval M ρ π k s =
          ∑ h : Fin H, if k ≤ h.1 then
            ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a
          else 0 by
      intro k hk
      have h1 := hrem (H - k) (by omega)
      have hsub : H - (H - k) = k := by omega
      simpa [hsub] using h1
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Vval_H, mul_zero, Finset.sum_const_zero]
      symm
      apply Finset.sum_eq_zero
      intro h _
      have hnot : ¬ H ≤ h.1 := Nat.not_le.mpr h.2
      simp [hnot]
    | succ rem ih =>
      intro hrem_le
      let k := H - (rem + 1)
      have hk_lt : k < H := by omega
      have hk1 : k + 1 = H - rem := by omega
      have ih' : ∑ s : Fin S, (if hlt : k + 1 < H then stateOcc M π ⟨k + 1, hlt⟩ s else 0) *
          Vval M ρ π (k + 1) s =
          ∑ h : Fin H, if k + 1 ≤ h.1 then
            ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a else 0 := by
        have h0 := ih (by omega)
        dsimp only at h0
        rwa [← hk1] at h0
      change ∑ s : Fin S, (if hlt : k < H then stateOcc M π ⟨k, hlt⟩ s else 0) * Vval M ρ π k s =
        ∑ h : Fin H, if k ≤ h.1 then
          ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a else 0
      simp only [hk_lt, ↓reduceDIte]
      have hsplit :
          ∑ s : Fin S, stateOcc M π ⟨k, hk_lt⟩ s * Vval M ρ π k s =
            (∑ s : Fin S, stateOcc M π ⟨k, hk_lt⟩ s * ∑ a : Fin A, π ⟨k, hk_lt⟩ s a * ρ ⟨k, hk_lt⟩ s a) +
            ∑ s' : Fin S, (if hlt1 : k + 1 < H then stateOcc M π ⟨k + 1, hlt1⟩ s' else 0) *
              Vval M ρ π (k + 1) s' := by
        have hstep : ∀ s : Fin S,
            stateOcc M π ⟨k, hk_lt⟩ s * Vval M ρ π k s =
              stateOcc M π ⟨k, hk_lt⟩ s * ∑ a : Fin A, π ⟨k, hk_lt⟩ s a * ρ ⟨k, hk_lt⟩ s a +
              ∑ s' : Fin S, (stateOcc M π ⟨k, hk_lt⟩ s *
                ∑ a : Fin A, π ⟨k, hk_lt⟩ s a * M.trans s a s') * Vval M ρ π (k + 1) s' := by
          intro s
          rw [Vval_eq_sum_Qval M ρ π ⟨k, hk_lt⟩ s]
          unfold Qval
          rw [Finset.mul_sum]
          have hterm : ∀ a : Fin A,
              stateOcc M π ⟨k, hk_lt⟩ s *
                (π ⟨k, hk_lt⟩ s a * (ρ ⟨k, hk_lt⟩ s a +
                  ∑ s' : Fin S, M.trans s a s' * Vval M ρ π (k + 1) s')) =
              stateOcc M π ⟨k, hk_lt⟩ s * (π ⟨k, hk_lt⟩ s a * ρ ⟨k, hk_lt⟩ s a) +
              ∑ s' : Fin S,
                (stateOcc M π ⟨k, hk_lt⟩ s * (π ⟨k, hk_lt⟩ s a * M.trans s a s')) *
                  Vval M ρ π (k + 1) s' := by
            intro a
            rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro s' _; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s' _
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s' _
        by_cases hlt1 : k + 1 < H
        · simp only [hlt1, ↓reduceDIte]
          rw [← Finset.sum_mul, stateOcc_succ M hπ k hlt1 s']
        · have heqH : k + 1 = H := by omega
          simp only [heqH, Vval_H, mul_zero, Finset.sum_const_zero]
      rw [hsplit, ih']
      have hfin_split :
          ∑ h : Fin H, (if k ≤ h.1 then
            ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a else 0) =
          (∑ s : Fin S, stateOcc M π ⟨k, hk_lt⟩ s * ∑ a : Fin A, π ⟨k, hk_lt⟩ s a * ρ ⟨k, hk_lt⟩ s a) +
          ∑ h : Fin H, (if k + 1 ≤ h.1 then
            ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a else 0) := by
        have hterm : ∀ h : Fin H,
            (if k ≤ h.1 then
              ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a else 0) =
            (if h = ⟨k, hk_lt⟩ then
              ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a else 0) +
            (if k + 1 ≤ h.1 then
              ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * ρ h s a else 0) := by
          intro h
          by_cases heq : h = ⟨k, hk_lt⟩
          · subst heq; simp
          · have hne : h.1 ≠ k := fun hc => heq (Fin.ext hc)
            by_cases hle : k ≤ h.1
            · have hle1 : k + 1 ≤ h.1 := by omega
              simp [heq, hle, hle1]
            · have hle1 : ¬ k + 1 ≤ h.1 := by omega
              simp [heq, hle, hle1]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      rw [hfin_split]

lemma sum_trajProb_stage_fn {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (h : Fin H) (f : Fin S → Fin A → ℝ) :
    ∑ τ : Traj S A H, trajProb M π τ * f (τ.states h.castSucc) (τ.actions h) =
      ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * f s a := by
  let g : PrefixTraj S A (h.1 + 1) → ℝ :=
    fun τ₀ => f (τ₀.states (Fin.castSucc (Fin.last h.1))) (τ₀.actions (Fin.last h.1))
  have h1 :
      ∑ τ : Traj S A H, trajProb M π τ * f (τ.states h.castSucc) (τ.actions h) =
      ∑ τ : Traj S A H, trajProb M π τ * g (trajPrefix (h.1 + 1) h.2 τ) := by
    apply Finset.sum_congr rfl
    intro τ _
    rfl
  rw [h1, sum_trajProb_marginal M hπ (h.1 + 1) h.2 g]
  rw [← Equiv.sum_comp (prefixSnocEquiv S A h.1).symm, Fintype.sum_prod_type]
  have h2 : ∀ prev : PrefixTraj S A h.1,
      ∑ p : Fin A × Fin S,
        prefixProb M π (h.1 + 1) h.2 ((prefixSnocEquiv S A h.1).symm (prev, p)) *
          g ((prefixSnocEquiv S A h.1).symm (prev, p)) =
      prefixProb M π h.1 (Nat.le_of_lt h.2) prev *
        ∑ a : Fin A, π h (prev.states (Fin.last h.1)) a * f (prev.states (Fin.last h.1)) a := by
    intro prev
    rw [Fintype.sum_prod_type]
    have h3 : ∀ a : Fin A,
        ∑ s' : Fin S,
          prefixProb M π (h.1 + 1) h.2 ((prefixSnocEquiv S A h.1).symm (prev, a, s')) *
            g ((prefixSnocEquiv S A h.1).symm (prev, a, s')) =
        prefixProb M π h.1 (Nat.le_of_lt h.2) prev *
          (π h (prev.states (Fin.last h.1)) a * f (prev.states (Fin.last h.1)) a) := by
      intro a
      have hterm : ∀ s' : Fin S,
          prefixProb M π (h.1 + 1) h.2 ((prefixSnocEquiv S A h.1).symm (prev, a, s')) *
            g ((prefixSnocEquiv S A h.1).symm (prev, a, s')) =
          (prefixProb M π h.1 (Nat.le_of_lt h.2) prev *
            (π h (prev.states (Fin.last h.1)) a * f (prev.states (Fin.last h.1)) a)) *
            M.trans (prev.states (Fin.last h.1)) a s' := by
        intro s'
        simp only [g, prefixSnocEquiv, Equiv.coe_fn_symm_mk, prefixProb, Fin.snoc_castSucc,
          Fin.snoc_last]
        ring
      simp_rw [hterm, ← Finset.mul_sum, M.trans_sum, mul_one]
    simp_rw [h3, ← Finset.mul_sum]
  simp_rw [h2]
  have hpart : ∀ prev : PrefixTraj S A h.1,
      prefixProb M π h.1 (Nat.le_of_lt h.2) prev *
        ∑ a : Fin A, π h (prev.states (Fin.last h.1)) a * f (prev.states (Fin.last h.1)) a =
      ∑ s : Fin S,
        (if prev.states (Fin.last h.1) = s then prefixProb M π h.1 (Nat.le_of_lt h.2) prev else 0) *
        ∑ a : Fin A, π h s a * f s a := by
    intro prev
    simp
  simp_rw [hpart]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul, stateOcc_eq_prefix M hπ h s]

lemma Vval_zero_eq_sum_trajProb {S A H : ℕ} (M : TabularMDP S A H)
    (ρ : Fin H → Fin S → Fin A → ℝ) {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    Vval M ρ π 0 M.start =
      ∑ τ : Traj S A H, trajProb M π τ * ∑ h : Fin H, ρ h (τ.states h.castSucc) (τ.actions h) := by
  rw [Vval_zero_eq_sum_stateOcc M ρ hπ]
  simp_rw [← sum_trajProb_stage_fn M hπ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [← Finset.mul_sum]

def expectedReturn {S A H : ℕ} (M : TabularMDP S A H) (π : MarkovPolicy S A H) : ℝ :=
  Vval M (fun _ s a => M.meanReward s a) π 0 M.start

lemma expectedReturn_eq_sum_trajProb {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    expectedReturn M π =
      ∑ τ : Traj S A H, trajProb M π τ *
        ∑ h : Fin H, M.meanReward (τ.states h.castSucc) (τ.actions h) :=
  Vval_zero_eq_sum_trajProb M (fun _ s a => M.meanReward s a) hπ

-- Optimal value JStar via exact finite DP
def VoptAux {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) :
    (rem : ℕ) → rem ≤ H → Fin S → ℝ
  | 0, _, _ => 0
  | rem + 1, _, s =>
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) fun a : Fin A =>
        M.meanReward s a + ∑ s' : Fin S, M.trans s a s' * VoptAux hA M rem (by omega) s'

def Vopt {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) (h : ℕ) (s : Fin S) : ℝ :=
  if hh : h ≤ H then VoptAux hA M (H - h) (by omega) s else 0

def JStar {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) : ℝ :=
  Vopt hA M 0 M.start

lemma Vopt_H {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) (s : Fin S) :
    Vopt hA M H s = 0 := by
  simp [Vopt, VoptAux]

lemma Vopt_succ {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) (h : Fin H) (s : Fin S) :
    Vopt hA M h.1 s =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) fun a : Fin A =>
        M.meanReward s a + ∑ s' : Fin S, M.trans s a s' * Vopt hA M (h.1 + 1) s' := by
  unfold Vopt
  have hle : h.1 ≤ H := Nat.le_of_lt h.2
  have hle1 : h.1 + 1 ≤ H := h.2
  simp only [hle, hle1, ↓reduceDIte]
  have hsub : H - h.1 = (H - (h.1 + 1)) + 1 := by omega
  have haux : ∀ (r : ℕ) (hr : r ≤ H) (heq : r = (H - (h.1 + 1)) + 1),
      VoptAux hA M r hr s =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) fun a : Fin A =>
          M.meanReward s a +
            ∑ s' : Fin S, M.trans s a s' * VoptAux hA M (H - (h.1 + 1)) (by omega) s' := by
    intro r hr heq
    subst heq
    rfl
  exact haux (H - h.1) (by omega) hsub

lemma Vval_le_Vopt {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    ∀ (k : ℕ), k ≤ H → ∀ (s : Fin S),
      Vval M (fun _ s a => M.meanReward s a) π k s ≤ Vopt hA M k s := by
  suffices hrem : ∀ (rem : ℕ), rem ≤ H → ∀ (s : Fin S),
      Vval M (fun _ s a => M.meanReward s a) π (H - rem) s ≤ Vopt hA M (H - rem) s by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    have hsub : H - (H - k) = k := by omega
    rwa [hsub] at h1
  intro rem
  induction rem with
  | zero =>
    intro _ s
    simp [Vval_H, Vopt_H]
  | succ rem ih =>
    intro hrem_le s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [show H - (rem + 1) = h.1 from rfl, Vval_eq_sum_Qval, Vopt_succ hA M h s]
    calc
      ∑ a : Fin A, π h s a * Qval M (fun _ s a => M.meanReward s a) π h s a
          ≤ ∑ a : Fin A, π h s a *
              (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) fun a' : Fin A =>
                M.meanReward s a' + ∑ s' : Fin S, M.trans s a' s' * Vopt hA M (h.1 + 1) s') := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (hπ.1 h s a)
        refine le_trans ?_ (Finset.le_sup' (f := fun a' : Fin A =>
          M.meanReward s a' + ∑ s' : Fin S, M.trans s a' s' * Vopt hA M (h.1 + 1) s')
          (Finset.mem_univ a))
        unfold Qval
        rw [hstep]
        gcongr with s' _
        · exact M.trans_nonneg s a s'
        · exact ih (by omega) s'
      _ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) fun a' : Fin A =>
            M.meanReward s a' + ∑ s' : Fin S, M.trans s a' s' * Vopt hA M (h.1 + 1) s' := by
        rw [← Finset.sum_mul, hπ.2, one_mul]

lemma expectedReturn_le_JStar {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    expectedReturn M π ≤ JStar hA M :=
  Vval_le_Vopt hA M hπ 0 (Nat.zero_le H) M.start

def argmaxFin {A : ℕ} (hA : 1 ≤ A) (f : Fin A → ℝ) : Fin A :=
  Classical.choose (Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) f)

lemma argmaxFin_spec {A : ℕ} (hA : 1 ≤ A) (f : Fin A → ℝ) :
    f (argmaxFin hA f) = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) f :=
  (Classical.choose_spec
    (Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) f)).2.symm

lemma le_argmaxFin {A : ℕ} (hA : 1 ≤ A) (f : Fin A → ℝ) (a : Fin A) :
    f a ≤ f (argmaxFin hA f) := by
  rw [argmaxFin_spec hA f]
  exact Finset.le_sup' f (Finset.mem_univ a)

def optDetPolicy {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) :
    Fin H → Fin S → Fin A :=
  fun h s => argmaxFin hA fun a : Fin A =>
    M.meanReward s a + ∑ s' : Fin S, M.trans s a s' * Vopt hA M (h.1 + 1) s'

lemma Vval_optDetPolicy {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) :
    ∀ (k : ℕ), k ≤ H → ∀ (s : Fin S),
      Vval M (fun _ s a => M.meanReward s a) (detToMarkov (optDetPolicy hA M)) k s =
        Vopt hA M k s := by
  suffices hrem : ∀ (rem : ℕ), rem ≤ H → ∀ (s : Fin S),
      Vval M (fun _ s a => M.meanReward s a) (detToMarkov (optDetPolicy hA M)) (H - rem) s =
        Vopt hA M (H - rem) s by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    have hsub : H - (H - k) = k := by omega
    rwa [hsub] at h1
  intro rem
  induction rem with
  | zero =>
    intro _ s
    simp [Vval_H, Vopt_H]
  | succ rem ih =>
    intro hrem_le s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [show H - (rem + 1) = h.1 from rfl, Vval_eq_sum_Qval, Vopt_succ hA M h s]
    simp only [detToMarkov, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    unfold Qval
    rw [hstep]
    simp_rw [ih (by omega)]
    rw [← hstep]
    exact argmaxFin_spec hA (fun a : Fin A =>
      M.meanReward s a + ∑ s' : Fin S, M.trans s a s' * Vopt hA M (h.1 + 1) s')

lemma expectedReturn_optDetPolicy {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) :
    expectedReturn M (detToMarkov (optDetPolicy hA M)) = JStar hA M :=
  Vval_optDetPolicy hA M 0 (Nat.zero_le H) M.start

-- Section 3: Softmax Actor, Full-Score REINFORCE Update, and Path-Only Rule

abbrev Logits (S A H : ℕ) := Fin H → Fin S → Fin A → ℝ
abbrev BonusTable (S A H : ℕ) := Fin H → Fin S → Fin A → ℝ

def softmax {A : ℕ} (z : Fin A → ℝ) (a : Fin A) : ℝ :=
  Real.exp (z a) / ∑ a' : Fin A, Real.exp (z a')

lemma sum_exp_pos {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) :
    0 < ∑ a' : Fin A, Real.exp (z a') :=
  Finset.sum_pos (fun a' _ => Real.exp_pos (z a'))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)

lemma softmax_pos {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) (a : Fin A) :
    0 < softmax z a :=
  div_pos (Real.exp_pos (z a)) (sum_exp_pos hA z)

lemma softmax_nonneg {A : ℕ} (z : Fin A → ℝ) (a : Fin A) : 0 ≤ softmax z a := by
  unfold softmax
  exact div_nonneg (le_of_lt (Real.exp_pos (z a)))
    (Finset.sum_nonneg (fun a' _ => le_of_lt (Real.exp_pos (z a'))))

lemma softmax_sum_one {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) :
    ∑ a : Fin A, softmax z a = 1 := by
  unfold softmax
  rw [← Finset.sum_div, div_self (ne_of_gt (sum_exp_pos hA z))]

lemma softmax_le_one {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) (a : Fin A) :
    softmax z a ≤ 1 := by
  rw [← softmax_sum_one hA z]
  exact Finset.single_le_sum (fun a' _ => softmax_nonneg z a') (Finset.mem_univ a)

def softmaxPolicy {S A H : ℕ} (θ : Logits S A H) : MarkovPolicy S A H :=
  fun h s a => softmax (θ h s) a

lemma softmaxPolicy_valid {S A H : ℕ} (hA : 1 ≤ A) (θ : Logits S A H) :
    IsValidPolicy (softmaxPolicy θ) :=
  ⟨fun h s a => softmax_nonneg (θ h s) a, fun h s => softmax_sum_one hA (θ h s)⟩

lemma softmax_add_const {A : ℕ} (z : Fin A → ℝ) (c : ℝ) (a : Fin A) :
    softmax (fun a' => z a' + c) a = softmax z a := by
  unfold softmax
  simp_rw [Real.exp_add, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos c))]

lemma softmax_log_centered {A : ℕ} {p : Fin A → ℝ}
    (hp : ∀ a, 0 < p a) (hsum : ∑ a : Fin A, p a = 1) (a : Fin A) :
    softmax (fun a' => Real.log (p a') - (∑ b : Fin A, Real.log (p b)) / (A : ℝ)) a = p a := by
  have heq : (fun a' => Real.log (p a') - (∑ b : Fin A, Real.log (p b)) / (A : ℝ)) =
      (fun a' => Real.log (p a') + (- (∑ b : Fin A, Real.log (p b)) / (A : ℝ))) := by
    funext a'; ring
  rw [heq, softmax_add_const]
  unfold softmax
  simp_rw [Real.exp_log (hp _), hsum, div_one]

def epLogGrad {S A H : ℕ} (θ : Logits S A H) (τ : Traj S A H) : Logits S A H :=
  fun h s a =>
    (if τ.states h.castSucc = s then (1 : ℝ) else 0) *
      ((if τ.actions h = a then (1 : ℝ) else 0) - softmax (θ h s) a)

lemma epLogGrad_sum_zero {S A H : ℕ} (hA : 1 ≤ A) (θ : Logits S A H)
    (τ : Traj S A H) (h : Fin H) (s : Fin S) :
    ∑ a : Fin A, epLogGrad θ τ h s a = 0 := by
  unfold epLogGrad
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, softmax_sum_one hA]
  simp

lemma epLogGrad_abs_le_one {S A H : ℕ} (hA : 1 ≤ A) (θ : Logits S A H)
    (τ : Traj S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    |epLogGrad θ τ h s a| ≤ 1 := by
  unfold epLogGrad
  have hp0 := softmax_nonneg (θ h s) a
  have hp1 := softmax_le_one hA (θ h s) a
  split_ifs <;> simp only [one_mul, zero_mul, abs_zero, zero_le_one]
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [zero_sub, abs_neg, abs_of_nonneg hp0]; exact hp1

-- Exact partial derivative check confirming epLogGrad equals d/d theta_{h,s,a} sum_{h'} log pi_theta(a_{h'} | h', s_{h'})
lemma hasDerivAt_epLogLik {S A H : ℕ} (hA : 1 ≤ A) (θ : Logits S A H) (τ : Traj S A H)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    HasDerivAt
      (fun t : ℝ => ∑ h' : Fin H, Real.log (softmaxPolicy
        (fun h'' s'' a'' => θ h'' s'' a'' +
          if h'' = h ∧ s'' = s ∧ a'' = a then t else 0)
        h' (τ.states h'.castSucc) (τ.actions h')))
      (epLogGrad θ τ h s a) 0 := by
  have hterm : ∀ h' : Fin H,
      HasDerivAt
        (fun t : ℝ => Real.log (softmaxPolicy
          (fun h'' s'' a'' => θ h'' s'' a'' +
            if h'' = h ∧ s'' = s ∧ a'' = a then t else 0)
          h' (τ.states h'.castSucc) (τ.actions h')))
        (if h' = h then epLogGrad θ τ h s a else 0) 0 := by
    intro h'
    by_cases hh : h' = h
    · subst hh
      by_cases hs : τ.states h'.castSucc = s
      · simp only [↓reduceIte, epLogGrad, hs, one_mul]
        have heq_fn : (fun t : ℝ => Real.log (softmaxPolicy
            (fun h'' s'' a'' => θ h'' s'' a'' +
              if h'' = h' ∧ s'' = s ∧ a'' = a then t else 0)
            h' s (τ.actions h'))) =
          (fun t : ℝ => (θ h' s (τ.actions h') + if τ.actions h' = a then t else 0) -
            Real.log (∑ a' : Fin A, Real.exp (θ h' s a' + if a' = a then t else 0))) := by
          funext t
          simp only [softmaxPolicy, softmax, true_and]
          rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (sum_exp_pos hA _)),
            Real.log_exp]
        rw [heq_fn]
        have hnum : HasDerivAt
            (fun t : ℝ => θ h' s (τ.actions h') + if τ.actions h' = a then t else 0)
            (if τ.actions h' = a then (1 : ℝ) else 0) 0 := by
          by_cases ha : τ.actions h' = a
          · simp only [ha, ↓reduceIte]
            simpa using (hasDerivAt_const (0 : ℝ) (θ h' s a)).add (hasDerivAt_id (0 : ℝ))
          · simp only [ha, ↓reduceIte, add_zero]
            exact hasDerivAt_const 0 _
        have hden_sum : HasDerivAt
            (fun t : ℝ => ∑ a' : Fin A, Real.exp (θ h' s a' + if a' = a then t else 0))
            (Real.exp (θ h' s a)) 0 := by
          have hd : ∀ a' : Fin A, HasDerivAt
              (fun t : ℝ => Real.exp (θ h' s a' + if a' = a then t else 0))
              (if a' = a then Real.exp (θ h' s a) else 0) 0 := by
            intro a'
            by_cases ha' : a' = a
            · subst ha'
              simp only [↓reduceIte]
              have h1 := ((hasDerivAt_const (0 : ℝ) (θ h' s a')).add (hasDerivAt_id 0)).exp
              simpa using h1
            · simp only [ha', ↓reduceIte, add_zero]
              exact hasDerivAt_const 0 _
          simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun a' _ => hd a')
        have hden_log : HasDerivAt
            (fun t : ℝ => Real.log (∑ a' : Fin A, Real.exp (θ h' s a' + if a' = a then t else 0)))
            (softmax (θ h' s) a) 0 := by
          have hpos : ∑ a' : Fin A, Real.exp (θ h' s a' + if a' = a then (0 : ℝ) else 0) ≠ 0 := by
            simp only [ite_self, add_zero]
            exact ne_of_gt (sum_exp_pos hA _)
          have hlog := hden_sum.log hpos
          simpa [softmax] using hlog
        exact hnum.sub hden_log
      · simp only [↓reduceIte, epLogGrad, hs, zero_mul]
        have hconst : (fun t : ℝ => Real.log (softmaxPolicy
            (fun h'' s'' a'' => θ h'' s'' a'' +
              if h'' = h' ∧ s'' = s ∧ a'' = a then t else 0)
            h' (τ.states h'.castSucc) (τ.actions h'))) =
          fun _ => Real.log (softmaxPolicy θ h' (τ.states h'.castSucc) (τ.actions h')) := by
          funext t
          simp [softmaxPolicy, softmax, hs]
        rw [hconst]
        exact hasDerivAt_const 0 _
    · simp only [hh, ↓reduceIte]
      have hconst : (fun t : ℝ => Real.log (softmaxPolicy
          (fun h'' s'' a'' => θ h'' s'' a'' +
            if h'' = h ∧ s'' = s ∧ a'' = a then t else 0)
          h' (τ.states h'.castSucc) (τ.actions h'))) =
        fun _ => Real.log (softmaxPolicy θ h' (τ.states h'.castSucc) (τ.actions h')) := by
        funext t
        simp [softmaxPolicy, softmax, hh]
      rw [hconst]
      exact hasDerivAt_const 0 _
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun h' _ => hterm h')

def pathBonus {S A H : ℕ} (b : BonusTable S A H) (τ : Traj S A H) : ℝ :=
  ∑ h : Fin H, b h (τ.states h.castSucc) (τ.actions h)

lemma pathBonus_nonneg {S A H : ℕ} {b : BonusTable S A H}
    (hb : ∀ h s a, 0 ≤ b h s a) (τ : Traj S A H) : 0 ≤ pathBonus b τ :=
  Finset.sum_nonneg (fun h _ => hb h _ _)

-- Batch records, path histories (no Y), and full transcripts (with Y)
abbrev BatchRec (S A H : ℕ) := Σ B : ℕ, (Fin B → Traj S A H) × (Fin B → ℝ)
abbrev PathHistory (S A H : ℕ) := List (List (Traj S A H))
abbrev FullTranscript (S A H : ℕ) := List (BatchRec S A H)

instance instDiscreteMeasurableSpaceListTraj (S A H : ℕ) :
    DiscreteMeasurableSpace (List (Traj S A H)) :=
  discreteMeasurableSpace_list

instance instDiscreteMeasurableSpacePathHistory (S A H : ℕ) :
    DiscreteMeasurableSpace (PathHistory S A H) :=
  discreteMeasurableSpace_list

def stripBatch {S A H : ℕ} (rec : BatchRec S A H) : List (Traj S A H) :=
  List.ofFn rec.2.1

def stripReturns {S A H : ℕ} (tr : FullTranscript S A H) : PathHistory S A H :=
  tr.map stripBatch

def totalEpisodes {S A H : ℕ} (ph : PathHistory S A H) : ℕ :=
  (ph.map List.length).sum

lemma totalEpisodes_stripReturns {S A H : ℕ} (tr : FullTranscript S A H) :
    totalEpisodes (stripReturns tr) = (tr.map Sigma.fst).sum := by
  induction tr with
  | nil => rfl
  | cons rec rest ih =>
    simp [totalEpisodes, stripReturns, stripBatch] at ih ⊢
    omega

def allReturnsValid {S A H : ℕ} (tr : FullTranscript S A H) : Prop :=
  ∀ rec ∈ tr, ∀ i : Fin rec.1, 0 ≤ rec.2.2 i ∧ rec.2.2 i ≤ (H : ℝ)

def reinforceBatchUpdate {S A H : ℕ} (θ : Logits S A H) (b : BonusTable S A H)
    (η : ℝ) (rec : BatchRec S A H) : Logits S A H :=
  fun h s a =>
    θ h s a + (η / (rec.1 : ℝ)) *
      ∑ i : Fin rec.1, (rec.2.2 i + pathBonus b (rec.2.1 i)) * epLogGrad θ (rec.2.1 i) h s a

inductive BatchDecision (S A H : ℕ) where
  | stop
  | run (b : BonusTable S A H) (η : ℝ) (B : ℕ)

-- Path-only controller rule: structurally barred from accessing M or prior returns Y
structure PathOnlyRule where
  decide : (S A H : ℕ) → Fin S → ℝ → PathHistory S A H → BatchDecision S A H
  bonus_nonneg : ∀ S A H start ε ph b η B,
    decide S A H start ε ph = .run b η B → ∀ h s a, 0 ≤ b h s a
  step_nonneg : ∀ S A H start ε ph b η B,
    decide S A H start ε ph = .run b η B → 0 ≤ η
  batch_pos : ∀ S A H start ε ph b η B,
    decide S A H start ε ph = .run b η B → 1 ≤ B
  mixWeights : (S A H : ℕ) → Fin S → ℝ → (tr : FullTranscript S A H) →
    Fin (tr.length + 1) → ℝ
  mixWeights_nonneg : ∀ S A H start ε tr k, 0 ≤ mixWeights S A H start ε tr k
  mixWeights_sum : ∀ S A H start ε tr,
    ∑ k : Fin (tr.length + 1), mixWeights S A H start ε tr k = 1

def currentLogits {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    FullTranscript S A H → Logits S A H
  | [] => fun _ _ _ => 0
  | hd :: tl =>
      let tr := hd :: tl
      let prev := tr.dropLast
      let bRec := tr.getLast (List.cons_ne_nil hd tl)
      let θprev := currentLogits rule start ε prev
      match rule.decide S A H start ε (stripReturns prev) with
      | .stop => θprev
      | .run b η _ => reinforceBatchUpdate θprev b η bRec
termination_by tr => tr.length
decreasing_by
  simp

lemma currentLogits_nil {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    currentLogits (S := S) (A := A) (H := H) rule start ε [] = fun _ _ _ => 0 := by
  simp [currentLogits]

lemma currentLogits_append_singleton {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    (tr : FullTranscript S A H) (bRec : BatchRec S A H) :
    currentLogits rule start ε (tr ++ [bRec]) =
      match rule.decide S A H start ε (stripReturns tr) with
      | .stop => currentLogits rule start ε tr
      | .run b η _ => reinforceBatchUpdate (currentLogits rule start ε tr) b η bRec := by
  have hne : tr ++ [bRec] ≠ [] := by simp
  conv_lhs => unfold currentLogits
  cases hlist : tr ++ [bRec] with
  | nil => exact (hne hlist).elim
  | cons hd tl =>
    simp only [← hlist, List.dropLast_concat, List.getLast_concat]

def iterates {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    (tr : FullTranscript S A H) (k : Fin (tr.length + 1)) : Logits S A H :=
  currentLogits rule start ε (tr.take k.1)

lemma iterates_zero {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    (tr : FullTranscript S A H) :
    iterates rule start ε tr ⟨0, Nat.zero_lt_succ _⟩ = fun _ _ _ => 0 := by
  simp [iterates, currentLogits_nil]

lemma iterates_last {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    (tr : FullTranscript S A H) :
    iterates rule start ε tr (Fin.last tr.length) = currentLogits rule start ε tr := by
  simp [iterates]

def evalReturn {S A H : ℕ} (rule : PathOnlyRule) (M : TabularMDP S A H) (ε : ℝ)
    (tr : FullTranscript S A H) : ℝ :=
  ∑ k : Fin (tr.length + 1),
    rule.mixWeights S A H M.start ε tr k *
      expectedReturn M (softmaxPolicy (iterates rule M.start ε tr k))

-- Measurability of stripReturns and currentLogits
lemma measurable_stripBatch {S A H : ℕ} :
    Measurable (stripBatch (S := S) (A := A) (H := H)) := by
  rw [measurable_sigma_iff]
  intro B
  haveI : DiscreteMeasurableSpace (Fin B → Traj S A H) := discreteMeasurableSpace_fin_pi
  exact (Measurable.of_discrete (f := fun v : Fin B → Traj S A H => List.ofFn v)).comp measurable_fst

lemma measurable_stripReturns {S A H : ℕ} :
    Measurable (stripReturns (S := S) (A := A) (H := H)) := by
  apply measurable_of_list_ofFn
  intro n
  have h1 : Measurable (fun v : Fin n → BatchRec S A H => fun i : Fin n => stripBatch (v i)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_stripBatch.comp (measurable_pi_apply i)
  haveI : DiscreteMeasurableSpace (Fin n → List (Traj S A H)) := discreteMeasurableSpace_fin_pi
  have hmap : (fun v : Fin n → BatchRec S A H => stripReturns (List.ofFn v)) =
      (fun w : Fin n → List (Traj S A H) => List.ofFn w) ∘
        (fun v : Fin n → BatchRec S A H => fun i : Fin n => stripBatch (v i)) := by
    funext v
    simp only [Function.comp_apply, stripReturns, List.map_ofFn]
    rfl
  rw [hmap]
  exact (Measurable.of_discrete).comp h1

lemma measurable_softmax {A : ℕ} (a : Fin A) :
    Measurable (fun z : Fin A → ℝ => softmax z a) := by
  unfold softmax
  have h1 : Measurable (fun z : Fin A → ℝ => Real.exp (z a)) :=
    Real.continuous_exp.measurable.comp (measurable_pi_apply a)
  have h2 : Measurable (fun z : Fin A → ℝ => ∑ a' : Fin A, Real.exp (z a')) :=
    Finset.measurable_sum Finset.univ (fun a' _ =>
      Real.continuous_exp.measurable.comp (measurable_pi_apply a'))
  exact h1.div h2

lemma measurable_reinforceBatchUpdate {S A H : ℕ} (b : BonusTable S A H) (η : ℝ) :
    Measurable (fun p : Logits S A H × BatchRec S A H =>
      reinforceBatchUpdate p.1 b η p.2) := by
  have hswap : Measurable (fun q : BatchRec S A H × Logits S A H =>
      reinforceBatchUpdate q.2 b η q.1) := by
    have hcur : Measurable (fun r : (Σ B : ℕ, ((Fin B → Traj S A H) × (Fin B → ℝ)) × Logits S A H) =>
        reinforceBatchUpdate r.2.2 b η ⟨r.1, r.2.1⟩) := by
      rw [measurable_sigma_iff]
      intro B
      have hidx : Measurable (fun r : ((Fin B → Traj S A H) × (Fin B → ℝ)) × Logits S A H =>
          r.1.1) := measurable_fst.comp measurable_fst
      haveI : DiscreteMeasurableSpace (Fin B → Traj S A H) := discreteMeasurableSpace_fin_pi
      refine measurable_of_discrete_index hidx
        (g := fun τv r => reinforceBatchUpdate r.2 b η ⟨B, τv, r.1.2⟩) ?_
      intro τv
      rw [measurable_pi_iff]; intro h
      rw [measurable_pi_iff]; intro s
      rw [measurable_pi_iff]; intro a
      dsimp only
      unfold reinforceBatchUpdate
      have hθ : Measurable (fun r : ((Fin B → Traj S A H) × (Fin B → ℝ)) × Logits S A H =>
          r.2 h s a) :=
        (measurable_pi_apply a).comp ((measurable_pi_apply s).comp
          ((measurable_pi_apply h).comp measurable_snd))
      have hsum : Measurable (fun r : ((Fin B → Traj S A H) × (Fin B → ℝ)) × Logits S A H =>
          ∑ i : Fin B, (r.1.2 i + pathBonus b (τv i)) * epLogGrad r.2 (τv i) h s a) := by
        refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
        have hY : Measurable (fun r : ((Fin B → Traj S A H) × (Fin B → ℝ)) × Logits S A H =>
            r.1.2 i + pathBonus b (τv i)) :=
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).add
            (measurable_const (a := pathBonus b (τv i)))
        have hg : Measurable (fun r : ((Fin B → Traj S A H) × (Fin B → ℝ)) × Logits S A H =>
            epLogGrad r.2 (τv i) h s a) := by
          unfold epLogGrad
          refine (measurable_const (a := if (τv i).states h.castSucc = s then (1 : ℝ) else 0)).mul
            ((measurable_const (a := if (τv i).actions h = a then (1 : ℝ) else 0)).sub ?_)
          exact (measurable_softmax a).comp ((measurable_pi_apply s).comp
            ((measurable_pi_apply h).comp measurable_snd))
        exact hY.mul hg
      exact hθ.add ((measurable_const (a := η / (B : ℝ))).mul hsum)
    exact hcur.comp measurable_sigma_prod
  exact hswap.comp measurable_swap

lemma measurable_currentLogits {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    Measurable (currentLogits (S := S) (A := A) (H := H) rule start ε) := by
  apply measurable_of_list_ofFn
  intro n
  induction n with
  | zero =>
    have heq : (fun v : Fin 0 → BatchRec S A H => currentLogits rule start ε (List.ofFn v)) =
        fun _ => fun _ _ _ => 0 := by
      funext v
      simp [currentLogits_nil]
    rw [heq]
    exact measurable_const
  | succ n ih =>
    have hsplit : ∀ v : Fin (n + 1) → BatchRec S A H,
        List.ofFn v = List.ofFn (Fin.init v) ++ [v (Fin.last n)] := by
      intro v
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have heq : (fun v : Fin (n + 1) → BatchRec S A H =>
        currentLogits rule start ε (List.ofFn v)) =
      fun v =>
        match rule.decide S A H start ε (stripReturns (List.ofFn (Fin.init v))) with
        | .stop => currentLogits rule start ε (List.ofFn (Fin.init v))
        | .run b η _ =>
            reinforceBatchUpdate (currentLogits rule start ε (List.ofFn (Fin.init v))) b η
              (v (Fin.last n)) := by
      funext v
      rw [hsplit v, currentLogits_append_singleton]
    rw [heq]
    have hinit : Measurable (Fin.init : (Fin (n + 1) → BatchRec S A H) →
        (Fin n → BatchRec S A H)) := by
      rw [measurable_pi_iff]
      intro i
      exact measurable_pi_apply i.castSucc
    have hidx : Measurable (fun v : Fin (n + 1) → BatchRec S A H =>
        stripReturns (List.ofFn (Fin.init v))) :=
      measurable_stripReturns.comp ((measurable_listEquivSigma_symm.comp
        (measurable_sigma_mk n)).comp hinit)
    refine measurable_of_discrete_index hidx
      (g := fun ph v => match rule.decide S A H start ε ph with
        | .stop => currentLogits rule start ε (List.ofFn (Fin.init v))
        | .run b η _ =>
            reinforceBatchUpdate (currentLogits rule start ε (List.ofFn (Fin.init v))) b η
              (v (Fin.last n))) ?_
    intro ph
    cases hdec : rule.decide S A H start ε ph with
    | stop => simpa [hdec] using ih.comp hinit
    | run b η B =>
      simpa [hdec] using (measurable_reinforceBatchUpdate b η).comp
        ((ih.comp hinit).prodMk (measurable_pi_apply (Fin.last n)))

-- Section 4: Episode Measure, Batch Measure, Step Kernel, and Multi-Batch Interaction Law

def epReturnLaw {S A H : ℕ} (M : TabularMDP S A H) (τ : Traj S A H) : Measure ℝ :=
  Measure.map (fun r : Fin H → ℝ => ∑ h : Fin H, r h)
    (Measure.pi (fun h : Fin H => M.rewardLaw (τ.states h.castSucc) (τ.actions h)))

instance isProbabilityMeasure_epReturnLaw {S A H : ℕ} (M : TabularMDP S A H) (τ : Traj S A H) :
    IsProbabilityMeasure (epReturnLaw M τ) := by
  unfold epReturnLaw
  have hm : Measurable (fun r : Fin H → ℝ => ∑ h : Fin H, r h) :=
    Finset.measurable_sum Finset.univ (fun h _ => measurable_pi_apply h)
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

lemma ae_epReturnLaw_mem_Icc {S A H : ℕ} (M : TabularMDP S A H) (τ : Traj S A H) :
    ∀ᵐ y ∂(epReturnLaw M τ), y ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  unfold epReturnLaw
  have hm : Measurable (fun r : Fin H → ℝ => ∑ h : Fin H, r h) :=
    Finset.measurable_sum Finset.univ (fun h _ => measurable_pi_apply h)
  refine (ae_map_iff hm.aemeasurable (measurableSet_Icc (a := (0 : ℝ)) (b := (H : ℝ)))).mpr ?_
  have hall : ∀ h : Fin H,
      ∀ᵐ r : Fin H → ℝ ∂(Measure.pi (fun h' : Fin H =>
        M.rewardLaw (τ.states h'.castSucc) (τ.actions h'))),
      r h ∈ Set.Icc (0 : ℝ) 1 := by
    intro h
    have hmp := measurePreserving_eval
      (fun h' : Fin H => M.rewardLaw (τ.states h'.castSucc) (τ.actions h')) h
    exact hmp.quasiMeasurePreserving.ae (M.rewardLaw_support (τ.states h.castSucc) (τ.actions h))
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with r hr
  constructor
  · exact Finset.sum_nonneg (fun h _ => (hr h).1)
  · calc
      ∑ h : Fin H, r h ≤ ∑ _h : Fin H, (1 : ℝ) := Finset.sum_le_sum (fun h _ => (hr h).2)
      _ = (H : ℝ) := by simp

lemma integral_epReturnLaw_id {S A H : ℕ} (M : TabularMDP S A H) (τ : Traj S A H) :
    ∫ y, y ∂(epReturnLaw M τ) = ∑ h : Fin H, M.meanReward (τ.states h.castSucc) (τ.actions h) := by
  unfold epReturnLaw
  have hm : Measurable (fun r : Fin H → ℝ => ∑ h : Fin H, r h) :=
    Finset.measurable_sum Finset.univ (fun h _ => measurable_pi_apply h)
  let μ := Measure.pi (fun h : Fin H => M.rewardLaw (τ.states h.castSucc) (τ.actions h))
  have hmap : ∫ y, y ∂(Measure.map (fun r : Fin H → ℝ => ∑ h : Fin H, r h) μ) =
      ∫ r, ∑ h : Fin H, r h ∂μ :=
    integral_map (μ := μ) hm.aemeasurable measurable_id.aestronglyMeasurable
  rw [hmap]
  have hint : ∀ h : Fin H, Integrable (fun r : Fin H → ℝ => r h) μ := by
    intro h
    have hmp := measurePreserving_eval
      (fun h' : Fin H => M.rewardLaw (τ.states h'.castSucc) (τ.actions h')) h
    exact (hmp.integrable_comp_of_integrable
      (M.integrable_id_rewardLaw (τ.states h.castSucc) (τ.actions h)))
  rw [integral_finset_sum _ (fun h _ => hint h)]
  apply Finset.sum_congr rfl
  intro h _
  have hmp := measurePreserving_eval
    (fun h' : Fin H => M.rewardLaw (τ.states h'.castSucc) (τ.actions h')) h
  unfold TabularMDP.meanReward
  rw [← hmp.map_eq]
  symm
  exact integral_map (μ := μ) (measurable_pi_apply h).aemeasurable
    measurable_id.aestronglyMeasurable

lemma measurableEmbedding_prodMk_left {S A H : ℕ} (τ : Traj S A H) :
    MeasurableEmbedding (fun y : ℝ => (τ, y)) := by
  refine ⟨fun _ _ h => (Prod.mk.inj h).2, measurable_const.prodMk measurable_id, fun s hs => ?_⟩
  have heq : (fun y : ℝ => (τ, y)) '' s = ({τ} : Set (Traj S A H)) ×ˢ s := by
    ext ⟨τ', y⟩; simp [eq_comm, and_comm]
  rw [heq]
  exact MeasurableSet.prod (.of_discrete) hs

def episodeMeasure {S A H : ℕ} (M : TabularMDP S A H) (π : MarkovPolicy S A H) :
    Measure (Traj S A H × ℝ) :=
  ∑ τ : Traj S A H,
    ENNReal.ofReal (trajProb M π τ) • Measure.map (fun y => (τ, y)) (epReturnLaw M τ)

lemma isProbabilityMeasure_episodeMeasure {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    IsProbabilityMeasure (episodeMeasure M π) := by
  constructor
  unfold episodeMeasure
  rw [Measure.finset_sum_apply]
  have hterm : ∀ τ : Traj S A H,
      (ENNReal.ofReal (trajProb M π τ) •
        Measure.map (fun y => (τ, y)) (epReturnLaw M τ)) Set.univ =
      ENNReal.ofReal (trajProb M π τ) := by
    intro τ
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurableEmbedding_prodMk_left τ).measurable MeasurableSet.univ]
    simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => trajProb_nonneg M hπ τ),
    trajProb_sum_one M hπ, ENNReal.ofReal_one]

lemma ae_episodeMeasure_return_mem_Icc {S A H : ℕ} (M : TabularMDP S A H)
    (π : MarkovPolicy S A H) :
    ∀ᵐ ep ∂(episodeMeasure M π), ep.2 ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  rw [ae_iff]
  unfold episodeMeasure
  rw [Measure.finset_sum_apply]
  refine Finset.sum_eq_zero (fun τ _ => ?_)
  have hms : MeasurableSet {ep : Traj S A H × ℝ | ¬ ep.2 ∈ Set.Icc (0 : ℝ) (H : ℝ)} :=
    (measurable_snd measurableSet_Icc).compl
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurableEmbedding_prodMk_left τ).measurable hms]
  have h0 : epReturnLaw M τ ((fun y => (τ, y)) ⁻¹'
      {ep : Traj S A H × ℝ | ¬ ep.2 ∈ Set.Icc (0 : ℝ) (H : ℝ)}) = 0 := by
    simpa [ae_iff] using ae_epReturnLaw_mem_Icc M τ
  rw [h0, mul_zero]

lemma integral_episodeMeasure {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) {f : Traj S A H × ℝ → ℝ}
    (hf : ∀ τ : Traj S A H, Integrable (fun y => f (τ, y)) (epReturnLaw M τ)) :
    ∫ ep, f ep ∂(episodeMeasure M π) =
      ∑ τ : Traj S A H, trajProb M π τ * ∫ y, f (τ, y) ∂(epReturnLaw M τ) := by
  unfold episodeMeasure
  have hint : ∀ τ : Traj S A H,
      Integrable f (ENNReal.ofReal (trajProb M π τ) •
        Measure.map (fun y => (τ, y)) (epReturnLaw M τ)) := by
    intro τ
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact ((measurableEmbedding_prodMk_left τ).integrable_map_iff).mpr (hf τ)
  rw [integral_finset_sum_measure (fun τ _ => hint τ)]
  apply Finset.sum_congr rfl
  intro τ _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (trajProb_nonneg M hπ τ), smul_eq_mul]
  congr 1
  exact (measurableEmbedding_prodMk_left τ).integral_map f

lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    Measure.map f (∑ i ∈ s, μ i) = ∑ i ∈ s, Measure.map f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Measure.map_add _ _ hf, ih]

def batchRecOfEps {S A H : ℕ} (B : ℕ) (eps : Fin B → Traj S A H × ℝ) : BatchRec S A H :=
  ⟨B, fun i => (eps i).1, fun i => (eps i).2⟩

lemma measurable_batchRecOfEps {S A H : ℕ} (B : ℕ) :
    Measurable (batchRecOfEps (S := S) (A := A) (H := H) B) := by
  refine (measurable_sigma_mk B).comp ?_
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]; intro i; exact measurable_fst.comp (measurable_pi_apply i)
  · rw [measurable_pi_iff]; intro i; exact measurable_snd.comp (measurable_pi_apply i)

def batchRecMeasure {S A H : ℕ} (M : TabularMDP S A H) (π : MarkovPolicy S A H) (B : ℕ) :
    Measure (BatchRec S A H) :=
  Measure.map (batchRecOfEps B) (Measure.pi (fun _ : Fin B => episodeMeasure M π))

lemma isProbabilityMeasure_batchRecMeasure {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) (B : ℕ) :
    IsProbabilityMeasure (batchRecMeasure M π B) := by
  haveI : IsProbabilityMeasure (episodeMeasure M π) :=
    isProbabilityMeasure_episodeMeasure M hπ
  exact Measure.isProbabilityMeasure_map (measurable_batchRecOfEps B).aemeasurable

-- Equivalent sum-over-trajectories representation of batchRecMeasure (key for Giry measurability)
lemma batchRecMeasure_eq_sum {S A H : ℕ} (M : TabularMDP S A H) {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (B : ℕ) :
    batchRecMeasure M π B =
      ∑ τv : Fin B → Traj S A H,
        ENNReal.ofReal (∏ i : Fin B, trajProb M π (τv i)) •
          Measure.map (fun yv : Fin B → ℝ => (⟨B, τv, yv⟩ : BatchRec S A H))
            (Measure.pi (fun i : Fin B => epReturnLaw M (τv i))) := by
  haveI : IsProbabilityMeasure (episodeMeasure M π) :=
    isProbabilityMeasure_episodeMeasure M hπ
  have hpi :
      Measure.pi (fun _ : Fin B => episodeMeasure M π) =
        ∑ τv : Fin B → Traj S A H,
          ENNReal.ofReal (∏ i : Fin B, trajProb M π (τv i)) •
            Measure.map (fun yv : Fin B → ℝ => fun i : Fin B => (τv i, yv i))
              (Measure.pi (fun i : Fin B => epReturnLaw M (τv i))) := by
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.finset_sum_apply]
    have hprod_term : ∀ τv : Fin B → Traj S A H,
        (ENNReal.ofReal (∏ i : Fin B, trajProb M π (τv i)) •
          Measure.map (fun yv : Fin B → ℝ => fun i : Fin B => (τv i, yv i))
            (Measure.pi (fun i : Fin B => epReturnLaw M (τv i)))) (Set.univ.pi s) =
        ∏ i : Fin B,
          (ENNReal.ofReal (trajProb M π (τv i)) •
            Measure.map (fun y => (τv i, y)) (epReturnLaw M (τv i))) (s i) := by
      intro τv
      have hm_pair : Measurable (fun yv : Fin B → ℝ => fun i : Fin B => (τv i, yv i)) := by
        rw [measurable_pi_iff]
        intro i
        exact measurable_const.prodMk (measurable_pi_apply i)
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm_pair (MeasurableSet.univ_pi hs)]
      have hpre : (fun yv : Fin B → ℝ => fun i : Fin B => (τv i, yv i)) ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun i => (fun y => (τv i, y)) ⁻¹' s i) := by
        ext yv; simp
      rw [hpre, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg (fun i _ => trajProb_nonneg M hπ _),
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (measurableEmbedding_prodMk_left (τv i)).measurable (hs i)]
    simp_rw [hprod_term]
    rw [← Fintype.prod_sum (fun (i : Fin B) (τ : Traj S A H) =>
      (ENNReal.ofReal (trajProb M π τ) • Measure.map (fun y => (τ, y)) (epReturnLaw M τ)) (s i))]
    apply Finset.prod_congr rfl
    intro i _
    unfold episodeMeasure
    rw [Measure.finset_sum_apply]
  unfold batchRecMeasure
  rw [hpi, map_finset_sum_measure Finset.univ _ (measurable_batchRecOfEps B)]
  apply Finset.sum_congr rfl
  intro τv _
  rw [Measure.map_smul]
  congr 1
  have hm_pair : Measurable (fun yv : Fin B → ℝ => fun i : Fin B => (τv i, yv i)) := by
    rw [measurable_pi_iff]; intro i; exact measurable_const.prodMk (measurable_pi_apply i)
  rw [Measure.map_map (measurable_batchRecOfEps B) hm_pair]
  rfl

-- Single-step Markov kernel advancing the full transcript by one batch (or staying stopped)
def stepKernel {S A H : ℕ} (rule : PathOnlyRule) (M : TabularMDP S A H) (ε : ℝ)
    (tr : FullTranscript S A H) : Measure (FullTranscript S A H) :=
  match rule.decide S A H M.start ε (stripReturns tr) with
  | .stop => Measure.dirac tr
  | .run _ _ B =>
      Measure.map (fun rec => tr ++ [rec])
        (batchRecMeasure M (softmaxPolicy (currentLogits rule M.start ε tr)) B)

lemma isProbabilityMeasure_stepKernel {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) (tr : FullTranscript S A H) :
    IsProbabilityMeasure (stepKernel rule M ε tr) := by
  unfold stepKernel
  cases rule.decide S A H M.start ε (stripReturns tr) with
  | stop => infer_instance
  | run b η B =>
    haveI : IsProbabilityMeasure
        (batchRecMeasure M (softmaxPolicy (currentLogits rule M.start ε tr)) B) :=
      isProbabilityMeasure_batchRecMeasure M (softmaxPolicy_valid hA _) B
    have hm : Measurable (fun rec : BatchRec S A H => tr ++ [rec]) :=
      measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
    exact Measure.isProbabilityMeasure_map hm.aemeasurable

lemma measurable_trajProb_softmax {S A H : ℕ} (M : TabularMDP S A H) (τ : Traj S A H) :
    Measurable (fun θ : Logits S A H => trajProb M (softmaxPolicy θ) τ) := by
  unfold trajProb softmaxPolicy
  refine measurable_const.mul (Finset.measurable_prod Finset.univ (fun h _ => ?_))
  refine Measurable.mul ?_ measurable_const
  exact (measurable_softmax (τ.actions h)).comp
    ((measurable_pi_apply (τ.states h.castSucc)).comp (measurable_pi_apply h))

lemma measurable_stepKernel {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) :
    Measurable (stepKernel rule M ε) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  have heq : (fun tr : FullTranscript S A H => stepKernel rule M ε tr s) =
      fun tr => match rule.decide S A H M.start ε (stripReturns tr) with
        | .stop => Measure.dirac tr s
        | .run _ _ B =>
            (Measure.map (fun rec => tr ++ [rec])
              (batchRecMeasure M (softmaxPolicy (currentLogits rule M.start ε tr)) B)) s := by
    funext tr
    unfold stepKernel
    cases rule.decide S A H M.start ε (stripReturns tr) <;> rfl
  rw [heq]
  refine measurable_of_discrete_index (idx := stripReturns) measurable_stripReturns
    (g := fun ph tr => match rule.decide S A H M.start ε ph with
      | .stop => Measure.dirac tr s
      | .run _ _ B =>
          (Measure.map (fun rec => tr ++ [rec])
            (batchRecMeasure M (softmaxPolicy (currentLogits rule M.start ε tr)) B)) s) ?_
  intro ph
  cases hdec : rule.decide S A H M.start ε ph with
  | stop => simpa [hdec] using (Measure.measurable_coe hs).comp Measure.measurable_dirac
  | run b η B =>
    simp only [hdec]
    have hrew : ∀ tr : FullTranscript S A H,
        (Measure.map (fun rec => tr ++ [rec])
          (batchRecMeasure M (softmaxPolicy (currentLogits rule M.start ε tr)) B)) s =
        ∑ τv : Fin B → Traj S A H,
          ENNReal.ofReal (∏ i : Fin B, trajProb M (softmaxPolicy (currentLogits rule M.start ε tr)) (τv i)) *
            ∫⁻ yv : Fin B → ℝ, s.indicator 1 (tr ++ [⟨B, τv, yv⟩])
              ∂(Measure.pi (fun i : Fin B => epReturnLaw M (τv i))) := by
      intro tr
      have htr_m : Measurable (fun rec : BatchRec S A H => tr ++ [rec]) :=
        measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply htr_m hs, batchRecMeasure_eq_sum M (softmaxPolicy_valid hA _),
        Measure.finset_sum_apply]
      apply Finset.sum_congr rfl
      intro τv _
      rw [Measure.smul_apply, smul_eq_mul]
      congr 1
      have hmk : Measurable (fun yv : Fin B → ℝ => (⟨B, τv, yv⟩ : BatchRec S A H)) :=
        (measurable_sigma_mk B).comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hmk (htr_m hs), ← lintegral_indicator_one (hmk (htr_m hs))]
      rfl
    simp_rw [hrew]
    refine Finset.measurable_sum Finset.univ (fun τv _ => Measurable.mul ?_ ?_)
    · refine ENNReal.measurable_ofReal.comp ?_
      refine Finset.measurable_prod Finset.univ (fun i _ => ?_)
      exact (measurable_trajProb_softmax M (τv i)).comp (measurable_currentLogits rule M.start ε)
    · have hjoint : Measurable (fun p : FullTranscript S A H × (Fin B → ℝ) =>
          s.indicator (1 : FullTranscript S A H → ℝ≥0∞) (p.1 ++ [⟨B, τv, p.2⟩])) := by
        have happ : Measurable (fun p : FullTranscript S A H × (Fin B → ℝ) =>
            p.1 ++ [⟨B, τv, p.2⟩]) :=
          measurable_list_append_singleton.comp
            (measurable_fst.prodMk ((measurable_sigma_mk B).comp
              (measurable_const.prodMk measurable_snd)))
        exact (measurable_const.indicator hs).comp happ
      exact hjoint.lintegral_prod_right'

-- Multi-batch run measure after k steps
def runMeasure {S A H : ℕ} (rule : PathOnlyRule) (M : TabularMDP S A H) (ε : ℝ) :
    ℕ → Measure (FullTranscript S A H)
  | 0 => Measure.dirac []
  | k + 1 => (runMeasure rule M ε k).bind (stepKernel rule M ε)

lemma isProbabilityMeasure_runMeasure {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) :
    ∀ k : ℕ, IsProbabilityMeasure (runMeasure rule M ε k)
  | 0 => by unfold runMeasure; infer_instance
  | k + 1 => by
      haveI := isProbabilityMeasure_runMeasure hA rule M ε k
      haveI := isProbabilityMeasure_stepKernel hA rule M ε
      constructor
      unfold runMeasure
      rw [Measure.bind_apply MeasurableSet.univ (measurable_stepKernel hA rule M ε).aemeasurable]
      simp

lemma measurableSet_allReturnsValid (S A H : ℕ) :
    MeasurableSet {tr' : FullTranscript S A H | allReturnsValid tr'} := by
  rw [measurableSet_setOf]
  apply measurable_of_list_ofFn
  intro n
  rw [← measurableSet_setOf]
  have hall_eq : {v : Fin n → BatchRec S A H | allReturnsValid (List.ofFn v)} =
      ⋂ k : Fin n, (fun v : Fin n → BatchRec S A H => v k) ⁻¹'
        {rec : BatchRec S A H | ∀ i : Fin rec.1, 0 ≤ rec.2.2 i ∧ rec.2.2 i ≤ (H : ℝ)} := by
    ext v; simp [allReturnsValid, List.mem_ofFn]
  rw [hall_eq]
  refine MeasurableSet.iInter (fun k => (measurable_pi_apply k) ?_)
  rw [measurableSet_sigma_iff]
  intro B'
  have heq : Sigma.mk B' ⁻¹' {rec : BatchRec S A H |
      ∀ i : Fin rec.1, 0 ≤ rec.2.2 i ∧ rec.2.2 i ≤ (H : ℝ)} =
      ⋂ i : Fin B', ((fun p : (Fin B' → Traj S A H) × (Fin B' → ℝ) => p.2 i) ⁻¹'
        Set.Icc 0 (H : ℝ)) := by
    ext p; simp [Set.mem_Icc]
  rw [heq]
  exact MeasurableSet.iInter (fun i =>
    ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc)

lemma ae_stepKernel_allReturnsValid {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) {tr : FullTranscript S A H}
    (htr : allReturnsValid tr) :
    ∀ᵐ tr' ∂(stepKernel rule M ε tr), allReturnsValid tr' := by
  unfold stepKernel
  cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
  | stop =>
    rw [ae_dirac_iff (measurableSet_allReturnsValid S A H)]
    exact htr
  | run b η B =>
    dsimp only
    haveI : IsProbabilityMeasure (episodeMeasure M (softmaxPolicy (currentLogits rule M.start ε tr))) :=
      isProbabilityMeasure_episodeMeasure M (softmaxPolicy_valid hA _)
    have hm1 : Measurable (fun rec : BatchRec S A H => tr ++ [rec]) :=
      measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
    have hset := measurableSet_allReturnsValid S A H
    refine (ae_map_iff hm1.aemeasurable hset).mpr ?_
    unfold batchRecMeasure
    refine (ae_map_iff (measurable_batchRecOfEps B).aemeasurable (hm1 hset)).mpr ?_
    have hall : ∀ i : Fin B,
        ∀ᵐ eps : Fin B → Traj S A H × ℝ
          ∂(Measure.pi (fun _ : Fin B =>
            episodeMeasure M (softmaxPolicy (currentLogits rule M.start ε tr)))),
        (eps i).2 ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
      intro i
      have hmp := measurePreserving_eval
        (fun _ : Fin B => episodeMeasure M (softmaxPolicy (currentLogits rule M.start ε tr))) i
      exact hmp.quasiMeasurePreserving.ae (ae_episodeMeasure_return_mem_Icc M _)
    rw [← ae_all_iff] at hall
    filter_upwards [hall] with eps heps
    intro rec hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | rfl
    · exact htr rec hmem
    · intro i
      exact heps i

lemma ae_runMeasure_allReturnsValid {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) :
    ∀ k : ℕ, ∀ᵐ tr ∂(runMeasure rule M ε k), allReturnsValid tr
  | 0 => by
      unfold runMeasure
      rw [ae_dirac_iff (measurableSet_allReturnsValid S A H)]
      intro rec hmem; simp at hmem
  | k + 1 => by
      have ih := ae_runMeasure_allReturnsValid hA rule M ε k
      unfold runMeasure
      have hms := measurableSet_allReturnsValid S A H
      rw [ae_iff]
      change ((runMeasure rule M ε k).bind (stepKernel rule M ε))
        {tr' : FullTranscript S A H | allReturnsValid tr'}ᶜ = 0
      rw [Measure.bind_apply hms.compl (measurable_stepKernel hA rule M ε).aemeasurable]
      have hae : ∀ᵐ tr ∂(runMeasure rule M ε k),
          stepKernel rule M ε tr {tr' : FullTranscript S A H | allReturnsValid tr'}ᶜ = 0 := by
        filter_upwards [ih] with tr htr
        simpa [ae_iff] using ae_stepKernel_allReturnsValid hA rule M ε htr
      rw [lintegral_congr_ae hae, lintegral_zero]

-- Stopping stabilization: if every run stops within K_cap batches, runMeasure is constant for N >= K_cap
def stopsWithin (rule : PathOnlyRule) (S A H : ℕ) (start : Fin S) (ε : ℝ) (K_cap : ℕ) : Prop :=
  ∀ ph : PathHistory S A H, K_cap ≤ ph.length → rule.decide S A H start ε ph = .stop

lemma ae_runMeasure_length_le {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) :
    ∀ k : ℕ, ∀ᵐ tr ∂(runMeasure rule M ε k), tr.length ≤ k
  | 0 => by
      unfold runMeasure
      have hms : MeasurableSet {tr : FullTranscript S A H | tr.length ≤ 0} :=
        measurable_list_length (measurableSet_Iic)
      rw [ae_dirac_iff hms]
      simp
  | k + 1 => by
      have ih := ae_runMeasure_length_le hA rule M ε k
      have hms : MeasurableSet {tr : FullTranscript S A H | tr.length ≤ k + 1} :=
        measurable_list_length (measurableSet_Iic)
      unfold runMeasure
      rw [ae_iff]
      change ((runMeasure rule M ε k).bind (stepKernel rule M ε))
        {tr : FullTranscript S A H | tr.length ≤ k + 1}ᶜ = 0
      rw [Measure.bind_apply hms.compl (measurable_stepKernel hA rule M ε).aemeasurable]
      have hae : ∀ᵐ tr ∂(runMeasure rule M ε k),
          stepKernel rule M ε tr {tr' : FullTranscript S A H | tr'.length ≤ k + 1}ᶜ = 0 := by
        filter_upwards [ih] with tr htr
        unfold stepKernel
        cases rule.decide S A H M.start ε (stripReturns tr) with
        | stop =>
          have hle : tr.length ≤ k + 1 := Nat.le_succ_of_le htr
          simp [Measure.dirac_apply' _ hms.compl, hle]
        | run b η B =>
          have hm1 : Measurable (fun rec : BatchRec S A H => tr ++ [rec]) :=
            measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_apply hm1 hms.compl]
          have hempty : (fun rec : BatchRec S A H => tr ++ [rec]) ⁻¹'
              {tr' : FullTranscript S A H | tr'.length ≤ k + 1}ᶜ = ∅ := by
            ext rec; simp; omega
          rw [hempty, measure_empty]
      rw [lintegral_congr_ae hae, lintegral_zero]

lemma ae_runMeasure_stopped {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) {K_cap : ℕ}
    (hstop : stopsWithin rule S A H M.start ε K_cap) :
    ∀ k : ℕ, K_cap ≤ k →
      ∀ᵐ tr ∂(runMeasure rule M ε k), rule.decide S A H M.start ε (stripReturns tr) = .stop := by
  have hstop_ms : MeasurableSet {tr : FullTranscript S A H |
      rule.decide S A H M.start ε (stripReturns tr) = .stop} :=
    measurable_stripReturns (t := {ph : PathHistory S A H |
      rule.decide S A H M.start ε ph = .stop}) (.of_discrete)
  have hinv : ∀ k : ℕ,
      ∀ᵐ tr ∂(runMeasure rule M ε k),
        tr.length = k ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop := by
    intro k
    induction k with
    | zero =>
      unfold runMeasure
      have hms : MeasurableSet {tr : FullTranscript S A H |
          tr.length = 0 ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop} :=
        (measurable_list_length (measurableSet_singleton 0)).union hstop_ms
      rw [ae_dirac_iff hms]
      left; rfl
    | succ k ih =>
      have hms : MeasurableSet {tr : FullTranscript S A H |
          tr.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop} :=
        (measurable_list_length (measurableSet_singleton (k + 1))).union hstop_ms
      unfold runMeasure
      rw [ae_iff]
      change ((runMeasure rule M ε k).bind (stepKernel rule M ε))
        {tr : FullTranscript S A H |
          tr.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop}ᶜ = 0
      rw [Measure.bind_apply hms.compl (measurable_stepKernel hA rule M ε).aemeasurable]
      have hae : ∀ᵐ tr ∂(runMeasure rule M ε k),
          stepKernel rule M ε tr {tr' : FullTranscript S A H |
            tr'.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr') = .stop}ᶜ = 0 := by
        filter_upwards [ih] with tr htr
        unfold stepKernel
        cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
        | stop =>
          simp [Measure.dirac_apply' _ hms.compl, hdec]
        | run b η B =>
          have hlen : tr.length = k := by
            rcases htr with hlen | hst
            · exact hlen
            · rw [hdec] at hst; cases hst
          have hm1 : Measurable (fun rec : BatchRec S A H => tr ++ [rec]) :=
            measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_apply hm1 hms.compl]
          have hempty : (fun rec : BatchRec S A H => tr ++ [rec]) ⁻¹'
              {tr' : FullTranscript S A H |
                tr'.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr') = .stop}ᶜ = ∅ := by
            ext rec; simp [hlen]
          rw [hempty, measure_empty]
      rw [lintegral_congr_ae hae, lintegral_zero]
  intro k hk
  filter_upwards [hinv k] with tr htr
  rcases htr with hlen | hst
  · apply hstop
    simp [stripReturns, hlen, hk]
  · exact hst

lemma runMeasure_stable_of_stopsWithin {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) {K_cap : ℕ}
    (hstop : stopsWithin rule S A H M.start ε K_cap) :
    ∀ N : ℕ, K_cap ≤ N → runMeasure rule M ε N = runMeasure rule M ε K_cap := by
  intro N hN
  induction N with
  | zero =>
    have h0 : K_cap = 0 := Nat.le_zero.mp hN
    subst h0; rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hN with rfl | hlt
    · rfl
    · have hle : K_cap ≤ N := Nat.lt_succ_iff.mp hlt
      rw [← ih hle]
      conv_lhs => unfold runMeasure
      have hae : stepKernel rule M ε =ᵐ[runMeasure rule M ε N] Measure.dirac := by
        filter_upwards [ae_runMeasure_stopped hA rule M ε hstop N hle] with tr htr
        simp [stepKernel, htr]
      rw [Measure.bind_congr_right hae]
      ext s hs
      rw [Measure.bind_apply hs Measure.measurable_dirac.aemeasurable]
      simp_rw [Measure.dirac_apply' _ hs]
      rw [lintegral_indicator_one hs]

-- Explicit polynomials Q and P from Section 1 & Section 4
def Q_poly (S A H : ℕ) (E : ℝ) : ℝ :=
  4 * (10 : ℝ) ^ 43 * (S : ℝ) ^ 23 * (A : ℝ) ^ 17 * (H : ℝ) ^ 48 * E ^ 18

def P_poly (S A H : ℕ) (E : ℝ) : ℝ :=
  (10 : ℝ) ^ 74 * (S : ℝ) ^ 37 * (A : ℝ) ^ 29 * (H : ℝ) ^ 77 * E ^ 30

-- Section 5: Lemma 1 (Softmax Properties and Elementary Contraction)

def l1Norm {A : ℕ} (z : Fin A → ℝ) : ℝ := ∑ a : Fin A, |z a|
def l2NormSq {A : ℕ} (z : Fin A → ℝ) : ℝ := ∑ a : Fin A, (z a) ^ 2
def l2Norm {A : ℕ} (z : Fin A → ℝ) : ℝ := Real.sqrt (l2NormSq z)

def linfNorm {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) (fun a => |z a|)

def vecSpan {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) z -
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) z

def InOnePerp {A : ℕ} (z : Fin A → ℝ) : Prop := ∑ a : Fin A, z a = 0

lemma l2NormSq_nonneg {A : ℕ} (z : Fin A → ℝ) : 0 ≤ l2NormSq z :=
  Finset.sum_nonneg (fun a _ => sq_nonneg (z a))

lemma l2Norm_nonneg {A : ℕ} (z : Fin A → ℝ) : 0 ≤ l2Norm z := Real.sqrt_nonneg _

lemma l2Norm_sq {A : ℕ} (z : Fin A → ℝ) : (l2Norm z) ^ 2 = l2NormSq z :=
  Real.sq_sqrt (l2NormSq_nonneg z)

lemma l2Norm_zero {A : ℕ} : l2Norm (fun _ : Fin A => (0 : ℝ)) = 0 := by
  simp [l2Norm, l2NormSq]

lemma l2Norm_neg {A : ℕ} (z : Fin A → ℝ) : l2Norm (fun a => -z a) = l2Norm z := by
  simp [l2Norm, l2NormSq]

lemma l2Norm_sub_comm {A : ℕ} (z w : Fin A → ℝ) :
    l2Norm (fun a => z a - w a) = l2Norm (fun a => w a - z a) := by
  unfold l2Norm l2NormSq
  congr 1
  apply Finset.sum_congr rfl
  intro a _; ring

lemma l2Norm_smul {A : ℕ} (c : ℝ) (z : Fin A → ℝ) :
    l2Norm (fun a => c * z a) = |c| * l2Norm z := by
  unfold l2Norm l2NormSq
  have h : ∑ a : Fin A, (c * z a) ^ 2 = c ^ 2 * ∑ a : Fin A, (z a) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma inner_le_l2Norm_mul {A : ℕ} (u v : Fin A → ℝ) :
    ∑ a : Fin A, u a * v a ≤ l2Norm u * l2Norm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h1 : (∑ a : Fin A, u a * v a) ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
    rw [mul_pow, l2Norm_sq, l2Norm_sq]
    exact hcs
  have hnonneg : 0 ≤ l2Norm u * l2Norm v := mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1 hnonneg)

lemma l2Norm_add_le {A : ℕ} (u v : Fin A → ℝ) :
    l2Norm (fun a => u a + v a) ≤ l2Norm u + l2Norm v := by
  have hnonneg : 0 ≤ l2Norm u + l2Norm v := add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  rw [← Real.sqrt_sq hnonneg]
  change Real.sqrt (l2NormSq (fun a => u a + v a)) ≤ Real.sqrt ((l2Norm u + l2Norm v) ^ 2)
  apply Real.sqrt_le_sqrt
  have hexp : l2NormSq (fun a => u a + v a) =
      l2NormSq u + 2 * (∑ a : Fin A, u a * v a) + l2NormSq v := by
    unfold l2NormSq
    have h : ∀ a : Fin A, (u a + v a) ^ 2 = (u a) ^ 2 + 2 * (u a * v a) + (v a) ^ 2 := fun a => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, l2Norm_sq, l2Norm_sq]
  linarith [inner_le_l2Norm_mul u v]

lemma l2Norm_sub_le {A : ℕ} (u v : Fin A → ℝ) :
    l2Norm (fun a => u a - v a) ≤ l2Norm u + l2Norm v := by
  have h := l2Norm_add_le u (fun a => -v a)
  simpa [sub_eq_add_neg, l2Norm_neg] using h

lemma l2Norm_sum_le {ι : Type*} {A : ℕ} (s : Finset ι) (f : ι → Fin A → ℝ) :
    l2Norm (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [l2Norm_zero]
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact le_trans (l2Norm_add_le (f x) (fun a => ∑ i ∈ s, f i a)) (add_le_add_left ih _)

lemma l2Norm_le_l1Norm {A : ℕ} (z : Fin A → ℝ) : l2Norm z ≤ l1Norm z := by
  have hnonneg : 0 ≤ l1Norm z := Finset.sum_nonneg (fun a _ => abs_nonneg (z a))
  rw [← Real.sqrt_sq hnonneg]
  unfold l2Norm
  apply Real.sqrt_le_sqrt
  unfold l2NormSq l1Norm
  have hsum_sq : ∀ (s : Finset (Fin A)),
      ∑ a ∈ s, (z a) ^ 2 ≤ (∑ a ∈ s, |z a|) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      simp only [Finset.sum_insert hx, add_sq, sq_abs]
      have hcross : 0 ≤ 2 * |z x| * ∑ a ∈ s, |z a| :=
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (Finset.sum_nonneg (fun a _ => abs_nonneg _))
      linarith
  exact hsum_sq Finset.univ

lemma abs_le_l2Norm {A : ℕ} (z : Fin A → ℝ) (a : Fin A) : |z a| ≤ l2Norm z := by
  rw [← Real.sqrt_sq_eq_abs]
  unfold l2Norm l2NormSq
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun a' _ => sq_nonneg (z a')) (Finset.mem_univ a)

lemma linfNorm_le_l2Norm {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) :
    linfNorm hA z ≤ l2Norm z := by
  unfold linfNorm
  exact Finset.sup'_le _ _ (fun a _ => abs_le_l2Norm z a)

lemma l2Norm_le_sqrt_mul_linfNorm {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) :
    l2Norm z ≤ Real.sqrt (A : ℝ) * linfNorm hA z := by
  have hlinf : 0 ≤ linfNorm hA z := le_trans (abs_nonneg (z ⟨0, hA⟩))
    (Finset.le_sup' (f := fun a => |z a|) (Finset.mem_univ ⟨0, hA⟩))
  rw [← Real.sqrt_sq hlinf, ← Real.sqrt_mul (by positivity)]
  unfold l2Norm l2NormSq
  apply Real.sqrt_le_sqrt
  calc
    ∑ a : Fin A, (z a) ^ 2 ≤ ∑ _a : Fin A, (linfNorm hA z) ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Finset.le_sup' (f := fun a' => |z a'|) (Finset.mem_univ a)) 2
    _ = (A : ℝ) * (linfNorm hA z) ^ 2 := by simp

-- Derivative of softmax along a ray t |-> z + t * delta
lemma hasDerivAt_softmax_ray {A : ℕ} (hA : 1 ≤ A) (z δ : Fin A → ℝ) (t : ℝ) (a : Fin A) :
    let q := softmax (fun a' => z a' + t * δ a')
    let δbar := ∑ a' : Fin A, q a' * δ a'
    HasDerivAt (fun s : ℝ => softmax (fun a' => z a' + s * δ a') a)
      (q a * (δ a - δbar)) t := by
  intro q δbar
  have hnum : HasDerivAt (fun s : ℝ => Real.exp (z a + s * δ a))
      (Real.exp (z a + t * δ a) * δ a) t := by
    have hlin : HasDerivAt (fun s : ℝ => z a + s * δ a) (δ a) t := by
      simpa using ((hasDerivAt_id t).mul_const (δ a)).const_add (z a)
    exact hlin.exp
  have hden : HasDerivAt (fun s : ℝ => ∑ a' : Fin A, Real.exp (z a' + s * δ a'))
      (∑ a' : Fin A, Real.exp (z a' + t * δ a') * δ a') t := by
    refine HasDerivAt.fun_sum (u := Finset.univ) (fun a' _ => ?_)
    have hlin : HasDerivAt (fun s : ℝ => z a' + s * δ a') (δ a') t := by
      simpa using ((hasDerivAt_id t).mul_const (δ a')).const_add (z a')
    exact hlin.exp
  have hpos : ∑ a' : Fin A, Real.exp (z a' + t * δ a') ≠ 0 := ne_of_gt (sum_exp_pos hA _)
  have hdiv := hnum.div hden hpos
  convert hdiv using 1
  dsimp only [q, δbar, softmax]
  have hbar : (∑ a' : Fin A, Real.exp (z a' + t * δ a') /
      (∑ a'' : Fin A, Real.exp (z a'' + t * δ a'')) * δ a') =
      (∑ a' : Fin A, Real.exp (z a' + t * δ a') * δ a') /
        (∑ a'' : Fin A, Real.exp (z a'' + t * δ a'')) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a' _; ring
  rw [hbar]
  field_simp [hpos]

-- Lemma 1(1): l1Norm (softmax z' - softmax z) <= l2Norm (z' - z)
theorem softmax_l1_le_l2 {A : ℕ} (hA : 1 ≤ A) (z z' : Fin A → ℝ) :
    l1Norm (fun a => softmax z' a - softmax z a) ≤ l2Norm (fun a => z' a - z a) := by
  let δ : Fin A → ℝ := fun a => z' a - z a
  let sg : Fin A → ℝ := fun a => if softmax z a ≤ softmax z' a then 1 else -1
  let ψ : ℝ → ℝ := fun t => ∑ a : Fin A, sg a * softmax (fun a' => z a' + t * δ a') a
  have hderiv : ∀ t : ℝ, HasDerivAt ψ
      (∑ a : Fin A, sg a * (softmax (fun a' => z a' + t * δ a') a *
        (δ a - ∑ a' : Fin A, softmax (fun a'' => z a'' + t * δ a'') a' * δ a'))) t := by
    intro t
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
      (hasDerivAt_softmax_ray hA z δ t a).const_mul (sg a))
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
  have hdiff : DifferentiableOn ℝ ψ (Set.Ioo 0 1) :=
    fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope ψ (by norm_num : (0 : ℝ) < 1) hcont hdiff
  have hval : ψ 1 - ψ 0 = l1Norm (fun a => softmax z' a - softmax z a) := by
    unfold l1Norm
    simp only [ψ, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have h1 : (fun a' => z a' + (1 : ℝ) * δ a') = z' := by funext a'; simp [δ]
    have h0 : (fun a' => z a' + (0 : ℝ) * δ a') = z := by funext a'; simp
    rw [h1, h0]
    dsimp only [sg]
    split_ifs with hle
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  rw [sub_zero, div_one, hval, (hderiv c).deriv] at hc
  rw [← hc]
  let q := softmax (fun a' => z a' + c * δ a')
  let δbar := ∑ a' : Fin A, q a' * δ a'
  have hsum_q : ∑ a : Fin A, q a = 1 := softmax_sum_one hA _
  have hq_nn : ∀ a, 0 ≤ q a := fun a => softmax_nonneg _ a
  have h1 : ∑ a : Fin A, sg a * (q a * (δ a - δbar)) ≤ ∑ a : Fin A, q a * |δ a - δbar| := by
    apply Finset.sum_le_sum
    intro a _
    have habs : sg a * (δ a - δbar) ≤ |δ a - δbar| := by
      dsimp only [sg]
      split_ifs
      · simpa using le_abs_self (δ a - δbar)
      · simpa using neg_le_abs (δ a - δbar)
    have hrew : sg a * (q a * (δ a - δbar)) = q a * (sg a * (δ a - δbar)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left habs (hq_nn a)
  have h2 : (∑ a : Fin A, q a * |δ a - δbar|) ^ 2 ≤ ∑ a : Fin A, q a * (δ a - δbar) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => Real.sqrt (q a)) (fun a => Real.sqrt (q a) * |δ a - δbar|)
    have hlhs : ∑ a : Fin A, Real.sqrt (q a) * (Real.sqrt (q a) * |δ a - δbar|) =
        ∑ a : Fin A, q a * |δ a - δbar| := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_assoc, Real.mul_self_sqrt (hq_nn a)]
    have hrhs1 : ∑ a : Fin A, (Real.sqrt (q a)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hq_nn _)]
      exact hsum_q
    have hrhs2 : ∑ a : Fin A, (Real.sqrt (q a) * |δ a - δbar|) ^ 2 =
        ∑ a : Fin A, q a * (δ a - δbar) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_pow, Real.sq_sqrt (hq_nn a), sq_abs]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    exact hcs
  have hvar : ∑ a : Fin A, q a * (δ a - δbar) ^ 2 =
      (∑ a : Fin A, q a * (δ a) ^ 2) - δbar ^ 2 := by
    have hexp : ∀ a : Fin A, q a * (δ a - δbar) ^ 2 =
        q a * (δ a) ^ 2 - 2 * δbar * (q a * δ a) + δbar ^ 2 * q a := fun a => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_q]
    change (∑ a : Fin A, q a * (δ a) ^ 2) - 2 * δbar * δbar + δbar ^ 2 * 1 =
      (∑ a : Fin A, q a * (δ a) ^ 2) - δbar ^ 2
    ring
  have h3 : ∑ a : Fin A, q a * (δ a) ^ 2 ≤ l2NormSq δ := by
    calc
      ∑ a : Fin A, q a * (δ a) ^ 2 ≤ ∑ a : Fin A, q a * l2NormSq δ := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (hq_nn a)
        exact Finset.single_le_sum (fun a' _ => sq_nonneg (δ a')) (Finset.mem_univ a)
      _ = l2NormSq δ := by rw [← Finset.sum_mul, hsum_q, one_mul]
  have hsq : (∑ a : Fin A, q a * |δ a - δbar|) ^ 2 ≤ (l2Norm δ) ^ 2 := by
    rw [l2Norm_sq]
    linarith [h2, hvar, h3, sq_nonneg δbar]
  have hnonneg : 0 ≤ ∑ a : Fin A, q a * |δ a - δbar| :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hq_nn a) (abs_nonneg _))
  exact le_trans h1 ((le_abs_self _).trans (abs_le_of_sq_le_sq hsq (l2Norm_nonneg δ)))

-- Lemma 1(2): Euclidean non-expansiveness of f_alpha(z) = z - alpha * softmax(z) for alpha in [0, 2]
def fAlpha {A : ℕ} (α : ℝ) (z : Fin A → ℝ) (a : Fin A) : ℝ :=
  z a - α * softmax z a

theorem fAlpha_l2_contraction {A : ℕ} (hA : 1 ≤ A) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (z z' : Fin A → ℝ) :
    l2Norm (fun a => fAlpha α z' a - fAlpha α z a) ≤ l2Norm (fun a => z' a - z a) := by
  let w : Fin A → ℝ := fun a => fAlpha α z' a - fAlpha α z a
  by_cases hw : l2Norm w = 0
  · rw [hw]; exact l2Norm_nonneg _
  · have hw_pos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw)
    let u : Fin A → ℝ := fun a => w a / l2Norm w
    have hu_norm : l2Norm u = 1 := by
      have h1 : u = fun a => (l2Norm w)⁻¹ * w a := by
        funext a; simp [u, div_eq_inv_mul]
      rw [h1, l2Norm_smul, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ (ne_of_gt hw_pos)]
    let δ : Fin A → ℝ := fun a => z' a - z a
    let φ : ℝ → ℝ := fun t => ∑ a : Fin A, u a * fAlpha α (fun a' => z a' + t * δ a') a
    have hderiv : ∀ t : ℝ, HasDerivAt φ
        (∑ a : Fin A, u a * (δ a - α * (softmax (fun a' => z a' + t * δ a') a *
          (δ a - ∑ a' : Fin A, softmax (fun a'' => z a'' + t * δ a'') a' * δ a')))) t := by
      intro t
      refine HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => ?_)
      have hlin : HasDerivAt (fun s : ℝ => z a + s * δ a) (δ a) t := by
        simpa using ((hasDerivAt_id t).mul_const (δ a)).const_add (z a)
      have hsm := (hasDerivAt_softmax_ray hA z δ t a).const_mul α
      exact (hlin.sub hsm).const_mul (u a)
    have hcont : ContinuousOn φ (Set.Icc 0 1) :=
      fun t _ => (hderiv t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo 0 1) :=
      fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope φ (by norm_num : (0 : ℝ) < 1) hcont hdiff
    have hval : φ 1 - φ 0 = l2Norm w := by
      have h1 : (fun a' => z a' + (1 : ℝ) * δ a') = z' := by funext a'; simp [δ]
      have h0 : (fun a' => z a' + (0 : ℝ) * δ a') = z := by funext a'; simp
      simp only [φ, h1, h0, ← Finset.sum_sub_distrib, ← mul_sub]
      have hsum : ∑ a : Fin A, u a * w a = l2NormSq w / l2Norm w := by
        simp only [u, div_mul_eq_mul_div, ← Finset.sum_div, sq, l2NormSq]
      change ∑ a : Fin A, u a * w a = l2Norm w
      rw [hsum, ← l2Norm_sq w, sq, mul_div_cancel_right₀ _ (ne_of_gt hw_pos)]
    rw [sub_zero, div_one, hval, (hderiv c).deriv] at hc
    rw [← hc]
    let q := softmax (fun a' => z a' + c * δ a')
    let δbar := ∑ a' : Fin A, q a' * δ a'
    let Mv : Fin A → ℝ := fun a => q a * (δ a - δbar)
    let rhs : Fin A → ℝ := fun a => δ a - α * Mv a
    have hcs := inner_le_l2Norm_mul u rhs
    rw [hu_norm, one_mul] at hcs
    refine le_trans hcs ?_
    -- Show l2NormSq rhs <= l2NormSq delta via q_a^2 <= q_a
    unfold l2Norm
    apply Real.sqrt_le_sqrt
    have hquad : ∑ a : Fin A, δ a * Mv a = ∑ a : Fin A, q a * (δ a - δbar) ^ 2 := by
      have hsum0 : ∑ a : Fin A, δbar * Mv a = 0 := by
        rw [← Finset.mul_sum]
        have hMv0 : ∑ a : Fin A, Mv a = 0 := by
          have hqsum : ∑ a : Fin A, q a = 1 := softmax_sum_one hA _
          dsimp only [Mv]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqsum]
          dsimp only [δbar]
          ring
        rw [hMv0, mul_zero]
      have hdiff_eq : ∑ a : Fin A, δ a * Mv a - ∑ a : Fin A, δbar * Mv a =
          ∑ a : Fin A, q a * (δ a - δbar) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [Mv]; ring
      linarith
    have hMv_sq : ∑ a : Fin A, (Mv a) ^ 2 ≤ ∑ a : Fin A, q a * (δ a - δbar) ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      have hq0 := softmax_nonneg (fun a' => z a' + c * δ a') a
      have hq1 := softmax_le_one hA (fun a' => z a' + c * δ a') a
      have hqsq : (q a) ^ 2 ≤ q a := by nlinarith
      dsimp only [Mv]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hqsq (sq_nonneg _)
    have hquad_nn : 0 ≤ ∑ a : Fin A, q a * (δ a - δbar) ^ 2 :=
      Finset.sum_nonneg (fun a _ => mul_nonneg (softmax_nonneg _ a) (sq_nonneg _))
    have hexp : l2NormSq rhs =
        l2NormSq δ - 2 * α * (∑ a : Fin A, δ a * Mv a) + α ^ 2 * (∑ a : Fin A, (Mv a) ^ 2) := by
      unfold l2NormSq
      have h : ∀ a : Fin A, (rhs a) ^ 2 = (δ a) ^ 2 - 2 * α * (δ a * Mv a) + α ^ 2 * (Mv a) ^ 2 := by
        intro a; dsimp only [rhs]; ring
      simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hquad]
    have hα_prod : 0 ≤ α * (2 - α) * (∑ a : Fin A, q a * (δ a - δbar) ^ 2) :=
      mul_nonneg (mul_nonneg hα0 (by linarith)) hquad_nn
    nlinarith [sq_nonneg α]

-- Lemma 1(3): ||e_a - p||_2 <= sqrt 2 for any simplex vector p
theorem grad_l2_le_sqrt_two {A : ℕ} (a : Fin A) {p : Fin A → ℝ}
    (hp0 : ∀ a', 0 ≤ p a') (hpsum : ∑ a' : Fin A, p a' = 1) :
    l2Norm (fun a' => (if a = a' then (1 : ℝ) else 0) - p a') ≤ Real.sqrt 2 := by
  unfold l2Norm
  apply Real.sqrt_le_sqrt
  unfold l2NormSq
  have hsplit : ∑ a' : Fin A, ((if a = a' then (1 : ℝ) else 0) - p a') ^ 2 =
      (1 - p a) ^ 2 + ∑ a' ∈ Finset.univ.erase a, (p a') ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]
    congr 1
    apply Finset.sum_congr rfl
    intro a' ha'
    have hne : a ≠ a' := (Finset.ne_of_mem_erase ha').symm
    simp only [hne, ↓reduceIte, zero_sub, neg_sq]
  have herase_sum : ∑ a' ∈ Finset.univ.erase a, p a' = 1 - p a := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ a)
    linarith
  have herase_sq : ∑ a' ∈ Finset.univ.erase a, (p a') ^ 2 ≤ (1 - p a) ^ 2 := by
    rw [← herase_sum]
    have hgen : ∀ s : Finset (Fin A), ∑ a' ∈ s, (p a') ^ 2 ≤ (∑ a' ∈ s, p a') ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        simp only [Finset.sum_insert hx, add_sq]
        have hcross : 0 ≤ 2 * p x * ∑ a' ∈ s, p a' :=
          mul_nonneg (mul_nonneg (by norm_num) (hp0 x))
            (Finset.sum_nonneg (fun a' _ => hp0 a'))
        linarith
    exact hgen (Finset.univ.erase a)
  have hpa_le : p a ≤ 1 := by
    rw [← hpsum]
    exact Finset.single_le_sum (fun a' _ => hp0 a') (Finset.mem_univ a)
  have hpa_ge : 0 ≤ p a := hp0 a
  have hsq1 : (1 - p a) ^ 2 ≤ 1 := by nlinarith
  linarith

-- Lemma 1(4): Span properties, InOnePerp bounds, probability floor, and ratio perturbation
lemma vecSpan_nonneg {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) : 0 ≤ vecSpan hA z := by
  unfold vecSpan
  have hle : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) z ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) z :=
    le_trans (Finset.inf'_le z (Finset.mem_univ ⟨0, hA⟩))
      (Finset.le_sup' z (Finset.mem_univ ⟨0, hA⟩))
  linarith

lemma vecSpan_zero {A : ℕ} (hA : 1 ≤ A) :
    vecSpan hA (fun _ : Fin A => (0 : ℝ)) = 0 := by
  unfold vecSpan
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) (fun _ : Fin A => (0 : ℝ)) = 0 :=
    le_antisymm (Finset.sup'_le _ _ (fun _ _ => le_rfl))
      (Finset.le_sup' (f := fun _ : Fin A => (0 : ℝ)) (Finset.mem_univ ⟨0, hA⟩))
  have hinf : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) (fun _ : Fin A => (0 : ℝ)) = 0 :=
    le_antisymm (Finset.inf'_le (f := fun _ : Fin A => (0 : ℝ)) (Finset.mem_univ ⟨0, hA⟩))
      (Finset.le_inf' _ _ (fun _ _ => le_rfl))
  linarith

lemma vecSpan_add_const {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) (c : ℝ) :
    vecSpan hA (fun a => z a + c) = vecSpan hA z := by
  unfold vecSpan
  have hne : (Finset.univ : Finset (Fin A)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩
  have hsup : Finset.univ.sup' hne (fun a => z a + c) = Finset.univ.sup' hne z + c := by
    apply le_antisymm
    · refine Finset.sup'_le hne _ (fun a _ => add_le_add_right (Finset.le_sup' z (Finset.mem_univ a)) c)
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' hne z
      rw [ha]
      exact Finset.le_sup' (f := fun a' => z a' + c) (Finset.mem_univ a)
  have hinf : Finset.univ.inf' hne (fun a => z a + c) = Finset.univ.inf' hne z + c := by
    apply le_antisymm
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hne z
      rw [ha]
      exact Finset.inf'_le (f := fun a' => z a' + c) (Finset.mem_univ a)
    · refine Finset.le_inf' hne _ (fun a _ => add_le_add_right (Finset.inf'_le z (Finset.mem_univ a)) c)
  linarith

lemma vecSpan_add_le {A : ℕ} (hA : 1 ≤ A) (z w : Fin A → ℝ) :
    vecSpan hA (fun a => z a + w a) ≤ vecSpan hA z + 2 * linfNorm hA w := by
  unfold vecSpan linfNorm
  have hne : (Finset.univ : Finset (Fin A)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩
  have hsup : Finset.univ.sup' hne (fun a => z a + w a) ≤
      Finset.univ.sup' hne z + Finset.univ.sup' hne (fun a => |w a|) := by
    refine Finset.sup'_le hne _ (fun a _ => ?_)
    have h1 := Finset.le_sup' z (Finset.mem_univ a)
    have h2 := (le_abs_self (w a)).trans (Finset.le_sup' (f := fun b => |w b|) (Finset.mem_univ a))
    linarith
  have hinf : Finset.univ.inf' hne z - Finset.univ.sup' hne (fun a => |w a|) ≤
      Finset.univ.inf' hne (fun a => z a + w a) := by
    refine Finset.le_inf' hne _ (fun a _ => ?_)
    have h1 := Finset.inf'_le z (Finset.mem_univ a)
    have h2 := (neg_le_abs (w a)).trans (Finset.le_sup' (f := fun b => |w b|) (Finset.mem_univ a))
    linarith
  linarith

lemma vecSpan_add_le_l2 {A : ℕ} (hA : 1 ≤ A) (z w : Fin A → ℝ) :
    vecSpan hA (fun a => z a + w a) ≤ vecSpan hA z + 2 * l2Norm w :=
  le_trans (vecSpan_add_le hA z w) (by linarith [linfNorm_le_l2Norm hA w])

lemma vecSpan_convex_le {A : ℕ} (hA : 1 ≤ A) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (z w : Fin A → ℝ) :
    vecSpan hA (fun a => (1 - lam) * z a + lam * w a) ≤
      (1 - lam) * vecSpan hA z + lam * vecSpan hA w := by
  unfold vecSpan
  have hne : (Finset.univ : Finset (Fin A)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩
  have hsup : Finset.univ.sup' hne (fun a => (1 - lam) * z a + lam * w a) ≤
      (1 - lam) * Finset.univ.sup' hne z + lam * Finset.univ.sup' hne w := by
    refine Finset.sup'_le hne _ (fun a _ => add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' z (Finset.mem_univ a)) (by linarith))
      (mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ a)) hlam0))
  have hinf : (1 - lam) * Finset.univ.inf' hne z + lam * Finset.univ.inf' hne w ≤
      Finset.univ.inf' hne (fun a => (1 - lam) * z a + lam * w a) := by
    refine Finset.le_inf' hne _ (fun a _ => add_le_add
      (mul_le_mul_of_nonneg_left (Finset.inf'_le z (Finset.mem_univ a)) (by linarith))
      (mul_le_mul_of_nonneg_left (Finset.inf'_le w (Finset.mem_univ a)) hlam0))
  linarith

lemma linfNorm_le_vecSpan_of_inOnePerp {A : ℕ} (hA : 1 ≤ A) {z : Fin A → ℝ}
    (hz : InOnePerp z) : linfNorm hA z ≤ vecSpan hA z := by
  have hne : (Finset.univ : Finset (Fin A)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hinf_le_zero : Finset.univ.inf' hne z ≤ 0 := by
    have hsum : (A : ℝ) * Finset.univ.inf' hne z ≤ ∑ a : Fin A, z a := by
      calc
        (A : ℝ) * Finset.univ.inf' hne z = ∑ _a : Fin A, Finset.univ.inf' hne z := by simp
        _ ≤ ∑ a : Fin A, z a := Finset.sum_le_sum (fun a _ => Finset.inf'_le z (Finset.mem_univ a))
    rw [hz] at hsum
    nlinarith
  have hzero_le_sup : 0 ≤ Finset.univ.sup' hne z := by
    have hsum : ∑ a : Fin A, z a ≤ (A : ℝ) * Finset.univ.sup' hne z := by
      calc
        ∑ a : Fin A, z a ≤ ∑ _a : Fin A, Finset.univ.sup' hne z :=
          Finset.sum_le_sum (fun a _ => Finset.le_sup' z (Finset.mem_univ a))
        _ = (A : ℝ) * Finset.univ.sup' hne z := by simp
    rw [hz] at hsum
    nlinarith
  unfold linfNorm vecSpan
  refine Finset.sup'_le hne _ (fun a _ => ?_)
  have h1 := Finset.le_sup' z (Finset.mem_univ a)
  have h2 := Finset.inf'_le z (Finset.mem_univ a)
  rw [abs_le]
  constructor <;> linarith

lemma l2Norm_le_sqrt_card_mul_vecSpan {A : ℕ} (hA : 1 ≤ A) {z : Fin A → ℝ}
    (hz : InOnePerp z) : l2Norm z ≤ Real.sqrt (A : ℝ) * vecSpan hA z :=
  le_trans (l2Norm_le_sqrt_mul_linfNorm hA z)
    (mul_le_mul_of_nonneg_left (linfNorm_le_vecSpan_of_inOnePerp hA hz) (Real.sqrt_nonneg _))

lemma softmax_ge_inv_card_exp_neg_span {A : ℕ} (hA : 1 ≤ A) (z : Fin A → ℝ) (a : Fin A) :
    (1 / (A : ℝ)) * Real.exp (-vecSpan hA z) ≤ softmax z a := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hsum_pos : 0 < ∑ a' : Fin A, Real.exp (z a') := sum_exp_pos hA z
  have hbound : ∑ a' : Fin A, Real.exp (z a') ≤ (A : ℝ) * Real.exp (z a + vecSpan hA z) := by
    calc
      ∑ a' : Fin A, Real.exp (z a') ≤ ∑ _a' : Fin A, Real.exp (z a + vecSpan hA z) := by
        apply Finset.sum_le_sum
        intro a' _
        apply Real.exp_le_exp.mpr
        have h1 := Finset.le_sup' z (Finset.mem_univ a')
        have h2 := Finset.inf'_le z (Finset.mem_univ a)
        unfold vecSpan
        linarith
      _ = (A : ℝ) * Real.exp (z a + vecSpan hA z) := by simp
  unfold softmax
  rw [one_div, Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ hApos hsum_pos,
    inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    ∑ a' : Fin A, Real.exp (z a')
        ≤ (A : ℝ) * Real.exp (z a + vecSpan hA z) := hbound
    _ = Real.exp (z a) * (A : ℝ) * Real.exp (vecSpan hA z) := by
      rw [Real.exp_add]; ring

lemma softmax_ratio_bounds {A : ℕ} (hA : 1 ≤ A) {z z' : Fin A → ℝ} {Δ : ℝ}
    (hΔ : ∀ a : Fin A, |z' a - z a| ≤ Δ) (a : Fin A) :
    Real.exp (-2 * Δ) * softmax z a ≤ softmax z' a ∧
      softmax z' a ≤ Real.exp (2 * Δ) * softmax z a := by
  have hpt : ∀ b : Fin A,
      Real.exp (-Δ) * Real.exp (z b) ≤ Real.exp (z' b) ∧
      Real.exp (z' b) ≤ Real.exp Δ * Real.exp (z b) := by
    intro b
    have hb := abs_le.mp (hΔ b)
    constructor
    · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hsum_lo : Real.exp (-Δ) * ∑ b : Fin A, Real.exp (z b) ≤ ∑ b : Fin A, Real.exp (z' b) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun b _ => (hpt b).1)
  have hsum_hi : ∑ b : Fin A, Real.exp (z' b) ≤ Real.exp Δ * ∑ b : Fin A, Real.exp (z b) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun b _ => (hpt b).2)
  have hpos1 := sum_exp_pos hA z
  have hpos2 := sum_exp_pos hA z'
  unfold softmax
  constructor
  · rw [mul_div_assoc', div_le_div_iff₀ hpos1 hpos2]
    calc
      Real.exp (-2 * Δ) * Real.exp (z a) * ∑ b : Fin A, Real.exp (z' b)
          ≤ Real.exp (-2 * Δ) * Real.exp (z a) * (Real.exp Δ * ∑ b : Fin A, Real.exp (z b)) :=
        mul_le_mul_of_nonneg_left hsum_hi (by positivity)
      _ = (Real.exp (-Δ) * Real.exp (z a)) * ∑ b : Fin A, Real.exp (z b) := by
        have he : Real.exp (-2 * Δ) * Real.exp Δ = Real.exp (-Δ) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (-2 * Δ) * Real.exp (z a) * (Real.exp Δ * ∑ b : Fin A, Real.exp (z b))
              = (Real.exp (-2 * Δ) * Real.exp Δ) * Real.exp (z a) * ∑ b : Fin A, Real.exp (z b) := by ring
          _ = Real.exp (-Δ) * Real.exp (z a) * ∑ b : Fin A, Real.exp (z b) := by rw [he]
      _ ≤ Real.exp (z' a) * ∑ b : Fin A, Real.exp (z b) :=
        mul_le_mul_of_nonneg_right (hpt a).1 (le_of_lt hpos1)
  · rw [mul_div_assoc', div_le_div_iff₀ hpos2 hpos1]
    calc
      Real.exp (z' a) * ∑ b : Fin A, Real.exp (z b)
          ≤ (Real.exp Δ * Real.exp (z a)) * ∑ b : Fin A, Real.exp (z b) :=
        mul_le_mul_of_nonneg_right (hpt a).2 (le_of_lt hpos1)
      _ = Real.exp (2 * Δ) * Real.exp (z a) * (Real.exp (-Δ) * ∑ b : Fin A, Real.exp (z b)) := by
        have he : Real.exp (2 * Δ) * Real.exp (-Δ) = Real.exp Δ := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp Δ * Real.exp (z a) * ∑ b : Fin A, Real.exp (z b)
              = (Real.exp (2 * Δ) * Real.exp (-Δ)) * Real.exp (z a) * ∑ b : Fin A, Real.exp (z b) := by rw [he]
          _ = Real.exp (2 * Δ) * Real.exp (z a) * (Real.exp (-Δ) * ∑ b : Fin A, Real.exp (z b)) := by ring
      _ ≤ Real.exp (2 * Δ) * Real.exp (z a) * ∑ b : Fin A, Real.exp (z' b) :=
        mul_le_mul_of_nonneg_left hsum_lo (by positivity)

-- Section 6: Lemma 2 (Deterministic Shadow-Logit Tracking and 1^perp Invariance)

def shadowBatchUpdate {S A H : ℕ} (θhat : Logits S A H) (b : BonusTable S A H)
    (η : ℝ) (paths : List (Traj S A H)) : Logits S A H :=
  fun h s a =>
    θhat h s a + (η / (paths.length : ℝ)) *
      (paths.map (fun τ => pathBonus b τ * epLogGrad θhat τ h s a)).sum

lemma shadowBatchUpdate_stripBatch {S A H : ℕ} (θhat : Logits S A H) (b : BonusTable S A H)
    (η : ℝ) (rec : BatchRec S A H) :
    shadowBatchUpdate θhat b η (stripBatch rec) =
      fun h s a =>
        θhat h s a + (η / (rec.1 : ℝ)) *
          ∑ i : Fin rec.1, pathBonus b (rec.2.1 i) * epLogGrad θhat (rec.2.1 i) h s a := by
  funext h s a
  unfold shadowBatchUpdate stripBatch
  simp only [List.length_ofFn, List.map_ofFn]
  congr 2
  rw [List.sum_ofFn]
  rfl

def currentShadowLogits {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    PathHistory S A H → Logits S A H
  | [] => fun _ _ _ => 0
  | hd :: tl =>
      let ph := hd :: tl
      let prev := ph.dropLast
      let paths := ph.getLast (List.cons_ne_nil hd tl)
      let θprev := currentShadowLogits rule start ε prev
      match rule.decide S A H start ε prev with
      | .stop => θprev
      | .run b η _ => shadowBatchUpdate θprev b η paths
termination_by ph => ph.length
decreasing_by
  simp

lemma currentShadowLogits_nil {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    currentShadowLogits (S := S) (A := A) (H := H) rule start ε [] = fun _ _ _ => 0 := by
  simp [currentShadowLogits]

lemma currentShadowLogits_append_singleton {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S)
    (ε : ℝ) (ph : PathHistory S A H) (paths : List (Traj S A H)) :
    currentShadowLogits rule start ε (ph ++ [paths]) =
      match rule.decide S A H start ε ph with
      | .stop => currentShadowLogits rule start ε ph
      | .run b η _ => shadowBatchUpdate (currentShadowLogits rule start ε ph) b η paths := by
  have hne : ph ++ [paths] ≠ [] := by simp
  conv_lhs => unfold currentShadowLogits
  cases hlist : ph ++ [paths] with
  | nil => exact (hne hlist).elim
  | cons hd tl =>
    simp only [← hlist, List.dropLast_concat, List.getLast_concat]

def shadowIterates {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    (ph : PathHistory S A H) (k : Fin (ph.length + 1)) : Logits S A H :=
  currentShadowLogits rule start ε (ph.take k.1)

def stepSizeSum {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    PathHistory S A H → ℝ
  | [] => 0
  | hd :: tl =>
      let ph := hd :: tl
      let prev := ph.dropLast
      stepSizeSum rule start ε prev +
        match rule.decide S A H start ε prev with
        | .stop => 0
        | .run _ η _ => η
termination_by ph => ph.length
decreasing_by
  simp

lemma stepSizeSum_nil {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    stepSizeSum (S := S) (A := A) (H := H) rule start ε [] = 0 := by
  simp [stepSizeSum]

lemma stepSizeSum_append_singleton {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S)
    (ε : ℝ) (ph : PathHistory S A H) (paths : List (Traj S A H)) :
    stepSizeSum rule start ε (ph ++ [paths]) =
      stepSizeSum rule start ε ph +
        match rule.decide S A H start ε ph with
        | .stop => 0
        | .run _ η _ => η := by
  have hne : ph ++ [paths] ≠ [] := by simp
  conv_lhs => unfold stepSizeSum
  cases hlist : ph ++ [paths] with
  | nil => exact (hne hlist).elim
  | cons hd tl =>
    simp only [← hlist, List.dropLast_concat]

-- Lemma 2(1): 1^perp invariance for single-step true and shadow updates
lemma inOnePerp_reinforceBatchUpdate {S A H : ℕ} (hA : 1 ≤ A) {θ : Logits S A H}
    (hθ : ∀ h s, InOnePerp (θ h s)) (b : BonusTable S A H) (η : ℝ)
    (rec : BatchRec S A H) (h : Fin H) (s : Fin S) :
    InOnePerp (reinforceBatchUpdate θ b η rec h s) := by
  unfold InOnePerp reinforceBatchUpdate
  rw [Finset.sum_add_distrib, hθ h s, zero_add, ← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∀ i : Fin rec.1,
      ∑ a : Fin A, (rec.2.2 i + pathBonus b (rec.2.1 i)) * epLogGrad θ (rec.2.1 i) h s a = 0 := by
    intro i
    rw [← Finset.mul_sum, epLogGrad_sum_zero hA, mul_zero]
  simp [hzero]

lemma inOnePerp_shadowBatchUpdate {S A H : ℕ} (hA : 1 ≤ A) {θhat : Logits S A H}
    (hθ : ∀ h s, InOnePerp (θhat h s)) (b : BonusTable S A H) (η : ℝ)
    (paths : List (Traj S A H)) (h : Fin H) (s : Fin S) :
    InOnePerp (shadowBatchUpdate θhat b η paths h s) := by
  unfold InOnePerp shadowBatchUpdate
  rw [Finset.sum_add_distrib, hθ h s, zero_add, ← Finset.mul_sum]
  have hlist : ∀ l : List (Traj S A H),
      ∑ a : Fin A, (l.map (fun τ => pathBonus b τ * epLogGrad θhat τ h s a)).sum = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons τ rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, add_zero]
      rw [← Finset.mul_sum, epLogGrad_sum_zero hA, mul_zero]
  rw [hlist paths, mul_zero]

lemma inOnePerp_currentLogits {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule) (start : Fin S)
    (ε : ℝ) (tr : FullTranscript S A H) :
    ∀ h s, InOnePerp (currentLogits rule start ε tr h s) := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro h s
    simp [currentLogits_nil, InOnePerp]
  | append_singleton tr rec ih =>
    rw [currentLogits_append_singleton]
    cases rule.decide S A H start ε (stripReturns tr) with
    | stop => exact ih
    | run b η B => exact inOnePerp_reinforceBatchUpdate hA ih b η rec

lemma inOnePerp_currentShadowLogits {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (start : Fin S) (ε : ℝ) (ph : PathHistory S A H) :
    ∀ h s, InOnePerp (currentShadowLogits rule start ε ph h s) := by
  induction ph using List.reverseRecOn with
  | nil =>
    intro h s
    simp [currentShadowLogits_nil, InOnePerp]
  | append_singleton ph paths ih =>
    rw [currentShadowLogits_append_singleton]
    cases rule.decide S A H start ε ph with
    | stop => exact ih
    | run b η B => exact inOnePerp_shadowBatchUpdate hA ih b η paths

-- Lemma 2(2): One-step contraction and deterministic shadow-logit tracking bound
lemma shadow_tracking_step {S A H : ℕ} (hA : 1 ≤ A) (θ θhat : Logits S A H)
    (b : BonusTable S A H) (η : ℝ) (rec : BatchRec S A H)
    (hb_nn : ∀ h s a, 0 ≤ b h s a) (hη : 0 ≤ η)
    (hcap : ∀ τ : Traj S A H, η * pathBonus b τ ≤ 1)
    (hY : ∀ i : Fin rec.1, 0 ≤ rec.2.2 i ∧ rec.2.2 i ≤ (H : ℝ))
    (h : Fin H) (s : Fin S) :
    l2Norm (fun a => reinforceBatchUpdate θ b η rec h s a -
        shadowBatchUpdate θhat b η (stripBatch rec) h s a) ≤
      l2Norm (fun a => θ h s a - θhat h s a) + Real.sqrt 2 * (H : ℝ) * η := by
  by_cases hB : rec.1 = 0
  · have hrew : (fun a => reinforceBatchUpdate θ b η rec h s a -
        shadowBatchUpdate θhat b η (stripBatch rec) h s a) =
        fun a => θ h s a - θhat h s a := by
      funext a
      rw [shadowBatchUpdate_stripBatch]
      unfold reinforceBatchUpdate
      simp [hB]
    rw [hrew]
    have hnn : 0 ≤ Real.sqrt 2 * (H : ℝ) * η := by positivity
    linarith
  · have hBpos : (0 : ℝ) < (rec.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB
    let α : ℝ := (η / (rec.1 : ℝ)) *
      ∑ i : Fin rec.1, pathBonus b (rec.2.1 i) *
        (if (rec.2.1 i).states h.castSucc = s then (1 : ℝ) else 0)
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      refine mul_nonneg (div_nonneg hη (le_of_lt hBpos)) (Finset.sum_nonneg (fun i _ => ?_))
      exact mul_nonneg (pathBonus_nonneg hb_nn _) (by split_ifs <;> norm_num)
    have hα1 : α ≤ 1 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_one hBpos, Finset.mul_sum]
      calc
        ∑ i : Fin rec.1, η * (pathBonus b (rec.2.1 i) *
            (if (rec.2.1 i).states h.castSucc = s then (1 : ℝ) else 0))
            ≤ ∑ _i : Fin rec.1, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have h1 := hcap (rec.2.1 i)
          have h2 := mul_nonneg hη (pathBonus_nonneg hb_nn (rec.2.1 i))
          split_ifs
          · linarith
          · simp
        _ = (rec.1 : ℝ) := by simp
    let yTerm : Fin A → ℝ := fun a =>
      (η / (rec.1 : ℝ)) * ∑ i : Fin rec.1, rec.2.2 i * epLogGrad θ (rec.2.1 i) h s a
    have hdecomp : (fun a => reinforceBatchUpdate θ b η rec h s a -
        shadowBatchUpdate θhat b η (stripBatch rec) h s a) =
        fun a => (fAlpha α (θ h s) a - fAlpha α (θhat h s) a) + yTerm a := by
      funext a
      rw [shadowBatchUpdate_stripBatch]
      dsimp only [α, yTerm]
      unfold reinforceBatchUpdate fAlpha epLogGrad
      simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
      have hcancel : ∀ z : Fin A → ℝ,
          ∑ i : Fin rec.1, pathBonus b (rec.2.1 i) *
            ((if (rec.2.1 i).states h.castSucc = s then (1 : ℝ) else 0) *
              ((if (rec.2.1 i).actions h = a then (1 : ℝ) else 0) - softmax z a)) =
          (∑ i : Fin rec.1, pathBonus b (rec.2.1 i) *
            (if (rec.2.1 i).states h.castSucc = s then (1 : ℝ) else 0) *
            (if (rec.2.1 i).actions h = a then (1 : ℝ) else 0)) -
          (∑ i : Fin rec.1, pathBonus b (rec.2.1 i) *
            (if (rec.2.1 i).states h.castSucc = s then (1 : ℝ) else 0)) * softmax z a := by
        intro z
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hcancel (θ h s), hcancel (θhat h s)]
      ring
    rw [hdecomp]
    have htri := l2Norm_add_le (fun a => fAlpha α (θ h s) a - fAlpha α (θhat h s) a) yTerm
    have hcon := fAlpha_l2_contraction hA hα0 (by linarith) (θhat h s) (θ h s)
    have hyBound : l2Norm yTerm ≤ Real.sqrt 2 * (H : ℝ) * η := by
      have hsm : l2Norm yTerm = (η / (rec.1 : ℝ)) *
          l2Norm (fun a => ∑ i : Fin rec.1, rec.2.2 i * epLogGrad θ (rec.2.1 i) h s a) := by
        have h := l2Norm_smul (η / (rec.1 : ℝ))
          (fun a => ∑ i : Fin rec.1, rec.2.2 i * epLogGrad θ (rec.2.1 i) h s a)
        rw [abs_of_nonneg (div_nonneg hη (le_of_lt hBpos))] at h
        exact h
      rw [hsm]
      have hsum_le :
          l2Norm (fun a => ∑ i : Fin rec.1, rec.2.2 i * epLogGrad θ (rec.2.1 i) h s a) ≤
            (rec.1 : ℝ) * (Real.sqrt 2 * (H : ℝ)) := by
        calc
          l2Norm (fun a => ∑ i : Fin rec.1, rec.2.2 i * epLogGrad θ (rec.2.1 i) h s a)
              ≤ ∑ i : Fin rec.1, l2Norm (fun a => rec.2.2 i * epLogGrad θ (rec.2.1 i) h s a) :=
            l2Norm_sum_le Finset.univ _
          _ ≤ ∑ _i : Fin rec.1, Real.sqrt 2 * (H : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            rw [l2Norm_smul, abs_of_nonneg (hY i).1]
            have hgrad : l2Norm (fun a => epLogGrad θ (rec.2.1 i) h s a) ≤ Real.sqrt 2 := by
              unfold epLogGrad
              by_cases hs : (rec.2.1 i).states h.castSucc = s
              · simp only [hs, ↓reduceIte, one_mul]
                exact grad_l2_le_sqrt_two ((rec.2.1 i).actions h)
                  (softmax_nonneg (θ h s)) (softmax_sum_one hA (θ h s))
              · simp only [hs, ↓reduceIte, zero_mul, l2Norm_zero]
                exact Real.sqrt_nonneg 2
            calc
              rec.2.2 i * l2Norm (fun a => epLogGrad θ (rec.2.1 i) h s a)
                  ≤ (H : ℝ) * Real.sqrt 2 :=
                mul_le_mul (hY i).2 hgrad (l2Norm_nonneg _) (by positivity)
              _ = Real.sqrt 2 * (H : ℝ) := mul_comm _ _
          _ = (rec.1 : ℝ) * (Real.sqrt 2 * (H : ℝ)) := by simp
      calc
        (η / (rec.1 : ℝ)) *
            l2Norm (fun a => ∑ i : Fin rec.1, rec.2.2 i * epLogGrad θ (rec.2.1 i) h s a)
            ≤ (η / (rec.1 : ℝ)) * ((rec.1 : ℝ) * (Real.sqrt 2 * (H : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hη (le_of_lt hBpos))
        _ = Real.sqrt 2 * (H : ℝ) * η := by
          field_simp [ne_of_gt hBpos]
    linarith

theorem shadow_tracking_bound {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (start : Fin S) (ε : ℝ) (tr : FullTranscript S A H)
    (hY : allReturnsValid tr)
    (hcap : ∀ ph : PathHistory S A H, ∀ b η B,
      rule.decide S A H start ε ph = .run b η B →
      ∀ τ : Traj S A H, η * pathBonus b τ ≤ 1) :
    ∀ h s,
      l2Norm (fun a => currentLogits rule start ε tr h s a -
          currentShadowLogits rule start ε (stripReturns tr) h s a) ≤
        Real.sqrt 2 * (H : ℝ) * stepSizeSum rule start ε (stripReturns tr) := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro h s
    simp [stripReturns, currentLogits_nil, currentShadowLogits_nil, stepSizeSum_nil, l2Norm_zero]
  | append_singleton tr rec ih =>
    have hY_prev : allReturnsValid tr := fun r hr => hY r (List.mem_append_left [rec] hr)
    have hY_rec : ∀ i : Fin rec.1, 0 ≤ rec.2.2 i ∧ rec.2.2 i ≤ (H : ℝ) :=
      hY rec (List.mem_append_right tr (List.mem_singleton_self rec))
    have hstrip : stripReturns (tr ++ [rec]) = stripReturns tr ++ [stripBatch rec] := by
      simp [stripReturns]
    intro h s
    rw [currentLogits_append_singleton, hstrip, currentShadowLogits_append_singleton,
      stepSizeSum_append_singleton]
    cases hdec : rule.decide S A H start ε (stripReturns tr) with
    | stop =>
      simp only [add_zero]
      exact ih hY_prev h s
    | run b η B =>
      have hstep := shadow_tracking_step hA
        (currentLogits rule start ε tr)
        (currentShadowLogits rule start ε (stripReturns tr))
        b η rec
        (rule.bonus_nonneg S A H start ε (stripReturns tr) b η B hdec)
        (rule.step_nonneg S A H start ε (stripReturns tr) b η B hdec)
        (hcap (stripReturns tr) b η B hdec)
        hY_rec h s
      have hih := ih hY_prev h s
      linarith

end
end FrontierRL.ReinforceBonus594

namespace FrontierRL.ReinforceBonus594

open scoped BigOperators ENNReal NNReal
open MeasureTheory Finset

noncomputable section

-- Section 7: Lemma 3 (Full-Score REINFORCE Identity and Surgical Laser Expectations)

-- Helper: suffix sum invariant from stage h to horizon H
lemma sum_prefixProb_suffix_invariant {S A H : ℕ} (M : TabularMDP S A H)
    (ρ : Fin H → Fin S → Fin A → ℝ) {π : MarkovPolicy S A H} (hπ : IsValidPolicy π)
    (h : Fin H) (f : Fin S → Fin A → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ H) (hle : h.1 + 1 ≤ m),
      (∑ τ : PrefixTraj S A m, prefixProb M π m hm τ *
          f (τ.states ⟨h.1, by omega⟩) (τ.actions ⟨h.1, by omega⟩) *
          (∑ i : Fin m, if h.1 ≤ i.1 then
            ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩ (τ.states i.castSucc) (τ.actions i) else 0)) +
      (∑ τ : PrefixTraj S A m, prefixProb M π m hm τ *
          f (τ.states ⟨h.1, by omega⟩) (τ.actions ⟨h.1, by omega⟩) *
          Vval M ρ π m (τ.states (Fin.last m))) =
      ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * f s a * Qval M ρ π h s a := by
  intro m
  induction m with
  | zero =>
    intro _ hle
    omega
  | succ m ih =>
    intro hm hle
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · cases h with | mk hval hltH =>
      dsimp only at heq hle ⊢
      have hm_eq : hval = m := by omega
      subst hval
      let h : Fin H := ⟨m, hltH⟩
      change (∑ τ : PrefixTraj S A (m + 1), prefixProb M π (m + 1) hm τ *
          f (τ.states ⟨m, by omega⟩) (τ.actions ⟨m, by omega⟩) *
          (∑ i : Fin (m + 1), if m ≤ i.1 then
            ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩ (τ.states i.castSucc) (τ.actions i) else 0)) +
        (∑ τ : PrefixTraj S A (m + 1), prefixProb M π (m + 1) hm τ *
          f (τ.states ⟨m, by omega⟩) (τ.actions ⟨m, by omega⟩) *
          Vval M ρ π (m + 1) (τ.states (Fin.last (m + 1)))) =
        ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * f s a * Qval M ρ π h s a
      rw [← Equiv.sum_comp (prefixSnocEquiv S A m).symm,
        ← Equiv.sum_comp (prefixSnocEquiv S A m).symm,
        ← Finset.sum_add_distrib, Fintype.sum_prod_type]
      have hinner : ∀ prev : PrefixTraj S A m,
          ∑ p : Fin A × Fin S,
            (prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, p)) *
              f (((prefixSnocEquiv S A m).symm (prev, p)).states ⟨m, by omega⟩)
                (((prefixSnocEquiv S A m).symm (prev, p)).actions ⟨m, by omega⟩) *
              (∑ i : Fin (m + 1), if m ≤ i.1 then
                ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                  (((prefixSnocEquiv S A m).symm (prev, p)).states i.castSucc)
                  (((prefixSnocEquiv S A m).symm (prev, p)).actions i) else 0) +
            prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, p)) *
              f (((prefixSnocEquiv S A m).symm (prev, p)).states ⟨m, by omega⟩)
                (((prefixSnocEquiv S A m).symm (prev, p)).actions ⟨m, by omega⟩) *
              Vval M ρ π (m + 1) (((prefixSnocEquiv S A m).symm (prev, p)).states (Fin.last (m + 1)))) =
          prefixProb M π m (Nat.le_of_lt hm) prev *
            ∑ a : Fin A, π h (prev.states (Fin.last m)) a *
              f (prev.states (Fin.last m)) a * Qval M ρ π h (prev.states (Fin.last m)) a := by
        intro prev
        rw [Fintype.sum_prod_type]
        have ha_step : ∀ a : Fin A,
            ∑ s' : Fin S,
              (prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) *
                f (((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨m, by omega⟩)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨m, by omega⟩) *
                (∑ i : Fin (m + 1), if m ≤ i.1 then
                  ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).states i.castSucc)
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).actions i) else 0) +
              prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) *
                f (((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨m, by omega⟩)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨m, by omega⟩) *
                Vval M ρ π (m + 1) (((prefixSnocEquiv S A m).symm (prev, a, s')).states (Fin.last (m + 1)))) =
            prefixProb M π m (Nat.le_of_lt hm) prev *
              (π h (prev.states (Fin.last m)) a * f (prev.states (Fin.last m)) a *
                Qval M ρ π h (prev.states (Fin.last m)) a) := by
          intro a
          have hfin : (⟨m, hm⟩ : Fin H) = h := Fin.ext rfl
          have hsum_last : ∀ s' : Fin S,
              (∑ i : Fin (m + 1), if m ≤ i.1 then
                ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).states i.castSucc)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions i) else 0) =
              ρ h (prev.states (Fin.last m)) a := by
            intro s'
            rw [Fin.sum_univ_castSucc]
            have hzero : ∑ i : Fin m, (if m ≤ (i.castSucc : Fin (m + 1)).1 then
                ρ ⟨(i.castSucc : Fin (m + 1)).1, lt_of_lt_of_le i.castSucc.2 hm⟩
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).states i.castSucc.castSucc)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions i.castSucc) else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              have hlt' : ¬ m ≤ i.1 := Nat.not_le.mpr i.2
              simp [hlt']
            rw [hzero, zero_add]
            simp [prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last, hfin]
          have hterm : ∀ s' : Fin S,
              prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) *
                f (((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨m, by omega⟩)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨m, by omega⟩) *
                (∑ i : Fin (m + 1), if m ≤ i.1 then
                  ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).states i.castSucc)
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).actions i) else 0) +
              prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) *
                f (((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨m, by omega⟩)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨m, by omega⟩) *
                Vval M ρ π (m + 1) (((prefixSnocEquiv S A m).symm (prev, a, s')).states (Fin.last (m + 1))) =
              prefixProb M π m (Nat.le_of_lt hm) prev *
                (π h (prev.states (Fin.last m)) a * f (prev.states (Fin.last m)) a) *
                (M.trans (prev.states (Fin.last m)) a s' * ρ h (prev.states (Fin.last m)) a +
                  M.trans (prev.states (Fin.last m)) a s' * Vval M ρ π (m + 1) s') := by
            intro s'
            rw [hsum_last s']
            have hst : ((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨m, by omega⟩ =
                prev.states (Fin.last m) := by
              change Fin.snoc (α := fun _ => Fin S) prev.states s' (Fin.castSucc (Fin.last m)) =
                prev.states (Fin.last m)
              rw [Fin.snoc_castSucc]
            have hac : ((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨m, by omega⟩ = a := by
              change Fin.snoc (α := fun _ => Fin A) prev.actions a (Fin.last m) = a
              rw [Fin.snoc_last]
            rw [hst, hac]
            simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk, prefixProb, Fin.snoc_castSucc,
              Fin.snoc_last, hfin]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            M.trans_sum, one_mul]
          unfold Qval
          ring
        simp_rw [ha_step, ← Finset.mul_sum]
      simp_rw [hinner]
      have hpart : ∀ prev : PrefixTraj S A m,
          prefixProb M π m (Nat.le_of_lt hm) prev *
            ∑ a : Fin A, π h (prev.states (Fin.last m)) a * f (prev.states (Fin.last m)) a *
              Qval M ρ π h (prev.states (Fin.last m)) a =
          ∑ s : Fin S,
            (if prev.states (Fin.last m) = s then prefixProb M π m (Nat.le_of_lt hm) prev else 0) *
            ∑ a : Fin A, π h s a * f s a * Qval M ρ π h s a := by
        intro prev
        simp
      simp_rw [hpart]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul, stateOcc_eq_prefix M hπ h s]
    · have hm_ge : h.1 + 1 ≤ m := Nat.lt_succ_iff.mp hlt
      rw [← Equiv.sum_comp (prefixSnocEquiv S A m).symm,
        ← Equiv.sum_comp (prefixSnocEquiv S A m).symm,
        ← Finset.sum_add_distrib, Fintype.sum_prod_type]
      have hcollapse : ∀ prev : PrefixTraj S A m,
          ∑ p : Fin A × Fin S,
            (prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, p)) *
              f (((prefixSnocEquiv S A m).symm (prev, p)).states ⟨h.1, by omega⟩)
                (((prefixSnocEquiv S A m).symm (prev, p)).actions ⟨h.1, by omega⟩) *
              (∑ i : Fin (m + 1), if h.1 ≤ i.1 then
                ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                  (((prefixSnocEquiv S A m).symm (prev, p)).states i.castSucc)
                  (((prefixSnocEquiv S A m).symm (prev, p)).actions i) else 0) +
            prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, p)) *
              f (((prefixSnocEquiv S A m).symm (prev, p)).states ⟨h.1, by omega⟩)
                (((prefixSnocEquiv S A m).symm (prev, p)).actions ⟨h.1, by omega⟩) *
              Vval M ρ π (m + 1) (((prefixSnocEquiv S A m).symm (prev, p)).states (Fin.last (m + 1)))) =
          prefixProb M π m (Nat.le_of_succ_le hm) prev *
            f (prev.states ⟨h.1, by omega⟩) (prev.actions ⟨h.1, by omega⟩) *
            (∑ i : Fin m, if h.1 ≤ i.1 then
              ρ ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩
                (prev.states i.castSucc) (prev.actions i) else 0) +
          prefixProb M π m (Nat.le_of_succ_le hm) prev *
            f (prev.states ⟨h.1, by omega⟩) (prev.actions ⟨h.1, by omega⟩) *
            Vval M ρ π m (prev.states (Fin.last m)) := by
        intro prev
        rw [Fintype.sum_prod_type]
        let Sprev : ℝ := ∑ i : Fin m, if h.1 ≤ i.1 then
          ρ ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩
            (prev.states i.castSucc) (prev.actions i) else 0
        have ha_step : ∀ a : Fin A,
            ∑ s' : Fin S,
              (prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) *
                f (((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨h.1, by omega⟩)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨h.1, by omega⟩) *
                (∑ i : Fin (m + 1), if h.1 ≤ i.1 then
                  ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).states i.castSucc)
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).actions i) else 0) +
              prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) *
                f (((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨h.1, by omega⟩)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨h.1, by omega⟩) *
                Vval M ρ π (m + 1) (((prefixSnocEquiv S A m).symm (prev, a, s')).states (Fin.last (m + 1)))) =
            prefixProb M π m (Nat.le_of_succ_le hm) prev *
              f (prev.states ⟨h.1, by omega⟩) (prev.actions ⟨h.1, by omega⟩) *
              (π ⟨m, hm⟩ (prev.states (Fin.last m)) a * Sprev +
                π ⟨m, hm⟩ (prev.states (Fin.last m)) a *
                  Qval M ρ π ⟨m, hm⟩ (prev.states (Fin.last m)) a) := by
          intro a
          have hterm : ∀ s' : Fin S,
              prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) *
                f (((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨h.1, by omega⟩)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨h.1, by omega⟩) *
                (∑ i : Fin (m + 1), if h.1 ≤ i.1 then
                  ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).states i.castSucc)
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).actions i) else 0) +
              prefixProb M π (m + 1) hm ((prefixSnocEquiv S A m).symm (prev, a, s')) *
                f (((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨h.1, by omega⟩)
                  (((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨h.1, by omega⟩) *
                Vval M ρ π (m + 1) (((prefixSnocEquiv S A m).symm (prev, a, s')).states (Fin.last (m + 1))) =
              prefixProb M π m (Nat.le_of_succ_le hm) prev *
                f (prev.states ⟨h.1, by omega⟩) (prev.actions ⟨h.1, by omega⟩) *
                π ⟨m, hm⟩ (prev.states (Fin.last m)) a *
                (M.trans (prev.states (Fin.last m)) a s' * (Sprev + ρ ⟨m, hm⟩ (prev.states (Fin.last m)) a) +
                  M.trans (prev.states (Fin.last m)) a s' * Vval M ρ π (m + 1) s') := by
            intro s'
            have hst : ((prefixSnocEquiv S A m).symm (prev, a, s')).states ⟨h.1, by omega⟩ =
                prev.states ⟨h.1, by omega⟩ := by
              change Fin.snoc (α := fun _ => Fin S) prev.states s' (Fin.castSucc ⟨h.1, by omega⟩) =
                prev.states ⟨h.1, by omega⟩
              rw [Fin.snoc_castSucc]
            have hac : ((prefixSnocEquiv S A m).symm (prev, a, s')).actions ⟨h.1, by omega⟩ =
                prev.actions ⟨h.1, by omega⟩ := by
              change Fin.snoc (α := fun _ => Fin A) prev.actions a (Fin.castSucc ⟨h.1, by omega⟩) =
                prev.actions ⟨h.1, by omega⟩
              rw [Fin.snoc_castSucc]
            have hsum_split :
                (∑ i : Fin (m + 1), if h.1 ≤ i.1 then
                  ρ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).states i.castSucc)
                    (((prefixSnocEquiv S A m).symm (prev, a, s')).actions i) else 0) =
                Sprev + ρ ⟨m, hm⟩ (prev.states (Fin.last m)) a := by
              rw [Fin.sum_univ_castSucc]
              have hle_m : h.1 ≤ (Fin.last m).1 := by simp; omega
              simp only [hle_m, ↓reduceIte]
              congr 1
              · apply Finset.sum_congr rfl
                intro i _
                simp only [Fin.coe_castSucc, prefixSnocEquiv, Equiv.coe_fn_symm_mk]
                have hst_i : Fin.snoc (α := fun _ => Fin S) prev.states s' i.castSucc.castSucc =
                    prev.states i.castSucc :=
                  Fin.snoc_castSucc (α := fun _ => Fin S) s' prev.states i.castSucc
                have hac_i : Fin.snoc (α := fun _ => Fin A) prev.actions a i.castSucc =
                    prev.actions i :=
                  Fin.snoc_castSucc (α := fun _ => Fin A) a prev.actions i
                rw [hst_i, hac_i]
              · simp [prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
            rw [hst, hac, hsum_split]
            simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk, prefixProb, Fin.snoc_castSucc,
              Fin.snoc_last]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            M.trans_sum, one_mul]
          unfold Qval
          ring
        simp_rw [ha_step, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          hπ.2, one_mul, ← Vval_eq_sum_Qval M ρ π ⟨m, hm⟩ (prev.states (Fin.last m))]
        dsimp only [Sprev]
        ring
      simp_rw [hcollapse, Finset.sum_add_distrib]
      exact ih (Nat.le_of_succ_le hm) hm_ge

lemma sum_trajProb_suffix {S A H : ℕ} (M : TabularMDP S A H)
    (ρ : Fin H → Fin S → Fin A → ℝ) {π : MarkovPolicy S A H} (hπ : IsValidPolicy π)
    (h : Fin H) (f : Fin S → Fin A → ℝ) :
    ∑ τ : Traj S A H, trajProb M π τ * f (τ.states h.castSucc) (τ.actions h) *
        (∑ h' : Fin H, if h.1 ≤ h'.1 then ρ h' (τ.states h'.castSucc) (τ.actions h') else 0) =
      ∑ s : Fin S, stateOcc M π h s * ∑ a : Fin A, π h s a * f s a * Qval M ρ π h s a := by
  have hinv := sum_prefixProb_suffix_invariant M ρ hπ h f H le_rfl h.2
  have hV0 : ∑ τ : PrefixTraj S A H, prefixProb M π H le_rfl τ *
      f (τ.states ⟨h.1, by omega⟩) (τ.actions ⟨h.1, by omega⟩) *
      Vval M ρ π H (τ.states (Fin.last H)) = 0 := by
    simp [Vval_H]
  rw [hV0, add_zero] at hinv
  rw [← hinv, ← Equiv.sum_comp (trajEquivPrefix S A H).symm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [trajProb_eq_prefixProb]
  rfl

-- Earlier stages h' < h contribute zero when weighted by epLogGrad at stage h
lemma sum_trajProb_prefix_epLogGrad_zero {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (θ : Logits S A H) (h h' : Fin H) (hlt : h'.1 < h.1) (s : Fin S) (a : Fin A)
    (ρ : Fin H → Fin S → Fin A → ℝ) :
    ∑ τ : Traj S A H, trajProb M (softmaxPolicy θ) τ *
        (ρ h' (τ.states h'.castSucc) (τ.actions h') * epLogGrad θ τ h s a) = 0 := by
  let g : PrefixTraj S A (h.1 + 1) → ℝ := fun τ₀ =>
    ρ h' (τ₀.states ⟨h'.1, by omega⟩) (τ₀.actions ⟨h'.1, by omega⟩) *
      ((if τ₀.states (Fin.castSucc (Fin.last h.1)) = s then (1 : ℝ) else 0) *
        ((if τ₀.actions (Fin.last h.1) = a then (1 : ℝ) else 0) - softmax (θ h s) a))
  have h1 :
      ∑ τ : Traj S A H, trajProb M (softmaxPolicy θ) τ *
          (ρ h' (τ.states h'.castSucc) (τ.actions h') * epLogGrad θ τ h s a) =
      ∑ τ : Traj S A H, trajProb M (softmaxPolicy θ) τ * g (trajPrefix (h.1 + 1) h.2 τ) := by
    apply Finset.sum_congr rfl
    intro τ _
    rfl
  rw [h1, sum_trajProb_marginal M (softmaxPolicy_valid hA θ) (h.1 + 1) h.2 g]
  rw [← Equiv.sum_comp (prefixSnocEquiv S A h.1).symm, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro prev _
  rw [Fintype.sum_prod_type]
  have ha_step : ∀ a' : Fin A,
      ∑ s' : Fin S,
        prefixProb M (softmaxPolicy θ) (h.1 + 1) h.2 ((prefixSnocEquiv S A h.1).symm (prev, a', s')) *
          g ((prefixSnocEquiv S A h.1).symm (prev, a', s')) =
      (prefixProb M (softmaxPolicy θ) h.1 (Nat.le_of_lt h.2) prev *
        ρ h' (prev.states ⟨h'.1, by omega⟩) (prev.actions ⟨h'.1, by omega⟩) *
        (if prev.states (Fin.last h.1) = s then (1 : ℝ) else 0)) *
        (softmax (θ h (prev.states (Fin.last h.1))) a' *
          ((if a' = a then (1 : ℝ) else 0) - softmax (θ h s) a)) := by
    intro a'
    have hterm : ∀ s' : Fin S,
        prefixProb M (softmaxPolicy θ) (h.1 + 1) h.2 ((prefixSnocEquiv S A h.1).symm (prev, a', s')) *
          g ((prefixSnocEquiv S A h.1).symm (prev, a', s')) =
        ((prefixProb M (softmaxPolicy θ) h.1 (Nat.le_of_lt h.2) prev *
          ρ h' (prev.states ⟨h'.1, by omega⟩) (prev.actions ⟨h'.1, by omega⟩) *
          (if prev.states (Fin.last h.1) = s then (1 : ℝ) else 0)) *
          (softmax (θ h (prev.states (Fin.last h.1))) a' *
            ((if a' = a then (1 : ℝ) else 0) - softmax (θ h s) a))) *
          M.trans (prev.states (Fin.last h.1)) a' s' := by
      intro s'
      have hst : ((prefixSnocEquiv S A h.1).symm (prev, a', s')).states ⟨h'.1, by omega⟩ =
          prev.states ⟨h'.1, by omega⟩ := by
        change Fin.snoc (α := fun _ => Fin S) prev.states s' (Fin.castSucc ⟨h'.1, by omega⟩) =
          prev.states ⟨h'.1, by omega⟩
        rw [Fin.snoc_castSucc]
      have hac : ((prefixSnocEquiv S A h.1).symm (prev, a', s')).actions ⟨h'.1, by omega⟩ =
          prev.actions ⟨h'.1, by omega⟩ := by
        change Fin.snoc (α := fun _ => Fin A) prev.actions a' (Fin.castSucc ⟨h'.1, by omega⟩) =
          prev.actions ⟨h'.1, by omega⟩
        rw [Fin.snoc_castSucc]
      dsimp only [g]
      rw [hst, hac]
      simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk, prefixProb, softmaxPolicy,
        Fin.snoc_castSucc, Fin.snoc_last]
      ring
    simp_rw [hterm, ← Finset.mul_sum, M.trans_sum, mul_one]
  simp_rw [ha_step, ← Finset.mul_sum]
  by_cases hs : prev.states (Fin.last h.1) = s
  · rw [hs]
    have hsum0 : ∑ a' : Fin A, softmax (θ h s) a' * ((if a' = a then (1 : ℝ) else 0) - softmax (θ h s) a) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, softmax_sum_one hA]
      simp
    rw [hsum0, mul_zero]
  · simp [hs]

-- Lemma 3(1): Exact Full-Score REINFORCE Identity
theorem reinforce_expectation_identity {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (θ : Logits S A H) (b : BonusTable S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    let π := softmaxPolicy θ
    let ρ : Fin H → Fin S → Fin A → ℝ := fun h' s' a' => M.meanReward s' a' + b h' s' a'
    ∫ ep, (ep.2 + pathBonus b ep.1) * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π) =
      stateOcc M π h s * π h s a * (Qval M ρ π h s a - Vval M ρ π h.1 s) := by
  intro π ρ
  have hint : ∀ τ : Traj S A H,
      Integrable (fun y : ℝ => (y + pathBonus b τ) * epLogGrad θ τ h s a) (epReturnLaw M τ) := by
    intro τ
    have hid : Integrable (fun y : ℝ => y) (epReturnLaw M τ) := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable (H : ℝ) ?_
      filter_upwards [ae_epReturnLaw_mem_Icc M τ] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact hy.2
    exact (hid.add (integrable_const (pathBonus b τ))).mul_const _
  rw [integral_episodeMeasure M (softmaxPolicy_valid hA θ) hint]
  have hinner : ∀ τ : Traj S A H,
      ∫ y : ℝ, (y + pathBonus b τ) * epLogGrad θ τ h s a ∂(epReturnLaw M τ) =
      (∑ h' : Fin H, ρ h' (τ.states h'.castSucc) (τ.actions h')) * epLogGrad θ τ h s a := by
    intro τ
    rw [integral_mul_const]
    congr 1
    have hid : Integrable (fun y : ℝ => y) (epReturnLaw M τ) := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable (H : ℝ) ?_
      filter_upwards [ae_epReturnLaw_mem_Icc M τ] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact hy.2
    rw [integral_add hid (integrable_const _), integral_epReturnLaw_id M τ, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    unfold pathBonus
    rw [← Finset.sum_add_distrib]
  simp_rw [hinner]
  have hsplit : ∀ τ : Traj S A H,
      trajProb M π τ * ((∑ h' : Fin H, ρ h' (τ.states h'.castSucc) (τ.actions h')) *
        epLogGrad θ τ h s a) =
      (∑ h' : Fin H, if h'.1 < h.1 then
        trajProb M π τ * (ρ h' (τ.states h'.castSucc) (τ.actions h') * epLogGrad θ τ h s a) else 0) +
      trajProb M π τ * epLogGrad θ τ h s a *
        (∑ h' : Fin H, if h.1 ≤ h'.1 then ρ h' (τ.states h'.castSucc) (τ.actions h') else 0) := by
    intro τ
    have hsum_split : (∑ h' : Fin H, ρ h' (τ.states h'.castSucc) (τ.actions h')) =
        (∑ h' : Fin H, if h'.1 < h.1 then ρ h' (τ.states h'.castSucc) (τ.actions h') else 0) +
        (∑ h' : Fin H, if h.1 ≤ h'.1 then ρ h' (τ.states h'.castSucc) (τ.actions h') else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h' _
      by_cases hlt : h'.1 < h.1
      · have hnot : ¬ h.1 ≤ h'.1 := by omega
        simp [hlt, hnot]
      · have hge : h.1 ≤ h'.1 := by omega
        simp [hlt, hge]
    rw [hsum_split, add_mul, mul_add]
    congr 1
    · rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h' _
      split_ifs <;> ring
    · ring
  dsimp only [π] at hsplit
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hpref0 : ∑ τ : Traj S A H, ∑ h' : Fin H, (if h'.1 < h.1 then
      trajProb M (softmaxPolicy θ) τ * (ρ h' (τ.states h'.castSucc) (τ.actions h') * epLogGrad θ τ h s a) else 0) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro h' _
    by_cases hlt : h'.1 < h.1
    · simp only [hlt, ↓reduceIte]
      exact sum_trajProb_prefix_epLogGrad_zero hA M θ h h' hlt s a ρ
    · simp only [hlt, ↓reduceIte, Finset.sum_const_zero]
  rw [hpref0, zero_add]
  let f : Fin S → Fin A → ℝ := fun s' a' =>
    (if s' = s then (1 : ℝ) else 0) * ((if a' = a then (1 : ℝ) else 0) - softmax (θ h s) a)
  have hf_eq : ∀ τ : Traj S A H, epLogGrad θ τ h s a = f (τ.states h.castSucc) (τ.actions h) :=
    fun _ => rfl
  simp_rw [hf_eq]
  rw [sum_trajProb_suffix M ρ (softmaxPolicy_valid hA θ) h f]
  have hs_only : ∑ s' : Fin S, stateOcc M π h s' * ∑ a' : Fin A, π h s' a' * f s' a' * Qval M ρ π h s' a' =
      stateOcc M π h s * ∑ a' : Fin A, π h s a' * ((if a' = a then (1 : ℝ) else 0) - π h s a) * Qval M ρ π h s a' := by
    have hterm : ∀ s' : Fin S,
        stateOcc M π h s' * ∑ a' : Fin A, π h s' a' * f s' a' * Qval M ρ π h s' a' =
        if s' = s then
          stateOcc M π h s * ∑ a' : Fin A, π h s a' * ((if a' = a then (1 : ℝ) else 0) - π h s a) * Qval M ρ π h s a'
        else 0 := by
      intro s'
      by_cases hs' : s' = s
      · subst hs'
        simp [f, π, softmaxPolicy]
      · simp [f, hs']
    simp_rw [hterm]
    simp
  rw [hs_only]
  have ha_eval : ∑ a' : Fin A, π h s a' * ((if a' = a then (1 : ℝ) else 0) - π h s a) * Qval M ρ π h s a' =
      π h s a * (Qval M ρ π h s a - Vval M ρ π h.1 s) := by
    have hexp : ∀ a' : Fin A,
        π h s a' * ((if a' = a then (1 : ℝ) else 0) - π h s a) * Qval M ρ π h s a' =
        (if a' = a then π h s a * Qval M ρ π h s a else 0) -
          π h s a * (π h s a' * Qval M ρ π h s a') := by
      intro a'
      by_cases ha' : a' = a
      · subst ha'; simp; ring
      · simp [ha']; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Vval_eq_sum_Qval]
    simp
    ring
  rw [ha_eval]
  ring

-- Bonus-only version of Lemma 3(1) (no episode return Y)
lemma bonus_expectation_identity {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (θ : Logits S A H) (b : BonusTable S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    let π := softmaxPolicy θ
    ∫ ep, pathBonus b ep.1 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π) =
      stateOcc M π h s * π h s a * (Qval M b π h s a - Vval M b π h.1 s) := by
  intro π
  have h1 := reinforce_expectation_identity hA M θ b h s a
  have h0 := reinforce_expectation_identity hA M θ (fun _ _ _ => 0) h s a
  have hint_y : ∀ τ : Traj S A H,
      Integrable (fun y : ℝ => y * epLogGrad θ τ h s a) (epReturnLaw M τ) := by
    intro τ
    have hid : Integrable (fun y : ℝ => y) (epReturnLaw M τ) := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable (H : ℝ) ?_
      filter_upwards [ae_epReturnLaw_mem_Icc M τ] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
    exact hid.mul_const _
  have hint_b : ∀ τ : Traj S A H,
      Integrable (fun _ : ℝ => pathBonus b τ * epLogGrad θ τ h s a) (epReturnLaw M τ) :=
    fun τ => integrable_const _
  have hint_ep_y : Integrable (fun ep : Traj S A H × ℝ => ep.2 * epLogGrad θ ep.1 h s a)
      (episodeMeasure M π) := by
    unfold episodeMeasure
    refine integrable_finset_sum_measure.mpr (fun τ _ => Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    exact ((measurableEmbedding_prodMk_left τ).integrable_map_iff).mpr (hint_y τ)
  have hint_ep_b : Integrable (fun ep : Traj S A H × ℝ => pathBonus b ep.1 * epLogGrad θ ep.1 h s a)
      (episodeMeasure M π) := by
    unfold episodeMeasure
    refine integrable_finset_sum_measure.mpr (fun τ _ => Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    exact ((measurableEmbedding_prodMk_left τ).integrable_map_iff).mpr (hint_b τ)
  have hadd : ∫ ep, (ep.2 + pathBonus b ep.1) * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π) =
      (∫ ep, ep.2 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π)) +
      (∫ ep, pathBonus b ep.1 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π)) := by
    have hfn : (fun ep : Traj S A H × ℝ => (ep.2 + pathBonus b ep.1) * epLogGrad θ ep.1 h s a) =
        fun ep => ep.2 * epLogGrad θ ep.1 h s a + pathBonus b ep.1 * epLogGrad θ ep.1 h s a := by
      funext ep; ring
    rw [hfn, integral_add hint_ep_y hint_ep_b]
  have h0' : ∫ ep, ep.2 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π) =
      stateOcc M π h s * π h s a *
        (Qval M (fun _ s' a' => M.meanReward s' a') π h s a -
          Vval M (fun _ s' a' => M.meanReward s' a') π h.1 s) := by
    simpa [pathBonus] using h0
  have hV_add : ∀ (k : ℕ) (hk : k ≤ H) (s' : Fin S),
      Vval M (fun h' s'' a'' => M.meanReward s'' a'' + b h' s'' a'') π k s' =
        Vval M (fun _ s'' a'' => M.meanReward s'' a'') π k s' + Vval M b π k s' := by
    suffices hrem : ∀ (rem : ℕ), rem ≤ H → ∀ s' : Fin S,
        Vval M (fun h' s'' a'' => M.meanReward s'' a'' + b h' s'' a'') π (H - rem) s' =
          Vval M (fun _ s'' a'' => M.meanReward s'' a'') π (H - rem) s' + Vval M b π (H - rem) s' by
      intro k hk s'
      have := hrem (H - k) (by omega) s'
      rwa [show H - (H - k) = k by omega] at this
    intro rem
    induction rem with
    | zero => intro _ s'; simp [Vval_H]
    | succ rem ih =>
      intro hle s'
      let h' : Fin H := ⟨H - (rem + 1), by omega⟩
      have hstep : h'.1 + 1 = H - rem := by dsimp [h']; omega
      rw [show H - (rem + 1) = h'.1 from rfl, Vval_eq_sum_Qval, Vval_eq_sum_Qval, Vval_eq_sum_Qval]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a' _
      unfold Qval
      rw [hstep]
      simp_rw [ih (by omega), mul_add, Finset.sum_add_distrib]
      ring
  have hQ_add : Qval M (fun h' s'' a'' => M.meanReward s'' a'' + b h' s'' a'') π h s a =
      Qval M (fun _ s'' a'' => M.meanReward s'' a'') π h s a + Qval M b π h s a := by
    unfold Qval
    simp_rw [hV_add (h.1 + 1) h.2, mul_add, Finset.sum_add_distrib]
    ring
  have hV_h := hV_add h.1 (Nat.le_of_lt h.2) s
  dsimp only at h1
  dsimp only [π] at hadd h0' hQ_add hV_h ⊢
  rw [hadd, h0', hQ_add, hV_h] at h1
  linarith

-- Lemma 3(2): Stage-Isolated Surgical Laser Construction (Eq. 4)
def laserBeta {A : ℕ} (hA : 1 ≤ A) (θtarget θhat : Fin A → ℝ) : ℝ :=
  let u := fun a => θtarget a - θhat a
  let uinf := linfNorm hA u
  if uinf = 0 then 0
  else min ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) (softmax θhat)) / (2 * uinf))
    (1 / 2)

def laserVec {A : ℕ} (hA : 1 ≤ A) (θtarget θhat : Fin A → ℝ) (a : Fin A) : ℝ :=
  laserBeta hA θtarget θhat * (θtarget a - θhat a)

def surgicalLaserBonus {S A H : ℕ} (hA : 1 ≤ A) (hStar : Fin H) (active : Fin S → Bool)
    (target : Fin S → Fin A → ℝ) (θhat : Logits S A H) : BonusTable S A H :=
  fun h s a =>
    if h = hStar then
      if active s = true then
        1 / 2 + laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a
      else 1 / 2
    else 0

lemma laserBeta_bounds {A : ℕ} (hA : 1 ≤ A) (θtarget θhat : Fin A → ℝ) :
    0 ≤ laserBeta hA θtarget θhat ∧ laserBeta hA θtarget θhat ≤ 1 / 2 := by
  unfold laserBeta
  dsimp only
  split_ifs with h0
  · constructor <;> norm_num
  · have hu_nn : 0 ≤ linfNorm hA (fun a => θtarget a - θhat a) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (f := fun a => |θtarget a - θhat a|) (Finset.mem_univ ⟨0, hA⟩))
    have hu_pos : 0 < linfNorm hA (fun a => θtarget a - θhat a) :=
      lt_of_le_of_ne hu_nn (Ne.symm h0)
    have hp_nn : 0 ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) (softmax θhat) :=
      Finset.le_inf' _ _ (fun a _ => softmax_nonneg θhat a)
    constructor
    · exact le_min (div_nonneg hp_nn (by positivity)) (by norm_num)
    · exact min_le_right _ _

lemma laserVec_inOnePerp {A : ℕ} (hA : 1 ≤ A) {θtarget θhat : Fin A → ℝ}
    (ht : InOnePerp θtarget) (hh : InOnePerp θhat) :
    InOnePerp (laserVec hA θtarget θhat) := by
  unfold InOnePerp laserVec
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ht, hh, sub_self, mul_zero]

lemma abs_laserVec_div_softmax_le_half {A : ℕ} (hA : 1 ≤ A) (θtarget θhat : Fin A → ℝ) (a : Fin A) :
    |laserVec hA θtarget θhat a / softmax (θhat) a| ≤ 1 / 2 := by
  unfold laserVec laserBeta
  dsimp only
  have hp_pos : 0 < softmax θhat a := softmax_pos hA θhat a
  split_ifs with h0
  · simp
  · have hu_nn : 0 ≤ linfNorm hA (fun a' => θtarget a' - θhat a') :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun a' => |θtarget a' - θhat a'|) (Finset.mem_univ ⟨0, hA⟩))
    have hu_pos : 0 < linfNorm hA (fun a' => θtarget a' - θhat a') :=
      lt_of_le_of_ne hu_nn (Ne.symm h0)
    have hbeta_nn : 0 ≤ min ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
        (softmax θhat)) / (2 * linfNorm hA (fun a' => θtarget a' - θhat a'))) (1 / 2) :=
      le_min (div_nonneg (Finset.le_inf' _ _ (fun a' _ => softmax_nonneg θhat a')) (by positivity))
        (by norm_num)
    rw [abs_div, abs_mul, abs_of_nonneg hbeta_nn, abs_of_pos hp_pos]
    have hinf_le : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩) (softmax θhat) ≤
        softmax θhat a := Finset.inf'_le _ (Finset.mem_univ a)
    have hu_le : |θtarget a - θhat a| ≤ linfNorm hA (fun a' => θtarget a' - θhat a') :=
      Finset.le_sup' (f := fun a' => |θtarget a' - θhat a'|) (Finset.mem_univ a)
    have hmin_le : min ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
        (softmax θhat)) / (2 * linfNorm hA (fun a' => θtarget a' - θhat a'))) (1 / 2) ≤
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
        (softmax θhat)) / (2 * linfNorm hA (fun a' => θtarget a' - θhat a')) := min_le_left _ _
    have hinf_nn : 0 ≤ (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
        (softmax θhat)) / (2 * linfNorm hA (fun a' => θtarget a' - θhat a')) :=
      div_nonneg (Finset.le_inf' _ _ (fun a' _ => softmax_nonneg θhat a')) (by positivity)
    calc
      min _ (1 / 2) * |θtarget a - θhat a| / softmax θhat a
          ≤ ((Finset.univ.inf' _ (softmax θhat)) / (2 * linfNorm hA (fun a' => θtarget a' - θhat a'))) *
              linfNorm hA (fun a' => θtarget a' - θhat a') / softmax θhat a := by
            gcongr
      _ = (Finset.univ.inf' _ (softmax θhat)) / (2 * softmax θhat a) := by
            field_simp [ne_of_gt hu_pos, ne_of_gt hp_pos]
      _ ≤ softmax θhat a / (2 * softmax θhat a) := by gcongr
      _ = 1 / 2 := by field_simp [ne_of_gt hp_pos]

-- Lemma 3(2a): Deterministic boundedness of surgical laser bonus
theorem surgicalLaserBonus_mem_Icc {S A H : ℕ} (hA : 1 ≤ A) (hStar : Fin H)
    (active : Fin S → Bool) (target : Fin S → Fin A → ℝ) (θhat : Logits S A H) :
    (∀ h s a, 0 ≤ surgicalLaserBonus hA hStar active target θhat h s a ∧
      surgicalLaserBonus hA hStar active target θhat h s a ≤ 1) ∧
    (∀ τ : Traj S A H,
      pathBonus (surgicalLaserBonus hA hStar active target θhat) τ =
        surgicalLaserBonus hA hStar active target θhat hStar (τ.states hStar.castSucc) (τ.actions hStar)) := by
  constructor
  · intro h s a
    unfold surgicalLaserBonus
    split_ifs
    · have hhalf := abs_le.mp (abs_laserVec_div_softmax_le_half hA (target s) (θhat hStar s) a)
      constructor <;> linarith
    · constructor <;> norm_num
    · constructor <;> norm_num
  · intro τ
    unfold pathBonus
    have hterm : ∀ h : Fin H,
        surgicalLaserBonus hA hStar active target θhat h (τ.states h.castSucc) (τ.actions h) =
        if h = hStar then
          surgicalLaserBonus hA hStar active target θhat hStar (τ.states hStar.castSucc) (τ.actions hStar)
        else 0 := by
      intro h
      by_cases hh : h = hStar
      · subst hh; simp
      · rw [if_neg hh]; unfold surgicalLaserBonus; exact if_neg hh
    rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_ite_eq' Finset.univ hStar]
    simp only [Finset.mem_univ, ↓reduceIte]

-- Helper: Vval of surgicalLaserBonus at stages > hStar is 0, at stage hStar is in [1/2 - eps/2, 1/2 + eps/2], and at stages < hStar is also in [1/2 - eps/2, 1/2 + eps/2]
lemma surgicalLaser_Vval_gt {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (hStar : Fin H) (active : Fin S → Bool) (target : Fin S → Fin A → ℝ)
    (θhat : Logits S A H) (π : MarkovPolicy S A H) :
    ∀ (k : ℕ), hStar.1 < k → ∀ (s : Fin S),
      Vval M (surgicalLaserBonus hA hStar active target θhat) π k s = 0 := by
  suffices hrem : ∀ (rem : ℕ), rem ≤ H → hStar.1 < H - rem → ∀ s : Fin S,
      Vval M (surgicalLaserBonus hA hStar active target θhat) π (H - rem) s = 0 by
    intro k hk s
    by_cases hle : k ≤ H
    · have h1 := hrem (H - k) (by omega) (by omega) s
      rwa [show H - (H - k) = k by omega] at h1
    · simp [Vval, hle]
  intro rem
  induction rem with
  | zero => intro _ _ s; simp [Vval_H]
  | succ rem ih =>
    intro hle hgt s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hne : h ≠ hStar := fun hc => by
      have : h.1 = hStar.1 := congrArg Fin.val hc
      dsimp [h] at this; omega
    rw [show H - (rem + 1) = h.1 from rfl, Vval_eq_sum_Qval]
    apply Finset.sum_eq_zero
    intro a _
    unfold Qval
    have hb0 : surgicalLaserBonus hA hStar active target θhat h s a = 0 := by
      simp [surgicalLaserBonus, hne]
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [hb0, zero_add, hstep]
    have hV0 : ∀ s' : Fin S,
        Vval M (surgicalLaserBonus hA hStar active target θhat) π (H - rem) s' = 0 :=
      ih (by omega) (by omega)
    simp [hV0]

lemma surgicalLaser_Vval_hStar {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (hStar : Fin H) (active : Fin S → Bool) (target : Fin S → Fin A → ℝ)
    (θ θhat : Logits S A H) {εθ : ℝ}
    (ht_perp : ∀ s, active s = true → InOnePerp (target s))
    (hh_perp : ∀ s, active s = true → InOnePerp (θhat hStar s))
    (htrack : ∀ h s, l2Norm (fun a => θ h s a - θhat h s a) ≤ εθ) (s : Fin S) :
    |Vval M (surgicalLaserBonus hA hStar active target θhat) (softmaxPolicy θ) hStar.1 s - 1 / 2| ≤
      εθ / 2 := by
  let b := surgicalLaserBonus hA hStar active target θhat
  change |Vval M b (softmaxPolicy θ) hStar.1 s - 1 / 2| ≤ εθ / 2
  have hVgt : ∀ s' : Fin S, Vval M b (softmaxPolicy θ) (hStar.1 + 1) s' = 0 :=
    surgicalLaser_Vval_gt hA M hStar active target θhat (softmaxPolicy θ) (hStar.1 + 1) (Nat.lt_succ_self _)
  rw [Vval_eq_sum_Qval]
  have hQ : ∀ a : Fin A, Qval M b (softmaxPolicy θ) hStar s a = b hStar s a := by
    intro a; unfold Qval; simp_rw [hVgt, mul_zero, Finset.sum_const_zero, add_zero]
  simp_rw [hQ]
  by_cases hact : active s = true
  · have hsum : ∑ a : Fin A, softmax (θ hStar s) a * b hStar s a - 1 / 2 =
        ∑ a : Fin A, (softmax (θ hStar s) a - softmax (θhat hStar s) a) *
          (laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a) := by
      have h1 : ∀ a : Fin A, softmax (θ hStar s) a * b hStar s a =
          softmax (θ hStar s) a * (1 / 2) +
          (softmax (θ hStar s) a - softmax (θhat hStar s) a) *
            (laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a) +
          laserVec hA (target s) (θhat hStar s) a := by
        intro a
        have hp_ne : softmax (θhat hStar s) a ≠ 0 := ne_of_gt (softmax_pos hA _ a)
        simp only [b, surgicalLaserBonus, ↓reduceIte, hact]
        field_simp [hp_ne]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, softmax_sum_one hA, one_mul]
      have hperp := laserVec_inOnePerp hA (ht_perp s hact) (hh_perp s hact)
      unfold InOnePerp at hperp
      linarith
    change |∑ a : Fin A, softmax (θ hStar s) a * b hStar s a - 1 / 2| ≤ εθ / 2
    rw [hsum]
    calc
      |∑ a : Fin A, (softmax (θ hStar s) a - softmax (θhat hStar s) a) *
          (laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a)|
          ≤ ∑ a : Fin A, |(softmax (θ hStar s) a - softmax (θhat hStar s) a) *
              (laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin A, |softmax (θ hStar s) a - softmax (θhat hStar s) a| * (1 / 2) := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_laserVec_div_softmax_le_half hA (target s) (θhat hStar s) a) (abs_nonneg _)
      _ = (1 / 2) * l1Norm (fun a => softmax (θ hStar s) a - softmax (θhat hStar s) a) := by
        rw [← Finset.sum_mul]; unfold l1Norm; ring
      _ ≤ (1 / 2) * l2Norm (fun a => θ hStar s a - θhat hStar s a) :=
        mul_le_mul_of_nonneg_left (softmax_l1_le_l2 hA (θhat hStar s) (θ hStar s)) (by norm_num)
      _ ≤ (1 / 2) * εθ := mul_le_mul_of_nonneg_left (htrack hStar s) (by norm_num)
      _ = εθ / 2 := by ring
  · have hhalf : ∑ a : Fin A, softmaxPolicy θ hStar s a * b hStar s a = 1 / 2 := by
      simp only [b, surgicalLaserBonus, ↓reduceIte, hact, Bool.false_eq_true, softmaxPolicy]
      rw [← Finset.sum_mul, softmax_sum_one hA, one_mul]
    rw [hhalf, sub_self, abs_zero]
    have hε0 : 0 ≤ εθ := le_trans (l2Norm_nonneg _) (htrack hStar s)
    linarith

lemma surgicalLaser_Vval_le {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (hStar : Fin H) (active : Fin S → Bool) (target : Fin S → Fin A → ℝ)
    (θ θhat : Logits S A H) {εθ : ℝ}
    (ht_perp : ∀ s, active s = true → InOnePerp (target s))
    (hh_perp : ∀ s, active s = true → InOnePerp (θhat hStar s))
    (htrack : ∀ h s, l2Norm (fun a => θ h s a - θhat h s a) ≤ εθ) :
    ∀ (k : ℕ), k ≤ hStar.1 → ∀ (s : Fin S),
      |Vval M (surgicalLaserBonus hA hStar active target θhat) (softmaxPolicy θ) k s - 1 / 2| ≤
        εθ / 2 := by
  suffices hdiff : ∀ (d : ℕ), d ≤ hStar.1 → ∀ (s : Fin S),
      |Vval M (surgicalLaserBonus hA hStar active target θhat) (softmaxPolicy θ) (hStar.1 - d) s - 1 / 2| ≤
        εθ / 2 by
    intro k hk s
    have h1 := hdiff (hStar.1 - k) (by omega) s
    rwa [show hStar.1 - (hStar.1 - k) = k by omega] at h1
  intro d
  induction d with
  | zero =>
    intro _ s
    simpa using surgicalLaser_Vval_hStar hA M hStar active target θ θhat ht_perp hh_perp htrack s
  | succ d ih =>
    intro hd s
    let h : Fin H := ⟨hStar.1 - (d + 1), by omega⟩
    have hne : h ≠ hStar := fun hc => by
      have : h.1 = hStar.1 := congrArg Fin.val hc
      dsimp [h] at this; omega
    have hstep : h.1 + 1 = hStar.1 - d := by dsimp [h]; omega
    rw [show hStar.1 - (d + 1) = h.1 from rfl, Vval_eq_sum_Qval]
    have hsub : ∑ a : Fin A, softmaxPolicy θ h s a *
        Qval M (surgicalLaserBonus hA hStar active target θhat) (softmaxPolicy θ) h s a - 1 / 2 =
        ∑ a : Fin A, softmaxPolicy θ h s a *
          ∑ s' : Fin S, M.trans s a s' *
            (Vval M (surgicalLaserBonus hA hStar active target θhat) (softmaxPolicy θ) (hStar.1 - d) s' - 1 / 2) := by
      have h1 : (1 / 2 : ℝ) = ∑ a : Fin A, softmaxPolicy θ h s a *
          ∑ s' : Fin S, M.trans s a s' * (1 / 2 : ℝ) := by
        simp_rw [← Finset.sum_mul, M.trans_sum, one_mul]
        rw [← Finset.sum_mul, (softmaxPolicy_valid hA θ).2, one_mul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      unfold Qval
      have hb0 : surgicalLaserBonus hA hStar active target θhat h s a = 0 := by
        simp [surgicalLaserBonus, hne]
      rw [hb0, zero_add, hstep, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro s' _; ring
    rw [hsub]
    calc
      |∑ a : Fin A, softmaxPolicy θ h s a *
          ∑ s' : Fin S, M.trans s a s' *
            (Vval M (surgicalLaserBonus hA hStar active target θhat) (softmaxPolicy θ) (hStar.1 - d) s' - 1 / 2)|
          ≤ ∑ a : Fin A, softmaxPolicy θ h s a *
              ∑ s' : Fin S, M.trans s a s' *
                |Vval M (surgicalLaserBonus hA hStar active target θhat) (softmaxPolicy θ) (hStar.1 - d) s' - 1 / 2| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun a _ => ?_))
        rw [abs_mul, abs_of_nonneg ((softmaxPolicy_valid hA θ).1 h s a)]
        refine mul_le_mul_of_nonneg_left ?_ ((softmaxPolicy_valid hA θ).1 h s a)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun s' _ => ?_))
        rw [abs_mul, abs_of_nonneg (M.trans_nonneg s a s')]
      _ ≤ ∑ a : Fin A, softmaxPolicy θ h s a * ∑ s' : Fin S, M.trans s a s' * (εθ / 2) := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ ((softmaxPolicy_valid hA θ).1 h s a)
        apply Finset.sum_le_sum; intro s' _
        exact mul_le_mul_of_nonneg_left (ih (by omega) s') (M.trans_nonneg s a s')
      _ = εθ / 2 := by
        simp_rw [← Finset.sum_mul, M.trans_sum, one_mul]
        rw [← Finset.sum_mul, (softmaxPolicy_valid hA θ).2, one_mul]

-- Lemma 3(2b): Off-target isolation
theorem surgicalLaser_offTarget {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (hStar : Fin H) (active : Fin S → Bool) (target : Fin S → Fin A → ℝ)
    (θ θhat : Logits S A H) {εθ : ℝ}
    (ht_perp : ∀ s, active s = true → InOnePerp (target s))
    (hh_perp : ∀ s, active s = true → InOnePerp (θhat hStar s))
    (htrack : ∀ h s, l2Norm (fun a => θ h s a - θhat h s a) ≤ εθ)
    (h : Fin H) (s : Fin S) (hoff : h ≠ hStar ∨ active s ≠ true) :
    l2Norm (fun a => ∫ ep, pathBonus (surgicalLaserBonus hA hStar active target θhat) ep.1 *
        epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))) ≤ εθ := by
  let b := surgicalLaserBonus hA hStar active target θhat
  let π := softmaxPolicy θ
  have hε0 : 0 ≤ εθ := le_trans (l2Norm_nonneg _) (htrack h s)
  have hrew : (fun a => ∫ ep, pathBonus b ep.1 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π)) =
      fun a => stateOcc M π h s * π h s a * (Qval M b π h s a - Vval M b π h.1 s) := by
    funext a
    exact bonus_expectation_identity hA M θ b h s a
  rw [hrew]
  refine le_trans (l2Norm_le_l1Norm _) ?_
  unfold l1Norm
  rcases lt_trichotomy h.1 hStar.1 with hlt | heq | hgt
  · have hne : h ≠ hStar := fun hc => by have := congrArg Fin.val hc; omega
    have hVb := surgicalLaser_Vval_le hA M hStar active target θ θhat ht_perp hh_perp htrack
    have hV1 := hVb h.1 (Nat.le_of_lt hlt) s
    have hQ : ∀ a : Fin A, |Qval M b π h s a - 1 / 2| ≤ εθ / 2 := by
      intro a
      unfold Qval
      have hb0 : b h s a = 0 := by simp [b, surgicalLaserBonus, hne]
      rw [hb0, zero_add]
      have hsub : ∑ s' : Fin S, M.trans s a s' * Vval M b π (h.1 + 1) s' - 1 / 2 =
          ∑ s' : Fin S, M.trans s a s' * (Vval M b π (h.1 + 1) s' - 1 / 2) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.trans_sum, one_mul]
      rw [hsub]
      calc
        |∑ s' : Fin S, M.trans s a s' * (Vval M b π (h.1 + 1) s' - 1 / 2)|
            ≤ ∑ s' : Fin S, M.trans s a s' * |Vval M b π (h.1 + 1) s' - 1 / 2| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun s' _ => ?_))
          rw [abs_mul, abs_of_nonneg (M.trans_nonneg s a s')]
        _ ≤ ∑ s' : Fin S, M.trans s a s' * (εθ / 2) :=
          Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hVb (h.1 + 1) hlt s') (M.trans_nonneg s a s'))
        _ = εθ / 2 := by rw [← Finset.sum_mul, M.trans_sum, one_mul]
    calc
      ∑ a : Fin A, |stateOcc M π h s * π h s a * (Qval M b π h s a - Vval M b π h.1 s)|
          ≤ ∑ a : Fin A, stateOcc M π h s * π h s a * εθ := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, abs_mul, abs_of_nonneg (stateOcc_nonneg M (softmaxPolicy_valid hA θ) h s),
          abs_of_nonneg ((softmaxPolicy_valid hA θ).1 h s a)]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (stateOcc_nonneg M (softmaxPolicy_valid hA θ) h s) ((softmaxPolicy_valid hA θ).1 h s a))
        have htri := abs_sub_le (Qval M b π h s a) (1 / 2) (Vval M b π h.1 s)
        rw [abs_sub_comm (1 / 2) (Vval M b π h.1 s)] at htri
        linarith [hQ a, hV1]
      _ = stateOcc M π h s * εθ := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [π]
        rw [(softmaxPolicy_valid hA θ).2, one_mul]
      _ ≤ 1 * εθ := mul_le_mul_of_nonneg_right (stateOcc_le_one M (softmaxPolicy_valid hA θ) h s) hε0
      _ = εθ := one_mul _
  · have hhs : h = hStar := Fin.ext heq
    subst hhs
    have hact : active s ≠ true := by
      rcases hoff with hne | hna
      · exact (hne rfl).elim
      · exact hna
    have hVgt : ∀ s' : Fin S, Vval M b π (h.1 + 1) s' = 0 :=
      surgicalLaser_Vval_gt hA M h active target θhat π (h.1 + 1) (Nat.lt_succ_self _)
    have hQ : ∀ a : Fin A, Qval M b π h s a = 1 / 2 := by
      intro a; unfold Qval
      simp_rw [hVgt, mul_zero, Finset.sum_const_zero, add_zero]
      simp [b, surgicalLaserBonus, hact]
    have hV : Vval M b π h.1 s = 1 / 2 := by
      rw [Vval_eq_sum_Qval]
      simp_rw [hQ, ← Finset.sum_mul]
      dsimp only [π]
      rw [(softmaxPolicy_valid hA θ).2, one_mul]
    simp_rw [hQ, hV]
    simp [hε0]
  · have hVgt : ∀ k, hStar.1 < k → ∀ s' : Fin S, Vval M b π k s' = 0 :=
      surgicalLaser_Vval_gt hA M hStar active target θhat π
    have hne : h ≠ hStar := fun hc => by have := congrArg Fin.val hc; omega
    have hQ : ∀ a : Fin A, Qval M b π h s a = 0 := by
      intro a; unfold Qval
      simp_rw [hVgt (h.1 + 1) (by omega), mul_zero, Finset.sum_const_zero, add_zero]
      simp [b, surgicalLaserBonus, hne]
    have hV : Vval M b π h.1 s = 0 := hVgt h.1 hgt s
    simp_rw [hQ, hV]
    simp [hε0]

-- Lemma 3(2c): On-target accuracy
theorem surgicalLaser_onTarget {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (hStar : Fin H) (active : Fin S → Bool) (target : Fin S → Fin A → ℝ)
    (θ θhat : Logits S A H) {εθ : ℝ}
    (ht_perp : ∀ s, active s = true → InOnePerp (target s))
    (hh_perp : ∀ s, active s = true → InOnePerp (θhat hStar s))
    (htrack : ∀ h s, l2Norm (fun a => θ h s a - θhat h s a) ≤ εθ)
    (s : Fin S) (hact : active s = true) :
    l2Norm (fun a =>
      (∫ ep, pathBonus (surgicalLaserBonus hA hStar active target θhat) ep.1 *
        epLogGrad θ ep.1 hStar s a ∂(episodeMeasure M (softmaxPolicy θ))) -
      stateOcc M (softmaxPolicy θ) hStar s * laserVec hA (target s) (θhat hStar s) a) ≤ εθ := by
  let b := surgicalLaserBonus hA hStar active target θhat
  let π := softmaxPolicy θ
  change l2Norm (fun a =>
      (∫ ep, pathBonus b ep.1 * epLogGrad θ ep.1 hStar s a ∂(episodeMeasure M π)) -
      stateOcc M π hStar s * laserVec hA (target s) (θhat hStar s) a) ≤ εθ
  let ρs : ℝ := Vval M b π hStar.1 s - 1 / 2
  have hρs : |ρs| ≤ εθ / 2 :=
    surgicalLaser_Vval_hStar hA M hStar active target θ θhat ht_perp hh_perp htrack s
  have hVgt : ∀ s' : Fin S, Vval M b π (hStar.1 + 1) s' = 0 :=
    surgicalLaser_Vval_gt hA M hStar active target θhat π (hStar.1 + 1) (Nat.lt_succ_self _)
  have hrew : ∀ a : Fin A,
      (∫ ep, pathBonus b ep.1 * epLogGrad θ ep.1 hStar s a ∂(episodeMeasure M π)) -
        stateOcc M π hStar s * laserVec hA (target s) (θhat hStar s) a =
      stateOcc M π hStar s *
        ((softmax (θ hStar s) a - softmax (θhat hStar s) a) *
          (laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a) -
         softmax (θ hStar s) a * ρs) := by
    intro a
    rw [bonus_expectation_identity hA M θ b hStar s a]
    have hQ : Qval M b π hStar s a =
        1 / 2 + laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a := by
      unfold Qval
      simp_rw [hVgt, mul_zero, Finset.sum_const_zero, add_zero]
      simp [b, surgicalLaserBonus, hact]
    rw [hQ]
    have hp_ne : softmax (θhat hStar s) a ≠ 0 := ne_of_gt (softmax_pos hA _ a)
    change stateOcc M π hStar s * softmax (θ hStar s) a *
        (1 / 2 + laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a -
          Vval M b π hStar.1 s) -
        stateOcc M π hStar s * laserVec hA (target s) (θhat hStar s) a = _
    dsimp only [ρs]
    field_simp [hp_ne]
    ring
  simp_rw [hrew]
  refine le_trans (l2Norm_le_l1Norm _) ?_
  unfold l1Norm
  have hd_nn := stateOcc_nonneg M (softmaxPolicy_valid hA θ) hStar s
  have hd_le := stateOcc_le_one M (softmaxPolicy_valid hA θ) hStar s
  calc
    ∑ a : Fin A, |stateOcc M π hStar s *
        ((softmax (θ hStar s) a - softmax (θhat hStar s) a) *
          (laserVec hA (target s) (θhat hStar s) a / softmax (θhat hStar s) a) -
         softmax (θ hStar s) a * ρs)|
        ≤ ∑ a : Fin A, stateOcc M π hStar s *
            (|softmax (θ hStar s) a - softmax (θhat hStar s) a| * (1 / 2) +
              softmax (θ hStar s) a * |ρs|) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg hd_nn]
      apply mul_le_mul_of_nonneg_left _ hd_nn
      refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_laserVec_div_softmax_le_half hA (target s) (θhat hStar s) a) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg (softmax_nonneg _ a)]
    _ = stateOcc M π hStar s *
          ((1 / 2) * l1Norm (fun a => softmax (θ hStar s) a - softmax (θhat hStar s) a) + |ρs|) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        softmax_sum_one hA, one_mul]
      unfold l1Norm; ring
    _ ≤ 1 * ((1 / 2) * εθ + εθ / 2) := by
      have hlip : l1Norm (fun a => softmax (θ hStar s) a - softmax (θhat hStar s) a) ≤ εθ :=
        le_trans (softmax_l1_le_l2 hA (θhat hStar s) (θ hStar s)) (htrack hStar s)
      have hinner_nn : 0 ≤ (1 / 2) * l1Norm (fun a => softmax (θ hStar s) a - softmax (θhat hStar s) a) + |ρs| :=
        add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) (abs_nonneg _)
      exact mul_le_mul hd_le (by linarith) hinner_nn (by norm_num)
    _ = εθ := by ring

-- Section 8: Lemma 4 (Trajectory TV Telescoping, Suffix Q-Tail, CondExp TV, Performance Difference)

def actionTV {A : ℕ} (p q : Fin A → ℝ) : ℝ :=
  (1 / 2) * ∑ a : Fin A, |p a - q a|

def prefixTV {S A H : ℕ} (M : TabularMDP S A H) (π π' : MarkovPolicy S A H)
    (k : ℕ) (hk : k ≤ H) : ℝ :=
  (1 / 2) * ∑ τ : PrefixTraj S A k, |prefixProb M π k hk τ - prefixProb M π' k hk τ|

def trajTV {S A H : ℕ} (M : TabularMDP S A H) (π π' : MarkovPolicy S A H) : ℝ :=
  (1 / 2) * ∑ τ : Traj S A H, |trajProb M π τ - trajProb M π' τ|

lemma actionTV_nonneg {A : ℕ} (p q : Fin A → ℝ) : 0 ≤ actionTV p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

lemma actionTV_le_l1Norm {A : ℕ} (p q : Fin A → ℝ) :
    actionTV p q ≤ l1Norm (fun a => p a - q a) := by
  unfold actionTV l1Norm
  have hnn : 0 ≤ ∑ a : Fin A, |p a - q a| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  linarith

lemma actionTV_le_one {A : ℕ} {p q : Fin A → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : Fin A, p a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a : Fin A, q a = 1) :
    actionTV p q ≤ 1 := by
  unfold actionTV
  have hsum : ∑ a : Fin A, |p a - q a| ≤ 2 := by
    calc
      ∑ a : Fin A, |p a - q a| ≤ ∑ a : Fin A, (p a + q a) := by
        apply Finset.sum_le_sum
        intro a _
        have := abs_sub (p a) (q a)
        rw [abs_of_nonneg (hp0 a), abs_of_nonneg (hq0 a)] at this
        exact this
      _ = 2 := by rw [Finset.sum_add_distrib, hp1, hq1]; norm_num
  linarith

lemma trajTV_eq_prefixTV {S A H : ℕ} (M : TabularMDP S A H) (π π' : MarkovPolicy S A H) :
    trajTV M π π' = prefixTV M π π' H le_rfl := by
  unfold trajTV prefixTV
  congr 1
  simp_rw [trajProb_eq_prefixProb]
  exact (Equiv.sum_comp (trajEquivPrefix S A H).symm _).symm

lemma trajTV_comm {S A H : ℕ} (M : TabularMDP S A H) (π π' : MarkovPolicy S A H) :
    trajTV M π π' = trajTV M π' π := by
  unfold trajTV
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  exact abs_sub_comm _ _

lemma trajTV_triangle {S A H : ℕ} (M : TabularMDP S A H) (π₁ π₂ π₃ : MarkovPolicy S A H) :
    trajTV M π₁ π₃ ≤ trajTV M π₁ π₂ + trajTV M π₂ π₃ := by
  unfold trajTV
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun τ _ => abs_sub_le _ _ _)

lemma prefixTV_zero {S A H : ℕ} (M : TabularMDP S A H) (π π' : MarkovPolicy S A H) :
    prefixTV M π π' 0 (Nat.zero_le H) = 0 := by
  unfold prefixTV prefixProb
  simp

-- Lemma 4(1): Telescoping trajectory TV
lemma prefixTV_succ_le {S A H : ℕ} (M : TabularMDP S A H) {π π' : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') (k : ℕ) (hk : k + 1 ≤ H) :
    prefixTV M π π' (k + 1) hk ≤
      prefixTV M π π' k (Nat.le_of_succ_le hk) +
        ∑ s : Fin S, stateOcc M π ⟨k, hk⟩ s * actionTV (π ⟨k, hk⟩ s) (π' ⟨k, hk⟩ s) := by
  unfold prefixTV
  rw [← Equiv.sum_comp (prefixSnocEquiv S A k).symm, Fintype.sum_prod_type]
  have hinner : ∀ prev : PrefixTraj S A k,
      ∑ p : Fin A × Fin S,
        |prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, p)) -
          prefixProb M π' (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, p))| ≤
      |prefixProb M π k (Nat.le_of_succ_le hk) prev -
        prefixProb M π' k (Nat.le_of_succ_le hk) prev| +
      prefixProb M π k (Nat.le_of_succ_le hk) prev *
        ∑ a : Fin A, |π ⟨k, hk⟩ (prev.states (Fin.last k)) a -
          π' ⟨k, hk⟩ (prev.states (Fin.last k)) a| := by
    intro prev
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ a : Fin A,
        ∑ s' : Fin S,
          |prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) -
            prefixProb M π' (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s'))| ≤
        |prefixProb M π k (Nat.le_of_succ_le hk) prev -
          prefixProb M π' k (Nat.le_of_succ_le hk) prev| * π' ⟨k, hk⟩ (prev.states (Fin.last k)) a +
        prefixProb M π k (Nat.le_of_succ_le hk) prev *
          |π ⟨k, hk⟩ (prev.states (Fin.last k)) a - π' ⟨k, hk⟩ (prev.states (Fin.last k)) a| := by
      intro a
      have hterm : ∀ s' : Fin S,
          |prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) -
            prefixProb M π' (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s'))| =
          |prefixProb M π k (Nat.le_of_succ_le hk) prev * π ⟨k, hk⟩ (prev.states (Fin.last k)) a -
            prefixProb M π' k (Nat.le_of_succ_le hk) prev * π' ⟨k, hk⟩ (prev.states (Fin.last k)) a| *
            M.trans (prev.states (Fin.last k)) a s' := by
        intro s'
        simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk, prefixProb, Fin.snoc_castSucc, Fin.snoc_last]
        rw [← sub_mul, abs_mul, abs_of_nonneg (M.trans_nonneg _ _ _)]
      simp_rw [hterm, ← Finset.mul_sum, M.trans_sum, mul_one]
      have htri :
          prefixProb M π k (Nat.le_of_succ_le hk) prev * π ⟨k, hk⟩ (prev.states (Fin.last k)) a -
            prefixProb M π' k (Nat.le_of_succ_le hk) prev * π' ⟨k, hk⟩ (prev.states (Fin.last k)) a =
          (prefixProb M π k (Nat.le_of_succ_le hk) prev -
            prefixProb M π' k (Nat.le_of_succ_le hk) prev) * π' ⟨k, hk⟩ (prev.states (Fin.last k)) a +
          prefixProb M π k (Nat.le_of_succ_le hk) prev *
            (π ⟨k, hk⟩ (prev.states (Fin.last k)) a - π' ⟨k, hk⟩ (prev.states (Fin.last k)) a) := by ring
      rw [htri]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (hπ'.1 _ _ _)]
      · rw [abs_mul, abs_of_nonneg (prefixProb_nonneg M hπ k (Nat.le_of_succ_le hk) prev)]
    calc
      ∑ a : Fin A, ∑ s' : Fin S,
          |prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) -
            prefixProb M π' (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s'))|
          ≤ ∑ a : Fin A,
              (|prefixProb M π k (Nat.le_of_succ_le hk) prev -
                prefixProb M π' k (Nat.le_of_succ_le hk) prev| *
                π' ⟨k, hk⟩ (prev.states (Fin.last k)) a +
              prefixProb M π k (Nat.le_of_succ_le hk) prev *
                |π ⟨k, hk⟩ (prev.states (Fin.last k)) a -
                  π' ⟨k, hk⟩ (prev.states (Fin.last k)) a|) :=
        Finset.sum_le_sum (fun a _ => hsplit a)
      _ = |prefixProb M π k (Nat.le_of_succ_le hk) prev -
            prefixProb M π' k (Nat.le_of_succ_le hk) prev| +
          prefixProb M π k (Nat.le_of_succ_le hk) prev *
            ∑ a : Fin A, |π ⟨k, hk⟩ (prev.states (Fin.last k)) a -
              π' ⟨k, hk⟩ (prev.states (Fin.last k)) a| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπ'.2, mul_one]
  calc
    (1 / 2) * ∑ prev : PrefixTraj S A k, ∑ p : Fin A × Fin S,
        |prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, p)) -
          prefixProb M π' (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, p))|
        ≤ (1 / 2) * ∑ prev : PrefixTraj S A k,
            (|prefixProb M π k (Nat.le_of_succ_le hk) prev -
              prefixProb M π' k (Nat.le_of_succ_le hk) prev| +
            prefixProb M π k (Nat.le_of_succ_le hk) prev *
              ∑ a : Fin A, |π ⟨k, hk⟩ (prev.states (Fin.last k)) a -
                π' ⟨k, hk⟩ (prev.states (Fin.last k)) a|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun prev _ => hinner prev)) (by norm_num)
    _ = (1 / 2) * ∑ prev : PrefixTraj S A k,
          |prefixProb M π k (Nat.le_of_succ_le hk) prev -
            prefixProb M π' k (Nat.le_of_succ_le hk) prev| +
        ∑ s : Fin S, stateOcc M π ⟨k, hk⟩ s * actionTV (π ⟨k, hk⟩ s) (π' ⟨k, hk⟩ s) := by
      rw [Finset.sum_add_distrib, mul_add]
      congr 1
      have hpart : ∀ prev : PrefixTraj S A k,
          prefixProb M π k (Nat.le_of_succ_le hk) prev *
            ∑ a : Fin A, |π ⟨k, hk⟩ (prev.states (Fin.last k)) a -
              π' ⟨k, hk⟩ (prev.states (Fin.last k)) a| =
          ∑ s : Fin S,
            (if prev.states (Fin.last k) = s then prefixProb M π k (Nat.le_of_succ_le hk) prev else 0) *
            ∑ a : Fin A, |π ⟨k, hk⟩ s a - π' ⟨k, hk⟩ s a| := by
        intro prev; simp
      simp_rw [hpart]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul, ← stateOcc_eq_prefix M hπ ⟨k, hk⟩ s]
      unfold actionTV; ring

lemma prefixTV_le_sum {S A H : ℕ} (M : TabularMDP S A H) {π π' : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') :
    ∀ (k : ℕ) (hk : k ≤ H),
      prefixTV M π π' k hk ≤
        ∑ h : Fin H, if h.1 < k then
          ∑ s : Fin S, stateOcc M π h s * actionTV (π h s) (π' h s)
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [prefixTV_zero]
  | succ k ih =>
    intro hk
    have h1 := prefixTV_succ_le M hπ hπ' k hk
    have h2 := ih (Nat.le_of_succ_le hk)
    have hsplit :
        ∑ h : Fin H, (if h.1 < k + 1 then
          ∑ s : Fin S, stateOcc M π h s * actionTV (π h s) (π' h s) else 0) =
        (∑ h : Fin H, if h.1 < k then
          ∑ s : Fin S, stateOcc M π h s * actionTV (π h s) (π' h s) else 0) +
        ∑ s : Fin S, stateOcc M π ⟨k, hk⟩ s * actionTV (π ⟨k, hk⟩ s) (π' ⟨k, hk⟩ s) := by
      have hterm : ∀ h : Fin H,
          (if h.1 < k + 1 then
            ∑ s : Fin S, stateOcc M π h s * actionTV (π h s) (π' h s) else 0) =
          (if h.1 < k then
            ∑ s : Fin S, stateOcc M π h s * actionTV (π h s) (π' h s) else 0) +
          (if h = ⟨k, hk⟩ then
            ∑ s : Fin S, stateOcc M π h s * actionTV (π h s) (π' h s) else 0) := by
        intro h
        by_cases heq : h = ⟨k, hk⟩
        · subst heq; simp
        · have hne : h.1 ≠ k := fun hc => heq (Fin.ext hc)
          by_cases hlt : h.1 < k
          · have hlt1 : h.1 < k + 1 := by omega
            simp [heq, hlt, hlt1]
          · have hlt1 : ¬ h.1 < k + 1 := by omega
            simp [heq, hlt, hlt1]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    linarith

theorem trajTV_le_sum_occ {S A H : ℕ} (M : TabularMDP S A H) {π π' : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') :
    trajTV M π π' ≤ ∑ h : Fin H, ∑ s : Fin S, stateOcc M π h s * actionTV (π h s) (π' h s) := by
  rw [trajTV_eq_prefixTV]
  have h := prefixTV_le_sum M hπ hπ' H le_rfl
  have hrew : ∀ h' : Fin H,
      (if h'.1 < H then ∑ s : Fin S, stateOcc M π h' s * actionTV (π h' s) (π' h' s) else 0) =
      ∑ s : Fin S, stateOcc M π h' s * actionTV (π h' s) (π' h' s) := by
    intro h'; simp [h'.2]
  simpa [hrew] using h

-- Finite-space TV event and expectation inequalities
lemma abs_sum_event_sub_le_tv {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ}
    (hμ1 : ∑ ω : Ω, μ ω = 1) (hν1 : ∑ ω : Ω, ν ω = 1) (E : Finset Ω) :
    |∑ ω ∈ E, μ ω - ∑ ω ∈ E, ν ω| ≤ (1 / 2) * ∑ ω : Ω, |μ ω - ν ω| := by
  classical
  have hcomp : ∑ ω ∈ E, (μ ω - ν ω) = - ∑ ω ∈ Finset.univ \ E, (μ ω - ν ω) := by
    have hsum0 : ∑ ω : Ω, (μ ω - ν ω) = 0 := by
      rw [Finset.sum_sub_distrib, hμ1, hν1, sub_self]
    have hpart := Finset.sum_sdiff (Finset.subset_univ E) (f := fun ω => μ ω - ν ω)
    linarith
  have h1 : |∑ ω ∈ E, (μ ω - ν ω)| ≤ ∑ ω ∈ E, |μ ω - ν ω| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ ω ∈ E, (μ ω - ν ω)| ≤ ∑ ω ∈ Finset.univ \ E, |μ ω - ν ω| := by
    rw [hcomp, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ ω ∈ E, |μ ω - ν ω| + ∑ ω ∈ Finset.univ \ E, |μ ω - ν ω| = ∑ ω : Ω, |μ ω - ν ω| := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ E) (f := fun ω => |μ ω - ν ω|)
  rw [← Finset.sum_sub_distrib]
  linarith

lemma abs_sum_mul_sub_le_tv {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ}
    (hμ1 : ∑ ω : Ω, μ ω = 1) (hν1 : ∑ ω : Ω, ν ω = 1) {Z : Ω → ℝ} {B : ℝ}
    (hZ : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ B) :
    |∑ ω : Ω, μ ω * Z ω - ∑ ω : Ω, ν ω * Z ω| ≤ B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|) := by
  have hshift : ∑ ω : Ω, μ ω * Z ω - ∑ ω : Ω, ν ω * Z ω =
      ∑ ω : Ω, (μ ω - ν ω) * (Z ω - B / 2) := by
    have h1 : ∑ ω : Ω, (μ ω - ν ω) * (B / 2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hμ1, hν1, sub_self, zero_mul]
    calc
      ∑ ω : Ω, μ ω * Z ω - ∑ ω : Ω, ν ω * Z ω
          = ∑ ω : Ω, (μ ω - ν ω) * Z ω := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ω _; ring
      _ = ∑ ω : Ω, (μ ω - ν ω) * Z ω - ∑ ω : Ω, (μ ω - ν ω) * (B / 2) := by linarith
      _ = ∑ ω : Ω, (μ ω - ν ω) * (Z ω - B / 2) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ω _; ring
  rw [hshift]
  calc
    |∑ ω : Ω, (μ ω - ν ω) * (Z ω - B / 2)|
        ≤ ∑ ω : Ω, |μ ω - ν ω| * |Z ω - B / 2| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun ω _ => ?_))
      rw [abs_mul]
    _ ≤ ∑ ω : Ω, |μ ω - ν ω| * (B / 2) := by
      apply Finset.sum_le_sum; intro ω _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith [(hZ ω).1, (hZ ω).2]
    _ = B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|) := by rw [← Finset.sum_mul]; ring

lemma stateOcc_set_sub_le_prefixTV {S A H : ℕ} (M : TabularMDP S A H) {π π' : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') (h : Fin H) (T : Finset (Fin S)) :
    |∑ s ∈ T, stateOcc M π h s - ∑ s ∈ T, stateOcc M π' h s| ≤
      prefixTV M π π' h.1 (Nat.le_of_lt h.2) := by
  let E : Finset (PrefixTraj S A h.1) := Finset.univ.filter (fun τ => τ.states (Fin.last h.1) ∈ T)
  have hsum : ∀ (p : MarkovPolicy S A H), IsValidPolicy p →
      ∑ s ∈ T, stateOcc M p h s = ∑ τ ∈ E, prefixProb M p h.1 (Nat.le_of_lt h.2) τ := by
    intro p hp
    simp_rw [stateOcc_eq_prefix M hp h]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hmem : τ.states (Fin.last h.1) ∈ T
    · simp only [hmem, ↓reduceIte]
      have h1 : ∑ s ∈ T, (if τ.states (Fin.last h.1) = s then
          prefixProb M p h.1 (Nat.le_of_lt h.2) τ else 0) =
          prefixProb M p h.1 (Nat.le_of_lt h.2) τ := by
        rw [Finset.sum_ite_eq T (τ.states (Fin.last h.1))]
        simp [hmem]
      exact h1
    · simp only [hmem, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro s hs
      have hne : τ.states (Fin.last h.1) ≠ s := fun hc => hmem (hc ▸ hs)
      simp [hne]
  rw [hsum π hπ, hsum π' hπ']
  exact abs_sum_event_sub_le_tv (prefixProb_sum_one M hπ h.1 (Nat.le_of_lt h.2))
    (prefixProb_sum_one M hπ' h.1 (Nat.le_of_lt h.2)) E

lemma stateOcc_sub_le_prefixTV {S A H : ℕ} (M : TabularMDP S A H) {π π' : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') (h : Fin H) (s : Fin S) :
    |stateOcc M π h s - stateOcc M π' h s| ≤ prefixTV M π π' h.1 (Nat.le_of_lt h.2) := by
  simpa using stateOcc_set_sub_le_prefixTV M hπ hπ' h {s}

lemma stateOcc_sub_le_trajTV {S A H : ℕ} (M : TabularMDP S A H) {π π' : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') (h : Fin H) (s : Fin S) :
    |stateOcc M π h s - stateOcc M π' h s| ≤ trajTV M π π' := by
  let E : Finset (Traj S A H) := Finset.univ.filter (fun τ => τ.states h.castSucc = s)
  have h1 : stateOcc M π h s = ∑ τ ∈ E, trajProb M π τ := by
    unfold stateOcc; rw [Finset.sum_filter]
  have h2 : stateOcc M π' h s = ∑ τ ∈ E, trajProb M π' τ := by
    unfold stateOcc; rw [Finset.sum_filter]
  rw [h1, h2]
  exact abs_sum_event_sub_le_tv (trajProb_sum_one M hπ) (trajProb_sum_one M hπ') E

theorem expectedReturn_sub_le_trajTV {S A H : ℕ} (M : TabularMDP S A H)
    {π π' : MarkovPolicy S A H} (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') :
    |expectedReturn M π - expectedReturn M π'| ≤ (H : ℝ) * trajTV M π π' := by
  rw [expectedReturn_eq_sum_trajProb M hπ, expectedReturn_eq_sum_trajProb M hπ']
  refine abs_sum_mul_sub_le_tv (trajProb_sum_one M hπ) (trajProb_sum_one M hπ')
    (Z := fun τ => ∑ h : Fin H, M.meanReward (τ.states h.castSucc) (τ.actions h)) (B := (H : ℝ)) ?_
  intro τ
  constructor
  · exact Finset.sum_nonneg (fun h _ => (M.meanReward_mem_Icc _ _).1)
  · calc
      ∑ h : Fin H, M.meanReward (τ.states h.castSucc) (τ.actions h)
          ≤ ∑ _h : Fin H, (1 : ℝ) := Finset.sum_le_sum (fun h _ => (M.meanReward_mem_Icc _ _).2)
      _ = (H : ℝ) := by simp

-- Lemma 4(1) suffix Q-tail bound
lemma Vval_sub_le_suffix_tv {S A H : ℕ} (hS : 1 ≤ S) (M : TabularMDP S A H)
    {π π' : MarkovPolicy S A H} (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') :
    ∀ (k : ℕ), k ≤ H → ∀ (s : Fin S),
      |Vval M (fun _ s a => M.meanReward s a) π k s -
        Vval M (fun _ s a => M.meanReward s a) π' k s| ≤
      ((H - k : ℕ) : ℝ) * ∑ h' : Fin H,
        if k ≤ h'.1 then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
            (fun s' => actionTV (π h' s') (π' h' s'))
        else 0 := by
  let r : Fin H → Fin S → Fin A → ℝ := fun _ s a => M.meanReward s a
  have hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1 := fun _ s a => M.meanReward_mem_Icc s a
  suffices hrem : ∀ (rem : ℕ), rem ≤ H → ∀ (s : Fin S),
      |Vval M r π (H - rem) s - Vval M r π' (H - rem) s| ≤
      (rem : ℝ) * ∑ h' : Fin H,
        if H - rem ≤ h'.1 then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
            (fun s' => actionTV (π h' s') (π' h' s'))
        else 0 by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    rwa [show H - (H - k) = k by omega] at h1
  intro rem
  induction rem with
  | zero => intro _ s; simp [Vval_H]
  | succ rem ih =>
    intro hle s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [show H - (rem + 1) = h.1 from rfl, Vval_eq_sum_Qval, Vval_eq_sum_Qval]
    have hsplit :
        ∑ a : Fin A, π h s a * Qval M r π h s a - ∑ a : Fin A, π' h s a * Qval M r π' h s a =
        (∑ a : Fin A, π h s a * Qval M r π h s a - ∑ a : Fin A, π' h s a * Qval M r π h s a) +
        ∑ a : Fin A, π' h s a * (Qval M r π h s a - Qval M r π' h s a) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [hsplit]
    have hQb : ∀ a : Fin A, 0 ≤ Qval M r π h s a ∧ Qval M r π h s a ≤ ((rem + 1 : ℕ) : ℝ) := by
      intro a
      have hb := Qval_bounds M hπ hr h s a
      have hcast : H - h.1 = rem + 1 := by dsimp [h]; omega
      simpa [hcast] using hb
    have hterm1 :
        |∑ a : Fin A, π h s a * Qval M r π h s a - ∑ a : Fin A, π' h s a * Qval M r π h s a| ≤
        ((rem + 1 : ℕ) : ℝ) * actionTV (π h s) (π' h s) :=
      abs_sum_mul_sub_le_tv (hπ.2 h s) (hπ'.2 h s) hQb
    have hterm1' : ((rem + 1 : ℕ) : ℝ) * actionTV (π h s) (π' h s) ≤
        ((rem + 1 : ℕ) : ℝ) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
          (fun s' => actionTV (π h s') (π' h s')) :=
      mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun s' => actionTV (π h s') (π' h s'))
        (Finset.mem_univ s)) (by positivity)
    have htail_nn : 0 ≤ ∑ h' : Fin H,
        if H - rem ≤ h'.1 then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
            (fun s' => actionTV (π h' s') (π' h' s'))
        else 0 := by
      apply Finset.sum_nonneg
      intro h' _
      split_ifs
      · exact le_trans (actionTV_nonneg _ _)
          (Finset.le_sup' (f := fun s' => actionTV (π h' s') (π' h' s')) (Finset.mem_univ ⟨0, hS⟩))
      · exact le_rfl
    have hterm2 :
        |∑ a : Fin A, π' h s a * (Qval M r π h s a - Qval M r π' h s a)| ≤
        ((rem + 1 : ℕ) : ℝ) * ∑ h' : Fin H,
          if H - rem ≤ h'.1 then
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
              (fun s' => actionTV (π h' s') (π' h' s'))
          else 0 := by
      calc
        |∑ a : Fin A, π' h s a * (Qval M r π h s a - Qval M r π' h s a)|
            ≤ ∑ a : Fin A, π' h s a * |Qval M r π h s a - Qval M r π' h s a| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun a _ => ?_))
          rw [abs_mul, abs_of_nonneg (hπ'.1 h s a)]
        _ ≤ ∑ a : Fin A, π' h s a *
            ((rem : ℝ) * ∑ h' : Fin H,
              if H - rem ≤ h'.1 then
                Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
                  (fun s' => actionTV (π h' s') (π' h' s'))
              else 0) := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (hπ'.1 h s a)
          unfold Qval
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, hstep]
          calc
            |∑ s' : Fin S, (M.trans s a s' * Vval M r π (H - rem) s' -
                M.trans s a s' * Vval M r π' (H - rem) s')|
                ≤ ∑ s' : Fin S, M.trans s a s' *
                    |Vval M r π (H - rem) s' - Vval M r π' (H - rem) s'| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun s' _ => ?_))
              rw [← mul_sub, abs_mul, abs_of_nonneg (M.trans_nonneg s a s')]
            _ ≤ ∑ s' : Fin S, M.trans s a s' *
                ((rem : ℝ) * ∑ h' : Fin H,
                  if H - rem ≤ h'.1 then
                    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
                      (fun s' => actionTV (π h' s') (π' h' s'))
                  else 0) :=
              Finset.sum_le_sum (fun s' _ =>
                mul_le_mul_of_nonneg_left (ih (by omega) s') (M.trans_nonneg s a s'))
            _ = (rem : ℝ) * _ := by rw [← Finset.sum_mul, M.trans_sum, one_mul]
        _ = (rem : ℝ) * _ := by rw [← Finset.sum_mul, hπ'.2, one_mul]
        _ ≤ ((rem + 1 : ℕ) : ℝ) * _ := by
          apply mul_le_mul_of_nonneg_right _ htail_nn
          push_cast; linarith
    have hsum_split :
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
          (fun s' => actionTV (π h s') (π' h s')) +
        (∑ h' : Fin H, if H - rem ≤ h'.1 then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
            (fun s' => actionTV (π h' s') (π' h' s')) else 0) =
        ∑ h' : Fin H, if h.1 ≤ h'.1 then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
            (fun s' => actionTV (π h' s') (π' h' s')) else 0 := by
      have hterm : ∀ h' : Fin H,
          (if h.1 ≤ h'.1 then
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
              (fun s' => actionTV (π h' s') (π' h' s')) else 0) =
          (if h' = h then
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
              (fun s' => actionTV (π h' s') (π' h' s')) else 0) +
          (if H - rem ≤ h'.1 then
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
              (fun s' => actionTV (π h' s') (π' h' s')) else 0) := by
        intro h'
        by_cases heq : h' = h
        · subst heq
          have hnot : ¬ H - rem ≤ h.1 := by dsimp [h]; omega
          simp [hnot]
        · have hne : h'.1 ≠ h.1 := fun hc => heq (Fin.ext hc)
          by_cases hle' : h.1 ≤ h'.1
          · have hge : H - rem ≤ h'.1 := by dsimp [h] at *; omega
            simp [heq, hle', hge]
          · have hge : ¬ H - rem ≤ h'.1 := by dsimp [h] at *; omega
            simp [heq, hle', hge]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    have htri := abs_add_le
      (∑ a : Fin A, π h s a * Qval M r π h s a - ∑ a : Fin A, π' h s a * Qval M r π h s a)
      (∑ a : Fin A, π' h s a * (Qval M r π h s a - Qval M r π' h s a))
    rw [← hsum_split, mul_add]
    linarith

theorem Qval_sub_le_suffix_tv {S A H : ℕ} (hS : 1 ≤ S) (M : TabularMDP S A H)
    {π π' : MarkovPolicy S A H} (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π')
    (h : Fin H) (s : Fin S) (a : Fin A) :
    |Qval M (fun _ s a => M.meanReward s a) π h s a -
      Qval M (fun _ s a => M.meanReward s a) π' h s a| ≤
    ((H - (h.1 + 1) : ℕ) : ℝ) * ∑ h' : Fin H,
      if h.1 < h'.1 then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
          (fun s' => actionTV (π h' s') (π' h' s'))
      else 0 := by
  unfold Qval
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hrew : ∀ h' : Fin H, (h.1 + 1 ≤ h'.1) ↔ (h.1 < h'.1) := fun h' => Nat.succ_le_iff
  simp_rw [← hrew]
  calc
    |∑ s' : Fin S, (M.trans s a s' * Vval M (fun _ s a => M.meanReward s a) π (h.1 + 1) s' -
        M.trans s a s' * Vval M (fun _ s a => M.meanReward s a) π' (h.1 + 1) s')|
        ≤ ∑ s' : Fin S, M.trans s a s' *
            |Vval M (fun _ s a => M.meanReward s a) π (h.1 + 1) s' -
              Vval M (fun _ s a => M.meanReward s a) π' (h.1 + 1) s'| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun s' _ => ?_))
      rw [← mul_sub, abs_mul, abs_of_nonneg (M.trans_nonneg s a s')]
    _ ≤ ∑ s' : Fin S, M.trans s a s' *
        (((H - (h.1 + 1) : ℕ) : ℝ) * ∑ h' : Fin H,
          if h.1 + 1 ≤ h'.1 then
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hS⟩⟩)
              (fun s' => actionTV (π h' s') (π' h' s'))
          else 0) :=
      Finset.sum_le_sum (fun s' _ =>
        mul_le_mul_of_nonneg_left (Vval_sub_le_suffix_tv hS M hπ hπ' (h.1 + 1) h.2 s')
          (M.trans_nonneg s a s'))
    _ = ((H - (h.1 + 1) : ℕ) : ℝ) * _ := by rw [← Finset.sum_mul, M.trans_sum, one_mul]

-- Lemma 4(2): Conditional expectation TV bound on finite spaces
theorem condExp_sub_le_tv {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    (hν1 : ∑ ω : Ω, ν ω = 1)
    (E : Finset Ω) {Z : Ω → ℝ} {B q : ℝ}
    (hZ : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ B) (hμE : 0 < ∑ ω ∈ E, μ ω)
    (hq : 0 < q) (hνE : q ≤ ∑ ω ∈ E, ν ω) :
    |(∑ ω ∈ E, μ ω * Z ω) / (∑ ω ∈ E, μ ω) - (∑ ω ∈ E, ν ω * Z ω) / (∑ ω ∈ E, ν ω)| ≤
      2 * B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|) / q := by
  classical
  let pμ := ∑ ω ∈ E, μ ω
  let pν := ∑ ω ∈ E, ν ω
  have hpν : 0 < pν := lt_of_lt_of_le hq hνE
  let eμ := (∑ ω ∈ E, μ ω * Z ω) / pμ
  have heμ_nn : 0 ≤ eμ :=
    div_nonneg (Finset.sum_nonneg (fun ω _ => mul_nonneg (hμ0 ω) (hZ ω).1)) (le_of_lt hμE)
  have heμ_le : eμ ≤ B := by
    rw [div_le_iff₀ hμE]
    calc
      ∑ ω ∈ E, μ ω * Z ω ≤ ∑ ω ∈ E, μ ω * B :=
        Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hZ ω).2 (hμ0 ω))
      _ = B * pμ := by rw [← Finset.sum_mul]; ring
  have hdecomp :
      eμ - (∑ ω ∈ E, ν ω * Z ω) / pν =
        ((∑ ω ∈ E, μ ω * Z ω - ∑ ω ∈ E, ν ω * Z ω) + eμ * (pν - pμ)) / pν := by
    dsimp only [eμ]
    field_simp [ne_of_gt hμE, ne_of_gt hpν]
    dsimp only [pμ, pν]
    field_simp [ne_of_gt hμE, ne_of_gt hpν]
    ring
  rw [show (∑ ω ∈ E, μ ω * Z ω) / (∑ ω ∈ E, μ ω) - (∑ ω ∈ E, ν ω * Z ω) / (∑ ω ∈ E, ν ω) =
      eμ - (∑ ω ∈ E, ν ω * Z ω) / pν from rfl, hdecomp, abs_div, abs_of_pos hpν]
  have h1 : |∑ ω ∈ E, μ ω * Z ω - ∑ ω ∈ E, ν ω * Z ω| ≤ B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|) := by
    let Z' : Ω → ℝ := fun ω => if ω ∈ E then Z ω else 0
    have hZ' : ∀ ω, 0 ≤ Z' ω ∧ Z' ω ≤ B := by
      intro ω
      dsimp only [Z']
      split_ifs
      · exact hZ ω
      · exact ⟨le_rfl, le_trans heμ_nn heμ_le⟩
    have hrew1 : ∑ ω ∈ E, μ ω * Z ω = ∑ ω : Ω, μ ω * Z' ω := by
      calc
        ∑ ω ∈ E, μ ω * Z ω = ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E), μ ω * Z ω := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ ω : Ω, if ω ∈ E then μ ω * Z ω else 0 := Finset.sum_filter _ _
        _ = ∑ ω : Ω, μ ω * Z' ω := Finset.sum_congr rfl (fun ω _ => by dsimp only [Z']; split_ifs <;> ring)
    have hrew2 : ∑ ω ∈ E, ν ω * Z ω = ∑ ω : Ω, ν ω * Z' ω := by
      calc
        ∑ ω ∈ E, ν ω * Z ω = ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ E), ν ω * Z ω := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ ω : Ω, if ω ∈ E then ν ω * Z ω else 0 := Finset.sum_filter _ _
        _ = ∑ ω : Ω, ν ω * Z' ω := Finset.sum_congr rfl (fun ω _ => by dsimp only [Z']; split_ifs <;> ring)
    rw [hrew1, hrew2]
    exact abs_sum_mul_sub_le_tv hμ1 hν1 hZ'
  have h2 : |eμ * (pν - pμ)| ≤ B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|) := by
    rw [abs_mul, abs_of_nonneg heμ_nn, abs_sub_comm]
    exact mul_le_mul heμ_le (abs_sum_event_sub_le_tv hμ1 hν1 E) (abs_nonneg _)
      (le_trans heμ_nn heμ_le)
  have hnum : |(∑ ω ∈ E, μ ω * Z ω - ∑ ω ∈ E, ν ω * Z ω) + eμ * (pν - pμ)| ≤
      2 * B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|) := by
    have htri := abs_add_le (∑ ω ∈ E, μ ω * Z ω - ∑ ω ∈ E, ν ω * Z ω) (eμ * (pν - pμ))
    linarith
  calc
    |(∑ ω ∈ E, μ ω * Z ω - ∑ ω ∈ E, ν ω * Z ω) + eμ * (pν - pμ)| / pν
        ≤ (2 * B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|)) / pν :=
      div_le_div_of_nonneg_right hnum (le_of_lt hpν)
    _ ≤ (2 * B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|)) / q := by
      have hnum_nn : 0 ≤ 2 * B * ((1 / 2) * ∑ ω : Ω, |μ ω - ν ω|) :=
        mul_nonneg (mul_nonneg (by norm_num) (le_trans heμ_nn heμ_le))
          (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
      exact div_le_div_of_nonneg_left hnum_nn hq hνE

-- Lemma 4(3): Performance Difference Lemma
theorem performance_difference {S A H : ℕ} (M : TabularMDP S A H)
    {π π' : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    expectedReturn M π - expectedReturn M π' =
      ∑ h : Fin H, ∑ s : Fin S, stateOcc M π h s *
        ∑ a : Fin A, π h s a *
          (Qval M (fun _ s a => M.meanReward s a) π' h s a -
            Vval M (fun _ s a => M.meanReward s a) π' h.1 s) := by
  let r : Fin H → Fin S → Fin A → ℝ := fun _ s a => M.meanReward s a
  let adv : Fin H → Fin S → Fin A → ℝ := fun h s a => Qval M r π' h s a - Vval M r π' h.1 s
  have hV_eq : ∀ (k : ℕ), k ≤ H → ∀ (s : Fin S),
      Vval M adv π k s = Vval M r π k s - Vval M r π' k s := by
    suffices hrem : ∀ (rem : ℕ), rem ≤ H → ∀ s : Fin S,
        Vval M adv π (H - rem) s = Vval M r π (H - rem) s - Vval M r π' (H - rem) s by
      intro k hk s
      have := hrem (H - k) (by omega) s
      rwa [show H - (H - k) = k by omega] at this
    intro rem
    induction rem with
    | zero => intro _ s; simp [Vval_H]
    | succ rem ih =>
      intro hle s
      let h : Fin H := ⟨H - (rem + 1), by omega⟩
      have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
      rw [show H - (rem + 1) = h.1 from rfl, Vval_eq_sum_Qval, Vval_eq_sum_Qval]
      have hterm : ∀ a : Fin A,
          Qval M adv π h s a = Qval M r π h s a - Vval M r π' h.1 s := by
        intro a
        unfold Qval
        rw [hstep]
        simp_rw [ih (by omega), mul_sub, Finset.sum_sub_distrib]
        dsimp only [adv]
        unfold Qval
        rw [hstep]
        ring
      simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.2, one_mul]
  rw [← Vval_zero_eq_sum_stateOcc M adv hπ]
  exact (hV_eq 0 (Nat.zero_le H) M.start).symm

-- Section 9: General Concentration Engine (Hoeffding, Hitting Bound, Prefix/Disjoint Kernels, Sequential Supermartingale)

-- 9.1 Single-batch Hoeffding inequality via Mathlib SubGaussian
theorem batchRecMeasure_avg_dev_le {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) {B : ℕ} (hB : 1 ≤ B)
    {f : Traj S A H × ℝ → ℝ} (hf_meas : Measurable f) {lo hi : ℝ} (hlohi : lo < hi)
    (hf_bd : ∀ τ y, y ∈ Set.Icc (0 : ℝ) (H : ℝ) → f (τ, y) ∈ Set.Icc lo hi)
    {t : ℝ} (ht : 0 ≤ t) :
    (batchRecMeasure M π B).real
      {bRec : BatchRec S A H |
        t < |(∑ i : Fin bRec.1, f (bRec.2.1 i, bRec.2.2 i)) / (bRec.1 : ℝ) -
          ∫ ep, f ep ∂(episodeMeasure M π)|} ≤
      2 * Real.exp (-2 * (B : ℝ) * t ^ 2 / (hi - lo) ^ 2) := by
  haveI : IsProbabilityMeasure (episodeMeasure M π) := isProbabilityMeasure_episodeMeasure M hπ
  let μep := episodeMeasure M π
  let μpi := Measure.pi (fun _ : Fin B => μep)
  let m := ∫ ep, f ep ∂μep
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  let S_bad : Set (BatchRec S A H) :=
    {bRec : BatchRec S A H |
      t < |(∑ i : Fin bRec.1, f (bRec.2.1 i, bRec.2.2 i)) / (bRec.1 : ℝ) - m|}
  have hS_ms : MeasurableSet S_bad := by
    rw [measurableSet_sigma_iff]
    intro B'
    have hfn : Measurable (fun p : (Fin B' → Traj S A H) × (Fin B' → ℝ) =>
        |(∑ i : Fin B', f (p.1 i, p.2 i)) / (B' : ℝ) - m|) := by
      refine continuous_abs.measurable.comp (((Finset.measurable_sum Finset.univ (fun i _ =>
        hf_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)))).div_const _).sub measurable_const)
    exact hfn measurableSet_Ioi
  unfold batchRecMeasure
  rw [Measure.real, Measure.map_apply (measurable_batchRecOfEps B) hS_ms]
  let X : Fin B → (Fin B → Traj S A H × ℝ) → ℝ := fun i eps => f (eps i) - m
  have hpre : (batchRecOfEps B ⁻¹' S_bad) ⊆
      {eps : Fin B → Traj S A H × ℝ | (B : ℝ) * t ≤ ∑ i : Fin B, X i eps} ∪
      {eps : Fin B → Traj S A H × ℝ | (B : ℝ) * t ≤ ∑ i : Fin B, (-X i eps)} := by
    intro eps heps
    simp only [Set.mem_preimage, S_bad, Set.mem_setOf_eq, batchRecOfEps] at heps
    have hsum_eq : (∑ i : Fin B, f (eps i)) / (B : ℝ) - m =
        (∑ i : Fin B, X i eps) / (B : ℝ) := by
      dsimp only [X]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ m (ne_of_gt hBpos)]
    rw [hsum_eq, abs_div, abs_of_pos hBpos, lt_div_iff₀ hBpos, mul_comm] at heps
    rcases le_or_gt 0 (∑ i : Fin B, X i eps) with hge | hlt
    · left
      rw [abs_of_nonneg hge] at heps
      exact le_of_lt heps
    · right
      rw [abs_of_neg hlt] at heps
      simp only [Set.mem_setOf_eq, Finset.sum_neg_distrib]
      exact le_of_lt heps
  have hsubG_pos : ∀ i : Fin B, ProbabilityTheory.HasSubgaussianMGF (X i) ((‖hi - lo‖₊ / 2) ^ 2) μpi := by
    intro i
    have hbase : ProbabilityTheory.HasSubgaussianMGF (fun ep => f ep - m) ((‖hi - lo‖₊ / 2) ^ 2) μep := by
      refine ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hf_meas.aemeasurable ?_
      filter_upwards [ae_episodeMeasure_return_mem_Icc M π] with ep hep
      exact hf_bd ep.1 ep.2 hep
    have hmp := measurePreserving_eval (fun _ : Fin B => μep) i
    have hcomp : ProbabilityTheory.HasSubgaussianMGF ((fun ep => f ep - m) ∘ Function.eval i)
        ((‖hi - lo‖₊ / 2) ^ 2) μpi := by
      have h1 := ProbabilityTheory.HasSubgaussianMGF.of_map (μ := μpi)
        (measurable_pi_apply i).aemeasurable (by rwa [hmp.map_eq])
      exact h1
    exact hcomp
  have hsubG_neg : ∀ i : Fin B, ProbabilityTheory.HasSubgaussianMGF (fun eps => -X i eps)
      ((‖hi - lo‖₊ / 2) ^ 2) μpi := fun i => (hsubG_pos i).neg
  have hind_pos : ProbabilityTheory.iIndepFun X μpi :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ep => f ep - m)
      (fun _ => (hf_meas.sub measurable_const).aemeasurable)
  have hind_neg : ProbabilityTheory.iIndepFun (fun i eps => -X i eps) μpi :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ep => -(f ep - m))
      (fun _ => (hf_meas.sub measurable_const).neg.aemeasurable)
  have htail_pos := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hind_pos (s := Finset.univ) (c := fun _ => (‖hi - lo‖₊ / 2) ^ 2)
    (fun i _ => hsubG_pos i) (mul_nonneg (le_of_lt hBpos) ht)
  have htail_neg := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hind_neg (s := Finset.univ) (c := fun _ => (‖hi - lo‖₊ / 2) ^ 2)
    (fun i _ => hsubG_neg i) (mul_nonneg (le_of_lt hBpos) ht)
  have hexp_eq :
      -((B : ℝ) * t) ^ 2 / (2 * ((∑ i : Fin B, (fun _ : Fin B => ((‖hi - lo‖₊ / 2) ^ 2 : ℝ≥0)) i : ℝ≥0) : ℝ)) =
      -2 * (B : ℝ) * t ^ 2 / (hi - lo) ^ 2 := by
    have hdiff_pos : 0 < hi - lo := sub_pos.mpr hlohi
    have hnn : (‖hi - lo‖₊ : ℝ) = hi - lo := by
      simp [Real.norm_eq_abs, abs_of_pos hdiff_pos]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hnn]
    field_simp [ne_of_gt hBpos, ne_of_gt hdiff_pos]
  rw [hexp_eq] at htail_pos htail_neg
  have hle_union : μpi.real (batchRecOfEps B ⁻¹' S_bad) ≤
      μpi.real {eps | (B : ℝ) * t ≤ ∑ i : Fin B, X i eps} +
      μpi.real {eps | (B : ℝ) * t ≤ ∑ i : Fin B, (-X i eps)} :=
    le_trans (measureReal_mono hpre) (measureReal_union_le _ _)
  change μpi.real (batchRecOfEps B ⁻¹' S_bad) ≤ _
  linarith

-- 9.2 Single-batch geometric hitting failure bound
theorem batchRecMeasure_miss_event_le {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) (B : ℕ)
    (E : Traj S A H → Prop) [DecidablePred E] {p : ℝ}
    (hp : p ≤ ∑ τ : Traj S A H, if E τ then trajProb M π τ else 0) :
    (batchRecMeasure M π B).real {bRec : BatchRec S A H | ∀ i : Fin bRec.1, ¬ E (bRec.2.1 i)} ≤
      Real.exp (-p * (B : ℝ)) := by
  haveI : IsProbabilityMeasure (episodeMeasure M π) := isProbabilityMeasure_episodeMeasure M hπ
  let S_miss : Set (BatchRec S A H) :=
    {bRec : BatchRec S A H | ∀ i : Fin bRec.1, ¬ E (bRec.2.1 i)}
  have hS_ms : MeasurableSet S_miss := by
    rw [measurableSet_sigma_iff]
    intro B'
    have heq : Sigma.mk B' ⁻¹' S_miss =
        ⋂ i : Fin B', ((fun p : (Fin B' → Traj S A H) × (Fin B' → ℝ) => p.1 i) ⁻¹' {τ | ¬ E τ}) := by
      ext p; simp [S_miss]
    rw [heq]
    exact MeasurableSet.iInter (fun i => ((measurable_pi_apply i).comp measurable_fst) (.of_discrete))
  unfold batchRecMeasure
  rw [Measure.real, Measure.map_apply (measurable_batchRecOfEps B) hS_ms]
  have hpre : batchRecOfEps B ⁻¹' S_miss = Set.univ.pi (fun _ : Fin B => {ep : Traj S A H × ℝ | ¬ E ep.1}) := by
    ext eps; simp [S_miss, batchRecOfEps]
  rw [hpre, Measure.pi_pi]
  have hsingle : episodeMeasure M π {ep : Traj S A H × ℝ | ¬ E ep.1} =
      ENNReal.ofReal (1 - ∑ τ : Traj S A H, if E τ then trajProb M π τ else 0) := by
    unfold episodeMeasure
    rw [Measure.finset_sum_apply]
    have hterm : ∀ τ : Traj S A H,
        (ENNReal.ofReal (trajProb M π τ) • Measure.map (fun y => (τ, y)) (epReturnLaw M τ))
          {ep : Traj S A H × ℝ | ¬ E ep.1} =
        ENNReal.ofReal (if ¬ E τ then trajProb M π τ else 0) := by
      intro τ
      have hms : MeasurableSet {ep : Traj S A H × ℝ | ¬ E ep.1} :=
        measurable_fst (t := {τ' | ¬ E τ'}) (.of_discrete)
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (measurableEmbedding_prodMk_left τ).measurable hms]
      by_cases hE : E τ
      · have hempty : (fun y : ℝ => (τ, y)) ⁻¹' {ep : Traj S A H × ℝ | ¬ E ep.1} = ∅ := by
          ext y; simp [hE]
        simp [hE, hempty]
      · have huniv : (fun y : ℝ => (τ, y)) ⁻¹' {ep : Traj S A H × ℝ | ¬ E ep.1} = Set.univ := by
          ext y; simp [hE]
        simp [hE, huniv]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => by by_cases hE : E τ <;> simp [hE, trajProb_nonneg M hπ τ])]
    congr 1
    have hpart : (∑ τ : Traj S A H, if E τ then trajProb M π τ else 0) +
        (∑ τ : Traj S A H, if ¬ E τ then trajProb M π τ else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← trajProb_sum_one M hπ]
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hE : E τ <;> simp [hE]
    linarith
  simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1mp_nn : 0 ≤ 1 - ∑ τ : Traj S A H, if E τ then trajProb M π τ else 0 := by
    have hle1 : ∑ τ : Traj S A H, (if E τ then trajProb M π τ else 0) ≤ 1 := by
      rw [← trajProb_sum_one M hπ]
      exact Finset.sum_le_sum (fun τ _ => by split_ifs; exact le_rfl; exact trajProb_nonneg M hπ τ)
    linarith
  rw [← ENNReal.ofReal_pow h1mp_nn, ENNReal.toReal_ofReal (pow_nonneg h1mp_nn B)]
  have hle_exp : 1 - ∑ τ : Traj S A H, (if E τ then trajProb M π τ else 0) ≤ Real.exp (-p) := by
    calc
      1 - ∑ τ : Traj S A H, (if E τ then trajProb M π τ else 0) ≤ 1 - p := by linarith
      _ = -p + 1 := by ring
      _ ≤ Real.exp (-p) := Real.add_one_le_exp (-p)
  calc
    (1 - ∑ τ : Traj S A H, if E τ then trajProb M π τ else 0) ^ B
        ≤ (Real.exp (-p)) ^ B := pow_le_pow_left₀ h1mp_nn hle_exp B
    _ = Real.exp (-p * (B : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

-- 9.3 Multi-batch prefix stability, single-step bad event bound, and disjoint stopping-time union bound
lemma runMeasure_prefix_stable {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) {m : ℕ} {s : Set (FullTranscript S A H)}
    (hs : MeasurableSet s) (hpref : ∀ tr, tr ∈ s ↔ tr.take m ∈ s) :
    ∀ N : ℕ, m ≤ N → runMeasure rule M ε N s = runMeasure rule M ε m s := by
  have hlen_or_stop : ∀ k : ℕ,
      ∀ᵐ tr ∂(runMeasure rule M ε k),
        tr.length = k ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop := by
    have hstop_ms : MeasurableSet {tr : FullTranscript S A H |
        rule.decide S A H M.start ε (stripReturns tr) = .stop} :=
      measurable_stripReturns (t := {ph : PathHistory S A H |
        rule.decide S A H M.start ε ph = .stop}) (.of_discrete)
    intro k
    induction k with
    | zero =>
      unfold runMeasure
      have hms : MeasurableSet {tr : FullTranscript S A H |
          tr.length = 0 ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop} :=
        (measurable_list_length (measurableSet_singleton 0)).union hstop_ms
      rw [ae_dirac_iff hms]; left; rfl
    | succ k ih =>
      have hms : MeasurableSet {tr : FullTranscript S A H |
          tr.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop} :=
        (measurable_list_length (measurableSet_singleton (k + 1))).union hstop_ms
      unfold runMeasure
      rw [ae_iff]
      change ((runMeasure rule M ε k).bind (stepKernel rule M ε))
        {tr : FullTranscript S A H |
          tr.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop}ᶜ = 0
      rw [Measure.bind_apply hms.compl (measurable_stepKernel hA rule M ε).aemeasurable]
      have hae : ∀ᵐ tr ∂(runMeasure rule M ε k),
          stepKernel rule M ε tr {tr' : FullTranscript S A H |
            tr'.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr') = .stop}ᶜ = 0 := by
        filter_upwards [ih] with tr htr
        unfold stepKernel
        cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
        | stop => simp [Measure.dirac_apply' _ hms.compl, hdec]
        | run b η B =>
          have hlen : tr.length = k := by
            rcases htr with hlen | hst
            · exact hlen
            · rw [hdec] at hst; cases hst
          have hm1 : Measurable (fun rec : BatchRec S A H => tr ++ [rec]) :=
            measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_apply hm1 hms.compl]
          have hempty : (fun rec : BatchRec S A H => tr ++ [rec]) ⁻¹'
              {tr' : FullTranscript S A H |
                tr'.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr') = .stop}ᶜ = ∅ := by
            ext rec; simp [hlen]
          rw [hempty, measure_empty]
      rw [lintegral_congr_ae hae, lintegral_zero]
  intro N hN
  induction N with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hN
    subst hm0; rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hN with rfl | hlt
    · rfl
    · have hle : m ≤ N := Nat.lt_succ_iff.mp hlt
      rw [← ih hle]
      conv_lhs => unfold runMeasure
      rw [Measure.bind_apply hs (measurable_stepKernel hA rule M ε).aemeasurable]
      have hae : ∀ᵐ tr ∂(runMeasure rule M ε N),
          stepKernel rule M ε tr s = s.indicator 1 tr := by
        filter_upwards [hlen_or_stop N] with tr htr
        unfold stepKernel
        cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
        | stop =>
          rw [Measure.dirac_apply' _ hs]
        | run b η B =>
          have hlen : tr.length = N := by
            rcases htr with hlen | hst
            · exact hlen
            · rw [hdec] at hst; cases hst
          have hm1 : Measurable (fun rec : BatchRec S A H => tr ++ [rec]) :=
            measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
          haveI : IsProbabilityMeasure (batchRecMeasure M (softmaxPolicy (currentLogits rule M.start ε tr)) B) :=
            isProbabilityMeasure_batchRecMeasure M (softmaxPolicy_valid hA _) B
          rw [Measure.map_apply hm1 hs]
          classical
          have hpre : (fun rec : BatchRec S A H => tr ++ [rec]) ⁻¹' s =
              if tr ∈ s then Set.univ else ∅ := by
            ext rec
            simp only [Set.mem_preimage]
            rw [hpref (tr ++ [rec]), List.take_append_of_le_length (by omega), ← hpref tr]
            split_ifs with hmem <;> simp [hmem]
          rw [hpre]
          by_cases hmem : tr ∈ s
          · simp [hmem]
          · simp [hmem]
      rw [lintegral_congr_ae hae, lintegral_indicator_one hs]

lemma runMeasure_step_bound {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) {N k : ℕ} (hkN : k < N)
    {Bad : Set (FullTranscript S A H)} (hBad_ms : MeasurableSet Bad)
    (hBad_pref : ∀ tr, tr ∈ Bad ↔ tr.take (k + 1) ∈ Bad)
    {Active : Set (FullTranscript S A H)} (hAct_ms : MeasurableSet Active)
    (hAct_pref : ∀ tr, tr ∈ Active ↔ tr.take k ∈ Active)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ tr : FullTranscript S A H, allReturnsValid tr →
      stepKernel rule M ε tr Bad ≤ ENNReal.ofReal δ * Active.indicator 1 tr) :
    (runMeasure rule M ε N).real Bad ≤ δ * (runMeasure rule M ε N).real Active := by
  haveI := isProbabilityMeasure_runMeasure hA rule M ε N
  haveI := isProbabilityMeasure_runMeasure hA rule M ε k
  rw [Measure.real, Measure.real,
    runMeasure_prefix_stable hA rule M ε hBad_ms hBad_pref N hkN,
    runMeasure_prefix_stable hA rule M ε hAct_ms hAct_pref N (Nat.le_of_lt hkN)]
  conv_lhs => unfold runMeasure
  rw [Measure.bind_apply hBad_ms (measurable_stepKernel hA rule M ε).aemeasurable]
  have hle : ∫⁻ tr, stepKernel rule M ε tr Bad ∂(runMeasure rule M ε k) ≤
      ENNReal.ofReal δ * runMeasure rule M ε k Active := by
    calc
      ∫⁻ tr, stepKernel rule M ε tr Bad ∂(runMeasure rule M ε k)
          ≤ ∫⁻ tr, ENNReal.ofReal δ * Active.indicator 1 tr ∂(runMeasure rule M ε k) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_runMeasure_allReturnsValid hA rule M ε k] with tr htr
        exact hstep tr htr
      _ = ENNReal.ofReal δ * ∫⁻ tr, Active.indicator 1 tr ∂(runMeasure rule M ε k) :=
        lintegral_const_mul _ (measurable_const.indicator hAct_ms)
      _ = ENNReal.ofReal δ * runMeasure rule M ε k Active := by
        rw [lintegral_indicator_one hAct_ms]
  have hne_top : ENNReal.ofReal δ * runMeasure rule M ε k Active ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  calc
    (∫⁻ tr, stepKernel rule M ε tr Bad ∂(runMeasure rule M ε k)).toReal
        ≤ (ENNReal.ofReal δ * runMeasure rule M ε k Active).toReal :=
      ENNReal.toReal_mono hne_top hle
    _ = δ * (runMeasure rule M ε k Active).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ]

lemma runMeasure_disjoint_union_bound {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) (N : ℕ)
    (Bad : Fin N → Set (FullTranscript S A H))
    (Active : Fin N → Set (FullTranscript S A H))
    (hBad_ms : ∀ k : Fin N, MeasurableSet (Bad k))
    (hBad_pref : ∀ k : Fin N, ∀ tr, tr ∈ Bad k ↔ tr.take (k.1 + 1) ∈ Bad k)
    (hAct_ms : ∀ k : Fin N, MeasurableSet (Active k))
    (hAct_pref : ∀ k : Fin N, ∀ tr, tr ∈ Active k ↔ tr.take k.1 ∈ Active k)
    (hdisj : Pairwise (fun k₁ k₂ : Fin N => Disjoint (Active k₁) (Active k₂)))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ k : Fin N, ∀ tr : FullTranscript S A H, allReturnsValid tr →
      stepKernel rule M ε tr (Bad k) ≤ ENNReal.ofReal δ * (Active k).indicator 1 tr) :
    (runMeasure rule M ε N).real (⋃ k : Fin N, Bad k) ≤ δ := by
  haveI := isProbabilityMeasure_runMeasure hA rule M ε N
  let μ := runMeasure rule M ε N
  have hunion : μ.real (⋃ k : Fin N, Bad k) ≤ ∑ k : Fin N, μ.real (Bad k) := by
    have h1 := measure_iUnion_fintype_le μ Bad
    have hfin : ∑ k : Fin N, μ (Bad k) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun k _ => measure_ne_top μ (Bad k))
    calc
      (μ (⋃ k : Fin N, Bad k)).toReal ≤ (∑ k : Fin N, μ (Bad k)).toReal :=
        ENNReal.toReal_mono hfin h1
      _ = ∑ k : Fin N, (μ (Bad k)).toReal :=
        ENNReal.toReal_sum (fun k _ => measure_ne_top μ (Bad k))
  have hsum_act : ∑ k : Fin N, μ.real (Active k) ≤ 1 := by
    have heq : μ (⋃ k : Fin N, Active k) = ∑ k : Fin N, μ (Active k) :=
      measure_iUnion hdisj hAct_ms |> fun h => by rw [h, tsum_fintype]
    have hle1 : ∑ k : Fin N, μ (Active k) ≤ 1 := by
      rw [← heq]
      exact prob_le_one
    have hfin : ∑ k : Fin N, μ (Active k) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun k _ => measure_ne_top μ (Active k))
    calc
      ∑ k : Fin N, (μ (Active k)).toReal = (∑ k : Fin N, μ (Active k)).toReal :=
        (ENNReal.toReal_sum (fun k _ => measure_ne_top μ (Active k))).symm
      _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      _ = 1 := by simp
  calc
    μ.real (⋃ k : Fin N, Bad k) ≤ ∑ k : Fin N, μ.real (Bad k) := hunion
    _ ≤ ∑ k : Fin N, δ * μ.real (Active k) :=
      Finset.sum_le_sum (fun k _ =>
        runMeasure_step_bound hA rule M ε k.2 (hBad_ms k) (hBad_pref k)
          (hAct_ms k) (hAct_pref k) hδ (hstep k))
    _ = δ * ∑ k : Fin N, μ.real (Active k) := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hsum_act hδ
    _ = δ := mul_one δ

-- 9.4 Sequential Exponential Supermartingale Bound for Capped Transition Counts (proves E_P directly!)

-- Bernoulli Hoeffding MGF scalar inequality via Mathlib's hasSubgaussianMGF_of_mem_Icc
lemma bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) :
    p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p) ≤ Real.exp (lam ^ 2 / 8) := by
  let μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ← ENNReal.ofReal_add hp0 (by linarith : 0 ≤ 1 - p)]
  have hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    simp [μ]
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
    measurable_id.aemeasurable hsupp
  have hmean : ∫ x, x ∂μ = p := by
    have hi1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi0 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [μ, integral_add_measure hi1 hi0, integral_smul_measure,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
      integral_dirac, smul_eq_mul]
    ring
  have hmgf := hsubG.mgf_le lam
  have hrhs : ((((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) * lam ^ 2 / 2 = lam ^ 2 / 8 := by
    norm_num; ring
  rw [hrhs] at hmgf
  change ProbabilityTheory.mgf (fun x => x - ∫ y, y ∂μ) μ lam ≤ Real.exp (lam ^ 2 / 8) at hmgf
  have hlhs : ProbabilityTheory.mgf (fun x => x - ∫ y, y ∂μ) μ lam =
      p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p) := by
    unfold ProbabilityTheory.mgf
    rw [hmean]
    have hi1 : Integrable (fun x : ℝ => Real.exp (lam * (x - p)))
        (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi0 : Integrable (fun x : ℝ => Real.exp (lam * (x - p)))
        (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [μ, integral_add_measure hi1 hi0, integral_smul_measure,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
      integral_dirac, smul_eq_mul]
    rw [show lam * (0 - p) = -lam * p by ring]
  rwa [hlhs] at hmgf

-- Capped (count, hits) accumulator for fixed (s, a, s') and cap m
def accumStep {S A : ℕ} (m : ℕ) (s : Fin S) (a : Fin A) (s' : Fin S)
    (ch : ℕ × ℕ) (st : Fin S) (ac : Fin A) (sn : Fin S) : ℕ × ℕ :=
  if st = s ∧ ac = a ∧ ch.1 < m then
    (ch.1 + 1, ch.2 + if sn = s' then 1 else 0)
  else ch

def accumPrefix {S A : ℕ} (m : ℕ) (s : Fin S) (a : Fin A) (s' : Fin S) (ch0 : ℕ × ℕ) :
    (k : ℕ) → PrefixTraj S A k → ℕ × ℕ
  | 0, _ => ch0
  | k + 1, τ =>
      let prev : PrefixTraj S A k :=
        ⟨fun i => τ.states i.castSucc, fun i => τ.actions i.castSucc⟩
      let chPrev := accumPrefix m s a s' ch0 k prev
      accumStep m s a s' chPrev
        (τ.states (Fin.castSucc (Fin.last k))) (τ.actions (Fin.last k)) (τ.states (Fin.last (k + 1)))

def accumTraj {S A H : ℕ} (m : ℕ) (s : Fin S) (a : Fin A) (s' : Fin S)
    (ch0 : ℕ × ℕ) (τ : Traj S A H) : ℕ × ℕ :=
  accumPrefix m s a s' ch0 H (trajToPrefix τ)

def accumBatch {S A H : ℕ} (m : ℕ) (s : Fin S) (a : Fin A) (s' : Fin S)
    (ch0 : ℕ × ℕ) (paths : List (Traj S A H)) : ℕ × ℕ :=
  paths.foldl (accumTraj m s a s') ch0

def accumHistory {S A H : ℕ} (isExp : PathHistory S A H → Bool) (m : ℕ)
    (s : Fin S) (a : Fin A) (s' : Fin S) : PathHistory S A H → ℕ × ℕ
  | [] => (0, 0)
  | hd :: tl =>
      let ph := hd :: tl
      let prev := ph.dropLast
      let paths := ph.getLast (List.cons_ne_nil hd tl)
      let chPrev := accumHistory isExp m s a s' prev
      if isExp prev = true then accumBatch m s a s' chPrev paths else chPrev
termination_by ph => ph.length
decreasing_by
  simp

lemma accumHistory_nil {S A H : ℕ} (isExp : PathHistory S A H → Bool) (m : ℕ)
    (s : Fin S) (a : Fin A) (s' : Fin S) :
    accumHistory isExp m s a s' [] = (0, 0) := by
  simp [accumHistory]

lemma accumHistory_append_singleton {S A H : ℕ} (isExp : PathHistory S A H → Bool) (m : ℕ)
    (s : Fin S) (a : Fin A) (s' : Fin S) (ph : PathHistory S A H) (paths : List (Traj S A H)) :
    accumHistory isExp m s a s' (ph ++ [paths]) =
      if isExp ph = true then accumBatch m s a s' (accumHistory isExp m s a s' ph) paths
      else accumHistory isExp m s a s' ph := by
  have hne : ph ++ [paths] ≠ [] := by simp
  conv_lhs => unfold accumHistory
  cases hlist : ph ++ [paths] with
  | nil => exact (hne hlist).elim
  | cons hd tl =>
    simp only [← hlist, List.dropLast_concat, List.getLast_concat]

def expMartVal (p lam : ℝ) (ch : ℕ × ℕ) : ℝ :=
  Real.exp (lam * ((ch.2 : ℝ) - (ch.1 : ℝ) * p) - (lam ^ 2 / 8) * (ch.1 : ℝ))

lemma expMartVal_pos (p lam : ℝ) (ch : ℕ × ℕ) : 0 < expMartVal p lam ch :=
  Real.exp_pos _

lemma sum_prefixProb_expMartVal_le {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π)
    (m : ℕ) (s : Fin S) (a : Fin A) (s' : Fin S) (lam : ℝ) (ch0 : ℕ × ℕ) :
    ∀ (k : ℕ) (hk : k ≤ H),
      ∑ τ : PrefixTraj S A k, prefixProb M π k hk τ *
        expMartVal (M.trans s a s') lam (accumPrefix m s a s' ch0 k τ) ≤
      expMartVal (M.trans s a s') lam ch0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [accumPrefix]
    rw [← Finset.sum_mul, prefixProb_sum_one M hπ 0 (Nat.zero_le H), one_mul]
  | succ k ih =>
    intro hk
    rw [← Equiv.sum_comp (prefixSnocEquiv S A k).symm, Fintype.sum_prod_type]
    have hstep : ∀ prev : PrefixTraj S A k,
        ∑ p : Fin A × Fin S,
          prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, p)) *
            expMartVal (M.trans s a s') lam
              (accumPrefix m s a s' ch0 (k + 1) ((prefixSnocEquiv S A k).symm (prev, p))) ≤
        prefixProb M π k (Nat.le_of_succ_le hk) prev *
          expMartVal (M.trans s a s') lam (accumPrefix m s a s' ch0 k prev) := by
      intro prev
      let chPrev := accumPrefix m s a s' ch0 k prev
      let st := prev.states (Fin.last k)
      rw [Fintype.sum_prod_type]
      have ha_step : ∀ ac : Fin A,
          ∑ sn : Fin S,
            prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, ac, sn)) *
              expMartVal (M.trans s a s') lam
                (accumPrefix m s a s' ch0 (k + 1) ((prefixSnocEquiv S A k).symm (prev, ac, sn))) ≤
          prefixProb M π k (Nat.le_of_succ_le hk) prev * π ⟨k, hk⟩ st ac *
            expMartVal (M.trans s a s') lam chPrev := by
        intro ac
        have hrew : ∀ sn : Fin S,
            prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, ac, sn)) *
              expMartVal (M.trans s a s') lam
                (accumPrefix m s a s' ch0 (k + 1) ((prefixSnocEquiv S A k).symm (prev, ac, sn))) =
            (prefixProb M π k (Nat.le_of_succ_le hk) prev * π ⟨k, hk⟩ st ac) *
              (M.trans st ac sn *
                expMartVal (M.trans s a s') lam (accumStep m s a s' chPrev st ac sn)) := by
          intro sn
          have hacc : accumPrefix m s a s' ch0 (k + 1) ((prefixSnocEquiv S A k).symm (prev, ac, sn)) =
              accumStep m s a s' chPrev st ac sn := by
            unfold accumPrefix
            have hprev_eq : (⟨fun i => ((prefixSnocEquiv S A k).symm (prev, ac, sn)).states i.castSucc,
                fun i => ((prefixSnocEquiv S A k).symm (prev, ac, sn)).actions i.castSucc⟩ :
                PrefixTraj S A k) = prev := by
              cases prev with | mk stp acp =>
                simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk]
                congr 1
                · funext i; exact Fin.snoc_castSucc (α := fun _ => Fin S) sn stp i
                · funext i; exact Fin.snoc_castSucc (α := fun _ => Fin A) ac acp i
            have hst_eq : ((prefixSnocEquiv S A k).symm (prev, ac, sn)).states (Fin.castSucc (Fin.last k)) = st := by
              exact Fin.snoc_castSucc (α := fun _ => Fin S) sn prev.states (Fin.last k)
            have hac_eq : ((prefixSnocEquiv S A k).symm (prev, ac, sn)).actions (Fin.last k) = ac := by
              exact Fin.snoc_last (α := fun _ => Fin A) ac prev.actions
            have hsn_eq : ((prefixSnocEquiv S A k).symm (prev, ac, sn)).states (Fin.last (k + 1)) = sn := by
              exact Fin.snoc_last (α := fun _ => Fin S) sn prev.states
            rw [hprev_eq, hst_eq, hac_eq, hsn_eq]
          rw [hacc]
          simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk, prefixProb, Fin.snoc_castSucc,
            Fin.snoc_last, st]
          ring
        simp_rw [hrew, ← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (prefixProb_nonneg M hπ k (Nat.le_of_succ_le hk) prev) (hπ.1 _ _ _))
        by_cases hcond : st = s ∧ ac = a ∧ chPrev.1 < m
        · rcases hcond with ⟨rfl, rfl, hlt⟩
          let p := M.trans st ac s'
          have hp0 : 0 ≤ p := M.trans_nonneg st ac s'
          have hp1 : p ≤ 1 := by
            rw [← M.trans_sum st ac]
            exact Finset.single_le_sum (fun x _ => M.trans_nonneg st ac x) (Finset.mem_univ s')
          have hfac : ∀ sn : Fin S,
              expMartVal p lam (accumStep m st ac s' chPrev st ac sn) =
              expMartVal p lam chPrev *
                (Real.exp (lam * ((if sn = s' then (1 : ℝ) else 0) - p)) * Real.exp (-(lam ^ 2 / 8))) := by
            intro sn
            have hstep_eq : accumStep m st ac s' chPrev st ac sn =
                (chPrev.1 + 1, chPrev.2 + if sn = s' then 1 else 0) :=
              if_pos ⟨rfl, rfl, hlt⟩
            rw [hstep_eq]
            unfold expMartVal
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            split_ifs <;> push_cast <;> ring
          change ∑ sn : Fin S, M.trans st ac sn *
              expMartVal p lam (accumStep m st ac s' chPrev st ac sn) ≤ expMartVal p lam chPrev
          simp_rw [hfac]
          have hsum_split :
              ∑ sn : Fin S, M.trans st ac sn * (expMartVal p lam chPrev *
                (Real.exp (lam * ((if sn = s' then (1 : ℝ) else 0) - p)) * Real.exp (-(lam ^ 2 / 8)))) =
              expMartVal p lam chPrev * Real.exp (-(lam ^ 2 / 8)) *
                (p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p)) := by
            have h1 : ∀ sn : Fin S,
                M.trans st ac sn * (expMartVal p lam chPrev *
                  (Real.exp (lam * ((if sn = s' then (1 : ℝ) else 0) - p)) * Real.exp (-(lam ^ 2 / 8)))) =
                (expMartVal p lam chPrev * Real.exp (-(lam ^ 2 / 8))) *
                  (if sn = s' then M.trans st ac sn * Real.exp (lam * (1 - p))
                   else M.trans st ac sn * Real.exp (-lam * p)) := by
              intro sn
              split_ifs
              · ring
              · rw [show lam * (0 - p) = -lam * p by ring]; ring
            simp_rw [h1, ← Finset.mul_sum]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')]
            simp only [↓reduceIte]
            have herase : ∑ sn ∈ Finset.univ.erase s',
                (if sn = s' then M.trans st ac sn * Real.exp (lam * (1 - p))
                 else M.trans st ac sn * Real.exp (-lam * p)) =
                (1 - p) * Real.exp (-lam * p) := by
              have hne : ∀ sn ∈ Finset.univ.erase s',
                  (if sn = s' then M.trans st ac sn * Real.exp (lam * (1 - p))
                   else M.trans st ac sn * Real.exp (-lam * p)) =
                  M.trans st ac sn * Real.exp (-lam * p) := by
                intro sn hsn
                simp [Finset.ne_of_mem_erase hsn]
              rw [Finset.sum_congr rfl hne, ← Finset.sum_mul]
              congr 1
              have htot := Finset.add_sum_erase Finset.univ (M.trans st ac) (Finset.mem_univ s')
              rw [M.trans_sum st ac] at htot
              linarith
            rw [herase]
          rw [hsum_split]
          have hbern := bernoulli_mgf_le hp0 hp1 lam
          calc
            expMartVal p lam chPrev * Real.exp (-(lam ^ 2 / 8)) *
                (p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p))
                ≤ expMartVal p lam chPrev * Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam ^ 2 / 8) :=
              mul_le_mul_of_nonneg_left hbern
                (mul_nonneg (le_of_lt (expMartVal_pos p lam chPrev)) (le_of_lt (Real.exp_pos _)))
            _ = expMartVal p lam chPrev := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        · have hconst : ∀ sn : Fin S, accumStep m s a s' chPrev st ac sn = chPrev := by
            intro sn; simp [accumStep, hcond]
          simp_rw [hconst, ← Finset.sum_mul, M.trans_sum, one_mul, le_rfl]
      calc
        ∑ ac : Fin A, ∑ sn : Fin S,
            prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, ac, sn)) *
              expMartVal (M.trans s a s') lam
                (accumPrefix m s a s' ch0 (k + 1) ((prefixSnocEquiv S A k).symm (prev, ac, sn)))
            ≤ ∑ ac : Fin A,
                prefixProb M π k (Nat.le_of_succ_le hk) prev * π ⟨k, hk⟩ st ac *
                  expMartVal (M.trans s a s') lam chPrev :=
          Finset.sum_le_sum (fun ac _ => ha_step ac)
        _ = prefixProb M π k (Nat.le_of_succ_le hk) prev * expMartVal (M.trans s a s') lam chPrev := by
          have hrew2 : ∀ ac : Fin A,
              prefixProb M π k (Nat.le_of_succ_le hk) prev * π ⟨k, hk⟩ st ac *
                expMartVal (M.trans s a s') lam chPrev =
              (prefixProb M π k (Nat.le_of_succ_le hk) prev * expMartVal (M.trans s a s') lam chPrev) *
                π ⟨k, hk⟩ st ac := fun ac => by ring
          simp_rw [hrew2, ← Finset.mul_sum, hπ.2, mul_one]
    exact le_trans (Finset.sum_le_sum (fun prev _ => hstep prev)) (ih (Nat.le_of_succ_le hk))

lemma sum_batch_expMartVal_le {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π)
    (m : ℕ) (s : Fin S) (a : Fin A) (s' : Fin S) (lam : ℝ) :
    ∀ (B : ℕ) (ch0 : ℕ × ℕ),
      ∑ τv : Fin B → Traj S A H, (∏ i : Fin B, trajProb M π (τv i)) *
        expMartVal (M.trans s a s') lam (accumBatch m s a s' ch0 (List.ofFn τv)) ≤
      expMartVal (M.trans s a s') lam ch0 := by
  intro B
  induction B with
  | zero =>
    intro ch0
    simp [accumBatch]
  | succ B ih =>
    intro ch0
    let e : Traj S A H × (Fin B → Traj S A H) ≃ (Fin (B + 1) → Traj S A H) :=
      Fin.consEquiv (fun _ : Fin (B + 1) => Traj S A H)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ τ0 : Traj S A H,
        ∑ rest : Fin B → Traj S A H,
          (∏ i : Fin (B + 1), trajProb M π (e (τ0, rest) i)) *
            expMartVal (M.trans s a s') lam (accumBatch m s a s' ch0 (List.ofFn (e (τ0, rest)))) ≤
        trajProb M π τ0 * expMartVal (M.trans s a s') lam (accumTraj m s a s' ch0 τ0) := by
      intro τ0
      have hterm : ∀ rest : Fin B → Traj S A H,
          (∏ i : Fin (B + 1), trajProb M π (e (τ0, rest) i)) *
            expMartVal (M.trans s a s') lam (accumBatch m s a s' ch0 (List.ofFn (e (τ0, rest)))) =
          trajProb M π τ0 *
            ((∏ i : Fin B, trajProb M π (rest i)) *
              expMartVal (M.trans s a s') lam
                (accumBatch m s a s' (accumTraj m s a s' ch0 τ0) (List.ofFn rest))) := by
        intro rest
        have hprod : ∏ i : Fin (B + 1), trajProb M π (e (τ0, rest) i) =
            trajProb M π τ0 * ∏ i : Fin B, trajProb M π (rest i) := by
          rw [Fin.prod_univ_succ]
          simp [e]
        have hlist : List.ofFn (e (τ0, rest)) = τ0 :: List.ofFn rest := by
          rw [List.ofFn_succ]
          simp [e]
        rw [hprod, hlist]
        unfold accumBatch
        simp only [List.foldl_cons]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ih (accumTraj m s a s' ch0 τ0)) (trajProb_nonneg M hπ τ0)
    refine le_trans (Finset.sum_le_sum (fun τ0 _ => hstep τ0)) ?_
    have htraj := sum_prefixProb_expMartVal_le M hπ m s a s' lam ch0 H le_rfl
    have heq : ∑ τ : Traj S A H, trajProb M π τ * expMartVal (M.trans s a s') lam (accumTraj m s a s' ch0 τ) =
        ∑ τ : PrefixTraj S A H, prefixProb M π H le_rfl τ *
          expMartVal (M.trans s a s') lam (accumPrefix m s a s' ch0 H τ) := by
      rw [← Equiv.sum_comp (trajEquivPrefix S A H)]
      apply Finset.sum_congr rfl
      intro τ _
      rw [trajProb_eq_prefixProb]
      rfl
    rw [heq]
    exact htraj

lemma lintegral_runMeasure_expMartVal_le_one {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) (isExp : PathHistory S A H → Bool)
    (m : ℕ) (s : Fin S) (a : Fin A) (s' : Fin S) (lam : ℝ) :
    ∀ k : ℕ,
      ∫⁻ tr, ENNReal.ofReal (expMartVal (M.trans s a s') lam
        (accumHistory isExp m s a s' (stripReturns tr))) ∂(runMeasure rule M ε k) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    unfold runMeasure
    have hm : Measurable (fun tr : FullTranscript S A H =>
        ENNReal.ofReal (expMartVal (M.trans s a s') lam
          (accumHistory isExp m s a s' (stripReturns tr)))) :=
      ENNReal.measurable_ofReal.comp
        ((Measurable.of_discrete (f := fun ph => expMartVal (M.trans s a s') lam
          (accumHistory isExp m s a s' ph))).comp measurable_stripReturns)
    rw [lintegral_dirac' _ hm]
    simp [stripReturns, accumHistory_nil, expMartVal]
  | succ k ih =>
    unfold runMeasure
    have hm : Measurable (fun tr : FullTranscript S A H =>
        ENNReal.ofReal (expMartVal (M.trans s a s') lam
          (accumHistory isExp m s a s' (stripReturns tr)))) :=
      ENNReal.measurable_ofReal.comp
        ((Measurable.of_discrete (f := fun ph => expMartVal (M.trans s a s') lam
          (accumHistory isExp m s a s' ph))).comp measurable_stripReturns)
    rw [Measure.lintegral_bind (measurable_stepKernel hA rule M ε).aemeasurable hm.aemeasurable]
    refine le_trans ?_ ih
    refine lintegral_mono (fun tr => ?_)
    unfold stepKernel
    cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
    | stop =>
      rw [lintegral_dirac' _ hm]
    | run b η B =>
      have hm1 : Measurable (fun bRec : BatchRec S A H => tr ++ [bRec]) :=
        measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_map hm hm1, batchRecMeasure_eq_sum M (softmaxPolicy_valid hA _),
        lintegral_finset_sum_measure]
      have hterm : ∀ τv : Fin B → Traj S A H,
          ∫⁻ bRec, ENNReal.ofReal (expMartVal (M.trans s a s') lam
            (accumHistory isExp m s a s' (stripReturns (tr ++ [bRec]))))
            ∂(ENNReal.ofReal (∏ i : Fin B, trajProb M (softmaxPolicy (currentLogits rule M.start ε tr)) (τv i)) •
              Measure.map (fun yv : Fin B → ℝ => (⟨B, τv, yv⟩ : BatchRec S A H))
                (Measure.pi (fun i : Fin B => epReturnLaw M (τv i)))) =
          ENNReal.ofReal ((∏ i : Fin B, trajProb M (softmaxPolicy (currentLogits rule M.start ε tr)) (τv i)) *
            expMartVal (M.trans s a s') lam
              (accumHistory isExp m s a s' (stripReturns tr ++ [List.ofFn τv]))) := by
        intro τv
        have hmk : Measurable (fun yv : Fin B → ℝ => (⟨B, τv, yv⟩ : BatchRec S A H)) :=
          (measurable_sigma_mk B).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_smul_measure,
          lintegral_map (f := fun bRec : BatchRec S A H =>
            ENNReal.ofReal (expMartVal (M.trans s a s') lam
              (accumHistory isExp m s a s' (stripReturns (tr ++ [bRec]))))) (hm.comp hm1) hmk]
        have hconst : ∀ yv : Fin B → ℝ,
            stripReturns (tr ++ [⟨B, τv, yv⟩]) = stripReturns tr ++ [List.ofFn τv] := by
          intro yv; simp [stripReturns, stripBatch]
        simp_rw [hconst, lintegral_const]
        haveI : IsProbabilityMeasure (Measure.pi (fun i : Fin B => epReturnLaw M (τv i))) := inferInstance
        simp only [measure_univ, mul_one, smul_eq_mul]
        rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => trajProb_nonneg M (softmaxPolicy_valid hA _) _))]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun τv _ =>
        mul_nonneg (Finset.prod_nonneg (fun i _ => trajProb_nonneg M (softmaxPolicy_valid hA _) _))
          (le_of_lt (expMartVal_pos _ _ _)))]
      apply ENNReal.ofReal_le_ofReal
      by_cases hexp : isExp (stripReturns tr) = true
      · have hrew : ∀ τv : Fin B → Traj S A H,
            accumHistory isExp m s a s' (stripReturns tr ++ [List.ofFn τv]) =
            accumBatch m s a s' (accumHistory isExp m s a s' (stripReturns tr)) (List.ofFn τv) := by
          intro τv
          rw [accumHistory_append_singleton, if_pos hexp]
        simp_rw [hrew]
        exact sum_batch_expMartVal_le M (softmaxPolicy_valid hA _) m s a s' lam B _
      · have hrew : ∀ τv : Fin B → Traj S A H,
            accumHistory isExp m s a s' (stripReturns tr ++ [List.ofFn τv]) =
            accumHistory isExp m s a s' (stripReturns tr) := by
          intro τv
          rw [accumHistory_append_singleton, if_neg hexp]
        simp_rw [hrew, ← Finset.sum_mul]
        have hprod1 : ∑ τv : Fin B → Traj S A H,
            ∏ i : Fin B, trajProb M (softmaxPolicy (currentLogits rule M.start ε tr)) (τv i) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : Fin B) (τ : Traj S A H) =>
            trajProb M (softmaxPolicy (currentLogits rule M.start ε tr)) τ)]
          simp [trajProb_sum_one M (softmaxPolicy_valid hA _)]
        rw [hprod1, one_mul]

theorem runMeasure_trans_dev_le {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) (isExp : PathHistory S A H → Bool)
    {m : ℕ} (hm : 1 ≤ m) (s : Fin S) (a : Fin A) (s' : Fin S)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (runMeasure rule M ε k).real
      {tr : FullTranscript S A H |
        let ch := accumHistory isExp m s a s' (stripReturns tr)
        ch.1 = m ∧ t < |(ch.2 : ℝ) / (m : ℝ) - M.trans s a s'|} ≤
      2 * Real.exp (-2 * (m : ℝ) * t ^ 2) := by
  haveI := isProbabilityMeasure_runMeasure hA rule M ε k
  let μ := runMeasure rule M ε k
  let p := M.trans s a s'
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hside : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 →
      μ.real {tr : FullTranscript S A H |
        let ch := accumHistory isExp m s a s' (stripReturns tr)
        ch.1 = m ∧ (m : ℝ) * t ≤ sg * ((ch.2 : ℝ) - (m : ℝ) * p)} ≤
      Real.exp (-2 * (m : ℝ) * t ^ 2) := by
    intro sg hsg
    let lam : ℝ := sg * (4 * t)
    have hlam_sq : lam ^ 2 = 16 * t ^ 2 := by
      dsimp only [lam]
      rcases hsg with rfl | rfl <;> ring
    let f : FullTranscript S A H → ℝ≥0∞ := fun tr =>
      ENNReal.ofReal (expMartVal p lam (accumHistory isExp m s a s' (stripReturns tr)))
    have hf_meas : Measurable f :=
      ENNReal.measurable_ofReal.comp
        ((Measurable.of_discrete (f := fun ph => expMartVal p lam
          (accumHistory isExp m s a s' ph))).comp measurable_stripReturns)
    have hsub : {tr : FullTranscript S A H |
        let ch := accumHistory isExp m s a s' (stripReturns tr)
        ch.1 = m ∧ (m : ℝ) * t ≤ sg * ((ch.2 : ℝ) - (m : ℝ) * p)} ⊆
        {tr : FullTranscript S A H | ENNReal.ofReal (Real.exp (2 * (m : ℝ) * t ^ 2)) ≤ f tr} := by
      intro tr htr
      simp only [Set.mem_setOf_eq] at htr ⊢
      rcases htr with ⟨hc, hdev⟩
      dsimp only [f]
      apply ENNReal.ofReal_le_ofReal
      unfold expMartVal
      apply Real.exp_le_exp.mpr
      rw [hc, hlam_sq]
      have hmul : 4 * t * ((m : ℝ) * t) ≤ 4 * t * (sg * ((accumHistory isExp m s a s' (stripReturns tr)).2 - (m : ℝ) * p)) :=
        mul_le_mul_of_nonneg_left hdev (by linarith)
      have hl : lam * ((accumHistory isExp m s a s' (stripReturns tr)).2 - (m : ℝ) * p) =
          4 * t * (sg * ((accumHistory isExp m s a s' (stripReturns tr)).2 - (m : ℝ) * p)) := by
        dsimp only [lam]; ring
      linarith
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hf_meas.aemeasurable
      (ENNReal.ofReal (Real.exp (2 * (m : ℝ) * t ^ 2)))
    have hlint := lintegral_runMeasure_expMartVal_le_one hA rule M ε isExp m s a s' lam k
    have hmul_le : ENNReal.ofReal (Real.exp (2 * (m : ℝ) * t ^ 2)) *
        μ {tr : FullTranscript S A H |
          let ch := accumHistory isExp m s a s' (stripReturns tr)
          ch.1 = m ∧ (m : ℝ) * t ≤ sg * ((ch.2 : ℝ) - (m : ℝ) * p)} ≤ 1 := by
      calc
        ENNReal.ofReal (Real.exp (2 * (m : ℝ) * t ^ 2)) *
            μ {tr | let ch := accumHistory isExp m s a s' (stripReturns tr);
              ch.1 = m ∧ (m : ℝ) * t ≤ sg * ((ch.2 : ℝ) - (m : ℝ) * p)}
            ≤ ENNReal.ofReal (Real.exp (2 * (m : ℝ) * t ^ 2)) *
              μ {tr | ENNReal.ofReal (Real.exp (2 * (m : ℝ) * t ^ 2)) ≤ f tr} :=
          mul_le_mul_left' (measure_mono hsub) _
        _ ≤ ∫⁻ tr, f tr ∂μ := hmarkov
        _ ≤ 1 := hlint
    have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hmul_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)), ENNReal.toReal_one] at htoReal
    rw [Measure.real]
    have hpos := Real.exp_pos (2 * (m : ℝ) * t ^ 2)
    have hdiv := (le_div_iff₀' hpos).mpr htoReal
    simpa [Real.exp_neg, one_div, neg_mul] using hdiv
  have hsub : {tr : FullTranscript S A H |
      let ch := accumHistory isExp m s a s' (stripReturns tr)
      ch.1 = m ∧ t < |(ch.2 : ℝ) / (m : ℝ) - p|} ⊆
      {tr | let ch := accumHistory isExp m s a s' (stripReturns tr);
        ch.1 = m ∧ (m : ℝ) * t ≤ 1 * ((ch.2 : ℝ) - (m : ℝ) * p)} ∪
      {tr | let ch := accumHistory isExp m s a s' (stripReturns tr);
        ch.1 = m ∧ (m : ℝ) * t ≤ (-1) * ((ch.2 : ℝ) - (m : ℝ) * p)} := by
    intro tr htr
    simp only [Set.mem_setOf_eq, Set.mem_union] at htr ⊢
    rcases htr with ⟨hc, hgt⟩
    have hrew : (accumHistory isExp m s a s' (stripReturns tr)).2 / (m : ℝ) - p =
        ((accumHistory isExp m s a s' (stripReturns tr)).2 - (m : ℝ) * p) / (m : ℝ) := by
      field_simp [ne_of_gt hmpos]
    rw [hrew, abs_div, abs_of_pos hmpos, lt_div_iff₀ hmpos] at hgt
    rcases le_or_gt 0 ((accumHistory isExp m s a s' (stripReturns tr)).2 - (m : ℝ) * p) with hge | hlt
    · left
      rw [abs_of_nonneg hge] at hgt
      exact ⟨hc, by linarith⟩
    · right
      rw [abs_of_neg hlt] at hgt
      exact ⟨hc, by linarith⟩
  have h1 := hside 1 (Or.inl rfl)
  have h2 := hside (-1) (Or.inr rfl)
  have hu := le_trans (measureReal_mono (μ := μ) hsub) (measureReal_union_le _ _)
  linarith

-- Section 10: Explicit Parameter Table and All Elementary Inequalities (Section 4)

lemma exp_one_ge_163_div_60 : (163 : ℝ) / 60 ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
  have hval : ∑ i ∈ Finset.range 6, (1 : ℝ) ^ i / (i.factorial : ℝ) = 163 / 60 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  rw [Real.exp_neg] at h1
  have hpos := Real.exp_pos (1 / 2 : ℝ)
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hinv := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).mp h1
    linarith
  have hsq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]
  nlinarith

lemma log_le_of_le_exp_nat {x : ℝ} (hx : 0 < x) {n : ℕ} (hpow : x ≤ ((163 : ℝ) / 60) ^ n) :
    Real.log x ≤ (n : ℝ) := by
  have he : ((163 : ℝ) / 60) ^ n ≤ Real.exp (n : ℝ) := by
    rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_ge_163_div_60 n
  have hle : x ≤ Real.exp (n : ℝ) := le_trans hpow he
  rw [← Real.log_exp (n : ℝ)]
  exact Real.log_le_log hx hle

lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma exp_neg_quarter_ge_three_quarters : (3 : ℝ) / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
  linarith

lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h1 := exp_neg_quarter_ge_three_quarters
  rw [Real.exp_neg] at h1
  have hpos := Real.exp_pos (1 / 4 : ℝ)
  have hinv := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) hpos).mp h1
  linarith

lemma exp_fifth_le_two : Real.exp (1 / 5 : ℝ) ≤ 2 :=
  le_trans (Real.exp_le_exp.mpr (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)) exp_quarter_le_two

lemma exp_neg_002_ge_half : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 50 : ℝ)) := by
  have h := Real.add_one_le_exp (-(1 / 50 : ℝ))
  linarith

-- Exact Section 4 parameter definitions (ZERO min branches)
structure AlgoParams (S A H : ℕ) (ε : ℝ) where
  hS : 1 ≤ S
  hA : 2 ≤ A
  hH : 1 ≤ H
  hε0 : 0 < ε
  hε1 : ε < 1

namespace AlgoParams

variable {S A H : ℕ} {ε : ℝ}

def E (_ : AlgoParams S A H ε) : ℝ := 1 / ε
def delta_esc (p : AlgoParams S A H ε) : ℝ := 1 / (30 * (S : ℝ) * (H : ℝ) ^ 2 * p.E)
def eps_P (p : AlgoParams S A H ε) : ℝ := 1 / (120 * (S : ℝ) * (H : ℝ) ^ 3 * p.E)
def gamma (p : AlgoParams S A H ε) : ℝ := 1 / (120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E)
def L (p : AlgoParams S A H ε) : ℝ := Real.log (1 / p.gamma)
def gamma_min (p : AlgoParams S A H ε) : ℝ := 1 / (240 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 3 * p.E)
def eps_steer (p : AlgoParams S A H ε) : ℝ := 1 / (2400 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 4 * p.E ^ 2)
def delta_reach (p : AlgoParams S A H ε) : ℝ := 1 / (9600 * (S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ) ^ 5 * p.E ^ 2)
def delta_target (p : AlgoParams S A H ε) : ℝ := 1 / (9600 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * p.E ^ 2)

def m (p : AlgoParams S A H ε) : ℕ :=
  Nat.ceil (((S : ℝ) ^ 2 / (2 * p.eps_P ^ 2)) * Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)))

def R_max (p : AlgoParams S A H ε) : ℕ := S * A * p.m + 1

def N_exp (p : AlgoParams S A H ε) : ℕ :=
  Nat.ceil ((2 / p.delta_esc) * Real.log (30 * (p.R_max : ℝ)))

def kappa (p : AlgoParams S A H ε) : ℝ := p.delta_reach * p.delta_target / 8

def M_steer (p : AlgoParams S A H ε) : ℕ :=
  Nat.ceil (2 * Real.sqrt (A : ℝ) * (2 * p.L + 1) / p.kappa)

def K_max (p : AlgoParams S A H ε) : ℕ :=
  (p.R_max + H * S + 1) * (H * (p.M_steer + 1) + 3)

def nu_max (p : AlgoParams S A H ε) : ℝ := p.kappa / (40 * (H : ℝ) * (p.K_max : ℝ))
def eps_theta (p : AlgoParams S A H ε) : ℝ := p.nu_max / 4
def eps_conc (p : AlgoParams S A H ε) : ℝ := p.nu_max / 4
def nu (p : AlgoParams S A H ε) : ℝ := 2 * p.eps_theta + p.eps_conc

def C_scale (p : AlgoParams S A H ε) : ℕ :=
  Nat.ceil (2 * Real.sqrt 2 * (H : ℝ) * (p.K_max : ℝ) / p.eps_theta)

def eta_probe (p : AlgoParams S A H ε) : ℝ := p.eps_theta / (2 * Real.sqrt 2 * (H : ℝ) ^ 2 * (S : ℝ))

def B_occ (p : AlgoParams S A H ε) : ℕ :=
  Nat.ceil ((8 / p.delta_reach ^ 2) * Real.log (120 * (S : ℝ) * (p.K_max : ℝ)))

def B_steer (p : AlgoParams S A H ε) : ℕ :=
  Nat.ceil ((8 * (A : ℝ) / p.eps_conc ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)))

def eps_g (p : AlgoParams S A H ε) : ℝ := p.delta_esc / (80 * (A : ℝ) * (H : ℝ) * p.E)

def B_probe (p : AlgoParams S A H ε) : ℕ :=
  Nat.ceil ((2 * (H : ℝ) ^ 2 / p.eps_g ^ 2) * Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ)))

def eps_meas (p : AlgoParams S A H ε) : ℝ :=
  p.delta_esc * p.eta_probe / (2880 * (A : ℝ) ^ 2 * (H : ℝ) ^ 2 * p.E)

def tau (p : AlgoParams S A H ε) : ℝ := p.delta_esc * p.eps_meas / 4

def B_meas (p : AlgoParams S A H ε) : ℕ :=
  Nat.ceil ((1 / (2 * p.tau ^ 2)) * Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)))

-- Basic positivity and scale lemmas
lemma S_ge_one (p : AlgoParams S A H ε) : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast p.hS
lemma A_ge_two (p : AlgoParams S A H ε) : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast p.hA
lemma H_ge_one (p : AlgoParams S A H ε) : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast p.hH
lemma E_gt_one (p : AlgoParams S A H ε) : 1 < p.E := by
  unfold E; exact (one_lt_div p.hε0).mpr p.hε1
lemma S_pos (p : AlgoParams S A H ε) : (0 : ℝ) < (S : ℝ) := by linarith [p.S_ge_one]
lemma A_pos (p : AlgoParams S A H ε) : (0 : ℝ) < (A : ℝ) := by linarith [p.A_ge_two]
lemma H_pos (p : AlgoParams S A H ε) : (0 : ℝ) < (H : ℝ) := by linarith [p.H_ge_one]
lemma E_pos (p : AlgoParams S A H ε) : 0 < p.E := by linarith [p.E_gt_one]
lemma delta_esc_pos (p : AlgoParams S A H ε) : 0 < p.delta_esc := by unfold delta_esc; have := p.S_pos; have := p.H_pos; have := p.E_pos; positivity
lemma eps_P_pos (p : AlgoParams S A H ε) : 0 < p.eps_P := by unfold eps_P; have := p.S_pos; have := p.H_pos; have := p.E_pos; positivity
lemma gamma_pos (p : AlgoParams S A H ε) : 0 < p.gamma := by unfold gamma; have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; positivity
lemma gamma_min_pos (p : AlgoParams S A H ε) : 0 < p.gamma_min := by unfold gamma_min; have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; positivity
lemma eps_steer_pos (p : AlgoParams S A H ε) : 0 < p.eps_steer := by unfold eps_steer; have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; positivity
lemma delta_reach_pos (p : AlgoParams S A H ε) : 0 < p.delta_reach := by unfold delta_reach; have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; positivity
lemma delta_target_pos (p : AlgoParams S A H ε) : 0 < p.delta_target := by unfold delta_target; have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; positivity
lemma kappa_pos (p : AlgoParams S A H ε) : 0 < p.kappa := by unfold kappa; have := p.delta_reach_pos; have := p.delta_target_pos; positivity

lemma monomial_ge_one (p : AlgoParams S A H ε) (a b c d : ℕ) :
    (1 : ℝ) ≤ (S : ℝ) ^ a * (A : ℝ) ^ b * (H : ℝ) ^ c * p.E ^ d := by
  have hS : (1 : ℝ) ≤ (S : ℝ) ^ a := one_le_pow₀ p.S_ge_one
  have hA : (1 : ℝ) ≤ (A : ℝ) ^ b := one_le_pow₀ (by linarith [p.A_ge_two])
  have hH : (1 : ℝ) ≤ (H : ℝ) ^ c := one_le_pow₀ p.H_ge_one
  have hE : (1 : ℝ) ≤ p.E ^ d := one_le_pow₀ (le_of_lt p.E_gt_one)
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ a * (A : ℝ) ^ b := by nlinarith
  have h2 : (1 : ℝ) ≤ (H : ℝ) ^ c * p.E ^ d := by nlinarith
  nlinarith

lemma delta_esc_le_one (p : AlgoParams S A H ε) : p.delta_esc ≤ 1 := by
  unfold delta_esc
  rw [div_le_one (by have := p.S_pos; have := p.H_pos; have := p.E_pos; positivity)]
  have hm := p.monomial_ge_one 1 0 2 1
  simp only [pow_one, pow_zero, mul_one] at hm
  linarith

lemma SAHE_ge_one (p : AlgoParams S A H ε) : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
  simpa using p.monomial_ge_one 1 1 1 1

lemma SAHE_ge_S (p : AlgoParams S A H ε) : (S : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
  have hm := p.monomial_ge_one 0 1 1 1
  simp only [pow_zero, pow_one, one_mul] at hm
  have := mul_le_mul_of_nonneg_left hm (le_of_lt p.S_pos)
  linarith

lemma SAHE_ge_A (p : AlgoParams S A H ε) : (A : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
  have hm := p.monomial_ge_one 1 0 1 1
  simp only [pow_zero, pow_one, mul_one] at hm
  have := mul_le_mul_of_nonneg_left hm (le_of_lt p.A_pos)
  linarith

lemma SAHE_ge_H (p : AlgoParams S A H ε) : (H : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
  have hm := p.monomial_ge_one 1 1 0 1
  simp only [pow_zero, pow_one, mul_one] at hm
  have := mul_le_mul_of_nonneg_left hm (le_of_lt p.H_pos)
  linarith

lemma SAHE_ge_E (p : AlgoParams S A H ε) : p.E ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
  have hm := p.monomial_ge_one 1 1 1 0
  simp only [pow_zero, pow_one, mul_one] at hm
  have := mul_le_mul_of_nonneg_left hm (le_of_lt p.E_pos)
  linarith

lemma L_gt_one (p : AlgoParams S A H ε) : 1 < p.L := by
  unfold L gamma
  have h1 : (1 : ℝ) / (1 / (120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E)) =
      120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E := by field_simp
  rw [h1]
  have hm := p.monomial_ge_one 1 1 3 1
  simp only [pow_one] at hm
  have hbig : Real.exp 1 < 120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E := by
    linarith [exp_one_le_four]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hbig

lemma m_pos (p : AlgoParams S A H ε) : 1 ≤ p.m := by
  unfold m
  have hS := p.S_ge_one; have hA := p.A_ge_two
  have hlog : 0 < Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) :=
    Real.log_pos (by nlinarith [sq_nonneg ((S : ℝ) - 1)])
  have hpos : 0 < ((S : ℝ) ^ 2 / (2 * p.eps_P ^ 2)) * Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) := by
    have := p.S_pos; have := p.eps_P_pos; positivity
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))

lemma R_max_ge_three (p : AlgoParams S A H ε) : 3 ≤ p.R_max := by
  unfold R_max
  have hm := p.m_pos
  have hS := p.hS; have hA := p.hA
  have hSA : 2 ≤ S * A := Nat.mul_le_mul hS hA
  have : 2 ≤ S * A * p.m := by nlinarith
  omega

lemma N_exp_pos (p : AlgoParams S A H ε) : 1 ≤ p.N_exp := by
  unfold N_exp
  have hR : (3 : ℝ) ≤ (p.R_max : ℝ) := by exact_mod_cast p.R_max_ge_three
  have hlog : 0 < Real.log (30 * (p.R_max : ℝ)) := Real.log_pos (by linarith)
  have hpos : 0 < (2 / p.delta_esc) * Real.log (30 * (p.R_max : ℝ)) := by
    have := p.delta_esc_pos; positivity
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))

lemma M_steer_pos (p : AlgoParams S A H ε) : 1 ≤ p.M_steer := by
  unfold M_steer
  have hpos : 0 < 2 * Real.sqrt (A : ℝ) * (2 * p.L + 1) / p.kappa := by
    have := p.A_pos; have := p.L_gt_one; have := p.kappa_pos; positivity
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))

lemma K_max_gt_HM (p : AlgoParams S A H ε) : H * p.M_steer < p.K_max := by
  unfold K_max
  have hR := p.R_max_ge_three
  have hH := p.hH
  have h1 : 1 ≤ p.R_max + H * S + 1 := by omega
  have h2 : H * p.M_steer < H * (p.M_steer + 1) + 3 := by nlinarith
  calc
    H * p.M_steer < 1 * (H * (p.M_steer + 1) + 3) := by omega
    _ ≤ (p.R_max + H * S + 1) * (H * (p.M_steer + 1) + 3) := Nat.mul_le_mul_right _ h1

lemma K_max_pos (p : AlgoParams S A H ε) : 1 ≤ p.K_max := by
  have := p.K_max_gt_HM
  have := p.hH
  have := p.M_steer_pos
  nlinarith

lemma nu_max_pos (p : AlgoParams S A H ε) : 0 < p.nu_max := by
  unfold nu_max
  have := p.kappa_pos; have := p.H_pos
  have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  positivity

lemma eps_theta_pos (p : AlgoParams S A H ε) : 0 < p.eps_theta := by
  unfold eps_theta; linarith [p.nu_max_pos]

lemma eps_conc_pos (p : AlgoParams S A H ε) : 0 < p.eps_conc := p.eps_theta_pos

lemma nu_pos (p : AlgoParams S A H ε) : 0 < p.nu := by
  unfold nu; linarith [p.eps_theta_pos, p.eps_conc_pos]

lemma C_scale_pos (p : AlgoParams S A H ε) : 1 ≤ p.C_scale := by
  unfold C_scale
  have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have := p.H_pos; have := p.eps_theta_pos
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))

lemma eta_probe_pos (p : AlgoParams S A H ε) : 0 < p.eta_probe := by
  unfold eta_probe; have := p.eps_theta_pos; have := p.H_pos; have := p.S_pos; positivity

lemma eps_g_pos (p : AlgoParams S A H ε) : 0 < p.eps_g := by
  unfold eps_g; have := p.delta_esc_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; positivity

lemma eps_meas_pos (p : AlgoParams S A H ε) : 0 < p.eps_meas := by
  unfold eps_meas
  have := p.delta_esc_pos; have := p.eta_probe_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos
  positivity

lemma tau_pos (p : AlgoParams S A H ε) : 0 < p.tau := by
  unfold tau; have := p.delta_esc_pos; have := p.eps_meas_pos; positivity

lemma B_occ_pos (p : AlgoParams S A H ε) : 1 ≤ p.B_occ := by
  unfold B_occ
  have hS := p.S_ge_one
  have hK : (1 : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hlog : 0 < Real.log (120 * (S : ℝ) * (p.K_max : ℝ)) := Real.log_pos (by nlinarith)
  have := p.delta_reach_pos
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))

lemma B_steer_pos (p : AlgoParams S A H ε) : 1 ≤ p.B_steer := by
  unfold B_steer
  have hK : (1 : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hm := p.monomial_ge_one 1 1 1 0
  simp only [pow_one, pow_zero, mul_one] at hm
  have hlog : 0 < Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) :=
    Real.log_pos (by nlinarith)
  have := p.A_pos; have := p.eps_conc_pos
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))

lemma B_probe_pos (p : AlgoParams S A H ε) : 1 ≤ p.B_probe := by
  unfold B_probe
  have hm := p.monomial_ge_one 1 1 1 0
  simp only [pow_one, pow_zero, mul_one] at hm
  have hlog : 0 < Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ)) := Real.log_pos (by linarith)
  have := p.H_pos; have := p.eps_g_pos
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))

lemma B_meas_pos (p : AlgoParams S A H ε) : 1 ≤ p.B_meas := by
  unfold B_meas
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one
  have hHS : (1 : ℝ) ≤ (H : ℝ) * (S : ℝ) := by nlinarith
  have hlog : 0 < Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) := Real.log_pos (by nlinarith)
  have := p.tau_pos
  exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))

-- Steering & smoothing compatibility inequalities
lemma H_mul_eps_P (p : AlgoParams S A H ε) : (H : ℝ) * p.eps_P = p.delta_esc / 4 := by
  unfold eps_P delta_esc; have := p.S_pos; have := p.H_pos; have := p.E_pos; field_simp; ring

lemma H_A_gamma_eq (p : AlgoParams S A H ε) : (H : ℝ) * (A : ℝ) * p.gamma = p.delta_esc / 4 := by
  unfold gamma delta_esc; have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; field_simp; ring

lemma H2_A_gamma_le (p : AlgoParams S A H ε) : (H : ℝ) ^ 2 * (A : ℝ) * p.gamma ≤ ε / (40 * (H : ℝ)) := by
  unfold gamma E
  have hS := p.S_ge_one; have hH := p.H_ge_one; have hA := p.A_pos; have hε := p.hε0
  have heq : (H : ℝ) ^ 2 * (A : ℝ) * (1 / (120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * (1 / ε))) =
      ε / (120 * (S : ℝ) * (H : ℝ)) := by field_simp
  rw [heq]
  apply div_le_div_of_nonneg_left (le_of_lt hε) (by positivity)
  nlinarith

lemma A_gamma_le (p : AlgoParams S A H ε) : (A : ℝ) * p.gamma ≤ 1 / 40 := by
  unfold gamma
  have hA := p.A_pos
  have heq : (A : ℝ) * (1 / (120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E)) =
      1 / (120 * (S : ℝ) * (H : ℝ) ^ 3 * p.E) := by field_simp
  rw [heq, div_le_div_iff₀ (by have := p.S_pos; have := p.H_pos; have := p.E_pos; positivity) (by norm_num)]
  have hm := p.monomial_ge_one 1 0 3 1
  simp only [pow_one, pow_zero, mul_one] at hm
  linarith

lemma eps_steer_eq (p : AlgoParams S A H ε) :
    p.eps_steer = p.delta_esc * ε / (80 * (A : ℝ) * (H : ℝ) ^ 2) := by
  unfold eps_steer delta_esc E
  have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.hε0
  field_simp; ring

lemma eps_steer_le_quarter_delta_esc (p : AlgoParams S A H ε) : p.eps_steer ≤ p.delta_esc / 4 := by
  rw [p.eps_steer_eq]
  have hε1 := p.hε1; have hd := p.delta_esc_pos
  rw [div_le_div_iff₀ (by have := p.A_pos; have := p.H_pos; positivity) (by norm_num)]
  have hm := p.monomial_ge_one 0 1 2 0
  simp only [pow_zero, pow_one, one_mul, mul_one] at hm
  have h1 : p.delta_esc * ε ≤ p.delta_esc := by nlinarith
  nlinarith

lemma eps_steer_lt_delta_esc_div_4A (p : AlgoParams S A H ε) :
    p.eps_steer < p.delta_esc / (4 * (A : ℝ)) := by
  rw [p.eps_steer_eq]
  have hA := p.A_pos; have hH := p.H_ge_one; have hε1 := p.hε1; have hd := p.delta_esc_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := one_le_pow₀ hH
  have h1 : p.delta_esc * ε < p.delta_esc := by nlinarith
  have h2 : p.delta_esc * (4 * (A : ℝ)) ≤ p.delta_esc * (80 * (A : ℝ) * (H : ℝ) ^ 2) := by
    have : 4 * (A : ℝ) ≤ 80 * (A : ℝ) * (H : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (le_of_lt hd)
  nlinarith

lemma H_eps_steer_le (p : AlgoParams S A H ε) : (H : ℝ) * p.eps_steer ≤ ε / 5 := by
  rw [p.eps_steer_eq]
  have hA := p.A_ge_two; have hH := p.H_ge_one; have hε := p.hε0
  have hd := p.delta_esc_le_one
  have hrew : (H : ℝ) * (p.delta_esc * ε / (80 * (A : ℝ) * (H : ℝ) ^ 2)) =
      p.delta_esc * ε / (80 * (A : ℝ) * (H : ℝ)) := by field_simp
  rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hAH : (1 : ℝ) ≤ (A : ℝ) * (H : ℝ) := by nlinarith
  have h1 : p.delta_esc * ε ≤ ε := by nlinarith
  nlinarith

lemma prob_floor_gt_gamma_min (p : AlgoParams S A H ε) :
    p.gamma_min ≤ (1 / (A : ℝ)) * Real.exp (-(p.L + 1 / 5)) := by
  unfold gamma_min L
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos one_pos p.gamma_pos), Real.exp_neg]
  have hgi : (1 / p.gamma)⁻¹ = p.gamma := by rw [one_div, inv_inv]
  rw [hgi]
  have hgamma : p.gamma = 1 / (120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E) := rfl
  rw [hgamma]
  have he : Real.exp (1 / 5 : ℝ) ≤ 2 := exp_fifth_le_two
  have hpos := Real.exp_pos (1 / 5 : ℝ)
  have hinv : (1 : ℝ) / 2 ≤ (Real.exp (1 / 5 : ℝ))⁻¹ := by
    rw [one_div]; exact inv_anti₀ hpos he
  have hA := p.A_pos; have hS := p.S_pos; have hH := p.H_pos; have hE := p.E_pos
  calc
    1 / (240 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 3 * p.E)
        = (1 / (A : ℝ)) * (1 / (120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E)) * (1 / 2) := by
          field_simp; ring
    _ ≤ (1 / (A : ℝ)) * (1 / (120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E)) * (Real.exp (1 / 5 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (1 / (A : ℝ)) * ((1 / (120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E)) * (Real.exp (1 / 5 : ℝ))⁻¹) := by ring

lemma delta_target_le_gamma_min (p : AlgoParams S A H ε) : p.delta_target ≤ p.gamma_min := by
  unfold delta_target gamma_min
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := one_le_pow₀ hH
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (240 : ℝ) ≤ 9600 * (H : ℝ) ^ 2 * p.E := by nlinarith
  have hfac : 0 ≤ (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 3 * p.E := by positivity
  calc
    1 * (240 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 3 * p.E)
        = 240 * ((S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 3 * p.E) := by ring
    _ ≤ (9600 * (H : ℝ) ^ 2 * p.E) * ((S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 3 * p.E) :=
      mul_le_mul_of_nonneg_right this hfac
    _ = 1 * (9600 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * p.E ^ 2) := by ring

lemma two_delta_target_le_tenth (p : AlgoParams S A H ε) : 2 * p.delta_target ≤ 1 / 10 := by
  unfold delta_target
  have hm := p.monomial_ge_one 1 2 5 2
  simp only [pow_one] at hm
  rw [mul_one_div, div_le_div_iff₀ (by have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; positivity) (by norm_num)]
  linarith

lemma delta_reach_le_half_delta_esc (p : AlgoParams S A H ε) : p.delta_reach ≤ p.delta_esc / 2 := by
  unfold delta_reach delta_esc
  have hm := p.monomial_ge_one 1 1 3 1
  simp only [pow_one] at hm
  rw [div_div, div_le_div_iff₀ (by have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos; positivity)
    (by have := p.S_pos; have := p.H_pos; have := p.E_pos; positivity)]
  have hfac : 0 ≤ (S : ℝ) * (H : ℝ) ^ 2 * p.E := by have := p.S_pos; have := p.H_pos; have := p.E_pos; positivity
  have h1 : (60 : ℝ) ≤ 9600 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E := by linarith
  calc
    1 * (30 * (S : ℝ) * (H : ℝ) ^ 2 * p.E * 2) = 60 * ((S : ℝ) * (H : ℝ) ^ 2 * p.E) := by ring
    _ ≤ (9600 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E) * ((S : ℝ) * (H : ℝ) ^ 2 * p.E) :=
      mul_le_mul_of_nonneg_right h1 hfac
    _ = 1 * (9600 * (S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ) ^ 5 * p.E ^ 2) := by ring

lemma steer_tv_budget (p : AlgoParams S A H ε) :
    (H : ℝ) * ((S : ℝ) + 1) * p.delta_reach + 2 * (H : ℝ) * p.delta_target ≤ p.eps_steer := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_pos; have hE := p.E_pos
  have h1 : (H : ℝ) * ((S : ℝ) + 1) * p.delta_reach ≤ p.eps_steer / 2 := by
    unfold delta_reach eps_steer
    have hS1 : (S : ℝ) + 1 ≤ 2 * (S : ℝ) := by linarith
    have heq : (H : ℝ) * (2 * (S : ℝ)) * (1 / (9600 * (S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ) ^ 5 * p.E ^ 2)) =
        (1 / (2400 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 4 * p.E ^ 2)) / 2 := by
      field_simp; ring
    rw [← heq]
    gcongr
  have h2 : 2 * (H : ℝ) * p.delta_target ≤ p.eps_steer / 2 := by
    unfold delta_target eps_steer
    have heq : 2 * (H : ℝ) * (1 / (9600 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) ^ 5 * p.E ^ 2)) =
        (1 / (2400 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 4 * p.E ^ 2)) / (2 * (A : ℝ)) := by
      field_simp; ring
    rw [heq]
    have hnn : 0 ≤ 1 / (2400 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 4 * p.E ^ 2) := by positivity
    apply div_le_div_of_nonneg_left hnn (by norm_num)
    linarith
  linarith

-- Drift and step-size inequalities
lemma kappa_lt_eighth_reach (p : AlgoParams S A H ε) : p.kappa ≤ p.delta_reach / 8 := by
  unfold kappa
  have hdt : p.delta_target ≤ 1 := by linarith [p.two_delta_target_le_tenth]
  have := p.delta_reach_pos
  nlinarith

lemma kappa_lt_eighth_target (p : AlgoParams S A H ε) : p.kappa ≤ p.delta_target / 8 := by
  unfold kappa
  have hdr : p.delta_reach ≤ 1 := by
    linarith [p.delta_reach_le_half_delta_esc, p.delta_esc_le_one]
  have := p.delta_target_pos
  nlinarith

lemma nu_eq (p : AlgoParams S A H ε) : p.nu = (3 / 4) * p.nu_max := by
  unfold nu eps_theta eps_conc; ring

lemma nu_le_half_kappa (p : AlgoParams S A H ε) : p.nu ≤ p.kappa / 2 := by
  rw [p.nu_eq]; unfold nu_max
  have hH := p.H_ge_one; have hK : (1 : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hk := p.kappa_pos
  have hHK : (1 : ℝ) ≤ (H : ℝ) * (p.K_max : ℝ) := by nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma HM_nu_le_half_delta_target (p : AlgoParams S A H ε) :
    (H : ℝ) * (p.M_steer : ℝ) * p.nu ≤ p.delta_target / 2 := by
  rw [p.nu_eq]; unfold nu_max
  have hHM : (H : ℝ) * (p.M_steer : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_gt_HM
  have hH := p.H_ge_one; have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hkt := p.kappa_lt_eighth_target
  have hk := p.kappa_pos
  have hstep : (H : ℝ) * (p.M_steer : ℝ) * ((3 / 4) * (p.kappa / (40 * (H : ℝ) * (p.K_max : ℝ)))) ≤
      (p.K_max : ℝ) * ((3 / 4) * (p.kappa / (40 * (H : ℝ) * (p.K_max : ℝ)))) :=
    mul_le_mul_of_nonneg_right (le_of_lt hHM) (by positivity)
  have hsimp : (p.K_max : ℝ) * ((3 / 4) * (p.kappa / (40 * (H : ℝ) * (p.K_max : ℝ)))) =
      3 * p.kappa / (160 * (H : ℝ)) := by field_simp; ring
  rw [hsimp] at hstep
  have h2 : 3 * p.kappa / (160 * (H : ℝ)) ≤ p.delta_target / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact le_trans hstep h2

lemma H2M_nu_le_quarter_delta_reach (p : AlgoParams S A H ε) :
    (H : ℝ) ^ 2 * (p.M_steer : ℝ) * p.nu ≤ p.delta_reach / 4 := by
  rw [p.nu_eq]; unfold nu_max
  have hHM : (H : ℝ) * (p.M_steer : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_gt_HM
  have hH := p.H_pos; have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hkr := p.kappa_lt_eighth_reach
  have hk := p.kappa_pos
  have hrew : (H : ℝ) ^ 2 * (p.M_steer : ℝ) * ((3 / 4) * (p.kappa / (40 * (H : ℝ) * (p.K_max : ℝ)))) =
      ((H : ℝ) * (p.M_steer : ℝ) / (p.K_max : ℝ)) * (3 * p.kappa / 160) := by
    field_simp; ring
  rw [hrew]
  have hrat : (H : ℝ) * (p.M_steer : ℝ) / (p.K_max : ℝ) ≤ 1 := (div_le_one hK).mpr (le_of_lt hHM)
  calc
    ((H : ℝ) * (p.M_steer : ℝ) / (p.K_max : ℝ)) * (3 * p.kappa / 160)
        ≤ 1 * (3 * p.kappa / 160) := mul_le_mul_of_nonneg_right hrat (by positivity)
    _ ≤ p.delta_reach / 4 := by linarith

lemma eps_theta_le_quarter_delta_target (p : AlgoParams S A H ε) :
    p.eps_theta ≤ p.delta_target / 4 := by
  unfold eps_theta nu_max
  have hH := p.H_ge_one; have hK : (1 : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hHK : (1 : ℝ) ≤ (H : ℝ) * (p.K_max : ℝ) := by nlinarith
  have hkt := p.kappa_lt_eighth_target; have hk := p.kappa_pos
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma eps_theta_le_fortieth (p : AlgoParams S A H ε) : p.eps_theta ≤ 1 / 40 := by
  linarith [p.eps_theta_le_quarter_delta_target, p.two_delta_target_le_tenth]

lemma shadow_drift_le_eps_theta (p : AlgoParams S A H ε) :
    Real.sqrt 2 * (H : ℝ) * ((p.K_max : ℝ) / (p.C_scale : ℝ) + (H : ℝ) * (S : ℝ) * p.eta_probe) ≤
      p.eps_theta := by
  have hC : 2 * Real.sqrt 2 * (H : ℝ) * (p.K_max : ℝ) / p.eps_theta ≤ (p.C_scale : ℝ) :=
    Nat.le_ceil _
  have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
  have hε := p.eps_theta_pos; have hH := p.H_pos; have hS := p.S_pos
  have h1 : Real.sqrt 2 * (H : ℝ) * ((p.K_max : ℝ) / (p.C_scale : ℝ)) ≤ p.eps_theta / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hCpos (by norm_num)]
    have hmul := (div_le_iff₀ hε).mp hC
    linarith
  have h2 : Real.sqrt 2 * (H : ℝ) * ((H : ℝ) * (S : ℝ) * p.eta_probe) = p.eps_theta / 2 := by
    unfold eta_probe
    have hsq : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hsq, ne_of_gt hH, ne_of_gt hS]
  linarith

lemma sqrt2_H_div_C_scale_le (p : AlgoParams S A H ε) :
    Real.sqrt 2 * (H : ℝ) / (p.C_scale : ℝ) ≤ p.eps_theta / 2 := by
  have hC : 2 * Real.sqrt 2 * (H : ℝ) * (p.K_max : ℝ) / p.eps_theta ≤ (p.C_scale : ℝ) :=
    Nat.le_ceil _
  have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
  have hK : (1 : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hε := p.eps_theta_pos; have hH := p.H_pos
  rw [div_le_div_iff₀ hCpos (by norm_num)]
  have hmul := (div_le_iff₀ hε).mp hC
  have h1 : 2 * Real.sqrt 2 * (H : ℝ) ≤ 2 * Real.sqrt 2 * (H : ℝ) * (p.K_max : ℝ) := by
    have : 0 ≤ 2 * Real.sqrt 2 * (H : ℝ) := by positivity
    nlinarith
  linarith

lemma H_div_C_scale_le_half (p : AlgoParams S A H ε) : (H : ℝ) / (p.C_scale : ℝ) ≤ 1 / 2 := by
  have h1 := p.sqrt2_H_div_C_scale_le
  have h2 := p.eps_theta_le_fortieth
  have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
  have hH := p.H_pos
  have hle : (H : ℝ) / (p.C_scale : ℝ) ≤ Real.sqrt 2 * (H : ℝ) / (p.C_scale : ℝ) := by
    rw [div_le_div_iff_of_pos_right hCpos]; nlinarith
  linarith

lemma total_span_growth_le_tenth (p : AlgoParams S A H ε) :
    2 * (p.K_max : ℝ) * p.nu + 2 * Real.sqrt 2 * (H : ℝ) ^ 2 * (S : ℝ) * p.eta_probe ≤ 1 / 10 := by
  have h1 : 2 * (p.K_max : ℝ) * p.nu ≤ 3 / 80 := by
    rw [p.nu_eq]; unfold nu_max
    have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
    have hH := p.H_ge_one
    have hk : p.kappa ≤ 1 := by linarith [p.kappa_lt_eighth_target, p.two_delta_target_le_tenth]
    have hrew : 2 * (p.K_max : ℝ) * ((3 / 4) * (p.kappa / (40 * (H : ℝ) * (p.K_max : ℝ)))) =
        3 * p.kappa / (80 * (H : ℝ)) := by field_simp; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : 2 * Real.sqrt 2 * (H : ℝ) ^ 2 * (S : ℝ) * p.eta_probe = p.eps_theta := by
    unfold eta_probe
    have hsq : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have := p.H_pos; have := p.S_pos
    field_simp [hsq]
  linarith [p.eps_theta_le_fortieth]

lemma eta_probe_mul_H_le (p : AlgoParams S A H ε) : p.eta_probe * (H : ℝ) ≤ 1 / (100 * (H : ℝ)) := by
  unfold eta_probe
  have hH := p.H_pos; have hS := p.S_ge_one
  have hsq : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hε := p.eps_theta_le_fortieth
  have hrew : p.eps_theta / (2 * Real.sqrt 2 * (H : ℝ) ^ 2 * (S : ℝ)) * (H : ℝ) =
      p.eps_theta / (2 * Real.sqrt 2 * (S : ℝ) * (H : ℝ)) := by field_simp
  rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (14 / 5 : ℝ) ≤ 2 * Real.sqrt 2 * (S : ℝ) := by nlinarith
  have h2 : 100 * p.eps_theta ≤ 2 * Real.sqrt 2 * (S : ℝ) := by linarith [h1, hε]
  have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hH)
  linarith

lemma eta_probe_le_one (p : AlgoParams S A H ε) : p.eta_probe ≤ 1 := by
  have h1 := p.eta_probe_mul_H_le
  have hH := p.H_ge_one; have hη := p.eta_probe_pos
  have : 1 / (100 * (H : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  nlinarith

lemma probe_occ_decay_ge_half (p : AlgoParams S A H ε) :
    (1 : ℝ) / 2 ≤ Real.exp (-2 * (H : ℝ) * (p.eta_probe * (H : ℝ))) := by
  have h1 := p.eta_probe_mul_H_le
  have hH := p.H_pos
  have h2 : -(1 / 50 : ℝ) ≤ -2 * (H : ℝ) * (p.eta_probe * (H : ℝ)) := by
    have hmul : (H : ℝ) * (p.eta_probe * (H : ℝ)) ≤ (H : ℝ) * (1 / (100 * (H : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hH)
    have hsimp : (H : ℝ) * (1 / (100 * (H : ℝ))) = 1 / 100 := by field_simp
    linarith
  exact le_trans exp_neg_002_ge_half (Real.exp_le_exp.mpr h2)

lemma probe_span_le_quarter (p : AlgoParams S A H ε) :
    4 * p.delta_target + 2 * (p.eta_probe * (H : ℝ)) ≤ 1 / 4 := by
  have h1 := p.two_delta_target_le_tenth
  have h2 := p.eta_probe_mul_H_le
  have hH := p.H_ge_one
  have h3 : 1 / (100 * (H : ℝ)) ≤ 1 / 100 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  linarith

lemma eps_meas_le_inv_4A (p : AlgoParams S A H ε) : p.eps_meas ≤ 1 / (4 * (A : ℝ)) := by
  unfold eps_meas
  have hA := p.A_pos; have hH := p.H_pos; have hE := p.E_pos
  have hη := p.eta_probe_le_one
  have hd := p.delta_esc_le_one
  have hd0 := p.delta_esc_pos; have hη0 := p.eta_probe_pos
  have hnum : p.delta_esc * p.eta_probe ≤ 1 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := p.monomial_ge_one 0 1 2 1
  simp only [pow_zero, pow_one, one_mul] at hm
  have h1 : 4 * (A : ℝ) ≤ 2880 * (A : ℝ) ^ 2 * (H : ℝ) ^ 2 * p.E := by
    have := mul_le_mul_of_nonneg_left hm (le_of_lt hA)
    linarith
  have h2 : p.delta_esc * p.eta_probe * (4 * (A : ℝ)) ≤ 1 * (4 * (A : ℝ)) :=
    mul_le_mul_of_nonneg_right hnum (by positivity)
  linarith

lemma adv_err_bound (p : AlgoParams S A H ε) :
    (64 * (A : ℝ) ^ 2 / p.eta_probe + 8 * (A : ℝ) ^ 2 * (H : ℝ)) * p.eps_meas +
      2 * (A : ℝ) * p.eps_g ≤ p.delta_esc * ε / (20 * (H : ℝ)) := by
  have hη := p.eta_probe_pos; have hη1 := p.eta_probe_le_one
  have hH := p.H_ge_one; have hA := p.A_pos; have hE := p.E_pos; have hε := p.hε0
  have hterm1 : (64 * (A : ℝ) ^ 2 / p.eta_probe + 8 * (A : ℝ) ^ 2 * (H : ℝ)) ≤
      72 * (A : ℝ) ^ 2 * (H : ℝ) / p.eta_probe := by
    rw [div_add' _ _ _ (ne_of_gt hη), div_le_div_iff_of_pos_right hη]
    have hA2 : 0 ≤ (A : ℝ) ^ 2 := by positivity
    have h1 : 8 * (A : ℝ) ^ 2 * (H : ℝ) * p.eta_probe ≤ 8 * (A : ℝ) ^ 2 * (H : ℝ) := by
      have : 0 ≤ 8 * (A : ℝ) ^ 2 * (H : ℝ) := by positivity
      nlinarith
    have h2 : 64 * (A : ℝ) ^ 2 ≤ 64 * (A : ℝ) ^ 2 * (H : ℝ) := by nlinarith
    linarith
  have h1 : (72 * (A : ℝ) ^ 2 * (H : ℝ) / p.eta_probe) * p.eps_meas =
      p.delta_esc * ε / (40 * (H : ℝ)) := by
    unfold eps_meas E
    field_simp [ne_of_gt hη, ne_of_gt hA, ne_of_gt p.H_pos, ne_of_gt hε]
    ring
  have h2 : 2 * (A : ℝ) * p.eps_g = p.delta_esc * ε / (40 * (H : ℝ)) := by
    unfold eps_g E
    field_simp [ne_of_gt hA, ne_of_gt p.H_pos, ne_of_gt hε]
    ring
  have hm := mul_le_mul_of_nonneg_right hterm1 (le_of_lt p.eps_meas_pos)
  have hsum : p.delta_esc * ε / (40 * (H : ℝ)) + p.delta_esc * ε / (40 * (H : ℝ)) =
      p.delta_esc * ε / (20 * (H : ℝ)) := by ring
  linarith

-- Hoeffding / union bound exponential inequalities (matching Lemma 5)
lemma tail_E_P (p : AlgoParams S A H ε) :
    2 * (S : ℝ) ^ 2 * (A : ℝ) * Real.exp (-2 * (p.m : ℝ) * (p.eps_P / (S : ℝ)) ^ 2) ≤ 1 / 30 := by
  have hS := p.S_pos; have hA := p.A_pos; have heP := p.eps_P_pos
  have hm : ((S : ℝ) ^ 2 / (2 * p.eps_P ^ 2)) * Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) ≤ (p.m : ℝ) :=
    Nat.le_ceil _
  have hexp : -2 * (p.m : ℝ) * (p.eps_P / (S : ℝ)) ^ 2 ≤ -Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * (p.eps_P / (S : ℝ)) ^ 2)
    have hsimp : 2 * (p.eps_P / (S : ℝ)) ^ 2 *
        (((S : ℝ) ^ 2 / (2 * p.eps_P ^ 2)) * Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ))) =
        Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) := by field_simp
    linarith
  calc
    2 * (S : ℝ) ^ 2 * (A : ℝ) * Real.exp (-2 * (p.m : ℝ) * (p.eps_P / (S : ℝ)) ^ 2)
        ≤ 2 * (S : ℝ) ^ 2 * (A : ℝ) * Real.exp (-Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = 1 / 30 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp; ring

lemma tail_E_occ (p : AlgoParams S A H ε) :
    2 * (S : ℝ) * (p.K_max : ℝ) * Real.exp (-2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2) ≤ 1 / 60 := by
  have hS := p.S_pos; have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hdr := p.delta_reach_pos
  have hB : (8 / p.delta_reach ^ 2) * Real.log (120 * (S : ℝ) * (p.K_max : ℝ)) ≤ (p.B_occ : ℝ) :=
    Nat.le_ceil _
  have hexp : -2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2 ≤ -Real.log (120 * (S : ℝ) * (p.K_max : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * (p.delta_reach / 4) ^ 2)
    have hsimp : 2 * (p.delta_reach / 4) ^ 2 *
        ((8 / p.delta_reach ^ 2) * Real.log (120 * (S : ℝ) * (p.K_max : ℝ))) =
        Real.log (120 * (S : ℝ) * (p.K_max : ℝ)) := by field_simp; ring
    linarith
  calc
    2 * (S : ℝ) * (p.K_max : ℝ) * Real.exp (-2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2)
        ≤ 2 * (S : ℝ) * (p.K_max : ℝ) * Real.exp (-Real.log (120 * (S : ℝ) * (p.K_max : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = 1 / 60 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp; ring

lemma tail_E_upd (p : AlgoParams S A H ε) :
    2 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ) *
      Real.exp (-2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / 4 ^ 2) ≤ 1 / 60 := by
  have hH := p.H_pos; have hS := p.S_pos; have hA := p.A_pos
  have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hε := p.eps_conc_pos
  have hB : (8 * (A : ℝ) / p.eps_conc ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) ≤
      (p.B_steer : ℝ) := Nat.le_ceil _
  have hsq : (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 = p.eps_conc ^ 2 / (A : ℝ) := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hA)]
  have hexp : -2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / 4 ^ 2 ≤
      -Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) := by
    rw [hsq]
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ p.eps_conc ^ 2 / (8 * (A : ℝ)))
    have hsimp : (p.eps_conc ^ 2 / (8 * (A : ℝ))) *
        ((8 * (A : ℝ) / p.eps_conc ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ))) =
        Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) := by field_simp
    have hl : -2 * (p.B_steer : ℝ) * (p.eps_conc ^ 2 / (A : ℝ)) / 4 ^ 2 =
        -(p.eps_conc ^ 2 / (8 * (A : ℝ)) * (p.B_steer : ℝ)) := by field_simp; ring
    linarith
  calc
    2 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ) *
        Real.exp (-2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / 4 ^ 2)
        ≤ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ) *
          Real.exp (-Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = 1 / 60 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp; ring

lemma tail_E_exp (p : AlgoParams S A H ε) :
    (p.R_max : ℝ) * Real.exp (-(p.delta_esc / 2) * (p.N_exp : ℝ)) ≤ 1 / 30 := by
  have hR : (0 : ℝ) < (p.R_max : ℝ) := by have := p.R_max_ge_three; exact_mod_cast (by omega : 0 < p.R_max)
  have hd := p.delta_esc_pos
  have hN : (2 / p.delta_esc) * Real.log (30 * (p.R_max : ℝ)) ≤ (p.N_exp : ℝ) := Nat.le_ceil _
  have hexp : -(p.delta_esc / 2) * (p.N_exp : ℝ) ≤ -Real.log (30 * (p.R_max : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ p.delta_esc / 2)
    have hsimp : (p.delta_esc / 2) * ((2 / p.delta_esc) * Real.log (30 * (p.R_max : ℝ))) =
        Real.log (30 * (p.R_max : ℝ)) := by field_simp
    linarith
  calc
    (p.R_max : ℝ) * Real.exp (-(p.delta_esc / 2) * (p.N_exp : ℝ))
        ≤ (p.R_max : ℝ) * Real.exp (-Real.log (30 * (p.R_max : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = 1 / 30 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

lemma tail_E_probe (p : AlgoParams S A H ε) :
    2 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
      Real.exp (-2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2) ≤ 1 / 30 := by
  have hH := p.H_pos; have hS := p.S_pos; have hA := p.A_pos; have heg := p.eps_g_pos
  have hB : (2 * (H : ℝ) ^ 2 / p.eps_g ^ 2) * Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ)) ≤
      (p.B_probe : ℝ) := Nat.le_ceil _
  have hexp : -2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2 ≤
      -Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ p.eps_g ^ 2 / (2 * (H : ℝ) ^ 2))
    have hsimp : (p.eps_g ^ 2 / (2 * (H : ℝ) ^ 2)) *
        ((2 * (H : ℝ) ^ 2 / p.eps_g ^ 2) * Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ))) =
        Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ)) := by field_simp
    have hl : -2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2 =
        -(p.eps_g ^ 2 / (2 * (H : ℝ) ^ 2) * (p.B_probe : ℝ)) := by field_simp
    linarith
  calc
    2 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
        Real.exp (-2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2)
        ≤ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
          Real.exp (-Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = 1 / 30 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp; ring

lemma tail_E_meas (p : AlgoParams S A H ε) :
    4 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) ≤ 1 / 30 := by
  have hH := p.H_pos; have hS := p.S_pos; have hA := p.A_pos; have htau := p.tau_pos
  have hB : (1 / (2 * p.tau ^ 2)) * Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) ≤
      (p.B_meas : ℝ) := Nat.le_ceil _
  have hexp : -2 * (p.B_meas : ℝ) * p.tau ^ 2 ≤
      -Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * p.tau ^ 2)
    have hsimp : (2 * p.tau ^ 2) *
        ((1 / (2 * p.tau ^ 2)) * Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1))) =
        Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) := by field_simp
    linarith
  calc
    4 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2)
        ≤ 4 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1) *
          Real.exp (-Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = 1 / 30 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp; ring

-- Explicit monomial upper bounds from Section 4 (proving C_scale <= Q_poly and total episodes <= P_poly)
lemma log_60_S2_A_le (p : AlgoParams S A H ε) :
    Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) ≤ 6 * (S : ℝ) * (A : ℝ) := by
  have hS := p.S_ge_one; have hA := p.A_ge_two
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have h60 : Real.log 60 ≤ 5 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
  have hlogS : Real.log (S : ℝ) ≤ (S : ℝ) - 1 := Real.log_le_sub_one_of_pos p.S_pos
  have hlogA : Real.log (A : ℝ) ≤ (A : ℝ) - 1 := Real.log_le_sub_one_of_pos p.A_pos
  push_cast
  nlinarith

lemma two_L_add_one_le (p : AlgoParams S A H ε) :
    2 * p.L + 1 ≤ 23 * (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hrew : 1 / p.gamma = 120 * (S : ℝ) * (A : ℝ) * (H : ℝ) ^ 3 * p.E := by
    unfold gamma; field_simp
  unfold L
  rw [hrew,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have h120 : Real.log 120 ≤ 5 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
  have hlogS := Real.log_le_sub_one_of_pos p.S_pos
  have hlogA := Real.log_le_sub_one_of_pos p.A_pos
  have hlogH := Real.log_le_sub_one_of_pos p.H_pos
  have hlogE := Real.log_le_sub_one_of_pos p.E_pos
  have hSA : (S : ℝ) * (A : ℝ) ≥ 2 := by nlinarith
  have hHE : (H : ℝ) * p.E ≥ 1 := by nlinarith
  have hSAH : (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E ≥ (S : ℝ) := by nlinarith
  have hSAH2 : (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E ≥ (A : ℝ) := by nlinarith
  have hSAH3 : (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E ≥ (H : ℝ) := by nlinarith
  have hSAH4 : (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E ≥ p.E := by nlinarith
  have hSAH5 : (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E ≥ 2 := by nlinarith
  push_cast
  linarith

lemma m_le_poly (p : AlgoParams S A H ε) :
    (p.m : ℝ) ≤ 43201 * (S : ℝ) ^ 5 * (A : ℝ) * (H : ℝ) ^ 6 * p.E ^ 2 := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hlog := p.log_60_S2_A_le
  have hceil : (p.m : ℝ) ≤ ((S : ℝ) ^ 2 / (2 * p.eps_P ^ 2)) * Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) + 1 := by
    have hnn : 0 ≤ ((S : ℝ) ^ 2 / (2 * p.eps_P ^ 2)) * Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) := by
      have := p.S_pos; have := p.eps_P_pos
      have hl : 0 ≤ Real.log (60 * (S : ℝ) ^ 2 * (A : ℝ)) :=
        Real.log_nonneg (by nlinarith [sq_nonneg ((S : ℝ) - 1)])
      positivity
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hval : (S : ℝ) ^ 2 / (2 * p.eps_P ^ 2) * (6 * (S : ℝ) * (A : ℝ)) =
      43200 * (S : ℝ) ^ 5 * (A : ℝ) * (H : ℝ) ^ 6 * p.E ^ 2 := by
    unfold eps_P; field_simp; ring
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 5 * (A : ℝ) * (H : ℝ) ^ 6 * p.E ^ 2 := by
    simpa only [pow_one] using p.monomial_ge_one 5 1 6 2
  have hmul := mul_le_mul_of_nonneg_left hlog
    (by have := p.S_pos; have := p.eps_P_pos; positivity : 0 ≤ (S : ℝ) ^ 2 / (2 * p.eps_P ^ 2))
  linarith

lemma R_max_le_poly (p : AlgoParams S A H ε) :
    (p.R_max : ℝ) ≤ (10 : ℝ) ^ 5 * (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2 := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  unfold R_max
  push_cast
  have hm := p.m_le_poly
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2 :=
    p.monomial_ge_one 6 2 6 2
  have h2 : (S : ℝ) * (A : ℝ) * (p.m : ℝ) ≤
      43201 * (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2 := by
    calc
      (S : ℝ) * (A : ℝ) * (p.m : ℝ)
          ≤ (S : ℝ) * (A : ℝ) * (43201 * (S : ℝ) ^ 5 * (A : ℝ) * (H : ℝ) ^ 6 * p.E ^ 2) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 43201 * (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2 := by ring
  linarith

lemma log_30_R_max_le (p : AlgoParams S A H ε) :
    Real.log (30 * (p.R_max : ℝ)) ≤ 31 * (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hR_pos : (0 : ℝ) < (p.R_max : ℝ) := by have := p.R_max_ge_three; exact_mod_cast (by omega : 0 < p.R_max)
  have hbound : 30 * (p.R_max : ℝ) ≤ 3 * (10 : ℝ) ^ 6 * (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2 := by
    linarith [p.R_max_le_poly]
  have hl1 := Real.log_le_log (by positivity) hbound
  have hlogR : Real.log (3 * (10 : ℝ) ^ 6 * (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2) =
      Real.log (3 * (10 : ℝ) ^ 6) + 6 * Real.log (S : ℝ) + 2 * Real.log (A : ℝ) +
        6 * Real.log (H : ℝ) + 2 * Real.log p.E := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlogR] at hl1
  have hc : Real.log (3 * (10 : ℝ) ^ 6) ≤ 15 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
  have hlogS := Real.log_le_sub_one_of_pos p.S_pos
  have hlogA := Real.log_le_sub_one_of_pos p.A_pos
  have hlogH := Real.log_le_sub_one_of_pos p.H_pos
  have hlogE := Real.log_le_sub_one_of_pos p.E_pos
  have hX1 := p.SAHE_ge_S
  have hX2 := p.SAHE_ge_A
  have hX3 := p.SAHE_ge_H
  have hX4 := p.SAHE_ge_E
  have hX0 := p.SAHE_ge_one
  linarith

lemma N_exp_le_poly (p : AlgoParams S A H ε) :
    (p.N_exp : ℝ) ≤ 2000 * (S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ) ^ 3 * p.E ^ 2 := by
  have hR : (3 : ℝ) ≤ (p.R_max : ℝ) := by exact_mod_cast p.R_max_ge_three
  have hceil : (p.N_exp : ℝ) ≤ (2 / p.delta_esc) * Real.log (30 * (p.R_max : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (by norm_num) (le_of_lt p.delta_esc_pos))
      (Real.log_nonneg (by linarith))))
  have hlog := p.log_30_R_max_le
  have hval : (2 / p.delta_esc) * (31 * (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E) =
      1860 * (S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ) ^ 3 * p.E ^ 2 := by
    unfold delta_esc; field_simp; ring
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ) ^ 3 * p.E ^ 2 := by
    simpa only [pow_one] using p.monomial_ge_one 2 1 3 2
  have hmul := mul_le_mul_of_nonneg_left hlog
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt p.delta_esc_pos))
  linarith

lemma inv_kappa_eq (p : AlgoParams S A H ε) :
    1 / p.kappa = 737280000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 10 * p.E ^ 4 := by
  unfold kappa delta_reach delta_target
  have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos
  field_simp; ring

lemma M_steer_le_poly (p : AlgoParams S A H ε) :
    (p.M_steer : ℝ) ≤ 4 * (10 : ℝ) ^ 10 * (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 11 * p.E ^ 5 := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hceil : (p.M_steer : ℝ) ≤ 2 * Real.sqrt (A : ℝ) * (2 * p.L + 1) / p.kappa + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by have := p.L_gt_one; have := p.kappa_pos; positivity))
  have hsqA : Real.sqrt (A : ℝ) ≤ (A : ℝ) := by
    rw [Real.sqrt_le_left (le_of_lt p.A_pos)]
    nlinarith
  have hL := p.two_L_add_one_le
  have hL_nn : 0 ≤ 2 * p.L + 1 := by linarith [p.L_gt_one]
  have hprod : 2 * Real.sqrt (A : ℝ) * (2 * p.L + 1) ≤
      46 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) * p.E := by
    calc
      2 * Real.sqrt (A : ℝ) * (2 * p.L + 1)
          ≤ 2 * (A : ℝ) * (23 * (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E) := by
        have h1 : 2 * Real.sqrt (A : ℝ) ≤ 2 * (A : ℝ) := by linarith
        exact mul_le_mul h1 hL hL_nn (by positivity)
      _ = 46 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) * p.E := by ring
  have hdiv : 2 * Real.sqrt (A : ℝ) * (2 * p.L + 1) / p.kappa ≤
      46 * 737280000 * (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 11 * p.E ^ 5 := by
    rw [div_eq_mul_one_div, p.inv_kappa_eq]
    calc
      2 * Real.sqrt (A : ℝ) * (2 * p.L + 1) *
          (737280000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 10 * p.E ^ 4)
          ≤ (46 * (S : ℝ) * (A : ℝ) ^ 2 * (H : ℝ) * p.E) *
            (737280000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 10 * p.E ^ 4) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = 46 * 737280000 * (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 11 * p.E ^ 5 := by ring
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 11 * p.E ^ 5 :=
    p.monomial_ge_one 4 5 11 5
  linarith

lemma K_max_le_poly (p : AlgoParams S A H ε) :
    (p.K_max : ℝ) ≤ (10 : ℝ) ^ 16 * (S : ℝ) ^ 10 * (A : ℝ) ^ 7 * (H : ℝ) ^ 18 * p.E ^ 7 := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hf1 : (p.R_max : ℝ) + (H : ℝ) * (S : ℝ) + 1 ≤
      2 * (10 : ℝ) ^ 5 * (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2 := by
    have hR := p.R_max_le_poly
    have hHS : (H : ℝ) * (S : ℝ) ≤ (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2 := by
      have hm := p.monomial_ge_one 5 2 5 2
      have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (H : ℝ) * (S : ℝ))
      linarith
    have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2 :=
      p.monomial_ge_one 6 2 6 2
    linarith
  have hf2 : (H : ℝ) * ((p.M_steer : ℝ) + 1) + 3 ≤
      5 * (10 : ℝ) ^ 10 * (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 12 * p.E ^ 5 := by
    have hM := p.M_steer_le_poly
    have hHM : (H : ℝ) * (p.M_steer : ℝ) ≤
        4 * (10 : ℝ) ^ 10 * (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 12 * p.E ^ 5 := by
      calc
        (H : ℝ) * (p.M_steer : ℝ)
            ≤ (H : ℝ) * (4 * (10 : ℝ) ^ 10 * (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 11 * p.E ^ 5) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
        _ = 4 * (10 : ℝ) ^ 10 * (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 12 * p.E ^ 5 := by ring
    have hH1 : (H : ℝ) ≤ (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 12 * p.E ^ 5 := by
      have hm := p.monomial_ge_one 4 5 11 5
      have hmul := mul_le_mul_of_nonneg_left hm (le_of_lt p.H_pos)
      linarith
    have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 12 * p.E ^ 5 :=
      p.monomial_ge_one 4 5 12 5
    linarith
  unfold K_max
  push_cast
  calc
    ((p.R_max : ℝ) + (H : ℝ) * (S : ℝ) + 1) * ((H : ℝ) * ((p.M_steer : ℝ) + 1) + 3)
        ≤ (2 * (10 : ℝ) ^ 5 * (S : ℝ) ^ 6 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 2) *
          (5 * (10 : ℝ) ^ 10 * (S : ℝ) ^ 4 * (A : ℝ) ^ 5 * (H : ℝ) ^ 12 * p.E ^ 5) :=
      mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = (10 : ℝ) ^ 16 * (S : ℝ) ^ 10 * (A : ℝ) ^ 7 * (H : ℝ) ^ 18 * p.E ^ 7 := by ring

lemma inv_eps_theta_le_poly (p : AlgoParams S A H ε) :
    1 / p.eps_theta ≤ (12 / 10) * (10 : ℝ) ^ 27 * (S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11 := by
  have heq : 1 / p.eps_theta = 160 * (H : ℝ) * (p.K_max : ℝ) * (1 / p.kappa) := by
    unfold eps_theta nu_max
    have := p.kappa_pos; have := p.H_pos
    have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
    field_simp; ring
  rw [heq, p.inv_kappa_eq]
  have hK := p.K_max_le_poly
  have hS := p.S_pos; have hA := p.A_pos; have hH := p.H_pos; have hE := p.E_pos
  calc
    160 * (H : ℝ) * (p.K_max : ℝ) * (737280000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 10 * p.E ^ 4)
        ≤ 160 * (H : ℝ) * ((10 : ℝ) ^ 16 * (S : ℝ) ^ 10 * (A : ℝ) ^ 7 * (H : ℝ) ^ 18 * p.E ^ 7) *
          (737280000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 10 * p.E ^ 4) := by
      gcongr
    _ ≤ (12 / 10) * (10 : ℝ) ^ 27 * (S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11 := by
      have hfac : 0 ≤ (S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11 := by positivity
      have hnum : (160 : ℝ) * (10 : ℝ) ^ 16 * 737280000 ≤ (12 / 10) * (10 : ℝ) ^ 27 := by norm_num
      calc
        160 * (H : ℝ) * ((10 : ℝ) ^ 16 * (S : ℝ) ^ 10 * (A : ℝ) ^ 7 * (H : ℝ) ^ 18 * p.E ^ 7) *
            (737280000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 10 * p.E ^ 4)
            = (160 * (10 : ℝ) ^ 16 * 737280000) *
                ((S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11) := by ring
        _ ≤ ((12 / 10) * (10 : ℝ) ^ 27) *
                ((S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11) :=
            mul_le_mul_of_nonneg_right hnum hfac
        _ = (12 / 10) * (10 : ℝ) ^ 27 * (S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11 := by ring

-- Explicit bonus cap: C_scale <= Q_poly
theorem C_scale_le_Q_poly (p : AlgoParams S A H ε) :
    (p.C_scale : ℝ) ≤ Q_poly S A H p.E := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hceil : (p.C_scale : ℝ) ≤ 2 * Real.sqrt 2 * (H : ℝ) * (p.K_max : ℝ) / p.eps_theta + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by have := p.eps_theta_pos; positivity))
  have hsq : Real.sqrt 2 ≤ 3 / 2 := le_of_lt sqrt_two_lt_three_halves
  have hK := p.K_max_le_poly
  have he := p.inv_eps_theta_le_poly
  have hterm : 2 * Real.sqrt 2 * (H : ℝ) * (p.K_max : ℝ) / p.eps_theta ≤
      (36 / 10) * (10 : ℝ) ^ 43 * (S : ℝ) ^ 23 * (A : ℝ) ^ 17 * (H : ℝ) ^ 48 * p.E ^ 18 := by
    have hε0 := p.eps_theta_pos
    rw [div_eq_mul_one_div]
    calc
      2 * Real.sqrt 2 * (H : ℝ) * (p.K_max : ℝ) * (1 / p.eps_theta)
          ≤ 2 * (3 / 2) * (H : ℝ) *
            ((10 : ℝ) ^ 16 * (S : ℝ) ^ 10 * (A : ℝ) ^ 7 * (H : ℝ) ^ 18 * p.E ^ 7) *
            ((12 / 10) * (10 : ℝ) ^ 27 * (S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11) := by
        gcongr
      _ = (36 / 10) * (10 : ℝ) ^ 43 * (S : ℝ) ^ 23 * (A : ℝ) ^ 17 * (H : ℝ) ^ 48 * p.E ^ 18 := by ring
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 23 * (A : ℝ) ^ 17 * (H : ℝ) ^ 48 * p.E ^ 18 :=
    p.monomial_ge_one 23 17 48 18
  unfold Q_poly
  have hfac : 0 ≤ (S : ℝ) ^ 23 * (A : ℝ) ^ 17 * (H : ℝ) ^ 48 * p.E ^ 18 := by positivity
  linarith

lemma log_120_HSA_K_max_le (p : AlgoParams S A H ε) :
    Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) ≤
      90 * (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
  have hKpos : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hSpos := p.S_pos; have hApos := p.A_pos; have hHpos := p.H_pos; have hEpos := p.E_pos
  have hbound : 120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ) ≤
      (12 * (10 : ℝ) ^ 17) * (S : ℝ) ^ 11 * (A : ℝ) ^ 8 * (H : ℝ) ^ 19 * p.E ^ 7 := by
    calc
      120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)
          ≤ 120 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
            ((10 : ℝ) ^ 16 * (S : ℝ) ^ 10 * (A : ℝ) ^ 7 * (H : ℝ) ^ 18 * p.E ^ 7) := by
        gcongr; exact p.K_max_le_poly
      _ = (12 * (10 : ℝ) ^ 17) * (S : ℝ) ^ 11 * (A : ℝ) ^ 8 * (H : ℝ) ^ 19 * p.E ^ 7 := by ring
  have hl1 := Real.log_le_log (by positivity) hbound
  have hlogR : Real.log ((12 * (10 : ℝ) ^ 17) * (S : ℝ) ^ 11 * (A : ℝ) ^ 8 * (H : ℝ) ^ 19 * p.E ^ 7) =
      Real.log (12 * (10 : ℝ) ^ 17) + 11 * Real.log (S : ℝ) + 8 * Real.log (A : ℝ) +
        19 * Real.log (H : ℝ) + 7 * Real.log p.E := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlogR] at hl1
  have hc : Real.log (12 * (10 : ℝ) ^ 17) ≤ 42 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
  have hlogS := Real.log_le_sub_one_of_pos p.S_pos
  have hlogA := Real.log_le_sub_one_of_pos p.A_pos
  have hlogH := Real.log_le_sub_one_of_pos p.H_pos
  have hlogE := Real.log_le_sub_one_of_pos p.E_pos
  have hX1 := p.SAHE_ge_S
  have hX2 := p.SAHE_ge_A
  have hX3 := p.SAHE_ge_H
  have hX4 := p.SAHE_ge_E
  have hX0 := p.SAHE_ge_one
  linarith

lemma B_occ_le_poly (p : AlgoParams S A H ε) :
    (p.B_occ : ℝ) ≤ (10 : ℝ) ^ 11 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 5 := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one
  have hK : (1 : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hceil : (p.B_occ : ℝ) ≤ (8 / p.delta_reach ^ 2) * Real.log (120 * (S : ℝ) * (p.K_max : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by have := p.delta_reach_pos; positivity)
      (Real.log_nonneg (by nlinarith))))
  have hlog_le : Real.log (120 * (S : ℝ) * (p.K_max : ℝ)) ≤ 90 * (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E := by
    refine le_trans (Real.log_le_log (by positivity) ?_) p.log_120_HSA_K_max_le
    have hAH : (1 : ℝ) ≤ (A : ℝ) * (H : ℝ) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hAH (by positivity : 0 ≤ 120 * (S : ℝ) * (p.K_max : ℝ))
    linarith
  have hval : (8 / p.delta_reach ^ 2) * (90 * (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E) =
      720 * 9600 ^ 2 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 5 := by
    unfold delta_reach; field_simp; ring
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 5 :=
    p.monomial_ge_one 5 3 11 5
  have hmul := mul_le_mul_of_nonneg_left hlog_le (by have := p.delta_reach_pos; positivity : 0 ≤ 8 / p.delta_reach ^ 2)
  linarith

lemma B_steer_le_poly (p : AlgoParams S A H ε) :
    (p.B_steer : ℝ) ≤ 3 * (10 : ℝ) ^ 57 * (S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23 := by
  have hK : (1 : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hmHSA : (1 : ℝ) ≤ (H : ℝ) * (S : ℝ) * (A : ℝ) := by
    have := p.monomial_ge_one 1 1 1 0; simp only [pow_one, pow_zero, mul_one] at this; linarith
  have hlog_nn : 0 ≤ Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hceil : (p.B_steer : ℝ) ≤
      (8 * (A : ℝ) / p.eps_conc ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by have := p.A_pos; have := p.eps_conc_pos; positivity) hlog_nn))
  have he : 1 / p.eps_conc ≤ (12 / 10) * (10 : ℝ) ^ 27 * (S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11 :=
    p.inv_eps_theta_le_poly
  have hsq : 1 / p.eps_conc ^ 2 ≤
      ((12 / 10) * (10 : ℝ) ^ 27) ^ 2 * (S : ℝ) ^ 26 * (A : ℝ) ^ 20 * (H : ℝ) ^ 58 * p.E ^ 22 := by
    have h1 := pow_le_pow_left₀ (by have := p.eps_conc_pos; positivity) he 2
    have hpow : (1 / p.eps_conc) ^ 2 = 1 / p.eps_conc ^ 2 := by ring
    rw [hpow] at h1
    calc
      1 / p.eps_conc ^ 2 ≤ ((12 / 10) * (10 : ℝ) ^ 27 * (S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11) ^ 2 := h1
      _ = ((12 / 10) * (10 : ℝ) ^ 27) ^ 2 * (S : ℝ) ^ 26 * (A : ℝ) ^ 20 * (H : ℝ) ^ 58 * p.E ^ 22 := by ring
  have hlog := p.log_120_HSA_K_max_le
  have hterm : (8 * (A : ℝ) / p.eps_conc ^ 2) *
      Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) ≤
      (720 * ((12 / 10) * (10 : ℝ) ^ 27) ^ 2) *
        ((S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23) := by
    have hrew : 8 * (A : ℝ) / p.eps_conc ^ 2 = 8 * (A : ℝ) * (1 / p.eps_conc ^ 2) := by ring
    rw [hrew]
    calc
      8 * (A : ℝ) * (1 / p.eps_conc ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ))
          ≤ 8 * (A : ℝ) * (((12 / 10) * (10 : ℝ) ^ 27) ^ 2 * (S : ℝ) ^ 26 * (A : ℝ) ^ 20 * (H : ℝ) ^ 58 * p.E ^ 22) *
            (90 * (S : ℝ) * (A : ℝ) * (H : ℝ) * p.E) := by
        gcongr
      _ = (720 * ((12 / 10) * (10 : ℝ) ^ 27) ^ 2) *
            ((S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23) := by ring
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23 :=
    p.monomial_ge_one 27 22 59 23
  have hnum : (720 * ((12 / 10) * (10 : ℝ) ^ 27) ^ 2 + 1 : ℝ) ≤ 3 * (10 : ℝ) ^ 57 := by norm_num
  have hfac : 0 ≤ (S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23 := by positivity
  calc
    (p.B_steer : ℝ) ≤ (720 * ((12 / 10) * (10 : ℝ) ^ 27) ^ 2) *
        ((S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23) +
        1 * ((S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23) := by linarith
    _ = (720 * ((12 / 10) * (10 : ℝ) ^ 27) ^ 2 + 1) *
        ((S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23) := by ring
    _ ≤ (3 * (10 : ℝ) ^ 57) * ((S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23) :=
      mul_le_mul_of_nonneg_right hnum hfac
    _ = 3 * (10 : ℝ) ^ 57 * (S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23 := by ring

lemma B_probe_le_poly (p : AlgoParams S A H ε) :
    (p.B_probe : ℝ) ≤ (10 : ℝ) ^ 9 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 9 * p.E ^ 5 := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hmHSA : (1 : ℝ) ≤ (H : ℝ) * (S : ℝ) * (A : ℝ) := by
    have := p.monomial_ge_one 1 1 1 0; simp only [pow_one, pow_zero, mul_one] at this; linarith
  have hceil : (p.B_probe : ℝ) ≤
      (2 * (H : ℝ) ^ 2 / p.eps_g ^ 2) * Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by have := p.eps_g_pos; positivity)
      (Real.log_nonneg (by linarith))))
  have hlog : Real.log (60 * (H : ℝ) * (S : ℝ) * (A : ℝ)) ≤ 12 * (S : ℝ) * (A : ℝ) * (H : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have h60 : Real.log 60 ≤ 5 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
    have hlogS := Real.log_le_sub_one_of_pos p.S_pos
    have hlogA := Real.log_le_sub_one_of_pos p.A_pos
    have hlogH := Real.log_le_sub_one_of_pos p.H_pos
    have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    have hSH : (1 : ℝ) ≤ (S : ℝ) * (H : ℝ) := by nlinarith
    have hAH : (1 : ℝ) ≤ (A : ℝ) * (H : ℝ) := by nlinarith
    have hS_le : (S : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
    have hA_le : (A : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
    have hH_le : (H : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
    linarith
  have hval : (2 * (H : ℝ) ^ 2 / p.eps_g ^ 2) * (12 * (S : ℝ) * (A : ℝ) * (H : ℝ)) =
      24 * 2400 ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 9 * p.E ^ 4 := by
    unfold eps_g delta_esc; field_simp; ring
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 9 * p.E ^ 5 :=
    p.monomial_ge_one 3 3 9 5
  have hE45 : p.E ^ 4 ≤ p.E ^ 5 := by
    have : p.E ^ 4 * 1 ≤ p.E ^ 4 * p.E := mul_le_mul_of_nonneg_left (le_of_lt hE) (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (by have := p.eps_g_pos; positivity : 0 ≤ 2 * (H : ℝ) ^ 2 / p.eps_g ^ 2)
  have hstep : 24 * 2400 ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 9 * p.E ^ 4 ≤
      24 * 2400 ^ 2 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 9 * p.E ^ 5 := by gcongr
  linarith

lemma B_occ_N_exp_B_probe_le_B_steer (p : AlgoParams S A H ε) :
    p.B_occ + p.N_exp + p.B_probe ≤ p.B_steer := by
  suffices hreal : ((p.B_occ : ℝ) + (p.N_exp : ℝ) + (p.B_probe : ℝ)) ≤ (p.B_steer : ℝ) by
    exact_mod_cast hreal
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hK : (1 : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hlog1 : (1 : ℝ) ≤ Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have hmHSA : (1 : ℝ) ≤ (H : ℝ) * (S : ℝ) * (A : ℝ) := by
      have := p.monomial_ge_one 1 1 1 0; simp only [pow_one, pow_zero, mul_one] at this; linarith
    have he4 := exp_one_le_four
    nlinarith
  have hBst_lb : 8 * (A : ℝ) / p.eps_conc ^ 2 ≤ (p.B_steer : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    calc
      8 * (A : ℝ) / p.eps_conc ^ 2 = (8 * (A : ℝ) / p.eps_conc ^ 2) * 1 := (mul_one _).symm
      _ ≤ (8 * (A : ℝ) / p.eps_conc ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog1 (by have := p.eps_conc_pos; positivity)
  have hinv_lb : (10 : ℝ) ^ 11 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 4 ≤ 1 / p.eps_conc := by
    have heq : 1 / p.eps_conc = 160 * (H : ℝ) * (p.K_max : ℝ) * (1 / p.kappa) := by
      unfold eps_conc nu_max
      have := p.kappa_pos; have := p.H_pos
      have hKp : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
      field_simp; ring
    rw [heq, p.inv_kappa_eq]
    have hnum : (10 : ℝ) ^ 11 ≤ 160 * 737280000 := by norm_num
    calc
      (10 : ℝ) ^ 11 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 4
          ≤ (160 * 737280000) * ((S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 4) := by
        have hfac : 0 ≤ (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 4 := by positivity
        calc
          (10 : ℝ) ^ 11 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 4
              = (10 : ℝ) ^ 11 * ((S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 4) := by ring
          _ ≤ (160 * 737280000) * ((S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 4) :=
            mul_le_mul_of_nonneg_right hnum hfac
      _ = 160 * (H : ℝ) * 1 * (737280000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 10 * p.E ^ 4) := by ring
      _ ≤ 160 * (H : ℝ) * (p.K_max : ℝ) * (737280000 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 10 * p.E ^ 4) := by
        gcongr
  have hBst_lb2 : 8 * (10 : ℝ) ^ 22 * (S : ℝ) ^ 6 * (A : ℝ) ^ 7 * (H : ℝ) ^ 22 * p.E ^ 8 ≤ (p.B_steer : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hinv_lb 2
    have hpow : (1 / p.eps_conc) ^ 2 = 1 / p.eps_conc ^ 2 := by ring
    rw [hpow] at hsq
    calc
      8 * (10 : ℝ) ^ 22 * (S : ℝ) ^ 6 * (A : ℝ) ^ 7 * (H : ℝ) ^ 22 * p.E ^ 8
          = 8 * (A : ℝ) * ((10 : ℝ) ^ 11 * (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 4) ^ 2 := by ring
      _ ≤ 8 * (A : ℝ) * (1 / p.eps_conc ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 8 * (A : ℝ) / p.eps_conc ^ 2 := by ring
      _ ≤ (p.B_steer : ℝ) := hBst_lb
  have hsum_ub : (p.B_occ : ℝ) + (p.N_exp : ℝ) + (p.B_probe : ℝ) ≤
      2 * (10 : ℝ) ^ 11 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 5 := by
    have h1 := p.B_occ_le_poly
    have h2 := p.N_exp_le_poly
    have h3 := p.B_probe_le_poly
    have hN : (S : ℝ) ^ 2 * (A : ℝ) * (H : ℝ) ^ 3 * p.E ^ 2 ≤
        (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 5 := by
      have : (S : ℝ) ^ 2 ≤ (S : ℝ) ^ 5 := pow_le_pow_right₀ hS (by norm_num)
      have : (A : ℝ) ^ 1 ≤ (A : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : (H : ℝ) ^ 3 ≤ (H : ℝ) ^ 11 := pow_le_pow_right₀ hH (by norm_num)
      have : p.E ^ 2 ≤ p.E ^ 5 := pow_le_pow_right₀ (le_of_lt hE) (by norm_num)
      simp only [pow_one] at *
      gcongr
    have hP : (S : ℝ) ^ 3 * (A : ℝ) ^ 3 * (H : ℝ) ^ 9 * p.E ^ 5 ≤
        (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 5 := by
      have : (S : ℝ) ^ 3 ≤ (S : ℝ) ^ 5 := pow_le_pow_right₀ hS (by norm_num)
      have : (H : ℝ) ^ 9 ≤ (H : ℝ) ^ 11 := pow_le_pow_right₀ hH (by norm_num)
      gcongr
    linarith
  have hcomp : 2 * (10 : ℝ) ^ 11 * (S : ℝ) ^ 5 * (A : ℝ) ^ 3 * (H : ℝ) ^ 11 * p.E ^ 5 ≤
      8 * (10 : ℝ) ^ 22 * (S : ℝ) ^ 6 * (A : ℝ) ^ 7 * (H : ℝ) ^ 22 * p.E ^ 8 := by
    have : (S : ℝ) ^ 5 ≤ (S : ℝ) ^ 6 := pow_le_pow_right₀ hS (by norm_num)
    have : (A : ℝ) ^ 3 ≤ (A : ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (H : ℝ) ^ 11 ≤ (H : ℝ) ^ 22 := pow_le_pow_right₀ hH (by norm_num)
    have : p.E ^ 5 ≤ p.E ^ 8 := pow_le_pow_right₀ (le_of_lt hE) (by norm_num)
    have : (2 * (10 : ℝ) ^ 11 : ℝ) ≤ 8 * (10 : ℝ) ^ 22 := by norm_num
    gcongr
  linarith

lemma B_meas_le_poly (p : AlgoParams S A H ε) :
    (p.B_meas : ℝ) ≤ 2 * (10 : ℝ) ^ 71 * (S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28 := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hinv_eta : 1 / p.eta_probe ≤ 4 * (10 : ℝ) ^ 27 * (S : ℝ) ^ 14 * (A : ℝ) ^ 10 * (H : ℝ) ^ 31 * p.E ^ 11 := by
    have hε0 := p.eps_theta_pos
    have heq : 1 / p.eta_probe = 2 * Real.sqrt 2 * (H : ℝ) ^ 2 * (S : ℝ) * (1 / p.eps_theta) := by
      unfold eta_probe; field_simp
    rw [heq]
    have hsq : Real.sqrt 2 ≤ 3 / 2 := le_of_lt sqrt_two_lt_three_halves
    have he := p.inv_eps_theta_le_poly
    calc
      2 * Real.sqrt 2 * (H : ℝ) ^ 2 * (S : ℝ) * (1 / p.eps_theta)
          ≤ 2 * (3 / 2) * (H : ℝ) ^ 2 * (S : ℝ) *
            ((12 / 10) * (10 : ℝ) ^ 27 * (S : ℝ) ^ 13 * (A : ℝ) ^ 10 * (H : ℝ) ^ 29 * p.E ^ 11) := by gcongr
      _ = (36 / 10) * (10 : ℝ) ^ 27 * (S : ℝ) ^ 14 * (A : ℝ) ^ 10 * (H : ℝ) ^ 31 * p.E ^ 11 := by ring
      _ ≤ 4 * (10 : ℝ) ^ 27 * (S : ℝ) ^ 14 * (A : ℝ) ^ 10 * (H : ℝ) ^ 31 * p.E ^ 11 := by
        have hfac : 0 ≤ (10 : ℝ) ^ 27 * (S : ℝ) ^ 14 * (A : ℝ) ^ 10 * (H : ℝ) ^ 31 * p.E ^ 11 := by positivity
        linarith
  have hinv_tau : 1 / p.tau ≤ 5 * (10 : ℝ) ^ 34 * (S : ℝ) ^ 16 * (A : ℝ) ^ 12 * (H : ℝ) ^ 37 * p.E ^ 14 := by
    have heq : 1 / p.tau =
        4 * 30 ^ 2 * 2880 * (S : ℝ) ^ 2 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 3 * (1 / p.eta_probe) := by
      unfold tau eps_meas delta_esc
      have := p.eta_probe_pos; have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos
      field_simp
    rw [heq]
    have hnum : (4 * 30 ^ 2 * 2880 * (4 * (10 : ℝ) ^ 27) : ℝ) ≤ 5 * (10 : ℝ) ^ 34 := by norm_num
    calc
      4 * 30 ^ 2 * 2880 * (S : ℝ) ^ 2 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 3 * (1 / p.eta_probe)
          ≤ 4 * 30 ^ 2 * 2880 * (S : ℝ) ^ 2 * (A : ℝ) ^ 2 * (H : ℝ) ^ 6 * p.E ^ 3 *
            (4 * (10 : ℝ) ^ 27 * (S : ℝ) ^ 14 * (A : ℝ) ^ 10 * (H : ℝ) ^ 31 * p.E ^ 11) := by gcongr
      _ = (4 * 30 ^ 2 * 2880 * (4 * (10 : ℝ) ^ 27)) *
            ((S : ℝ) ^ 16 * (A : ℝ) ^ 12 * (H : ℝ) ^ 37 * p.E ^ 14) := by ring
      _ ≤ (5 * (10 : ℝ) ^ 34) * ((S : ℝ) ^ 16 * (A : ℝ) ^ 12 * (H : ℝ) ^ 37 * p.E ^ 14) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 5 * (10 : ℝ) ^ 34 * (S : ℝ) ^ 16 * (A : ℝ) ^ 12 * (H : ℝ) ^ 37 * p.E ^ 14 := by ring
  have hlog : Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) ≤ 12 * (S : ℝ) * (A : ℝ) * (H : ℝ) := by
    have hHS : (0 : ℝ) ≤ (H : ℝ) * (S : ℝ) := by positivity
    have hle : 120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1) ≤ 240 * (H : ℝ) * (S : ℝ) * (A : ℝ) := by
      have : (A : ℝ) + 1 ≤ 2 * (A : ℝ) := by linarith
      nlinarith
    refine le_trans (Real.log_le_log (by positivity) hle) ?_
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have h240 : Real.log 240 ≤ 6 := log_le_of_le_exp_nat (by norm_num) (by norm_num)
    have hlogS := Real.log_le_sub_one_of_pos p.S_pos
    have hlogA := Real.log_le_sub_one_of_pos p.A_pos
    have hlogH := Real.log_le_sub_one_of_pos p.H_pos
    have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    have hSH : (1 : ℝ) ≤ (S : ℝ) * (H : ℝ) := by nlinarith
    have hAH : (1 : ℝ) ≤ (A : ℝ) * (H : ℝ) := by nlinarith
    have hS_le : (S : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
    have hA_le : (A : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
    have hH_le : (H : ℝ) ≤ (S : ℝ) * (A : ℝ) * (H : ℝ) := by nlinarith
    linarith
  have hlog_nn : 0 ≤ Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) := by
    have hHS : (1 : ℝ) ≤ (H : ℝ) * (S : ℝ) := by nlinarith
    exact Real.log_nonneg (by nlinarith)
  have hceil : (p.B_meas : ℝ) ≤
      (1 / (2 * p.tau ^ 2)) * Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by have := p.tau_pos; positivity) hlog_nn))
  have hsq := pow_le_pow_left₀ (by have := p.tau_pos; positivity) hinv_tau 2
  have hpow : (1 / p.tau) ^ 2 = 1 / p.tau ^ 2 := by ring
  rw [hpow] at hsq
  have h1 : (1 : ℝ) ≤ (S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28 :=
    p.monomial_ge_one 33 25 75 28
  have hrew : (1 / (2 * p.tau ^ 2)) * Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) =
      (1 / 2) * (1 / p.tau ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) := by ring
  have hmain : (1 / 2) * (1 / p.tau ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1)) ≤
      (15 * (10 : ℝ) ^ 69) * ((S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28) := by
    calc
      (1 / 2) * (1 / p.tau ^ 2) * Real.log (120 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1))
          ≤ (1 / 2) * (5 * (10 : ℝ) ^ 34 * (S : ℝ) ^ 16 * (A : ℝ) ^ 12 * (H : ℝ) ^ 37 * p.E ^ 14) ^ 2 *
            (12 * (S : ℝ) * (A : ℝ) * (H : ℝ)) := by
        gcongr
      _ = (15 * (10 : ℝ) ^ 69) * ((S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28) := by ring
  have hnum : (15 * (10 : ℝ) ^ 69 + 1 : ℝ) ≤ 2 * (10 : ℝ) ^ 71 := by norm_num
  calc
    (p.B_meas : ℝ) ≤ (15 * (10 : ℝ) ^ 69) * ((S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28) +
        1 * ((S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28) := by linarith
    _ = (15 * (10 : ℝ) ^ 69 + 1) * ((S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28) := by ring
    _ ≤ (2 * (10 : ℝ) ^ 71) * ((S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 2 * (10 : ℝ) ^ 71 * (S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28 := by ring

-- Explicit episode cap: total episodes across all phases <= P_poly
theorem total_episodes_le_P_poly (p : AlgoParams S A H ε) :
    ((p.R_max * (H * (p.B_occ + p.M_steer * p.B_steer) + p.N_exp) +
      H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) +
      H * (p.B_occ + p.M_steer * p.B_steer) : ℕ) : ℝ) ≤ P_poly S A H p.E := by
  have hS := p.S_ge_one; have hA := p.A_ge_two; have hH := p.H_ge_one; have hE := p.E_gt_one
  have hBsum := p.B_occ_N_exp_B_probe_le_B_steer
  have hnat :
      p.R_max * (H * (p.B_occ + p.M_steer * p.B_steer) + p.N_exp) +
        H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) +
        H * (p.B_occ + p.M_steer * p.B_steer) ≤
      (p.R_max + H * S + 1) * (H * (p.M_steer + 1) + 1) * p.B_steer + 2 * H * S * p.B_meas := by
    have h1 : H * (p.B_occ + p.M_steer * p.B_steer) + p.N_exp ≤ (H * (p.M_steer + 1) + 1) * p.B_steer := by
      have : p.B_occ ≤ p.B_steer := by omega
      have : p.N_exp ≤ p.B_steer := by omega
      nlinarith
    have h2 : H * (p.B_occ + p.M_steer * p.B_steer) + p.B_probe ≤ (H * (p.M_steer + 1) + 1) * p.B_steer := by
      have : p.B_occ ≤ p.B_steer := by omega
      have : p.B_probe ≤ p.B_steer := by omega
      nlinarith
    have h3 : H * (p.B_occ + p.M_steer * p.B_steer) ≤ (H * (p.M_steer + 1) + 1) * p.B_steer := by
      have : p.B_occ ≤ p.B_steer := by omega
      nlinarith
    have hm1 := Nat.mul_le_mul_left p.R_max h1
    have hm2 := Nat.mul_le_mul_left (H * S) h2
    have hsplit : H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) =
        H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + p.B_probe) + 2 * H * S * p.B_meas := by ring
    have hrhs : (p.R_max + H * S + 1) * (H * (p.M_steer + 1) + 1) * p.B_steer =
        p.R_max * ((H * (p.M_steer + 1) + 1) * p.B_steer) +
        H * S * ((H * (p.M_steer + 1) + 1) * p.B_steer) +
        (H * (p.M_steer + 1) + 1) * p.B_steer := by ring
    omega
  have hcast :
      ((p.R_max * (H * (p.B_occ + p.M_steer * p.B_steer) + p.N_exp) +
        H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) +
        H * (p.B_occ + p.M_steer * p.B_steer) : ℕ) : ℝ) ≤
      ((p.R_max : ℝ) + (H : ℝ) * (S : ℝ) + 1) * ((H : ℝ) * ((p.M_steer : ℝ) + 1) + 1) * (p.B_steer : ℝ) +
        2 * (H : ℝ) * (S : ℝ) * (p.B_meas : ℝ) := by
    exact_mod_cast hnat
  have hK1 : ((p.R_max : ℝ) + (H : ℝ) * (S : ℝ) + 1) * ((H : ℝ) * ((p.M_steer : ℝ) + 1) + 1) ≤
      (p.K_max : ℝ) := by
    unfold K_max; push_cast; nlinarith
  have hterm1 : (p.K_max : ℝ) * (p.B_steer : ℝ) ≤
      3 * (10 : ℝ) ^ 73 * (S : ℝ) ^ 37 * (A : ℝ) ^ 29 * (H : ℝ) ^ 77 * p.E ^ 30 := by
    calc
      (p.K_max : ℝ) * (p.B_steer : ℝ)
          ≤ ((10 : ℝ) ^ 16 * (S : ℝ) ^ 10 * (A : ℝ) ^ 7 * (H : ℝ) ^ 18 * p.E ^ 7) *
            (3 * (10 : ℝ) ^ 57 * (S : ℝ) ^ 27 * (A : ℝ) ^ 22 * (H : ℝ) ^ 59 * p.E ^ 23) :=
        mul_le_mul p.K_max_le_poly p.B_steer_le_poly (by positivity) (by positivity)
      _ = 3 * (10 : ℝ) ^ 73 * (S : ℝ) ^ 37 * (A : ℝ) ^ 29 * (H : ℝ) ^ 77 * p.E ^ 30 := by ring
  have hterm2 : 2 * (H : ℝ) * (S : ℝ) * (p.B_meas : ℝ) ≤
      4 * (10 : ℝ) ^ 71 * (S : ℝ) ^ 37 * (A : ℝ) ^ 29 * (H : ℝ) ^ 77 * p.E ^ 30 := by
    have hBm := p.B_meas_le_poly
    have hpow : (S : ℝ) ^ 34 * (A : ℝ) ^ 25 * (H : ℝ) ^ 76 * p.E ^ 28 ≤
        (S : ℝ) ^ 37 * (A : ℝ) ^ 29 * (H : ℝ) ^ 77 * p.E ^ 30 := by
      have : (S : ℝ) ^ 34 ≤ (S : ℝ) ^ 37 := pow_le_pow_right₀ hS (by norm_num)
      have : (A : ℝ) ^ 25 ≤ (A : ℝ) ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : (H : ℝ) ^ 76 ≤ (H : ℝ) ^ 77 := pow_le_pow_right₀ hH (by norm_num)
      have : p.E ^ 28 ≤ p.E ^ 30 := pow_le_pow_right₀ (le_of_lt hE) (by norm_num)
      gcongr
    calc
      2 * (H : ℝ) * (S : ℝ) * (p.B_meas : ℝ)
          ≤ 2 * (H : ℝ) * (S : ℝ) *
            (2 * (10 : ℝ) ^ 71 * (S : ℝ) ^ 33 * (A : ℝ) ^ 25 * (H : ℝ) ^ 75 * p.E ^ 28) := by gcongr
      _ = 4 * (10 : ℝ) ^ 71 * ((S : ℝ) ^ 34 * (A : ℝ) ^ 25 * (H : ℝ) ^ 76 * p.E ^ 28) := by ring
      _ ≤ 4 * (10 : ℝ) ^ 71 * ((S : ℝ) ^ 37 * (A : ℝ) ^ 29 * (H : ℝ) ^ 77 * p.E ^ 30) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 4 * (10 : ℝ) ^ 71 * (S : ℝ) ^ 37 * (A : ℝ) ^ 29 * (H : ℝ) ^ 77 * p.E ^ 30 := by ring
  unfold P_poly
  have hfac : 0 ≤ (S : ℝ) ^ 37 * (A : ℝ) ^ 29 * (H : ℝ) ^ 77 * p.E ^ 30 := by positivity
  have hstep1 : ((p.R_max : ℝ) + (H : ℝ) * (S : ℝ) + 1) * ((H : ℝ) * ((p.M_steer : ℝ) + 1) + 1) * (p.B_steer : ℝ) ≤
      (p.K_max : ℝ) * (p.B_steer : ℝ) := mul_le_mul_of_nonneg_right hK1 (by positivity)
  linarith

end AlgoParams

end
end FrontierRL.ReinforceBonus594

namespace FrontierRL.ReinforceBonus594

open scoped BigOperators ENNReal NNReal
open MeasureTheory Finset

noncomputable section

-- Section 11: Escape MDP, Exact Dynamic Programming, Empirical Buffers, and Policy Smoothing

-- 11.1 Escape MDP on Option (Fin S) (none = absorbing sink s_sink, some s = state s)
structure EscMDP (S A H : ℕ) where
  trans : Fin S → Fin A → Option (Fin S) → ℝ
  trans_nonneg : ∀ s a o, 0 ≤ trans s a o
  trans_sum : ∀ s a, ∑ o : Option (Fin S), trans s a o = 1

def escVaux {S A H : ℕ} (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) : ℕ → Option (Fin S) → ℝ
  | 0, _ => 0
  | _, none => 0
  | rem + 1, some s =>
      if hlt : H - (rem + 1) < H then
        let h : Fin H := ⟨H - (rem + 1), hlt⟩
        ∑ a : Fin A, π h s a *
          (r h s a + ∑ s' : Fin S, E.trans s a (some s') * escVaux E r π rem (some s'))
      else 0

def escV {S A H : ℕ} (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) (k : ℕ) (o : Option (Fin S)) : ℝ :=
  if k ≤ H then escVaux E r π (H - k) o else 0

lemma escV_none {S A H : ℕ} (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) (k : ℕ) : escV E r π k none = 0 := by
  unfold escV
  split_ifs
  · cases H - k <;> rfl
  · rfl

lemma escV_H {S A H : ℕ} (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) (o : Option (Fin S)) : escV E r π H o = 0 := by
  simp [escV, escVaux]

lemma escV_eq_sum {S A H : ℕ} (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    (π : MarkovPolicy S A H) (h : Fin H) (s : Fin S) :
    escV E r π h.1 (some s) =
      ∑ a : Fin A, π h s a *
        (r h s a + ∑ s' : Fin S, E.trans s a (some s') * escV E r π (h.1 + 1) (some s')) := by
  have hle : h.1 ≤ H := Nat.le_of_lt h.2
  have hle1 : h.1 + 1 ≤ H := h.2
  have hsub : H - h.1 = (H - (h.1 + 1)) + 1 := by omega
  have hsub2 : H - ((H - (h.1 + 1)) + 1) = h.1 := by omega
  unfold escV
  rw [if_pos hle, hsub]
  conv_lhs => unfold escVaux
  have hlt : H - (H - (h.1 + 1) + 1) < H := by omega
  rw [dif_pos hlt]
  have hfin : (⟨H - (H - (h.1 + 1) + 1), hlt⟩ : Fin H) = h := Fin.ext hsub2
  simp_rw [hfin, if_pos hle1]

def escVoptAux {S A H : ℕ} (hA : 1 ≤ A) (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ) :
    ℕ → Option (Fin S) → ℝ
  | 0, _ => 0
  | _, none => 0
  | rem + 1, some s =>
      if hlt : H - (rem + 1) < H then
        let h : Fin H := ⟨H - (rem + 1), hlt⟩
        let q : Fin A → ℝ := fun a =>
          r h s a + ∑ s' : Fin S, E.trans s a (some s') * escVoptAux hA E r rem (some s')
        q (argmaxFin hA q)
      else 0

def escVopt {S A H : ℕ} (hA : 1 ≤ A) (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    (k : ℕ) (o : Option (Fin S)) : ℝ :=
  if k ≤ H then escVoptAux hA E r (H - k) o else 0

lemma escVopt_H {S A H : ℕ} (hA : 1 ≤ A) (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    (o : Option (Fin S)) : escVopt hA E r H o = 0 := by
  simp [escVopt, escVoptAux]

lemma escVopt_eq_max {S A H : ℕ} (hA : 1 ≤ A) (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    (h : Fin H) (s : Fin S) :
    let q : Fin A → ℝ := fun a =>
      r h s a + ∑ s' : Fin S, E.trans s a (some s') * escVopt hA E r (h.1 + 1) (some s')
    escVopt hA E r h.1 (some s) = q (argmaxFin hA q) := by
  intro q
  have hle : h.1 ≤ H := Nat.le_of_lt h.2
  have hle1 : h.1 + 1 ≤ H := h.2
  have hsub : H - h.1 = (H - (h.1 + 1)) + 1 := by omega
  have hsub2 : H - ((H - (h.1 + 1)) + 1) = h.1 := by omega
  unfold escVopt
  rw [if_pos hle, hsub]
  conv_lhs => unfold escVoptAux
  have hlt : H - (H - (h.1 + 1) + 1) < H := by omega
  rw [dif_pos hlt]
  have hfin : (⟨H - (H - (h.1 + 1) + 1), hlt⟩ : Fin H) = h := Fin.ext hsub2
  have hq : (fun a : Fin A =>
      r ⟨H - (H - (h.1 + 1) + 1), hlt⟩ s a +
        ∑ s' : Fin S, E.trans s a (some s') * escVoptAux hA E r (H - (h.1 + 1)) (some s')) = q := by
    funext a
    dsimp only [q]
    rw [hfin]
    congr 1
    apply Finset.sum_congr rfl
    intro s' _
    unfold escVopt
    rw [if_pos hle1]
  simp only [hq]
  exact congrFun hq (argmaxFin hA q)

def detToPolicy {S A H : ℕ} (d : Fin H → Fin S → Fin A) : MarkovPolicy S A H :=
  fun h s a => if a = d h s then 1 else 0

lemma detToPolicy_valid {S A H : ℕ} (d : Fin H → Fin S → Fin A) :
    IsValidPolicy (detToPolicy d) := by
  constructor
  · intro h s a; unfold detToPolicy; split_ifs <;> norm_num
  · intro h s; unfold detToPolicy; simp

def escOptDet {S A H : ℕ} (hA : 1 ≤ A) (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ) :
    Fin H → Fin S → Fin A :=
  fun h s =>
    argmaxFin hA (fun a =>
      r h s a + ∑ s' : Fin S, E.trans s a (some s') * escVopt hA E r (h.1 + 1) (some s'))

lemma escV_le_escVopt {S A H : ℕ} (hA : 1 ≤ A) (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    ∀ (k : ℕ), k ≤ H → ∀ s : Fin S,
      escV E r π k (some s) ≤ escVopt hA E r k (some s) := by
  suffices hrem : ∀ (rem : ℕ), rem ≤ H → ∀ s : Fin S,
      escV E r π (H - rem) (some s) ≤ escVopt hA E r (H - rem) (some s) by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    rwa [show H - (H - k) = k by omega] at h1
  intro rem
  induction rem with
  | zero => intro _ s; simp [escV_H, escVopt_H]
  | succ rem ih =>
    intro hle s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [show H - (rem + 1) = h.1 from rfl, escV_eq_sum, escVopt_eq_max]
    set q : Fin A → ℝ := fun a =>
      r h s a + ∑ s' : Fin S, E.trans s a (some s') * escVopt hA E r (h.1 + 1) (some s')
    calc
      ∑ a : Fin A, π h s a *
          (r h s a + ∑ s' : Fin S, E.trans s a (some s') * escV E r π (h.1 + 1) (some s'))
          ≤ ∑ a : Fin A, π h s a * q a := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (hπ.1 h s a)
        dsimp only [q]
        apply add_le_add_left
        apply Finset.sum_le_sum
        intro s' _
        rw [hstep]
        exact mul_le_mul_of_nonneg_left (ih (by omega) s') (E.trans_nonneg s a (some s'))
      _ ≤ ∑ a : Fin A, π h s a * q (argmaxFin hA q) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (le_argmaxFin hA q a) (hπ.1 h s a))
      _ = q (argmaxFin hA q) := by rw [← Finset.sum_mul, hπ.2, one_mul]

lemma escV_escOptDet {S A H : ℕ} (hA : 1 ≤ A) (E : EscMDP S A H) (r : Fin H → Fin S → Fin A → ℝ) :
    ∀ (k : ℕ), k ≤ H → ∀ s : Fin S,
      escV E r (detToPolicy (escOptDet hA E r)) k (some s) = escVopt hA E r k (some s) := by
  suffices hrem : ∀ (rem : ℕ), rem ≤ H → ∀ s : Fin S,
      escV E r (detToPolicy (escOptDet hA E r)) (H - rem) (some s) =
        escVopt hA E r (H - rem) (some s) by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    rwa [show H - (H - k) = k by omega] at h1
  intro rem
  induction rem with
  | zero => intro _ s; simp [escV_H, escVopt_H]
  | succ rem ih =>
    intro hle s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [show H - (rem + 1) = h.1 from rfl, escV_eq_sum, escVopt_eq_max]
    simp_rw [hstep, ih (by omega), ← hstep]
    unfold detToPolicy
    simp [escOptDet]

-- 11.3 Empirical Transition Buffers and Escape MDPs
abbrev TransBuf (S A : ℕ) := Fin S → Fin A → List (Fin S)

def isKnown {S A : ℕ} (m : ℕ) (buf : TransBuf S A) (s : Fin S) (a : Fin A) : Bool :=
  decide (m ≤ (buf s a).length)

def empTrans {S A : ℕ} (m : ℕ) (buf : TransBuf S A) (s : Fin S) (a : Fin A) (s' : Fin S) : ℝ :=
  (((buf s a).take m).count s' : ℝ) / (m : ℝ)

lemma sum_list_count_fin {S : ℕ} (l : List (Fin S)) :
    ∑ s' : Fin S, l.count s' = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih]
    have h1 : ∑ s' : Fin S, (if (x == s') = true then 1 else 0) = 1 := by
      have hterm : ∀ s' : Fin S, (if (x == s') = true then (1 : ℕ) else 0) = if s' = x then 1 else 0 := by
        intro s'; by_cases h : s' = x
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      simp
    have h2 : ∑ s' : Fin S, (if (x == s') = true then 1 else 0) =
        ∑ s' : Fin S, (if (x == s') then 1 else 0) := rfl
    omega

def empEscMDP {S A H : ℕ} {m : ℕ} (hm : 1 ≤ m) (buf : TransBuf S A) : EscMDP S A H where
  trans s a o :=
    if isKnown m buf s a = true then
      match o with
      | none => 0
      | some s' => empTrans m buf s a s'
    else
      match o with
      | none => 1
      | some _ => 0
  trans_nonneg s a o := by
    split_ifs
    · cases o with
      | none => exact le_rfl
      | some s' => unfold empTrans; positivity
    · cases o <;> norm_num
  trans_sum s a := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [Fintype.sum_option]
    split_ifs with hk
    · have hlen : m ≤ (buf s a).length := of_decide_eq_true hk
      simp only [zero_add]
      unfold empTrans
      rw [← Finset.sum_div]
      have hcnt : (∑ s' : Fin S, (((buf s a).take m).count s' : ℝ)) = (m : ℝ) := by
        have hnat : ∑ s' : Fin S, ((buf s a).take m).count s' = m := by
          rw [sum_list_count_fin, List.length_take, Nat.min_eq_left hlen]
        exact_mod_cast hnat
      rw [hcnt, div_self (ne_of_gt hm_pos)]
    · simp

def trueEscMDP {S A H : ℕ} (M : TabularMDP S A H) (known : Fin S → Fin A → Bool) : EscMDP S A H where
  trans s a o :=
    if known s a = true then
      match o with
      | none => 0
      | some s' => M.trans s a s'
    else
      match o with
      | none => 1
      | some _ => 0
  trans_nonneg s a o := by
    split_ifs
    · cases o with
      | none => exact le_rfl
      | some s' => exact M.trans_nonneg s a s'
    · cases o <;> norm_num
  trans_sum s a := by
    rw [Fintype.sum_option]
    split_ifs
    · simp [M.trans_sum s a]
    · simp

def escReward {S A H : ℕ} (known : Fin S → Fin A → Bool) : Fin H → Fin S → Fin A → ℝ :=
  fun _ s a => if known s a = true then 0 else 1

def reachReward {S A H : ℕ} (h0 : Fin H) (s0 : Fin S) : Fin H → Fin S → Fin A → ℝ :=
  fun h s _ => if h = h0 ∧ s = s0 then 1 else 0

def escProb {S A H : ℕ} (M : TabularMDP S A H) (known : Fin S → Fin A → Bool)
    (π : MarkovPolicy S A H) : ℝ :=
  ∑ τ : Traj S A H,
    if (∃ h : Fin H, known (τ.states h.castSucc) (τ.actions h) = false) then trajProb M π τ else 0

-- 11.4 Policy Smoothing and Target Logits
def smoothDetPolicy {S A H : ℕ} (γ : ℝ) (d : Fin H → Fin S → Fin A) : MarkovPolicy S A H :=
  fun h s a => (1 - (A : ℝ) * γ) * (if a = d h s then 1 else 0) + γ

lemma smoothDetPolicy_valid {S A H : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hAγ : (A : ℝ) * γ ≤ 1)
    (d : Fin H → Fin S → Fin A) : IsValidPolicy (smoothDetPolicy γ d) := by
  constructor
  · intro h s a
    unfold smoothDetPolicy
    split_ifs <;> linarith
  · intro h s
    unfold smoothDetPolicy
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

lemma smoothDetPolicy_bounds {S A H : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hAγ : (A : ℝ) * γ ≤ 1)
    (hA : 1 ≤ A) (d : Fin H → Fin S → Fin A) (h : Fin H) (s : Fin S) (a : Fin A) :
    γ ≤ smoothDetPolicy γ d h s a ∧ smoothDetPolicy γ d h s a ≤ 1 := by
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  unfold smoothDetPolicy
  split_ifs
  · constructor <;> nlinarith
  · constructor <;> nlinarith

lemma actionTV_detToPolicy_smooth {S A H : ℕ} (hA : 1 ≤ A) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (d : Fin H → Fin S → Fin A) (h : Fin H) (s : Fin S) :
    actionTV (detToPolicy d h s) (smoothDetPolicy γ d h s) = ((A : ℝ) - 1) * γ := by
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  unfold actionTV detToPolicy smoothDetPolicy
  have hterm : ∀ a : Fin A,
      |(if a = d h s then (1 : ℝ) else 0) - ((1 - (A : ℝ) * γ) * (if a = d h s then 1 else 0) + γ)| =
      if a = d h s then ((A : ℝ) - 1) * γ else γ := by
    intro a
    split_ifs
    · have heq : (1 : ℝ) - ((1 - (A : ℝ) * γ) * 1 + γ) = ((A : ℝ) - 1) * γ := by ring
      rw [heq, abs_of_nonneg (by nlinarith)]
    · have heq : (0 : ℝ) - ((1 - (A : ℝ) * γ) * 0 + γ) = -γ := by ring
      rw [heq, abs_neg, abs_of_nonneg hγ0]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (d h s))]
  simp only [↓reduceIte]
  have herase : ∑ a ∈ Finset.univ.erase (d h s), (if a = d h s then ((A : ℝ) - 1) * γ else γ) =
      ((A : ℝ) - 1) * γ := by
    have hne : ∀ a ∈ Finset.univ.erase (d h s),
        (if a = d h s then ((A : ℝ) - 1) * γ else γ) = γ := fun a ha => if_neg (Finset.ne_of_mem_erase ha)
    rw [Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by rw [Nat.cast_sub hA, Nat.cast_one]
    rw [hcast]
  rw [herase]
  ring

def targetLogits {S A H : ℕ} (π : MarkovPolicy S A H) : Logits S A H :=
  fun h s a => Real.log (π h s a) - (∑ a' : Fin A, Real.log (π h s a')) / (A : ℝ)

lemma targetLogits_inOnePerp {S A H : ℕ} (hA : 1 ≤ A) (π : MarkovPolicy S A H) (h : Fin H) (s : Fin S) :
    InOnePerp (targetLogits π h s) := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  unfold InOnePerp targetLogits
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (ne_of_gt hApos), sub_self]

lemma softmax_targetLogits {S A H : ℕ} {π : MarkovPolicy S A H}
    (hπ : IsValidPolicy π) (hpos : ∀ h s a, 0 < π h s a) (h : Fin H) (s : Fin S) (a : Fin A) :
    softmax (targetLogits π h s) a = π h s a := by
  unfold softmax targetLogits
  set c : ℝ := (∑ a' : Fin A, Real.log (π h s a')) / (A : ℝ)
  have hterm : ∀ a' : Fin A, Real.exp (Real.log (π h s a') - c) = π h s a' * Real.exp (-c) := by
    intro a'
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hpos h s a')]
  simp_rw [hterm, ← Finset.sum_mul, hπ.2, one_mul]
  rw [mul_div_cancel_right₀ _ (ne_of_gt (Real.exp_pos (-c)))]

lemma vecSpan_targetLogits_le {S A H : ℕ} (hA : 1 ≤ A) {π : MarkovPolicy S A H} {γ : ℝ}
    (hγ : 0 < γ) (hbd : ∀ h s a, γ ≤ π h s a ∧ π h s a ≤ 1) (h : Fin H) (s : Fin S) :
    vecSpan hA (targetLogits π h s) ≤ Real.log (1 / γ) := by
  unfold vecSpan targetLogits
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
      (fun a => Real.log (π h s a) - (∑ a' : Fin A, Real.log (π h s a')) / (A : ℝ)) ≤
      0 - (∑ a' : Fin A, Real.log (π h s a')) / (A : ℝ) := by
    refine Finset.sup'_le _ _ (fun a _ => ?_)
    have hlog0 : Real.log (π h s a) ≤ 0 := Real.log_nonpos (le_trans (le_of_lt hγ) (hbd h s a).1) (hbd h s a).2
    linarith
  have hinf : Real.log γ - (∑ a' : Fin A, Real.log (π h s a')) / (A : ℝ) ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
      (fun a => Real.log (π h s a) - (∑ a' : Fin A, Real.log (π h s a')) / (A : ℝ)) := by
    refine Finset.le_inf' _ _ (fun a _ => ?_)
    have hlogγ : Real.log γ ≤ Real.log (π h s a) := Real.log_le_log hγ (hbd h s a).1
    linarith
  rw [one_div, Real.log_inv]
  linarith

def probeTargetPolicy {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (cov : Fin H → Fin S → Fin A) (piHat : Fin H → Fin S → Fin A) (h0 : Fin H) :
    MarkovPolicy S A H :=
  fun h s a =>
    if h.1 < h0.1 then smoothDetPolicy p.gamma cov h s a
    else if h = h0 then 1 / (A : ℝ)
    else smoothDetPolicy p.gamma piHat h s a

lemma probeTargetPolicy_valid {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (cov piHat : Fin H → Fin S → Fin A) (h0 : Fin H) :
    IsValidPolicy (probeTargetPolicy p cov piHat h0) := by
  have hAγ : (A : ℝ) * p.gamma ≤ 1 := by linarith [p.A_gamma_le]
  have hγ0 : 0 ≤ p.gamma := le_of_lt p.gamma_pos
  have hc := smoothDetPolicy_valid hγ0 hAγ cov
  have hp := smoothDetPolicy_valid hγ0 hAγ piHat
  have hApos := p.A_pos
  constructor
  · intro h s a
    unfold probeTargetPolicy
    split_ifs
    · exact hc.1 h s a
    · positivity
    · exact hp.1 h s a
  · intro h s
    unfold probeTargetPolicy
    split_ifs
    · exact hc.2 h s
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hApos]
    · exact hp.2 h s

lemma probeTargetPolicy_bounds {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (cov piHat : Fin H → Fin S → Fin A) (h0 : Fin H) (h : Fin H) (s : Fin S) (a : Fin A) :
    p.gamma ≤ probeTargetPolicy p cov piHat h0 h s a ∧
      probeTargetPolicy p cov piHat h0 h s a ≤ 1 := by
  have hAγ : (A : ℝ) * p.gamma ≤ 1 := by linarith [p.A_gamma_le]
  have hγ0 : 0 ≤ p.gamma := le_of_lt p.gamma_pos
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hApos := p.A_pos
  have hA_ge : (1 : ℝ) ≤ (A : ℝ) := by linarith [p.A_ge_two]
  unfold probeTargetPolicy
  split_ifs
  · exact smoothDetPolicy_bounds hγ0 hAγ hA1 cov h s a
  · constructor
    · rw [le_div_iff₀ hApos]; linarith
    · rw [div_le_one hApos]; exact hA_ge
  · exact smoothDetPolicy_bounds hγ0 hAγ hA1 piHat h s a

lemma targetLogits_probeTargetPolicy_h0 {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (cov piHat : Fin H → Fin S → Fin A) (h0 : Fin H) (s : Fin S) (a : Fin A) :
    targetLogits (probeTargetPolicy p cov piHat h0) h0 s a = 0 := by
  have hApos := p.A_pos
  unfold targetLogits probeTargetPolicy
  simp only [lt_irrefl, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (ne_of_gt hApos), sub_self]

-- Section 12: Complete Path-Only Algorithm State Machine and Deterministic Invariants

-- 12.1 Chronological Capped Transition Buffer Update (exact mirror of accumHistory)
def updateBufStep {S A : ℕ} (m : ℕ) (buf : TransBuf S A) (st : Fin S) (ac : Fin A) (sn : Fin S) :
    TransBuf S A :=
  fun s a =>
    if s = st ∧ a = ac ∧ (buf s a).length < m then buf s a ++ [sn] else buf s a

def updateBufPrefix {S A : ℕ} (m : ℕ) (buf0 : TransBuf S A) :
    (k : ℕ) → PrefixTraj S A k → TransBuf S A
  | 0, _ => buf0
  | k + 1, τ =>
      let prev : PrefixTraj S A k :=
        ⟨fun i => τ.states i.castSucc, fun i => τ.actions i.castSucc⟩
      let bufPrev := updateBufPrefix m buf0 k prev
      updateBufStep m bufPrev
        (τ.states (Fin.castSucc (Fin.last k))) (τ.actions (Fin.last k)) (τ.states (Fin.last (k + 1)))

def updateBufTraj {S A H : ℕ} (m : ℕ) (buf0 : TransBuf S A) (τ : Traj S A H) : TransBuf S A :=
  updateBufPrefix m buf0 H (trajToPrefix τ)

def updateBufBatch {S A H : ℕ} (m : ℕ) (buf0 : TransBuf S A) (paths : List (Traj S A H)) :
    TransBuf S A :=
  paths.foldl (updateBufTraj m) buf0

lemma updateBufStep_spec {S A : ℕ} (m : ℕ) (buf : TransBuf S A) (st : Fin S) (ac : Fin A) (sn : Fin S)
    (s : Fin S) (a : Fin A) (s' : Fin S) :
    ((updateBufStep m buf st ac sn s a).length, (updateBufStep m buf st ac sn s a).count s') =
      accumStep m s a s' ((buf s a).length, (buf s a).count s') st ac sn := by
  unfold updateBufStep accumStep
  by_cases hcond : st = s ∧ ac = a ∧ (buf s a).length < m
  · rcases hcond with ⟨rfl, rfl, hlt⟩
    simp only [hlt, and_self, ↓reduceIte, List.length_append, List.length_singleton,
      List.count_append, List.count_singleton]
    congr 1
    by_cases heq : sn = s'
    · subst heq; simp
    · simp [heq]
  · have hcond' : ¬ (s = st ∧ a = ac ∧ (buf s a).length < m) := fun ⟨h1, h2, h3⟩ =>
      hcond ⟨h1.symm, h2.symm, h3⟩
    simp only [hcond, hcond', ↓reduceIte]

lemma updateBufStep_le_m {S A : ℕ} (m : ℕ) (buf : TransBuf S A)
    (hle : ∀ s a, (buf s a).length ≤ m) (st : Fin S) (ac : Fin A) (sn : Fin S) (s : Fin S) (a : Fin A) :
    (updateBufStep m buf st ac sn s a).length ≤ m := by
  unfold updateBufStep
  split_ifs with h
  · simp only [List.length_append, List.length_singleton]; omega
  · exact hle s a

lemma updateBufStep_frozen {S A : ℕ} (m : ℕ) (buf : TransBuf S A) (st : Fin S) (ac : Fin A) (sn : Fin S)
    (s : Fin S) (a : Fin A) (hfull : m ≤ (buf s a).length) :
    updateBufStep m buf st ac sn s a = buf s a := by
  unfold updateBufStep
  rw [if_neg (fun ⟨_, _, hlt⟩ => by omega)]

lemma updateBufPrefix_spec {S A : ℕ} (m : ℕ) (buf0 : TransBuf S A) (s : Fin S) (a : Fin A) (s' : Fin S) :
    ∀ (k : ℕ) (τ : PrefixTraj S A k),
      ((updateBufPrefix m buf0 k τ s a).length, (updateBufPrefix m buf0 k τ s a).count s') =
        accumPrefix m s a s' ((buf0 s a).length, (buf0 s a).count s') k τ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro τ
    unfold updateBufPrefix accumPrefix
    rw [updateBufStep_spec, ih]

lemma updateBufPrefix_le_m {S A : ℕ} (m : ℕ) (buf0 : TransBuf S A)
    (hle : ∀ s a, (buf0 s a).length ≤ m) :
    ∀ (k : ℕ) (τ : PrefixTraj S A k) (s : Fin S) (a : Fin A),
      (updateBufPrefix m buf0 k τ s a).length ≤ m := by
  intro k
  induction k with
  | zero => intro _ s a; exact hle s a
  | succ k ih =>
    intro τ s a
    unfold updateBufPrefix
    exact updateBufStep_le_m m _ (ih _) _ _ _ s a

lemma updateBufPrefix_frozen {S A : ℕ} (m : ℕ) (buf0 : TransBuf S A) (s : Fin S) (a : Fin A)
    (hfull : m ≤ (buf0 s a).length) :
    ∀ (k : ℕ) (τ : PrefixTraj S A k), updateBufPrefix m buf0 k τ s a = buf0 s a := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro τ
    unfold updateBufPrefix
    have hprev := ih ⟨fun i => τ.states i.castSucc, fun i => τ.actions i.castSucc⟩
    rw [updateBufStep_frozen m _ _ _ _ s a (by rw [hprev]; exact hfull), hprev]

lemma updateBufBatch_spec {S A H : ℕ} (m : ℕ) (paths : List (Traj S A H))
    (s : Fin S) (a : Fin A) (s' : Fin S) :
    ∀ (buf0 : TransBuf S A),
      ((updateBufBatch m buf0 paths s a).length, (updateBufBatch m buf0 paths s a).count s') =
        accumBatch m s a s' ((buf0 s a).length, (buf0 s a).count s') paths := by
  induction paths with
  | nil => intro _; rfl
  | cons τ rest ih =>
    intro buf0
    unfold updateBufBatch accumBatch
    simp only [List.foldl_cons]
    have h1 := ih (updateBufTraj m buf0 τ)
    unfold updateBufBatch accumBatch at h1
    rw [h1]
    congr 1
    exact updateBufPrefix_spec m buf0 s a s' H (trajToPrefix τ)

lemma updateBufBatch_le_m {S A H : ℕ} (m : ℕ) (paths : List (Traj S A H)) :
    ∀ (buf0 : TransBuf S A), (∀ s a, (buf0 s a).length ≤ m) →
      ∀ s a, (updateBufBatch m buf0 paths s a).length ≤ m := by
  induction paths with
  | nil => intro buf0 hle s a; exact hle s a
  | cons τ rest ih =>
    intro buf0 hle s a
    unfold updateBufBatch
    simp only [List.foldl_cons]
    exact ih (updateBufTraj m buf0 τ) (fun s' a' => updateBufPrefix_le_m m buf0 hle H (trajToPrefix τ) s' a') s a

lemma updateBufBatch_frozen {S A H : ℕ} (m : ℕ) (paths : List (Traj S A H))
    (s : Fin S) (a : Fin A) :
    ∀ (buf0 : TransBuf S A), m ≤ (buf0 s a).length →
      updateBufBatch m buf0 paths s a = buf0 s a := by
  induction paths with
  | nil => intro _ _; rfl
  | cons τ rest ih =>
    intro buf0 hfull
    unfold updateBufBatch
    simp only [List.foldl_cons]
    have h1 : updateBufTraj m buf0 τ s a = buf0 s a :=
      updateBufPrefix_frozen m buf0 s a hfull H (trajToPrefix τ)
    have h2 := ih (updateBufTraj m buf0 τ) (by rw [h1]; exact hfull)
    unfold updateBufBatch at h2
    rw [h2, h1]

-- 12.2 Empirical Path Statistics and Log-Ratio Decoder
def empOcc {S A H : ℕ} (h : Fin H) (paths : List (Traj S A H)) (s : Fin S) : ℝ :=
  ((paths.countP (fun τ => decide (τ.states h.castSucc = s)) : ℕ) : ℝ) / (paths.length : ℝ)

def empJoint {S A H : ℕ} (h : Fin H) (paths : List (Traj S A H)) (s : Fin S) (a : Fin A) : ℝ :=
  ((paths.countP (fun τ => decide (τ.states h.castSucc = s ∧ τ.actions h = a)) : ℕ) : ℝ) /
    (paths.length : ℝ)

def empCondAct {S A H : ℕ} (h : Fin H) (s : Fin S) (paths : List (Traj S A H)) (a : Fin A) : ℝ :=
  let qs := empOcc h paths s
  if 0 < qs then empJoint h paths s a / qs else 1 / (A : ℝ)

def decodeAdv {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (p0 p1 : Fin A → ℝ) (a : Fin A) : ℝ :=
  let pt0 : Fin A → ℝ := fun a' => max (p0 a') (1 / (4 * (A : ℝ)))
  let pt1 : Fin A → ℝ := fun a' => max (p1 a') (1 / (4 * (A : ℝ)))
  let deltaA : ℝ := Real.log (pt1 a / pt0 a) -
    (∑ a' : Fin A, Real.log (pt1 a' / pt0 a')) / (A : ℝ)
  deltaA / (p.eta_probe * pt0 a)

lemma empOcc_ofFn {S A H : ℕ} {B : ℕ} (h : Fin H) (τv : Fin B → Traj S A H) (s : Fin S) :
    empOcc h (List.ofFn τv) s =
      (∑ i : Fin B, if (τv i).states h.castSucc = s then (1 : ℝ) else 0) / (B : ℝ) := by
  unfold empOcc
  rw [List.length_ofFn]
  congr 1
  have hcnt : ((List.ofFn τv).countP (fun τ => decide (τ.states h.castSucc = s))) =
      ∑ i : Fin B, if (τv i).states h.castSucc = s then 1 else 0 := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]
      by_cases h0 : (τv 0).states h.castSucc = s
      · simp only [h0, decide_true, ↓reduceIte]; omega
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  rw [hcnt]
  push_cast
  apply Finset.sum_congr rfl
  intro i _; split_ifs <;> simp

lemma empJoint_ofFn {S A H : ℕ} {B : ℕ} (h : Fin H) (τv : Fin B → Traj S A H)
    (s : Fin S) (a : Fin A) :
    empJoint h (List.ofFn τv) s a =
      (∑ i : Fin B, if (τv i).states h.castSucc = s ∧ (τv i).actions h = a then (1 : ℝ) else 0) /
        (B : ℝ) := by
  unfold empJoint
  rw [List.length_ofFn]
  congr 1
  have hcnt : ((List.ofFn τv).countP (fun τ => decide (τ.states h.castSucc = s ∧ τ.actions h = a))) =
      ∑ i : Fin B, if (τv i).states h.castSucc = s ∧ (τv i).actions h = a then 1 else 0 := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]
      by_cases h0 : (τv 0).states h.castSucc = s ∧ (τv 0).actions h = a
      · simp [h0]; omega
      · simp [h0]
  rw [hcnt]
  push_cast
  apply Finset.sum_congr rfl
  intro i _; split_ifs <;> simp

-- 12.3 Deterministic Algorithm State Machine (for A >= 2)
inductive SteerCaller (S A H : ℕ) where
  | explore (round : ℕ) (piExp : Fin H → Fin S → Fin A)
  | backInd (idx : ℕ) (h : Fin H) (s : Fin S)
  | final

inductive AlgoPhase (S A H : ℕ) where
  | steerOcc (caller : SteerCaller S A H) (target : MarkovPolicy S A H)
      (hIdx : Fin H) (activePrev : Fin H → Fin S → Bool)
  | steerStep (caller : SteerCaller S A H) (target : MarkovPolicy S A H)
      (hIdx : Fin H) (activeCur : Fin H → Fin S → Bool) (stepIdx : ℕ)
  | exploreRollout (round : ℕ)
  | backIndMeas0 (idx : ℕ) (h : Fin H) (s : Fin S)
  | backIndProbe (idx : ℕ) (h : Fin H) (s : Fin S) (p0 : Fin A → ℝ)
  | backIndMeas1 (idx : ℕ) (h : Fin H) (s : Fin S) (p0 : Fin A → ℝ)
  | done

structure AlgoState (S A H : ℕ) where
  phase : AlgoPhase S A H
  shadow : Logits S A H
  transBuf : TransBuf S A
  frozenBuf : TransBuf S A
  reachSet : Fin H → Fin S → Bool
  coverPol : Fin H → Fin S → (Fin H → Fin S → Fin A)
  piHat : Fin H → Fin S → Fin A
  typeC_count : ℕ
  batch_count : ℕ

def enterBackInd {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) :
    (rem : ℕ) → (idx : ℕ) → AlgoState S A H → AlgoState S A H
  | 0, _, st =>
      { st with phase := .steerOcc .final (smoothDetPolicy p.gamma st.piHat) ⟨0, p.hH⟩ (fun _ _ => false) }
  | rem + 1, idx, st =>
      if hlt : idx < H * S then
        have hSpos : 0 < S := by have := p.hS; omega
        let h : Fin H := ⟨H - 1 - idx / S, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt p.hH zero_lt_one)⟩
        let s : Fin S := ⟨idx % S, Nat.mod_lt _ hSpos⟩
        if st.reachSet h s = true then
          let target := probeTargetPolicy p (st.coverPol h s) st.piHat h
          { st with phase := .steerOcc (.backInd idx h s) target ⟨0, p.hH⟩ (fun _ _ => false) }
        else
          let piHat' : Fin H → Fin S → Fin A := fun h' s' =>
            if h' = h ∧ s' = s then ⟨0, by have := p.hA; omega⟩ else st.piHat h' s'
          enterBackInd p rem (idx + 1) { st with piHat := piHat' }
      else
        { st with phase := .steerOcc .final (smoothDetPolicy p.gamma st.piHat) ⟨0, p.hH⟩ (fun _ _ => false) }

def freezeAndEnterBackInd {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (st : AlgoState S A H) : AlgoState S A H :=
  have hA1 : 1 ≤ A := by have := p.hA; omega
  let E := empEscMDP (H := H) p.m_pos st.transBuf
  let cov : Fin H → Fin S → (Fin H → Fin S → Fin A) := fun h s =>
    escOptDet hA1 E (reachReward h s)
  let rSet : Fin H → Fin S → Bool := fun h s =>
    decide (4 * p.delta_esc ≤ escV E (reachReward h s) (detToPolicy (cov h s)) 0 (some start))
  let stFrozen : AlgoState S A H :=
    { st with frozenBuf := st.transBuf, reachSet := rSet, coverPol := cov }
  enterBackInd p (H * S) 0 stFrozen

def enterExplore {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (round : ℕ) (st : AlgoState S A H) : AlgoState S A H :=
  have hA1 : 1 ≤ A := by have := p.hA; omega
  if round < p.R_max then
    let E := empEscMDP (H := H) p.m_pos st.transBuf
    let rEsc := escReward (H := H) (isKnown p.m st.transBuf)
    let piExp := escOptDet hA1 E rEsc
    let pEsc := escV E rEsc (detToPolicy piExp) 0 (some start)
    if pEsc < p.delta_esc then
      freezeAndEnterBackInd p start st
    else
      let target := smoothDetPolicy p.gamma piExp
      { st with phase := .steerOcc (.explore round piExp) target ⟨0, p.hH⟩ (fun _ _ => false) }
  else
    freezeAndEnterBackInd p start st

def initState {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S) : AlgoState S A H :=
  have hA1 : 1 ≤ A := by have := p.hA; omega
  let st0 : AlgoState S A H := {
    phase := .done
    shadow := fun _ _ _ => 0
    transBuf := fun _ _ => []
    frozenBuf := fun _ _ => []
    reachSet := fun _ _ => false
    coverPol := fun _ _ _ _ => ⟨0, hA1⟩
    piHat := fun _ _ => ⟨0, hA1⟩
    typeC_count := 0
    batch_count := 0
  }
  enterExplore p start 0 st0

def decideState {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (st : AlgoState S A H) :
    BatchDecision S A H :=
  have hA1 : 1 ≤ A := by have := p.hA; omega
  match st.phase with
  | .steerOcc _ _ _ _ =>
      .run (fun _ _ _ => 0) 0 p.B_occ
  | .steerStep _ target hIdx activeCur _ =>
      let btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
        (fun s a => targetLogits target hIdx s a) st.shadow
      let b : BonusTable S A H := fun h s a => (p.C_scale : ℝ) * btilde h s a
      .run b (1 / (p.C_scale : ℝ)) p.B_steer
  | .exploreRollout _ =>
      .run (fun _ _ _ => 0) 0 p.N_exp
  | .backIndMeas0 _ _ _ =>
      .run (fun _ _ _ => 0) 0 p.B_meas
  | .backIndProbe _ _ _ _ =>
      .run (fun _ _ _ => 0) p.eta_probe p.B_probe
  | .backIndMeas1 _ _ _ _ =>
      .run (fun _ _ _ => 0) 0 p.B_meas
  | .done =>
      .stop

def stepState {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (st : AlgoState S A H) (paths : List (Traj S A H)) : AlgoState S A H :=
  have hA1 : 1 ≤ A := by have := p.hA; omega
  match decideState p st with
  | .stop => st
  | .run b η _ =>
      let shadow' := shadowBatchUpdate st.shadow b η paths
      let stBase : AlgoState S A H :=
        { st with shadow := shadow', batch_count := st.batch_count + 1 }
      match st.phase with
      | .steerOcc caller target hIdx activePrev =>
          let activeCur : Fin H → Fin S → Bool := fun h s =>
            if h = hIdx then decide ((3 / 4 : ℝ) * p.delta_reach ≤ empOcc hIdx paths s)
            else activePrev h s
          { stBase with phase := .steerStep caller target hIdx activeCur 0 }
      | .steerStep caller target hIdx activeCur stepIdx =>
          if stepIdx + 1 < p.M_steer then
            { stBase with phase := .steerStep caller target hIdx activeCur (stepIdx + 1) }
          else if hlt : hIdx.1 + 1 < H then
            { stBase with phase := .steerOcc caller target ⟨hIdx.1 + 1, hlt⟩ activeCur }
          else
            match caller with
            | .explore round _ =>
                { stBase with phase := .exploreRollout round }
            | .backInd idx h s =>
                { stBase with phase := .backIndMeas0 idx h s }
            | .final =>
                { stBase with phase := .done }
      | .exploreRollout round =>
          let buf' := updateBufBatch p.m stBase.transBuf paths
          enterExplore p start (round + 1) { stBase with transBuf := buf' }
      | .backIndMeas0 idx h s =>
          let p0 := empCondAct h s paths
          { stBase with phase := .backIndProbe idx h s p0 }
      | .backIndProbe idx h s p0 =>
          { stBase with
              phase := .backIndMeas1 idx h s p0,
              typeC_count := stBase.typeC_count + 1 }
      | .backIndMeas1 idx h s p0 =>
          let p1 := empCondAct h s paths
          let aStar := argmaxFin hA1 (decodeAdv p p0 p1)
          let piHat' : Fin H → Fin S → Fin A := fun h' s' =>
            if h' = h ∧ s' = s then aStar else stBase.piHat h' s'
          enterBackInd p (H * S - (idx + 1)) (idx + 1) { stBase with piHat := piHat' }
      | .done => st

def evalState {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) : AlgoState S A H :=
  ph.foldl (stepState p start) (initState p start)

lemma evalState_nil {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S) :
    evalState p start [] = initState p start := rfl

lemma evalState_append_singleton {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) (paths : List (Traj S A H)) :
    evalState p start (ph ++ [paths]) = stepState p start (evalState p start ph) paths := by
  unfold evalState
  simp [List.foldl_append]

-- 12.4 The Complete PathOnlyRule (handles all S >= 1, A >= 1, H >= 1, 0 < eps < 1)
lemma decideState_admissible {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (st : AlgoState S A H)
    (b : BonusTable S A H) (η : ℝ) (B : ℕ) (hdec : decideState p st = .run b η B) :
    (∀ h s a, 0 ≤ b h s a) ∧ 0 ≤ η ∧ 1 ≤ B := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  unfold decideState at hdec
  cases hph : st.phase with
  | done => rw [hph] at hdec; cases hdec
  | steerOcc _ _ _ _ =>
    rw [hph] at hdec; cases hdec; exact ⟨fun _ _ _ => le_rfl, le_rfl, p.B_occ_pos⟩
  | exploreRollout _ =>
    rw [hph] at hdec; cases hdec; exact ⟨fun _ _ _ => le_rfl, le_rfl, p.N_exp_pos⟩
  | backIndMeas0 _ _ _ =>
    rw [hph] at hdec; cases hdec; exact ⟨fun _ _ _ => le_rfl, le_rfl, p.B_meas_pos⟩
  | backIndProbe _ _ _ _ =>
    rw [hph] at hdec; cases hdec; exact ⟨fun _ _ _ => le_rfl, le_of_lt p.eta_probe_pos, p.B_probe_pos⟩
  | backIndMeas1 _ _ _ _ =>
    rw [hph] at hdec; cases hdec; exact ⟨fun _ _ _ => le_rfl, le_rfl, p.B_meas_pos⟩
  | steerStep _ target hIdx activeCur _ =>
    rw [hph] at hdec; cases hdec
    have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
    have hbd := surgicalLaserBonus_mem_Icc hA1 hIdx (activeCur hIdx)
      (fun s a => targetLogits target hIdx s a) st.shadow
    exact ⟨fun h s a => mul_nonneg (le_of_lt hCpos) (hbd.1 h s a).1, by positivity, p.B_steer_pos⟩

def reinforceBonusRule : PathOnlyRule where
  decide S A H start ε ph :=
    if h : 1 ≤ S ∧ 2 ≤ A ∧ 1 ≤ H ∧ 0 < ε ∧ ε < 1 then
      let p : AlgoParams S A H ε := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      decideState p (evalState p start ph)
    else
      if ph.length = 0 then .run (fun _ _ _ => 0) 0 1 else .stop
  bonus_nonneg S A H start ε ph b η B hdec := by
    by_cases h : 1 ≤ S ∧ 2 ≤ A ∧ 1 ≤ H ∧ 0 < ε ∧ ε < 1
    · rw [dif_pos h] at hdec
      exact (decideState_admissible ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ _ b η B hdec).1
    · rw [dif_neg h] at hdec
      split_ifs at hdec
      cases hdec; exact fun _ _ _ => le_rfl
  step_nonneg S A H start ε ph b η B hdec := by
    by_cases h : 1 ≤ S ∧ 2 ≤ A ∧ 1 ≤ H ∧ 0 < ε ∧ ε < 1
    · rw [dif_pos h] at hdec
      exact (decideState_admissible ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ _ b η B hdec).2.1
    · rw [dif_neg h] at hdec
      split_ifs at hdec
      cases hdec; exact le_rfl
  batch_pos S A H start ε ph b η B hdec := by
    by_cases h : 1 ≤ S ∧ 2 ≤ A ∧ 1 ≤ H ∧ 0 < ε ∧ ε < 1
    · rw [dif_pos h] at hdec
      exact (decideState_admissible ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ _ b η B hdec).2.2
    · rw [dif_neg h] at hdec
      split_ifs at hdec
      cases hdec; exact le_rfl
  mixWeights _ _ _ _ _ tr :=
    fun i => if i = Fin.last tr.length then 1 else 0
  mixWeights_nonneg _ _ _ _ _ _ i := by
    split_ifs <;> norm_num
  mixWeights_sum _ _ _ _ _ _ := by
    simp

lemma reinforceBonusRule_decide_eq {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (start : Fin S) (ph : PathHistory S A H) :
    reinforceBonusRule.decide S A H start ε ph = decideState p (evalState p start ph) := by
  unfold reinforceBonusRule
  dsimp only
  rw [dif_pos ⟨p.hS, p.hA, p.hH, p.hε0, p.hε1⟩]

lemma reinforceBonusRule_decide_A1 {S H : ℕ} {ε : ℝ} (start : Fin S) (ph : PathHistory S 1 H) :
    reinforceBonusRule.decide S 1 H start ε ph =
      if ph.length = 0 then .run (fun _ _ _ => 0) 0 1 else .stop := by
  unfold reinforceBonusRule
  dsimp only
  rw [dif_neg (by intro h; omega)]

lemma evalReturn_reinforceBonusRule {S A H : ℕ} (M : TabularMDP S A H) (ε : ℝ)
    (tr : FullTranscript S A H) :
    evalReturn reinforceBonusRule M ε tr =
      expectedReturn M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε tr)) := by
  unfold evalReturn reinforceBonusRule
  dsimp only
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold iterates
  simp

-- 12.5 Deterministic Invariants of AlgoState (shadow, buffer, caps, stopping, strict potential)
def isExpBatch {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) : Bool :=
  match (evalState p start ph).phase with
  | .exploreRollout _ => true
  | _ => false

lemma enterBackInd_preserves_buf {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) :
    ∀ rem idx (st : AlgoState S A H),
      (enterBackInd p rem idx st).shadow = st.shadow ∧
      (enterBackInd p rem idx st).transBuf = st.transBuf ∧
      (enterBackInd p rem idx st).typeC_count = st.typeC_count ∧
      (enterBackInd p rem idx st).batch_count = st.batch_count ∧
      (enterBackInd p rem idx st).frozenBuf = st.frozenBuf ∧
      (enterBackInd p rem idx st).reachSet = st.reachSet ∧
      (enterBackInd p rem idx st).coverPol = st.coverPol := by
  intro rem
  induction rem with
  | zero => intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ rem ih =>
    intro idx st
    unfold enterBackInd
    by_cases hlt : idx < H * S
    · simp only [hlt, ↓reduceDIte]
      split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ih _ _
    · simp only [hlt, ↓reduceDIte]
      simp

lemma enterExplore_preserves_buf {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (r : ℕ) (st : AlgoState S A H) :
    (enterExplore p start r st).shadow = st.shadow ∧
    (enterExplore p start r st).transBuf = st.transBuf ∧
    (enterExplore p start r st).typeC_count = st.typeC_count ∧
    (enterExplore p start r st).batch_count = st.batch_count := by
  unfold enterExplore
  by_cases hlt : r < p.R_max
  · simp only [hlt, ↓reduceIte]
    split_ifs
    · unfold freezeAndEnterBackInd
      have h := enterBackInd_preserves_buf p (H * S) 0
        { st with
          frozenBuf := st.transBuf
          reachSet := fun h s => decide (4 * p.delta_esc ≤
            escV (empEscMDP (H := H) p.m_pos st.transBuf) (reachReward h s)
              (detToPolicy (escOptDet (by have := p.hA; omega) (empEscMDP (H := H) p.m_pos st.transBuf)
                (reachReward h s))) 0 (some start))
          coverPol := fun h s => escOptDet (by have := p.hA; omega) (empEscMDP (H := H) p.m_pos st.transBuf)
            (reachReward h s) }
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hlt, ↓reduceIte]
    unfold freezeAndEnterBackInd
    have h := enterBackInd_preserves_buf p (H * S) 0
      { st with
        frozenBuf := st.transBuf
        reachSet := fun h s => decide (4 * p.delta_esc ≤
          escV (empEscMDP (H := H) p.m_pos st.transBuf) (reachReward h s)
            (detToPolicy (escOptDet (by have := p.hA; omega) (empEscMDP (H := H) p.m_pos st.transBuf)
              (reachReward h s))) 0 (some start))
        coverPol := fun h s => escOptDet (by have := p.hA; omega) (empEscMDP (H := H) p.m_pos st.transBuf)
          (reachReward h s) }
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma evalState_shadow_eq {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S) :
    ∀ ph : PathHistory S A H,
      (evalState p start ph).shadow = currentShadowLogits reinforceBonusRule start ε ph := by
  intro ph
  induction ph using List.reverseRecOn with
  | nil =>
    rw [evalState_nil, currentShadowLogits_nil]
    unfold initState
    exact (enterExplore_preserves_buf p start 0 _).1
  | append_singleton ph paths ih =>
    rw [evalState_append_singleton, currentShadowLogits_append_singleton,
      reinforceBonusRule_decide_eq p start ph]
    unfold stepState
    cases hdec : decideState p (evalState p start ph) with
    | stop => exact ih
    | run b η B =>
      dsimp only
      cases hph : (evalState p start ph).phase with
      | steerOcc _ _ _ _ => simp [ih]
      | steerStep caller _ hIdx _ stepIdx =>
        dsimp only
        split_ifs
        · simp [ih]
        · simp [ih]
        · cases caller <;> simp [ih]
      | exploreRollout r =>
        rw [(enterExplore_preserves_buf p start (r + 1) _).1]; simp [ih]
      | backIndMeas0 _ _ _ => simp [ih]
      | backIndProbe _ _ _ _ => simp [ih]
      | backIndMeas1 idx _ _ _ =>
        rw [(enterBackInd_preserves_buf p (H * S - (idx + 1)) (idx + 1) _).1]; simp [ih]
      | done =>
        unfold decideState at hdec
        rw [hph] at hdec
        cases hdec

lemma evalState_transBuf_eq_accumHistory {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (start : Fin S) (s : Fin S) (a : Fin A) (s' : Fin S) :
    ∀ ph : PathHistory S A H,
      (((evalState p start ph).transBuf s a).length,
        ((evalState p start ph).transBuf s a).count s') =
        accumHistory (isExpBatch p start) p.m s a s' ph := by
  intro ph
  induction ph using List.reverseRecOn with
  | nil =>
    rw [evalState_nil, accumHistory_nil]
    unfold initState
    rw [(enterExplore_preserves_buf p start 0 _).2.1]
    rfl
  | append_singleton ph paths ih =>
    rw [evalState_append_singleton, accumHistory_append_singleton]
    unfold stepState
    cases hph : (evalState p start ph).phase with
    | exploreRollout r =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.N_exp := by
        unfold decideState; rw [hph]
      have his : isExpBatch p start ph = true := by unfold isExpBatch; rw [hph]
      rw [hdec, if_pos his]
      dsimp only
      rw [(enterExplore_preserves_buf p start (r + 1) _).2.1]
      dsimp only
      rw [updateBufBatch_spec, ih]
    | steerOcc _ _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_occ := by
        unfold decideState; rw [hph]
      have his : isExpBatch p start ph = false := by unfold isExpBatch; rw [hph]
      rw [hdec, if_neg (by rw [his]; decide)]; exact ih
    | steerStep caller _ _ _ _ =>
      have hdec : ∃ b η B, decideState p (evalState p start ph) = .run b η B := by
        unfold decideState; rw [hph]; exact ⟨_, _, _, rfl⟩
      have his : isExpBatch p start ph = false := by unfold isExpBatch; rw [hph]
      rcases hdec with ⟨b, η, B, hdec⟩
      rw [hdec, if_neg (by rw [his]; decide)]
      dsimp only
      split_ifs
      · exact ih
      · exact ih
      · cases caller <;> exact ih
    | backIndMeas0 _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_meas := by
        unfold decideState; rw [hph]
      have his : isExpBatch p start ph = false := by unfold isExpBatch; rw [hph]
      rw [hdec, if_neg (by rw [his]; decide)]; exact ih
    | backIndProbe _ _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
        unfold decideState; rw [hph]
      have his : isExpBatch p start ph = false := by unfold isExpBatch; rw [hph]
      rw [hdec, if_neg (by rw [his]; decide)]; exact ih
    | backIndMeas1 idx _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_meas := by
        unfold decideState; rw [hph]
      have his : isExpBatch p start ph = false := by unfold isExpBatch; rw [hph]
      rw [hdec, if_neg (by rw [his]; decide)]
      dsimp only
      rw [(enterBackInd_preserves_buf p (H * S - (idx + 1)) (idx + 1) _).2.1]
      exact ih
    | done =>
      have hdec : decideState p (evalState p start ph) = .stop := by
        unfold decideState; rw [hph]
      have his : isExpBatch p start ph = false := by unfold isExpBatch; rw [hph]
      rw [hdec, if_neg (by rw [his]; decide)]; exact ih

lemma evalState_transBuf_le_m {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S) :
    ∀ (ph : PathHistory S A H) (s : Fin S) (a : Fin A),
      ((evalState p start ph).transBuf s a).length ≤ p.m := by
  intro ph
  induction ph using List.reverseRecOn with
  | nil =>
    intro s a; rw [evalState_nil]; unfold initState
    rw [(enterExplore_preserves_buf p start 0 _).2.1]; simp
  | append_singleton ph paths ih =>
    intro s a
    rw [evalState_append_singleton]
    unfold stepState
    cases hph : (evalState p start ph).phase with
    | exploreRollout r =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.N_exp := by
        unfold decideState; rw [hph]
      rw [hdec]; dsimp only
      rw [(enterExplore_preserves_buf p start (r + 1) _).2.1]
      exact updateBufBatch_le_m p.m paths _ ih s a
    | steerOcc _ _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_occ := by
        unfold decideState; rw [hph]
      rw [hdec]; exact ih s a
    | steerStep caller _ _ _ _ =>
      have hdec : ∃ b η B, decideState p (evalState p start ph) = .run b η B := by
        unfold decideState; rw [hph]; exact ⟨_, _, _, rfl⟩
      rcases hdec with ⟨b, η, B, hdec⟩
      rw [hdec]; dsimp only
      split_ifs
      · exact ih s a
      · exact ih s a
      · cases caller <;> exact ih s a
    | backIndMeas0 _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_meas := by
        unfold decideState; rw [hph]
      rw [hdec]; exact ih s a
    | backIndProbe _ _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
        unfold decideState; rw [hph]
      rw [hdec]; exact ih s a
    | backIndMeas1 idx _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_meas := by
        unfold decideState; rw [hph]
      rw [hdec]; dsimp only
      rw [(enterBackInd_preserves_buf p (H * S - (idx + 1)) (idx + 1) _).2.1]
      exact ih s a
    | done =>
      have hdec : decideState p (evalState p start ph) = .stop := by
        unfold decideState; rw [hph]
      rw [hdec]; exact ih s a

lemma stepState_transBuf_frozen {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (st : AlgoState S A H) (paths : List (Traj S A H)) (s : Fin S) (a : Fin A)
    (hfull : p.m ≤ (st.transBuf s a).length) :
    (stepState p start st paths).transBuf s a = st.transBuf s a := by
  unfold stepState
  cases hph : st.phase with
  | exploreRollout r =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.N_exp := by unfold decideState; rw [hph]
    rw [hdec]; dsimp only
    rw [(enterExplore_preserves_buf p start (r + 1) _).2.1]
    exact updateBufBatch_frozen p.m paths s a st.transBuf hfull
  | steerOcc _ _ _ _ =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_occ := by unfold decideState; rw [hph]
    rw [hdec]
  | steerStep caller _ _ _ _ =>
    have hdec : ∃ b η B, decideState p st = .run b η B := by unfold decideState; rw [hph]; exact ⟨_, _, _, rfl⟩
    rcases hdec with ⟨b, η, B, hdec⟩
    rw [hdec]; dsimp only
    split_ifs
    · rfl
    · rfl
    · cases caller <;> rfl
  | backIndMeas0 _ _ _ =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_meas := by unfold decideState; rw [hph]
    rw [hdec]
  | backIndProbe _ _ _ _ =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by unfold decideState; rw [hph]
    rw [hdec]
  | backIndMeas1 idx _ _ _ =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_meas := by unfold decideState; rw [hph]
    rw [hdec]; dsimp only
    rw [(enterBackInd_preserves_buf p (H * S - (idx + 1)) (idx + 1) _).2.1]
  | done =>
    have hdec : decideState p st = .stop := by unfold decideState; rw [hph]
    rw [hdec]

lemma evalState_transBuf_frozen_of_take {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) {k : ℕ} (s : Fin S) (a : Fin A)
    (hfull : p.m ≤ ((evalState p start (ph.take k)).transBuf s a).length) :
    (evalState p start ph).transBuf s a = (evalState p start (ph.take k)).transBuf s a := by
  have hgen : ∀ (suf : PathHistory S A H) (pre : PathHistory S A H),
      p.m ≤ ((evalState p start pre).transBuf s a).length →
      (evalState p start (pre ++ suf)).transBuf s a = (evalState p start pre).transBuf s a := by
    intro suf
    induction suf with
    | nil => intro pre _; simp
    | cons x xs ih =>
      intro pre hpre
      have heq : pre ++ (x :: xs) = (pre ++ [x]) ++ xs := by simp
      rw [heq]
      have h1 : (evalState p start (pre ++ [x])).transBuf s a = (evalState p start pre).transBuf s a := by
        rw [evalState_append_singleton]
        exact stepState_transBuf_frozen p start _ x s a hpre
      rw [ih (pre ++ [x]) (by rw [h1]; exact hpre), h1]
  have hsplit : ph = ph.take k ++ ph.drop k := (List.take_append_drop k ph).symm
  conv_lhs => rw [hsplit]
  exact hgen (ph.drop k) (ph.take k) hfull

-- 12.6 Phase Validity and Exact Batch / Episode / Type-C Potentials
def ValidPhase {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) : AlgoPhase S A H → Prop
  | .steerOcc caller _ _ _ =>
      match caller with
      | .explore r _ => r < p.R_max
      | .backInd idx _ _ => idx < H * S
      | .final => True
  | .steerStep caller _ _ _ stepIdx =>
      stepIdx < p.M_steer ∧
      match caller with
      | .explore r _ => r < p.R_max
      | .backInd idx _ _ => idx < H * S
      | .final => True
  | .exploreRollout r => r < p.R_max
  | .backIndMeas0 idx _ _ => idx < H * S
  | .backIndProbe idx _ _ _ => idx < H * S
  | .backIndMeas1 idx _ _ _ => idx < H * S
  | .done => True

def remBatches {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) : AlgoPhase S A H → ℕ
  | .steerOcc caller _ hIdx _ =>
      let sb := H * (p.M_steer + 1)
      let eb := sb + 1
      let bb := sb + 3
      let sRem := (H - 1 - hIdx.1) * (p.M_steer + 1) + (p.M_steer + 1)
      sRem + match caller with
        | .explore r _ => 1 + (p.R_max - 1 - r) * eb + H * S * bb + sb
        | .backInd idx _ _ => 3 + (H * S - 1 - idx) * bb + sb
        | .final => 0
  | .steerStep caller _ hIdx _ stepIdx =>
      let sb := H * (p.M_steer + 1)
      let eb := sb + 1
      let bb := sb + 3
      let sRem := (H - 1 - hIdx.1) * (p.M_steer + 1) + (p.M_steer - stepIdx)
      sRem + match caller with
        | .explore r _ => 1 + (p.R_max - 1 - r) * eb + H * S * bb + sb
        | .backInd idx _ _ => 3 + (H * S - 1 - idx) * bb + sb
        | .final => 0
  | .exploreRollout r =>
      let sb := H * (p.M_steer + 1)
      let eb := sb + 1
      let bb := sb + 3
      1 + (p.R_max - 1 - r) * eb + H * S * bb + sb
  | .backIndMeas0 idx _ _ =>
      let sb := H * (p.M_steer + 1)
      let bb := sb + 3
      3 + (H * S - 1 - idx) * bb + sb
  | .backIndProbe idx _ _ _ =>
      let sb := H * (p.M_steer + 1)
      let bb := sb + 3
      2 + (H * S - 1 - idx) * bb + sb
  | .backIndMeas1 idx _ _ _ =>
      let sb := H * (p.M_steer + 1)
      let bb := sb + 3
      1 + (H * S - 1 - idx) * bb + sb
  | .done => 0

def remEpisodes {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) : AlgoPhase S A H → ℕ
  | .steerOcc caller _ hIdx _ =>
      let se := H * (p.B_occ + p.M_steer * p.B_steer)
      let ee := se + p.N_exp
      let be := se + 2 * p.B_meas + p.B_probe
      let sRem := (H - 1 - hIdx.1) * (p.B_occ + p.M_steer * p.B_steer) + (p.B_occ + p.M_steer * p.B_steer)
      sRem + match caller with
        | .explore r _ => p.N_exp + (p.R_max - 1 - r) * ee + H * S * be + se
        | .backInd idx _ _ => (2 * p.B_meas + p.B_probe) + (H * S - 1 - idx) * be + se
        | .final => 0
  | .steerStep caller _ hIdx _ stepIdx =>
      let se := H * (p.B_occ + p.M_steer * p.B_steer)
      let ee := se + p.N_exp
      let be := se + 2 * p.B_meas + p.B_probe
      let sRem := (H - 1 - hIdx.1) * (p.B_occ + p.M_steer * p.B_steer) + (p.M_steer - stepIdx) * p.B_steer
      sRem + match caller with
        | .explore r _ => p.N_exp + (p.R_max - 1 - r) * ee + H * S * be + se
        | .backInd idx _ _ => (2 * p.B_meas + p.B_probe) + (H * S - 1 - idx) * be + se
        | .final => 0
  | .exploreRollout r =>
      let se := H * (p.B_occ + p.M_steer * p.B_steer)
      let ee := se + p.N_exp
      let be := se + 2 * p.B_meas + p.B_probe
      p.N_exp + (p.R_max - 1 - r) * ee + H * S * be + se
  | .backIndMeas0 idx _ _ =>
      let se := H * (p.B_occ + p.M_steer * p.B_steer)
      let be := se + 2 * p.B_meas + p.B_probe
      (2 * p.B_meas + p.B_probe) + (H * S - 1 - idx) * be + se
  | .backIndProbe idx _ _ _ =>
      let se := H * (p.B_occ + p.M_steer * p.B_steer)
      let be := se + 2 * p.B_meas + p.B_probe
      (p.B_meas + p.B_probe) + (H * S - 1 - idx) * be + se
  | .backIndMeas1 idx _ _ _ =>
      let se := H * (p.B_occ + p.M_steer * p.B_steer)
      let be := se + 2 * p.B_meas + p.B_probe
      p.B_meas + (H * S - 1 - idx) * be + se
  | .done => 0

def remTypeC {S A H : ℕ} : AlgoPhase S A H → ℕ
  | .steerOcc caller _ _ _ =>
      match caller with
      | .explore _ _ => H * S
      | .backInd idx _ _ => H * S - idx
      | .final => 0
  | .steerStep caller _ _ _ _ =>
      match caller with
      | .explore _ _ => H * S
      | .backInd idx _ _ => H * S - idx
      | .final => 0
  | .exploreRollout _ => H * S
  | .backIndMeas0 idx _ _ => H * S - idx
  | .backIndProbe idx _ _ _ => H * S - idx
  | .backIndMeas1 idx _ _ _ => H * S - 1 - idx
  | .done => 0

lemma sub_one_mul_add {H c : ℕ} (hH : 1 ≤ H) : (H - 1 - 0) * c + c = H * c := by
  rw [Nat.sub_zero]
  have h : H - 1 + 1 = H := by omega
  calc (H - 1) * c + c = (H - 1 + 1) * c := by ring
    _ = H * c := by rw [h]

lemma enterBackInd_potential {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) :
    ∀ (rem idx : ℕ) (st : AlgoState S A H),
      let st' := enterBackInd p rem idx st
      ValidPhase p st'.phase ∧
      remBatches p st'.phase ≤ (H * S - idx) * (H * (p.M_steer + 1) + 3) + H * (p.M_steer + 1) ∧
      remEpisodes p st'.phase ≤ (H * S - idx) * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) +
        H * (p.B_occ + p.M_steer * p.B_steer) ∧
      remTypeC st'.phase ≤ H * S - idx := by
  have hH := p.hH
  have hH1 := sub_one_mul_add (c := p.M_steer + 1) hH
  have hH2 := sub_one_mul_add (c := p.B_occ + p.M_steer * p.B_steer) hH
  intro rem
  induction rem with
  | zero =>
    intro idx st
    dsimp only [enterBackInd, ValidPhase, remBatches, remEpisodes, remTypeC]
    rw [hH1, hH2]
    exact ⟨trivial, by omega, by omega, by omega⟩
  | succ rem ih =>
    intro idx st
    unfold enterBackInd
    by_cases hlt : idx < H * S
    · simp only [hlt, ↓reduceDIte]
      split_ifs with hreach
      · dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC]
        rw [hH1, hH2]
        have hsub : H * S - idx = (H * S - 1 - idx) + 1 := by omega
        refine ⟨hlt, ?_, ?_, le_rfl⟩
        · rw [hsub]; nlinarith
        · rw [hsub]; nlinarith
      · have hrec := ih (idx + 1)
          { st with piHat := fun h' s' =>
              if h' = ⟨H - 1 - idx / S, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt p.hH zero_lt_one)⟩ ∧
                 s' = ⟨idx % S, Nat.mod_lt _ (by have := p.hS; omega)⟩
              then ⟨0, by have := p.hA; omega⟩ else st.piHat h' s' }
        refine ⟨hrec.1, ?_, ?_, ?_⟩
        · have hle : H * S - (idx + 1) ≤ H * S - idx := by omega
          have := Nat.mul_le_mul_right (H * (p.M_steer + 1) + 3) hle
          omega
        · have hle : H * S - (idx + 1) ≤ H * S - idx := by omega
          have := Nat.mul_le_mul_right (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) hle
          omega
        · omega
    · simp only [hlt, ↓reduceDIte]
      dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC]
      rw [hH1, hH2]
      exact ⟨trivial, by omega, by omega, by omega⟩

lemma enterExplore_potential {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (r : ℕ) (st : AlgoState S A H) :
    let st' := enterExplore p start r st
    ValidPhase p st'.phase ∧
    remBatches p st'.phase ≤ (p.R_max - r) * (H * (p.M_steer + 1) + 1) +
      H * S * (H * (p.M_steer + 1) + 3) + H * (p.M_steer + 1) ∧
    remEpisodes p st'.phase ≤ (p.R_max - r) * (H * (p.B_occ + p.M_steer * p.B_steer) + p.N_exp) +
      H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) +
      H * (p.B_occ + p.M_steer * p.B_steer) ∧
    remTypeC st'.phase ≤ H * S := by
  have hH := p.hH
  have hH1 := sub_one_mul_add (c := p.M_steer + 1) hH
  have hH2 := sub_one_mul_add (c := p.B_occ + p.M_steer * p.B_steer) hH
  unfold enterExplore
  by_cases hlt : r < p.R_max
  · simp only [hlt, ↓reduceIte]
    split_ifs with hbrk
    · unfold freezeAndEnterBackInd
      dsimp only
      have h := enterBackInd_potential p (H * S) 0
        { st with
          frozenBuf := st.transBuf
          reachSet := fun h s => decide (4 * p.delta_esc ≤
            escV (empEscMDP (H := H) p.m_pos st.transBuf) (reachReward h s)
              (detToPolicy (escOptDet (by have := p.hA; omega) (empEscMDP (H := H) p.m_pos st.transBuf)
                (reachReward h s))) 0 (some start))
          coverPol := fun h s => escOptDet (by have := p.hA; omega) (empEscMDP (H := H) p.m_pos st.transBuf)
            (reachReward h s) }
      simp only [Nat.sub_zero] at h
      exact ⟨h.1, by omega, by omega, h.2.2.2⟩
    · dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC]
      rw [hH1, hH2]
      have hsub : p.R_max - r = (p.R_max - 1 - r) + 1 := by omega
      refine ⟨hlt, ?_, ?_, le_rfl⟩
      · rw [hsub]; nlinarith
      · rw [hsub]; nlinarith
  · simp only [hlt, ↓reduceIte]
    unfold freezeAndEnterBackInd
    dsimp only
    have h := enterBackInd_potential p (H * S) 0
      { st with
        frozenBuf := st.transBuf
        reachSet := fun h s => decide (4 * p.delta_esc ≤
          escV (empEscMDP (H := H) p.m_pos st.transBuf) (reachReward h s)
            (detToPolicy (escOptDet (by have := p.hA; omega) (empEscMDP (H := H) p.m_pos st.transBuf)
              (reachReward h s))) 0 (some start))
        coverPol := fun h s => escOptDet (by have := p.hA; omega) (empEscMDP (H := H) p.m_pos st.transBuf)
          (reachReward h s) }
    simp only [Nat.sub_zero] at h
    exact ⟨h.1, by omega, by omega, h.2.2.2⟩

def batchSizeOf {S A H : ℕ} : BatchDecision S A H → ℕ
  | .stop => 0
  | .run _ _ B => B

lemma stepState_potential {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (st : AlgoState S A H) (hv : ValidPhase p st.phase) (paths : List (Traj S A H)) :
    let st' := stepState p start st paths
    ValidPhase p st'.phase ∧
    (st.phase ≠ .done → remBatches p st'.phase + 1 ≤ remBatches p st.phase) ∧
    remEpisodes p st'.phase + batchSizeOf (decideState p st) ≤ remEpisodes p st.phase ∧
    st'.typeC_count + remTypeC st'.phase ≤ st.typeC_count + remTypeC st.phase := by
  have hM := p.M_steer_pos
  unfold stepState
  cases hph : st.phase with
  | done =>
    have hdec : decideState p st = .stop := by unfold decideState; rw [hph]
    rw [hdec]
    simp only [hph, ValidPhase, batchSizeOf, add_zero, le_rfl, true_and]
    exact ⟨fun h => (h rfl).elim, trivial⟩
  | steerOcc caller target hIdx activePrev =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_occ := by unfold decideState; rw [hph]
    rw [hdec]
    rw [hph] at hv
    dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC, batchSizeOf] at hv ⊢
    refine ⟨⟨by omega, hv⟩, fun _ => by omega, ?_, le_rfl⟩
    have : p.M_steer - 0 = p.M_steer := by omega
    rw [this]; omega
  | steerStep caller target hIdx activeCur stepIdx =>
    have hdec : ∃ b η, decideState p st = .run b η p.B_steer := by
      unfold decideState; rw [hph]; exact ⟨_, _, rfl⟩
    rcases hdec with ⟨b, η, hdec⟩
    rw [hdec]
    rw [hph] at hv
    rcases hv with ⟨hstep_lt, hcal⟩
    dsimp only [batchSizeOf]
    split_ifs with hlt1 hlt2
    · dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC]
      refine ⟨⟨hlt1, hcal⟩, fun _ => by omega, ?_, le_rfl⟩
      have hsub : p.M_steer - stepIdx = (p.M_steer - (stepIdx + 1)) + 1 := by omega
      rw [hsub]; nlinarith
    · dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC]
      have hs1 : p.M_steer - stepIdx = 1 := by omega
      have hHsub : H - 1 - hIdx.1 = (H - 1 - (hIdx.1 + 1)) + 1 := by omega
      refine ⟨hcal, fun _ => ?_, ?_, le_rfl⟩
      · rw [hs1, hHsub]; nlinarith
      · rw [hs1, hHsub]; nlinarith
    · have hs1 : p.M_steer - stepIdx = 1 := by omega
      have hH0 : H - 1 - hIdx.1 = 0 := by omega
      cases caller with
      | explore r piExp =>
        dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC] at hcal ⊢
        rw [hs1, hH0]; exact ⟨hcal, fun _ => by omega, by omega, le_rfl⟩
      | backInd idx h s =>
        dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC] at hcal ⊢
        rw [hs1, hH0]; exact ⟨hcal, fun _ => by omega, by omega, le_rfl⟩
      | final =>
        dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC] at hcal ⊢
        rw [hs1, hH0]; exact ⟨trivial, fun _ => by omega, by omega, le_rfl⟩
  | exploreRollout r =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.N_exp := by unfold decideState; rw [hph]
    rw [hdec]
    rw [hph] at hv
    let stBase : AlgoState S A H :=
      { st with
        phase := .exploreRollout r
        shadow := shadowBatchUpdate st.shadow (fun _ _ _ => 0) 0 paths
        batch_count := st.batch_count + 1 }
    let st' : AlgoState S A H := { stBase with transBuf := updateBufBatch p.m stBase.transBuf paths }
    have hpot := enterExplore_potential p start (r + 1) st'
    have htc := (enterExplore_preserves_buf p start (r + 1) st').2.2.1
    have hsub : p.R_max - (r + 1) = p.R_max - 1 - r := by omega
    rw [hsub] at hpot
    dsimp only [remBatches, remEpisodes, remTypeC, batchSizeOf, st', stBase] at hpot htc ⊢
    refine ⟨hpot.1, fun _ => by omega, by omega, by rw [htc]; exact Nat.add_le_add_left hpot.2.2.2 _⟩
  | backIndMeas0 idx h s =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_meas := by unfold decideState; rw [hph]
    rw [hdec]
    rw [hph] at hv
    dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC, batchSizeOf] at hv ⊢
    exact ⟨hv, fun _ => by omega, by omega, le_rfl⟩
  | backIndProbe idx h s p0 =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
      unfold decideState; rw [hph]
    rw [hdec]
    rw [hph] at hv
    dsimp only [ValidPhase, remBatches, remEpisodes, remTypeC, batchSizeOf] at hv ⊢
    exact ⟨hv, fun _ => by omega, by omega, by omega⟩
  | backIndMeas1 idx h s p0 =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_meas := by unfold decideState; rw [hph]
    rw [hdec]
    rw [hph] at hv
    have hA1 : 1 ≤ A := by have := p.hA; omega
    let stBase : AlgoState S A H :=
      { st with
        phase := .backIndMeas1 idx h s p0
        shadow := shadowBatchUpdate st.shadow (fun _ _ _ => 0) 0 paths
        batch_count := st.batch_count + 1 }
    let st' : AlgoState S A H :=
      { stBase with
        piHat := fun h' s' =>
          if h' = h ∧ s' = s then argmaxFin hA1 (decodeAdv p p0 (empCondAct h s paths))
          else stBase.piHat h' s' }
    have hpot := enterBackInd_potential p (H * S - (idx + 1)) (idx + 1) st'
    have htc := (enterBackInd_preserves_buf p (H * S - (idx + 1)) (idx + 1) st').2.2.1
    have hsub : H * S - (idx + 1) = H * S - 1 - idx := by omega
    have heq1 : (H * S - (idx + 1)) * (H * (p.M_steer + 1) + 3) =
        (H * S - 1 - idx) * (H * (p.M_steer + 1) + 3) := by rw [hsub]
    have heq2 : (H * S - (idx + 1)) * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) =
        (H * S - 1 - idx) * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) := by rw [hsub]
    dsimp only [remBatches, remEpisodes, remTypeC, batchSizeOf, st', stBase] at hpot htc ⊢
    refine ⟨hpot.1, fun _ => by omega, by omega, by rw [htc]; exact Nat.add_le_add_left (by omega) _⟩

lemma evalState_invariants {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S) :
    ∀ ph : PathHistory S A H,
      let st := evalState p start ph
      ValidPhase p st.phase ∧
      ph.length + remBatches p st.phase ≤ p.K_max ∨ st.phase = .done ∧
      ValidPhase p st.phase ∧ st.typeC_count ≤ H * S := by
  -- Clean exact tuple invariant by reverse induction
  intro ph
  suffices hinv :
      ValidPhase p (evalState p start ph).phase ∧
      ((evalState p start ph).phase ≠ .done → ph.length + remBatches p (evalState p start ph).phase ≤ p.K_max) ∧
      (evalState p start ph).typeC_count + remTypeC (evalState p start ph).phase ≤ H * S by
    by_cases hd : (evalState p start ph).phase = .done
    · right; exact ⟨hd, hinv.1, by omega⟩
    · left; exact ⟨hinv.1, hinv.2.1 hd⟩
  induction ph using List.reverseRecOn with
  | nil =>
    rw [evalState_nil]
    unfold initState
    have hpot := enterExplore_potential p start 0
      { phase := .done, shadow := fun _ _ _ => 0, transBuf := fun _ _ => [],
        frozenBuf := fun _ _ => [], reachSet := fun _ _ => false,
        coverPol := fun _ _ _ _ => ⟨0, by have := p.hA; omega⟩,
        piHat := fun _ _ => ⟨0, by have := p.hA; omega⟩, typeC_count := 0, batch_count := 0 }
    have htc := (enterExplore_preserves_buf p start 0
      { phase := .done, shadow := fun _ _ _ => 0, transBuf := fun _ _ => [],
        frozenBuf := fun _ _ => [], reachSet := fun _ _ => false,
        coverPol := fun _ _ _ _ => ⟨0, by have := p.hA; omega⟩,
        piHat := fun _ _ => ⟨0, by have := p.hA; omega⟩, typeC_count := 0, batch_count := 0 }).2.2.1
    simp only [Nat.sub_zero] at hpot
    have hK_le : p.R_max * (H * (p.M_steer + 1) + 1) + H * S * (H * (p.M_steer + 1) + 3) +
        H * (p.M_steer + 1) ≤ p.K_max := by
      unfold AlgoParams.K_max
      have h1 : p.R_max * (H * (p.M_steer + 1) + 1) ≤ p.R_max * (H * (p.M_steer + 1) + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : H * (p.M_steer + 1) ≤ 1 * (H * (p.M_steer + 1) + 3) := by omega
      have hsplit : (p.R_max + H * S + 1) * (H * (p.M_steer + 1) + 3) =
          p.R_max * (H * (p.M_steer + 1) + 3) + H * S * (H * (p.M_steer + 1) + 3) +
          1 * (H * (p.M_steer + 1) + 3) := by ring
      omega
    refine ⟨hpot.1, fun _ => by simp only [List.length_nil, zero_add]; exact le_trans hpot.2.1 hK_le, ?_⟩
    rw [htc]
    simpa using hpot.2.2.2
  | append_singleton ph paths ih =>
    rw [evalState_append_singleton]
    have hst := stepState_potential p start (evalState p start ph) ih.1 paths
    refine ⟨hst.1, fun hne => ?_, le_trans hst.2.2.2 ih.2.2⟩
    have hprev_ne : (evalState p start ph).phase ≠ .done := by
      intro hd
      have hstep_eq : stepState p start (evalState p start ph) paths = evalState p start ph := by
        unfold stepState
        have hdec : decideState p (evalState p start ph) = .stop := by unfold decideState; rw [hd]
        rw [hdec]
      rw [hstep_eq] at hne
      exact hne hd
    have hdec_rem := hst.2.1 hprev_ne
    have hprev_bd := ih.2.1 hprev_ne
    simp only [List.length_append, List.length_singleton]
    omega

lemma evalState_validPhase {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) : ValidPhase p (evalState p start ph).phase := by
  rcases evalState_invariants p start ph with ⟨hv, _⟩ | ⟨_, hv, _⟩ <;> exact hv

lemma evalState_done_at_K_max {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) (hlen : p.K_max ≤ ph.length) :
    (evalState p start ph).phase = .done := by
  by_contra hne
  rcases evalState_invariants p start ph with ⟨hv, hle⟩ | ⟨hd, _⟩
  · have hpos : 1 ≤ remBatches p (evalState p start ph).phase := by
      have hM := p.M_steer_pos
      cases hph : (evalState p start ph).phase with
      | done => exact (hne hph).elim
      | steerOcc _ _ _ _ => dsimp only [remBatches]; omega
      | steerStep _ _ _ _ stepIdx =>
        rw [hph] at hv; dsimp only [ValidPhase] at hv; dsimp only [remBatches]; omega
      | exploreRollout _ => dsimp only [remBatches]; omega
      | backIndMeas0 _ _ _ => dsimp only [remBatches]; omega
      | backIndProbe _ _ _ _ => dsimp only [remBatches]; omega
      | backIndMeas1 _ _ _ _ => dsimp only [remBatches]; omega
    omega
  · exact hne hd

lemma evalState_remBatches_strict_anti {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hk₂ : k₂ ≤ ph.length)
    (hne : (evalState p start (ph.take k₁)).phase ≠ .done) :
    remBatches p (evalState p start (ph.take k₂)).phase <
      remBatches p (evalState p start (ph.take k₁)).phase := by
  have hstep1 : remBatches p (evalState p start (ph.take (k₁ + 1))).phase + 1 ≤
      remBatches p (evalState p start (ph.take k₁)).phase := by
    have hlt : k₁ < ph.length := lt_of_lt_of_le hk hk₂
    rw [List.take_succ_eq_append_getElem hlt, evalState_append_singleton]
    exact (stepState_potential p start _ (evalState_validPhase p start _) _).2.1 hne
  have hmono : ∀ (d : ℕ), k₁ + 1 + d ≤ ph.length →
      remBatches p (evalState p start (ph.take (k₁ + 1 + d))).phase ≤
        remBatches p (evalState p start (ph.take (k₁ + 1))).phase := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hlt : k₁ + 1 + d < ph.length := by omega
      rw [show k₁ + 1 + (d + 1) = (k₁ + 1 + d) + 1 by omega,
        List.take_succ_eq_append_getElem hlt, evalState_append_singleton]
      have h1 := ih (by omega)
      by_cases hdn : (evalState p start (ph.take (k₁ + 1 + d))).phase = .done
      · have heq : stepState p start (evalState p start (ph.take (k₁ + 1 + d))) (ph[k₁ + 1 + d]'hlt) =
            evalState p start (ph.take (k₁ + 1 + d)) := by
          unfold stepState
          have hdec : decideState p (evalState p start (ph.take (k₁ + 1 + d))) = .stop := by
            unfold decideState; rw [hdn]
          rw [hdec]
        rw [heq]; exact h1
      · have h2 := (stepState_potential p start _ (evalState_validPhase p start _) (ph[k₁ + 1 + d]'hlt)).2.1 hdn
        omega
  have h2 := hmono (k₂ - (k₁ + 1)) (by omega)
  rw [show k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ by omega] at h2
  omega

lemma evalState_typeC_count_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) : (evalState p start ph).typeC_count ≤ H * S := by
  have h : ∀ ph : PathHistory S A H,
      (evalState p start ph).typeC_count + remTypeC (evalState p start ph).phase ≤ H * S := by
    intro ph
    induction ph using List.reverseRecOn with
    | nil =>
      rw [evalState_nil]; unfold initState
      let st0 : AlgoState S A H :=
        { phase := .done, shadow := fun _ _ _ => 0, transBuf := fun _ _ => [],
          frozenBuf := fun _ _ => [], reachSet := fun _ _ => false,
          coverPol := fun _ _ _ _ => ⟨0, by have := p.hA; omega⟩,
          piHat := fun _ _ => ⟨0, by have := p.hA; omega⟩, typeC_count := 0, batch_count := 0 }
      have hpot := enterExplore_potential p start 0 st0
      have htc := (enterExplore_preserves_buf p start 0 st0).2.2.1
      change (enterExplore p start 0 st0).typeC_count + remTypeC (enterExplore p start 0 st0).phase ≤ H * S
      rw [htc]
      simpa [st0] using hpot.2.2.2
    | append_singleton ph paths ih =>
      rw [evalState_append_singleton]
      exact le_trans (stepState_potential p start _ (evalState_validPhase p start _) _).2.2.2 ih
  have := h ph; omega

-- Deterministic bonus cap and step-size admissibility (for ALL S, A, H >= 1 and 0 < eps < 1)
theorem reinforceBonusRule_bonus_and_step_caps {S A H : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (start : Fin S) (ph : PathHistory S A H) :
    match reinforceBonusRule.decide S A H start ε ph with
    | .stop => True
    | .run b η B =>
        (∀ h s a, 0 ≤ b h s a ∧ b h s a ≤ Q_poly S A H (1 / ε)) ∧
        0 ≤ η ∧
        (∀ τ : Traj S A H, η * pathBonus b τ ≤ 1) ∧
        1 ≤ B := by
  by_cases hA2 : 2 ≤ A
  · let p : AlgoParams S A H ε := ⟨hS, hA2, hH, hε0, hε1⟩
    rw [reinforceBonusRule_decide_eq p start ph]
    unfold decideState
    have hQnn : 0 ≤ Q_poly S A H (1 / ε) := by
      have := p.S_pos; have := p.A_pos; have := p.H_pos; have := p.E_pos
      unfold Q_poly; positivity
    cases (evalState p start ph).phase with
    | done => trivial
    | steerOcc _ _ _ _ =>
      exact ⟨fun _ _ _ => ⟨le_rfl, hQnn⟩, le_rfl, fun _ => by simp [pathBonus], p.B_occ_pos⟩
    | exploreRollout _ =>
      exact ⟨fun _ _ _ => ⟨le_rfl, hQnn⟩, le_rfl, fun _ => by simp [pathBonus], p.N_exp_pos⟩
    | backIndMeas0 _ _ _ =>
      exact ⟨fun _ _ _ => ⟨le_rfl, hQnn⟩, le_rfl, fun _ => by simp [pathBonus], p.B_meas_pos⟩
    | backIndProbe _ _ _ _ =>
      exact ⟨fun _ _ _ => ⟨le_rfl, hQnn⟩, le_of_lt p.eta_probe_pos, fun _ => by simp [pathBonus], p.B_probe_pos⟩
    | backIndMeas1 _ _ _ _ =>
      exact ⟨fun _ _ _ => ⟨le_rfl, hQnn⟩, le_rfl, fun _ => by simp [pathBonus], p.B_meas_pos⟩
    | steerStep _ target hIdx activeCur _ =>
      have hC_pos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
      have hCQ : (p.C_scale : ℝ) ≤ Q_poly S A H (1 / ε) := p.C_scale_le_Q_poly
      have hbd := surgicalLaserBonus_mem_Icc hA hIdx (activeCur hIdx)
        (fun s a => targetLogits target hIdx s a) (evalState p start ph).shadow
      refine ⟨fun h s a => ⟨mul_nonneg (le_of_lt hC_pos) (hbd.1 h s a).1, ?_⟩,
        by positivity, fun τ => ?_, p.B_steer_pos⟩
      · calc (p.C_scale : ℝ) * surgicalLaserBonus hA hIdx (activeCur hIdx)
              (fun s a => targetLogits target hIdx s a) (evalState p start ph).shadow h s a
            ≤ (p.C_scale : ℝ) * 1 := mul_le_mul_of_nonneg_left (hbd.1 h s a).2 (le_of_lt hC_pos)
          _ = (p.C_scale : ℝ) := mul_one _
          _ ≤ Q_poly S A H (1 / ε) := hCQ
      · have hpb : pathBonus (fun h s a => (p.C_scale : ℝ) *
            surgicalLaserBonus hA hIdx (activeCur hIdx)
              (fun s a => targetLogits target hIdx s a) (evalState p start ph).shadow h s a) τ =
            (p.C_scale : ℝ) * pathBonus (surgicalLaserBonus hA hIdx (activeCur hIdx)
              (fun s a => targetLogits target hIdx s a) (evalState p start ph).shadow) τ := by
          unfold pathBonus; rw [← Finset.mul_sum]
        rw [hpb, hbd.2 τ, one_div, inv_mul_cancel_left₀ (ne_of_gt hC_pos)]
        exact (hbd.1 hIdx (τ.states hIdx.castSucc) (τ.actions hIdx)).2
  · have hA1 : A = 1 := by omega
    subst hA1
    rw [reinforceBonusRule_decide_A1 start ph]
    split_ifs
    · have hQnn : 0 ≤ Q_poly S 1 H (1 / ε) := by unfold Q_poly; positivity
      exact ⟨fun _ _ _ => ⟨le_rfl, hQnn⟩, le_rfl, fun _ => by simp [pathBonus], le_rfl⟩
    · trivial

theorem reinforceBonusRule_stopsWithin {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (start : Fin S) :
    stopsWithin reinforceBonusRule S A H start ε p.K_max := by
  intro ph hlen
  rw [reinforceBonusRule_decide_eq p start ph]
  have hd : (evalState p start ph).phase = .done :=
    evalState_done_at_K_max p start ph hlen
  unfold decideState; rw [hd]

theorem reinforceBonusRule_stopsWithin_A1 {S H : ℕ} (start : Fin S) (ε : ℝ) :
    stopsWithin reinforceBonusRule S 1 H start ε 1 := by
  intro ph hlen
  rw [reinforceBonusRule_decide_A1 start ph]
  have hne : ph.length ≠ 0 := by omega
  simp [hne]

-- Deterministic total episode bound <= P_poly along any valid run transcript
def ValidTranscript {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    FullTranscript S A H → Prop
  | [] => True
  | hd :: tl =>
      let tr := hd :: tl
      let prev := tr.dropLast
      let bRec := tr.getLast (List.cons_ne_nil hd tl)
      ValidTranscript rule start ε prev ∧
      match rule.decide S A H start ε (stripReturns prev) with
      | .stop => False
      | .run _ _ B => bRec.1 = B
termination_by tr => tr.length
decreasing_by
  simp

lemma ValidTranscript_append_singleton {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    (tr : FullTranscript S A H) (bRec : BatchRec S A H) :
    ValidTranscript rule start ε (tr ++ [bRec]) ↔
      ValidTranscript rule start ε tr ∧
      match rule.decide S A H start ε (stripReturns tr) with
      | .stop => False
      | .run _ _ B => bRec.1 = B := by
  conv_lhs => unfold ValidTranscript
  cases hlist : tr ++ [bRec] with
  | nil => exact (List.append_ne_nil_of_right_ne_nil tr (List.cons_ne_nil bRec []) hlist).elim
  | cons hd tl =>
    simp only [← hlist, List.dropLast_concat, List.getLast_concat]

lemma measurable_validTranscript_set {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    (k : ℕ) :
    MeasurableSet {tr : FullTranscript S A H |
      ValidTranscript rule start ε tr ∧ tr.length ≤ k ∧
        (tr.length = k ∨ rule.decide S A H start ε (stripReturns tr) = .stop)} := by
  let g : FullTranscript S A H → List ℕ × PathHistory S A H :=
    fun tr => (tr.map Sigma.fst, stripReturns tr)
  have hg : Measurable g := by
    have hm1 : Measurable (fun tr : FullTranscript S A H => tr.map Sigma.fst) := by
      apply measurable_of_list_ofFn
      intro n
      have heq : (fun v : Fin n → BatchRec S A H => (List.ofFn v).map Sigma.fst) =
          fun v => List.ofFn (fun i => (v i).1) := by
        funext v; simp [List.map_ofFn]; rfl
      rw [heq]
      apply measurable_to_list
      have heq2 : (fun v : Fin n → BatchRec S A H => listEquivSigma ℕ (List.ofFn fun i => (v i).1)) =
          fun v => ⟨n, fun i => (v i).1⟩ := by
        funext v
        exact (listEquivSigma ℕ).right_inv ⟨n, fun i => (v i).1⟩
      rw [heq2]
      refine (measurable_sigma_mk (β := fun m => Fin m → ℕ) n).comp ?_
      rw [measurable_pi_iff]
      intro i
      exact measurable_sigma_fst.comp (measurable_pi_apply i)
    exact hm1.prodMk measurable_stripReturns
  let P : Set (FullTranscript S A H) :=
    {tr | ValidTranscript rule start ε tr ∧ tr.length ≤ k ∧
      (tr.length = k ∨ rule.decide S A H start ε (stripReturns tr) = .stop)}
  have hfactor : P = g ⁻¹' (g '' P) := by
    refine Set.Subset.antisymm (fun tr htr => ⟨tr, htr, rfl⟩) (fun tr htr => ?_)
    rcases htr with ⟨tr', htr', hgeq⟩
    have hlen : tr'.length = tr.length := by
      have := congrArg (fun p => p.1.length) hgeq; simpa [g] using this
    have hsr : stripReturns tr' = stripReturns tr := congrArg Prod.snd hgeq
    have hB : tr'.map Sigma.fst = tr.map Sigma.fst := congrArg Prod.fst hgeq
    have hvt : ∀ (a b : FullTranscript S A H),
        a.map Sigma.fst = b.map Sigma.fst → stripReturns a = stripReturns b →
        ValidTranscript rule start ε a → ValidTranscript rule start ε b := by
      intro a
      induction a using List.reverseRecOn with
      | nil =>
        intro b hB' _ _
        cases b with
        | nil => unfold ValidTranscript; trivial
        | cons _ _ => simp at hB'
      | append_singleton a x iha =>
        intro b hB' hsr' hva
        cases b using List.reverseRecOn with
        | nil => simp at hB'
        | append_singleton b y =>
          simp only [List.map_append, List.map_singleton] at hB'
          have hlen_ab : a.length = b.length := by
            have := congrArg List.length hB'; simp at this; exact this
          have hB_prev : a.map Sigma.fst = b.map Sigma.fst := by
            have := congrArg (List.take a.length) hB'
            simpa [List.take_append_of_le_length, hlen_ab] using this
          have hB_last : x.1 = y.1 := by
            have := congrArg (fun l => l.getLast?) hB'
            simpa using this
          simp only [stripReturns, List.map_append, List.map_singleton] at hsr'
          have hsr_prev : stripReturns a = stripReturns b := by
            have := congrArg (List.take a.length) hsr'
            simpa [stripReturns, List.take_append_of_le_length, hlen_ab] using this
          rw [ValidTranscript_append_singleton] at hva ⊢
          refine ⟨iha b hB_prev hsr_prev hva.1, ?_⟩
          rw [← hsr_prev, ← hB_last]
          exact hva.2
    have htr'_le := htr'.2.1
    refine ⟨hvt tr' tr hB hsr htr'.1, by omega, ?_⟩
    rw [← hlen, ← hsr]; exact htr'.2.2
  change MeasurableSet P
  rw [hfactor]
  haveI : DiscreteMeasurableSpace (List ℕ) := discreteMeasurableSpace_list
  haveI : DiscreteMeasurableSpace (PathHistory S A H) := discreteMeasurableSpace_list
  exact hg (.of_discrete)

lemma ae_runMeasure_validTranscript {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) :
    ∀ k : ℕ, ∀ᵐ tr ∂(runMeasure rule M ε k),
      ValidTranscript rule M.start ε tr ∧ tr.length ≤ k ∧
      (tr.length = k ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop) := by
  intro k
  induction k with
  | zero =>
    unfold runMeasure
    rw [ae_dirac_iff (measurable_validTranscript_set rule M.start ε 0)]
    exact ⟨by unfold ValidTranscript; trivial, le_rfl, Or.inl rfl⟩
  | succ k ih =>
    let P : Set (FullTranscript S A H) :=
      {tr | ValidTranscript rule M.start ε tr ∧ tr.length ≤ k + 1 ∧
        (tr.length = k + 1 ∨ rule.decide S A H M.start ε (stripReturns tr) = .stop)}
    have hP_ms : MeasurableSet P := measurable_validTranscript_set rule M.start ε (k + 1)
    rw [ae_iff]
    change (runMeasure rule M ε (k + 1)) Pᶜ = 0
    unfold runMeasure
    rw [Measure.bind_apply hP_ms.compl (measurable_stepKernel hA rule M ε).aemeasurable]
    have hae : ∀ᵐ tr ∂(runMeasure rule M ε k), stepKernel rule M ε tr Pᶜ = 0 := by
      filter_upwards [ih] with tr htr
      unfold stepKernel
      cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
      | stop =>
        rw [Measure.dirac_apply' _ hP_ms.compl]
        have hmem : tr ∈ P := ⟨htr.1, Nat.le_succ_of_le htr.2.1, Or.inr hdec⟩
        simp [hmem]
      | run b η B =>
        have hlen : tr.length = k := by
          rcases htr.2.2 with hlen | hst
          · exact hlen
          · rw [hdec] at hst; cases hst
        have hm1 : Measurable (fun bRec : BatchRec S A H => tr ++ [bRec]) :=
          measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hm1 hP_ms.compl]
        unfold batchRecMeasure
        rw [Measure.map_apply (measurable_batchRecOfEps B) (hm1 hP_ms.compl)]
        have hempty : batchRecOfEps B ⁻¹' ((fun bRec => tr ++ [bRec]) ⁻¹' Pᶜ) = ∅ := by
          ext eps
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
            not_not, P, Set.mem_setOf_eq]
          rw [ValidTranscript_append_singleton, hdec]
          exact ⟨⟨htr.1, rfl⟩, by simp [hlen], Or.inl (by simp [hlen])⟩
        rw [hempty, measure_empty]
    rw [lintegral_congr_ae hae, lintegral_zero]

theorem reinforceBonusRule_totalEpisodes_le_P_poly {S A H : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (start : Fin S) (tr : FullTranscript S A H)
    (hv : ValidTranscript reinforceBonusRule start ε tr) :
    (totalEpisodes (stripReturns tr) : ℝ) ≤ P_poly S A H (1 / ε) := by
  by_cases hA2 : 2 ≤ A
  · let p : AlgoParams S A H ε := ⟨hS, hA2, hH, hε0, hε1⟩
    suffices hnat : totalEpisodes (stripReturns tr) + remEpisodes p (evalState p start (stripReturns tr)).phase ≤
        p.R_max * (H * (p.B_occ + p.M_steer * p.B_steer) + p.N_exp) +
        H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) +
        H * (p.B_occ + p.M_steer * p.B_steer) by
      have hle : totalEpisodes (stripReturns tr) ≤
          p.R_max * (H * (p.B_occ + p.M_steer * p.B_steer) + p.N_exp) +
          H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) +
          H * (p.B_occ + p.M_steer * p.B_steer) := by omega
      have hcast : (totalEpisodes (stripReturns tr) : ℝ) ≤
          ((p.R_max * (H * (p.B_occ + p.M_steer * p.B_steer) + p.N_exp) +
            H * S * (H * (p.B_occ + p.M_steer * p.B_steer) + 2 * p.B_meas + p.B_probe) +
            H * (p.B_occ + p.M_steer * p.B_steer) : ℕ) : ℝ) := by exact_mod_cast hle
      exact le_trans hcast p.total_episodes_le_P_poly
    induction tr using List.reverseRecOn with
    | nil =>
      simp only [stripReturns, List.map_nil, totalEpisodes, List.sum_nil, zero_add, evalState_nil]
      unfold initState
      let st0 : AlgoState S A H :=
        { phase := .done, shadow := fun _ _ _ => 0, transBuf := fun _ _ => [],
          frozenBuf := fun _ _ => [], reachSet := fun _ _ => false,
          coverPol := fun _ _ _ _ => ⟨0, by have := p.hA; omega⟩,
          piHat := fun _ _ => ⟨0, by have := p.hA; omega⟩, typeC_count := 0, batch_count := 0 }
      have hpot := enterExplore_potential p start 0 st0
      change remEpisodes p (enterExplore p start 0 st0).phase ≤ _
      simpa using hpot.2.2.1
    | append_singleton tr bRec ih =>
      rw [ValidTranscript_append_singleton, reinforceBonusRule_decide_eq p start (stripReturns tr)] at hv
      have hprev := ih hv.1
      have hst := stepState_potential p start (evalState p start (stripReturns tr))
        (evalState_validPhase p start _) (stripBatch bRec)
      have hB : bRec.1 = batchSizeOf (decideState p (evalState p start (stripReturns tr))) := by
        cases hdec : decideState p (evalState p start (stripReturns tr)) with
        | stop => rw [hdec] at hv; exact hv.2.elim
        | run _ _ B => rw [hdec] at hv; exact hv.2
      have htot : totalEpisodes (stripReturns (tr ++ [bRec])) =
          totalEpisodes (stripReturns tr) + bRec.1 := by
        rw [totalEpisodes_stripReturns, totalEpisodes_stripReturns]
        simp
      have hsr : stripReturns (tr ++ [bRec]) = stripReturns tr ++ [stripBatch bRec] := by
        simp [stripReturns]
      rw [htot, hsr, evalState_append_singleton, hB]
      omega
  · have hA1 : A = 1 := by omega
    subst hA1
    have hle1 : totalEpisodes (stripReturns tr) ≤ 1 := by
      cases tr with
      | nil => simp [totalEpisodes, stripReturns]
      | cons b0 rest =>
        cases rest with
        | nil =>
          have hv1 := (ValidTranscript_append_singleton reinforceBonusRule start ε [] b0).mp (by simpa using hv)
          rw [reinforceBonusRule_decide_A1] at hv1
          simp only [stripReturns, List.map_nil, List.length_nil, ↓reduceIte] at hv1
          rw [totalEpisodes_stripReturns]
          simp [hv1.2]
        | cons b1 rest' =>
          have htake : ValidTranscript reinforceBonusRule start ε ([b0] ++ [b1]) := by
            have hprefix : ∀ (l₁ l₂ : FullTranscript S 1 H),
                ValidTranscript reinforceBonusRule start ε (l₁ ++ l₂) →
                ValidTranscript reinforceBonusRule start ε l₁ := by
              intro l₁ l₂
              induction l₂ using List.reverseRecOn with
              | nil => simp
              | append_singleton l₂ x ihl =>
                intro h
                rw [← List.append_assoc, ValidTranscript_append_singleton] at h
                exact ihl h.1
            exact hprefix [b0, b1] rest' (by simpa using hv)
          rw [ValidTranscript_append_singleton, reinforceBonusRule_decide_A1] at htake
          simp [stripReturns] at htake
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hE1 : (1 : ℝ) ≤ (1 / ε) := le_of_lt ((one_lt_div hε0).mpr hε1)
    have h1 : (1 : ℝ) ≤ P_poly S 1 H (1 / ε) := by
      unfold P_poly
      have : (1 : ℝ) ≤ (S : ℝ) ^ 37 := one_le_pow₀ hS1
      have : (1 : ℝ) ≤ (H : ℝ) ^ 77 := one_le_pow₀ hH1
      have : (1 : ℝ) ≤ (1 / ε) ^ 30 := one_le_pow₀ hE1
      have hSH : (1 : ℝ) ≤ (S : ℝ) ^ 37 * (H : ℝ) ^ 77 := by nlinarith
      have hSHE : (1 : ℝ) ≤ (S : ℝ) ^ 37 * (H : ℝ) ^ 77 * (1 / ε) ^ 30 := by nlinarith
      simp only [Nat.cast_one, one_pow, mul_one]
      linarith
    have hcast : (totalEpisodes (stripReturns tr) : ℝ) ≤ 1 := by exact_mod_cast hle1
    exact le_trans hcast h1

-- Section 13: Lemma 5 (High-Probability Good Event E_good with Pr_M(E_good) >= 5/6)

-- 13.1 Step and Disjoint-Union Kernel Bounds with Length & Validity Guard
lemma runMeasure_step_bound_valid {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) {N k : ℕ} (hkN : k < N)
    {Bad : Set (FullTranscript S A H)} (hBad_ms : MeasurableSet Bad)
    (hBad_pref : ∀ tr, tr ∈ Bad ↔ tr.take (k + 1) ∈ Bad)
    {Active : Set (FullTranscript S A H)} (hAct_ms : MeasurableSet Active)
    (hAct_pref : ∀ tr, tr ∈ Active ↔ tr.take k ∈ Active)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ tr : FullTranscript S A H, allReturnsValid tr → tr.length ≤ k →
      stepKernel rule M ε tr Bad ≤ ENNReal.ofReal δ * Active.indicator 1 tr) :
    (runMeasure rule M ε N).real Bad ≤ δ * (runMeasure rule M ε N).real Active := by
  haveI := isProbabilityMeasure_runMeasure hA rule M ε N
  haveI := isProbabilityMeasure_runMeasure hA rule M ε k
  rw [Measure.real, Measure.real,
    runMeasure_prefix_stable hA rule M ε hBad_ms hBad_pref N hkN,
    runMeasure_prefix_stable hA rule M ε hAct_ms hAct_pref N (Nat.le_of_lt hkN)]
  conv_lhs => unfold runMeasure
  rw [Measure.bind_apply hBad_ms (measurable_stepKernel hA rule M ε).aemeasurable]
  have hle : ∫⁻ tr, stepKernel rule M ε tr Bad ∂(runMeasure rule M ε k) ≤
      ENNReal.ofReal δ * runMeasure rule M ε k Active := by
    calc
      ∫⁻ tr, stepKernel rule M ε tr Bad ∂(runMeasure rule M ε k)
          ≤ ∫⁻ tr, ENNReal.ofReal δ * Active.indicator 1 tr ∂(runMeasure rule M ε k) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_runMeasure_allReturnsValid hA rule M ε k,
          ae_runMeasure_validTranscript hA rule M ε k] with tr htr1 htr2
        exact hstep tr htr1 htr2.2.1
      _ = ENNReal.ofReal δ * ∫⁻ tr, Active.indicator 1 tr ∂(runMeasure rule M ε k) :=
        lintegral_const_mul _ (measurable_const.indicator hAct_ms)
      _ = ENNReal.ofReal δ * runMeasure rule M ε k Active := by
        rw [lintegral_indicator_one hAct_ms]
  have hne_top : ENNReal.ofReal δ * runMeasure rule M ε k Active ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  calc
    (∫⁻ tr, stepKernel rule M ε tr Bad ∂(runMeasure rule M ε k)).toReal
        ≤ (ENNReal.ofReal δ * runMeasure rule M ε k Active).toReal :=
      ENNReal.toReal_mono hne_top hle
    _ = δ * (runMeasure rule M ε k Active).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ]

lemma runMeasure_disjoint_union_bound_valid {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) (N : ℕ)
    (Bad : Fin N → Set (FullTranscript S A H))
    (Active : Fin N → Set (FullTranscript S A H))
    (hBad_ms : ∀ k : Fin N, MeasurableSet (Bad k))
    (hBad_pref : ∀ k : Fin N, ∀ tr, tr ∈ Bad k ↔ tr.take (k.1 + 1) ∈ Bad k)
    (hAct_ms : ∀ k : Fin N, MeasurableSet (Active k))
    (hAct_pref : ∀ k : Fin N, ∀ tr, tr ∈ Active k ↔ tr.take k.1 ∈ Active k)
    (hdisj : Pairwise (fun k₁ k₂ : Fin N => Disjoint (Active k₁) (Active k₂)))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ k : Fin N, ∀ tr : FullTranscript S A H, allReturnsValid tr → tr.length ≤ k.1 →
      stepKernel rule M ε tr (Bad k) ≤ ENNReal.ofReal δ * (Active k).indicator 1 tr) :
    (runMeasure rule M ε N).real (⋃ k : Fin N, Bad k) ≤ δ := by
  haveI := isProbabilityMeasure_runMeasure hA rule M ε N
  let μ := runMeasure rule M ε N
  have hunion : μ.real (⋃ k : Fin N, Bad k) ≤ ∑ k : Fin N, μ.real (Bad k) := by
    have h1 := measure_iUnion_fintype_le μ Bad
    have hfin : ∑ k : Fin N, μ (Bad k) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun k _ => measure_ne_top μ (Bad k))
    calc
      (μ (⋃ k : Fin N, Bad k)).toReal ≤ (∑ k : Fin N, μ (Bad k)).toReal :=
        ENNReal.toReal_mono hfin h1
      _ = ∑ k : Fin N, (μ (Bad k)).toReal :=
        ENNReal.toReal_sum (fun k _ => measure_ne_top μ (Bad k))
  have hsum_act : ∑ k : Fin N, μ.real (Active k) ≤ 1 := by
    have heq : μ (⋃ k : Fin N, Active k) = ∑ k : Fin N, μ (Active k) :=
      measure_iUnion hdisj hAct_ms |> fun h => by rw [h, tsum_fintype]
    have hle1 : ∑ k : Fin N, μ (Active k) ≤ 1 := by
      rw [← heq]; exact prob_le_one
    have hfin : ∑ k : Fin N, μ (Active k) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun k _ => measure_ne_top μ (Active k))
    calc
      ∑ k : Fin N, (μ (Active k)).toReal = (∑ k : Fin N, μ (Active k)).toReal :=
        (ENNReal.toReal_sum (fun k _ => measure_ne_top μ (Active k))).symm
      _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      _ = 1 := by simp
  calc
    μ.real (⋃ k : Fin N, Bad k) ≤ ∑ k : Fin N, μ.real (Bad k) := hunion
    _ ≤ ∑ k : Fin N, δ * μ.real (Active k) :=
      Finset.sum_le_sum (fun k _ =>
        runMeasure_step_bound_valid hA rule M ε k.2 (hBad_ms k) (hBad_pref k)
          (hAct_ms k) (hAct_pref k) hδ (hstep k))
    _ = δ * ∑ k : Fin N, μ.real (Active k) := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hsum_act hδ
    _ = δ := mul_one δ

-- 13.2 Episode-Measure Expectation Identities for Indicators and Gradients
lemma integral_episodeMeasure_ind_state {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) (h : Fin H) (s : Fin S) :
    ∫ ep, (if ep.1.states h.castSucc = s then (1 : ℝ) else 0) ∂(episodeMeasure M π) =
      stateOcc M π h s := by
  have hint : ∀ τ : Traj S A H,
      Integrable (fun _ : ℝ => if τ.states h.castSucc = s then (1 : ℝ) else 0) (epReturnLaw M τ) :=
    fun _ => integrable_const _
  rw [integral_episodeMeasure M hπ hint]
  unfold stateOcc
  apply Finset.sum_congr rfl
  intro τ _
  dsimp only
  rw [integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  split_ifs <;> ring

lemma integral_episodeMeasure_ind_state_action {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) (h : Fin H) (s : Fin S) (a : Fin A) :
    ∫ ep, (if ep.1.states h.castSucc = s ∧ ep.1.actions h = a then (1 : ℝ) else 0) ∂(episodeMeasure M π) =
      stateOcc M π h s * π h s a := by
  have hint : ∀ τ : Traj S A H,
      Integrable (fun _ : ℝ => if τ.states h.castSucc = s ∧ τ.actions h = a then (1 : ℝ) else 0)
        (epReturnLaw M τ) := fun _ => integrable_const _
  rw [integral_episodeMeasure M hπ hint]
  have h1 : ∀ τ : Traj S A H,
      trajProb M π τ * ∫ _ : ℝ, (if τ.states h.castSucc = s ∧ τ.actions h = a then (1 : ℝ) else 0)
          ∂(epReturnLaw M τ) =
      trajProb M π τ * ((if τ.states h.castSucc = s ∧ τ.actions h = a then (1 : ℝ) else 0) *
        (∑ h' : Fin H, if h.1 ≤ h'.1 then (if h' = h then (1 : ℝ) else 0) else 0)) := by
    intro τ
    rw [integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hsum1 : ∑ h' : Fin H, (if h.1 ≤ h'.1 then (if h' = h then (1 : ℝ) else 0) else 0) = 1 := by
      have ht : ∀ h' : Fin H, (if h.1 ≤ h'.1 then (if h' = h then (1 : ℝ) else 0) else 0) =
          if h' = h then 1 else 0 := by
        intro h'; by_cases he : h' = h
        · subst he; simp
        · simp [he]
      simp_rw [ht]; simp
    rw [hsum1, mul_one]
  simp_rw [h1]
  have hmul : ∀ τ : Traj S A H,
      trajProb M π τ * ((if τ.states h.castSucc = s ∧ τ.actions h = a then (1 : ℝ) else 0) *
        (∑ h' : Fin H, if h.1 ≤ h'.1 then (if h' = h then (1 : ℝ) else 0) else 0)) =
      trajProb M π τ * (if τ.states h.castSucc = s ∧ τ.actions h = a then (1 : ℝ) else 0) *
        (∑ h' : Fin H, if h.1 ≤ h'.1 then (if h' = h then (1 : ℝ) else 0) else 0) :=
    fun τ => by ring
  simp_rw [hmul]
  rw [sum_trajProb_suffix M (fun h' _ _ => if h' = h then 1 else 0) hπ h
    (fun s' a' => if s' = s ∧ a' = a then 1 else 0)]
  have hQ1 : ∀ s' a', Qval M (fun h' _ _ => if h' = h then 1 else 0) π h s' a' = 1 := by
    intro s' a'
    unfold Qval
    have hV0 : ∀ k, h.1 < k → ∀ s'', Vval M (fun h' _ _ => if h' = h then 1 else 0) π k s'' = 0 := by
      suffices hrem : ∀ rem ≤ H, h.1 < H - rem → ∀ s'',
          Vval M (fun h' _ _ => if h' = h then 1 else 0) π (H - rem) s'' = 0 by
        intro k hk s''
        by_cases hkH : k ≤ H
        · have := hrem (H - k) (by omega) (by omega) s''
          rwa [show H - (H - k) = k by omega] at this
        · simp [Vval, hkH]
      intro rem
      induction rem with
      | zero => intro _ _ _; simp [Vval_H]
      | succ rem ih =>
        intro hle hgt s''
        let h'' : Fin H := ⟨H - (rem + 1), by omega⟩
        have hne : h'' ≠ h := fun hc => by have := congrArg Fin.val hc; dsimp [h''] at this; omega
        rw [show H - (rem + 1) = h''.1 from rfl, Vval_eq_sum_Qval]
        apply Finset.sum_eq_zero; intro a'' _
        unfold Qval
        dsimp only
        rw [if_neg hne, zero_add, show h''.1 + 1 = H - rem by dsimp [h'']; omega]
        simp_rw [ih (by omega) (by omega), mul_zero, Finset.sum_const_zero, mul_zero]
    dsimp only
    rw [if_pos rfl]
    simp_rw [hV0 (h.1 + 1) (Nat.lt_succ_self _), mul_zero, Finset.sum_const_zero, add_zero]
  simp_rw [hQ1, mul_one]
  have hinner : ∀ s' : Fin S,
      ∑ a' : Fin A, π h s' a' * (if s' = s ∧ a' = a then (1 : ℝ) else 0) =
      if s' = s then π h s a else 0 := by
    intro s'
    by_cases hs' : s' = s
    · subst hs'
      have ht : ∀ a' : Fin A, π h s' a' * (if s' = s' ∧ a' = a then (1 : ℝ) else 0) =
          if a' = a then π h s' a else 0 := by
        intro a'; by_cases ha' : a' = a
        · subst ha'; simp
        · simp [ha']
      rw [Finset.sum_congr rfl (fun a' _ => ht a')]
      simp
    · simp [hs']
  simp_rw [hinner]
  have houter : ∀ s' : Fin S,
      stateOcc M π h s' * (if s' = s then π h s a else 0) =
      if s' = s then stateOcc M π h s * π h s a else 0 := by
    intro s'; by_cases hs' : s' = s
    · subst hs'; simp
    · simp [hs']
  rw [Finset.sum_congr rfl (fun s' _ => houter s')]
  simp

lemma measurable_list_getD {S A H : ℕ} (k : ℕ) (dflt : BatchRec S A H) :
    Measurable (fun tr : FullTranscript S A H => tr.getD k dflt) := by
  apply measurable_of_list_ofFn
  intro n
  by_cases hk : k < n
  · have heq : (fun v : Fin n → BatchRec S A H => (List.ofFn v).getD k dflt) =
        fun v => v ⟨k, hk⟩ := by
      funext v
      have hlen : k < (List.ofFn v).length := by rw [List.length_ofFn]; exact hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]
    rw [heq]; exact measurable_pi_apply (⟨k, hk⟩ : Fin n)
  · have heq : (fun v : Fin n → BatchRec S A H => (List.ofFn v).getD k dflt) = fun _ => dflt := by
      funext v
      have hge : (List.ofFn v).length ≤ k := by rw [List.length_ofFn]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rw [heq]; exact measurable_const

lemma measurable_prefix_batch_set {S A H : ℕ} (k : ℕ)
    (P : FullTranscript S A H → BatchRec S A H → Prop)
    (hP_ms : MeasurableSet {q : FullTranscript S A H × BatchRec S A H | P q.1 q.2}) :
    MeasurableSet {tr : FullTranscript S A H |
      ∃ (hk : k < tr.length), P (tr.take k) (tr[k]'hk)} := by
  let dflt : BatchRec S A H := ⟨0, Fin.elim0, Fin.elim0⟩
  have heq : {tr : FullTranscript S A H | ∃ (hk : k < tr.length), P (tr.take k) (tr[k]'hk)} =
      {tr : FullTranscript S A H | k + 1 ≤ tr.length} ∩
      ((fun tr => (tr.take k, tr.getD k dflt)) ⁻¹' {q | P q.1 q.2}) := by
    ext tr
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hk, hP⟩
      refine ⟨hk, ?_⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    · rintro ⟨hk, hP⟩
      refine ⟨hk, ?_⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hP
  rw [heq]
  have h1 : MeasurableSet {tr : FullTranscript S A H | k + 1 ≤ tr.length} :=
    measurable_list_length (.of_discrete)
  have h2 : Measurable (fun tr : FullTranscript S A H => (tr.take k, tr.getD k dflt)) :=
    (measurable_list_take k).prodMk (measurable_list_getD k dflt)
  exact h1.inter (h2 hP_ms)

lemma prefix_batch_set_pref {S A H : ℕ} (k : ℕ)
    (P : FullTranscript S A H → BatchRec S A H → Prop) (tr : FullTranscript S A H) :
    (∃ (hk : k < tr.length), P (tr.take k) (tr[k]'hk)) ↔
      (∃ (hk : k < (tr.take (k + 1)).length), P ((tr.take (k + 1)).take k) ((tr.take (k + 1))[k]'hk)) := by
  constructor
  · rintro ⟨hk, hP⟩
    have hk' : k < (tr.take (k + 1)).length := by rw [List.length_take]; omega
    refine ⟨hk', ?_⟩
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ k), List.getElem_take]
    exact hP
  · rintro ⟨hk', hP⟩
    have hk : k < tr.length := by rw [List.length_take] at hk'; omega
    refine ⟨hk, ?_⟩
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ k), List.getElem_take] at hP
    exact hP

-- Helper: single-step bound on stepKernel for prefix-batch events
lemma stepKernel_prefix_batch_bound {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (M : TabularMDP S A H) (ε : ℝ) (k : ℕ)
    (P : FullTranscript S A H → BatchRec S A H → Prop)
    (hP_ms : MeasurableSet {q : FullTranscript S A H × BatchRec S A H | P q.1 q.2})
    (Active : Set (FullTranscript S A H))
    {δ : ℝ}
    (tr : FullTranscript S A H) (hlen : tr.length ≤ k)
    (hnot_act : tr.length = k → tr ∉ Active → ∀ bRec, ¬ P tr bRec)
    (hact_run : tr.length = k → tr ∈ Active →
      match rule.decide S A H M.start ε (stripReturns tr) with
      | .stop => False
      | .run _ _ B =>
          (batchRecMeasure M (softmaxPolicy (currentLogits rule M.start ε tr)) B).real
            {bRec | P tr bRec} ≤ δ) :
    stepKernel rule M ε tr {tr' | ∃ (hk : k < tr'.length), P (tr'.take k) (tr'[k]'hk)} ≤
      ENNReal.ofReal δ * Active.indicator 1 tr := by
  let Bad := {tr' : FullTranscript S A H | ∃ (hk : k < tr'.length), P (tr'.take k) (tr'[k]'hk)}
  have hBad_ms : MeasurableSet Bad := measurable_prefix_batch_set k P hP_ms
  unfold stepKernel
  by_cases hlt : tr.length < k
  · have htr_not : tr ∉ Bad := by
      rintro ⟨hk, _⟩; omega
    cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
    | stop =>
      rw [Measure.dirac_apply' _ hBad_ms, Set.indicator_of_notMem htr_not]; exact zero_le _
    | run b η B =>
      have hm1 : Measurable (fun bRec : BatchRec S A H => tr ++ [bRec]) :=
        measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hm1 hBad_ms]
      have hempty : (fun bRec => tr ++ [bRec]) ⁻¹' Bad = ∅ := by
        ext bRec; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Bad, Set.mem_setOf_eq]
        rintro ⟨hk, _⟩; simp at hk; omega
      rw [hempty, measure_empty]; exact zero_le _
  · have heq_len : tr.length = k := by omega
    by_cases hact : tr ∈ Active
    · rw [Set.indicator_of_mem hact, Pi.one_apply, mul_one]
      have hrun := hact_run heq_len hact
      cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
      | stop => rw [hdec] at hrun; exact hrun.elim
      | run b η B =>
        rw [hdec] at hrun
        have hm1 : Measurable (fun bRec : BatchRec S A H => tr ++ [bRec]) :=
          measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hm1 hBad_ms]
        have hpre : (fun bRec => tr ++ [bRec]) ⁻¹' Bad = {bRec | P tr bRec} := by
          ext bRec
          simp only [Set.mem_preimage, Bad, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hk, hP⟩
            have h1 : (tr ++ [bRec]).take k = tr := by rw [← heq_len]; simp
            have h2 : (tr ++ [bRec])[k]'hk = bRec := by
              rw [List.getElem_append_right (by omega)]; simp [heq_len]
            rwa [h1, h2] at hP
          · intro hP
            have hk : k < (tr ++ [bRec]).length := by simp [heq_len]
            refine ⟨hk, ?_⟩
            have h1 : (tr ++ [bRec]).take k = tr := by rw [← heq_len]; simp
            have h2 : (tr ++ [bRec])[k]'hk = bRec := by
              rw [List.getElem_append_right (by omega)]; simp [heq_len]
            rwa [h1, h2]
        rw [hpre]
        haveI := isProbabilityMeasure_batchRecMeasure M
          (softmaxPolicy_valid hA (currentLogits rule M.start ε tr)) B
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hrun
    · rw [Set.indicator_of_notMem hact, mul_zero]
      have htr_not : tr ∉ Bad := by rintro ⟨hk, _⟩; omega
      cases hdec : rule.decide S A H M.start ε (stripReturns tr) with
      | stop =>
        rw [Measure.dirac_apply' _ hBad_ms, Set.indicator_of_notMem htr_not]
      | run b η B =>
        have hm1 : Measurable (fun bRec : BatchRec S A H => tr ++ [bRec]) :=
          measurable_list_append_singleton.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hm1 hBad_ms]
        have hempty : (fun bRec => tr ++ [bRec]) ⁻¹' Bad = ∅ := by
          ext bRec
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Bad, Set.mem_setOf_eq]
          rintro ⟨hk, hP⟩
          have h1 : (tr ++ [bRec]).take k = tr := by rw [← heq_len]; simp
          have h2 : (tr ++ [bRec])[k]'hk = bRec := by
            rw [List.getElem_append_right (by omega)]; simp [heq_len]
          rw [h1, h2] at hP
          exact hnot_act heq_len hact bRec hP
        rw [hempty, measure_empty]

-- Helper: real probability of finite union <= sum of real probabilities
lemma measureReal_iUnion_fintype_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : ι → Set Ω) :
    μ.real (⋃ i : ι, s i) ≤ ∑ i : ι, μ.real (s i) := by
  have h1 := measure_iUnion_fintype_le μ s
  have hfin : ∑ i : ι, μ (s i) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top μ (s i))
  calc
    (μ (⋃ i : ι, s i)).toReal ≤ (∑ i : ι, μ (s i)).toReal := ENNReal.toReal_mono hfin h1
    _ = ∑ i : ι, (μ (s i)).toReal := ENNReal.toReal_sum (fun i _ => measure_ne_top μ (s i))

-- 13.3 Definition of the Six Good Events and Proof of Lemma 5
def Bad_P_triple {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (s : Fin S) (a : Fin A) (s' : Fin S) : Set (FullTranscript S A H) :=
  {tr | let ch := accumHistory (isExpBatch p M.start) p.m s a s' (stripReturns tr)
        ch.1 = p.m ∧ p.eps_P / (S : ℝ) < |(ch.2 : ℝ) / (p.m : ℝ) - M.trans s a s'|}

def E_P {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    Set (FullTranscript S A H) :=
  (⋃ (q : Fin S × Fin A × Fin S), Bad_P_triple p M q.1 q.2.1 q.2.2)ᶜ

def Bad_occ_k {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (k : Fin p.K_max) : Set (FullTranscript S A H) :=
  {tr | ∃ (hk : k.1 < tr.length),
    let prev := tr.take k.1
    let bRec := tr[k.1]'hk
    match (evalState p M.start (stripReturns prev)).phase with
    | .steerOcc _ _ hIdx _ =>
        ∃ s : Fin S,
          p.delta_reach / 4 <
            |empOcc hIdx (stripBatch bRec) s -
              stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε prev)) hIdx s|
    | _ => False}

def E_occ {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    Set (FullTranscript S A H) :=
  (⋃ k : Fin p.K_max, Bad_occ_k p M k)ᶜ

def steerBatchGradEntry {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (θ : Logits S A H) (btilde : BonusTable S A H) (bRec : BatchRec S A H)
    (h : Fin H) (s : Fin S) (a : Fin A) : ℝ :=
  (∑ i : Fin bRec.1, (bRec.2.2 i / (p.C_scale : ℝ) + pathBonus btilde (bRec.2.1 i)) *
    epLogGrad θ (bRec.2.1 i) h s a) / (bRec.1 : ℝ)

def Bad_upd_k {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (k : Fin p.K_max) : Set (FullTranscript S A H) :=
  {tr | ∃ (hk : k.1 < tr.length),
    let prev := tr.take k.1
    let bRec := tr[k.1]'hk
    let st := evalState p M.start (stripReturns prev)
    match st.phase with
    | .steerStep _ target hIdx activeCur _ =>
        have hA1 : 1 ≤ A := by have := p.hA; omega
        let btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
          (fun s a => targetLogits target hIdx s a) st.shadow
        let θ := currentLogits reinforceBonusRule M.start ε prev
        ∃ (h : Fin H) (s : Fin S) (a : Fin A),
          p.eps_conc / Real.sqrt (A : ℝ) <
            |steerBatchGradEntry p θ btilde bRec h s a -
              ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
                epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))|
    | _ => False}

def E_upd {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    Set (FullTranscript S A H) :=
  (⋃ k : Fin p.K_max, Bad_upd_k p M k)ᶜ

def Bad_exp_rk {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (r : Fin p.R_max) (k : Fin p.K_max) : Set (FullTranscript S A H) :=
  {tr | ∃ (hk : k.1 < tr.length),
    let prev := tr.take k.1
    let bRec := tr[k.1]'hk
    let st := evalState p M.start (stripReturns prev)
    st.phase = .exploreRollout r.1 ∧
    p.delta_esc / 2 ≤
      escProb M (isKnown p.m st.transBuf)
        (softmaxPolicy (currentLogits reinforceBonusRule M.start ε prev)) ∧
    ∀ i : Fin bRec.1, ∀ h : Fin H,
      isKnown p.m st.transBuf ((bRec.2.1 i).states h.castSucc) ((bRec.2.1 i).actions h) = true}

def E_exp {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    Set (FullTranscript S A H) :=
  (⋃ (r : Fin p.R_max), ⋃ (k : Fin p.K_max), Bad_exp_rk p M r k)ᶜ

def Bad_probe_ik {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (idx : Fin (H * S)) (k : Fin p.K_max) : Set (FullTranscript S A H) :=
  {tr | ∃ (hk : k.1 < tr.length),
    let prev := tr.take k.1
    let bRec := tr[k.1]'hk
    let st := evalState p M.start (stripReturns prev)
    match st.phase with
    | .backIndProbe idx' h s _ =>
        idx' = idx.1 ∧
        let θ := currentLogits reinforceBonusRule M.start ε prev
        ∃ a : Fin A,
          p.eps_g <
            |(∑ i : Fin bRec.1, bRec.2.2 i * epLogGrad θ (bRec.2.1 i) h s a) / (bRec.1 : ℝ) -
              ∫ ep, ep.2 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))|
    | _ => False}

def E_probe {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    Set (FullTranscript S A H) :=
  (⋃ (idx : Fin (H * S)), ⋃ (k : Fin p.K_max), Bad_probe_ik p M idx k)ᶜ

def Bad_meas_ijk {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (idx : Fin (H * S)) (second : Bool) (k : Fin p.K_max) : Set (FullTranscript S A H) :=
  {tr | ∃ (hk : k.1 < tr.length),
    let prev := tr.take k.1
    let bRec := tr[k.1]'hk
    let st := evalState p M.start (stripReturns prev)
    let π := softmaxPolicy (currentLogits reinforceBonusRule M.start ε prev)
    match second, st.phase with
    | false, .backIndMeas0 idx' h s =>
        idx' = idx.1 ∧
        (p.tau < |empOcc h (stripBatch bRec) s - stateOcc M π h s| ∨
         ∃ a : Fin A, p.tau < |empJoint h (stripBatch bRec) s a - stateOcc M π h s * π h s a|)
    | true, .backIndMeas1 idx' h s _ =>
        idx' = idx.1 ∧
        (p.tau < |empOcc h (stripBatch bRec) s - stateOcc M π h s| ∨
         ∃ a : Fin A, p.tau < |empJoint h (stripBatch bRec) s a - stateOcc M π h s * π h s a|)
    | _, _ => False}

def E_meas {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    Set (FullTranscript S A H) :=
  (⋃ (q : Fin (H * S) × Bool), ⋃ (k : Fin p.K_max), Bad_meas_ijk p M q.1 q.2 k)ᶜ

def E_good {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    Set (FullTranscript S A H) :=
  E_P p M ∩ E_occ p M ∩ E_upd p M ∩ E_exp p M ∩ E_probe p M ∩ E_meas p M ∩
    {tr | ValidTranscript reinforceBonusRule M.start ε tr ∧ allReturnsValid tr ∧
      tr.length ≤ p.K_max ∧ (evalState p M.start (stripReturns tr)).phase = .done}

-- Tail bound 1: Pr(E_P^c) <= 1/30
lemma prob_compl_E_P_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    (runMeasure reinforceBonusRule M ε p.K_max).real (E_P p M)ᶜ ≤ 1 / 30 := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  haveI := isProbabilityMeasure_runMeasure hA1 reinforceBonusRule M ε p.K_max
  unfold E_P
  rw [compl_compl]
  calc
    (runMeasure reinforceBonusRule M ε p.K_max).real
        (⋃ q : Fin S × Fin A × Fin S, Bad_P_triple p M q.1 q.2.1 q.2.2)
        ≤ ∑ q : Fin S × Fin A × Fin S,
            (runMeasure reinforceBonusRule M ε p.K_max).real (Bad_P_triple p M q.1 q.2.1 q.2.2) :=
      measureReal_iUnion_fintype_le _ _
    _ ≤ ∑ _q : Fin S × Fin A × Fin S, 2 * Real.exp (-2 * (p.m : ℝ) * (p.eps_P / (S : ℝ)) ^ 2) :=
      Finset.sum_le_sum (fun q _ =>
        runMeasure_trans_dev_le hA1 reinforceBonusRule M ε (isExpBatch p M.start) p.m_pos
          q.1 q.2.1 q.2.2 (div_nonneg (le_of_lt p.eps_P_pos) (le_of_lt p.S_pos)) p.K_max)
    _ = 2 * (S : ℝ) ^ 2 * (A : ℝ) * Real.exp (-2 * (p.m : ℝ) * (p.eps_P / (S : ℝ)) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    _ ≤ 1 / 30 := p.tail_E_P

-- Reusable continuity & measurability helpers for Lemma 5
lemma continuous_softmax_coord {A : ℕ} (hA : 1 ≤ A) (a : Fin A) :
    Continuous (fun z : Fin A → ℝ => softmax z a) := by
  unfold softmax
  refine Continuous.div (Real.continuous_exp.comp (continuous_apply a))
    (continuous_finset_sum _ (fun a' _ => Real.continuous_exp.comp (continuous_apply a')))
    (fun z => ne_of_gt (Finset.sum_pos (fun a' _ => Real.exp_pos _)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)))

lemma continuous_trajProb {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) (τ : Traj S A H) :
    Continuous (fun θ : Logits S A H => trajProb M (softmaxPolicy θ) τ) := by
  unfold trajProb
  refine continuous_const.mul (continuous_finset_prod _ (fun h _ => ?_))
  refine Continuous.mul ?_ continuous_const
  unfold softmaxPolicy
  exact (continuous_softmax_coord hA (τ.actions h)).comp
    ((continuous_apply (τ.states h.castSucc)).comp (continuous_apply h))

lemma continuous_stateOcc {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H) (h : Fin H) (s : Fin S) :
    Continuous (fun θ : Logits S A H => stateOcc M (softmaxPolicy θ) h s) := by
  unfold stateOcc
  refine continuous_finset_sum _ (fun τ _ => ?_)
  split_ifs
  · exact continuous_trajProb hA M τ
  · exact continuous_const

lemma continuous_epLogGrad {S A H : ℕ} (hA : 1 ≤ A) (τ : Traj S A H)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    Continuous (fun θ : Logits S A H => epLogGrad θ τ h s a) := by
  unfold epLogGrad
  refine continuous_const.mul (continuous_const.sub ?_)
  exact (continuous_softmax_coord hA a).comp ((continuous_apply s).comp (continuous_apply h))

lemma continuous_integral_steer_grad {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (c : ℝ) (btilde : BonusTable S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    Continuous (fun θ : Logits S A H =>
      ∫ ep, (ep.2 * c + pathBonus btilde ep.1) * epLogGrad θ ep.1 h s a
        ∂(episodeMeasure M (softmaxPolicy θ))) := by
  have hrew : (fun θ : Logits S A H =>
      ∫ ep, (ep.2 * c + pathBonus btilde ep.1) * epLogGrad θ ep.1 h s a
        ∂(episodeMeasure M (softmaxPolicy θ))) =
      fun θ => ∑ τ : Traj S A H, trajProb M (softmaxPolicy θ) τ *
        (((∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h')) * c + pathBonus btilde τ) *
          epLogGrad θ τ h s a) := by
    funext θ
    have hint : ∀ τ : Traj S A H,
        Integrable (fun y : ℝ => (y * c + pathBonus btilde τ) * epLogGrad θ τ h s a) (epReturnLaw M τ) := by
      intro τ
      have hid : Integrable (fun y : ℝ => y) (epReturnLaw M τ) := by
        refine Integrable.of_bound measurable_id.aestronglyMeasurable (H : ℝ) ?_
        filter_upwards [ae_epReturnLaw_mem_Icc M τ] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
      exact ((hid.mul_const c).add (integrable_const _)).mul_const _
    rw [integral_episodeMeasure M (softmaxPolicy_valid hA θ) hint]
    apply Finset.sum_congr rfl
    intro τ _
    congr 1
    dsimp only
    rw [integral_mul_const]
    congr 1
    have hid : Integrable (fun y : ℝ => y) (epReturnLaw M τ) := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable (H : ℝ) ?_
      filter_upwards [ae_epReturnLaw_mem_Icc M τ] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
    rw [integral_add (hid.mul_const c) (integrable_const _), integral_mul_const,
      integral_epReturnLaw_id M τ, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hrew]
  refine continuous_finset_sum _ (fun τ _ =>
    (continuous_trajProb hA M τ).mul (continuous_const.mul (continuous_epLogGrad hA τ h s a)))

lemma measurable_batchRec_weighted_epLogGrad {S A H : ℕ} (hA : 1 ≤ A) (rule : PathOnlyRule)
    (start : Fin S) (ε c : ℝ) (btilde : BonusTable S A H) (h : Fin H) (s : Fin S) (a : Fin A) :
    Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
      (∑ i : Fin q.2.1, (q.2.2.2 i * c + pathBonus btilde (q.2.2.1 i)) *
        epLogGrad (currentLogits rule start ε q.1) (q.2.2.1 i) h s a) / (q.2.1 : ℝ)) := by
  have hcur : Measurable (fun r : (Σ B : ℕ, ((Fin B → Traj S A H) × (Fin B → ℝ)) × FullTranscript S A H) =>
      (∑ i : Fin r.1, (r.2.1.2 i * c + pathBonus btilde (r.2.1.1 i)) *
        epLogGrad (currentLogits rule start ε r.2.2) (r.2.1.1 i) h s a) / (r.1 : ℝ)) := by
    rw [measurable_sigma_iff]
    intro B
    have hsum : Measurable (fun x : ((Fin B → Traj S A H) × (Fin B → ℝ)) × FullTranscript S A H =>
        ∑ i : Fin B, (x.1.2 i * c + pathBonus btilde (x.1.1 i)) *
          epLogGrad (currentLogits rule start ε x.2) (x.1.1 i) h s a) := by
      refine Finset.measurable_sum (Finset.univ : Finset (Fin B)) (fun i _ => ?_)
      have hmy0 : Measurable (fun x : ((Fin B → Traj S A H) × (Fin B → ℝ)) × FullTranscript S A H =>
          x.1.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
      have hmy1 : Measurable (fun x : ((Fin B → Traj S A H) × (Fin B → ℝ)) × FullTranscript S A H =>
          x.1.2 i * c) :=
        hmy0.mul_const c
      have hmy2 : Measurable (fun x : ((Fin B → Traj S A H) × (Fin B → ℝ)) × FullTranscript S A H =>
          pathBonus btilde (x.1.1 i)) :=
        (Measurable.of_discrete (f := pathBonus btilde)).comp
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
      have hmg : Measurable (fun x : ((Fin B → Traj S A H) × (Fin B → ℝ)) × FullTranscript S A H =>
          epLogGrad (currentLogits rule start ε x.2) (x.1.1 i) h s a) :=
        measurable_of_discrete_index
          (idx := fun x : ((Fin B → Traj S A H) × (Fin B → ℝ)) × FullTranscript S A H => x.1.1 i)
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
          (g := fun τ x => epLogGrad (currentLogits rule start ε x.2) τ h s a)
          (fun τ => (continuous_epLogGrad hA τ h s a).measurable.comp
            ((measurable_currentLogits rule start ε).comp measurable_snd))
      exact (hmy1.add hmy2).mul hmg
    exact hsum.div_const (B : ℝ)
  exact (hcur.comp measurable_sigma_prod).comp measurable_swap

lemma epLogGrad_mem_Icc {S A H : ℕ} (hA : 1 ≤ A) (θ : Logits S A H) (τ : Traj S A H)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    epLogGrad θ τ h s a ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 := softmax_nonneg (θ h s) a
  have h1 : softmax (θ h s) a ≤ 1 := by
    rw [← softmax_sum_one hA (θ h s)]
    exact Finset.single_le_sum (fun a' _ => softmax_nonneg (θ h s) a') (Finset.mem_univ a)
  unfold epLogGrad
  split_ifs <;> constructor <;> linarith

lemma measurableSet_of_discrete_index {α ι : Type*} [MeasurableSpace α]
    [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {idx : α → ι} (hidx : Measurable idx) {P : ι → α → Prop}
    (hP : ∀ i, MeasurableSet {a | P i a}) :
    MeasurableSet {a | P (idx a) a} := by
  have heq : {a | P (idx a) a} = ⋃ i : ι, (idx ⁻¹' {i}) ∩ {a | P i a} := by
    ext a; simp
  rw [heq]
  exact MeasurableSet.iUnion (fun i => (hidx (.of_discrete)).inter (hP i))

lemma measurable_prefix_set {S A H : ℕ} (k : ℕ) (P : FullTranscript S A H → Prop)
    (hP_ms : MeasurableSet {tr : FullTranscript S A H | P tr}) :
    MeasurableSet {tr : FullTranscript S A H | k ≤ tr.length ∧ P (tr.take k)} := by
  have heq : {tr : FullTranscript S A H | k ≤ tr.length ∧ P (tr.take k)} =
      {tr | k ≤ tr.length} ∩ ((fun tr => tr.take k) ⁻¹' {tr | P tr}) := rfl
  rw [heq]
  exact (measurable_list_length (.of_discrete)).inter ((measurable_list_take k) hP_ms)

lemma prefix_set_pref {S A H : ℕ} (k : ℕ) (P : FullTranscript S A H → Prop)
    (tr : FullTranscript S A H) :
    (k ≤ tr.length ∧ P (tr.take k)) ↔
      (k ≤ (tr.take k).length ∧ P ((tr.take k).take k)) := by
  rw [List.length_take, List.take_take, Nat.min_self]
  constructor
  · rintro ⟨hk, hP⟩; exact ⟨by omega, hP⟩
  · rintro ⟨hk, hP⟩; exact ⟨by omega, hP⟩

-- Tail bound 2: Pr(E_occ^c) <= 1/60
lemma prob_compl_E_occ_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    (runMeasure reinforceBonusRule M ε p.K_max).real (E_occ p M)ᶜ ≤ 1 / 60 := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  haveI := isProbabilityMeasure_runMeasure hA1 reinforceBonusRule M ε p.K_max
  let μ := runMeasure reinforceBonusRule M ε p.K_max
  unfold E_occ
  rw [compl_compl]
  have hk_bd : ∀ k : Fin p.K_max,
      μ.real (Bad_occ_k p M k) ≤ 2 * (S : ℝ) * Real.exp (-2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2) := by
    intro k
    let P : FullTranscript S A H → BatchRec S A H → Prop := fun prev bRec =>
      match (evalState p M.start (stripReturns prev)).phase with
      | .steerOcc _ _ hIdx _ =>
          ∃ s : Fin S,
            p.delta_reach / 4 <
              |empOcc hIdx (stripBatch bRec) s -
                stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε prev)) hIdx s|
      | _ => False
    let ActBase : FullTranscript S A H → Prop := fun prev =>
      match (evalState p M.start (stripReturns prev)).phase with
      | .steerOcc _ _ _ _ => True
      | _ => False
    let Active : Set (FullTranscript S A H) := {tr | k.1 ≤ tr.length ∧ ActBase (tr.take k.1)}
    have hAct_ms : MeasurableSet Active := by
      have hAB : MeasurableSet {prev : FullTranscript S A H | ActBase prev} :=
        measurable_stripReturns (t := {ph : PathHistory S A H |
          match (evalState p M.start ph).phase with | .steerOcc _ _ _ _ => True | _ => False}) (.of_discrete)
      exact measurable_prefix_set k.1 ActBase hAB
    have hP_ms : MeasurableSet {q : FullTranscript S A H × BatchRec S A H | P q.1 q.2} := by
      refine measurableSet_of_discrete_index (idx := fun q : FullTranscript S A H × BatchRec S A H => stripReturns q.1)
        (P := fun ph q =>
          match (evalState p M.start ph).phase with
          | .steerOcc _ _ hIdx _ =>
              ∃ s : Fin S,
                p.delta_reach / 4 <
                  |empOcc hIdx (stripBatch q.2) s -
                    stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) hIdx s|
          | _ => False)
        (measurable_stripReturns.comp measurable_fst) (fun ph => ?_)
      dsimp only
      cases (evalState p M.start ph).phase with
      | steerOcc _ _ hIdx _ =>
        rw [show {q : FullTranscript S A H × BatchRec S A H | ∃ s : Fin S,
              p.delta_reach / 4 <
                |empOcc hIdx (stripBatch q.2) s -
                  stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) hIdx s|} =
            ⋃ s : Fin S, {q | p.delta_reach / 4 <
              |empOcc hIdx (stripBatch q.2) s -
                stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) hIdx s|} by
          ext q; simp]
        refine MeasurableSet.iUnion (fun s => ?_)
        have hm1 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
            empOcc hIdx (stripBatch q.2) s) :=
          (Measurable.of_discrete (f := fun paths => empOcc hIdx paths s)).comp
            (measurable_stripBatch.comp measurable_snd)
        have hm2 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
            stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) hIdx s) :=
          (continuous_stateOcc hA1 M hIdx s).measurable.comp
            ((measurable_currentLogits reinforceBonusRule M.start ε).comp measurable_fst)
        exact (continuous_abs.measurable.comp (hm1.sub hm2)) measurableSet_Ioi
      | _ => exact MeasurableSet.empty
    have hδ_nn : 0 ≤ 2 * (S : ℝ) * Real.exp (-2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2) := by
      have := p.S_pos; positivity
    have hstep := runMeasure_step_bound_valid hA1 reinforceBonusRule M ε k.2
      (measurable_prefix_batch_set k.1 P hP_ms) (prefix_batch_set_pref k.1 P)
      hAct_ms (prefix_set_pref k.1 ActBase) hδ_nn
      (fun tr _ hlen => stepKernel_prefix_batch_bound hA1 reinforceBonusRule M ε k.1 P hP_ms Active
        tr hlen
        (fun heq_len hnot bRec hP => by
          apply hnot
          refine ⟨le_of_eq heq_len.symm, ?_⟩
          rw [← heq_len, List.take_length]
          cases hph : (evalState p M.start (stripReturns tr)).phase <;> simp [P, ActBase, hph] at hP ⊢)
        (fun _ hact => by
          have htake : tr.take k.1 = tr := List.take_of_length_le hlen
          have hact2 := hact.2
          have hact' : ActBase tr := by rwa [htake] at hact2
          rw [reinforceBonusRule_decide_eq p M.start (stripReturns tr)]
          unfold decideState
          cases hph : (evalState p M.start (stripReturns tr)).phase with
          | steerOcc caller target hIdx activePrev =>
            dsimp only
            let θ := currentLogits reinforceBonusRule M.start ε tr
            let π := softmaxPolicy θ
            haveI := isProbabilityMeasure_batchRecMeasure M (softmaxPolicy_valid hA1 θ) p.B_occ
            have hunion : {bRec : BatchRec S A H | P tr bRec} =
                ⋃ s : Fin S, {bRec : BatchRec S A H |
                  p.delta_reach / 4 <
                    |(∑ i : Fin bRec.1, (if (bRec.2.1 i).states hIdx.castSucc = s then (1 : ℝ) else 0)) /
                        (bRec.1 : ℝ) -
                      ∫ ep, (if ep.1.states hIdx.castSucc = s then (1 : ℝ) else 0)
                        ∂(episodeMeasure M π)|} := by
              ext bRec
              simp only [Set.mem_setOf_eq, Set.mem_iUnion, P, hph]
              apply exists_congr; intro s
              rw [integral_episodeMeasure_ind_state M (softmaxPolicy_valid hA1 θ) hIdx s]
              have hemp : empOcc hIdx (stripBatch bRec) s =
                  (∑ i : Fin bRec.1, if (bRec.2.1 i).states hIdx.castSucc = s then (1 : ℝ) else 0) /
                    (bRec.1 : ℝ) := empOcc_ofFn hIdx bRec.2.1 s
              rw [hemp]
            rw [hunion]
            calc
              (batchRecMeasure M π p.B_occ).real (⋃ s : Fin S, _)
                  ≤ ∑ s : Fin S, (batchRecMeasure M π p.B_occ).real _ :=
                measureReal_iUnion_fintype_le _ _
              _ ≤ ∑ _s : Fin S, 2 * Real.exp (-2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2 / (1 - 0) ^ 2) :=
                Finset.sum_le_sum (fun s _ =>
                  batchRecMeasure_avg_dev_le M (softmaxPolicy_valid hA1 θ) p.B_occ_pos
                    (f := fun ep : Traj S A H × ℝ => if ep.1.states hIdx.castSucc = s then (1 : ℝ) else 0)
                    ((Measurable.of_discrete (f := fun τ : Traj S A H =>
                      if τ.states hIdx.castSucc = s then (1 : ℝ) else 0)).comp measurable_fst)
                    (by norm_num : (0 : ℝ) < 1)
                    (fun τ _ _ => by dsimp only; split_ifs <;> simp)
                    (by have := p.delta_reach_pos; positivity))
              _ = 2 * (S : ℝ) * Real.exp (-2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2) := by
                simp only [sub_zero, one_pow, div_one, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
                ring
          | _ => simp [ActBase, hph] at hact'))
    have hact_le_one : μ.real Active ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one (μ := μ) (s := Active))
    exact le_trans hstep (by nlinarith)
  calc
    μ.real (⋃ k : Fin p.K_max, Bad_occ_k p M k)
        ≤ ∑ k : Fin p.K_max, μ.real (Bad_occ_k p M k) := measureReal_iUnion_fintype_le μ _
    _ ≤ ∑ _k : Fin p.K_max, 2 * (S : ℝ) * Real.exp (-2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2) :=
      Finset.sum_le_sum (fun k _ => hk_bd k)
    _ = 2 * (S : ℝ) * (p.K_max : ℝ) * Real.exp (-2 * (p.B_occ : ℝ) * (p.delta_reach / 4) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 / 60 := p.tail_E_occ

-- Tail bound 3: Pr(E_upd^c) <= 1/60
lemma prob_compl_E_upd_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    (runMeasure reinforceBonusRule M ε p.K_max).real (E_upd p M)ᶜ ≤ 1 / 60 := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  haveI := isProbabilityMeasure_runMeasure hA1 reinforceBonusRule M ε p.K_max
  let μ := runMeasure reinforceBonusRule M ε p.K_max
  unfold E_upd
  rw [compl_compl]
  have hk_bd : ∀ k : Fin p.K_max,
      μ.real (Bad_upd_k p M k) ≤
        2 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
          Real.exp (-2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / 4 ^ 2) := by
    intro k
    let P : FullTranscript S A H → BatchRec S A H → Prop := fun prev bRec =>
      let st := evalState p M.start (stripReturns prev)
      match st.phase with
      | .steerStep _ target hIdx activeCur _ =>
          let btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
            (fun s a => targetLogits target hIdx s a) st.shadow
          let θ := currentLogits reinforceBonusRule M.start ε prev
          ∃ (h : Fin H) (s : Fin S) (a : Fin A),
            p.eps_conc / Real.sqrt (A : ℝ) <
              |steerBatchGradEntry p θ btilde bRec h s a -
                ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
                  epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))|
      | _ => False
    let ActBase : FullTranscript S A H → Prop := fun prev =>
      match (evalState p M.start (stripReturns prev)).phase with
      | .steerStep _ _ _ _ _ => True
      | _ => False
    let Active : Set (FullTranscript S A H) := {tr | ActBase (tr.take k.1)}
    have hAct_ms : MeasurableSet Active :=
      (measurable_stripReturns.comp (measurable_list_take k.1))
        (t := {ph : PathHistory S A H |
          match (evalState p M.start ph).phase with | .steerStep _ _ _ _ _ => True | _ => False})
        (.of_discrete)
    have hAct_pref : ∀ tr, tr ∈ Active ↔ tr.take k.1 ∈ Active := by
      intro tr; simp [Active, List.take_take]
    have hP_ms : MeasurableSet {q : FullTranscript S A H × BatchRec S A H | P q.1 q.2} := by
      refine measurableSet_of_discrete_index (idx := fun q : FullTranscript S A H × BatchRec S A H => stripReturns q.1)
        (P := fun ph q =>
          let st := evalState p M.start ph
          match st.phase with
          | .steerStep _ target hIdx activeCur _ =>
              let btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
                (fun s a => targetLogits target hIdx s a) st.shadow
              let θ := currentLogits reinforceBonusRule M.start ε q.1
              ∃ (h : Fin H) (s : Fin S) (a : Fin A),
                p.eps_conc / Real.sqrt (A : ℝ) <
                  |steerBatchGradEntry p θ btilde q.2 h s a -
                    ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
                      epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))|
          | _ => False)
        (measurable_stripReturns.comp measurable_fst) (fun ph => ?_)
      dsimp only
      cases hph : (evalState p M.start ph).phase with
      | steerStep _ target hIdx activeCur _ =>
        let btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
          (fun s a => targetLogits target hIdx s a) (evalState p M.start ph).shadow
        change MeasurableSet {q : FullTranscript S A H × BatchRec S A H |
          ∃ (h : Fin H) (s : Fin S) (a : Fin A),
            p.eps_conc / Real.sqrt (A : ℝ) <
              |steerBatchGradEntry p (currentLogits reinforceBonusRule M.start ε q.1) btilde q.2 h s a -
                ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
                  epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) ep.1 h s a
                    ∂(episodeMeasure M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)))|}
        rw [show {q : FullTranscript S A H × BatchRec S A H |
            ∃ (h : Fin H) (s : Fin S) (a : Fin A),
              p.eps_conc / Real.sqrt (A : ℝ) <
                |steerBatchGradEntry p (currentLogits reinforceBonusRule M.start ε q.1) btilde q.2 h s a -
                  ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
                    epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) ep.1 h s a
                      ∂(episodeMeasure M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)))|} =
            ⋃ h : Fin H, ⋃ s : Fin S, ⋃ a : Fin A,
              {q | p.eps_conc / Real.sqrt (A : ℝ) <
                |steerBatchGradEntry p (currentLogits reinforceBonusRule M.start ε q.1) btilde q.2 h s a -
                  ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
                    epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) ep.1 h s a
                      ∂(episodeMeasure M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)))|} by
          ext q; simp]
        refine MeasurableSet.iUnion (fun h => MeasurableSet.iUnion (fun s => MeasurableSet.iUnion (fun a => ?_)))
        have hm1 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
            steerBatchGradEntry p (currentLogits reinforceBonusRule M.start ε q.1) btilde q.2 h s a) := by
          have hrew : (fun q : FullTranscript S A H × BatchRec S A H =>
              steerBatchGradEntry p (currentLogits reinforceBonusRule M.start ε q.1) btilde q.2 h s a) =
              fun q => (∑ i : Fin q.2.1, (q.2.2.2 i * (1 / (p.C_scale : ℝ)) + pathBonus btilde (q.2.2.1 i)) *
                epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) (q.2.2.1 i) h s a) / (q.2.1 : ℝ) := by
            funext q; unfold steerBatchGradEntry; congr 1; apply Finset.sum_congr rfl; intro i _; ring
          rw [hrew]
          exact measurable_batchRec_weighted_epLogGrad hA1 reinforceBonusRule M.start ε
            (1 / (p.C_scale : ℝ)) btilde h s a
        have hm2 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
            ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
              epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) ep.1 h s a
                ∂(episodeMeasure M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)))) := by
          have heq_div : ∀ (θ : Logits S A H),
              (∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) * epLogGrad θ ep.1 h s a
                ∂(episodeMeasure M (softmaxPolicy θ))) =
              (∫ ep, (ep.2 * (1 / (p.C_scale : ℝ)) + pathBonus btilde ep.1) * epLogGrad θ ep.1 h s a
                ∂(episodeMeasure M (softmaxPolicy θ))) := fun θ => by
            congr 1; funext ep; ring
          simp_rw [heq_div]
          exact (continuous_integral_steer_grad hA1 M (1 / (p.C_scale : ℝ)) btilde h s a).measurable.comp
            ((measurable_currentLogits reinforceBonusRule M.start ε).comp measurable_fst)
        exact (continuous_abs.measurable.comp (hm1.sub hm2)) measurableSet_Ioi
      | _ => exact MeasurableSet.empty
    have hδ_nn : 0 ≤ 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
        Real.exp (-2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / 4 ^ 2) := by
      have := p.H_pos; have := p.S_pos; have := p.A_pos; positivity
    have hstep := runMeasure_step_bound_valid hA1 reinforceBonusRule M ε k.2
      (measurable_prefix_batch_set k.1 P hP_ms) (prefix_batch_set_pref k.1 P)
      hAct_ms hAct_pref hδ_nn
      (fun tr _ hlen => stepKernel_prefix_batch_bound hA1 reinforceBonusRule M ε k.1 P hP_ms Active
        tr hlen
        (fun _ hnot bRec hP => by
          apply hnot
          have htake : tr.take k.1 = tr := List.take_of_length_le hlen
          change ActBase (tr.take k.1)
          rw [htake]
          dsimp only [P, ActBase] at hP ⊢
          generalize (evalState p M.start (stripReturns tr)).phase = ph at hP ⊢
          cases ph with
          | steerStep _ _ _ _ _ => exact trivial
          | steerOcc _ _ _ _ => exact False.elim hP
          | exploreRollout _ => exact False.elim hP
          | backIndMeas0 _ _ _ => exact False.elim hP
          | backIndProbe _ _ _ _ => exact False.elim hP
          | backIndMeas1 _ _ _ _ => exact False.elim hP
          | done => exact False.elim hP)
        (fun _ hact => by
          have htake : tr.take k.1 = tr := List.take_of_length_le hlen
          have hact' : ActBase tr := by simpa [Active, htake] using hact
          rw [reinforceBonusRule_decide_eq p M.start (stripReturns tr)]
          unfold decideState
          cases hph : (evalState p M.start (stripReturns tr)).phase with
          | steerStep caller target hIdx activeCur stepIdx =>
            dsimp only
            let st := evalState p M.start (stripReturns tr)
            let btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
              (fun s a => targetLogits target hIdx s a) st.shadow
            let θ := currentLogits reinforceBonusRule M.start ε tr
            let π := softmaxPolicy θ
            haveI := isProbabilityMeasure_batchRecMeasure M (softmaxPolicy_valid hA1 θ) p.B_steer
            let badSet : Fin H × Fin S × Fin A → Set (BatchRec S A H) := fun q =>
              {bRec : BatchRec S A H |
                p.eps_conc / Real.sqrt (A : ℝ) <
                  |(∑ i : Fin bRec.1,
                      (bRec.2.2 i / (p.C_scale : ℝ) + pathBonus btilde (bRec.2.1 i)) *
                        epLogGrad θ (bRec.2.1 i) q.1 q.2.1 q.2.2) / (bRec.1 : ℝ) -
                    ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
                      epLogGrad θ ep.1 q.1 q.2.1 q.2.2 ∂(episodeMeasure M π)|}
            have hunion : {bRec : BatchRec S A H | P tr bRec} = ⋃ q : Fin H × Fin S × Fin A, badSet q := by
              ext bRec
              change P tr bRec ↔ _
              dsimp only [P, badSet]
              rw [hph]
              simp only [Set.mem_iUnion, Set.mem_setOf_eq, steerBatchGradEntry, Prod.exists]
              exact Iff.rfl
            rw [hunion]
            have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
            have hHC : (H : ℝ) / (p.C_scale : ℝ) ≤ 1 / 2 := p.H_div_C_scale_le_half
            have hbt := surgicalLaserBonus_mem_Icc hA1 hIdx (activeCur hIdx)
              (fun s a => targetLogits target hIdx s a) st.shadow
            calc
              (batchRecMeasure M π p.B_steer).real (⋃ q : Fin H × Fin S × Fin A, badSet q)
                  ≤ ∑ q : Fin H × Fin S × Fin A, (batchRecMeasure M π p.B_steer).real (badSet q) :=
                measureReal_iUnion_fintype_le _ badSet
              _ ≤ ∑ _q : Fin H × Fin S × Fin A,
                    2 * Real.exp (-2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / (2 - (-2)) ^ 2) :=
                Finset.sum_le_sum (fun q _ =>
                  batchRecMeasure_avg_dev_le M (softmaxPolicy_valid hA1 θ) p.B_steer_pos
                    (f := fun ep : Traj S A H × ℝ =>
                      (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) * epLogGrad θ ep.1 q.1 q.2.1 q.2.2)
                    (((measurable_snd.div_const (p.C_scale : ℝ)).add
                      ((Measurable.of_discrete (f := pathBonus btilde)).comp measurable_fst)).mul
                      ((Measurable.of_discrete (f := fun τ => epLogGrad θ τ q.1 q.2.1 q.2.2)).comp measurable_fst))
                    (by norm_num : (-2 : ℝ) < 2)
                    (fun τ y hy => by
                      dsimp only
                      have hyC0 : 0 ≤ y / (p.C_scale : ℝ) := div_nonneg hy.1 (le_of_lt hCpos)
                      have hyC1 : y / (p.C_scale : ℝ) ≤ 1 / 2 :=
                        le_trans (div_le_div_of_nonneg_right hy.2 (le_of_lt hCpos)) hHC
                      have hpb0 : 0 ≤ pathBonus btilde τ := by
                        rw [hbt.2 τ]; exact (hbt.1 _ _ _).1
                      have hpb1 : pathBonus btilde τ ≤ 1 := by
                        rw [hbt.2 τ]; exact (hbt.1 _ _ _).2
                      have hg := epLogGrad_mem_Icc hA1 θ τ q.1 q.2.1 q.2.2
                      have hsum_nn : 0 ≤ y / (p.C_scale : ℝ) + pathBonus btilde τ := by linarith
                      have hsum_le : y / (p.C_scale : ℝ) + pathBonus btilde τ ≤ 2 := by linarith
                      constructor <;> nlinarith [hg.1, hg.2])
                    (by have := p.eps_conc_pos; positivity))
              _ = 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
                    Real.exp (-2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / 4 ^ 2) := by
                have h4 : (2 : ℝ) - (-2) = 4 := by norm_num
                rw [h4]
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                  nsmul_eq_mul]
                push_cast; ring
          | _ =>
            dsimp only [ActBase] at hact'
            rw [hph] at hact'
            exact hact'.elim))
    have hact_le_one : μ.real Active ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one (μ := μ) (s := Active))
    exact le_trans hstep (by nlinarith)
  calc
    μ.real (⋃ k : Fin p.K_max, Bad_upd_k p M k)
        ≤ ∑ k : Fin p.K_max, μ.real (Bad_upd_k p M k) := measureReal_iUnion_fintype_le μ _
    _ ≤ ∑ _k : Fin p.K_max, 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
          Real.exp (-2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / 4 ^ 2) :=
      Finset.sum_le_sum (fun k _ => hk_bd k)
    _ = 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) * (p.K_max : ℝ) *
          Real.exp (-2 * (p.B_steer : ℝ) * (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 / 4 ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 / 60 := p.tail_E_upd

-- Tail bound 4: Pr(E_exp^c) <= 1/30
lemma prob_compl_E_exp_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    (runMeasure reinforceBonusRule M ε p.K_max).real (E_exp p M)ᶜ ≤ 1 / 30 := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  haveI := isProbabilityMeasure_runMeasure hA1 reinforceBonusRule M ε p.K_max
  let μ := runMeasure reinforceBonusRule M ε p.K_max
  unfold E_exp
  rw [compl_compl]
  have hr_bd : ∀ r : Fin p.R_max,
      μ.real (⋃ k : Fin p.K_max, Bad_exp_rk p M r k) ≤ Real.exp (-(p.delta_esc / 2) * (p.N_exp : ℝ)) := by
    intro r
    let P : FullTranscript S A H → BatchRec S A H → Prop := fun prev bRec =>
      let st := evalState p M.start (stripReturns prev)
      st.phase = .exploreRollout r.1 ∧
      p.delta_esc / 2 ≤
        escProb M (isKnown p.m st.transBuf)
          (softmaxPolicy (currentLogits reinforceBonusRule M.start ε prev)) ∧
      ∀ i : Fin bRec.1, ∀ h : Fin H,
        isKnown p.m st.transBuf ((bRec.2.1 i).states h.castSucc) ((bRec.2.1 i).actions h) = true
    let ActBase : FullTranscript S A H → Prop := fun prev =>
      let st := evalState p M.start (stripReturns prev)
      st.phase = .exploreRollout r.1 ∧
      p.delta_esc / 2 ≤
        escProb M (isKnown p.m st.transBuf)
          (softmaxPolicy (currentLogits reinforceBonusRule M.start ε prev))
    let Active : Fin p.K_max → Set (FullTranscript S A H) :=
      fun k => {tr | k.1 ≤ tr.length ∧ ActBase (tr.take k.1)}
    have hActBase_ms : MeasurableSet {prev : FullTranscript S A H | ActBase prev} := by
      refine measurableSet_of_discrete_index (idx := stripReturns)
        (P := fun ph prev =>
          let st := evalState p M.start ph
          st.phase = .exploreRollout r.1 ∧
          p.delta_esc / 2 ≤
            escProb M (isKnown p.m st.transBuf)
              (softmaxPolicy (currentLogits reinforceBonusRule M.start ε prev)))
        measurable_stripReturns (fun ph => ?_)
      dsimp only
      by_cases hph : (evalState p M.start ph).phase = .exploreRollout r.1
      · simp only [hph, true_and]
        have hcont : Continuous (fun θ : Logits S A H =>
            escProb M (isKnown p.m (evalState p M.start ph).transBuf) (softmaxPolicy θ)) := by
          unfold escProb
          refine continuous_finset_sum _ (fun τ _ => ?_)
          split_ifs
          · exact continuous_trajProb hA1 M τ
          · exact continuous_const
        exact (hcont.measurable.comp (measurable_currentLogits reinforceBonusRule M.start ε))
          measurableSet_Ici
      · simp only [hph, false_and]; exact MeasurableSet.empty
    have hP_ms : MeasurableSet {q : FullTranscript S A H × BatchRec S A H | P q.1 q.2} := by
      have heq : {q : FullTranscript S A H × BatchRec S A H | P q.1 q.2} =
          (Prod.fst ⁻¹' {prev | ActBase prev}) ∩
          ((fun q : FullTranscript S A H × BatchRec S A H => (stripReturns q.1, stripBatch q.2)) ⁻¹'
            {pair : PathHistory S A H × List (Traj S A H) | ∀ τ ∈ pair.2, ∀ h : Fin H,
              isKnown p.m (evalState p M.start pair.1).transBuf (τ.states h.castSucc) (τ.actions h) = true}) := by
        ext q
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, P, ActBase, stripBatch]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, h2⟩, fun τ hτ h => ?_⟩
          rcases List.mem_ofFn.mp hτ with ⟨i, rfl⟩
          exact h3 i h
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h2, fun i h => h3 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) h⟩
      rw [heq]
      exact (measurable_fst hActBase_ms).inter
        (((measurable_stripReturns.comp measurable_fst).prodMk (measurable_stripBatch.comp measurable_snd))
          (.of_discrete))
    have hdisj : Pairwise (fun k₁ k₂ : Fin p.K_max => Disjoint (Active k₁) (Active k₂)) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro tr h1 h2
      have hne_val : k₁.1 ≠ k₂.1 := fun hc => hne (Fin.ext hc)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hsr1 : stripReturns (tr.take k₁.1) = (stripReturns tr).take k₁.1 := by
          simp [stripReturns, List.map_take]
        have hsr2 : stripReturns (tr.take k₂.1) = (stripReturns tr).take k₂.1 := by
          simp [stripReturns, List.map_take]
        have hph1 : (evalState p M.start ((stripReturns tr).take k₁.1)).phase = .exploreRollout r.1 := by
          rw [← hsr1]; exact h1.2.1
        have hph2 : (evalState p M.start ((stripReturns tr).take k₂.1)).phase = .exploreRollout r.1 := by
          rw [← hsr2]; exact h2.2.1
        have hstrict := evalState_remBatches_strict_anti p M.start (stripReturns tr) hlt
          (by simpa [stripReturns] using h2.1) (by rw [hph1]; intro hc; cases hc)
        rw [hph1, hph2] at hstrict
        exact lt_irrefl _ hstrict
      · have hsr1 : stripReturns (tr.take k₁.1) = (stripReturns tr).take k₁.1 := by
          simp [stripReturns, List.map_take]
        have hsr2 : stripReturns (tr.take k₂.1) = (stripReturns tr).take k₂.1 := by
          simp [stripReturns, List.map_take]
        have hph1 : (evalState p M.start ((stripReturns tr).take k₁.1)).phase = .exploreRollout r.1 := by
          rw [← hsr1]; exact h1.2.1
        have hph2 : (evalState p M.start ((stripReturns tr).take k₂.1)).phase = .exploreRollout r.1 := by
          rw [← hsr2]; exact h2.2.1
        have hstrict := evalState_remBatches_strict_anti p M.start (stripReturns tr) hgt
          (by simpa [stripReturns] using h1.1) (by rw [hph2]; intro hc; cases hc)
        rw [hph1, hph2] at hstrict
        exact lt_irrefl _ hstrict
    exact runMeasure_disjoint_union_bound_valid hA1 reinforceBonusRule M ε p.K_max
      (fun k => Bad_exp_rk p M r k) Active
      (fun k => measurable_prefix_batch_set k.1 P hP_ms)
      (fun k => prefix_batch_set_pref k.1 P)
      (fun k => measurable_prefix_set k.1 ActBase hActBase_ms)
      (fun k => prefix_set_pref k.1 ActBase)
      hdisj (le_of_lt (Real.exp_pos _))
      (fun k tr _ hlen => stepKernel_prefix_batch_bound hA1 reinforceBonusRule M ε k.1 P hP_ms
        (Active k) tr hlen
        (fun heq_len hnot bRec hP => by
          apply hnot
          refine ⟨le_of_eq heq_len.symm, ?_⟩
          rw [← heq_len, List.take_length]
          exact ⟨hP.1, hP.2.1⟩)
        (fun _ hact => by
          have htake : tr.take k.1 = tr := List.take_of_length_le hlen
          have hact2 := hact.2
          have hact' : ActBase tr := by rwa [htake] at hact2
          rw [reinforceBonusRule_decide_eq p M.start (stripReturns tr)]
          unfold decideState
          rw [hact'.1]
          dsimp only
          let θ := currentLogits reinforceBonusRule M.start ε tr
          let π := softmaxPolicy θ
          let known := isKnown p.m (evalState p M.start (stripReturns tr)).transBuf
          have hset : {bRec : BatchRec S A H | P tr bRec} =
              {bRec : BatchRec S A H | ∀ i : Fin bRec.1,
                ¬ (∃ h : Fin H, known ((bRec.2.1 i).states h.castSucc) ((bRec.2.1 i).actions h) = false)} := by
            ext bRec
            simp only [Set.mem_setOf_eq, P, hact'.1, hact'.2, true_and, not_exists, Bool.not_eq_false]
            rfl
          rw [hset]
          exact batchRecMeasure_miss_event_le M (softmaxPolicy_valid hA1 θ) p.N_exp
            (fun τ => ∃ h : Fin H, known (τ.states h.castSucc) (τ.actions h) = false) hact'.2))
  calc
    μ.real (⋃ r : Fin p.R_max, ⋃ k : Fin p.K_max, Bad_exp_rk p M r k)
        ≤ ∑ r : Fin p.R_max, μ.real (⋃ k : Fin p.K_max, Bad_exp_rk p M r k) :=
      measureReal_iUnion_fintype_le μ _
    _ ≤ ∑ _r : Fin p.R_max, Real.exp (-(p.delta_esc / 2) * (p.N_exp : ℝ)) :=
      Finset.sum_le_sum (fun r _ => hr_bd r)
    _ = (p.R_max : ℝ) * Real.exp (-(p.delta_esc / 2) * (p.N_exp : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 1 / 30 := p.tail_E_exp

-- Tail bound 5: Pr(E_probe^c) <= 1/30
lemma prob_compl_E_probe_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    (runMeasure reinforceBonusRule M ε p.K_max).real (E_probe p M)ᶜ ≤ 1 / 30 := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  haveI := isProbabilityMeasure_runMeasure hA1 reinforceBonusRule M ε p.K_max
  let μ := runMeasure reinforceBonusRule M ε p.K_max
  unfold E_probe
  rw [compl_compl]
  have hi_bd : ∀ idx : Fin (H * S),
      μ.real (⋃ k : Fin p.K_max, Bad_probe_ik p M idx k) ≤
        2 * (A : ℝ) * Real.exp (-2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2) := by
    intro idx
    let P : FullTranscript S A H → BatchRec S A H → Prop := fun prev bRec =>
      match (evalState p M.start (stripReturns prev)).phase with
      | .backIndProbe idx' h s _ =>
          idx' = idx.1 ∧
          let θ := currentLogits reinforceBonusRule M.start ε prev
          ∃ a : Fin A,
            p.eps_g <
              |(∑ i : Fin bRec.1, bRec.2.2 i * epLogGrad θ (bRec.2.1 i) h s a) / (bRec.1 : ℝ) -
                ∫ ep, ep.2 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))|
      | _ => False
    let ActBase : FullTranscript S A H → Prop := fun prev =>
      match (evalState p M.start (stripReturns prev)).phase with
      | .backIndProbe idx' _ _ _ => idx' = idx.1
      | _ => False
    let Active : Fin p.K_max → Set (FullTranscript S A H) :=
      fun k => {tr | k.1 ≤ tr.length ∧ ActBase (tr.take k.1)}
    have hActBase_ms : MeasurableSet {prev : FullTranscript S A H | ActBase prev} :=
      measurable_stripReturns (t := {ph : PathHistory S A H |
        match (evalState p M.start ph).phase with | .backIndProbe idx' _ _ _ => idx' = idx.1 | _ => False})
        (.of_discrete)
    have hP_ms : MeasurableSet {q : FullTranscript S A H × BatchRec S A H | P q.1 q.2} := by
      refine measurableSet_of_discrete_index (idx := fun q : FullTranscript S A H × BatchRec S A H => stripReturns q.1)
        (P := fun ph q =>
          match (evalState p M.start ph).phase with
          | .backIndProbe idx' h s _ =>
              idx' = idx.1 ∧
              let θ := currentLogits reinforceBonusRule M.start ε q.1
              ∃ a : Fin A,
                p.eps_g <
                  |(∑ i : Fin q.2.1, q.2.2.2 i * epLogGrad θ (q.2.2.1 i) h s a) / (q.2.1 : ℝ) -
                    ∫ ep, ep.2 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))|
          | _ => False)
        (measurable_stripReturns.comp measurable_fst) (fun ph => ?_)
      dsimp only
      cases hph : (evalState p M.start ph).phase with
      | backIndProbe idx' h s _ =>
        by_cases hidx_eq : idx' = idx.1
        · simp only [hidx_eq, true_and]
          rw [show {q : FullTranscript S A H × BatchRec S A H | ∃ a : Fin A,
                p.eps_g <
                  |(∑ i : Fin q.2.1, q.2.2.2 i * epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) (q.2.2.1 i) h s a) / (q.2.1 : ℝ) -
                    ∫ ep, ep.2 * epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) ep.1 h s a
                      ∂(episodeMeasure M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)))|} =
              ⋃ a : Fin A, {q | p.eps_g <
                |(∑ i : Fin q.2.1, q.2.2.2 i * epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) (q.2.2.1 i) h s a) / (q.2.1 : ℝ) -
                  ∫ ep, ep.2 * epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) ep.1 h s a
                    ∂(episodeMeasure M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)))|} by
            ext q; simp]
          refine MeasurableSet.iUnion (fun a => ?_)
          have hm1 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
              (∑ i : Fin q.2.1, q.2.2.2 i * epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) (q.2.2.1 i) h s a) / (q.2.1 : ℝ)) := by
            have hrew : (fun q : FullTranscript S A H × BatchRec S A H =>
                (∑ i : Fin q.2.1, q.2.2.2 i * epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) (q.2.2.1 i) h s a) / (q.2.1 : ℝ)) =
                fun q => (∑ i : Fin q.2.1, (q.2.2.2 i * 1 + pathBonus (fun _ _ _ => 0) (q.2.2.1 i)) *
                  epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) (q.2.2.1 i) h s a) / (q.2.1 : ℝ) := by
              funext q; congr 1; apply Finset.sum_congr rfl; intro i _; simp [pathBonus]
            rw [hrew]
            exact measurable_batchRec_weighted_epLogGrad hA1 reinforceBonusRule M.start ε
              1 (fun _ _ _ => 0) h s a
          have hm2 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
              ∫ ep, ep.2 * epLogGrad (currentLogits reinforceBonusRule M.start ε q.1) ep.1 h s a
                ∂(episodeMeasure M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)))) := by
            have hrew : ∀ θ : Logits S A H,
                (∫ ep, ep.2 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))) =
                (∫ ep, (ep.2 * 1 + pathBonus (fun _ _ _ => 0) ep.1) * epLogGrad θ ep.1 h s a
                  ∂(episodeMeasure M (softmaxPolicy θ))) := fun θ => by
              congr 1; funext ep; simp [pathBonus]
            simp_rw [hrew]
            exact (continuous_integral_steer_grad hA1 M 1 (fun _ _ _ => 0) h s a).measurable.comp
              ((measurable_currentLogits reinforceBonusRule M.start ε).comp measurable_fst)
          exact (continuous_abs.measurable.comp (hm1.sub hm2)) measurableSet_Ioi
        · simp only [hidx_eq, false_and]; exact MeasurableSet.empty
      | _ => exact MeasurableSet.empty
    have hdisj : Pairwise (fun k₁ k₂ : Fin p.K_max => Disjoint (Active k₁) (Active k₂)) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro tr h1 h2
      have hne_val : k₁.1 ≠ k₂.1 := fun hc => hne (Fin.ext hc)
      have hrem_eq : ∀ (k : Fin p.K_max), tr ∈ Active k →
          remBatches p (evalState p M.start ((stripReturns tr).take k.1)).phase =
            2 + (H * S - 1 - idx.1) * (H * (p.M_steer + 1) + 3) + H * (p.M_steer + 1) ∧
          (evalState p M.start ((stripReturns tr).take k.1)).phase ≠ .done := by
        intro k hk
        have hsr : stripReturns (tr.take k.1) = (stripReturns tr).take k.1 := by simp [stripReturns, List.map_take]
        have ha := hk.2; dsimp only [ActBase] at ha; rw [hsr] at ha
        cases hph : (evalState p M.start ((stripReturns tr).take k.1)).phase with
        | backIndProbe idx' h s p0 =>
          rw [hph] at ha; subst ha
          exact ⟨rfl, by intro hc; cases hc⟩
        | _ => rw [hph] at ha; exact ha.elim
      rcases hrem_eq k₁ h1 with ⟨hr1, hne1⟩
      rcases hrem_eq k₂ h2 with ⟨hr2, hne2⟩
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hstrict := evalState_remBatches_strict_anti p M.start (stripReturns tr) hlt
          (by simpa [stripReturns] using h2.1) hne1
        omega
      · have hstrict := evalState_remBatches_strict_anti p M.start (stripReturns tr) hgt
          (by simpa [stripReturns] using h1.1) hne2
        omega
    have hδ_nn : 0 ≤ 2 * (A : ℝ) * Real.exp (-2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2) := by
      have := p.A_pos; positivity
    exact runMeasure_disjoint_union_bound_valid hA1 reinforceBonusRule M ε p.K_max
      (fun k => Bad_probe_ik p M idx k) Active
      (fun k => measurable_prefix_batch_set k.1 P hP_ms)
      (fun k => prefix_batch_set_pref k.1 P)
      (fun k => measurable_prefix_set k.1 ActBase hActBase_ms)
      (fun k => prefix_set_pref k.1 ActBase)
      hdisj hδ_nn
      (fun k tr _ hlen => stepKernel_prefix_batch_bound hA1 reinforceBonusRule M ε k.1 P hP_ms
        (Active k) tr hlen
        (fun heq_len hnot bRec hP => by
          apply hnot
          refine ⟨le_of_eq heq_len.symm, ?_⟩
          rw [← heq_len, List.take_length]
          dsimp only [P, ActBase] at hP ⊢
          generalize (evalState p M.start (stripReturns tr)).phase = ph at hP ⊢
          cases ph with
          | backIndProbe _ _ _ _ => exact hP.1
          | steerOcc _ _ _ _ => exact False.elim hP
          | steerStep _ _ _ _ _ => exact False.elim hP
          | exploreRollout _ => exact False.elim hP
          | backIndMeas0 _ _ _ => exact False.elim hP
          | backIndMeas1 _ _ _ _ => exact False.elim hP
          | done => exact False.elim hP)
        (fun _ hact => by
          have htake : tr.take k.1 = tr := List.take_of_length_le hlen
          have hact2 := hact.2
          have hact' : ActBase tr := by rwa [htake] at hact2
          rw [reinforceBonusRule_decide_eq p M.start (stripReturns tr)]
          unfold decideState
          cases hph : (evalState p M.start (stripReturns tr)).phase with
          | backIndProbe idx' h s p0 =>
            dsimp only [ActBase] at hact'
            rw [hph] at hact'
            dsimp only
            let θ := currentLogits reinforceBonusRule M.start ε tr
            let π := softmaxPolicy θ
            haveI := isProbabilityMeasure_batchRecMeasure M (softmaxPolicy_valid hA1 θ) p.B_probe
            let badSet : Fin A → Set (BatchRec S A H) := fun a =>
              {bRec : BatchRec S A H |
                p.eps_g <
                  |(∑ i : Fin bRec.1, bRec.2.2 i * epLogGrad θ (bRec.2.1 i) h s a) / (bRec.1 : ℝ) -
                    ∫ ep, ep.2 * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π)|}
            have hunion : {bRec : BatchRec S A H | P tr bRec} = ⋃ a : Fin A, badSet a := by
              ext bRec
              change P tr bRec ↔ _
              dsimp only [P, badSet]
              rw [hph]
              simp only [hact', true_and, Set.mem_iUnion, Set.mem_setOf_eq]
              exact Iff.rfl
            rw [hunion]
            have hHpos := p.H_pos
            calc
              (batchRecMeasure M π p.B_probe).real (⋃ a : Fin A, badSet a)
                  ≤ ∑ a : Fin A, (batchRecMeasure M π p.B_probe).real (badSet a) :=
                measureReal_iUnion_fintype_le _ badSet
              _ ≤ ∑ _a : Fin A,
                    2 * Real.exp (-2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / ((H : ℝ) - (-(H : ℝ))) ^ 2) :=
                Finset.sum_le_sum (fun a _ =>
                  batchRecMeasure_avg_dev_le M (softmaxPolicy_valid hA1 θ) p.B_probe_pos
                    (f := fun ep : Traj S A H × ℝ => ep.2 * epLogGrad θ ep.1 h s a)
                    (measurable_snd.mul ((Measurable.of_discrete (f := fun τ => epLogGrad θ τ h s a)).comp measurable_fst))
                    (by linarith : -(H : ℝ) < (H : ℝ))
                    (fun τ y hy => by
                      dsimp only
                      have hg := epLogGrad_mem_Icc hA1 θ τ h s a
                      constructor <;> nlinarith [hy.1, hy.2, hg.1, hg.2])
                    (le_of_lt p.eps_g_pos))
              _ = 2 * (A : ℝ) * Real.exp (-2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2) := by
                have h2H : (H : ℝ) - (-(H : ℝ)) = 2 * (H : ℝ) := by ring
                rw [h2H]
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
          | _ =>
            dsimp only [ActBase] at hact'
            rw [hph] at hact'
            exact hact'.elim))
  calc
    μ.real (⋃ idx : Fin (H * S), ⋃ k : Fin p.K_max, Bad_probe_ik p M idx k)
        ≤ ∑ idx : Fin (H * S), μ.real (⋃ k : Fin p.K_max, Bad_probe_ik p M idx k) :=
      measureReal_iUnion_fintype_le μ _
    _ ≤ ∑ _idx : Fin (H * S),
          2 * (A : ℝ) * Real.exp (-2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2) :=
      Finset.sum_le_sum (fun idx _ => hi_bd idx)
    _ = 2 * (H : ℝ) * (S : ℝ) * (A : ℝ) *
          Real.exp (-2 * (p.B_probe : ℝ) * p.eps_g ^ 2 / (2 * (H : ℝ)) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    _ ≤ 1 / 30 := p.tail_E_probe

-- Tail bound 6: Pr(E_meas^c) <= 1/30
lemma prob_compl_E_meas_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H) :
    (runMeasure reinforceBonusRule M ε p.K_max).real (E_meas p M)ᶜ ≤ 1 / 30 := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  haveI := isProbabilityMeasure_runMeasure hA1 reinforceBonusRule M ε p.K_max
  let μ := runMeasure reinforceBonusRule M ε p.K_max
  unfold E_meas
  rw [compl_compl]
  have hq_bd : ∀ q : Fin (H * S) × Bool,
      μ.real (⋃ k : Fin p.K_max, Bad_meas_ijk p M q.1 q.2 k) ≤
        2 * ((A : ℝ) + 1) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) := by
    intro ⟨idx, second⟩
    let P : FullTranscript S A H → BatchRec S A H → Prop := fun prev bRec =>
      let st := evalState p M.start (stripReturns prev)
      let π := softmaxPolicy (currentLogits reinforceBonusRule M.start ε prev)
      match second, st.phase with
      | false, .backIndMeas0 idx' h s =>
          idx' = idx.1 ∧
          (p.tau < |empOcc h (stripBatch bRec) s - stateOcc M π h s| ∨
           ∃ a : Fin A, p.tau < |empJoint h (stripBatch bRec) s a - stateOcc M π h s * π h s a|)
      | true, .backIndMeas1 idx' h s _ =>
          idx' = idx.1 ∧
          (p.tau < |empOcc h (stripBatch bRec) s - stateOcc M π h s| ∨
           ∃ a : Fin A, p.tau < |empJoint h (stripBatch bRec) s a - stateOcc M π h s * π h s a|)
      | _, _ => False
    let ActBase : FullTranscript S A H → Prop := fun prev =>
      match second, (evalState p M.start (stripReturns prev)).phase with
      | false, .backIndMeas0 idx' _ _ => idx' = idx.1
      | true, .backIndMeas1 idx' _ _ _ => idx' = idx.1
      | _, _ => False
    let Active : Fin p.K_max → Set (FullTranscript S A H) :=
      fun k => {tr | k.1 ≤ tr.length ∧ ActBase (tr.take k.1)}
    have hActBase_ms : MeasurableSet {prev : FullTranscript S A H | ActBase prev} :=
      measurable_stripReturns (t := {ph : PathHistory S A H |
        match second, (evalState p M.start ph).phase with
        | false, .backIndMeas0 idx' _ _ => idx' = idx.1
        | true, .backIndMeas1 idx' _ _ _ => idx' = idx.1
        | _, _ => False}) (.of_discrete)
    have hP_ms : MeasurableSet {q : FullTranscript S A H × BatchRec S A H | P q.1 q.2} := by
      refine measurableSet_of_discrete_index (idx := fun q : FullTranscript S A H × BatchRec S A H => stripReturns q.1)
        (P := fun ph q =>
          let π := softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)
          match second, (evalState p M.start ph).phase with
          | false, .backIndMeas0 idx' h s =>
              idx' = idx.1 ∧
              (p.tau < |empOcc h (stripBatch q.2) s - stateOcc M π h s| ∨
               ∃ a : Fin A, p.tau < |empJoint h (stripBatch q.2) s a - stateOcc M π h s * π h s a|)
          | true, .backIndMeas1 idx' h s _ =>
              idx' = idx.1 ∧
              (p.tau < |empOcc h (stripBatch q.2) s - stateOcc M π h s| ∨
               ∃ a : Fin A, p.tau < |empJoint h (stripBatch q.2) s a - stateOcc M π h s * π h s a|)
          | _, _ => False)
        (measurable_stripReturns.comp measurable_fst) (fun ph => ?_)
      dsimp only
      have hms_pair : ∀ (h : Fin H) (s : Fin S),
          MeasurableSet {q : FullTranscript S A H × BatchRec S A H |
            let π := softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)
            p.tau < |empOcc h (stripBatch q.2) s - stateOcc M π h s| ∨
            ∃ a : Fin A, p.tau < |empJoint h (stripBatch q.2) s a - stateOcc M π h s * π h s a|} := by
        intro h s
        have hms1 : MeasurableSet {q : FullTranscript S A H × BatchRec S A H |
            p.tau < |empOcc h (stripBatch q.2) s -
              stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) h s|} := by
          have hm1 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
              empOcc h (stripBatch q.2) s) :=
            (Measurable.of_discrete (f := fun paths => empOcc h paths s)).comp
              (measurable_stripBatch.comp measurable_snd)
          have hm2 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
              stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) h s) :=
            (continuous_stateOcc hA1 M h s).measurable.comp
              ((measurable_currentLogits reinforceBonusRule M.start ε).comp measurable_fst)
          exact (continuous_abs.measurable.comp (hm1.sub hm2)) measurableSet_Ioi
        have hms2 : MeasurableSet {q : FullTranscript S A H × BatchRec S A H |
            ∃ a : Fin A, p.tau < |empJoint h (stripBatch q.2) s a -
              stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) h s *
                softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1) h s a|} := by
          rw [show {q : FullTranscript S A H × BatchRec S A H | ∃ a : Fin A, _} =
              ⋃ a : Fin A, {q | p.tau < |empJoint h (stripBatch q.2) s a -
                stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) h s *
                  softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1) h s a|} by
            ext q; simp]
          refine MeasurableSet.iUnion (fun a => ?_)
          have hm1 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
              empJoint h (stripBatch q.2) s a) :=
            (Measurable.of_discrete (f := fun paths => empJoint h paths s a)).comp
              (measurable_stripBatch.comp measurable_snd)
          have hcont_prod : Continuous (fun θ : Logits S A H =>
              stateOcc M (softmaxPolicy θ) h s * softmaxPolicy θ h s a) :=
            (continuous_stateOcc hA1 M h s).mul
              ((continuous_softmax_coord hA1 a).comp
                ((continuous_apply s).comp (continuous_apply h)))
          have hm2 : Measurable (fun q : FullTranscript S A H × BatchRec S A H =>
              stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1)) h s *
                softmaxPolicy (currentLogits reinforceBonusRule M.start ε q.1) h s a) :=
            hcont_prod.measurable.comp
              ((measurable_currentLogits reinforceBonusRule M.start ε).comp measurable_fst)
          exact (continuous_abs.measurable.comp (hm1.sub hm2)) measurableSet_Ioi
        exact hms1.union hms2
      cases second with
      | false =>
        cases hph : (evalState p M.start ph).phase with
        | backIndMeas0 idx' h s =>
          by_cases he : idx' = idx.1
          · simpa [he] using hms_pair h s
          · simp [he]
        | _ => exact MeasurableSet.empty
      | true =>
        cases hph : (evalState p M.start ph).phase with
        | backIndMeas1 idx' h s _ =>
          by_cases he : idx' = idx.1
          · simpa [he] using hms_pair h s
          · simp [he]
        | _ => exact MeasurableSet.empty
    have hdisj : Pairwise (fun k₁ k₂ : Fin p.K_max => Disjoint (Active k₁) (Active k₂)) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro tr h1 h2
      have hne_val : k₁.1 ≠ k₂.1 := fun hc => hne (Fin.ext hc)
      have hrem_eq : ∀ (k : Fin p.K_max), tr ∈ Active k →
          remBatches p (evalState p M.start ((stripReturns tr).take k.1)).phase =
            (if second then 1 else 3) + (H * S - 1 - idx.1) * (H * (p.M_steer + 1) + 3) +
              H * (p.M_steer + 1) ∧
          (evalState p M.start ((stripReturns tr).take k.1)).phase ≠ .done := by
        intro k hk
        have hsr : stripReturns (tr.take k.1) = (stripReturns tr).take k.1 := by simp [stripReturns, List.map_take]
        have ha := hk.2; dsimp only [ActBase] at ha; rw [hsr] at ha
        cases second with
        | false =>
          cases hph : (evalState p M.start ((stripReturns tr).take k.1)).phase with
          | backIndMeas0 idx' _ _ =>
            rw [hph] at ha; dsimp only at ha; subst ha; exact ⟨rfl, by intro hc; cases hc⟩
          | _ => rw [hph] at ha; exact ha.elim
        | true =>
          cases hph : (evalState p M.start ((stripReturns tr).take k.1)).phase with
          | backIndMeas1 idx' _ _ _ =>
            rw [hph] at ha; dsimp only at ha; subst ha; exact ⟨rfl, by intro hc; cases hc⟩
          | _ => rw [hph] at ha; exact ha.elim
      rcases hrem_eq k₁ h1 with ⟨hr1, hne1⟩
      rcases hrem_eq k₂ h2 with ⟨hr2, hne2⟩
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hstrict := evalState_remBatches_strict_anti p M.start (stripReturns tr) hlt
          (by simpa [stripReturns] using h2.1) hne1
        omega
      · have hstrict := evalState_remBatches_strict_anti p M.start (stripReturns tr) hgt
          (by simpa [stripReturns] using h1.1) hne2
        omega
    have hδ_nn : 0 ≤ 2 * ((A : ℝ) + 1) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) := by
      have := p.A_pos; positivity
    have hbatch_bd : ∀ (θ : Logits S A H) (h : Fin H) (s : Fin S),
        (batchRecMeasure M (softmaxPolicy θ) p.B_meas).real
          {bRec : BatchRec S A H |
            p.tau < |empOcc h (stripBatch bRec) s - stateOcc M (softmaxPolicy θ) h s| ∨
            ∃ a : Fin A, p.tau < |empJoint h (stripBatch bRec) s a -
              stateOcc M (softmaxPolicy θ) h s * softmaxPolicy θ h s a|} ≤
          2 * ((A : ℝ) + 1) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) := by
      intro θ h s
      let π := softmaxPolicy θ
      haveI := isProbabilityMeasure_batchRecMeasure M (softmaxPolicy_valid hA1 θ) p.B_meas
      have hsplit : {bRec : BatchRec S A H |
          p.tau < |empOcc h (stripBatch bRec) s - stateOcc M π h s| ∨
          ∃ a : Fin A, p.tau < |empJoint h (stripBatch bRec) s a - stateOcc M π h s * π h s a|} =
          {bRec | p.tau < |(∑ i : Fin bRec.1, if (bRec.2.1 i).states h.castSucc = s then (1 : ℝ) else 0) /
              (bRec.1 : ℝ) - ∫ ep, (if ep.1.states h.castSucc = s then (1 : ℝ) else 0) ∂(episodeMeasure M π)|} ∪
          ⋃ a : Fin A, {bRec | p.tau < |(∑ i : Fin bRec.1,
              if (bRec.2.1 i).states h.castSucc = s ∧ (bRec.2.1 i).actions h = a then (1 : ℝ) else 0) /
              (bRec.1 : ℝ) - ∫ ep, (if ep.1.states h.castSucc = s ∧ ep.1.actions h = a then (1 : ℝ) else 0)
                ∂(episodeMeasure M π)|} := by
        ext bRec
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, stripBatch]
        rw [empOcc_ofFn h bRec.2.1 s, integral_episodeMeasure_ind_state M (softmaxPolicy_valid hA1 θ) h s]
        apply or_congr Iff.rfl
        apply exists_congr; intro a
        rw [empJoint_ofFn h bRec.2.1 s a, integral_episodeMeasure_ind_state_action M (softmaxPolicy_valid hA1 θ) h s a]
      rw [hsplit]
      have h1 : (batchRecMeasure M π p.B_meas).real
          {bRec | p.tau < |(∑ i : Fin bRec.1, if (bRec.2.1 i).states h.castSucc = s then (1 : ℝ) else 0) /
              (bRec.1 : ℝ) - ∫ ep, (if ep.1.states h.castSucc = s then (1 : ℝ) else 0) ∂(episodeMeasure M π)|} ≤
          2 * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) := by
        have hb := batchRecMeasure_avg_dev_le M (softmaxPolicy_valid hA1 θ) p.B_meas_pos
          (f := fun ep : Traj S A H × ℝ => if ep.1.states h.castSucc = s then (1 : ℝ) else 0)
          ((Measurable.of_discrete (f := fun τ : Traj S A H =>
            if τ.states h.castSucc = s then (1 : ℝ) else 0)).comp measurable_fst)
          (by norm_num : (0 : ℝ) < 1)
          (fun _ _ _ => by dsimp only; split_ifs <;> simp)
          (le_of_lt p.tau_pos)
        simpa using hb
      have h2 : (batchRecMeasure M π p.B_meas).real
          (⋃ a : Fin A, {bRec | p.tau < |(∑ i : Fin bRec.1,
              if (bRec.2.1 i).states h.castSucc = s ∧ (bRec.2.1 i).actions h = a then (1 : ℝ) else 0) /
              (bRec.1 : ℝ) - ∫ ep, (if ep.1.states h.castSucc = s ∧ ep.1.actions h = a then (1 : ℝ) else 0)
                ∂(episodeMeasure M π)|}) ≤
          2 * (A : ℝ) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) := by
        calc
          _ ≤ ∑ a : Fin A, (batchRecMeasure M π p.B_meas).real _ := measureReal_iUnion_fintype_le _ _
          _ ≤ ∑ _a : Fin A, 2 * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) :=
            Finset.sum_le_sum (fun a _ => by
              have hb := batchRecMeasure_avg_dev_le M (softmaxPolicy_valid hA1 θ) p.B_meas_pos
                (f := fun ep : Traj S A H × ℝ =>
                  if ep.1.states h.castSucc = s ∧ ep.1.actions h = a then (1 : ℝ) else 0)
                ((Measurable.of_discrete (f := fun τ : Traj S A H =>
                  if τ.states h.castSucc = s ∧ τ.actions h = a then (1 : ℝ) else 0)).comp measurable_fst)
                (by norm_num : (0 : ℝ) < 1)
                (fun _ _ _ => by dsimp only; split_ifs <;> simp)
                (le_of_lt p.tau_pos)
              simpa using hb)
          _ = 2 * (A : ℝ) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hu := measureReal_union_le (μ := batchRecMeasure M π p.B_meas)
        {bRec | p.tau < |(∑ i : Fin bRec.1, if (bRec.2.1 i).states h.castSucc = s then (1 : ℝ) else 0) /
            (bRec.1 : ℝ) - ∫ ep, (if ep.1.states h.castSucc = s then (1 : ℝ) else 0) ∂(episodeMeasure M π)|}
        (⋃ a : Fin A, {bRec | p.tau < |(∑ i : Fin bRec.1,
            if (bRec.2.1 i).states h.castSucc = s ∧ (bRec.2.1 i).actions h = a then (1 : ℝ) else 0) /
            (bRec.1 : ℝ) - ∫ ep, (if ep.1.states h.castSucc = s ∧ ep.1.actions h = a then (1 : ℝ) else 0)
              ∂(episodeMeasure M π)|})
      linarith
    exact runMeasure_disjoint_union_bound_valid hA1 reinforceBonusRule M ε p.K_max
      (fun k => Bad_meas_ijk p M idx second k) Active
      (fun k => measurable_prefix_batch_set k.1 P hP_ms)
      (fun k => prefix_batch_set_pref k.1 P)
      (fun k => measurable_prefix_set k.1 ActBase hActBase_ms)
      (fun k => prefix_set_pref k.1 ActBase)
      hdisj hδ_nn
      (fun k tr _ hlen => stepKernel_prefix_batch_bound hA1 reinforceBonusRule M ε k.1 P hP_ms
        (Active k) tr hlen
        (fun heq_len hnot bRec hP => by
          apply hnot
          refine ⟨le_of_eq heq_len.symm, ?_⟩
          rw [← heq_len, List.take_length]
          cases second <;> cases hph : (evalState p M.start (stripReturns tr)).phase <;>
            simp [P, ActBase, hph] at hP ⊢ <;> exact hP.1)
        (fun _ hact => by
          have htake : tr.take k.1 = tr := List.take_of_length_le hlen
          have hact2 := hact.2
          have hact' : ActBase tr := by rwa [htake] at hact2
          rw [reinforceBonusRule_decide_eq p M.start (stripReturns tr)]
          unfold decideState
          cases second with
          | false =>
            cases hph : (evalState p M.start (stripReturns tr)).phase with
            | backIndMeas0 idx' h s =>
              dsimp only [ActBase] at hact'; rw [hph] at hact'; dsimp only at hact'
              have hset : {bRec : BatchRec S A H | P tr bRec} =
                  {bRec : BatchRec S A H |
                    p.tau < |empOcc h (stripBatch bRec) s - stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε tr)) h s| ∨
                    ∃ a : Fin A, p.tau < |empJoint h (stripBatch bRec) s a -
                      stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε tr)) h s *
                        softmaxPolicy (currentLogits reinforceBonusRule M.start ε tr) h s a|} := by
                ext bRec; simp [P, hph, hact']
              rw [hset]
              exact hbatch_bd _ h s
            | _ => dsimp only [ActBase] at hact'; rw [hph] at hact'; exact hact'.elim
          | true =>
            cases hph : (evalState p M.start (stripReturns tr)).phase with
            | backIndMeas1 idx' h s p0 =>
              dsimp only [ActBase] at hact'; rw [hph] at hact'; dsimp only at hact'
              have hset : {bRec : BatchRec S A H | P tr bRec} =
                  {bRec : BatchRec S A H |
                    p.tau < |empOcc h (stripBatch bRec) s - stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε tr)) h s| ∨
                    ∃ a : Fin A, p.tau < |empJoint h (stripBatch bRec) s a -
                      stateOcc M (softmaxPolicy (currentLogits reinforceBonusRule M.start ε tr)) h s *
                        softmaxPolicy (currentLogits reinforceBonusRule M.start ε tr) h s a|} := by
                ext bRec; simp [P, hph, hact']
              rw [hset]
              exact hbatch_bd _ h s
            | _ => dsimp only [ActBase] at hact'; rw [hph] at hact'; exact hact'.elim))
  calc
    μ.real (⋃ q : Fin (H * S) × Bool, ⋃ k : Fin p.K_max, Bad_meas_ijk p M q.1 q.2 k)
        ≤ ∑ q : Fin (H * S) × Bool, μ.real (⋃ k : Fin p.K_max, Bad_meas_ijk p M q.1 q.2 k) :=
      measureReal_iUnion_fintype_le μ _
    _ ≤ ∑ _q : Fin (H * S) × Bool, 2 * ((A : ℝ) + 1) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) :=
      Finset.sum_le_sum (fun q _ => hq_bd q)
    _ = 4 * (H : ℝ) * (S : ℝ) * ((A : ℝ) + 1) * Real.exp (-2 * (p.B_meas : ℝ) * p.tau ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring
    _ ≤ 1 / 30 := p.tail_E_meas

-- Theorem (Lemma 5): Pr_M(E_good) >= 5/6
theorem runMeasure_E_good_ge_five_sixths {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) :
    (5 : ℝ) / 6 ≤ (runMeasure reinforceBonusRule M ε p.K_max).real (E_good p M) := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  haveI := isProbabilityMeasure_runMeasure hA1 reinforceBonusRule M ε p.K_max
  let μ := runMeasure reinforceBonusRule M ε p.K_max
  let E_det : Set (FullTranscript S A H) :=
    {tr | ValidTranscript reinforceBonusRule M.start ε tr ∧ allReturnsValid tr ∧
      tr.length ≤ p.K_max ∧ (evalState p M.start (stripReturns tr)).phase = .done}
  have hdet_zero : μ.real E_detᶜ = 0 := by
    have hae : ∀ᵐ tr ∂μ, tr ∈ E_det := by
      filter_upwards [ae_runMeasure_validTranscript hA1 reinforceBonusRule M ε p.K_max,
        ae_runMeasure_allReturnsValid hA1 reinforceBonusRule M ε p.K_max] with tr hvt harv
      refine ⟨hvt.1, harv, hvt.2.1, ?_⟩
      rcases hvt.2.2 with hlen | hstop
      · exact evalState_done_at_K_max p M.start (stripReturns tr) (by simp [stripReturns, hlen])
      · rw [reinforceBonusRule_decide_eq p M.start (stripReturns tr)] at hstop
        unfold decideState at hstop
        cases hph : (evalState p M.start (stripReturns tr)).phase <;> rw [hph] at hstop <;>
          first | rfl | cases hstop
    have hz : μ E_detᶜ = 0 := ae_iff.mp hae
    rw [Measure.real, hz, ENNReal.toReal_zero]
  have hcompl : (E_good p M)ᶜ =
      (E_P p M)ᶜ ∪ (E_occ p M)ᶜ ∪ (E_upd p M)ᶜ ∪ (E_exp p M)ᶜ ∪
      (E_probe p M)ᶜ ∪ (E_meas p M)ᶜ ∪ E_detᶜ := by
    unfold E_good
    simp only [Set.compl_inter]
    rfl
  have hbad_le : μ.real (E_good p M)ᶜ ≤ 1 / 6 := by
    rw [hcompl]
    have h1 := measureReal_union_le (μ := μ) ((E_P p M)ᶜ ∪ (E_occ p M)ᶜ ∪ (E_upd p M)ᶜ ∪ (E_exp p M)ᶜ ∪ (E_probe p M)ᶜ ∪ (E_meas p M)ᶜ) E_detᶜ
    have h2 := measureReal_union_le (μ := μ) ((E_P p M)ᶜ ∪ (E_occ p M)ᶜ ∪ (E_upd p M)ᶜ ∪ (E_exp p M)ᶜ ∪ (E_probe p M)ᶜ) (E_meas p M)ᶜ
    have h3 := measureReal_union_le (μ := μ) ((E_P p M)ᶜ ∪ (E_occ p M)ᶜ ∪ (E_upd p M)ᶜ ∪ (E_exp p M)ᶜ) (E_probe p M)ᶜ
    have h4 := measureReal_union_le (μ := μ) ((E_P p M)ᶜ ∪ (E_occ p M)ᶜ ∪ (E_upd p M)ᶜ) (E_exp p M)ᶜ
    have h5 := measureReal_union_le (μ := μ) ((E_P p M)ᶜ ∪ (E_occ p M)ᶜ) (E_upd p M)ᶜ
    have h6 := measureReal_union_le (μ := μ) (E_P p M)ᶜ (E_occ p M)ᶜ
    linarith [prob_compl_E_P_le p M, prob_compl_E_occ_le p M, prob_compl_E_upd_le p M,
      prob_compl_E_exp_le p M, prob_compl_E_probe_le p M, prob_compl_E_meas_le p M, hdet_zero]
  have htot : μ.real (E_good p M) + μ.real (E_good p M)ᶜ ≥ 1 := by
    have hu : (E_good p M) ∪ (E_good p M)ᶜ = Set.univ := Set.union_compl_self _
    have hle := measureReal_union_le (μ := μ) (E_good p M) (E_good p M)ᶜ
    rw [hu, Measure.real, measure_univ, ENNReal.toReal_one] at hle
    exact hle
  linarith

end
end FrontierRL.ReinforceBonus594

namespace FrontierRL.ReinforceBonus594

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

-- Section 14: Deterministic Extraction from E_good and State-Machine Prefix Helpers

def thetaAt {S A H : ℕ} {ε : ℝ} (_p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) (k : ℕ) : Logits S A H :=
  currentLogits reinforceBonusRule M.start ε (tr.take k)

def stateAt {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) (k : ℕ) : AlgoState S A H :=
  evalState p M.start (stripReturns (tr.take k))

def policyAt {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) (k : ℕ) : MarkovPolicy S A H :=
  softmaxPolicy (thetaAt p M tr k)

lemma stripReturns_take {S A H : ℕ} (tr : FullTranscript S A H) (k : ℕ) :
    stripReturns (tr.take k) = (stripReturns tr).take k := by
  simp [stripReturns, List.map_take]

lemma allReturnsValid_take {S A H : ℕ} {tr : FullTranscript S A H}
    (hY : allReturnsValid tr) (k : ℕ) :
    allReturnsValid (tr.take k) :=
  fun bRec hbRec => hY bRec (List.mem_of_mem_take hbRec)

lemma allReturnsValid_getElem {S A H : ℕ} {tr : FullTranscript S A H}
    (hY : allReturnsValid tr) {k : ℕ} (hk : k < tr.length) :
    ∀ i : Fin (tr[k]'hk).1, 0 ≤ (tr[k]'hk).2.2 i ∧ (tr[k]'hk).2.2 i ≤ (H : ℝ) :=
  hY (tr[k]'hk) (List.getElem_mem hk)

lemma ValidTranscript_prefix {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ) :
    ∀ (suf pre : FullTranscript S A H),
      ValidTranscript rule start ε (pre ++ suf) → ValidTranscript rule start ε pre := by
  intro suf
  induction suf using List.reverseRecOn with
  | nil => intro pre h; simpa using h
  | append_singleton suf x ih =>
    intro pre h
    rw [← List.append_assoc, ValidTranscript_append_singleton] at h
    exact ih pre h.1

lemma ValidTranscript_take {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    {tr : FullTranscript S A H} (hV : ValidTranscript rule start ε tr) (k : ℕ) :
    ValidTranscript rule start ε (tr.take k) := by
  have hsplit : tr.take k ++ tr.drop k = tr := List.take_append_drop k tr
  exact ValidTranscript_prefix rule start ε (tr.drop k) (tr.take k) (hsplit.symm ▸ hV)

lemma ValidTranscript_getElem {S A H : ℕ} (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    {tr : FullTranscript S A H} (hV : ValidTranscript rule start ε tr)
    {k : ℕ} (hk : k < tr.length) :
    match rule.decide S A H start ε (stripReturns (tr.take k)) with
    | .stop => False
    | .run _ _ B => (tr[k]'hk).1 = B := by
  have htake : tr.take (k + 1) = tr.take k ++ [tr[k]'hk] := List.take_succ_eq_append_getElem hk
  have hV1 := ValidTranscript_take rule start ε hV (k + 1)
  rw [htake, ValidTranscript_append_singleton] at hV1
  exact hV1.2

lemma stateAt_zero {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) :
    stateAt p M tr 0 = initState p M.start := by
  simp [stateAt, stripReturns, evalState_nil]

lemma thetaAt_zero {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) :
    thetaAt p M tr 0 = fun _ _ _ => 0 := by
  simp [thetaAt, currentLogits_nil]

lemma stateAt_succ {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) {k : ℕ} (hk : k < tr.length) :
    stateAt p M tr (k + 1) = stepState p M.start (stateAt p M tr k) (stripBatch (tr[k]'hk)) := by
  unfold stateAt
  have hstrip : stripReturns (tr.take (k + 1)) = stripReturns (tr.take k) ++ [stripBatch (tr[k]'hk)] := by
    unfold stripReturns
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton]
  rw [hstrip]
  exact evalState_append_singleton p M.start _ _

lemma thetaAt_succ {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) {k : ℕ} (hk : k < tr.length) :
    thetaAt p M tr (k + 1) =
      match decideState p (stateAt p M tr k) with
      | .stop => thetaAt p M tr k
      | .run b η _ => reinforceBatchUpdate (thetaAt p M tr k) b η (tr[k]'hk) := by
  unfold thetaAt
  rw [List.take_succ_eq_append_getElem hk, currentLogits_append_singleton,
    reinforceBonusRule_decide_eq p M.start (stripReturns (tr.take k))]
  rfl

lemma stateAt_length {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) :
    stateAt p M tr tr.length = evalState p M.start (stripReturns tr) := by
  simp [stateAt]

lemma thetaAt_length {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    (tr : FullTranscript S A H) :
    thetaAt p M tr tr.length = currentLogits reinforceBonusRule M.start ε tr := by
  simp [thetaAt]

lemma lt_length_of_phase_ne_done {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k ≤ tr.length) (hne : (stateAt p M tr k).phase ≠ .done) :
    k < tr.length := by
  by_contra hge
  have heq : k = tr.length := by omega
  subst heq
  rw [stateAt_length] at hne
  exact hne htr.2.2.2.2

lemma batch_size_eq_of_decideState {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {b : BonusTable S A H} {η : ℝ} {B : ℕ}
    (hdec : decideState p (stateAt p M tr k) = .run b η B) :
    (tr[k]'hk).1 = B := by
  have hv := ValidTranscript_getElem reinforceBonusRule M.start ε htr.2.1 hk
  rw [reinforceBonusRule_decide_eq p M.start (stripReturns (tr.take k))] at hv
  change match decideState p (stateAt p M tr k) with | .stop => False | .run _ _ B' => (tr[k]'hk).1 = B' at hv
  rw [hdec] at hv
  exact hv

-- GoodTarget invariant: every steering target generated by the algorithm is valid with entries in [gamma, 1]
def GoodTarget {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (target : MarkovPolicy S A H) : Prop :=
  IsValidPolicy target ∧ ∀ h s a, p.gamma ≤ target h s a ∧ target h s a ≤ 1

def PhaseGoodTarget {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) : AlgoPhase S A H → Prop
  | .steerOcc _ target _ _ => GoodTarget p target
  | .steerStep _ target _ _ _ => GoodTarget p target
  | _ => True

lemma goodTarget_smoothDetPolicy {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (d : Fin H → Fin S → Fin A) :
    GoodTarget p (smoothDetPolicy p.gamma d) := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hAγ : (A : ℝ) * p.gamma ≤ 1 := by linarith [p.A_gamma_le]
  exact ⟨smoothDetPolicy_valid (le_of_lt p.gamma_pos) hAγ d,
    smoothDetPolicy_bounds (le_of_lt p.gamma_pos) hAγ hA1 d⟩

lemma goodTarget_probeTargetPolicy {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (cov piHat : Fin H → Fin S → Fin A) (h0 : Fin H) :
    GoodTarget p (probeTargetPolicy p cov piHat h0) :=
  ⟨probeTargetPolicy_valid p cov piHat h0, probeTargetPolicy_bounds p cov piHat h0⟩

lemma enterBackInd_phaseGoodTarget {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) :
    ∀ (rem idx : ℕ) (st : AlgoState S A H),
      PhaseGoodTarget p (enterBackInd p rem idx st).phase := by
  intro rem
  induction rem with
  | zero =>
    intro idx st
    exact goodTarget_smoothDetPolicy p st.piHat
  | succ rem ih =>
    intro idx st
    unfold enterBackInd
    by_cases hlt : idx < H * S
    · simp only [hlt, ↓reduceDIte]
      by_cases hreach : st.reachSet
          ⟨H - 1 - idx / S, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt p.hH zero_lt_one)⟩
          ⟨idx % S, Nat.mod_lt _ (by have := p.hS; omega)⟩ = true
      · simp only [hreach, ↓reduceIte]
        exact goodTarget_probeTargetPolicy p _ _ _
      · simp only [hreach]
        exact ih (idx + 1) _
    · simp only [hlt, ↓reduceDIte]
      exact goodTarget_smoothDetPolicy p st.piHat

lemma enterExplore_phaseGoodTarget {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (round : ℕ) (st : AlgoState S A H) :
    PhaseGoodTarget p (enterExplore p start round st).phase := by
  unfold enterExplore
  by_cases hlt : round < p.R_max
  · simp only [hlt, ↓reduceIte]
    split_ifs
    · exact enterBackInd_phaseGoodTarget p (H * S) 0 _
    · exact goodTarget_smoothDetPolicy p _
  · simp only [hlt, ↓reduceIte]
    exact enterBackInd_phaseGoodTarget p (H * S) 0 _

lemma stepState_phaseGoodTarget {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (st : AlgoState S A H) (hst : PhaseGoodTarget p st.phase) (paths : List (Traj S A H)) :
    PhaseGoodTarget p (stepState p start st paths).phase := by
  unfold stepState
  cases hph : st.phase with
  | done =>
    have hdec : decideState p st = .stop := by unfold decideState; rw [hph]
    rw [hdec, hph]; trivial
  | steerOcc caller target hIdx activePrev =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_occ := by unfold decideState; rw [hph]
    rw [hdec]; rw [hph] at hst; exact hst
  | steerStep caller target hIdx activeCur stepIdx =>
    have hdec : ∃ b η B, decideState p st = .run b η B := by unfold decideState; rw [hph]; exact ⟨_, _, _, rfl⟩
    rcases hdec with ⟨b, η, B, hdec⟩
    rw [hdec]; rw [hph] at hst; dsimp only
    split_ifs
    · exact hst
    · exact hst
    · cases caller <;> trivial
  | exploreRollout r =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.N_exp := by unfold decideState; rw [hph]
    rw [hdec]; exact enterExplore_phaseGoodTarget p start (r + 1) _
  | backIndMeas0 idx h s =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_meas := by unfold decideState; rw [hph]
    rw [hdec]; trivial
  | backIndProbe idx h s p0 =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
      unfold decideState; rw [hph]
    rw [hdec]; trivial
  | backIndMeas1 idx h s p0 =>
    have hdec : decideState p st = .run (fun _ _ _ => 0) 0 p.B_meas := by unfold decideState; rw [hph]
    rw [hdec]; exact enterBackInd_phaseGoodTarget p (H * S - (idx + 1)) (idx + 1) _

lemma evalState_phaseGoodTarget {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S)
    (ph : PathHistory S A H) :
    PhaseGoodTarget p (evalState p start ph).phase := by
  induction ph using List.reverseRecOn with
  | nil => rw [evalState_nil]; exact enterExplore_phaseGoodTarget p start 0 _
  | append_singleton ph paths ih =>
    rw [evalState_append_singleton]
    exact stepState_phaseGoodTarget p start _ ih paths

-- Deterministic extraction of all six concentration bounds from tr in E_good p M

lemma E_good_trans_l1_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (_hk : k ≤ tr.length) (s : Fin S) (a : Fin A)
    (hknown : isKnown p.m (stateAt p M tr k).transBuf s a = true) :
    ∑ s' : Fin S, |empTrans p.m (stateAt p M tr k).transBuf s a s' - M.trans s a s'| ≤ p.eps_P := by
  have hEP : tr ∈ E_P p M := htr.1.1.1.1.1.1
  have hfull : p.m ≤ ((stateAt p M tr k).transBuf s a).length := by
    unfold isKnown at hknown; simpa using hknown
  have hfrozen : (evalState p M.start (stripReturns tr)).transBuf s a =
      (stateAt p M tr k).transBuf s a := by
    unfold stateAt; rw [stripReturns_take]
    exact evalState_transBuf_frozen_of_take p M.start (stripReturns tr) s a
      (by simpa [stateAt, stripReturns_take] using hfull)
  have hle_m : ((evalState p M.start (stripReturns tr)).transBuf s a).length ≤ p.m :=
    evalState_transBuf_le_m p M.start (stripReturns tr) s a
  have hlen_eq : ((evalState p M.start (stripReturns tr)).transBuf s a).length = p.m := by
    rw [hfrozen] at hle_m ⊢; omega
  have hcoord : ∀ s' : Fin S,
      |empTrans p.m (stateAt p M tr k).transBuf s a s' - M.trans s a s'| ≤ p.eps_P / (S : ℝ) := by
    intro s'
    have hnot : tr ∉ Bad_P_triple p M s a s' := by
      intro hc
      exact hEP (Set.mem_iUnion.mpr ⟨(s, a, s'), hc⟩)
    have hspec := evalState_transBuf_eq_accumHistory p M.start s a s' (stripReturns tr)
    have hch1 : (accumHistory (isExpBatch p M.start) p.m s a s' (stripReturns tr)).1 = p.m := by
      rw [← congrArg Prod.fst hspec, hlen_eq]
    have hle : |((accumHistory (isExpBatch p M.start) p.m s a s' (stripReturns tr)).2 : ℝ) / (p.m : ℝ) -
        M.trans s a s'| ≤ p.eps_P / (S : ℝ) := by
      by_contra hgt
      push_neg at hgt
      exact hnot ⟨hch1, hgt⟩
    unfold empTrans
    have hcnt : List.count s' ((evalState p M.start (stripReturns tr)).transBuf s a) =
        (accumHistory (isExpBatch p M.start) p.m s a s' (stripReturns tr)).2 :=
      congrArg Prod.snd hspec
    rw [← hfrozen, List.take_of_length_le hle_m, hcnt]
    exact hle
  calc
    ∑ s' : Fin S, |empTrans p.m (stateAt p M tr k).transBuf s a s' - M.trans s a s'|
        ≤ ∑ _s' : Fin S, p.eps_P / (S : ℝ) := Finset.sum_le_sum (fun s' _ => hcoord s')
    _ = p.eps_P := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt p.S_pos]

lemma E_good_occ_at_k {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {caller : SteerCaller S A H} {target : MarkovPolicy S A H}
    {hIdx : Fin H} {activePrev : Fin H → Fin S → Bool}
    (hph : (stateAt p M tr k).phase = .steerOcc caller target hIdx activePrev) (s : Fin S) :
    |empOcc hIdx (stripBatch (tr[k]'hk)) s - stateOcc M (policyAt p M tr k) hIdx s| ≤
      p.delta_reach / 4 := by
  have hkK : k < p.K_max := lt_of_lt_of_le hk htr.2.2.2.1
  have hEocc : tr ∈ E_occ p M := htr.1.1.1.1.1.2
  have hnot : tr ∉ Bad_occ_k p M ⟨k, hkK⟩ := fun hc => hEocc (Set.mem_iUnion.mpr ⟨⟨k, hkK⟩, hc⟩)
  by_contra hgt
  push_neg at hgt
  apply hnot
  refine ⟨hk, ?_⟩
  change match (stateAt p M tr k).phase with | .steerOcc _ _ hIdx' _ => _ | _ => False
  rw [hph]
  exact ⟨s, hgt⟩

lemma E_good_upd_l2_at_k {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {caller : SteerCaller S A H} {target : MarkovPolicy S A H}
    {hIdx : Fin H} {activeCur : Fin H → Fin S → Bool} {stepIdx : ℕ}
    (hph : (stateAt p M tr k).phase = .steerStep caller target hIdx activeCur stepIdx)
    (h : Fin H) (s : Fin S) :
    have hA1 : 1 ≤ A := by have := p.hA; omega
    let btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
      (fun s' a' => targetLogits target hIdx s' a') (stateAt p M tr k).shadow
    l2Norm (fun a =>
      (thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a) -
      ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
        epLogGrad (thetaAt p M tr k) ep.1 h s a ∂(episodeMeasure M (policyAt p M tr k))) ≤
      p.eps_conc := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  dsimp only
  set btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
    (fun s' a' => targetLogits target hIdx s' a') (stateAt p M tr k).shadow
  have hkK : k < p.K_max := lt_of_lt_of_le hk htr.2.2.2.1
  have hEupd : tr ∈ E_upd p M := htr.1.1.1.1.2
  have hnot : tr ∉ Bad_upd_k p M ⟨k, hkK⟩ := fun hc => hEupd (Set.mem_iUnion.mpr ⟨⟨k, hkK⟩, hc⟩)
  have hdec : decideState p (stateAt p M tr k) =
      .run (fun h' s' a' => (p.C_scale : ℝ) * btilde h' s' a') (1 / (p.C_scale : ℝ)) p.B_steer := by
    unfold decideState; rw [hph]
  have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
  have hstep_eq : ∀ a : Fin A,
      thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a =
        steerBatchGradEntry p (thetaAt p M tr k) btilde (tr[k]'hk) h s a := by
    intro a
    rw [thetaAt_succ p M tr hk, hdec]
    unfold reinforceBatchUpdate steerBatchGradEntry
    dsimp only
    rw [add_sub_cancel_left]
    have hpb : ∀ τ : Traj S A H,
        pathBonus (fun h' s' a' => (p.C_scale : ℝ) * btilde h' s' a') τ =
          (p.C_scale : ℝ) * pathBonus btilde τ := by
      intro τ; unfold pathBonus; rw [← Finset.mul_sum]
    simp_rw [hpb]
    rw [div_eq_mul_inv, Finset.mul_sum]
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [ne_of_gt hCpos]
  have hcoord : ∀ a : Fin A,
      |(thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a) -
        ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
          epLogGrad (thetaAt p M tr k) ep.1 h s a ∂(episodeMeasure M (policyAt p M tr k))| ≤
        p.eps_conc / Real.sqrt (A : ℝ) := by
    intro a
    rw [hstep_eq a]
    by_contra hgt
    push_neg at hgt
    apply hnot
    refine ⟨hk, ?_⟩
    change match (stateAt p M tr k).phase with | .steerStep _ _ _ _ _ => _ | _ => False
    rw [hph]
    exact ⟨h, s, a, hgt⟩
  unfold l2Norm l2NormSq
  rw [Real.sqrt_le_left (le_of_lt p.eps_conc_pos)]
  have hApos := p.A_pos
  calc
    ∑ a : Fin A, ((thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a) -
        ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
          epLogGrad (thetaAt p M tr k) ep.1 h s a ∂(episodeMeasure M (policyAt p M tr k))) ^ 2
        ≤ ∑ _a : Fin A, (p.eps_conc / Real.sqrt (A : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum; intro a _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
    _ = p.eps_conc ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, Real.sq_sqrt (le_of_lt hApos)]
      field_simp [ne_of_gt hApos]

lemma E_good_exp_at_k {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {r : ℕ}
    (hph : (stateAt p M tr k).phase = .exploreRollout r)
    (hesc : p.delta_esc / 2 ≤ escProb M (isKnown p.m (stateAt p M tr k).transBuf) (policyAt p M tr k)) :
    ∃ (i : Fin (tr[k]'hk).1) (h : Fin H),
      isKnown p.m (stateAt p M tr k).transBuf
        (((tr[k]'hk).2.1 i).states h.castSucc) (((tr[k]'hk).2.1 i).actions h) = false := by
  have hval := evalState_validPhase p M.start (stripReturns (tr.take k))
  change ValidPhase p (stateAt p M tr k).phase at hval
  rw [hph] at hval
  have hr : r < p.R_max := hval
  have hkK : k < p.K_max := lt_of_lt_of_le hk htr.2.2.2.1
  have hEexp : tr ∈ E_exp p M := htr.1.1.1.2
  have hnot : tr ∉ Bad_exp_rk p M ⟨r, hr⟩ ⟨k, hkK⟩ := fun hc =>
    hEexp (Set.mem_iUnion.mpr ⟨⟨r, hr⟩, Set.mem_iUnion.mpr ⟨⟨k, hkK⟩, hc⟩⟩)
  by_contra hall
  push_neg at hall
  apply hnot
  refine ⟨hk, hph, hesc, fun i h => ?_⟩
  cases hval_b : isKnown p.m (stateAt p M tr k).transBuf
      (((tr[k]'hk).2.1 i).states h.castSucc) (((tr[k]'hk).2.1 i).actions h) with
  | true => exact hval_b
  | false => exact (hall i h hval_b).elim

lemma E_good_probe_at_k {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {idx : ℕ} {h : Fin H} {s : Fin S} {p0 : Fin A → ℝ}
    (hph : (stateAt p M tr k).phase = .backIndProbe idx h s p0) (a : Fin A) :
    |(∑ i : Fin (tr[k]'hk).1, (tr[k]'hk).2.2 i *
        epLogGrad (thetaAt p M tr k) ((tr[k]'hk).2.1 i) h s a) / ((tr[k]'hk).1 : ℝ) -
      ∫ ep, ep.2 * epLogGrad (thetaAt p M tr k) ep.1 h s a ∂(episodeMeasure M (policyAt p M tr k))| ≤
      p.eps_g := by
  have hval := evalState_validPhase p M.start (stripReturns (tr.take k))
  change ValidPhase p (stateAt p M tr k).phase at hval
  rw [hph] at hval
  have hidx : idx < H * S := hval
  have hkK : k < p.K_max := lt_of_lt_of_le hk htr.2.2.2.1
  have hEprobe : tr ∈ E_probe p M := htr.1.1.2
  have hnot : tr ∉ Bad_probe_ik p M ⟨idx, hidx⟩ ⟨k, hkK⟩ := fun hc =>
    hEprobe (Set.mem_iUnion.mpr ⟨⟨idx, hidx⟩, Set.mem_iUnion.mpr ⟨⟨k, hkK⟩, hc⟩⟩)
  by_contra hgt
  push_neg at hgt
  apply hnot
  refine ⟨hk, ?_⟩
  change match (stateAt p M tr k).phase with | .backIndProbe idx' h' s' _ => _ | _ => False
  rw [hph]
  exact ⟨rfl, a, hgt⟩

lemma E_good_meas0_at_k {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {idx : ℕ} {h : Fin H} {s : Fin S}
    (hph : (stateAt p M tr k).phase = .backIndMeas0 idx h s) :
    |empOcc h (stripBatch (tr[k]'hk)) s - stateOcc M (policyAt p M tr k) h s| ≤ p.tau ∧
    ∀ a : Fin A, |empJoint h (stripBatch (tr[k]'hk)) s a -
      stateOcc M (policyAt p M tr k) h s * policyAt p M tr k h s a| ≤ p.tau := by
  have hval := evalState_validPhase p M.start (stripReturns (tr.take k))
  change ValidPhase p (stateAt p M tr k).phase at hval
  rw [hph] at hval
  have hidx : idx < H * S := hval
  have hkK : k < p.K_max := lt_of_lt_of_le hk htr.2.2.2.1
  have hEmeas : tr ∈ E_meas p M := htr.1.2
  have hnot : tr ∉ Bad_meas_ijk p M ⟨idx, hidx⟩ false ⟨k, hkK⟩ := fun hc =>
    hEmeas (Set.mem_iUnion.mpr ⟨(⟨idx, hidx⟩, false), Set.mem_iUnion.mpr ⟨⟨k, hkK⟩, hc⟩⟩)
  constructor
  · by_contra hgt; push_neg at hgt; apply hnot; refine ⟨hk, ?_⟩
    dsimp only [Bad_meas_ijk]
    change match false, (stateAt p M tr k).phase with | false, .backIndMeas0 _ _ _ => _ | true, .backIndMeas1 _ _ _ _ => _ | _, _ => False
    rw [hph]; exact ⟨rfl, Or.inl hgt⟩
  · intro a; by_contra hgt; push_neg at hgt; apply hnot; refine ⟨hk, ?_⟩
    dsimp only [Bad_meas_ijk]
    change match false, (stateAt p M tr k).phase with | false, .backIndMeas0 _ _ _ => _ | true, .backIndMeas1 _ _ _ _ => _ | _, _ => False
    rw [hph]; exact ⟨rfl, Or.inr ⟨a, hgt⟩⟩

lemma E_good_meas1_at_k {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {idx : ℕ} {h : Fin H} {s : Fin S} {p0 : Fin A → ℝ}
    (hph : (stateAt p M tr k).phase = .backIndMeas1 idx h s p0) :
    |empOcc h (stripBatch (tr[k]'hk)) s - stateOcc M (policyAt p M tr k) h s| ≤ p.tau ∧
    ∀ a : Fin A, |empJoint h (stripBatch (tr[k]'hk)) s a -
      stateOcc M (policyAt p M tr k) h s * policyAt p M tr k h s a| ≤ p.tau := by
  have hval := evalState_validPhase p M.start (stripReturns (tr.take k))
  change ValidPhase p (stateAt p M tr k).phase at hval
  rw [hph] at hval
  have hidx : idx < H * S := hval
  have hkK : k < p.K_max := lt_of_lt_of_le hk htr.2.2.2.1
  have hEmeas : tr ∈ E_meas p M := htr.1.2
  have hnot : tr ∉ Bad_meas_ijk p M ⟨idx, hidx⟩ true ⟨k, hkK⟩ := fun hc =>
    hEmeas (Set.mem_iUnion.mpr ⟨(⟨idx, hidx⟩, true), Set.mem_iUnion.mpr ⟨⟨k, hkK⟩, hc⟩⟩)
  constructor
  · by_contra hgt; push_neg at hgt; apply hnot; refine ⟨hk, ?_⟩
    dsimp only [Bad_meas_ijk]
    change match true, (stateAt p M tr k).phase with | false, .backIndMeas0 _ _ _ => _ | true, .backIndMeas1 _ _ _ _ => _ | _, _ => False
    rw [hph]; exact ⟨rfl, Or.inl hgt⟩
  · intro a; by_contra hgt; push_neg at hgt; apply hnot; refine ⟨hk, ?_⟩
    dsimp only [Bad_meas_ijk]
    change match true, (stateAt p M tr k).phase with | false, .backIndMeas0 _ _ _ => _ | true, .backIndMeas1 _ _ _ _ => _ | _, _ => False
    rw [hph]; exact ⟨rfl, Or.inr ⟨a, hgt⟩⟩

-- Section 15: Lemma 6 (Global Shadow Tracking, Span Invariant, and Probability Floor on E_good)

lemma stepSizeSum_le_of_evalState {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (start : Fin S) :
    ∀ ph : PathHistory S A H,
      stepSizeSum reinforceBonusRule start ε ph ≤
        (ph.length : ℝ) / (p.C_scale : ℝ) + ((evalState p start ph).typeC_count : ℝ) * p.eta_probe := by
  have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
  have hinv_nn : (0 : ℝ) ≤ 1 / (p.C_scale : ℝ) := by positivity
  intro ph
  induction ph using List.reverseRecOn with
  | nil =>
    rw [stepSizeSum_nil, evalState_nil]
    have htc : (initState p start).typeC_count = 0 := by
      unfold initState
      exact (enterExplore_preserves_buf p start 0 _).2.2.1
    simp [htc]
  | append_singleton ph paths ih =>
    rw [stepSizeSum_append_singleton, evalState_append_singleton,
      reinforceBonusRule_decide_eq p start ph]
    have hlen : ((ph ++ [paths]).length : ℝ) / (p.C_scale : ℝ) =
        (ph.length : ℝ) / (p.C_scale : ℝ) + 1 / (p.C_scale : ℝ) := by
      simp [add_div]
    rw [hlen]
    have htc_ge : (evalState p start ph).typeC_count ≤
        (stepState p start (evalState p start ph) paths).typeC_count := by
      unfold stepState
      cases hph : (evalState p start ph).phase with
      | done =>
        have hdec : decideState p (evalState p start ph) = .stop := by unfold decideState; rw [hph]
        rw [hdec]
      | steerOcc _ _ _ _ =>
        have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_occ := by
          unfold decideState; rw [hph]
        rw [hdec]
      | steerStep caller _ _ _ _ =>
        have hdec : ∃ b η B, decideState p (evalState p start ph) = .run b η B := by
          unfold decideState; rw [hph]; exact ⟨_, _, _, rfl⟩
        rcases hdec with ⟨b, η, B, hdec⟩
        rw [hdec]; dsimp only; split_ifs <;> try exact le_rfl
        cases caller <;> exact le_rfl
      | exploreRollout r =>
        have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.N_exp := by
          unfold decideState; rw [hph]
        rw [hdec]; dsimp only
        rw [(enterExplore_preserves_buf p start (r + 1) _).2.2.1]
      | backIndMeas0 _ _ _ =>
        have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_meas := by
          unfold decideState; rw [hph]
        rw [hdec]
      | backIndProbe _ _ _ _ =>
        have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
          unfold decideState; rw [hph]
        rw [hdec]; dsimp only; omega
      | backIndMeas1 idx _ _ _ =>
        have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_meas := by
          unfold decideState; rw [hph]
        rw [hdec]; dsimp only
        rw [(enterBackInd_preserves_buf p (H * S - (idx + 1)) (idx + 1) _).2.2.1]
    have htc_cast : ((evalState p start ph).typeC_count : ℝ) ≤
        ((stepState p start (evalState p start ph) paths).typeC_count : ℝ) := by
      exact_mod_cast htc_ge
    have hη_nn := le_of_lt p.eta_probe_pos
    cases hph : (evalState p start ph).phase with
    | done =>
      have hdec : decideState p (evalState p start ph) = .stop := by unfold decideState; rw [hph]
      rw [hdec]; dsimp only; nlinarith
    | steerOcc _ _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_occ := by
        unfold decideState; rw [hph]
      rw [hdec]; dsimp only; nlinarith
    | exploreRollout _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.N_exp := by
        unfold decideState; rw [hph]
      rw [hdec]; dsimp only; nlinarith
    | backIndMeas0 _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_meas := by
        unfold decideState; rw [hph]
      rw [hdec]; dsimp only; nlinarith
    | backIndMeas1 _ _ _ _ =>
      have hdec : decideState p (evalState p start ph) = .run (fun _ _ _ => 0) 0 p.B_meas := by
        unfold decideState; rw [hph]
      rw [hdec]; dsimp only; nlinarith
    | steerStep _ _ _ _ _ =>
      have hdec : ∃ b, decideState p (evalState p start ph) =
          .run b (1 / (p.C_scale : ℝ)) p.B_steer := by
        unfold decideState; rw [hph]; exact ⟨_, rfl⟩
      rcases hdec with ⟨b, hdec⟩
      rw [hdec]; dsimp only; nlinarith
    | backIndProbe _ _ _ _ =>
      have hdec : decideState p (evalState p start ph) =
          .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
        unfold decideState; rw [hph]
      have htc_succ : (stepState p start (evalState p start ph) paths).typeC_count =
          (evalState p start ph).typeC_count + 1 := by
        unfold stepState; rw [hdec, hph]
      rw [hdec, htc_succ]; push_cast; linarith

-- Lemma 6(1): Global shadow-logit tracking on E_good
theorem shadow_tracking_on_E_good {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (_hk : k ≤ tr.length) (h : Fin H) (s : Fin S) :
    l2Norm (fun a => thetaAt p M tr k h s a - (stateAt p M tr k).shadow h s a) ≤ p.eps_theta := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hcap : ∀ ph : PathHistory S A H, ∀ b η B,
      reinforceBonusRule.decide S A H M.start ε ph = .run b η B →
      ∀ τ : Traj S A H, η * pathBonus b τ ≤ 1 := by
    intro ph b η B hdec
    have hcaps := reinforceBonusRule_bonus_and_step_caps p.hS hA1 p.hH p.hε0 p.hε1 M.start ph
    rw [hdec] at hcaps
    exact hcaps.2.2.1
  unfold thetaAt stateAt
  rw [evalState_shadow_eq p M.start (stripReturns (tr.take k))]
  have hbd := shadow_tracking_bound hA1 reinforceBonusRule M.start ε (tr.take k)
    (allReturnsValid_take htr.2.2.1 k) hcap h s
  have hstep := stepSizeSum_le_of_evalState p M.start (stripReturns (tr.take k))
  have hlen : (stripReturns (tr.take k)).length ≤ p.K_max := by
    simp only [stripReturns, List.length_map, List.length_take]
    exact le_trans (Nat.min_le_right k tr.length) htr.2.2.2.1
  have hlenR : ((stripReturns (tr.take k)).length : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast hlen
  have htc : ((evalState p M.start (stripReturns (tr.take k))).typeC_count : ℝ) ≤ (H : ℝ) * (S : ℝ) := by
    exact_mod_cast evalState_typeC_count_le p M.start (stripReturns (tr.take k))
  have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
  have hsum_le : stepSizeSum reinforceBonusRule M.start ε (stripReturns (tr.take k)) ≤
      (p.K_max : ℝ) / (p.C_scale : ℝ) + (H : ℝ) * (S : ℝ) * p.eta_probe := by
    have h1 : ((stripReturns (tr.take k)).length : ℝ) / (p.C_scale : ℝ) ≤ (p.K_max : ℝ) / (p.C_scale : ℝ) :=
      div_le_div_of_nonneg_right hlenR (le_of_lt hCpos)
    have h2 : ((evalState p M.start (stripReturns (tr.take k))).typeC_count : ℝ) * p.eta_probe ≤
        (H : ℝ) * (S : ℝ) * p.eta_probe :=
      mul_le_mul_of_nonneg_right htc (le_of_lt p.eta_probe_pos)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (by have := p.H_pos; positivity : (0 : ℝ) ≤ Real.sqrt 2 * (H : ℝ))
  exact le_trans hbd (le_trans hmul p.shadow_drift_le_eps_theta)

-- Helper: l2 norm of epLogGrad is at most sqrt 2
lemma epLogGrad_l2_le_sqrt_two {S A H : ℕ} (hA : 1 ≤ A) (θ : Logits S A H) (τ : Traj S A H)
    (h : Fin H) (s : Fin S) :
    l2Norm (fun a => epLogGrad θ τ h s a) ≤ Real.sqrt 2 := by
  unfold epLogGrad
  by_cases hs : τ.states h.castSucc = s
  · simp only [hs, ↓reduceIte, one_mul]
    exact grad_l2_le_sqrt_two (τ.actions h) (softmax_nonneg (θ h s)) (softmax_sum_one hA (θ h s))
  · simp only [hs, ↓reduceIte, zero_mul, l2Norm_zero]
    exact Real.sqrt_nonneg 2

-- Helper: l2 norm of reward-gradient expectation scaled by 1/C_scale is at most eps_theta / 2
lemma reward_grad_expectation_l2_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) (θ : Logits S A H) (h : Fin H) (s : Fin S) :
    l2Norm (fun a => ∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 h s a
        ∂(episodeMeasure M (softmaxPolicy θ))) ≤ p.eps_theta / 2 := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
  have hrew : ∀ a : Fin A,
      (∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 h s a
        ∂(episodeMeasure M (softmaxPolicy θ))) =
      ∑ τ : Traj S A H,
        (trajProb M (softmaxPolicy θ) τ *
          ((∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h')) / (p.C_scale : ℝ))) *
          epLogGrad θ τ h s a := by
    intro a
    have hint : ∀ τ : Traj S A H,
        Integrable (fun y => (y / (p.C_scale : ℝ)) * epLogGrad θ τ h s a) (epReturnLaw M τ) := by
      intro τ
      haveI := isProbabilityMeasure_epReturnLaw M τ
      have hid : Integrable (fun y : ℝ => y) (epReturnLaw M τ) := by
        refine Integrable.of_bound measurable_id.aestronglyMeasurable (H : ℝ) ?_
        filter_upwards [ae_epReturnLaw_mem_Icc M τ] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
      exact (hid.div_const (p.C_scale : ℝ)).mul_const _
    rw [integral_episodeMeasure M (softmaxPolicy_valid hA1 θ) hint]
    apply Finset.sum_congr rfl
    intro τ _
    dsimp only
    rw [integral_mul_const, integral_div, integral_epReturnLaw_id M τ, mul_assoc]
  simp_rw [hrew]
  refine le_trans (l2Norm_sum_le Finset.univ _) ?_
  calc
    ∑ τ : Traj S A H, l2Norm (fun a =>
        (trajProb M (softmaxPolicy θ) τ *
          ((∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h')) / (p.C_scale : ℝ))) *
          epLogGrad θ τ h s a)
        ≤ ∑ τ : Traj S A H, trajProb M (softmaxPolicy θ) τ * (Real.sqrt 2 * (H : ℝ) / (p.C_scale : ℝ)) := by
      apply Finset.sum_le_sum
      intro τ _
      rw [l2Norm_smul]
      have hp_nn : 0 ≤ trajProb M (softmaxPolicy θ) τ :=
        trajProb_nonneg M (softmaxPolicy_valid hA1 θ) τ
      have hr_nn : 0 ≤ ∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h') :=
        Finset.sum_nonneg (fun h' _ => (M.meanReward_mem_Icc _ _).1)
      have hr_le : ∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h') ≤ (H : ℝ) := by
        calc
          ∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h')
              ≤ ∑ _h' : Fin H, (1 : ℝ) := Finset.sum_le_sum (fun h' _ => (M.meanReward_mem_Icc _ _).2)
          _ = (H : ℝ) := by simp
      have hfac_nn : 0 ≤ trajProb M (softmaxPolicy θ) τ *
          ((∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h')) / (p.C_scale : ℝ)) :=
        mul_nonneg hp_nn (div_nonneg hr_nn (le_of_lt hCpos))
      rw [abs_of_nonneg hfac_nn]
      have hmul1 := mul_le_mul_of_nonneg_left (epLogGrad_l2_le_sqrt_two hA1 θ τ h s) hfac_nn
      have hmul2 : trajProb M (softmaxPolicy θ) τ *
          ((∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h')) / (p.C_scale : ℝ)) *
          Real.sqrt 2 ≤
          trajProb M (softmaxPolicy θ) τ * ((H : ℝ) / (p.C_scale : ℝ)) * Real.sqrt 2 := by
        have hdiv : (∑ h' : Fin H, M.meanReward (τ.states h'.castSucc) (τ.actions h')) / (p.C_scale : ℝ) ≤
            (H : ℝ) / (p.C_scale : ℝ) := div_le_div_of_nonneg_right hr_le (le_of_lt hCpos)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hp_nn) (Real.sqrt_nonneg 2)
      calc
        _ ≤ trajProb M (softmaxPolicy θ) τ * ((H : ℝ) / (p.C_scale : ℝ)) * Real.sqrt 2 :=
          le_trans hmul1 hmul2
        _ = trajProb M (softmaxPolicy θ) τ * (Real.sqrt 2 * (H : ℝ) / (p.C_scale : ℝ)) := by ring
    _ = Real.sqrt 2 * (H : ℝ) / (p.C_scale : ℝ) := by
      rw [← Finset.sum_mul, trajProb_sum_one M (softmaxPolicy_valid hA1 θ), one_mul]
    _ ≤ p.eps_theta / 2 := p.sqrt2_H_div_C_scale_le

-- Helper: splitting steer batch expectation into reward part and bonus part
lemma steer_expectation_split {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) (θ : Logits S A H) (btilde : BonusTable S A H)
    (h : Fin H) (s : Fin S) (a : Fin A) :
    (∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) * epLogGrad θ ep.1 h s a
        ∂(episodeMeasure M (softmaxPolicy θ))) =
      (∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 h s a
        ∂(episodeMeasure M (softmaxPolicy θ))) +
      (∫ ep, pathBonus btilde ep.1 * epLogGrad θ ep.1 h s a
        ∂(episodeMeasure M (softmaxPolicy θ))) := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hCpos : (0 : ℝ) < (p.C_scale : ℝ) := by exact_mod_cast p.C_scale_pos
  haveI := isProbabilityMeasure_episodeMeasure M (softmaxPolicy_valid hA1 θ)
  have hrew : (fun ep : Traj S A H × ℝ =>
      (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) * epLogGrad θ ep.1 h s a) =
      fun ep => (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 h s a +
        pathBonus btilde ep.1 * epLogGrad θ ep.1 h s a := by
    funext ep; ring
  rw [hrew]
  have hint1 : Integrable (fun ep : Traj S A H × ℝ =>
      (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 h s a) (episodeMeasure M (softmaxPolicy θ)) := by
    refine Integrable.of_bound
      ((measurable_snd.div_const (p.C_scale : ℝ)).mul
        ((Measurable.of_discrete (f := fun τ => epLogGrad θ τ h s a)).comp measurable_fst)).aestronglyMeasurable
      ((H : ℝ) / (p.C_scale : ℝ)) ?_
    filter_upwards [ae_episodeMeasure_return_mem_Icc M (softmaxPolicy θ)] with ep hep
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hep.1 (le_of_lt hCpos))]
    have hg := epLogGrad_mem_Icc hA1 θ ep.1 h s a
    have hg1 : |epLogGrad θ ep.1 h s a| ≤ 1 := abs_le.mpr hg
    calc
      (ep.2 / (p.C_scale : ℝ)) * |epLogGrad θ ep.1 h s a|
          ≤ (ep.2 / (p.C_scale : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hg1 (div_nonneg hep.1 (le_of_lt hCpos))
      _ ≤ (H : ℝ) / (p.C_scale : ℝ) := by
        rw [mul_one]; exact div_le_div_of_nonneg_right hep.2 (le_of_lt hCpos)
  have hint2 : Integrable (fun ep : Traj S A H × ℝ =>
      pathBonus btilde ep.1 * epLogGrad θ ep.1 h s a) (episodeMeasure M (softmaxPolicy θ)) := by
    let Bmax : ℝ := ∑ τ : Traj S A H, |pathBonus btilde τ|
    refine Integrable.of_bound
      (((Measurable.of_discrete (f := pathBonus btilde)).comp measurable_fst).mul
        ((Measurable.of_discrete (f := fun τ => epLogGrad θ τ h s a)).comp measurable_fst)).aestronglyMeasurable
      Bmax ?_
    filter_upwards with ep
    rw [Real.norm_eq_abs, abs_mul]
    have hg := epLogGrad_mem_Icc hA1 θ ep.1 h s a
    have hg1 : |epLogGrad θ ep.1 h s a| ≤ 1 := abs_le.mpr hg
    have hpb : |pathBonus btilde ep.1| ≤ Bmax :=
      Finset.single_le_sum (fun τ _ => abs_nonneg (pathBonus btilde τ)) (Finset.mem_univ ep.1)
    calc
      |pathBonus btilde ep.1| * |epLogGrad θ ep.1 h s a|
          ≤ |pathBonus btilde ep.1| * 1 := mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
      _ ≤ Bmax := by linarith
  exact integral_add hint1 hint2

-- Lemma 6(2a): Type B off-target drift bound <= nu
lemma typeB_offTarget_drift_le {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {caller : SteerCaller S A H} {target : MarkovPolicy S A H}
    {hIdx : Fin H} {activeCur : Fin H → Fin S → Bool} {stepIdx : ℕ}
    (hph : (stateAt p M tr k).phase = .steerStep caller target hIdx activeCur stepIdx)
    (h : Fin H) (s : Fin S) (hoff : h ≠ hIdx ∨ activeCur hIdx s ≠ true) :
    l2Norm (fun a => thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a) ≤ p.nu := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  set btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
    (fun s' a' => targetLogits target hIdx s' a') (stateAt p M tr k).shadow
  have hupd := E_good_upd_l2_at_k p M htr hk hph h s
  have hrew : l2Norm (fun a => ∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad (thetaAt p M tr k) ep.1 h s a
      ∂(episodeMeasure M (policyAt p M tr k))) ≤ p.eps_theta / 2 :=
    reward_grad_expectation_l2_le p M (thetaAt p M tr k) h s
  have hbon : l2Norm (fun a => ∫ ep, pathBonus btilde ep.1 * epLogGrad (thetaAt p M tr k) ep.1 h s a
      ∂(episodeMeasure M (policyAt p M tr k))) ≤ p.eps_theta := by
    refine surgicalLaser_offTarget hA1 M hIdx (activeCur hIdx)
      (fun s' a' => targetLogits target hIdx s' a') (thetaAt p M tr k) (stateAt p M tr k).shadow
      (fun s' _ => targetLogits_inOnePerp hA1 target hIdx s')
      (fun s' _ => by
        unfold stateAt; rw [evalState_shadow_eq]
        exact inOnePerp_currentShadowLogits hA1 reinforceBonusRule M.start ε _ hIdx s')
      (fun h' s' => shadow_tracking_on_E_good p M htr (Nat.le_of_lt hk) h' s') h s hoff
  have hdecomp : (fun a => thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a) =
      fun a =>
        ((thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a) -
          ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
            epLogGrad (thetaAt p M tr k) ep.1 h s a ∂(episodeMeasure M (policyAt p M tr k))) +
        ((∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad (thetaAt p M tr k) ep.1 h s a
            ∂(episodeMeasure M (policyAt p M tr k))) +
         (∫ ep, pathBonus btilde ep.1 * epLogGrad (thetaAt p M tr k) ep.1 h s a
            ∂(episodeMeasure M (policyAt p M tr k)))) := by
    funext a
    dsimp only [policyAt]
    rw [steer_expectation_split p M (thetaAt p M tr k) btilde h s a]
    ring
  rw [hdecomp]
  have h1 := l2Norm_add_le
    (fun a => (thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a) -
      ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) *
        epLogGrad (thetaAt p M tr k) ep.1 h s a ∂(episodeMeasure M (policyAt p M tr k)))
    (fun a => (∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad (thetaAt p M tr k) ep.1 h s a
        ∂(episodeMeasure M (policyAt p M tr k))) +
      (∫ ep, pathBonus btilde ep.1 * epLogGrad (thetaAt p M tr k) ep.1 h s a
        ∂(episodeMeasure M (policyAt p M tr k))))
  have h2 := l2Norm_add_le
    (fun a => ∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad (thetaAt p M tr k) ep.1 h s a
        ∂(episodeMeasure M (policyAt p M tr k)))
    (fun a => ∫ ep, pathBonus btilde ep.1 * epLogGrad (thetaAt p M tr k) ep.1 h s a
        ∂(episodeMeasure M (policyAt p M tr k)))
  have hnu : p.eps_conc + (p.eps_theta / 2 + p.eps_theta) ≤ p.nu := by
    unfold AlgoParams.nu; linarith [p.eps_theta_pos]
  linarith

-- Lemma 6(2b): Type B on-target convex update with residual <= nu (Eq. 6)
lemma typeB_onTarget_update {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {caller : SteerCaller S A H} {target : MarkovPolicy S A H}
    {hIdx : Fin H} {activeCur : Fin H → Fin S → Bool} {stepIdx : ℕ}
    (hph : (stateAt p M tr k).phase = .steerStep caller target hIdx activeCur stepIdx)
    (s : Fin S) (hact : activeCur hIdx s = true) :
    have hA1 : 1 ≤ A := by have := p.hA; omega
    let lam := stateOcc M (policyAt p M tr k) hIdx s *
      laserBeta hA1 (targetLogits target hIdx s) ((stateAt p M tr k).shadow hIdx s)
    (0 ≤ lam ∧ lam ≤ 1 / 2) ∧
    l2Norm (fun a =>
      thetaAt p M tr (k + 1) hIdx s a -
        ((1 - lam) * thetaAt p M tr k hIdx s a + lam * targetLogits target hIdx s a)) ≤ p.nu := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  dsimp only
  set θ := thetaAt p M tr k
  set θhat := (stateAt p M tr k).shadow
  set btilde := surgicalLaserBonus hA1 hIdx (activeCur hIdx)
    (fun s' a' => targetLogits target hIdx s' a') θhat
  set lam := stateOcc M (policyAt p M tr k) hIdx s *
    laserBeta hA1 (targetLogits target hIdx s) (θhat hIdx s)
  have hbeta := laserBeta_bounds hA1 (targetLogits target hIdx s) (θhat hIdx s)
  have hd0 : 0 ≤ stateOcc M (policyAt p M tr k) hIdx s :=
    stateOcc_nonneg M (softmaxPolicy_valid hA1 θ) hIdx s
  have hd1 : stateOcc M (policyAt p M tr k) hIdx s ≤ 1 :=
    stateOcc_le_one M (softmaxPolicy_valid hA1 θ) hIdx s
  have hlam0 : 0 ≤ lam := mul_nonneg hd0 hbeta.1
  have hlam1 : lam ≤ 1 / 2 := by nlinarith
  refine ⟨⟨hlam0, hlam1⟩, ?_⟩
  have hupd := E_good_upd_l2_at_k p M htr hk hph hIdx s
  have hrew : l2Norm (fun a => ∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 hIdx s a
      ∂(episodeMeasure M (policyAt p M tr k))) ≤ p.eps_theta / 2 :=
    reward_grad_expectation_l2_le p M θ hIdx s
  have htrack := shadow_tracking_on_E_good p M htr (Nat.le_of_lt hk) hIdx s
  have hbon : l2Norm (fun a =>
      (∫ ep, pathBonus btilde ep.1 * epLogGrad θ ep.1 hIdx s a
        ∂(episodeMeasure M (policyAt p M tr k))) -
      stateOcc M (policyAt p M tr k) hIdx s *
        laserVec hA1 (targetLogits target hIdx s) (θhat hIdx s) a) ≤ p.eps_theta := by
    refine surgicalLaser_onTarget hA1 M hIdx (activeCur hIdx)
      (fun s' a' => targetLogits target hIdx s' a') θ θhat
      (fun s' _ => targetLogits_inOnePerp hA1 target hIdx s')
      (fun s' _ => by
        dsimp only [θhat]; unfold stateAt; rw [evalState_shadow_eq]
        exact inOnePerp_currentShadowLogits hA1 reinforceBonusRule M.start ε _ hIdx s')
      (fun h' s' => shadow_tracking_on_E_good p M htr (Nat.le_of_lt hk) h' s') s hact
  have hdecomp : (fun a => thetaAt p M tr (k + 1) hIdx s a -
        ((1 - lam) * θ hIdx s a + lam * targetLogits target hIdx s a)) =
      fun a =>
        (((thetaAt p M tr (k + 1) hIdx s a - θ hIdx s a) -
          ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) * epLogGrad θ ep.1 hIdx s a
            ∂(episodeMeasure M (policyAt p M tr k))) +
         (∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 hIdx s a
            ∂(episodeMeasure M (policyAt p M tr k)))) +
        (((∫ ep, pathBonus btilde ep.1 * epLogGrad θ ep.1 hIdx s a
            ∂(episodeMeasure M (policyAt p M tr k))) -
          stateOcc M (policyAt p M tr k) hIdx s *
            laserVec hA1 (targetLogits target hIdx s) (θhat hIdx s) a) +
         lam * (θ hIdx s a - θhat hIdx s a)) := by
    funext a
    dsimp only [policyAt]
    rw [steer_expectation_split p M θ btilde hIdx s a]
    unfold laserVec
    dsimp only [lam, policyAt]
    ring
  rw [hdecomp]
  have h1 := l2Norm_add_le
    (fun a => ((thetaAt p M tr (k + 1) hIdx s a - θ hIdx s a) -
      ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) * epLogGrad θ ep.1 hIdx s a
        ∂(episodeMeasure M (policyAt p M tr k))) +
      (∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 hIdx s a
        ∂(episodeMeasure M (policyAt p M tr k))))
    (fun a => ((∫ ep, pathBonus btilde ep.1 * epLogGrad θ ep.1 hIdx s a
      ∂(episodeMeasure M (policyAt p M tr k))) -
      stateOcc M (policyAt p M tr k) hIdx s *
        laserVec hA1 (targetLogits target hIdx s) (θhat hIdx s) a) +
      lam * (θ hIdx s a - θhat hIdx s a))
  have h2 := l2Norm_add_le
    (fun a => (thetaAt p M tr (k + 1) hIdx s a - θ hIdx s a) -
      ∫ ep, (ep.2 / (p.C_scale : ℝ) + pathBonus btilde ep.1) * epLogGrad θ ep.1 hIdx s a
        ∂(episodeMeasure M (policyAt p M tr k)))
    (fun a => ∫ ep, (ep.2 / (p.C_scale : ℝ)) * epLogGrad θ ep.1 hIdx s a
      ∂(episodeMeasure M (policyAt p M tr k)))
  have h3 := l2Norm_add_le
    (fun a => (∫ ep, pathBonus btilde ep.1 * epLogGrad θ ep.1 hIdx s a
      ∂(episodeMeasure M (policyAt p M tr k))) -
      stateOcc M (policyAt p M tr k) hIdx s *
        laserVec hA1 (targetLogits target hIdx s) (θhat hIdx s) a)
    (fun a => lam * (θ hIdx s a - θhat hIdx s a))
  have h4 : l2Norm (fun a => lam * (θ hIdx s a - θhat hIdx s a)) ≤ (1 / 2) * p.eps_theta := by
    rw [l2Norm_smul, abs_of_nonneg hlam0]
    exact mul_le_mul hlam1 htrack (l2Norm_nonneg _) (by norm_num)
  have hnu : p.eps_conc + p.eps_theta / 2 + (p.eps_theta + (1 / 2) * p.eps_theta) = p.nu := by
    unfold AlgoParams.nu; ring
  linarith

-- Helper: Type C probe batch logit step bounds (both l2 and l_inf)
lemma typeC_step_bounds {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k < tr.length) {idx : ℕ} {h0 : Fin H} {s0 : Fin S} {p0 : Fin A → ℝ}
    (hph : (stateAt p M tr k).phase = .backIndProbe idx h0 s0 p0) (h : Fin H) (s : Fin S) :
    l2Norm (fun a => thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a) ≤
      Real.sqrt 2 * (H : ℝ) * p.eta_probe ∧
    ∀ a : Fin A, |thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a| ≤ p.eta_probe * (H : ℝ) := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hdec : decideState p (stateAt p M tr k) = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
    unfold decideState; rw [hph]
  have hB : (tr[k]'hk).1 = p.B_probe := batch_size_eq_of_decideState p M htr hk hdec
  have hBpos : (0 : ℝ) < ((tr[k]'hk).1 : ℝ) := by rw [hB]; exact_mod_cast p.B_probe_pos
  have hη0 := le_of_lt p.eta_probe_pos
  have hY := allReturnsValid_getElem htr.2.2.1 hk
  have hstep : ∀ a : Fin A,
      thetaAt p M tr (k + 1) h s a - thetaAt p M tr k h s a =
        (p.eta_probe / ((tr[k]'hk).1 : ℝ)) *
          ∑ i : Fin (tr[k]'hk).1, (tr[k]'hk).2.2 i * epLogGrad (thetaAt p M tr k) ((tr[k]'hk).2.1 i) h s a := by
    intro a
    rw [thetaAt_succ p M tr hk, hdec]
    unfold reinforceBatchUpdate
    simp [pathBonus]
  constructor
  · simp_rw [hstep]
    rw [l2Norm_smul, abs_of_nonneg (div_nonneg hη0 (le_of_lt hBpos))]
    have hsum : l2Norm (fun a => ∑ i : Fin (tr[k]'hk).1,
        (tr[k]'hk).2.2 i * epLogGrad (thetaAt p M tr k) ((tr[k]'hk).2.1 i) h s a) ≤
        ((tr[k]'hk).1 : ℝ) * (Real.sqrt 2 * (H : ℝ)) := by
      refine le_trans (l2Norm_sum_le Finset.univ _) ?_
      calc
        ∑ i : Fin (tr[k]'hk).1, l2Norm (fun a => (tr[k]'hk).2.2 i * epLogGrad (thetaAt p M tr k) ((tr[k]'hk).2.1 i) h s a)
            ≤ ∑ _i : Fin (tr[k]'hk).1, Real.sqrt 2 * (H : ℝ) := by
          apply Finset.sum_le_sum; intro i _
          rw [l2Norm_smul, abs_of_nonneg (hY i).1]
          have h1 := mul_le_mul (hY i).2 (epLogGrad_l2_le_sqrt_two hA1 (thetaAt p M tr k) ((tr[k]'hk).2.1 i) h s)
            (l2Norm_nonneg _) (le_of_lt p.H_pos)
          linarith
        _ = ((tr[k]'hk).1 : ℝ) * (Real.sqrt 2 * (H : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (p.eta_probe / ((tr[k]'hk).1 : ℝ)) * _
          ≤ (p.eta_probe / ((tr[k]'hk).1 : ℝ)) * (((tr[k]'hk).1 : ℝ) * (Real.sqrt 2 * (H : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hη0 (le_of_lt hBpos))
      _ = Real.sqrt 2 * (H : ℝ) * p.eta_probe := by field_simp [ne_of_gt hBpos]
  · intro a
    rw [hstep a, abs_mul, abs_of_nonneg (div_nonneg hη0 (le_of_lt hBpos))]
    have hsum : |∑ i : Fin (tr[k]'hk).1,
        (tr[k]'hk).2.2 i * epLogGrad (thetaAt p M tr k) ((tr[k]'hk).2.1 i) h s a| ≤
        ((tr[k]'hk).1 : ℝ) * (H : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ i : Fin (tr[k]'hk).1, |(tr[k]'hk).2.2 i * epLogGrad (thetaAt p M tr k) ((tr[k]'hk).2.1 i) h s a|
            ≤ ∑ _i : Fin (tr[k]'hk).1, (H : ℝ) := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul, abs_of_nonneg (hY i).1]
          have hg1 : |epLogGrad (thetaAt p M tr k) ((tr[k]'hk).2.1 i) h s a| ≤ 1 :=
            abs_le.mpr (epLogGrad_mem_Icc hA1 _ _ h s a)
          nlinarith [(hY i).1, (hY i).2, hg1]
        _ = ((tr[k]'hk).1 : ℝ) * (H : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (p.eta_probe / ((tr[k]'hk).1 : ℝ)) * _
          ≤ (p.eta_probe / ((tr[k]'hk).1 : ℝ)) * (((tr[k]'hk).1 : ℝ) * (H : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hη0 (le_of_lt hBpos))
      _ = p.eta_probe * (H : ℝ) := by field_simp [ne_of_gt hBpos]

-- Lemma 6(2): Global span invariant on E_good
theorem span_invariant_on_E_good {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k ≤ tr.length) (h : Fin H) (s : Fin S) :
    have hA1 : 1 ≤ A := by have := p.hA; omega
    vecSpan hA1 (thetaAt p M tr k h s) ≤ p.L + 1 / 10 ∧
    vecSpan hA1 ((stateAt p M tr k).shadow h s) ≤ p.L + 1 / 5 := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hstep_inv : ∀ j : ℕ, j ≤ tr.length → ∀ h' s',
      vecSpan hA1 (thetaAt p M tr j h' s') ≤
        p.L + 2 * (j : ℝ) * p.nu +
          2 * Real.sqrt 2 * (H : ℝ) * ((stateAt p M tr j).typeC_count : ℝ) * p.eta_probe := by
    intro j
    induction j with
    | zero =>
      intro _ h' s'
      rw [thetaAt_zero, vecSpan_zero]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hL := p.L_gt_one
      have hη := p.eta_probe_pos
      have hH := p.H_pos
      have htc_nn : (0 : ℝ) ≤ ((stateAt p M tr 0).typeC_count : ℝ) := Nat.cast_nonneg _
      have hterm : 0 ≤ 2 * Real.sqrt 2 * (H : ℝ) * ((stateAt p M tr 0).typeC_count : ℝ) * p.eta_probe := by
        positivity
      linarith
    | succ j ih =>
      intro hj h' s'
      have hj_lt : j < tr.length := Nat.lt_of_succ_le hj
      have hj_le : j ≤ tr.length := Nat.le_of_lt hj_lt
      have hih := ih hj_le h' s'
      have hnu0 := le_of_lt p.nu_pos
      have hη0 := le_of_lt p.eta_probe_pos
      have hH0 := le_of_lt p.H_pos
      have hsq0 := Real.sqrt_nonneg 2
      cases hph : (stateAt p M tr j).phase with
      | done =>
        have hdec : decideState p (stateAt p M tr j) = .stop := by unfold decideState; rw [hph]
        have hth : thetaAt p M tr (j + 1) = thetaAt p M tr j := by
          rw [thetaAt_succ p M tr hj_lt, hdec]
        have htc : (stateAt p M tr (j + 1)).typeC_count = (stateAt p M tr j).typeC_count := by
          rw [stateAt_succ p M tr hj_lt]; unfold stepState; rw [hdec]
        rw [hth, htc]; push_cast; linarith
      | steerOcc _ _ _ _ =>
        have hdec : decideState p (stateAt p M tr j) = .run (fun _ _ _ => 0) 0 p.B_occ := by
          unfold decideState; rw [hph]
        have hth : thetaAt p M tr (j + 1) = thetaAt p M tr j := by
          rw [thetaAt_succ p M tr hj_lt, hdec]; funext h1 s1 a1; simp [reinforceBatchUpdate]
        have htc : (stateAt p M tr (j + 1)).typeC_count = (stateAt p M tr j).typeC_count := by
          rw [stateAt_succ p M tr hj_lt]; unfold stepState; rw [hdec, hph]
        rw [hth, htc]; push_cast; linarith
      | exploreRollout r =>
        have hdec : decideState p (stateAt p M tr j) = .run (fun _ _ _ => 0) 0 p.N_exp := by
          unfold decideState; rw [hph]
        have hth : thetaAt p M tr (j + 1) = thetaAt p M tr j := by
          rw [thetaAt_succ p M tr hj_lt, hdec]; funext h1 s1 a1; simp [reinforceBatchUpdate]
        have htc : (stateAt p M tr (j + 1)).typeC_count = (stateAt p M tr j).typeC_count := by
          rw [stateAt_succ p M tr hj_lt]; unfold stepState; rw [hdec, hph]; dsimp only
          exact (enterExplore_preserves_buf p M.start (r + 1) _).2.2.1
        rw [hth, htc]; push_cast; linarith
      | backIndMeas0 _ _ _ =>
        have hdec : decideState p (stateAt p M tr j) = .run (fun _ _ _ => 0) 0 p.B_meas := by
          unfold decideState; rw [hph]
        have hth : thetaAt p M tr (j + 1) = thetaAt p M tr j := by
          rw [thetaAt_succ p M tr hj_lt, hdec]; funext h1 s1 a1; simp [reinforceBatchUpdate]
        have htc : (stateAt p M tr (j + 1)).typeC_count = (stateAt p M tr j).typeC_count := by
          rw [stateAt_succ p M tr hj_lt]; unfold stepState; rw [hdec, hph]
        rw [hth, htc]; push_cast; linarith
      | backIndMeas1 idx _ _ _ =>
        have hdec : decideState p (stateAt p M tr j) = .run (fun _ _ _ => 0) 0 p.B_meas := by
          unfold decideState; rw [hph]
        have hth : thetaAt p M tr (j + 1) = thetaAt p M tr j := by
          rw [thetaAt_succ p M tr hj_lt, hdec]; funext h1 s1 a1; simp [reinforceBatchUpdate]
        have htc : (stateAt p M tr (j + 1)).typeC_count = (stateAt p M tr j).typeC_count := by
          rw [stateAt_succ p M tr hj_lt]; unfold stepState; rw [hdec, hph]; dsimp only
          exact (enterBackInd_preserves_buf p (H * S - (idx + 1)) (idx + 1) _).2.2.1
        rw [hth, htc]; push_cast; linarith
      | backIndProbe idx h0 s0 p0 =>
        have hdec : decideState p (stateAt p M tr j) = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
          unfold decideState; rw [hph]
        have htc : (stateAt p M tr (j + 1)).typeC_count = (stateAt p M tr j).typeC_count + 1 := by
          rw [stateAt_succ p M tr hj_lt]; unfold stepState; rw [hdec, hph]
        have hbd := (typeC_step_bounds p M htr hj_lt hph h' s').1
        have hsp := vecSpan_add_le_l2 hA1 (thetaAt p M tr j h' s')
          (fun a => thetaAt p M tr (j + 1) h' s' a - thetaAt p M tr j h' s' a)
        have hrew : (fun a => thetaAt p M tr j h' s' a +
            (thetaAt p M tr (j + 1) h' s' a - thetaAt p M tr j h' s' a)) =
            thetaAt p M tr (j + 1) h' s' := by funext a; ring
        rw [hrew] at hsp
        rw [htc]; push_cast; linarith
      | steerStep caller target hIdx activeCur stepIdx =>
        have htc : (stateAt p M tr (j + 1)).typeC_count = (stateAt p M tr j).typeC_count := by
          rw [stateAt_succ p M tr hj_lt]; unfold stepState
          have hdec : ∃ b η B, decideState p (stateAt p M tr j) = .run b η B := by
            unfold decideState; rw [hph]; exact ⟨_, _, _, rfl⟩
          rcases hdec with ⟨b, η, B, hdec⟩
          rw [hdec, hph]; dsimp only; split_ifs <;> try rfl
          cases caller <;> rfl
        rw [htc]
        by_cases hon : h' = hIdx ∧ activeCur hIdx s' = true
        · rcases hon with ⟨rfl, hact⟩
          have hgt := evalState_phaseGoodTarget p M.start (stripReturns (tr.take j))
          change PhaseGoodTarget p (stateAt p M tr j).phase at hgt
          rw [hph] at hgt
          have htar_sp : vecSpan hA1 (targetLogits target h' s') ≤ p.L :=
            vecSpan_targetLogits_le hA1 p.gamma_pos hgt.2 h' s'
          have hupd := typeB_onTarget_update p M htr hj_lt hph s' hact
          set lam := stateOcc M (policyAt p M tr j) h' s' *
            laserBeta hA1 (targetLogits target h' s') ((stateAt p M tr j).shadow h' s')
          have hsp1 := vecSpan_add_le_l2 hA1
            (fun a => (1 - lam) * thetaAt p M tr j h' s' a + lam * targetLogits target h' s' a)
            (fun a => thetaAt p M tr (j + 1) h' s' a -
              ((1 - lam) * thetaAt p M tr j h' s' a + lam * targetLogits target h' s' a))
          have hrew : (fun a => ((1 - lam) * thetaAt p M tr j h' s' a + lam * targetLogits target h' s' a) +
              (thetaAt p M tr (j + 1) h' s' a -
                ((1 - lam) * thetaAt p M tr j h' s' a + lam * targetLogits target h' s' a))) =
              thetaAt p M tr (j + 1) h' s' := by funext a; ring
          rw [hrew] at hsp1
          have hconv := vecSpan_convex_le hA1 hupd.1.1 (by linarith [hupd.1.2])
            (thetaAt p M tr j h' s') (targetLogits target h' s')
          have hB_ge_L : p.L ≤ p.L + 2 * (j : ℝ) * p.nu +
              2 * Real.sqrt 2 * (H : ℝ) * ((stateAt p M tr j).typeC_count : ℝ) * p.eta_probe := by
            have h1 : (0 : ℝ) ≤ 2 * (j : ℝ) * p.nu := by positivity
            have h2 : (0 : ℝ) ≤ 2 * Real.sqrt 2 * (H : ℝ) *
                ((stateAt p M tr j).typeC_count : ℝ) * p.eta_probe := by positivity
            linarith
          have hcomb : (1 - lam) * vecSpan hA1 (thetaAt p M tr j h' s') +
              lam * vecSpan hA1 (targetLogits target h' s') ≤
              p.L + 2 * (j : ℝ) * p.nu +
                2 * Real.sqrt 2 * (H : ℝ) * ((stateAt p M tr j).typeC_count : ℝ) * p.eta_probe := by
            nlinarith [hupd.1.1, hupd.1.2, hih, htar_sp, hB_ge_L]
          push_cast; linarith [hsp1, hconv, hupd.2, hcomb]
        · have hoff : h' ≠ hIdx ∨ activeCur hIdx s' ≠ true := by
            by_cases h1 : h' = hIdx
            · right; intro hc; exact hon ⟨h1, hc⟩
            · left; exact h1
          have hdrift := typeB_offTarget_drift_le p M htr hj_lt hph h' s' hoff
          have hsp := vecSpan_add_le_l2 hA1 (thetaAt p M tr j h' s')
            (fun a => thetaAt p M tr (j + 1) h' s' a - thetaAt p M tr j h' s' a)
          have hrew : (fun a => thetaAt p M tr j h' s' a +
              (thetaAt p M tr (j + 1) h' s' a - thetaAt p M tr j h' s' a)) =
              thetaAt p M tr (j + 1) h' s' := by funext a; ring
          rw [hrew] at hsp
          push_cast; linarith
  have hk_bd := hstep_inv k hk h s
  have hkK : (k : ℝ) ≤ (p.K_max : ℝ) := by exact_mod_cast le_trans hk htr.2.2.2.1
  have htc : ((stateAt p M tr k).typeC_count : ℝ) ≤ (H : ℝ) * (S : ℝ) := by
    exact_mod_cast evalState_typeC_count_le p M.start (stripReturns (tr.take k))
  have hspan_theta : vecSpan hA1 (thetaAt p M tr k h s) ≤ p.L + 1 / 10 := by
    have h1 : 2 * (k : ℝ) * p.nu ≤ 2 * (p.K_max : ℝ) * p.nu :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkK (by norm_num)) (le_of_lt p.nu_pos)
    have h2 : 2 * Real.sqrt 2 * (H : ℝ) * ((stateAt p M tr k).typeC_count : ℝ) * p.eta_probe ≤
        2 * Real.sqrt 2 * (H : ℝ) ^ 2 * (S : ℝ) * p.eta_probe := by
      have hfac : (0 : ℝ) ≤ 2 * Real.sqrt 2 * (H : ℝ) := by have := p.H_pos; positivity
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htc hfac) (le_of_lt p.eta_probe_pos)
      linarith
    linarith [hk_bd, h1, h2, p.total_span_growth_le_tenth]
  refine ⟨hspan_theta, ?_⟩
  have hsp_hat := vecSpan_add_le_l2 hA1 (thetaAt p M tr k h s)
    (fun a => (stateAt p M tr k).shadow h s a - thetaAt p M tr k h s a)
  have hrew : (fun a => thetaAt p M tr k h s a +
      ((stateAt p M tr k).shadow h s a - thetaAt p M tr k h s a)) =
      (stateAt p M tr k).shadow h s := by funext a; ring
  rw [hrew] at hsp_hat
  have htr_k : l2Norm (fun a => (stateAt p M tr k).shadow h s a - thetaAt p M tr k h s a) ≤ p.eps_theta := by
    rw [l2Norm_sub_comm]
    exact shadow_tracking_on_E_good p M htr hk h s
  linarith [hsp_hat, htr_k, hspan_theta, p.eps_theta_le_fortieth]

-- Lemma 6(3): Global shadow-softmax probability floor >= gamma_min on E_good
theorem prob_floor_on_E_good {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k : ℕ} (hk : k ≤ tr.length) (h : Fin H) (s : Fin S) (a : Fin A) :
    p.gamma_min ≤ softmax ((stateAt p M tr k).shadow h s) a := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hsp := (span_invariant_on_E_good p M htr hk h s).2
  have hlb := softmax_ge_inv_card_exp_neg_span hA1 ((stateAt p M tr k).shadow h s) a
  have hexp : Real.exp (-(p.L + 1 / 5)) ≤ Real.exp (-vecSpan hA1 ((stateAt p M tr k).shadow h s)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    p.gamma_min ≤ (1 / (A : ℝ)) * Real.exp (-(p.L + 1 / 5)) := p.prob_floor_gt_gamma_min
    _ ≤ (1 / (A : ℝ)) * Real.exp (-vecSpan hA1 ((stateAt p M tr k).shadow h s)) :=
      mul_le_mul_of_nonneg_left hexp (by have := p.A_pos; positivity)
    _ ≤ softmax ((stateAt p M tr k).shadow h s) a := hlb

-- Section 16: Lemma 7 (Steer Block Execution and Accuracy on E_good)

lemma H2M_nu_le_eighth_delta_reach {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) :
    (H : ℝ) ^ 2 * (p.M_steer : ℝ) * p.nu ≤ p.delta_reach / 8 := by
  rw [p.nu_eq]; unfold AlgoParams.nu_max
  have hHM : (H : ℝ) * (p.M_steer : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_gt_HM
  have hH := p.H_pos
  have hK : (0 : ℝ) < (p.K_max : ℝ) := by exact_mod_cast p.K_max_pos
  have hkr := p.kappa_lt_eighth_reach
  have hk := p.kappa_pos
  have hrew : (H : ℝ) ^ 2 * (p.M_steer : ℝ) * ((3 / 4) * (p.kappa / (40 * (H : ℝ) * (p.K_max : ℝ)))) =
      ((H : ℝ) * (p.M_steer : ℝ) / (p.K_max : ℝ)) * (3 * p.kappa / 160) := by
    field_simp; ring
  rw [hrew]
  have hrat : (H : ℝ) * (p.M_steer : ℝ) / (p.K_max : ℝ) ≤ 1 := (div_le_one hK).mpr (le_of_lt hHM)
  calc
    ((H : ℝ) * (p.M_steer : ℝ) / (p.K_max : ℝ)) * (3 * p.kappa / 160)
        ≤ 1 * (3 * p.kappa / 160) := mul_le_mul_of_nonneg_right hrat (by positivity)
    _ ≤ p.delta_reach / 8 := by linarith

-- Continuation phase after Steer finishes all H stages
def steerNextPhase {S A H : ℕ} : SteerCaller S A H → AlgoPhase S A H
  | .explore round _ => .exploreRollout round
  | .backInd idx h s => .backIndMeas0 idx h s
  | .final => .done

-- Stage-level execution inside Steer: starting at steerOcc caller target hIdx activePrev,
-- 1 + M_steer batches execute cleanly and advance to the next stage (or caller continuation).
lemma steerStage_exec {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {kOcc : ℕ} (hkOcc : kOcc ≤ tr.length)
    {caller : SteerCaller S A H} {target : MarkovPolicy S A H}
    {hIdx : Fin H} {activePrev : Fin H → Fin S → Bool}
    (hph0 : (stateAt p M tr kOcc).phase = .steerOcc caller target hIdx activePrev) :
    ∃ (hkLt : kOcc < tr.length),
      let activeCur : Fin H → Fin S → Bool := fun h s =>
        if h = hIdx then decide ((3 / 4 : ℝ) * p.delta_reach ≤ empOcc hIdx (stripBatch (tr[kOcc]'hkLt)) s)
        else activePrev h s
      kOcc + 1 + p.M_steer ≤ tr.length ∧
      thetaAt p M tr (kOcc + 1) = thetaAt p M tr kOcc ∧
      (∀ t : ℕ, t < p.M_steer →
        (stateAt p M tr (kOcc + 1 + t)).phase = .steerStep caller target hIdx activeCur t) ∧
      (stateAt p M tr (kOcc + 1 + p.M_steer)).phase =
        (if hlt : hIdx.1 + 1 < H then
          .steerOcc caller target ⟨hIdx.1 + 1, hlt⟩ activeCur
         else steerNextPhase caller) ∧
      (stateAt p M tr (kOcc + 1 + p.M_steer)).transBuf = (stateAt p M tr kOcc).transBuf ∧
      (stateAt p M tr (kOcc + 1 + p.M_steer)).frozenBuf = (stateAt p M tr kOcc).frozenBuf ∧
      (stateAt p M tr (kOcc + 1 + p.M_steer)).reachSet = (stateAt p M tr kOcc).reachSet ∧
      (stateAt p M tr (kOcc + 1 + p.M_steer)).coverPol = (stateAt p M tr kOcc).coverPol ∧
      (stateAt p M tr (kOcc + 1 + p.M_steer)).piHat = (stateAt p M tr kOcc).piHat ∧
      (stateAt p M tr (kOcc + 1 + p.M_steer)).typeC_count = (stateAt p M tr kOcc).typeC_count := by
  have hkLt : kOcc < tr.length :=
    lt_length_of_phase_ne_done p M htr hkOcc (by rw [hph0]; intro hc; cases hc)
  refine ⟨hkLt, ?_⟩
  dsimp only
  set activeCur : Fin H → Fin S → Bool := fun h s =>
    if h = hIdx then decide ((3 / 4 : ℝ) * p.delta_reach ≤ empOcc hIdx (stripBatch (tr[kOcc]'hkLt)) s)
    else activePrev h s
  have hdec0 : decideState p (stateAt p M tr kOcc) = .run (fun _ _ _ => 0) 0 p.B_occ := by
    unfold decideState; rw [hph0]
  have hth1 : thetaAt p M tr (kOcc + 1) = thetaAt p M tr kOcc := by
    rw [thetaAt_succ p M tr hkLt, hdec0]; funext h s a; simp [reinforceBatchUpdate]
  have hst1_eq : stateAt p M tr (kOcc + 1) =
      { stateAt p M tr kOcc with
        phase := .steerStep caller target hIdx activeCur 0
        shadow := shadowBatchUpdate (stateAt p M tr kOcc).shadow (fun _ _ _ => 0) 0
          (stripBatch (tr[kOcc]'hkLt))
        batch_count := (stateAt p M tr kOcc).batch_count + 1 } := by
    rw [stateAt_succ p M tr hkLt]; unfold stepState; rw [hdec0, hph0]
  have hloop : ∀ t : ℕ, t ≤ p.M_steer →
      kOcc + 1 + t ≤ tr.length ∧
      (t < p.M_steer → (stateAt p M tr (kOcc + 1 + t)).phase = .steerStep caller target hIdx activeCur t) ∧
      (t = p.M_steer → (stateAt p M tr (kOcc + 1 + t)).phase =
        if hlt : hIdx.1 + 1 < H then .steerOcc caller target ⟨hIdx.1 + 1, hlt⟩ activeCur
        else steerNextPhase caller) ∧
      (stateAt p M tr (kOcc + 1 + t)).transBuf = (stateAt p M tr kOcc).transBuf ∧
      (stateAt p M tr (kOcc + 1 + t)).frozenBuf = (stateAt p M tr kOcc).frozenBuf ∧
      (stateAt p M tr (kOcc + 1 + t)).reachSet = (stateAt p M tr kOcc).reachSet ∧
      (stateAt p M tr (kOcc + 1 + t)).coverPol = (stateAt p M tr kOcc).coverPol ∧
      (stateAt p M tr (kOcc + 1 + t)).piHat = (stateAt p M tr kOcc).piHat ∧
      (stateAt p M tr (kOcc + 1 + t)).typeC_count = (stateAt p M tr kOcc).typeC_count := by
    intro t
    induction t with
    | zero =>
      intro _
      have hMpos := p.M_steer_pos
      refine ⟨by omega, fun _ => by rw [add_zero, hst1_eq], fun h0 => by omega,
        by rw [add_zero, hst1_eq], by rw [add_zero, hst1_eq], by rw [add_zero, hst1_eq],
        by rw [add_zero, hst1_eq], by rw [add_zero, hst1_eq], by rw [add_zero, hst1_eq]⟩
    | succ t ih =>
      intro ht
      have ht_lt : t < p.M_steer := by omega
      have hih := ih (Nat.le_of_lt ht_lt)
      have hph_t : (stateAt p M tr (kOcc + 1 + t)).phase = .steerStep caller target hIdx activeCur t :=
        hih.2.1 ht_lt
      have hk_t_lt : kOcc + 1 + t < tr.length :=
        lt_length_of_phase_ne_done p M htr hih.1 (by rw [hph_t]; intro hc; cases hc)
      have hdec_t : ∃ b η B, decideState p (stateAt p M tr (kOcc + 1 + t)) = .run b η B := by
        unfold decideState; rw [hph_t]; exact ⟨_, _, _, rfl⟩
      rcases hdec_t with ⟨b, η, B, hdec_t⟩
      have hstep_t := stateAt_succ p M tr hk_t_lt
      rw [show kOcc + 1 + (t + 1) = kOcc + 1 + t + 1 by omega, hstep_t]
      unfold stepState
      rw [hdec_t, hph_t]
      dsimp only
      by_cases hlt1 : t + 1 < p.M_steer
      · rw [if_pos hlt1]
        exact ⟨by omega, fun _ => rfl, fun hEq => by omega,
          hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1,
          hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2⟩
      · rw [if_neg hlt1]
        by_cases hHlt : hIdx.1 + 1 < H
        · rw [dif_pos hHlt]
          exact ⟨by omega, fun hlt2 => (hlt1 hlt2).elim, fun _ => by rw [dif_pos hHlt],
            hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1,
            hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2⟩
        · rw [dif_neg hHlt]
          cases caller with
          | explore r piExp =>
            exact ⟨by omega, fun hlt2 => (hlt1 hlt2).elim, fun _ => by rw [dif_neg hHlt]; rfl,
              hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1,
              hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2⟩
          | backInd idx h s =>
            exact ⟨by omega, fun hlt2 => (hlt1 hlt2).elim, fun _ => by rw [dif_neg hHlt]; rfl,
              hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1,
              hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2⟩
          | final =>
            exact ⟨by omega, fun hlt2 => (hlt1 hlt2).elim, fun _ => by rw [dif_neg hHlt]; rfl,
              hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1,
              hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2⟩
  have hfin := hloop p.M_steer le_rfl
  exact ⟨hfin.1, hth1, fun t ht => (hloop t (Nat.le_of_lt ht)).2.1 ht, hfin.2.2.1 rfl,
    hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.1, hfin.2.2.2.2.2.2.1,
    hfin.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2⟩

-- Full Steer execution across all H stages (k0 -> k0 + H * (M_steer + 1))
lemma steerBlock_exec {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k0 : ℕ} (hk0 : k0 ≤ tr.length)
    {caller : SteerCaller S A H} {target : MarkovPolicy S A H} {activeInit : Fin H → Fin S → Bool}
    (hph0 : (stateAt p M tr k0).phase = .steerOcc caller target ⟨0, p.hH⟩ activeInit) :
    let kEnd := k0 + H * (p.M_steer + 1)
    kEnd ≤ tr.length ∧
    (∃ activeFinal : Fin H → Fin S → Bool,
      (∀ (h : Fin H),
        let kOcc := k0 + h.1 * (p.M_steer + 1)
        ∃ (hkOcc : kOcc < tr.length),
          (∃ actPrev, (stateAt p M tr kOcc).phase = .steerOcc caller target h actPrev) ∧
          thetaAt p M tr (kOcc + 1) = thetaAt p M tr kOcc ∧
          (∀ s : Fin S, activeFinal h s =
            decide ((3 / 4 : ℝ) * p.delta_reach ≤ empOcc h (stripBatch (tr[kOcc]'hkOcc)) s)) ∧
          (∀ t : ℕ, t < p.M_steer →
            ∃ actCur, (stateAt p M tr (kOcc + 1 + t)).phase = .steerStep caller target h actCur t ∧
              actCur h = activeFinal h)) ∧
      (stateAt p M tr kEnd).phase = steerNextPhase caller ∧
      (stateAt p M tr kEnd).transBuf = (stateAt p M tr k0).transBuf ∧
      (stateAt p M tr kEnd).frozenBuf = (stateAt p M tr k0).frozenBuf ∧
      (stateAt p M tr kEnd).reachSet = (stateAt p M tr k0).reachSet ∧
      (stateAt p M tr kEnd).coverPol = (stateAt p M tr k0).coverPol ∧
      (stateAt p M tr kEnd).piHat = (stateAt p M tr k0).piHat ∧
      (stateAt p M tr kEnd).typeC_count = (stateAt p M tr k0).typeC_count) := by
  have hprefix : ∀ (j : ℕ), j ≤ H →
      k0 + j * (p.M_steer + 1) ≤ tr.length ∧
      ∃ active_j : Fin H → Fin S → Bool,
        (∀ (h : Fin H), h.1 < j →
          let kOcc := k0 + h.1 * (p.M_steer + 1)
          ∃ (hkOcc : kOcc < tr.length),
            (∃ actPrev, (stateAt p M tr kOcc).phase = .steerOcc caller target h actPrev) ∧
            thetaAt p M tr (kOcc + 1) = thetaAt p M tr kOcc ∧
            (∀ s : Fin S, active_j h s =
              decide ((3 / 4 : ℝ) * p.delta_reach ≤ empOcc h (stripBatch (tr[kOcc]'hkOcc)) s)) ∧
            (∀ t : ℕ, t < p.M_steer →
              ∃ actCur, (stateAt p M tr (kOcc + 1 + t)).phase = .steerStep caller target h actCur t ∧
                actCur h = active_j h)) ∧
        (stateAt p M tr (k0 + j * (p.M_steer + 1))).phase =
          (if hlt : j < H then .steerOcc caller target ⟨j, hlt⟩ active_j
           else steerNextPhase caller) ∧
        (stateAt p M tr (k0 + j * (p.M_steer + 1))).transBuf = (stateAt p M tr k0).transBuf ∧
        (stateAt p M tr (k0 + j * (p.M_steer + 1))).frozenBuf = (stateAt p M tr k0).frozenBuf ∧
        (stateAt p M tr (k0 + j * (p.M_steer + 1))).reachSet = (stateAt p M tr k0).reachSet ∧
        (stateAt p M tr (k0 + j * (p.M_steer + 1))).coverPol = (stateAt p M tr k0).coverPol ∧
        (stateAt p M tr (k0 + j * (p.M_steer + 1))).piHat = (stateAt p M tr k0).piHat ∧
        (stateAt p M tr (k0 + j * (p.M_steer + 1))).typeC_count = (stateAt p M tr k0).typeC_count := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simpa using hk0, activeInit, fun h hh => by omega, ?_,
        by simp, by simp, by simp, by simp, by simp, by simp⟩
      simp only [zero_mul, add_zero]
      rw [dif_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one p.hH)]
      exact hph0
    | succ j ih =>
      intro hj
      have hj_lt : j < H := by omega
      rcases ih (Nat.le_of_lt hj_lt) with ⟨hkj, active_j, hstages, hph_j, htb, hfb, hrs, hcp, hphat, htc⟩
      rw [dif_pos hj_lt] at hph_j
      rcases steerStage_exec p M htr hkj hph_j with
        ⟨hkOcc_lt, hlen_next, hth1, hsteps, hph_next, htb1, hfb1, hrs1, hcp1, hphat1, htc1⟩
      have hidx_eq : k0 + (j + 1) * (p.M_steer + 1) = k0 + j * (p.M_steer + 1) + 1 + p.M_steer := by ring
      rw [hidx_eq]
      let active_next : Fin H → Fin S → Bool := fun h s =>
        if h = ⟨j, hj_lt⟩ then
          decide ((3 / 4 : ℝ) * p.delta_reach ≤ empOcc ⟨j, hj_lt⟩ (stripBatch (tr[k0 + j * (p.M_steer + 1)]'hkOcc_lt)) s)
        else active_j h s
      refine ⟨hlen_next, active_next, fun h hh => ?_, hph_next,
        htb1.trans htb, hfb1.trans hfb, hrs1.trans hrs, hcp1.trans hcp, hphat1.trans hphat, htc1.trans htc⟩
      by_cases hhj : h.1 = j
      · have hEq : h = ⟨j, hj_lt⟩ := Fin.ext hhj
        subst hEq
        refine ⟨hkOcc_lt, ⟨active_j, hph_j⟩, hth1, fun s => by simp [active_next], fun t ht => ?_⟩
        exact ⟨active_next, hsteps t ht, rfl⟩
      · have hlt_j : h.1 < j := by omega
        have hne : h ≠ ⟨j, hj_lt⟩ := fun hc => hhj (congrArg Fin.val hc)
        rcases hstages h hlt_j with ⟨hkO, hocc, hthO, hactO, hstO⟩
        refine ⟨hkO, hocc, hthO, fun s => ?_, fun t ht => ?_⟩
        · simp [active_next, hne, hactO s]
        · rcases hstO t ht with ⟨actCur, hst_ph, hst_eq⟩
          refine ⟨actCur, hst_ph, ?_⟩
          funext s; rw [hst_eq]; simp [active_next, hne]
  rcases hprefix H le_rfl with ⟨hkEnd, activeFinal, hstages, hphEnd, htb, hfb, hrs, hcp, hphat, htc⟩
  rw [dif_neg (lt_irrefl H)] at hphEnd
  exact ⟨hkEnd, activeFinal, fun h => hstages h h.2, hphEnd, htb, hfb, hrs, hcp, hphat, htc⟩

-- Drift across off-target batches within a Steer stage (at most t * nu)
lemma steer_stage_offTarget_drift {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {kOcc : ℕ} {caller : SteerCaller S A H} {target : MarkovPolicy S A H}
    {hIdx : Fin H}
    (hkEnd : kOcc + 1 + p.M_steer ≤ tr.length)
    (hsteps : ∀ t : ℕ, t < p.M_steer →
      ∃ actCur, (stateAt p M tr (kOcc + 1 + t)).phase = .steerStep caller target hIdx actCur t)
    {h : Fin H} (hne : h ≠ hIdx) (s : Fin S) :
    ∀ t : ℕ, t ≤ p.M_steer →
      l2Norm (fun a => thetaAt p M tr (kOcc + 1 + t) h s a - thetaAt p M tr (kOcc + 1) h s a) ≤
        (t : ℝ) * p.nu := by
  intro t
  induction t with
  | zero => intro _; simp [l2Norm_zero]
  | succ t ih =>
    intro ht
    have ht_lt : t < p.M_steer := by omega
    have hih := ih (Nat.le_of_lt ht_lt)
    rcases hsteps t ht_lt with ⟨actCur, hph_t⟩
    have hkt_lt : kOcc + 1 + t < tr.length := by omega
    have hstep := typeB_offTarget_drift_le p M htr hkt_lt hph_t h s (Or.inl hne)
    have htri := l2Norm_add_le
      (fun a => thetaAt p M tr (kOcc + 1 + t + 1) h s a - thetaAt p M tr (kOcc + 1 + t) h s a)
      (fun a => thetaAt p M tr (kOcc + 1 + t) h s a - thetaAt p M tr (kOcc + 1) h s a)
    have hrew : (fun a =>
        (thetaAt p M tr (kOcc + 1 + t + 1) h s a - thetaAt p M tr (kOcc + 1 + t) h s a) +
        (thetaAt p M tr (kOcc + 1 + t) h s a - thetaAt p M tr (kOcc + 1) h s a)) =
        fun a => thetaAt p M tr (kOcc + 1 + (t + 1)) h s a - thetaAt p M tr (kOcc + 1) h s a := by
      funext a; rw [show kOcc + 1 + (t + 1) = kOcc + 1 + t + 1 by omega]; ring
    rw [hrew] at htri
    push_cast; linarith

-- Drift across multiple off-target stages [j1, j2) within Steer (at most (j2 - j1) * M_steer * nu)
lemma steer_multiStage_offTarget_drift {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k0 : ℕ} {caller : SteerCaller S A H} {target : MarkovPolicy S A H}
    (hkEnd : k0 + H * (p.M_steer + 1) ≤ tr.length)
    (hstages : ∀ (h' : Fin H),
      thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1) + 1) = thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1)) ∧
      (∀ t : ℕ, t < p.M_steer →
        ∃ actCur, (stateAt p M tr (k0 + h'.1 * (p.M_steer + 1) + 1 + t)).phase =
          .steerStep caller target h' actCur t))
    {j1 : ℕ} {h : Fin H} (hh : h.1 < j1) (s : Fin S) :
    ∀ j2 : ℕ, j1 ≤ j2 → j2 ≤ H →
      l2Norm (fun a =>
        thetaAt p M tr (k0 + j2 * (p.M_steer + 1)) h s a -
        thetaAt p M tr (k0 + j1 * (p.M_steer + 1)) h s a) ≤
        ((j2 - j1 : ℕ) : ℝ) * (p.M_steer : ℝ) * p.nu := by
  intro j2 hj12 hj2H
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj12
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [l2Norm_zero]
  | succ d ih =>
    have hj_lt : j1 + d < H := by omega
    have hih := ih (by omega) (by omega)
    let h' : Fin H := ⟨j1 + d, hj_lt⟩
    have hne : h ≠ h' := fun hc => by have := congrArg Fin.val hc; dsimp [h'] at this; omega
    have hk_bound : k0 + h'.1 * (p.M_steer + 1) + 1 + p.M_steer ≤ tr.length := by
      have hmul : (j1 + d + 1) * (p.M_steer + 1) ≤ H * (p.M_steer + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp [h']; nlinarith
    have h1 := steer_stage_offTarget_drift p M htr hk_bound (hstages h').2 hne s p.M_steer le_rfl
    have hocc_eq := (hstages h').1
    rw [hocc_eq] at h1
    have hidx : k0 + (j1 + (d + 1)) * (p.M_steer + 1) = k0 + h'.1 * (p.M_steer + 1) + 1 + p.M_steer := by
      dsimp [h']; ring
    have hidx_prev : k0 + (j1 + d) * (p.M_steer + 1) = k0 + h'.1 * (p.M_steer + 1) := rfl
    have htri := l2Norm_add_le
      (fun a => thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1) + 1 + p.M_steer) h s a -
        thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1)) h s a)
      (fun a => thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1)) h s a -
        thetaAt p M tr (k0 + j1 * (p.M_steer + 1)) h s a)
    have hrew : (fun a =>
        (thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1) + 1 + p.M_steer) h s a -
          thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1)) h s a) +
        (thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1)) h s a -
          thetaAt p M tr (k0 + j1 * (p.M_steer + 1)) h s a)) =
        fun a => thetaAt p M tr (k0 + (j1 + (d + 1)) * (p.M_steer + 1)) h s a -
          thetaAt p M tr (k0 + j1 * (p.M_steer + 1)) h s a := by
      funext a; rw [hidx]; ring
    rw [hrew] at htri
    push_cast; linarith

-- Lemma 7: Full Correctness of Steer (Parts 1, 2, 3) on E_good
theorem steerBlock_accuracy {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k0 : ℕ} (hk0 : k0 ≤ tr.length)
    {caller : SteerCaller S A H} {target : MarkovPolicy S A H} {activeInit : Fin H → Fin S → Bool}
    (hph0 : (stateAt p M tr k0).phase = .steerOcc caller target ⟨0, p.hH⟩ activeInit) :
    let kEnd := k0 + H * (p.M_steer + 1)
    kEnd ≤ tr.length ∧
    (∃ activeFinal : Fin H → Fin S → Bool,
      (∀ (h : Fin H) (s : Fin S), activeFinal h s = true →
        l2Norm (fun a => thetaAt p M tr kEnd h s a - targetLogits target h s a) ≤ 2 * p.delta_target) ∧
      trajTV M (policyAt p M tr kEnd) target ≤ p.eps_steer ∧
      (∀ (h : Fin H) (s : Fin S), (9 / 4 : ℝ) * p.delta_esc ≤ stateOcc M target h s →
        activeFinal h s = true ∧ 2 * p.delta_esc ≤ stateOcc M (policyAt p M tr kEnd) h s) ∧
      (stateAt p M tr kEnd).phase = steerNextPhase caller ∧
      (stateAt p M tr kEnd).transBuf = (stateAt p M tr k0).transBuf ∧
      (stateAt p M tr kEnd).frozenBuf = (stateAt p M tr k0).frozenBuf ∧
      (stateAt p M tr kEnd).reachSet = (stateAt p M tr k0).reachSet ∧
      (stateAt p M tr kEnd).coverPol = (stateAt p M tr k0).coverPol ∧
      (stateAt p M tr kEnd).piHat = (stateAt p M tr k0).piHat ∧
      (stateAt p M tr kEnd).typeC_count = (stateAt p M tr k0).typeC_count) := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  rcases steerBlock_exec p M htr hk0 hph0 with
    ⟨hkEnd, activeFinal, hstages, hphEnd, htb, hfb, hrs, hcp, hphat, htc⟩
  have hgt : GoodTarget p target := by
    have h1 := evalState_phaseGoodTarget p M.start (stripReturns (tr.take k0))
    change PhaseGoodTarget p (stateAt p M tr k0).phase at h1
    rw [hph0] at h1; exact h1
  have htar_pos : ∀ h s a, 0 < target h s a :=
    fun h s a => lt_of_lt_of_le p.gamma_pos (hgt.2 h s a).1
  have hstages_simple : ∀ (h' : Fin H),
      thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1) + 1) = thetaAt p M tr (k0 + h'.1 * (p.M_steer + 1)) ∧
      (∀ t : ℕ, t < p.M_steer →
        ∃ actCur, (stateAt p M tr (k0 + h'.1 * (p.M_steer + 1) + 1 + t)).phase =
          .steerStep caller target h' actCur t) := by
    intro h'
    rcases hstages h' with ⟨_, _, hth1, _, hst⟩
    exact ⟨hth1, fun t ht => by rcases hst t ht with ⟨actCur, h1, _⟩; exact ⟨actCur, h1⟩⟩
  -- Part 1: Convergence on activeFinal h s (Steps 1, 2, 3 of draft.md Lemma 7)
  have hPart1 : ∀ (h : Fin H) (s : Fin S), activeFinal h s = true →
      l2Norm (fun a => thetaAt p M tr (k0 + H * (p.M_steer + 1)) h s a - targetLogits target h s a) ≤
        2 * p.delta_target := by
    intro hStar s hact
    rcases hstages hStar with ⟨hkOcc_lt, ⟨actPrev, hphOcc⟩, hth1, hactDef, hsteps⟩
    set kOcc := k0 + hStar.1 * (p.M_steer + 1)
    have hkStageEnd : kOcc + 1 + p.M_steer ≤ tr.length := by
      have hmul : (hStar.1 + 1) * (p.M_steer + 1) ≤ H * (p.M_steer + 1) :=
        Nat.mul_le_mul_right _ hStar.2
      dsimp [kOcc]; nlinarith
    -- Step 1: Occupancy stability during stage hStar: d_hStar(s) >= (3/8) * delta_reach
    have hocc_kOcc : p.delta_reach / 2 ≤ stateOcc M (policyAt p M tr kOcc) hStar s := by
      have h1 := E_good_occ_at_k p M htr hkOcc_lt hphOcc s
      have hemp : (3 / 4 : ℝ) * p.delta_reach ≤ empOcc hStar (stripBatch (tr[kOcc]'hkOcc_lt)) s := by
        have ha := hactDef s; rw [hact] at ha; simpa using ha.symm
      rw [abs_le] at h1
      linarith
    have hocc_t : ∀ t : ℕ, t ≤ p.M_steer →
        (3 / 8 : ℝ) * p.delta_reach ≤ stateOcc M (policyAt p M tr (kOcc + 1 + t)) hStar s := by
      intro t ht
      have htv : prefixTV M (policyAt p M tr (kOcc + 1 + t)) (policyAt p M tr kOcc)
          hStar.1 (Nat.le_of_lt hStar.2) ≤ p.delta_reach / 8 := by
        have hle := prefixTV_le_sum M
          (softmaxPolicy_valid hA1 (thetaAt p M tr (kOcc + 1 + t)))
          (softmaxPolicy_valid hA1 (thetaAt p M tr kOcc))
          hStar.1 (Nat.le_of_lt hStar.2)
        have hsum_bd : ∑ h' : Fin H, (if h'.1 < hStar.1 then
            ∑ s' : Fin S, stateOcc M (policyAt p M tr (kOcc + 1 + t)) h' s' *
              actionTV (policyAt p M tr (kOcc + 1 + t) h' s') (policyAt p M tr kOcc h' s') else 0) ≤
            (H : ℝ) ^ 2 * (p.M_steer : ℝ) * p.nu := by
          calc
            _ ≤ ∑ _h' : Fin H, (p.M_steer : ℝ) * p.nu := by
              apply Finset.sum_le_sum; intro h' _
              split_ifs with hlt
              · have hne : h' ≠ hStar := fun hc => by have := congrArg Fin.val hc; omega
                calc
                  ∑ s' : Fin S, stateOcc M (policyAt p M tr (kOcc + 1 + t)) h' s' *
                      actionTV (policyAt p M tr (kOcc + 1 + t) h' s') (policyAt p M tr kOcc h' s')
                      ≤ ∑ s' : Fin S, stateOcc M (policyAt p M tr (kOcc + 1 + t)) h' s' *
                          ((p.M_steer : ℝ) * p.nu) := by
                    apply Finset.sum_le_sum; intro s' _
                    refine mul_le_mul_of_nonneg_left ?_ (stateOcc_nonneg M (softmaxPolicy_valid hA1 _) h' s')
                    have hdrift := steer_stage_offTarget_drift p M htr hkStageEnd
                      (hstages_simple hStar).2 hne s' t ht
                    rw [hth1] at hdrift
                    have hatv : actionTV (policyAt p M tr (kOcc + 1 + t) h' s') (policyAt p M tr kOcc h' s') ≤
                        l2Norm (fun a => thetaAt p M tr (kOcc + 1 + t) h' s' a - thetaAt p M tr kOcc h' s' a) :=
                      le_trans (actionTV_le_l1Norm _ _) (softmax_l1_le_l2 hA1 _ _)
                    have htM : (t : ℝ) * p.nu ≤ (p.M_steer : ℝ) * p.nu :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (le_of_lt p.nu_pos)
                    linarith
                  _ = (p.M_steer : ℝ) * p.nu := by
                    dsimp only [policyAt]
                    rw [← Finset.sum_mul, stateOcc_sum_one M (softmaxPolicy_valid hA1 _), one_mul]
              · have := p.nu_pos; positivity
            _ = (H : ℝ) * ((p.M_steer : ℝ) * p.nu) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (H : ℝ) ^ 2 * (p.M_steer : ℝ) * p.nu := by
              have hH1 := p.H_ge_one
              have hnn : 0 ≤ (H : ℝ) * (p.M_steer : ℝ) * p.nu := by have := p.nu_pos; positivity
              nlinarith
        exact le_trans hle (le_trans hsum_bd (H2M_nu_le_eighth_delta_reach p))
      have hdiff : |stateOcc M (policyAt p M tr (kOcc + 1 + t)) hStar s -
          stateOcc M (policyAt p M tr kOcc) hStar s| ≤
          prefixTV M (policyAt p M tr (kOcc + 1 + t)) (policyAt p M tr kOcc)
            hStar.1 (Nat.le_of_lt hStar.2) :=
        stateOcc_sub_le_prefixTV M
          (softmaxPolicy_valid hA1 (thetaAt p M tr (kOcc + 1 + t)))
          (softmaxPolicy_valid hA1 (thetaAt p M tr kOcc)) hStar s
      rw [abs_le] at hdiff
      linarith [hdiff.1, htv, hocc_kOcc]
    -- Step 2: Convergence of u(t) = targetLogits - theta(kOcc + 1 + t)
    let u : ℕ → Fin A → ℝ := fun t a => targetLogits target hStar s a - thetaAt p M tr (kOcc + 1 + t) hStar s a
    have hu_step_gen : ∀ t : ℕ, t < p.M_steer →
        l2Norm (u (t + 1)) ≤ l2Norm (u t) + p.nu ∧
        (p.delta_target ≤ l2Norm (u t) → l2Norm (u (t + 1)) ≤ l2Norm (u t) - p.kappa / 2) := by
      intro t ht
      rcases hsteps t ht with ⟨actCur, hph_t, hact_eq⟩
      have hkt_lt : kOcc + 1 + t < tr.length := by omega
      have hact_s : actCur hStar s = true := by rw [hact_eq]; exact hact
      have hupd := typeB_onTarget_update p M htr hkt_lt hph_t s hact_s
      set lam := stateOcc M (policyAt p M tr (kOcc + 1 + t)) hStar s *
        laserBeta hA1 (targetLogits target hStar s) ((stateAt p M tr (kOcc + 1 + t)).shadow hStar s)
      have hlam0 := hupd.1.1
      have hlam1 := hupd.1.2
      have hrew_u : u (t + 1) = fun a =>
          (1 - lam) * u t a -
            (thetaAt p M tr (kOcc + 1 + t + 1) hStar s a -
              ((1 - lam) * thetaAt p M tr (kOcc + 1 + t) hStar s a +
                lam * targetLogits target hStar s a)) := by
        funext a; dsimp only [u]; rw [show kOcc + 1 + (t + 1) = kOcc + 1 + t + 1 by omega]; ring
      have hrec : l2Norm (u (t + 1)) ≤ (1 - lam) * l2Norm (u t) + p.nu := by
        rw [hrew_u]
        have h1 := l2Norm_sub_le (fun a => (1 - lam) * u t a)
          (fun a => thetaAt p M tr (kOcc + 1 + t + 1) hStar s a -
            ((1 - lam) * thetaAt p M tr (kOcc + 1 + t) hStar s a + lam * targetLogits target hStar s a))
        rw [l2Norm_smul, abs_of_nonneg (by linarith)] at h1
        linarith [h1, hupd.2]
      refine ⟨by nlinarith [l2Norm_nonneg (u t)], fun hge => ?_⟩
      -- Lower bound lam * l2Norm (u t) >= kappa
      let uhat : Fin A → ℝ := fun a =>
        targetLogits target hStar s a - (stateAt p M tr (kOcc + 1 + t)).shadow hStar s a
      have htrack := shadow_tracking_on_E_good p M htr (Nat.le_of_lt hkt_lt) hStar s
      have huhat_decomp : uhat = fun a => u t a +
          (thetaAt p M tr (kOcc + 1 + t) hStar s a - (stateAt p M tr (kOcc + 1 + t)).shadow hStar s a) := by
        funext a; dsimp only [uhat, u]; ring
      have huhat_le : l2Norm uhat ≤ (5 / 4 : ℝ) * l2Norm (u t) := by
        rw [huhat_decomp]
        have h1 := l2Norm_add_le (u t)
          (fun a => thetaAt p M tr (kOcc + 1 + t) hStar s a - (stateAt p M tr (kOcc + 1 + t)).shadow hStar s a)
        linarith [h1, htrack, p.eps_theta_le_quarter_delta_target]
      have huhat_ge : (3 / 4 : ℝ) * l2Norm (u t) ≤ l2Norm uhat := by
        have hrew2 : u t = fun a => uhat a -
            (thetaAt p M tr (kOcc + 1 + t) hStar s a - (stateAt p M tr (kOcc + 1 + t)).shadow hStar s a) := by
          funext a; dsimp only [uhat, u]; ring
        have h1 : l2Norm (u t) ≤ l2Norm uhat + p.eps_theta := by
          rw [hrew2]
          linarith [l2Norm_sub_le uhat
            (fun a => thetaAt p M tr (kOcc + 1 + t) hStar s a - (stateAt p M tr (kOcc + 1 + t)).shadow hStar s a), htrack]
        linarith [p.eps_theta_le_quarter_delta_target]
      have huinf_pos : 0 < linfNorm hA1 uhat := by
        have h1 := l2Norm_le_sqrt_mul_linfNorm hA1 uhat
        have h2 : 0 < l2Norm uhat := by linarith [p.delta_target_pos]
        by_contra hle0
        push_neg at hle0
        have hlinf_nn : 0 ≤ linfNorm hA1 uhat :=
          le_trans (abs_nonneg _) (Finset.le_sup' (f := fun a => |uhat a|) (Finset.mem_univ ⟨0, hA1⟩))
        have h0 : linfNorm hA1 uhat = 0 := le_antisymm hle0 hlinf_nn
        rw [h0, mul_zero] at h1
        linarith
      have huinf_le : linfNorm hA1 uhat ≤ (5 / 4 : ℝ) * l2Norm (u t) :=
        le_trans (linfNorm_le_l2Norm hA1 uhat) huhat_le
      have hpmin_ge : p.gamma_min ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA1⟩⟩)
          (softmax ((stateAt p M tr (kOcc + 1 + t)).shadow hStar s)) :=
        Finset.le_inf' _ _ (fun a _ => prob_floor_on_E_good p M htr (Nat.le_of_lt hkt_lt) hStar s a)
      have hbeta_eq : laserBeta hA1 (targetLogits target hStar s) ((stateAt p M tr (kOcc + 1 + t)).shadow hStar s) =
          min ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA1⟩⟩)
            (softmax ((stateAt p M tr (kOcc + 1 + t)).shadow hStar s))) / (2 * linfNorm hA1 uhat)) (1 / 2) := by
        unfold laserBeta
        change (if linfNorm hA1 uhat = 0 then 0 else _) = _
        rw [if_neg (ne_of_gt huinf_pos)]
      have hd_ge := hocc_t t (Nat.le_of_lt ht)
      have hlam_u : p.kappa ≤ lam * l2Norm (u t) := by
        have hlam_eq : lam = stateOcc M (policyAt p M tr (kOcc + 1 + t)) hStar s *
            min ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA1⟩⟩)
              (softmax ((stateAt p M tr (kOcc + 1 + t)).shadow hStar s))) / (2 * linfNorm hA1 uhat)) (1 / 2) := by
          dsimp only [lam]; rw [hbeta_eq]
        rw [hlam_eq]
        rcases min_cases
          ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA1⟩⟩)
            (softmax ((stateAt p M tr (kOcc + 1 + t)).shadow hStar s))) / (2 * linfNorm hA1 uhat))
          (1 / 2 : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]
          have hu_pos : 0 < l2Norm (u t) := lt_of_lt_of_le p.delta_target_pos hge
          have hfrac : p.gamma_min / (2 * ((5 / 4 : ℝ) * l2Norm (u t))) ≤
              (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA1⟩⟩)
                (softmax ((stateAt p M tr (kOcc + 1 + t)).shadow hStar s))) / (2 * linfNorm hA1 uhat) := by
            calc
              p.gamma_min / (2 * ((5 / 4 : ℝ) * l2Norm (u t)))
                  ≤ p.gamma_min / (2 * linfNorm hA1 uhat) :=
                div_le_div_of_nonneg_left (le_of_lt p.gamma_min_pos) (by positivity) (by linarith)
              _ ≤ _ := div_le_div_of_nonneg_right hpmin_ge (by positivity)
          have hmul := mul_le_mul hd_ge hfrac
            (by have := p.gamma_min_pos; positivity)
            (stateOcc_nonneg M (softmaxPolicy_valid hA1 (thetaAt p M tr (kOcc + 1 + t))) hStar s)
          have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hu_pos)
          have hsimp : (3 / 8 : ℝ) * p.delta_reach * (p.gamma_min / (2 * ((5 / 4 : ℝ) * l2Norm (u t)))) *
              l2Norm (u t) = (3 / 20 : ℝ) * p.delta_reach * p.gamma_min := by
            field_simp [ne_of_gt hu_pos]; ring
          rw [hsimp] at hmul2
          have hkappa : p.kappa ≤ (3 / 20 : ℝ) * p.delta_reach * p.gamma_min := by
            unfold AlgoParams.kappa
            have h1 : p.delta_reach * p.delta_target / 8 ≤ (3 / 20 : ℝ) * p.delta_reach * p.delta_target := by
              have hpos : 0 ≤ p.delta_reach * p.delta_target :=
                mul_nonneg (le_of_lt p.delta_reach_pos) (le_of_lt p.delta_target_pos)
              linarith only [hpos]
            have h2 : (3 / 20 : ℝ) * p.delta_reach * p.delta_target ≤ (3 / 20 : ℝ) * p.delta_reach * p.gamma_min :=
              mul_le_mul_of_nonneg_left p.delta_target_le_gamma_min
                (mul_nonneg (by norm_num) (le_of_lt p.delta_reach_pos))
            exact le_trans h1 h2
          exact le_trans hkappa hmul2
        · rw [hmin]
          have h1 : (3 / 8 : ℝ) * p.delta_reach * (1 / 2) * p.delta_target ≤
              stateOcc M (policyAt p M tr (kOcc + 1 + t)) hStar s * (1 / 2) * l2Norm (u t) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_ge (by norm_num)) hge
              (le_of_lt p.delta_target_pos)
              (mul_nonneg (stateOcc_nonneg M (softmaxPolicy_valid hA1 (thetaAt p M tr (kOcc + 1 + t))) hStar s)
                (by norm_num))
          have hkappa : p.kappa ≤ (3 / 8 : ℝ) * p.delta_reach * (1 / 2) * p.delta_target := by
            unfold AlgoParams.kappa
            have hpos : 0 ≤ p.delta_reach * p.delta_target :=
              mul_nonneg (le_of_lt p.delta_reach_pos) (le_of_lt p.delta_target_pos)
            linarith only [hpos]
          exact le_trans hkappa h1
      linarith only [hrec, hlam_u, p.nu_le_half_kappa]
    -- Forward invariance of [0, delta_target + nu]
    have hfwd : ∀ t0 : ℕ, t0 ≤ p.M_steer → l2Norm (u t0) ≤ p.delta_target + p.nu →
        ∀ t : ℕ, t0 ≤ t → t ≤ p.M_steer → l2Norm (u t) ≤ p.delta_target + p.nu := by
      intro t0 _ ht0 t ht0t htM
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht0t
      induction d with
      | zero => simpa using ht0
      | succ d ih =>
        have hih := ih (by omega) (by omega)
        have hstep := hu_step_gen (t0 + d) (by omega)
        rw [← add_assoc]
        by_cases hge : p.delta_target ≤ l2Norm (u (t0 + d))
        · have hdec := hstep.2 hge
          linarith only [hih, hdec, p.kappa_pos]
        · push_neg at hge
          linarith only [hge, hstep.1]
    -- Initial bound: l2Norm (u 0) <= sqrt A * (2 L + 1)
    have hu0 : l2Norm (u 0) ≤ Real.sqrt (A : ℝ) * (2 * p.L + 1) := by
      have hsub := l2Norm_sub_le (targetLogits target hStar s) (thetaAt p M tr (kOcc + 1) hStar s)
      have htar_l2 : l2Norm (targetLogits target hStar s) ≤ Real.sqrt (A : ℝ) * p.L :=
        le_trans (l2Norm_le_sqrt_card_mul_vecSpan hA1 (targetLogits_inOnePerp hA1 target hStar s))
          (mul_le_mul_of_nonneg_left (vecSpan_targetLogits_le hA1 p.gamma_pos hgt.2 hStar s) (Real.sqrt_nonneg _))
      have hth_perp : InOnePerp (thetaAt p M tr (kOcc + 1) hStar s) :=
        inOnePerp_currentLogits hA1 reinforceBonusRule M.start ε (tr.take (kOcc + 1)) hStar s
      have hth_l2 : l2Norm (thetaAt p M tr (kOcc + 1) hStar s) ≤ Real.sqrt (A : ℝ) * (p.L + 1 / 10) :=
        le_trans (l2Norm_le_sqrt_card_mul_vecSpan hA1 hth_perp)
          (mul_le_mul_of_nonneg_left (span_invariant_on_E_good p M htr (by omega) hStar s).1 (Real.sqrt_nonneg _))
      have hsq_nn : 0 ≤ Real.sqrt (A : ℝ) := Real.sqrt_nonneg _
      have hcomb : Real.sqrt (A : ℝ) * p.L + Real.sqrt (A : ℝ) * (p.L + 1 / 10) ≤
          Real.sqrt (A : ℝ) * (2 * p.L + 1) := by
        have hlin : p.L + (p.L + 1 / 10) ≤ 2 * p.L + 1 := by linarith only []
        have hmul := mul_le_mul_of_nonneg_left hlin hsq_nn
        linarith only [hmul]
      change l2Norm (fun a => targetLogits target hStar s a - thetaAt p M tr (kOcc + 1) hStar s a) ≤ _
      linarith only [hsub, htar_l2, hth_l2, hcomb]
    -- Existence of t0 <= M_steer hitting < delta_target
    have hex_hit : ∃ t0 : ℕ, t0 ≤ p.M_steer ∧ l2Norm (u t0) < p.delta_target := by
      by_contra hno
      push_neg at hno
      have hdec_all : ∀ t : ℕ, t ≤ p.M_steer → l2Norm (u t) ≤ l2Norm (u 0) - (t : ℝ) * (p.kappa / 2) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have hih := ih (Nat.le_of_succ_le ht)
          have hstep := (hu_step_gen t (by omega)).2 (hno t (Nat.le_of_succ_le ht))
          push_cast; linarith only [hih, hstep]
      have hM_bound : 2 * Real.sqrt (A : ℝ) * (2 * p.L + 1) / p.kappa ≤ (p.M_steer : ℝ) := Nat.le_ceil _
      have hM_mul : Real.sqrt (A : ℝ) * (2 * p.L + 1) ≤ (p.M_steer : ℝ) * (p.kappa / 2) := by
        have h1 := (div_le_iff₀ p.kappa_pos).mp hM_bound
        linarith only [h1]
      have hM := hdec_all p.M_steer le_rfl
      have hgeM := hno p.M_steer le_rfl
      linarith only [hM, hgeM, hu0, hM_mul, p.delta_target_pos]
    rcases hex_hit with ⟨t0, ht0M, hlt0⟩
    have huM : l2Norm (u p.M_steer) ≤ (3 / 2 : ℝ) * p.delta_target := by
      have h1 := hfwd t0 ht0M (by linarith only [hlt0, p.nu_pos]) p.M_steer ht0M le_rfl
      have hnu_dt : p.nu ≤ p.delta_target / 2 := by
        linarith only [p.nu_le_half_kappa, p.kappa_lt_eighth_target, p.delta_target_pos]
      linarith only [h1, hnu_dt]
    -- Step 3: Post-steering drift from stage hStar + 1 to H
    have hpost : l2Norm (fun a =>
        thetaAt p M tr (k0 + H * (p.M_steer + 1)) hStar s a -
        thetaAt p M tr (k0 + (hStar.1 + 1) * (p.M_steer + 1)) hStar s a) ≤ p.delta_target / 2 := by
      have h1 := steer_multiStage_offTarget_drift p M htr hkEnd hstages_simple
        (Nat.lt_succ_self hStar.1) s H hStar.2 le_rfl
      have hsub : ((H - (hStar.1 + 1) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H (hStar.1 + 1)
      have hmul : ((H - (hStar.1 + 1) : ℕ) : ℝ) * (p.M_steer : ℝ) * p.nu ≤
          (H : ℝ) * (p.M_steer : ℝ) * p.nu :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg _)) (le_of_lt p.nu_pos)
      exact le_trans h1 (le_trans hmul p.HM_nu_le_half_delta_target)
    have hidx_eq : k0 + (hStar.1 + 1) * (p.M_steer + 1) = kOcc + 1 + p.M_steer := by dsimp [kOcc]; ring
    have htri := l2Norm_add_le
      (fun a => thetaAt p M tr (k0 + H * (p.M_steer + 1)) hStar s a -
        thetaAt p M tr (k0 + (hStar.1 + 1) * (p.M_steer + 1)) hStar s a)
      (fun a => thetaAt p M tr (k0 + (hStar.1 + 1) * (p.M_steer + 1)) hStar s a -
        targetLogits target hStar s a)
    have hrew : (fun a =>
        (thetaAt p M tr (k0 + H * (p.M_steer + 1)) hStar s a -
          thetaAt p M tr (k0 + (hStar.1 + 1) * (p.M_steer + 1)) hStar s a) +
        (thetaAt p M tr (k0 + (hStar.1 + 1) * (p.M_steer + 1)) hStar s a -
          targetLogits target hStar s a)) =
        fun a => thetaAt p M tr (k0 + H * (p.M_steer + 1)) hStar s a -
          targetLogits target hStar s a := by funext a; ring
    rw [hrew] at htri
    have hsym : l2Norm (fun a =>
        thetaAt p M tr (k0 + (hStar.1 + 1) * (p.M_steer + 1)) hStar s a -
          targetLogits target hStar s a) = l2Norm (u p.M_steer) := by
      rw [hidx_eq, l2Norm_sub_comm]
    linarith only [htri, hpost, hsym, huM]
  -- Shared prefix-TV stability from kOcc(h) to kEnd (used in both Step 4 and Step 5)
  have hprefix_end : ∀ (h : Fin H),
      prefixTV M (policyAt p M tr (k0 + H * (p.M_steer + 1)))
        (policyAt p M tr (k0 + h.1 * (p.M_steer + 1))) h.1 (Nat.le_of_lt h.2) ≤ p.delta_reach / 4 := by
    intro h
    have hle := prefixTV_le_sum M
      (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + H * (p.M_steer + 1))))
      (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + h.1 * (p.M_steer + 1))))
      h.1 (Nat.le_of_lt h.2)
    have hsum_bd : ∑ h' : Fin H, (if h'.1 < h.1 then
        ∑ s' : Fin S, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h' s' *
          actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h' s')
            (policyAt p M tr (k0 + h.1 * (p.M_steer + 1)) h' s') else 0) ≤
        (H : ℝ) ^ 2 * (p.M_steer : ℝ) * p.nu := by
      calc
        _ ≤ ∑ _h' : Fin H, (H : ℝ) * (p.M_steer : ℝ) * p.nu := by
          apply Finset.sum_le_sum; intro h' _
          split_ifs with hlt
          · calc
              ∑ s' : Fin S, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h' s' *
                  actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h' s')
                    (policyAt p M tr (k0 + h.1 * (p.M_steer + 1)) h' s')
                  ≤ ∑ s' : Fin S, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h' s' *
                      ((H : ℝ) * (p.M_steer : ℝ) * p.nu) := by
                apply Finset.sum_le_sum; intro s' _
                refine mul_le_mul_of_nonneg_left ?_ (stateOcc_nonneg M (softmaxPolicy_valid hA1 _) h' s')
                have hdrift := steer_multiStage_offTarget_drift p M htr hkEnd hstages_simple
                  hlt s' H (Nat.le_of_lt h.2) le_rfl
                have hsub : ((H - h.1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h.1
                have hmul : ((H - h.1 : ℕ) : ℝ) * (p.M_steer : ℝ) * p.nu ≤
                    (H : ℝ) * (p.M_steer : ℝ) * p.nu :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg _)) (le_of_lt p.nu_pos)
                have hatv := le_trans (actionTV_le_l1Norm _ _)
                  (softmax_l1_le_l2 hA1 (thetaAt p M tr (k0 + h.1 * (p.M_steer + 1)) h' s')
                    (thetaAt p M tr (k0 + H * (p.M_steer + 1)) h' s'))
                exact le_trans hatv (le_trans hdrift hmul)
              _ = (H : ℝ) * (p.M_steer : ℝ) * p.nu := by
                dsimp only [policyAt]
                rw [← Finset.sum_mul, stateOcc_sum_one M (softmaxPolicy_valid hA1 _), one_mul]
          · have := p.nu_pos; positivity
        _ = (H : ℝ) ^ 2 * (p.M_steer : ℝ) * p.nu := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact le_trans hle (le_trans hsum_bd p.H2M_nu_le_quarter_delta_reach)
  -- Part 2: Trajectory TV bound <= eps_steer (Step 4 of draft.md Lemma 7)
  have hPart2 : trajTV M (policyAt p M tr (k0 + H * (p.M_steer + 1))) target ≤ p.eps_steer := by
    have htv_sum := trajTV_le_sum_occ M (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + H * (p.M_steer + 1)))) hgt.1
    have hstage_bd : ∀ h : Fin H,
        ∑ s : Fin S, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s *
          actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h s) (target h s) ≤
          ((S : ℝ) + 1) * p.delta_reach + 2 * p.delta_target := by
      intro h
      rcases hstages h with ⟨hkOcc_lt, ⟨actPrev, hphOcc⟩, _, hactDef, _⟩
      let T : Finset (Fin S) := Finset.univ.filter (fun s => activeFinal h s = false)
      have hsplit : ∑ s : Fin S, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s *
            actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h s) (target h s) =
          (∑ s ∈ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s *
            actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h s) (target h s)) +
          (∑ s ∈ Finset.univ \ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s *
            actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h s) (target h s)) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
      rw [hsplit]
      have hT_bd : ∑ s ∈ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s *
          actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h s) (target h s) ≤
          ((S : ℝ) + 1) * p.delta_reach := by
        have h1 : ∑ s ∈ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s *
            actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h s) (target h s) ≤
            ∑ s ∈ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s := by
          apply Finset.sum_le_sum; intro s _
          have ha1 : actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h s) (target h s) ≤ 1 :=
            actionTV_le_one (softmax_nonneg _) (softmax_sum_one hA1 _) (hgt.1.1 h s) (hgt.1.2 h s)
          have hd0 := stateOcc_nonneg M (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + H * (p.M_steer + 1)))) h s
          exact mul_le_of_le_one_right hd0 ha1
        have hdiff : |∑ s ∈ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s -
            ∑ s ∈ T, stateOcc M (policyAt p M tr (k0 + h.1 * (p.M_steer + 1))) h s| ≤
            prefixTV M (policyAt p M tr (k0 + H * (p.M_steer + 1)))
              (policyAt p M tr (k0 + h.1 * (p.M_steer + 1))) h.1 (Nat.le_of_lt h.2) :=
          stateOcc_set_sub_le_prefixTV M
            (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + H * (p.M_steer + 1))))
            (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + h.1 * (p.M_steer + 1)))) h T
        rw [abs_le] at hdiff
        have h2 : ∑ s ∈ T, stateOcc M (policyAt p M tr (k0 + h.1 * (p.M_steer + 1))) h s ≤
            (S : ℝ) * p.delta_reach := by
          calc
            ∑ s ∈ T, stateOcc M (policyAt p M tr (k0 + h.1 * (p.M_steer + 1))) h s
                ≤ ∑ _s ∈ T, p.delta_reach := by
              apply Finset.sum_le_sum; intro s hs
              have hfalse : activeFinal h s = false := (Finset.mem_filter.mp hs).2
              have hlt_emp : empOcc h (stripBatch (tr[k0 + h.1 * (p.M_steer + 1)]'hkOcc_lt)) s <
                  (3 / 4 : ℝ) * p.delta_reach := by
                have ha := hactDef s; rw [hfalse] at ha
                by_contra hge; push_neg at hge
                have : decide ((3 / 4 : ℝ) * p.delta_reach ≤
                    empOcc h (stripBatch (tr[k0 + h.1 * (p.M_steer + 1)]'hkOcc_lt)) s) = true :=
                  decide_eq_true hge
                rw [this] at ha; exact Bool.false_ne_true ha
              have hocc := E_good_occ_at_k p M htr hkOcc_lt hphOcc s
              rw [abs_le] at hocc; linarith only [hocc.1, hlt_emp]
            _ = (T.card : ℝ) * p.delta_reach := by simp [nsmul_eq_mul]
            _ ≤ (S : ℝ) * p.delta_reach := by
              have hcard : (T.card : ℝ) ≤ (S : ℝ) := by
                have := Finset.card_le_univ T; simpa using (Nat.cast_le (α := ℝ)).mpr this
              exact mul_le_mul_of_nonneg_right hcard (le_of_lt p.delta_reach_pos)
        linarith only [h1, hdiff.2, hprefix_end h, h2, p.delta_reach_pos]
      have hAc_bd : ∑ s ∈ Finset.univ \ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s *
          actionTV (policyAt p M tr (k0 + H * (p.M_steer + 1)) h s) (target h s) ≤
          2 * p.delta_target := by
        calc
          _ ≤ ∑ s ∈ Finset.univ \ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s *
                (2 * p.delta_target) := by
            apply Finset.sum_le_sum; intro s hs
            have htrue : activeFinal h s = true := by
              have hnotT : s ∉ T := (Finset.mem_sdiff.mp hs).2
              cases hb : activeFinal h s with
              | true => rfl
              | false => exact (hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hb⟩)).elim
            refine mul_le_mul_of_nonneg_left ?_ (stateOcc_nonneg M (softmaxPolicy_valid hA1 _) h s)
            have htar_eq : target h s = softmax (targetLogits target h s) := by
              funext a; exact (softmax_targetLogits hgt.1 htar_pos h s a).symm
            rw [htar_eq]
            exact le_trans (actionTV_le_l1Norm _ _)
              (le_trans (softmax_l1_le_l2 hA1 _ _) (hPart1 h s htrue))
          _ = (∑ s ∈ Finset.univ \ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s) *
                (2 * p.delta_target) := by rw [← Finset.sum_mul]
          _ ≤ 1 * (2 * p.delta_target) := by
            refine mul_le_mul_of_nonneg_right ?_ (by have := p.delta_target_pos; positivity)
            calc
              ∑ s ∈ Finset.univ \ T, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s
                  ≤ ∑ s : Fin S, stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s :=
                Finset.sum_le_univ_sum_of_nonneg (fun s => stateOcc_nonneg M (softmaxPolicy_valid hA1 _) h s)
              _ = 1 := stateOcc_sum_one M (softmaxPolicy_valid hA1 _) h
          _ = 2 * p.delta_target := one_mul _
      linarith only [hT_bd, hAc_bd]
    calc
      trajTV M (policyAt p M tr (k0 + H * (p.M_steer + 1))) target
          ≤ ∑ h : Fin H, (((S : ℝ) + 1) * p.delta_reach + 2 * p.delta_target) :=
        le_trans htv_sum (Finset.sum_le_sum (fun h _ => hstage_bd h))
      _ = (H : ℝ) * ((S : ℝ) + 1) * p.delta_reach + 2 * (H : ℝ) * p.delta_target := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ p.eps_steer := p.steer_tv_budget
  -- Part 3: Preservation of (9/4)*delta_esc-reachable states (Step 5 of draft.md Lemma 7)
  have hPart3 : ∀ (h : Fin H) (s : Fin S), (9 / 4 : ℝ) * p.delta_esc ≤ stateOcc M target h s →
      activeFinal h s = true ∧
      2 * p.delta_esc ≤ stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s := by
    intro h s hreach
    have hdiff_end : |stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s -
        stateOcc M target h s| ≤ trajTV M (policyAt p M tr (k0 + H * (p.M_steer + 1))) target :=
      stateOcc_sub_le_trajTV M
        (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + H * (p.M_steer + 1)))) hgt.1 h s
    rw [abs_le] at hdiff_end
    have hd_end : 2 * p.delta_esc ≤ stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s := by
      linarith only [hreach, hdiff_end.1, hPart2, p.eps_steer_le_quarter_delta_esc]
    refine ⟨?_, hd_end⟩
    rcases hstages h with ⟨hkOcc_lt, ⟨actPrev, hphOcc⟩, _, hactDef, _⟩
    have hdiff_pre : |stateOcc M (policyAt p M tr (k0 + H * (p.M_steer + 1))) h s -
        stateOcc M (policyAt p M tr (k0 + h.1 * (p.M_steer + 1))) h s| ≤
        prefixTV M (policyAt p M tr (k0 + H * (p.M_steer + 1)))
          (policyAt p M tr (k0 + h.1 * (p.M_steer + 1))) h.1 (Nat.le_of_lt h.2) :=
      stateOcc_sub_le_prefixTV M
        (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + H * (p.M_steer + 1))))
        (softmaxPolicy_valid hA1 (thetaAt p M tr (k0 + h.1 * (p.M_steer + 1)))) h s
    rw [abs_le] at hdiff_pre
    have hocc := E_good_occ_at_k p M htr hkOcc_lt hphOcc s
    rw [abs_le] at hocc
    have hemp_ge : (3 / 4 : ℝ) * p.delta_reach ≤
        empOcc h (stripBatch (tr[k0 + h.1 * (p.M_steer + 1)]'hkOcc_lt)) s := by
      linarith only [hd_end, hdiff_pre.2, hprefix_end h, hocc.1, p.delta_reach_le_half_delta_esc, p.delta_reach_pos]
    rw [hactDef s]
    exact decide_eq_true hemp_ge
  exact ⟨hkEnd, activeFinal, hPart1, hPart2, hPart3, hphEnd, htb, hfb, hrs, hcp, hphat, htc⟩

end
end FrontierRL.ReinforceBonus594

namespace FrontierRL.ReinforceBonus594

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

-- Section 17: Lemma 8 (Escape-MDP Simulation and RewardFreeExplore Correctness)

-- 17.1 Escape-MDP Simulation Lemma (Lemma 8(1))
theorem escMDP_simulation {S A H m : ℕ} (hm : 1 ≤ m) (M : TabularMDP S A H)
    (buf : TransBuf S A) {epsP : ℝ} (hepsP : 0 ≤ epsP)
    (hacc : ∀ s a, isKnown m buf s a = true → ∑ s' : Fin S, |empTrans m buf s a s' - M.trans s a s'| ≤ epsP)
    (r : Fin H → Fin S → Fin A → ℝ) {π : MarkovPolicy S A H} (hπ : IsValidPolicy π)
    (hVhat_bd : ∀ k, k ≤ H → ∀ s : Fin S,
      0 ≤ escV (empEscMDP hm buf) r π k (some s) ∧ escV (empEscMDP hm buf) r π k (some s) ≤ 1) :
    ∀ k, k ≤ H → ∀ s : Fin S,
      |escV (empEscMDP hm buf) r π k (some s) -
        escV (trueEscMDP M (isKnown m buf)) r π k (some s)| ≤ ((H - k : ℕ) : ℝ) * epsP := by
  suffices hrem : ∀ rem : ℕ, rem ≤ H → ∀ s : Fin S,
      |escV (empEscMDP hm buf) r π (H - rem) (some s) -
        escV (trueEscMDP M (isKnown m buf)) r π (H - rem) (some s)| ≤ (rem : ℝ) * epsP by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    rwa [show H - (H - k) = k by omega] at h1
  intro rem
  induction rem with
  | zero =>
    intro _ s
    simp [escV_H]
  | succ rem ih =>
    intro hle s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [show H - (rem + 1) = h.1 from rfl, escV_eq_sum, escV_eq_sum]
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ a : Fin A,
        |π h s a * (r h s a + ∑ s' : Fin S,
            (empEscMDP (H := H) hm buf).trans s a (some s') *
              escV (empEscMDP (H := H) hm buf) r π (h.1 + 1) (some s')) -
         π h s a * (r h s a + ∑ s' : Fin S,
            (trueEscMDP M (isKnown m buf)).trans s a (some s') *
              escV (trueEscMDP M (isKnown m buf)) r π (h.1 + 1) (some s'))| ≤
        π h s a * (((rem + 1 : ℕ) : ℝ) * epsP) := by
      intro a
      rw [← mul_sub, abs_mul, abs_of_nonneg (hπ.1 h s a)]
      refine mul_le_mul_of_nonneg_left ?_ (hπ.1 h s a)
      rw [add_sub_add_left_eq_sub]
      by_cases hk : isKnown m buf s a = true
      · have htr_emp : ∀ s' : Fin S, (empEscMDP (H := H) hm buf).trans s a (some s') = empTrans m buf s a s' := by
          intro s'; simp [empEscMDP, hk]
        have htr_true : ∀ s' : Fin S, (trueEscMDP M (isKnown m buf)).trans s a (some s') = M.trans s a s' := by
          intro s'; simp [trueEscMDP, hk]
        simp_rw [htr_emp, htr_true]
        have hsplit : ∑ s' : Fin S, empTrans m buf s a s' * escV (empEscMDP hm buf) r π (h.1 + 1) (some s') -
            ∑ s' : Fin S, M.trans s a s' * escV (trueEscMDP M (isKnown m buf)) r π (h.1 + 1) (some s') =
            (∑ s' : Fin S, (empTrans m buf s a s' - M.trans s a s') *
              escV (empEscMDP hm buf) r π (h.1 + 1) (some s')) +
            (∑ s' : Fin S, M.trans s a s' *
              (escV (empEscMDP hm buf) r π (h.1 + 1) (some s') -
               escV (trueEscMDP M (isKnown m buf)) r π (h.1 + 1) (some s'))) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro s' _; ring
        rw [hsplit]
        have h1 : |∑ s' : Fin S, (empTrans m buf s a s' - M.trans s a s') *
            escV (empEscMDP hm buf) r π (h.1 + 1) (some s')| ≤ epsP := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc
            ∑ s' : Fin S, |(empTrans m buf s a s' - M.trans s a s') *
                escV (empEscMDP hm buf) r π (h.1 + 1) (some s')|
                ≤ ∑ s' : Fin S, |empTrans m buf s a s' - M.trans s a s'| := by
              apply Finset.sum_le_sum; intro s' _
              have hb := hVhat_bd (h.1 + 1) (by omega) s'
              rw [abs_mul, abs_of_nonneg hb.1]
              exact mul_le_of_le_one_right (abs_nonneg _) hb.2
            _ ≤ epsP := hacc s a hk
        have h2 : |∑ s' : Fin S, M.trans s a s' *
            (escV (empEscMDP hm buf) r π (h.1 + 1) (some s') -
             escV (trueEscMDP M (isKnown m buf)) r π (h.1 + 1) (some s'))| ≤ (rem : ℝ) * epsP := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc
            ∑ s' : Fin S, |M.trans s a s' *
                (escV (empEscMDP hm buf) r π (h.1 + 1) (some s') -
                 escV (trueEscMDP M (isKnown m buf)) r π (h.1 + 1) (some s'))|
                ≤ ∑ s' : Fin S, M.trans s a s' * ((rem : ℝ) * epsP) := by
              apply Finset.sum_le_sum; intro s' _
              rw [abs_mul, abs_of_nonneg (M.trans_nonneg s a s'), hstep]
              exact mul_le_mul_of_nonneg_left (ih (by omega) s') (M.trans_nonneg s a s')
            _ = (rem : ℝ) * epsP := by rw [← Finset.sum_mul, M.trans_sum, one_mul]
        have htri := abs_add_le
          (∑ s' : Fin S, (empTrans m buf s a s' - M.trans s a s') *
            escV (empEscMDP hm buf) r π (h.1 + 1) (some s'))
          (∑ s' : Fin S, M.trans s a s' *
            (escV (empEscMDP hm buf) r π (h.1 + 1) (some s') -
             escV (trueEscMDP M (isKnown m buf)) r π (h.1 + 1) (some s')))
        push_cast; linarith only [htri, h1, h2]
      · have htr_emp : ∀ s' : Fin S, (empEscMDP (H := H) hm buf).trans s a (some s') = 0 := by
          intro s'; simp [empEscMDP, hk]
        have htr_true : ∀ s' : Fin S, (trueEscMDP M (isKnown m buf)).trans s a (some s') = 0 := by
          intro s'; simp [trueEscMDP, hk]
        simp_rw [htr_emp, htr_true, zero_mul, Finset.sum_const_zero, sub_self, abs_zero]
        positivity
    calc
      _ ≤ ∑ a : Fin A, π h s a * (((rem + 1 : ℕ) : ℝ) * epsP) :=
        Finset.sum_le_sum (fun a _ => hterm a)
      _ = (((rem + 1 : ℕ) : ℝ) * epsP) := by rw [← Finset.sum_mul, hπ.2, one_mul]

-- [0, 1] value bounds for escReward and reachReward on empEscMDP
lemma escV_empEscMDP_escReward_mem_Icc {S A H m : ℕ} (hm : 1 ≤ m) (buf : TransBuf S A)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    ∀ k, k ≤ H → ∀ s : Fin S,
      0 ≤ escV (empEscMDP hm buf) (escReward (isKnown m buf)) π k (some s) ∧
      escV (empEscMDP hm buf) (escReward (isKnown m buf)) π k (some s) ≤ 1 := by
  suffices hrem : ∀ rem : ℕ, rem ≤ H → ∀ s : Fin S,
      0 ≤ escV (empEscMDP hm buf) (escReward (isKnown m buf)) π (H - rem) (some s) ∧
      escV (empEscMDP hm buf) (escReward (isKnown m buf)) π (H - rem) (some s) ≤ 1 by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    rwa [show H - (H - k) = k by omega] at h1
  intro rem
  induction rem with
  | zero => intro _ s; simp [escV_H]
  | succ rem ih =>
    intro hle s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
    rw [show H - (rem + 1) = h.1 from rfl, escV_eq_sum]
    have hterm : ∀ a : Fin A,
        0 ≤ escReward (isKnown m buf) h s a + ∑ s' : Fin S,
          (empEscMDP (H := H) hm buf).trans s a (some s') *
            escV (empEscMDP (H := H) hm buf) (escReward (isKnown m buf)) π (h.1 + 1) (some s') ∧
        escReward (isKnown m buf) h s a + ∑ s' : Fin S,
          (empEscMDP (H := H) hm buf).trans s a (some s') *
            escV (empEscMDP (H := H) hm buf) (escReward (isKnown m buf)) π (h.1 + 1) (some s') ≤ 1 := by
      intro a
      by_cases hk : isKnown m buf s a = true
      · have hr0 : escReward (isKnown m buf) h s a = 0 := by simp [escReward, hk]
        rw [hr0, zero_add]
        constructor
        · refine Finset.sum_nonneg (fun s' _ => mul_nonneg ((empEscMDP (H := H) hm buf).trans_nonneg s a (some s')) ?_)
          rw [hstep]; exact (ih (by omega) s').1
        · calc
            ∑ s' : Fin S, (empEscMDP (H := H) hm buf).trans s a (some s') *
                escV (empEscMDP (H := H) hm buf) (escReward (isKnown m buf)) π (h.1 + 1) (some s')
                ≤ ∑ s' : Fin S, (empEscMDP (H := H) hm buf).trans s a (some s') * 1 := by
              apply Finset.sum_le_sum; intro s' _
              apply mul_le_mul_of_nonneg_left _ ((empEscMDP (H := H) hm buf).trans_nonneg s a (some s'))
              rw [hstep]; exact (ih (by omega) s').2
            _ = ∑ s' : Fin S, (empEscMDP (H := H) hm buf).trans s a (some s') := by simp
            _ ≤ 1 := by
              have hsum := (empEscMDP (H := H) hm buf).trans_sum s a
              rw [Fintype.sum_option] at hsum
              linarith only [hsum, (empEscMDP (H := H) hm buf).trans_nonneg s a none]
      · have hr1 : escReward (isKnown m buf) h s a = 1 := by simp [escReward, hk]
        have htr0 : ∀ s' : Fin S, (empEscMDP (H := H) hm buf).trans s a (some s') = 0 := by
          intro s'; simp [empEscMDP, hk]
        simp_rw [hr1, htr0, zero_mul, Finset.sum_const_zero, add_zero]
        exact ⟨by norm_num, le_rfl⟩
    constructor
    · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hπ.1 h s a) (hterm a).1)
    · calc
        _ ≤ ∑ a : Fin A, π h s a * 1 :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hterm a).2 (hπ.1 h s a))
        _ = 1 := by simp [hπ.2]

lemma escV_reachReward_mem_Icc {S A H : ℕ} (E : EscMDP S A H) (h0 : Fin H) (s0 : Fin S)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    (∀ k, k ≤ H → h0.1 < k → ∀ s : Fin S, escV E (reachReward h0 s0) π k (some s) = 0) ∧
    (∀ s : Fin S, escV E (reachReward h0 s0) π h0.1 (some s) = if s = s0 then 1 else 0) ∧
    (∀ k, k ≤ H → ∀ s : Fin S,
      0 ≤ escV E (reachReward h0 s0) π k (some s) ∧ escV E (reachReward h0 s0) π k (some s) ≤ 1) := by
  have hgt : ∀ k, k ≤ H → h0.1 < k → ∀ s : Fin S, escV E (reachReward h0 s0) π k (some s) = 0 := by
    suffices hrem : ∀ rem : ℕ, rem ≤ H → h0.1 < H - rem → ∀ s : Fin S,
        escV E (reachReward h0 s0) π (H - rem) (some s) = 0 by
      intro k hk hlt s
      have h1 := hrem (H - k) (by omega) (by omega) s
      rwa [show H - (H - k) = k by omega] at h1
    intro rem
    induction rem with
    | zero => intro _ _ s; simp [escV_H]
    | succ rem ih =>
      intro hle hlt s
      let h : Fin H := ⟨H - (rem + 1), by omega⟩
      have hne : h ≠ h0 := fun hc => by have := congrArg Fin.val hc; dsimp [h] at this; omega
      have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
      rw [show H - (rem + 1) = h.1 from rfl, escV_eq_sum]
      apply Finset.sum_eq_zero; intro a _
      have hr0 : reachReward h0 s0 h s a = 0 := by simp [reachReward, hne]
      have hzero : ∀ s' : Fin S, escV E (reachReward h0 s0) π (h.1 + 1) (some s') = 0 := by
        intro s'; rw [hstep]; exact ih (by omega) (by omega) s'
      simp [hr0, hzero]
  have heq : ∀ s : Fin S, escV E (reachReward h0 s0) π h0.1 (some s) = if s = s0 then 1 else 0 := by
    intro s
    rw [escV_eq_sum]
    have hzero : ∀ s' : Fin S, escV E (reachReward h0 s0) π (h0.1 + 1) (some s') = 0 :=
      fun s' => hgt (h0.1 + 1) h0.2 (Nat.lt_succ_self _) s'
    have hterm : ∀ a : Fin A,
        π h0 s a * (reachReward h0 s0 h0 s a + ∑ s' : Fin S,
          E.trans s a (some s') * escV E (reachReward h0 s0) π (h0.1 + 1) (some s')) =
        π h0 s a * (if s = s0 then 1 else 0) := by
      intro a
      simp [reachReward, hzero]
    simp_rw [hterm, ← Finset.sum_mul, hπ.2, one_mul]
  refine ⟨hgt, heq, ?_⟩
  suffices hrem : ∀ rem : ℕ, rem ≤ H → ∀ s : Fin S,
      0 ≤ escV E (reachReward h0 s0) π (H - rem) (some s) ∧
      escV E (reachReward h0 s0) π (H - rem) (some s) ≤ 1 by
    intro k hk s
    have h1 := hrem (H - k) (by omega) s
    rwa [show H - (H - k) = k by omega] at h1
  intro rem
  induction rem with
  | zero => intro _ s; simp [escV_H]
  | succ rem ih =>
    intro hle s
    let h : Fin H := ⟨H - (rem + 1), by omega⟩
    rcases lt_trichotomy h.1 h0.1 with hlt | hEq | hgt'
    · have hne : h ≠ h0 := fun hc => by have := congrArg Fin.val hc; dsimp [h] at this; omega
      have hstep : h.1 + 1 = H - rem := by dsimp [h]; omega
      rw [show H - (rem + 1) = h.1 from rfl, escV_eq_sum]
      have hterm : ∀ a : Fin A,
          0 ≤ reachReward h0 s0 h s a + ∑ s' : Fin S,
            E.trans s a (some s') * escV E (reachReward h0 s0) π (h.1 + 1) (some s') ∧
          reachReward h0 s0 h s a + ∑ s' : Fin S,
            E.trans s a (some s') * escV E (reachReward h0 s0) π (h.1 + 1) (some s') ≤ 1 := by
        intro a
        have hr0 : reachReward h0 s0 h s a = 0 := by simp [reachReward, hne]
        rw [hr0, zero_add]
        constructor
        · refine Finset.sum_nonneg (fun s' _ => mul_nonneg (E.trans_nonneg s a (some s')) ?_)
          rw [hstep]; exact (ih (by omega) s').1
        · calc
            ∑ s' : Fin S, E.trans s a (some s') * escV E (reachReward h0 s0) π (h.1 + 1) (some s')
                ≤ ∑ s' : Fin S, E.trans s a (some s') * 1 := by
              apply Finset.sum_le_sum; intro s' _
              apply mul_le_mul_of_nonneg_left _ (E.trans_nonneg s a (some s'))
              rw [hstep]; exact (ih (by omega) s').2
            _ = ∑ s' : Fin S, E.trans s a (some s') := by simp
            _ ≤ 1 := by
              have hsum := E.trans_sum s a; rw [Fintype.sum_option] at hsum
              linarith only [hsum, E.trans_nonneg s a none]
      constructor
      · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hπ.1 h s a) (hterm a).1)
      · calc
          _ ≤ ∑ a : Fin A, π h s a * 1 :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hterm a).2 (hπ.1 h s a))
          _ = 1 := by simp [hπ.2]
    · rw [show H - (rem + 1) = h0.1 by dsimp [h] at hEq; omega, heq s]
      split_ifs <;> norm_num
    · rw [hgt (H - (rem + 1)) (by omega) (by dsimp [h] at hgt'; omega) s]
      norm_num

-- 17.2 Exact Link between trueEscMDP and True MDP M (escProb and stateOcc)
lemma escV_trueEscMDP_escReward {S A H : ℕ} (M : TabularMDP S A H)
    (known : Fin S → Fin A → Bool) {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) :
    escV (trueEscMDP M known) (escReward known) π 0 (some M.start) = escProb M known π := by
  have hinv : ∀ k : ℕ, ∀ hk : k ≤ H,
      (∑ τ : PrefixTraj S A k,
        if (∀ i : Fin k, known (τ.states i.castSucc) (τ.actions i) = true) then
          prefixProb M π k hk τ *
            escV (trueEscMDP M known) (escReward known) π k (some (τ.states (Fin.last k)))
        else 0) +
      (∑ τ : PrefixTraj S A k,
        if (∃ i : Fin k, known (τ.states i.castSucc) (τ.actions i) = false) then
          prefixProb M π k hk τ
        else 0) =
      escV (trueEscMDP M known) (escReward known) π 0 (some M.start) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h2 : ∑ τ : PrefixTraj S A 0,
          (if (∃ i : Fin 0, known (τ.states i.castSucc) (τ.actions i) = false) then
            prefixProb M π 0 hk τ else 0) = 0 := by
        apply Finset.sum_eq_zero; intro τ _; simp
      rw [h2, add_zero]
      have h1 : ∀ τ : PrefixTraj S A 0,
          (if (∀ i : Fin 0, known (τ.states i.castSucc) (τ.actions i) = true) then
            prefixProb M π 0 hk τ *
              escV (trueEscMDP M known) (escReward known) π 0 (some (τ.states (Fin.last 0)))
          else 0) =
          if τ.states 0 = M.start then
            escV (trueEscMDP M known) (escReward known) π 0 (some M.start) else 0 := by
        intro τ
        simp only [IsEmpty.forall_iff, ↓reduceIte, prefixProb, Fin.last_zero]
        by_cases hs : τ.states 0 = M.start <;> simp [hs]
      simp_rw [h1]
      let e0 : PrefixTraj S A 0 ≃ Fin S :=
        { toFun := fun τ => τ.states 0
          invFun := fun s => ⟨fun _ => s, fun i => i.elim0⟩
          left_inv := fun τ => by
            cases τ with
            | mk st ac =>
              dsimp only
              congr 1
              · funext i; fin_cases i; rfl
              · funext i; exact i.elim0
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e0.symm]
      simp [e0]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ H := Nat.le_of_succ_le hk
      rw [← ih hk_le]
      rw [← Equiv.sum_comp (prefixSnocEquiv S A k).symm, Fintype.sum_prod_type]
      conv_lhs =>
        arg 2
        rw [← Equiv.sum_comp (prefixSnocEquiv S A k).symm, Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro prev _
      have hsnoc_prob : ∀ (a : Fin A) (s' : Fin S),
          prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) =
            prefixProb M π k hk_le prev * π ⟨k, hk⟩ (prev.states (Fin.last k)) a *
              M.trans (prev.states (Fin.last k)) a s' := by
        intro a s'
        simp [prefixProb, prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
      have hsnoc_all : ∀ (a : Fin A) (s' : Fin S),
          (∀ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
            (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = true) ↔
          ((∀ i : Fin k, known (prev.states i.castSucc) (prev.actions i) = true) ∧
            known (prev.states (Fin.last k)) a = true) := by
        intro a s'
        constructor
        · intro hall
          refine ⟨fun i => ?_, ?_⟩
          · simpa [prefixSnocEquiv, Fin.snoc_castSucc] using hall i.castSucc
          · simpa [prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last] using hall (Fin.last k)
        · rintro ⟨hall, hlast⟩ i
          refine Fin.lastCases ?_ ?_ i
          · simpa [prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last] using hlast
          · intro j; simpa [prefixSnocEquiv, Fin.snoc_castSucc] using hall j
      have hsnoc_ex : ∀ (a : Fin A) (s' : Fin S),
          (∃ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
            (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = false) ↔
          ((∃ i : Fin k, known (prev.states i.castSucc) (prev.actions i) = false) ∨
            known (prev.states (Fin.last k)) a = false) := by
        intro a s'
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ ?_ i hi
          · intro hl; right; simpa [prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last] using hl
          · intro j hj; left; exact ⟨j, by simpa [prefixSnocEquiv, Fin.snoc_castSucc] using hj⟩
        · rintro (⟨j, hj⟩ | hl)
          · exact ⟨j.castSucc, by simpa [prefixSnocEquiv, Fin.snoc_castSucc] using hj⟩
          · exact ⟨Fin.last k, by simpa [prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last] using hl⟩
      by_cases hsafe : ∀ i : Fin k, known (prev.states i.castSucc) (prev.actions i) = true
      · have hnoex : ¬ ∃ i : Fin k, known (prev.states i.castSucc) (prev.actions i) = false := by
          rintro ⟨i, hi⟩; rw [hsafe i] at hi; exact Bool.false_ne_true hi.symm
        rw [if_pos hsafe, if_neg hnoex, add_zero]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        rw [escV_eq_sum (trueEscMDP M known) (escReward known) π ⟨k, hk⟩ (prev.states (Fin.last k)),
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        by_cases hka : known (prev.states (Fin.last k)) a = true
        · have hnotf : known (prev.states (Fin.last k)) a ≠ false := by rw [hka]; decide
          have hs1 : ∑ s' : Fin S, (if (∀ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
              (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = true) then
              prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) *
                escV (trueEscMDP M known) (escReward known) π (k + 1)
                  (some (((prefixSnocEquiv S A k).symm (prev, a, s')).states (Fin.last (k + 1))))
              else 0) =
              prefixProb M π k hk_le prev * (π ⟨k, hk⟩ (prev.states (Fin.last k)) a *
                ∑ s' : Fin S, M.trans (prev.states (Fin.last k)) a s' *
                  escV (trueEscMDP M known) (escReward known) π (k + 1) (some s')) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro s' _
            rw [if_pos ((hsnoc_all a s').mpr ⟨hsafe, hka⟩), hsnoc_prob a s']
            have hlast : ((prefixSnocEquiv S A k).symm (prev, a, s')).states (Fin.last (k + 1)) = s' := by
              simp [prefixSnocEquiv, Fin.snoc_last]
            rw [hlast]; ring
          have hs2 : ∑ s' : Fin S, (if (∃ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
              (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = false) then
              prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro s' _
            rw [if_neg (by rw [hsnoc_ex a s']; tauto)]
          rw [hs1, hs2, add_zero]
          simp [escReward, trueEscMDP, hka]
        · have hkf : known (prev.states (Fin.last k)) a = false := Bool.eq_false_iff.mpr hka
          have hs1 : ∑ s' : Fin S, (if (∀ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
              (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = true) then
              prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) *
                escV (trueEscMDP M known) (escReward known) π (k + 1)
                  (some (((prefixSnocEquiv S A k).symm (prev, a, s')).states (Fin.last (k + 1))))
              else 0) = 0 := by
            apply Finset.sum_eq_zero; intro s' _
            rw [if_neg (by rw [hsnoc_all a s']; tauto)]
          have hs2 : ∑ s' : Fin S, (if (∃ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
              (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = false) then
              prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) else 0) =
              prefixProb M π k hk_le prev * π ⟨k, hk⟩ (prev.states (Fin.last k)) a := by
            have hterm : ∀ s' : Fin S,
                (if (∃ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
                  (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = false) then
                  prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) else 0) =
                (prefixProb M π k hk_le prev * π ⟨k, hk⟩ (prev.states (Fin.last k)) a) *
                  M.trans (prev.states (Fin.last k)) a s' := by
              intro s'
              rw [if_pos ((hsnoc_ex a s').mpr (Or.inr hkf)), hsnoc_prob a s']
            simp_rw [hterm, ← Finset.mul_sum, M.trans_sum, mul_one]
          rw [hs1, zero_add, hs2]
          simp [escReward, trueEscMDP, hkf]
      · have hex : ∃ i : Fin k, known (prev.states i.castSucc) (prev.actions i) = false := by
          push_neg at hsafe; rcases hsafe with ⟨i, hi⟩
          exact ⟨i, Bool.eq_false_iff.mpr hi⟩
        rw [if_neg hsafe, if_pos hex, zero_add]
        have hs1 : ∑ p' : Fin A × Fin S, (if (∀ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, p')).states i.castSucc)
            (((prefixSnocEquiv S A k).symm (prev, p')).actions i) = true) then
            prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, p')) *
              escV (trueEscMDP M known) (escReward known) π (k + 1)
                (some (((prefixSnocEquiv S A k).symm (prev, p')).states (Fin.last (k + 1))))
            else 0) = 0 := by
          apply Finset.sum_eq_zero; rintro ⟨a, s'⟩ _
          rw [if_neg (by rw [hsnoc_all a s']; tauto)]
        rw [hs1, zero_add, Fintype.sum_prod_type]
        have hsum_a : ∀ a : Fin A,
            ∑ s' : Fin S, (if (∃ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
              (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = false) then
              prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) else 0) =
            prefixProb M π k hk_le prev * π ⟨k, hk⟩ (prev.states (Fin.last k)) a := by
          intro a
          have hterm : ∀ s' : Fin S,
              (if (∃ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
                (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = false) then
                prefixProb M π (k + 1) hk ((prefixSnocEquiv S A k).symm (prev, a, s')) else 0) =
              (prefixProb M π k hk_le prev * π ⟨k, hk⟩ (prev.states (Fin.last k)) a) *
                M.trans (prev.states (Fin.last k)) a s' := by
            intro s'
            rw [if_pos ((hsnoc_ex a s').mpr (Or.inl hex)), hsnoc_prob a s']
          simp_rw [hterm, ← Finset.mul_sum, M.trans_sum, mul_one]
        simp_rw [hsum_a, ← Finset.mul_sum, hπ.2, mul_one]
  have hH := hinv H le_rfl
  have hV0 : ∑ τ : PrefixTraj S A H,
      (if (∀ i : Fin H, known (τ.states i.castSucc) (τ.actions i) = true) then
        prefixProb M π H le_rfl τ *
          escV (trueEscMDP M known) (escReward known) π H (some (τ.states (Fin.last H)))
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro τ _; simp [escV_H]
  rw [hV0, zero_add] at hH
  rw [← hH]
  unfold escProb
  rw [← Equiv.sum_comp (trajEquivPrefix S A H).symm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [trajProb_eq_prefixProb]
  rfl

lemma escV_trueEscMDP_reachReward_sub {S A H : ℕ} (M : TabularMDP S A H)
    (known : Fin S → Fin A → Bool) {π : MarkovPolicy S A H} (hπ : IsValidPolicy π)
    (h0 : Fin H) (s0 : Fin S) :
    |escV (trueEscMDP M known) (reachReward h0 s0) π 0 (some M.start) - stateOcc M π h0 s0| ≤
      escProb M known π := by
  have hinv : ∀ k : ℕ, ∀ hk : k ≤ h0.1,
      ∑ τ : PrefixTraj S A k,
        (if (∀ i : Fin k, known (τ.states i.castSucc) (τ.actions i) = true) then
          prefixProb M π k (le_trans hk (Nat.le_of_lt h0.2)) τ *
            escV (trueEscMDP M known) (reachReward h0 s0) π k (some (τ.states (Fin.last k)))
        else 0) =
      escV (trueEscMDP M known) (reachReward h0 s0) π 0 (some M.start) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 : ∀ τ : PrefixTraj S A 0,
          (if (∀ i : Fin 0, known (τ.states i.castSucc) (τ.actions i) = true) then
            prefixProb M π 0 (le_trans hk (Nat.le_of_lt h0.2)) τ *
              escV (trueEscMDP M known) (reachReward h0 s0) π 0 (some (τ.states (Fin.last 0)))
          else 0) =
          if τ.states 0 = M.start then
            escV (trueEscMDP M known) (reachReward h0 s0) π 0 (some M.start) else 0 := by
        intro τ
        simp only [IsEmpty.forall_iff, ↓reduceIte, prefixProb, Fin.last_zero]
        by_cases hs : τ.states 0 = M.start <;> simp [hs]
      simp_rw [h1]
      let e0 : PrefixTraj S A 0 ≃ Fin S :=
        { toFun := fun τ => τ.states 0
          invFun := fun s => ⟨fun _ => s, fun i => i.elim0⟩
          left_inv := fun τ => by
            cases τ with
            | mk st ac =>
              dsimp only
              congr 1
              · funext i; fin_cases i; rfl
              · funext i; exact i.elim0
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e0.symm]
      simp [e0]
    | succ k ih =>
      intro hk
      have hkH : k + 1 ≤ H := le_trans hk (Nat.le_of_lt h0.2)
      have hk_lt : k < h0.1 := by omega
      have hne : (⟨k, hkH⟩ : Fin H) ≠ h0 := fun hc => by have := congrArg Fin.val hc; dsimp only at this; omega
      rw [← ih (Nat.le_of_succ_le hk)]
      rw [← Equiv.sum_comp (prefixSnocEquiv S A k).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro prev _
      have hsnoc_prob : ∀ (a : Fin A) (s' : Fin S),
          prefixProb M π (k + 1) hkH ((prefixSnocEquiv S A k).symm (prev, a, s')) =
            prefixProb M π k (Nat.le_of_succ_le hkH) prev * π ⟨k, hkH⟩ (prev.states (Fin.last k)) a *
              M.trans (prev.states (Fin.last k)) a s' := by
        intro a s'; simp [prefixProb, prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
      have hsnoc_all : ∀ (a : Fin A) (s' : Fin S),
          (∀ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
            (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = true) ↔
          ((∀ i : Fin k, known (prev.states i.castSucc) (prev.actions i) = true) ∧
            known (prev.states (Fin.last k)) a = true) := by
        intro a s'
        constructor
        · intro hall; refine ⟨fun i => ?_, ?_⟩
          · simpa [prefixSnocEquiv, Fin.snoc_castSucc] using hall i.castSucc
          · simpa [prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last] using hall (Fin.last k)
        · rintro ⟨hall, hlast⟩ i; refine Fin.lastCases ?_ ?_ i
          · simpa [prefixSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last] using hlast
          · intro j; simpa [prefixSnocEquiv, Fin.snoc_castSucc] using hall j
      by_cases hsafe : ∀ i : Fin k, known (prev.states i.castSucc) (prev.actions i) = true
      · rw [if_pos hsafe]
        rw [Fintype.sum_prod_type, escV_eq_sum (trueEscMDP M known) (reachReward h0 s0) π ⟨k, hkH⟩ (prev.states (Fin.last k)),
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        have hr0 : reachReward h0 s0 ⟨k, hkH⟩ (prev.states (Fin.last k)) a = 0 := by
          simp [reachReward, hne]
        rw [hr0, zero_add]
        by_cases hka : known (prev.states (Fin.last k)) a = true
        · rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s' _
          rw [if_pos ((hsnoc_all a s').mpr ⟨hsafe, hka⟩), hsnoc_prob a s']
          have hlast : ((prefixSnocEquiv S A k).symm (prev, a, s')).states (Fin.last (k + 1)) = s' := by
            simp [prefixSnocEquiv, Fin.snoc_last]
          rw [hlast]; simp [trueEscMDP, hka]; ring
        · have hs0 : ∑ s' : Fin S, (if (∀ i : Fin (k + 1), known (((prefixSnocEquiv S A k).symm (prev, a, s')).states i.castSucc)
              (((prefixSnocEquiv S A k).symm (prev, a, s')).actions i) = true) then
              prefixProb M π (k + 1) hkH ((prefixSnocEquiv S A k).symm (prev, a, s')) *
                escV (trueEscMDP M known) (reachReward h0 s0) π (k + 1)
                  (some (((prefixSnocEquiv S A k).symm (prev, a, s')).states (Fin.last (k + 1))))
              else 0) = 0 := by
            apply Finset.sum_eq_zero; intro s' _
            rw [if_neg (by rw [hsnoc_all a s']; tauto)]
          rw [hs0]; simp [trueEscMDP, hka]
      · rw [if_neg hsafe]
        apply Finset.sum_eq_zero; rintro ⟨a, s'⟩ _
        rw [if_neg (by rw [hsnoc_all a s']; tauto)]
  have hval := hinv h0.1 le_rfl
  have hterm_h0 := (escV_reachReward_mem_Icc (trueEscMDP M known) h0 s0 hπ).2.1
  have hval_eq : escV (trueEscMDP M known) (reachReward h0 s0) π 0 (some M.start) =
      ∑ τ : PrefixTraj S A h0.1,
        if (∀ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = true) ∧
            τ.states (Fin.last h0.1) = s0 then
          prefixProb M π h0.1 (Nat.le_of_lt h0.2) τ else 0 := by
    rw [← hval]
    apply Finset.sum_congr rfl; intro τ _
    rw [hterm_h0]
    by_cases ha : ∀ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = true
    · by_cases hs : τ.states (Fin.last h0.1) = s0 <;> simp [ha, hs]
    · simp [ha]
  rw [hval_eq, stateOcc_eq_prefix M hπ h0 s0, abs_sub_comm]
  have hsub : (∑ τ : PrefixTraj S A h0.1,
        if τ.states (Fin.last h0.1) = s0 then prefixProb M π h0.1 (Nat.le_of_lt h0.2) τ else 0) -
      (∑ τ : PrefixTraj S A h0.1,
        if (∀ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = true) ∧
            τ.states (Fin.last h0.1) = s0 then
          prefixProb M π h0.1 (Nat.le_of_lt h0.2) τ else 0) =
      ∑ τ : PrefixTraj S A h0.1,
        if (∃ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = false) ∧
            τ.states (Fin.last h0.1) = s0 then
          prefixProb M π h0.1 (Nat.le_of_lt h0.2) τ else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro τ _
    by_cases hs : τ.states (Fin.last h0.1) = s0
    · by_cases ha : ∀ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = true
      · have hno : ¬ ∃ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = false := by
          rintro ⟨i, hi⟩; rw [ha i] at hi; exact Bool.false_ne_true hi.symm
        rw [if_pos hs, if_pos ⟨ha, hs⟩, if_neg (fun hc => hno hc.1), sub_self]
      · have hex : ∃ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = false := by
          push_neg at ha; rcases ha with ⟨i, hi⟩; exact ⟨i, Bool.eq_false_iff.mpr hi⟩
        rw [if_pos hs, if_neg (fun hc => ha hc.1), if_pos ⟨hex, hs⟩, sub_zero]
    · simp [hs]
  rw [hsub, abs_of_nonneg (Finset.sum_nonneg (fun τ _ => by
    split_ifs
    · exact prefixProb_nonneg M hπ h0.1 (Nat.le_of_lt h0.2) τ
    · exact le_rfl))]
  have hle_pre : ∑ τ : PrefixTraj S A h0.1,
      (if (∃ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = false) ∧
          τ.states (Fin.last h0.1) = s0 then
        prefixProb M π h0.1 (Nat.le_of_lt h0.2) τ else 0) ≤
      ∑ τ : PrefixTraj S A h0.1,
        prefixProb M π h0.1 (Nat.le_of_lt h0.2) τ *
          (if (∃ i : Fin h0.1, known (τ.states i.castSucc) (τ.actions i) = false) then 1 else 0) := by
    apply Finset.sum_le_sum; intro τ _
    have hp := prefixProb_nonneg M hπ h0.1 (Nat.le_of_lt h0.2) τ
    split_ifs with h1 h2
    · linarith only [hp]
    · exact (h2 h1.1).elim
    · linarith only [hp]
    · rw [mul_zero]
  refine le_trans hle_pre ?_
  rw [← sum_prefixProb_marginal M hπ h0.1 (Nat.le_of_lt h0.2)]
  unfold escProb
  rw [← Equiv.sum_comp (trajEquivPrefix S A H).symm]
  apply Finset.sum_le_sum; intro τ _
  rw [trajProb_eq_prefixProb]
  have hp := prefixProb_nonneg M hπ H le_rfl τ
  by_cases hex : ∃ i : Fin h0.1, known (τ.states ⟨i.1, by omega⟩) (τ.actions ⟨i.1, by omega⟩) = false
  · rcases hex with ⟨i, hi⟩
    have hexH : ∃ h : Fin H, known (((trajEquivPrefix S A H).symm τ).states h.castSucc)
        (((trajEquivPrefix S A H).symm τ).actions h) = false :=
      ⟨⟨i.1, lt_trans i.2 h0.2⟩, hi⟩
    have hex_pre : ∃ i : Fin h0.1, known (τ.states ⟨i.castSucc.1, by omega⟩) (τ.actions ⟨i.1, by omega⟩) = false :=
      ⟨i, hi⟩
    simp only [hex_pre, hexH, ↓reduceIte, mul_one]; exact le_rfl
  · have hno_pre : ¬ ∃ i : Fin h0.1, known (τ.states ⟨i.castSucc.1, by omega⟩) (τ.actions ⟨i.1, by omega⟩) = false :=
      fun ⟨i, hi⟩ => hex ⟨i, hi⟩
    simp only [hno_pre, ↓reduceIte, mul_zero]
    split_ifs
    · exact hp
    · exact le_rfl

lemma escProb_sub_le_trajTV {S A H : ℕ} (M : TabularMDP S A H) (known : Fin S → Fin A → Bool)
    {π π' : MarkovPolicy S A H} (hπ : IsValidPolicy π) (hπ' : IsValidPolicy π') :
    |escProb M known π - escProb M known π'| ≤ trajTV M π π' := by
  let E : Finset (Traj S A H) := Finset.univ.filter
    (fun τ => ∃ h : Fin H, known (τ.states h.castSucc) (τ.actions h) = false)
  have h1 : escProb M known π = ∑ τ ∈ E, trajProb M π τ := by unfold escProb; rw [Finset.sum_filter]
  have h2 : escProb M known π' = ∑ τ ∈ E, trajProb M π' τ := by unfold escProb; rw [Finset.sum_filter]
  rw [h1, h2]
  exact abs_sum_event_sub_le_tv (trajProb_sum_one M hπ) (trajProb_sum_one M hπ') E

-- 17.3 Buffer Potential Growth Under Unknown-Pair Visit
def bufCount {S A : ℕ} (buf : TransBuf S A) : ℕ :=
  ∑ s : Fin S, ∑ a : Fin A, (buf s a).length

lemma bufCount_le {S A : ℕ} (m : ℕ) (buf : TransBuf S A)
    (hle : ∀ s a, (buf s a).length ≤ m) :
    bufCount buf ≤ S * A * m := by
  unfold bufCount
  calc
    ∑ s : Fin S, ∑ a : Fin A, (buf s a).length
        ≤ ∑ _s : Fin S, ∑ _a : Fin A, m :=
      Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun a _ => hle s a))
    _ = S * A * m := by simp [Nat.mul_assoc]

lemma updateBufStep_len_mono {S A : ℕ} (m : ℕ) (buf : TransBuf S A)
    (st : Fin S) (ac : Fin A) (sn : Fin S) (s : Fin S) (a : Fin A) :
    (buf s a).length ≤ (updateBufStep m buf st ac sn s a).length := by
  unfold updateBufStep
  split_ifs <;> simp

lemma updateBufStep_count_mono {S A : ℕ} (m : ℕ) (buf : TransBuf S A)
    (st : Fin S) (ac : Fin A) (sn : Fin S) :
    bufCount buf ≤ bufCount (updateBufStep m buf st ac sn) :=
  Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun a _ => updateBufStep_len_mono m buf st ac sn s a))

lemma updateBufStep_count_strict {S A : ℕ} (m : ℕ) (buf : TransBuf S A)
    (st : Fin S) (ac : Fin A) (sn : Fin S) (hlt : (buf st ac).length < m) :
    bufCount buf + 1 ≤ bufCount (updateBufStep m buf st ac sn) := by
  unfold bufCount
  have h1 : ∀ s : Fin S,
      (∑ a : Fin A, (buf s a).length) + (if s = st then 1 else 0) ≤
        ∑ a : Fin A, (updateBufStep m buf st ac sn s a).length := by
    intro s
    by_cases hs : s = st
    · subst hs
      simp only [↓reduceIte]
      have hsplit1 := Finset.add_sum_erase Finset.univ (fun a => (buf s a).length) (Finset.mem_univ ac)
      have hsplit2 := Finset.add_sum_erase Finset.univ (fun a => (updateBufStep m buf s ac sn s a).length)
        (Finset.mem_univ ac)
      dsimp only at hsplit1 hsplit2
      have hac : (updateBufStep m buf s ac sn s ac).length = (buf s ac).length + 1 := by
        unfold updateBufStep; simp [hlt]
      have hrest : ∑ a ∈ Finset.univ.erase ac, (buf s a).length ≤
          ∑ a ∈ Finset.univ.erase ac, (updateBufStep m buf s ac sn s a).length :=
        Finset.sum_le_sum (fun a _ => updateBufStep_len_mono m buf s ac sn s a)
      omega
    · simp only [hs, ↓reduceIte, add_zero]
      exact Finset.sum_le_sum (fun a _ => updateBufStep_len_mono m buf st ac sn s a)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S))) (fun s _ => h1 s)
  rw [Finset.sum_add_distrib] at hsum
  have hone : ∑ s : Fin S, (if s = st then 1 else 0) = 1 := by simp
  omega

lemma updateBufPrefix_len_mono {S A : ℕ} (m : ℕ) :
    ∀ (k : ℕ) (buf0 : TransBuf S A) (τ : PrefixTraj S A k) (s : Fin S) (a : Fin A),
      (buf0 s a).length ≤ (updateBufPrefix m buf0 k τ s a).length := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact le_rfl
  | succ k ih =>
    intro buf0 τ s a
    unfold updateBufPrefix
    exact le_trans (ih buf0 _ s a) (updateBufStep_len_mono m _ _ _ _ s a)

lemma updateBufPrefix_count_mono {S A : ℕ} (m : ℕ) (k : ℕ) (buf0 : TransBuf S A)
    (τ : PrefixTraj S A k) :
    bufCount buf0 ≤ bufCount (updateBufPrefix m buf0 k τ) :=
  Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun a _ => updateBufPrefix_len_mono m k buf0 τ s a))

lemma updateBufPrefix_count_strict {S A : ℕ} (m : ℕ) :
    ∀ (k : ℕ) (buf0 : TransBuf S A) (τ : PrefixTraj S A k) (i : Fin k),
      (buf0 (τ.states i.castSucc) (τ.actions i)).length < m →
      bufCount buf0 + 1 ≤ bufCount (updateBufPrefix m buf0 k τ) := by
  intro k
  induction k with
  | zero => intro _ _ i _; exact i.elim0
  | succ k ih =>
    intro buf0 τ i hlt
    unfold updateBufPrefix
    refine Fin.lastCases ?_ ?_ i hlt
    · intro hlt_last
      set prevTraj : PrefixTraj S A k := ⟨fun j => τ.states j.castSucc, fun j => τ.actions j.castSucc⟩
      set prev := updateBufPrefix m buf0 k prevTraj
      by_cases hcur : (prev (τ.states (Fin.last k).castSucc) (τ.actions (Fin.last k))).length < m
      · have h1 := updateBufPrefix_count_mono m k buf0 prevTraj
        have h2 := updateBufStep_count_strict m prev (τ.states (Fin.last k).castSucc)
          (τ.actions (Fin.last k)) (τ.states (Fin.last (k + 1))) hcur
        exact le_trans (Nat.add_le_add_right h1 1) h2
      · have hgrow : (buf0 (τ.states (Fin.last k).castSucc) (τ.actions (Fin.last k))).length + 1 ≤
            (prev (τ.states (Fin.last k).castSucc) (τ.actions (Fin.last k))).length := by omega
        have hsum_grow : bufCount buf0 + 1 ≤ bufCount prev := by
          unfold bufCount
          set s0 := τ.states (Fin.last k).castSucc
          set a0 := τ.actions (Fin.last k)
          have h1 : ∀ s : Fin S,
              (∑ a : Fin A, (buf0 s a).length) + (if s = s0 then 1 else 0) ≤
                ∑ a : Fin A, (prev s a).length := by
            intro s
            by_cases hs : s = s0
            · rw [hs]; simp only [↓reduceIte]
              have hs1 := Finset.add_sum_erase Finset.univ (fun a => (buf0 s0 a).length) (Finset.mem_univ a0)
              have hs2 := Finset.add_sum_erase Finset.univ (fun a => (prev s0 a).length) (Finset.mem_univ a0)
              dsimp only at hs1 hs2
              have hrest : ∑ a ∈ Finset.univ.erase a0, (buf0 s0 a).length ≤
                  ∑ a ∈ Finset.univ.erase a0, (prev s0 a).length :=
                Finset.sum_le_sum (fun a _ => updateBufPrefix_len_mono m k buf0 prevTraj s0 a)
              omega
            · simp only [hs, ↓reduceIte, add_zero]
              exact Finset.sum_le_sum (fun a _ => updateBufPrefix_len_mono m k buf0 prevTraj s a)
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S))) (fun s _ => h1 s)
          rw [Finset.sum_add_distrib] at hsum
          have hone : ∑ s : Fin S, (if s = s0 then 1 else 0) = 1 := by simp
          omega
        exact le_trans hsum_grow (updateBufStep_count_mono m prev _ _ _)
    · intro j hlt_j
      have h1 := ih buf0 ⟨fun l => τ.states l.castSucc, fun l => τ.actions l.castSucc⟩ j hlt_j
      exact le_trans h1 (updateBufStep_count_mono m _ _ _ _)

lemma updateBufBatch_count_strict {S A H : ℕ} (m : ℕ) :
    ∀ (paths : List (Traj S A H)) (buf0 : TransBuf S A),
      bufCount buf0 ≤ bufCount (updateBufBatch m buf0 paths) ∧
      ((∃ τ ∈ paths, ∃ h : Fin H, isKnown m buf0 (τ.states h.castSucc) (τ.actions h) = false) →
        bufCount buf0 + 1 ≤ bufCount (updateBufBatch m buf0 paths)) := by
  intro paths
  induction paths with
  | nil =>
    intro buf0
    exact ⟨le_rfl, by rintro ⟨τ, hmem, _⟩; cases hmem⟩
  | cons τ tl ih =>
    intro buf0
    have hstep_mono : bufCount buf0 ≤ bufCount (updateBufTraj m buf0 τ) :=
      updateBufPrefix_count_mono m H buf0 (trajToPrefix τ)
    have hih := ih (updateBufTraj m buf0 τ)
    refine ⟨le_trans hstep_mono hih.1, ?_⟩
    rintro ⟨τ', hmem, h, hunk⟩
    have hlt0 : (buf0 (τ'.states h.castSucc) (τ'.actions h)).length < m := by
      unfold isKnown at hunk
      exact Nat.lt_of_not_ge (of_decide_eq_false hunk)
    rcases List.mem_cons.mp hmem with rfl | htl
    · have h1 := updateBufPrefix_count_strict m H buf0 (trajToPrefix τ') h hlt0
      exact le_trans h1 hih.1
    · by_cases hstill : isKnown m (updateBufTraj m buf0 τ) (τ'.states h.castSucc) (τ'.actions h) = false
      · exact le_trans (Nat.add_le_add_right hstep_mono 1) (hih.2 ⟨τ', htl, h, hstill⟩)
      · have hge : m ≤ (updateBufTraj m buf0 τ (τ'.states h.castSucc) (τ'.actions h)).length :=
          of_decide_eq_true (Bool.eq_true_of_not_eq_false hstill)
        have hgrow : bufCount buf0 + 1 ≤ bufCount (updateBufTraj m buf0 τ) := by
          unfold bufCount
          set s0 := τ'.states h.castSucc
          set a0 := τ'.actions h
          have h1 : ∀ s : Fin S,
              (∑ a : Fin A, (buf0 s a).length) + (if s = s0 then 1 else 0) ≤
                ∑ a : Fin A, (updateBufTraj m buf0 τ s a).length := by
            intro s
            by_cases hs : s = s0
            · rw [hs]; simp only [↓reduceIte]
              have hs1 := Finset.add_sum_erase Finset.univ (fun a => (buf0 s0 a).length) (Finset.mem_univ a0)
              have hs2 := Finset.add_sum_erase Finset.univ (fun a => (updateBufTraj m buf0 τ s0 a).length)
                (Finset.mem_univ a0)
              dsimp only at hs1 hs2
              have hrest : ∑ a ∈ Finset.univ.erase a0, (buf0 s0 a).length ≤
                  ∑ a ∈ Finset.univ.erase a0, (updateBufTraj m buf0 τ s0 a).length :=
                Finset.sum_le_sum (fun a _ => updateBufPrefix_len_mono m H buf0 (trajToPrefix τ) s0 a)
              omega
            · simp only [hs, ↓reduceIte, add_zero]
              exact Finset.sum_le_sum (fun a _ => updateBufPrefix_len_mono m H buf0 (trajToPrefix τ) s a)
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S))) (fun s _ => h1 s)
          rw [Finset.sum_add_distrib] at hsum
          have hone : ∑ s : Fin S, (if s = s0 then 1 else 0) = 1 := by simp
          omega
        exact le_trans hgrow hih.1

-- 17.4 Phase 1 (RewardFreeExplore) Termination and Coverage on E_good (Lemma 8(2))
theorem explore_termination_and_coverage {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M) :
    ∃ (kFrozen : ℕ) (_ : kFrozen ≤ tr.length) (stFrozen : AlgoState S A H),
      stateAt p M tr kFrozen = enterBackInd p (H * S) 0 stFrozen ∧
      let E_end := empEscMDP (H := H) p.m_pos stFrozen.frozenBuf
      let known_end := isKnown p.m stFrozen.frozenBuf
      (∀ π : MarkovPolicy S A H, IsValidPolicy π →
        escProb M known_end π < (5 / 4 : ℝ) * p.delta_esc ∧
        ∀ h s, |escV E_end (reachReward h s) π 0 (some M.start) - stateOcc M π h s| ≤
          (3 / 2 : ℝ) * p.delta_esc) ∧
      (∀ h s, stFrozen.reachSet h s = true →
        (5 / 2 : ℝ) * p.delta_esc ≤ stateOcc M (detToPolicy (stFrozen.coverPol h s)) h s) ∧
      (∀ h s, stFrozen.reachSet h s = false → ∀ π : MarkovPolicy S A H, IsValidPolicy π →
        stateOcc M π h s < 6 * p.delta_esc) := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hfind : ∀ (rem : ℕ) (r : ℕ) (k : ℕ) (hk : k ≤ tr.length) (stPre : AlgoState S A H),
      r + rem = S * A * p.m + 1 →
      stPre.transBuf = (stateAt p M tr k).transBuf →
      stateAt p M tr k = enterExplore p M.start r stPre →
      r ≤ bufCount stPre.transBuf →
      ∃ (kF : ℕ) (hkF : kF ≤ tr.length) (stExit : AlgoState S A H),
        stExit.transBuf = (stateAt p M tr kF).transBuf ∧
        stateAt p M tr kF = freezeAndEnterBackInd p M.start stExit ∧
        escV (empEscMDP (H := H) p.m_pos stExit.transBuf)
          (escReward (isKnown p.m stExit.transBuf))
          (detToPolicy (escOptDet hA1 (empEscMDP (H := H) p.m_pos stExit.transBuf)
            (escReward (isKnown p.m stExit.transBuf)))) 0 (some M.start) < p.delta_esc := by
    intro rem
    induction rem with
    | zero =>
      intro r k hk stPre hsum hbuf_eq _ hcnt_ge
      have hle_m : ∀ s a, (stPre.transBuf s a).length ≤ p.m := by
        intro s a; rw [hbuf_eq]; exact evalState_transBuf_le_m p M.start _ s a
      have hcnt_le := bufCount_le p.m stPre.transBuf hle_m
      omega
    | succ rem ih =>
      intro r k hk stPre hsum hbuf_eq hst_eq hcnt_ge
      have hr_lt : r < p.R_max := by unfold AlgoParams.R_max; omega
      set E := empEscMDP (H := H) p.m_pos stPre.transBuf
      set rEsc := escReward (H := H) (isKnown p.m stPre.transBuf)
      set piExp := escOptDet hA1 E rEsc
      set pEsc := escV E rEsc (detToPolicy piExp) 0 (some M.start)
      by_cases hbreak : pEsc < p.delta_esc
      · refine ⟨k, hk, stPre, hbuf_eq, ?_, hbreak⟩
        rw [hst_eq]; unfold enterExplore
        simp only [hr_lt, ↓reduceIte]
        change (if pEsc < p.delta_esc then freezeAndEnterBackInd p M.start stPre else _) = _
        rw [if_pos hbreak]
      · push_neg at hbreak
        have hph0 : (stateAt p M tr k).phase =
            .steerOcc (.explore r piExp) (smoothDetPolicy p.gamma piExp) ⟨0, p.hH⟩ (fun _ _ => false) := by
          rw [hst_eq]; unfold enterExplore
          simp only [hr_lt, ↓reduceIte]
          change (if pEsc < p.delta_esc then freezeAndEnterBackInd p M.start stPre else _).phase = _
          rw [if_neg (not_lt_of_ge hbreak)]
        rcases steerBlock_accuracy p M htr hk hph0 with
          ⟨hkSteer, _, _, htv_steer, _, hph_roll, htb_steer, _, _, _, _, _⟩
        change (stateAt p M tr (k + H * (p.M_steer + 1))).phase = .exploreRollout r at hph_roll
        have hkRoll_lt : k + H * (p.M_steer + 1) < tr.length :=
          lt_length_of_phase_ne_done p M htr hkSteer (by rw [hph_roll]; intro hc; cases hc)
        have hbuf_steer : (stateAt p M tr (k + H * (p.M_steer + 1))).transBuf = stPre.transBuf := by
          rw [htb_steer, ← hbuf_eq]
        have hsim : |pEsc - escProb M (isKnown p.m stPre.transBuf) (detToPolicy piExp)| ≤ (H : ℝ) * p.eps_P := by
          rw [← escV_trueEscMDP_escReward M (isKnown p.m stPre.transBuf) (detToPolicy_valid piExp)]
          have hacc : ∀ s a, isKnown p.m stPre.transBuf s a = true →
              ∑ s' : Fin S, |empTrans p.m stPre.transBuf s a s' - M.trans s a s'| ≤ p.eps_P := by
            intro s a hkn
            rw [hbuf_eq] at hkn ⊢
            exact E_good_trans_l1_le p M htr hk s a hkn
          have hsim0 := escMDP_simulation p.m_pos M stPre.transBuf (le_of_lt p.eps_P_pos) hacc
            rEsc (detToPolicy_valid piExp)
            (escV_empEscMDP_escReward_mem_Icc p.m_pos stPre.transBuf (detToPolicy_valid piExp))
            0 (Nat.zero_le H) M.start
          simpa using hsim0
        have htv_smooth : trajTV M (detToPolicy piExp) (smoothDetPolicy p.gamma piExp) ≤
            ((A : ℝ) - 1) * (H : ℝ) * p.gamma := by
          have hAγ : (A : ℝ) * p.gamma ≤ 1 := by linarith only [p.A_gamma_le]
          have h1 := trajTV_le_sum_occ M (detToPolicy_valid piExp)
            (smoothDetPolicy_valid (le_of_lt p.gamma_pos) hAγ piExp)
          calc
            _ ≤ ∑ _h : Fin H, ((A : ℝ) - 1) * p.gamma := by
              refine le_trans h1 (Finset.sum_le_sum (fun h _ => le_of_eq ?_))
              calc
                ∑ s : Fin S, stateOcc M (detToPolicy piExp) h s *
                    actionTV (detToPolicy piExp h s) (smoothDetPolicy p.gamma piExp h s)
                    = ∑ s : Fin S, stateOcc M (detToPolicy piExp) h s * (((A : ℝ) - 1) * p.gamma) := by
                  apply Finset.sum_congr rfl; intro s _
                  rw [actionTV_detToPolicy_smooth hA1 (le_of_lt p.gamma_pos) piExp h s]
                _ = ((A : ℝ) - 1) * p.gamma := by
                  rw [← Finset.sum_mul, stateOcc_sum_one M (detToPolicy_valid piExp), one_mul]
            _ = ((A : ℝ) - 1) * (H : ℝ) * p.gamma := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have htv_tot : trajTV M (policyAt p M tr (k + H * (p.M_steer + 1))) (detToPolicy piExp) ≤
            p.eps_steer + ((A : ℝ) - 1) * (H : ℝ) * p.gamma := by
          have htri := trajTV_triangle M (policyAt p M tr (k + H * (p.M_steer + 1)))
            (smoothDetPolicy p.gamma piExp) (detToPolicy piExp)
          rw [trajTV_comm M (smoothDetPolicy p.gamma piExp) (detToPolicy piExp)] at htri
          linarith only [htri, htv_steer, htv_smooth]
        have hdiff_esc : |escProb M (isKnown p.m stPre.transBuf) (policyAt p M tr (k + H * (p.M_steer + 1))) -
            escProb M (isKnown p.m stPre.transBuf) (detToPolicy piExp)| ≤
            trajTV M (policyAt p M tr (k + H * (p.M_steer + 1))) (detToPolicy piExp) :=
          escProb_sub_le_trajTV M (isKnown p.m stPre.transBuf)
            (softmaxPolicy_valid hA1 (thetaAt p M tr (k + H * (p.M_steer + 1)))) (detToPolicy_valid piExp)
        have hsmooth_eq : ((A : ℝ) - 1) * (H : ℝ) * p.gamma = p.delta_esc / 4 - p.delta_esc / (4 * (A : ℝ)) := by
          have h1 := p.H_A_gamma_eq
          have hApos := p.A_pos
          have h2 : (H : ℝ) * p.gamma = p.delta_esc / (4 * (A : ℝ)) := by
            field_simp [ne_of_gt hApos] at h1 ⊢; linarith only [h1]
          calc
            ((A : ℝ) - 1) * (H : ℝ) * p.gamma = (H : ℝ) * (A : ℝ) * p.gamma - (H : ℝ) * p.gamma := by ring
            _ = p.delta_esc / 4 - p.delta_esc / (4 * (A : ℝ)) := by rw [h1, h2]
        have hesc_ge : p.delta_esc / 2 ≤
            escProb M (isKnown p.m (stateAt p M tr (k + H * (p.M_steer + 1))).transBuf)
              (policyAt p M tr (k + H * (p.M_steer + 1))) := by
          rw [hbuf_steer]
          rw [abs_le] at hsim hdiff_esc
          linarith only [hbreak, hsim.2, hdiff_esc.1, htv_tot, hsmooth_eq, p.H_mul_eps_P, p.eps_steer_lt_delta_esc_div_4A]
        rcases E_good_exp_at_k p M htr hkRoll_lt hph_roll hesc_ge with ⟨i, h_u, hunk⟩
        set kNext := k + H * (p.M_steer + 1) + 1
        have hdec_roll : decideState p (stateAt p M tr (k + H * (p.M_steer + 1))) =
            .run (fun _ _ _ => 0) 0 p.N_exp := by
          unfold decideState; rw [hph_roll]
        let stRoll := stateAt p M tr (k + H * (p.M_steer + 1))
        let stBase : AlgoState S A H :=
          { stRoll with
            shadow := shadowBatchUpdate stRoll.shadow (fun _ _ _ => 0) 0
              (stripBatch (tr[k + H * (p.M_steer + 1)]'hkRoll_lt))
            batch_count := stRoll.batch_count + 1 }
        let stNextPre : AlgoState S A H :=
          { stBase with
            transBuf := updateBufBatch p.m stBase.transBuf
              (stripBatch (tr[k + H * (p.M_steer + 1)]'hkRoll_lt)) }
        have hst_next : stateAt p M tr kNext = enterExplore p M.start (r + 1) stNextPre := by
          rw [stateAt_succ p M tr hkRoll_lt]
          unfold stepState; rw [hdec_roll]; dsimp only; rw [hph_roll]; dsimp only
          congr 1; dsimp only [stNextPre, stBase, stRoll]; rw [hph_roll]
        have hbuf_next : stNextPre.transBuf = (stateAt p M tr kNext).transBuf := by
          rw [hst_next]
          exact ((enterExplore_preserves_buf p M.start (r + 1) stNextPre).2.1).symm
        have hmem_i : (tr[k + H * (p.M_steer + 1)]'hkRoll_lt).2.1 i ∈
            stripBatch (tr[k + H * (p.M_steer + 1)]'hkRoll_lt) := by
          unfold stripBatch; exact List.mem_ofFn.mpr ⟨i, rfl⟩
        have hinc := (updateBufBatch_count_strict p.m
          (stripBatch (tr[k + H * (p.M_steer + 1)]'hkRoll_lt)) stRoll.transBuf).2
          ⟨(tr[k + H * (p.M_steer + 1)]'hkRoll_lt).2.1 i, hmem_i, h_u, hunk⟩
        have hcnt_next : r + 1 ≤ bufCount stNextPre.transBuf := by
          change r + 1 ≤ bufCount (updateBufBatch p.m stRoll.transBuf
            (stripBatch (tr[k + H * (p.M_steer + 1)]'hkRoll_lt)))
          rw [hbuf_steer] at hinc ⊢
          omega
        exact ih (r + 1) kNext hkRoll_lt stNextPre (by omega) hbuf_next hst_next hcnt_next
  let stInit0 : AlgoState S A H :=
    { phase := .done, shadow := fun _ _ _ => 0, transBuf := fun _ _ => [],
      frozenBuf := fun _ _ => [], reachSet := fun _ _ => false,
      coverPol := fun _ _ _ _ => ⟨0, hA1⟩, piHat := fun _ _ => ⟨0, hA1⟩,
      typeC_count := 0, batch_count := 0 }
  have hst0_eq : stateAt p M tr 0 = enterExplore p M.start 0 stInit0 := by
    rw [stateAt_zero]; rfl
  have hbuf0_eq : stInit0.transBuf = (stateAt p M tr 0).transBuf := by
    rw [hst0_eq]; exact ((enterExplore_preserves_buf p M.start 0 stInit0).2.1).symm
  rcases hfind (S * A * p.m + 1) 0 0 (Nat.zero_le _) stInit0 (by omega) hbuf0_eq hst0_eq (Nat.zero_le _) with
    ⟨kF, hkF, stExit, hbufExit, hstF_eq, hpEsc_lt⟩
  set E_end := empEscMDP (H := H) p.m_pos stExit.transBuf
  set known_end := isKnown p.m stExit.transBuf
  let cov : Fin H → Fin S → (Fin H → Fin S → Fin A) := fun h s => escOptDet hA1 E_end (reachReward h s)
  let rSet : Fin H → Fin S → Bool := fun h s =>
    decide (4 * p.delta_esc ≤ escV E_end (reachReward h s) (detToPolicy (cov h s)) 0 (some M.start))
  let stFrozen : AlgoState S A H :=
    { stExit with frozenBuf := stExit.transBuf, reachSet := rSet, coverPol := cov }
  have hacc_end : ∀ s a, known_end s a = true →
      ∑ s' : Fin S, |empTrans p.m stExit.transBuf s a s' - M.trans s a s'| ≤ p.eps_P := by
    intro s a hkn
    dsimp only [known_end] at hkn
    rw [hbufExit] at hkn ⊢
    exact E_good_trans_l1_le p M htr hkF s a hkn
  have hpol_bd : ∀ π : MarkovPolicy S A H, IsValidPolicy π →
      escProb M known_end π < (5 / 4 : ℝ) * p.delta_esc ∧
      ∀ h s, |escV E_end (reachReward h s) π 0 (some M.start) - stateOcc M π h s| ≤
        (3 / 2 : ℝ) * p.delta_esc := by
    intro π hπ
    have hopt_le : escV E_end (escReward known_end) π 0 (some M.start) < p.delta_esc := by
      have h1 := escV_le_escVopt hA1 E_end (escReward known_end) hπ 0 (Nat.zero_le H) M.start
      have h2 := escV_escOptDet hA1 E_end (escReward known_end) 0 (Nat.zero_le H) M.start
      linarith only [h1, h2, hpEsc_lt]
    have hsim_esc : |escV E_end (escReward known_end) π 0 (some M.start) - escProb M known_end π| ≤
        (H : ℝ) * p.eps_P := by
      rw [← escV_trueEscMDP_escReward M known_end hπ]
      simpa using escMDP_simulation p.m_pos M stExit.transBuf (le_of_lt p.eps_P_pos) hacc_end
        (escReward known_end) hπ (escV_empEscMDP_escReward_mem_Icc p.m_pos stExit.transBuf hπ)
        0 (Nat.zero_le H) M.start
    have hesc_lt : escProb M known_end π < (5 / 4 : ℝ) * p.delta_esc := by
      rw [abs_le] at hsim_esc
      linarith only [hopt_le, hsim_esc.1, p.H_mul_eps_P]
    refine ⟨hesc_lt, fun h s => ?_⟩
    have hsim_r : |escV E_end (reachReward h s) π 0 (some M.start) -
        escV (trueEscMDP M known_end) (reachReward h s) π 0 (some M.start)| ≤ (H : ℝ) * p.eps_P := by
      simpa using escMDP_simulation p.m_pos M stExit.transBuf (le_of_lt p.eps_P_pos) hacc_end
        (reachReward h s) hπ (escV_reachReward_mem_Icc E_end h s hπ).2.2 0 (Nat.zero_le H) M.start
    have htrue_r := escV_trueEscMDP_reachReward_sub M known_end hπ h s
    have htri := abs_sub_le (escV E_end (reachReward h s) π 0 (some M.start))
      (escV (trueEscMDP M known_end) (reachReward h s) π 0 (some M.start)) (stateOcc M π h s)
    linarith only [htri, hsim_r, htrue_r, hesc_lt, p.H_mul_eps_P]
  refine ⟨kF, hkF, stFrozen, hstF_eq, hpol_bd, ?_, ?_⟩
  · intro h s hreach
    have hge : 4 * p.delta_esc ≤ escV E_end (reachReward h s) (detToPolicy (cov h s)) 0 (some M.start) :=
      of_decide_eq_true hreach
    have hdiff := (hpol_bd (detToPolicy (cov h s)) (detToPolicy_valid _)).2 h s
    rw [abs_le] at hdiff
    linarith only [hge, hdiff.2]
  · intro h s hfalse π hπ
    have hlt : escV E_end (reachReward h s) (detToPolicy (cov h s)) 0 (some M.start) <
        4 * p.delta_esc := lt_of_not_ge (of_decide_eq_false hfalse)
    have hopt := escV_le_escVopt hA1 E_end (reachReward h s) hπ 0 (Nat.zero_le H) M.start
    have hdet := escV_escOptDet hA1 E_end (reachReward h s) 0 (Nat.zero_le H) M.start
    have hdiff := (hpol_bd π hπ).2 h s
    rw [abs_le] at hdiff
    linarith only [hlt, hopt, hdet, hdiff.1, p.delta_esc_pos]

-- Section 18: Lemma 9 (Exact Log-Ratio Decoding and BackwardInduction Correctness)

-- 18.1 Exact Centered Log-Ratio Identity (Eq. 9)
lemma log_ratio_centered_eq {A : ℕ} (hA : 1 ≤ A) (θ Δ : Fin A → ℝ) (hperp : InOnePerp Δ) (a : Fin A) :
    Real.log (softmax (fun a' => θ a' + Δ a') a / softmax θ a) -
      (∑ a' : Fin A, Real.log (softmax (fun a'' => θ a'' + Δ a'') a' / softmax θ a')) / (A : ℝ) = Δ a := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  set Z0 : ℝ := ∑ a' : Fin A, Real.exp (θ a')
  set Z1 : ℝ := ∑ a' : Fin A, Real.exp (θ a' + Δ a')
  have hZ0 : 0 < Z0 :=
    Finset.sum_pos (fun a' _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
  have hZ1 : 0 < Z1 :=
    Finset.sum_pos (fun a' _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hA⟩⟩)
  have hlog : ∀ a' : Fin A,
      Real.log (softmax (fun a'' => θ a'' + Δ a'') a' / softmax θ a') =
        Δ a' + Real.log (Z0 / Z1) := by
    intro a'
    have hrat : softmax (fun a'' => θ a'' + Δ a'') a' / softmax θ a' =
        Real.exp (Δ a') * (Z0 / Z1) := by
      unfold softmax
      change (Real.exp (θ a' + Δ a') / Z1) / (Real.exp (θ a') / Z0) = _
      rw [Real.exp_add]
      field_simp [ne_of_gt hZ0, ne_of_gt hZ1, ne_of_gt (Real.exp_pos (θ a'))]
    rw [hrat, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (div_pos hZ0 hZ1)), Real.log_exp]
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [show ∑ a' : Fin A, Δ a' = 0 from hperp, zero_add, mul_div_cancel_left₀ _ (ne_of_gt hApos)]
  ring

-- 18.2 Mean Value Theorem Lipschitz Bound for Real.log on [c, infty)
lemma abs_log_sub_log_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ (1 / c) * |x - y| := by
  have hle : ∀ u v : ℝ, c ≤ u → u ≤ v → |Real.log u - Real.log v| ≤ (1 / c) * |u - v| := by
    intro u v hcu huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hcont : ContinuousOn Real.log (Set.Icc u v) :=
        Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_of_lt_of_le hc (le_trans hcu ht.1)))
      have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt Real.log t⁻¹ t :=
        fun t ht => Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hc (le_trans hcu (le_of_lt ht.1))))
      rcases exists_hasDerivAt_eq_slope Real.log (fun t => t⁻¹) hlt hcont hderiv with
        ⟨ξ, ⟨huξ, _⟩, hslope⟩
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hc (le_trans hcu (le_of_lt huξ))
      have hcξ : c ≤ ξ := le_trans hcu (le_of_lt huξ)
      have hinv : ξ⁻¹ ≤ 1 / c := by
        rw [one_div]; exact inv_anti₀ hc hcξ
      have hdiff : Real.log v - Real.log u = ξ⁻¹ * (v - u) :=
        ((eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).mp hslope).symm
      rw [abs_sub_comm (Real.log u), abs_sub_comm u, hdiff,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hξ_pos)), abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hinv (le_of_lt (sub_pos.mpr hlt))
  rcases le_total x y with hxy | hyx
  · exact hle x y hx hxy
  · rw [abs_sub_comm, abs_sub_comm x y]; exact hle y x hy hyx

-- 18.3 Ratio Accuracy for Empirical Conditional Action Probabilities
lemma empCondAct_sub_le {δ εm q qhat pa qsa : ℝ} (hδ : 0 < δ) (hεm1 : εm ≤ 1)
    (hq : δ ≤ q) (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1)
    (h1 : |qhat - q| ≤ (1 / 4 : ℝ) * δ * εm) (h2 : |qsa - q * pa| ≤ (1 / 4 : ℝ) * δ * εm) :
    0 < qhat ∧ |qsa / qhat - pa| ≤ εm := by
  have hεm0 : 0 ≤ εm := by
    have h0 := le_trans (abs_nonneg (qhat - q)) h1
    nlinarith only [h0, hδ]
  have hqhat_ge : δ / 2 ≤ qhat := by
    rw [abs_le] at h1
    nlinarith only [h1.1, hq, hδ, hεm1]
  have hqhat_pos : 0 < qhat := by linarith only [hqhat_ge, hδ]
  refine ⟨hqhat_pos, ?_⟩
  have hrew : qsa / qhat - pa = ((qsa - q * pa) + pa * (q - qhat)) / qhat := by
    field_simp [ne_of_gt hqhat_pos]; ring
  rw [hrew, abs_div, abs_of_pos hqhat_pos]
  have hnum : |(qsa - q * pa) + pa * (q - qhat)| ≤ (1 / 2 : ℝ) * δ * εm := by
    have htri := abs_add_le (qsa - q * pa) (pa * (q - qhat))
    rw [abs_mul, abs_of_nonneg hpa0, abs_sub_comm q qhat] at htri
    have hpa_bd : pa * |qhat - q| ≤ 1 * ((1 / 4 : ℝ) * δ * εm) :=
      mul_le_mul hpa1 h1 (abs_nonneg _) (by norm_num)
    linarith only [htri, h2, hpa_bd]
  calc
    |(qsa - q * pa) + pa * (q - qhat)| / qhat
        ≤ ((1 / 2 : ℝ) * δ * εm) / qhat := div_le_div_of_nonneg_right hnum (le_of_lt hqhat_pos)
    _ ≤ ((1 / 2 : ℝ) * δ * εm) / (δ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hqhat_ge
    _ = εm := by field_simp [ne_of_gt hδ]

-- 18.4 Suffix-Return Conditional Expectation Formula via sum_trajProb_suffix
lemma sum_trajProb_event_and_suffix {S A H : ℕ} (M : TabularMDP S A H)
    {π : MarkovPolicy S A H} (hπ : IsValidPolicy π) (h : Fin H) (s : Fin S) (a : Fin A) :
    let E : Finset (Traj S A H) := Finset.univ.filter (fun τ => τ.states h.castSucc = s ∧ τ.actions h = a)
    let Z : Traj S A H → ℝ := fun τ =>
      ∑ h' : Fin H, if h.1 ≤ h'.1 then M.meanReward (τ.states h'.castSucc) (τ.actions h') else 0
    (∑ τ ∈ E, trajProb M π τ = stateOcc M π h s * π h s a) ∧
    (∑ τ ∈ E, trajProb M π τ * Z τ =
      stateOcc M π h s * π h s a * Qval M (fun _ s' a' => M.meanReward s' a') π h s a) := by
  dsimp only
  let f : Fin S → Fin A → ℝ := fun s' a' => if s' = s ∧ a' = a then 1 else 0
  constructor
  · let ρ1 : Fin H → Fin S → Fin A → ℝ := fun h' _ _ => if h' = h then 1 else 0
    have hsum := sum_trajProb_suffix M ρ1 hπ h f
    have hQ1 : Qval M ρ1 π h s a = 1 := by
      have hVgt : ∀ k, k ≤ H → h.1 < k → ∀ s' : Fin S, Vval M ρ1 π k s' = 0 := by
        suffices hrem : ∀ rem : ℕ, rem ≤ H → h.1 < H - rem → ∀ s' : Fin S,
            Vval M ρ1 π (H - rem) s' = 0 by
          intro k hk hlt s'; have h1 := hrem (H - k) (by omega) (by omega) s'
          rwa [show H - (H - k) = k by omega] at h1
        intro rem; induction rem with
        | zero => intro _ _ s'; simp [Vval_H]
        | succ rem ih =>
          intro hle hlt s'
          let h' : Fin H := ⟨H - (rem + 1), by omega⟩
          have hne : h' ≠ h := fun hc => by have := congrArg Fin.val hc; dsimp [h'] at this; omega
          have hstep : h'.1 + 1 = H - rem := by dsimp [h']; omega
          rw [show H - (rem + 1) = h'.1 from rfl, Vval_eq_sum_Qval]
          apply Finset.sum_eq_zero; intro a' _
          unfold Qval; rw [hstep]
          have hr0 : ρ1 h' s' a' = 0 := by simp [ρ1, hne]
          simp [hr0, ih (by omega) (by omega)]
      unfold Qval
      have h0 : ∀ s' : Fin S, Vval M ρ1 π (h.1 + 1) s' = 0 :=
        fun s' => hVgt (h.1 + 1) h.2 (Nat.lt_succ_self _) s'
      simp [ρ1, h0]
    have hlhs : ∑ τ : Traj S A H, trajProb M π τ * f (τ.states h.castSucc) (τ.actions h) *
        (∑ h' : Fin H, if h.1 ≤ h'.1 then ρ1 h' (τ.states h'.castSucc) (τ.actions h') else 0) =
        ∑ τ ∈ Finset.univ.filter (fun τ : Traj S A H => τ.states h.castSucc = s ∧ τ.actions h = a),
          trajProb M π τ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro τ _
      have hone : (∑ h' : Fin H, if h.1 ≤ h'.1 then ρ1 h' (τ.states h'.castSucc) (τ.actions h') else 0) = 1 := by
        have hterm : ∀ h' : Fin H,
            (if h.1 ≤ h'.1 then ρ1 h' (τ.states h'.castSucc) (τ.actions h') else 0) =
            if h' = h then 1 else 0 := by
          intro h'
          by_cases heq : h' = h
          · subst heq; simp [ρ1]
          · simp [ρ1, heq]
        simp_rw [hterm]; simp
      rw [hone, mul_one]; dsimp only [f]; split_ifs <;> ring
    have hrhs : ∑ s' : Fin S, stateOcc M π h s' * ∑ a' : Fin A, π h s' a' * f s' a' * Qval M ρ1 π h s' a' =
        stateOcc M π h s * π h s a := by
      have hinner : ∀ s' : Fin S,
          ∑ a' : Fin A, π h s' a' * f s' a' * Qval M ρ1 π h s' a' =
          if s' = s then π h s a * Qval M ρ1 π h s a else 0 := by
        intro s'
        by_cases hs : s' = s
        · subst hs; simp only [↓reduceIte, f, true_and]
          have hterm : ∀ a' : Fin A, π h s' a' * (if a' = a then (1 : ℝ) else 0) * Qval M ρ1 π h s' a' =
              if a' = a then π h s' a * Qval M ρ1 π h s' a else 0 := by
            intro a'; by_cases ha : a' = a <;> simp [ha]
          simp_rw [hterm]; simp
        · simp only [hs, ↓reduceIte, f, false_and, mul_zero, zero_mul, Finset.sum_const_zero]
      simp_rw [hinner, mul_ite, mul_zero]; simp [hQ1]
    rw [← hlhs, hsum, hrhs]
  · have hsum := sum_trajProb_suffix M (fun _ s' a' => M.meanReward s' a') hπ h f
    have hlhs : ∑ τ : Traj S A H, trajProb M π τ * f (τ.states h.castSucc) (τ.actions h) *
        (∑ h' : Fin H, if h.1 ≤ h'.1 then M.meanReward (τ.states h'.castSucc) (τ.actions h') else 0) =
        ∑ τ ∈ Finset.univ.filter (fun τ : Traj S A H => τ.states h.castSucc = s ∧ τ.actions h = a),
          trajProb M π τ * (∑ h' : Fin H, if h.1 ≤ h'.1 then M.meanReward (τ.states h'.castSucc) (τ.actions h') else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro τ _
      dsimp only [f]; split_ifs <;> ring
    have hrhs : ∑ s' : Fin S, stateOcc M π h s' *
        ∑ a' : Fin A, π h s' a' * f s' a' * Qval M (fun _ s'' a'' => M.meanReward s'' a'') π h s' a' =
        stateOcc M π h s * π h s a * Qval M (fun _ s'' a'' => M.meanReward s'' a'') π h s a := by
      have hinner : ∀ s' : Fin S,
          ∑ a' : Fin A, π h s' a' * f s' a' * Qval M (fun _ s'' a'' => M.meanReward s'' a'') π h s' a' =
          if s' = s then π h s a * Qval M (fun _ s'' a'' => M.meanReward s'' a'') π h s a else 0 := by
        intro s'
        by_cases hs : s' = s
        · subst hs; simp only [↓reduceIte, f, true_and]
          have hterm : ∀ a' : Fin A, π h s' a' * (if a' = a then (1 : ℝ) else 0) *
              Qval M (fun _ s'' a'' => M.meanReward s'' a'') π h s' a' =
              if a' = a then π h s' a * Qval M (fun _ s'' a'' => M.meanReward s'' a'') π h s' a else 0 := by
            intro a'; by_cases ha : a' = a <;> simp [ha]
          simp_rw [hterm]; simp
        · simp only [hs, ↓reduceIte, f, false_and, mul_zero, zero_mul, Finset.sum_const_zero]
      simp_rw [hinner, mul_ite, mul_zero]; simp [mul_assoc]
    rw [← hlhs, hsum, hrhs]

-- 18.5 Single-Step Probe & Log-Ratio Decoding Accuracy (Steps 1-4 of Lemma 9)
lemma probe_step_Q_accuracy {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {k1 : ℕ} (hk1 : k1 ≤ tr.length)
    {idx : ℕ} {h : Fin H} {s : Fin S} {cov piHatFinal : Fin H → Fin S → Fin A}
    (hcov : (5 / 2 : ℝ) * p.delta_esc ≤ stateOcc M (detToPolicy cov) h s)
    (hph_m0 : (stateAt p M tr k1).phase = .backIndMeas0 idx h s)
    (htv_probe : trajTV M (policyAt p M tr k1) (probeTargetPolicy p cov piHatFinal h) ≤ p.eps_steer)
    (hpart1_probe : ∀ (h' : Fin H) (s' : Fin S), (9 / 4 : ℝ) * p.delta_esc ≤
      stateOcc M (probeTargetPolicy p cov piHatFinal h) h' s' →
      l2Norm (fun a => thetaAt p M tr k1 h' s' a - targetLogits (probeTargetPolicy p cov piHatFinal h) h' s' a) ≤
        2 * p.delta_target ∧
      2 * p.delta_esc ≤ stateOcc M (policyAt p M tr k1) h' s') :
    ∃ (hk1_lt : k1 < tr.length) (hk2_lt : k1 + 1 < tr.length) (hk3_lt : k1 + 2 < tr.length),
      let p0 := empCondAct h s (stripBatch (tr[k1]'hk1_lt))
      let p1 := empCondAct h s (stripBatch (tr[k1 + 2]'hk3_lt))
      let aStar := argmaxFin (by have := p.hA; omega) (decodeAdv p p0 p1)
      (stateAt p M tr (k1 + 1)).phase = .backIndProbe idx h s p0 ∧
      (stateAt p M tr (k1 + 2)).phase = .backIndMeas1 idx h s p0 ∧
      (stateAt p M tr (k1 + 2)).reachSet = (stateAt p M tr k1).reachSet ∧
      (stateAt p M tr (k1 + 2)).coverPol = (stateAt p M tr k1).coverPol ∧
      (stateAt p M tr (k1 + 2)).frozenBuf = (stateAt p M tr k1).frozenBuf ∧
      (stateAt p M tr (k1 + 2)).piHat = (stateAt p M tr k1).piHat ∧
      ∀ a : Fin A,
        Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a -
        Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s aStar ≤
          ε / (5 * (H : ℝ)) := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hApos := p.A_pos
  have hHpos := p.H_pos
  have hd_pos := p.delta_esc_pos
  have hk1_lt : k1 < tr.length :=
    lt_length_of_phase_ne_done p M htr hk1 (by rw [hph_m0]; intro hc; cases hc)
  have hdec0 : decideState p (stateAt p M tr k1) = .run (fun _ _ _ => 0) 0 p.B_meas := by
    unfold decideState; rw [hph_m0]
  set p0 := empCondAct h s (stripBatch (tr[k1]'hk1_lt))
  have hth_eq1 : thetaAt p M tr (k1 + 1) = thetaAt p M tr k1 := by
    rw [thetaAt_succ p M tr hk1_lt, hdec0]; funext h' s' a'; simp [reinforceBatchUpdate]
  let stK1 := stateAt p M tr k1
  have hst1 : stateAt p M tr (k1 + 1) =
      { stK1 with
        phase := .backIndProbe idx h s p0
        shadow := shadowBatchUpdate stK1.shadow (fun _ _ _ => 0) 0
          (stripBatch (tr[k1]'hk1_lt))
        batch_count := stK1.batch_count + 1 } := by
    rw [stateAt_succ p M tr hk1_lt]; unfold stepState; rw [hdec0, hph_m0]
  have hph_pr : (stateAt p M tr (k1 + 1)).phase = .backIndProbe idx h s p0 := by rw [hst1]
  have hk2_lt : k1 + 1 < tr.length :=
    lt_length_of_phase_ne_done p M htr hk1_lt (by rw [hph_pr]; intro hc; cases hc)
  have hdec1 : decideState p (stateAt p M tr (k1 + 1)) = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
    unfold decideState; rw [hph_pr]
  let stK2 := stateAt p M tr (k1 + 1)
  have hst2 : stateAt p M tr (k1 + 2) =
      { stK2 with
        phase := .backIndMeas1 idx h s p0
        shadow := shadowBatchUpdate stK2.shadow (fun _ _ _ => 0) p.eta_probe
          (stripBatch (tr[k1 + 1]'hk2_lt))
        typeC_count := stK2.typeC_count + 1
        batch_count := stK2.batch_count + 1 } := by
    rw [stateAt_succ p M tr hk2_lt]; unfold stepState; rw [hdec1, hph_pr]
  have hph_m1 : (stateAt p M tr (k1 + 2)).phase = .backIndMeas1 idx h s p0 := by rw [hst2]
  have hk3_lt : k1 + 2 < tr.length :=
    lt_length_of_phase_ne_done p M htr hk2_lt (by rw [hph_m1]; intro hc; cases hc)
  refine ⟨hk1_lt, hk2_lt, hk3_lt, hph_pr, hph_m1,
    by rw [hst2]; dsimp only [stK2]; rw [hst1],
    by rw [hst2]; dsimp only [stK2]; rw [hst1],
    by rw [hst2]; dsimp only [stK2]; rw [hst1],
    by rw [hst2]; dsimp only [stK2]; rw [hst1], ?_⟩
  -- Step 1: Reachability & near-uniformity at (h, s)
  set piProbe := probeTargetPolicy p cov piHatFinal h
  have hpiProbe_val : IsValidPolicy piProbe := probeTargetPolicy_valid p cov piHatFinal h
  have hreach_probe : (9 / 4 : ℝ) * p.delta_esc ≤ stateOcc M piProbe h s := by
    have hAγ : (A : ℝ) * p.gamma ≤ 1 := by linarith only [p.A_gamma_le]
    have htv_pre : prefixTV M (detToPolicy cov) piProbe h.1 (Nat.le_of_lt h.2) ≤ p.delta_esc / 4 := by
      have h1 := prefixTV_le_sum M (detToPolicy_valid cov) hpiProbe_val h.1 (Nat.le_of_lt h.2)
      calc
        _ ≤ ∑ _h' : Fin H, (A : ℝ) * p.gamma := by
          refine le_trans h1 (Finset.sum_le_sum (fun h' _ => ?_))
          split_ifs with hlt
          · calc
              ∑ s' : Fin S, stateOcc M (detToPolicy cov) h' s' * actionTV (detToPolicy cov h' s') (piProbe h' s')
                  ≤ ∑ s' : Fin S, stateOcc M (detToPolicy cov) h' s' * ((A : ℝ) * p.gamma) := by
                apply Finset.sum_le_sum; intro s' _
                refine mul_le_mul_of_nonneg_left ?_ (stateOcc_nonneg M (detToPolicy_valid cov) h' s')
                have heq_s : piProbe h' s' = smoothDetPolicy p.gamma cov h' s' := by
                  funext a; simp [piProbe, probeTargetPolicy, hlt]
                rw [heq_s, actionTV_detToPolicy_smooth hA1 (le_of_lt p.gamma_pos) cov h' s']
                linarith only [p.gamma_pos]
              _ = (A : ℝ) * p.gamma := by
                rw [← Finset.sum_mul, stateOcc_sum_one M (detToPolicy_valid cov), one_mul]
          · have := p.gamma_pos; positivity
        _ = (H : ℝ) * (A : ℝ) * p.gamma := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = p.delta_esc / 4 := p.H_A_gamma_eq
    have hdiff := stateOcc_sub_le_prefixTV M (detToPolicy_valid cov) hpiProbe_val h s
    rw [abs_le] at hdiff
    linarith only [hcov, hdiff.2, htv_pre]
  rcases hpart1_probe h s hreach_probe with ⟨hl2_k1, hd_k1⟩
  have hl2_zero : l2Norm (thetaAt p M tr k1 h s) ≤ 2 * p.delta_target := by
    have htar0 : ∀ a, targetLogits piProbe h s a = 0 := targetLogits_probeTargetPolicy_h0 p cov piHatFinal h s
    simpa [htar0] using hl2_k1
  set π0 := policyAt p M tr k1
  set π1 := policyAt p M tr (k1 + 2)
  have hp0_ge : ∀ a : Fin A, 1 / (2 * (A : ℝ)) ≤ π0 h s a := by
    intro a
    have hsp : vecSpan hA1 (thetaAt p M tr k1 h s) ≤ 4 * p.delta_target := by
      have h1 := vecSpan_add_le_l2 hA1 (fun _ : Fin A => (0 : ℝ)) (thetaAt p M tr k1 h s)
      simp only [zero_add, vecSpan_zero] at h1
      linarith only [h1, hl2_zero]
    have hsp15 : vecSpan hA1 (thetaAt p M tr k1 h s) ≤ 1 / 5 := by
      linarith only [hsp, p.two_delta_target_le_tenth]
    have hlb := softmax_ge_inv_card_exp_neg_span hA1 (thetaAt p M tr k1 h s) a
    have hexp : (1 : ℝ) / 2 ≤ Real.exp (-vecSpan hA1 (thetaAt p M tr k1 h s)) := by
      have h1 : (1 : ℝ) / 2 ≤ (Real.exp (1 / 5 : ℝ))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.exp_pos _) exp_fifth_le_two
      rw [← Real.exp_neg] at h1
      exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hsp15]))
    calc
      1 / (2 * (A : ℝ)) = (1 / (A : ℝ)) * (1 / 2) := by field_simp [ne_of_gt hApos]
      _ ≤ (1 / (A : ℝ)) * Real.exp (-vecSpan hA1 (thetaAt p M tr k1 h s)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ π0 h s a := hlb
  have hstepC_inf : ∀ h' s' a', |thetaAt p M tr (k1 + 2) h' s' a' - thetaAt p M tr k1 h' s' a'| ≤
      p.eta_probe * (H : ℝ) := by
    intro h' s' a'
    have h1 := (typeC_step_bounds p M htr hk2_lt hph_pr h' s').2 a'
    rwa [hth_eq1] at h1
  have hp1_ge : ∀ a : Fin A, 1 / (2 * (A : ℝ)) ≤ π1 h s a := by
    intro a
    have hsp0 : vecSpan hA1 (thetaAt p M tr k1 h s) ≤ 4 * p.delta_target := by
      have h1 := vecSpan_add_le_l2 hA1 (fun _ : Fin A => (0 : ℝ)) (thetaAt p M tr k1 h s)
      simp only [zero_add, vecSpan_zero] at h1; linarith only [h1, hl2_zero]
    have hsp1 : vecSpan hA1 (thetaAt p M tr (k1 + 2) h s) ≤ 1 / 4 := by
      have h1 := vecSpan_add_le hA1 (thetaAt p M tr k1 h s)
        (fun a' => thetaAt p M tr (k1 + 2) h s a' - thetaAt p M tr k1 h s a')
      have hrew : (fun a' => thetaAt p M tr k1 h s a' +
          (thetaAt p M tr (k1 + 2) h s a' - thetaAt p M tr k1 h s a')) =
          thetaAt p M tr (k1 + 2) h s := by funext a'; ring
      rw [hrew] at h1
      have hlinf : linfNorm hA1 (fun a' => thetaAt p M tr (k1 + 2) h s a' - thetaAt p M tr k1 h s a') ≤
          p.eta_probe * (H : ℝ) :=
        Finset.sup'_le _ _ (fun a' _ => hstepC_inf h s a')
      linarith only [h1, hsp0, hlinf, p.probe_span_le_quarter]
    have hlb := softmax_ge_inv_card_exp_neg_span hA1 (thetaAt p M tr (k1 + 2) h s) a
    have hexp : (1 : ℝ) / 2 ≤ Real.exp (-vecSpan hA1 (thetaAt p M tr (k1 + 2) h s)) := by
      have h1 : (1 : ℝ) / 2 ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.exp_pos _) exp_quarter_le_two
      rw [← Real.exp_neg] at h1
      exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hsp1]))
    calc
      1 / (2 * (A : ℝ)) = (1 / (A : ℝ)) * (1 / 2) := by field_simp [ne_of_gt hApos]
      _ ≤ (1 / (A : ℝ)) * Real.exp (-vecSpan hA1 (thetaAt p M tr (k1 + 2) h s)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ π1 h s a := hlb
  have hd_k2 : p.delta_esc ≤ stateOcc M π1 h s := by
    have hpre_ratio : ∀ (τ : PrefixTraj S A h.1),
        Real.exp (-2 * (h.1 : ℝ) * (p.eta_probe * (H : ℝ))) * prefixProb M π0 h.1 (Nat.le_of_lt h.2) τ ≤
          prefixProb M π1 h.1 (Nat.le_of_lt h.2) τ := by
      intro τ
      rw [prefixProb_eq_prod, prefixProb_eq_prod]
      have hprod_le : (∏ _i : Fin h.1, Real.exp (-2 * (p.eta_probe * (H : ℝ)))) *
          (∏ i : Fin h.1, π0 ⟨i.1, lt_trans i.2 h.2⟩ (τ.states i.castSucc) (τ.actions i) *
            M.trans (τ.states i.castSucc) (τ.actions i) (τ.states i.succ)) ≤
          ∏ i : Fin h.1, π1 ⟨i.1, lt_trans i.2 h.2⟩ (τ.states i.castSucc) (τ.actions i) *
            M.trans (τ.states i.castSucc) (τ.actions i) (τ.states i.succ) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod
        · intro i _
          exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (mul_nonneg ((softmaxPolicy_valid hA1 _).1 _ _ _) (M.trans_nonneg _ _ _))
        · intro i _
          have hrat := (softmax_ratio_bounds hA1 (Δ := p.eta_probe * (H : ℝ))
            (fun a' => hstepC_inf ⟨i.1, lt_trans i.2 h.2⟩ (τ.states i.castSucc) a')
            (τ.actions i)).1
          have hmul := mul_le_mul_of_nonneg_right hrat (M.trans_nonneg (τ.states i.castSucc) (τ.actions i) (τ.states i.succ))
          dsimp only [π0, π1, policyAt, softmaxPolicy] at hmul ⊢
          linarith only [hmul]
      have hexp_prod : ∏ _i : Fin h.1, Real.exp (-2 * (p.eta_probe * (H : ℝ))) =
          Real.exp (-2 * (h.1 : ℝ) * (p.eta_probe * (H : ℝ))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp_prod] at hprod_le
      by_cases hs0 : τ.states 0 = M.start
      · simp only [hs0, ↓reduceIte, one_mul]; exact hprod_le
      · simp [hs0]
    have hocc_ratio : Real.exp (-2 * (H : ℝ) * (p.eta_probe * (H : ℝ))) * stateOcc M π0 h s ≤
        stateOcc M π1 h s := by
      have hπ0_val : IsValidPolicy π0 := softmaxPolicy_valid hA1 (thetaAt p M tr k1)
      have hπ1_val : IsValidPolicy π1 := softmaxPolicy_valid hA1 (thetaAt p M tr (k1 + 2))
      rw [stateOcc_eq_prefix M hπ0_val h s,
        stateOcc_eq_prefix M hπ1_val h s, Finset.mul_sum]
      apply Finset.sum_le_sum; intro τ _
      split_ifs
      · have hexp_mono : Real.exp (-2 * (H : ℝ) * (p.eta_probe * (H : ℝ))) ≤
            Real.exp (-2 * (h.1 : ℝ) * (p.eta_probe * (H : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hhH : (h.1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.le_of_lt h.2
          have hηH : 0 ≤ p.eta_probe * (H : ℝ) := by have := p.eta_probe_pos; positivity
          nlinarith only [hhH, hηH]
        exact le_trans (mul_le_mul_of_nonneg_right hexp_mono (prefixProb_nonneg M hπ0_val _ _ τ))
          (hpre_ratio τ)
      · rw [mul_zero]
    have hhalf := p.probe_occ_decay_ge_half
    have hmul := mul_le_mul hhalf hd_k1 (by positivity) (le_of_lt (Real.exp_pos _))
    linarith only [hocc_ratio, hmul]
  -- Step 2 & Step 3: Exact log-ratio identity and measurement decoding error
  set p1 := empCondAct h s (stripBatch (tr[k1 + 2]'hk3_lt))
  set ghat : Fin A → ℝ := fun a =>
    (∑ i : Fin (tr[k1 + 1]'hk2_lt).1, (tr[k1 + 1]'hk2_lt).2.2 i *
      epLogGrad (thetaAt p M tr k1) ((tr[k1 + 1]'hk2_lt).2.1 i) h s a) / ((tr[k1 + 1]'hk2_lt).1 : ℝ)
  set Δ : Fin A → ℝ := fun a => thetaAt p M tr (k1 + 2) h s a - thetaAt p M tr k1 h s a
  have hΔ_eq : ∀ a : Fin A, Δ a = p.eta_probe * ghat a := by
    intro a
    dsimp only [Δ, ghat]
    rw [thetaAt_succ p M tr hk2_lt, hdec1, hth_eq1]
    unfold reinforceBatchUpdate
    simp only [pathBonus, Finset.sum_const_zero, add_zero, add_sub_cancel_left]
    ring
  have hΔ_perp : InOnePerp Δ := by
    unfold InOnePerp
    dsimp only [Δ, thetaAt]
    rw [Finset.sum_sub_distrib,
      inOnePerp_currentLogits hA1 reinforceBonusRule M.start ε (tr.take (k1 + 2)) h s,
      inOnePerp_currentLogits hA1 reinforceBonusRule M.start ε (tr.take k1) h s, sub_self]
  have hghat_abs : ∀ a : Fin A, |ghat a| ≤ (H : ℝ) := by
    intro a
    have hB : (tr[k1 + 1]'hk2_lt).1 = p.B_probe := batch_size_eq_of_decideState p M htr hk2_lt hdec1
    have hBpos : (0 : ℝ) < ((tr[k1 + 1]'hk2_lt).1 : ℝ) := by rw [hB]; exact_mod_cast p.B_probe_pos
    have hY := allReturnsValid_getElem htr.2.2.1 hk2_lt
    dsimp only [ghat]
    rw [abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ _i : Fin (tr[k1 + 1]'hk2_lt).1, (H : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul, abs_of_nonneg (hY i).1]
        have hg1 : |epLogGrad (thetaAt p M tr k1) ((tr[k1 + 1]'hk2_lt).2.1 i) h s a| ≤ 1 :=
          abs_le.mpr (epLogGrad_mem_Icc hA1 _ _ h s a)
        exact le_trans (mul_le_of_le_one_right (hY i).1 hg1) (hY i).2
      _ = (H : ℝ) * ((tr[k1 + 1]'hk2_lt).1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hεm1 : p.eps_meas ≤ 1 := by
    have h1 := p.eps_meas_le_inv_4A
    have h2 : 1 / (4 * (A : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [p.A_ge_two]
    exact le_trans h1 h2
  have htau_eq : p.tau = (1 / 4 : ℝ) * p.delta_esc * p.eps_meas := by
    unfold AlgoParams.tau; ring
  have hp0_acc : ∀ a : Fin A, |p0 a - π0 h s a| ≤ p.eps_meas ∧ 1 / (4 * (A : ℝ)) ≤ p0 a := by
    intro a
    have hm0 := E_good_meas0_at_k p M htr hk1_lt hph_m0
    have hres := empCondAct_sub_le (q := stateOcc M π0 h s) (pa := π0 h s a)
      hd_pos hεm1 (by linarith only [hd_k1, hd_pos])
      ((softmaxPolicy_valid hA1 _).1 h s a) (softmax_le_one hA1 _ a)
      (by rw [← htau_eq]; exact hm0.1)
      (by rw [← htau_eq]; exact hm0.2 a)
    have hp0_eq : p0 a = empJoint h (stripBatch (tr[k1]'hk1_lt)) s a /
        empOcc h (stripBatch (tr[k1]'hk1_lt)) s := by
      dsimp only [p0]; unfold empCondAct; rw [if_pos hres.1]
    rw [hp0_eq]
    refine ⟨hres.2, ?_⟩
    have h1 := hp0_ge a
    rw [abs_le] at hres
    have h2 : 1 / (2 * (A : ℝ)) - 1 / (4 * (A : ℝ)) = 1 / (4 * (A : ℝ)) := by field_simp [ne_of_gt hApos]; ring
    linarith only [h1, hres.2.1, p.eps_meas_le_inv_4A, h2]
  have hp1_acc : ∀ a : Fin A, |p1 a - π1 h s a| ≤ p.eps_meas ∧ 1 / (4 * (A : ℝ)) ≤ p1 a := by
    intro a
    have hm1 := E_good_meas1_at_k p M htr hk3_lt hph_m1
    have hres := empCondAct_sub_le (q := stateOcc M π1 h s) (pa := π1 h s a)
      hd_pos hεm1 hd_k2
      ((softmaxPolicy_valid hA1 _).1 h s a) (softmax_le_one hA1 _ a)
      (by rw [← htau_eq]; exact hm1.1)
      (by rw [← htau_eq]; exact hm1.2 a)
    have hp1_eq : p1 a = empJoint h (stripBatch (tr[k1 + 2]'hk3_lt)) s a /
        empOcc h (stripBatch (tr[k1 + 2]'hk3_lt)) s := by
      dsimp only [p1]; unfold empCondAct; rw [if_pos hres.1]
    rw [hp1_eq]
    refine ⟨hres.2, ?_⟩
    have h1 := hp1_ge a
    rw [abs_le] at hres
    have h2 : 1 / (2 * (A : ℝ)) - 1 / (4 * (A : ℝ)) = 1 / (4 * (A : ℝ)) := by field_simp [ne_of_gt hApos]; ring
    linarith only [h1, hres.2.1, p.eps_meas_le_inv_4A, h2]
  have hlog_err : ∀ a : Fin A,
      |Real.log (p1 a / p0 a) - Real.log (π1 h s a / π0 h s a)| ≤ 8 * (A : ℝ) * p.eps_meas := by
    intro a
    have hc : 0 < 1 / (4 * (A : ℝ)) := by positivity
    have hp0_pos : 0 < p0 a := lt_of_lt_of_le hc (hp0_acc a).2
    have hp1_pos : 0 < p1 a := lt_of_lt_of_le hc (hp1_acc a).2
    have hπ0_pos : 0 < π0 h s a := lt_of_lt_of_le (by positivity) (hp0_ge a)
    have hπ1_pos : 0 < π1 h s a := lt_of_lt_of_le (by positivity) (hp1_ge a)
    have hπ0_ge4 : 1 / (4 * (A : ℝ)) ≤ π0 h s a := by
      have h1 : 1 / (4 * (A : ℝ)) ≤ 1 / (2 * (A : ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith only [hApos]
      exact le_trans h1 (hp0_ge a)
    have hπ1_ge4 : 1 / (4 * (A : ℝ)) ≤ π1 h s a := by
      have h1 : 1 / (4 * (A : ℝ)) ≤ 1 / (2 * (A : ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith only [hApos]
      exact le_trans h1 (hp1_ge a)
    rw [Real.log_div (ne_of_gt hp1_pos) (ne_of_gt hp0_pos),
      Real.log_div (ne_of_gt hπ1_pos) (ne_of_gt hπ0_pos)]
    have hrew : (Real.log (p1 a) - Real.log (p0 a)) - (Real.log (π1 h s a) - Real.log (π0 h s a)) =
        (Real.log (p1 a) - Real.log (π1 h s a)) - (Real.log (p0 a) - Real.log (π0 h s a)) := by ring
    rw [hrew]
    have hinv : 1 / (1 / (4 * (A : ℝ))) = 4 * (A : ℝ) := by field_simp [ne_of_gt hApos]
    have hl1 := abs_log_sub_log_le hc (hp1_acc a).2 hπ1_ge4
    have hl0 := abs_log_sub_log_le hc (hp0_acc a).2 hπ0_ge4
    rw [hinv] at hl1 hl0
    have hl1' : |Real.log (p1 a) - Real.log (π1 h s a)| ≤ 4 * (A : ℝ) * p.eps_meas :=
      le_trans hl1 (mul_le_mul_of_nonneg_left (hp1_acc a).1 (by positivity))
    have hl0' : |Real.log (p0 a) - Real.log (π0 h s a)| ≤ 4 * (A : ℝ) * p.eps_meas :=
      le_trans hl0 (mul_le_mul_of_nonneg_left (hp0_acc a).1 (by positivity))
    have htri := abs_sub (Real.log (p1 a) - Real.log (π1 h s a)) (Real.log (p0 a) - Real.log (π0 h s a))
    linarith only [htri, hl1', hl0']
  have hadv_acc : ∀ a : Fin A,
      |decodeAdv p p0 p1 a -
        stateOcc M π0 h s * (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
          Vval M (fun _ s' a' => M.meanReward s' a') π0 h.1 s)| ≤ p.delta_esc * ε / (20 * (H : ℝ)) := by
    intro a
    -- Step 3: |decodeAdv - ghat / π0| <= (64 A^2 / eta_probe + 8 A^2 H) * eps_meas
    set Δhat : Fin A → ℝ := fun a' =>
      Real.log (p1 a' / p0 a') - (∑ a'' : Fin A, Real.log (p1 a'' / p0 a'')) / (A : ℝ)
    have hdec_eq : decodeAdv p p0 p1 a = Δhat a / (p.eta_probe * p0 a) := by
      unfold decodeAdv
      have hmax0 : ∀ a' : Fin A, max (p0 a') (1 / (4 * (A : ℝ))) = p0 a' :=
        fun a' => max_eq_left (hp0_acc a').2
      have hmax1 : ∀ a' : Fin A, max (p1 a') (1 / (4 * (A : ℝ))) = p1 a' :=
        fun a' => max_eq_left (hp1_acc a').2
      simp only [hmax0, hmax1]; rfl
    have hΔ_exact : Δ a = Real.log (π1 h s a / π0 h s a) -
        (∑ a' : Fin A, Real.log (π1 h s a' / π0 h s a')) / (A : ℝ) := by
      have hth_add : (fun a' => thetaAt p M tr k1 h s a' + Δ a') = thetaAt p M tr (k1 + 2) h s := by
        funext a'; dsimp only [Δ]; ring
      have h := log_ratio_centered_eq hA1 (thetaAt p M tr k1 h s) Δ hΔ_perp a
      rw [hth_add] at h
      exact h.symm
    have hΔ_err : |Δhat a - Δ a| ≤ 16 * (A : ℝ) * p.eps_meas := by
      rw [hΔ_exact]
      dsimp only [Δhat]
      have hrew : (Real.log (p1 a / p0 a) - (∑ a', Real.log (p1 a' / p0 a')) / (A : ℝ)) -
          (Real.log (π1 h s a / π0 h s a) - (∑ a', Real.log (π1 h s a' / π0 h s a')) / (A : ℝ)) =
          (Real.log (p1 a / p0 a) - Real.log (π1 h s a / π0 h s a)) -
          (∑ a' : Fin A, (Real.log (p1 a' / p0 a') - Real.log (π1 h s a' / π0 h s a'))) / (A : ℝ) := by
        rw [Finset.sum_sub_distrib, sub_div]; ring
      rw [hrew]
      have havg : |(∑ a' : Fin A, (Real.log (p1 a' / p0 a') - Real.log (π1 h s a' / π0 h s a'))) / (A : ℝ)| ≤
          8 * (A : ℝ) * p.eps_meas := by
        rw [abs_div, abs_of_pos hApos, div_le_iff₀ hApos]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc
          _ ≤ ∑ _a' : Fin A, 8 * (A : ℝ) * p.eps_meas :=
            Finset.sum_le_sum (fun a' _ => hlog_err a')
          _ = 8 * (A : ℝ) * p.eps_meas * (A : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have htri := abs_sub (Real.log (p1 a / p0 a) - Real.log (π1 h s a / π0 h s a))
        ((∑ a' : Fin A, (Real.log (p1 a' / p0 a') - Real.log (π1 h s a' / π0 h s a'))) / (A : ℝ))
      linarith only [htri, hlog_err a, havg]
    have hp0_pos : 0 < p0 a := lt_of_lt_of_le (by positivity) (hp0_acc a).2
    have hπ0_pos : 0 < π0 h s a := lt_of_lt_of_le (by positivity) (hp0_ge a)
    have hη_pos := p.eta_probe_pos
    have hstep3 : |decodeAdv p p0 p1 a - ghat a / π0 h s a| ≤
        (64 * (A : ℝ) ^ 2 / p.eta_probe + 8 * (A : ℝ) ^ 2 * (H : ℝ)) * p.eps_meas := by
      rw [hdec_eq]
      have hrew : Δhat a / (p.eta_probe * p0 a) - ghat a / π0 h s a =
          (Δhat a - Δ a) / (p.eta_probe * p0 a) + ghat a * (π0 h s a - p0 a) / (π0 h s a * p0 a) := by
        rw [hΔ_eq a]; field_simp [ne_of_gt hη_pos, ne_of_gt hp0_pos, ne_of_gt hπ0_pos]; ring
      rw [hrew]
      have h1 : |(Δhat a - Δ a) / (p.eta_probe * p0 a)| ≤ (64 * (A : ℝ) ^ 2 / p.eta_probe) * p.eps_meas := by
        rw [abs_div, abs_of_pos (mul_pos hη_pos hp0_pos)]
        have hden : p.eta_probe / (4 * (A : ℝ)) ≤ p.eta_probe * p0 a := by
          have := mul_le_mul_of_nonneg_left (hp0_acc a).2 (le_of_lt hη_pos)
          linarith only [this, show p.eta_probe * (1 / (4 * (A : ℝ))) = p.eta_probe / (4 * (A : ℝ)) by ring]
        calc
          |Δhat a - Δ a| / (p.eta_probe * p0 a)
              ≤ (16 * (A : ℝ) * p.eps_meas) / (p.eta_probe * p0 a) :=
            div_le_div_of_nonneg_right hΔ_err (le_of_lt (mul_pos hη_pos hp0_pos))
          _ ≤ (16 * (A : ℝ) * p.eps_meas) / (p.eta_probe / (4 * (A : ℝ))) :=
            div_le_div_of_nonneg_left (by have := p.eps_meas_pos; positivity) (by positivity) hden
          _ = (64 * (A : ℝ) ^ 2 / p.eta_probe) * p.eps_meas := by
            field_simp [ne_of_gt hη_pos, ne_of_gt hApos]; ring
      have h2 : |ghat a * (π0 h s a - p0 a) / (π0 h s a * p0 a)| ≤ (8 * (A : ℝ) ^ 2 * (H : ℝ)) * p.eps_meas := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hπ0_pos hp0_pos), abs_sub_comm]
        have hnum : |ghat a| * |p0 a - π0 h s a| ≤ (H : ℝ) * p.eps_meas :=
          mul_le_mul (hghat_abs a) (hp0_acc a).1 (abs_nonneg _) (le_of_lt hHpos)
        have hden : 1 / (8 * (A : ℝ) ^ 2) ≤ π0 h s a * p0 a := by
          have hm := mul_le_mul (hp0_ge a) (hp0_acc a).2 (by positivity) (le_of_lt hπ0_pos)
          have heq : (1 / (2 * (A : ℝ))) * (1 / (4 * (A : ℝ))) = 1 / (8 * (A : ℝ) ^ 2) := by
            field_simp [ne_of_gt hApos]; ring
          linarith only [hm, heq]
        calc
          |ghat a| * |p0 a - π0 h s a| / (π0 h s a * p0 a)
              ≤ ((H : ℝ) * p.eps_meas) / (π0 h s a * p0 a) :=
            div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hπ0_pos hp0_pos))
          _ ≤ ((H : ℝ) * p.eps_meas) / (1 / (8 * (A : ℝ) ^ 2)) :=
            div_le_div_of_nonneg_left (by have := p.eps_meas_pos; positivity) (by positivity) hden
          _ = (8 * (A : ℝ) ^ 2 * (H : ℝ)) * p.eps_meas := by
            field_simp [ne_of_gt hApos]
      have htri := abs_add_le ((Δhat a - Δ a) / (p.eta_probe * p0 a))
        (ghat a * (π0 h s a - p0 a) / (π0 h s a * p0 a))
      linarith only [htri, h1, h2]
    -- Step 4a: |ghat a / π0 - d_h(s) * (Q - V)| <= 2 * A * eps_g
    have hstep4a : |ghat a / π0 h s a -
        stateOcc M π0 h s * (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
          Vval M (fun _ s' a' => M.meanReward s' a') π0 h.1 s)| ≤ 2 * (A : ℝ) * p.eps_g := by
      have hid := reinforce_expectation_identity hA1 M (thetaAt p M tr k1) (fun _ _ _ => 0) h s a
      have hpb0 : ∀ τ : Traj S A H, pathBonus (fun _ _ _ => (0 : ℝ)) τ = 0 := by
        intro τ; simp [pathBonus]
      simp only [hpb0, add_zero] at hid
      have hpol_eq1 : policyAt p M tr (k1 + 1) = π0 := by
        dsimp only [π0, policyAt]; rw [hth_eq1]
      have hpr := E_good_probe_at_k p M htr hk2_lt hph_pr a
      rw [hth_eq1, hpol_eq1] at hpr
      change |ghat a - ∫ ep, ep.2 * epLogGrad (thetaAt p M tr k1) ep.1 h s a
        ∂(episodeMeasure M π0)| ≤ p.eps_g at hpr
      rw [show (∫ ep, ep.2 * epLogGrad (thetaAt p M tr k1) ep.1 h s a ∂(episodeMeasure M π0)) =
        stateOcc M π0 h s * π0 h s a *
          (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
            Vval M (fun _ s' a' => M.meanReward s' a') π0 h.1 s) from hid] at hpr
      have hrew : ghat a / π0 h s a -
          stateOcc M π0 h s * (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
            Vval M (fun _ s' a' => M.meanReward s' a') π0 h.1 s) =
          (ghat a - stateOcc M π0 h s * π0 h s a *
            (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
              Vval M (fun _ s' a' => M.meanReward s' a') π0 h.1 s)) / π0 h s a := by
        field_simp [ne_of_gt hπ0_pos]
      rw [hrew, abs_div, abs_of_pos hπ0_pos]
      calc
        _ ≤ p.eps_g / π0 h s a := div_le_div_of_nonneg_right hpr (le_of_lt hπ0_pos)
        _ ≤ p.eps_g / (1 / (2 * (A : ℝ))) :=
          div_le_div_of_nonneg_left (le_of_lt p.eps_g_pos) (by positivity) (hp0_ge a)
        _ = 2 * (A : ℝ) * p.eps_g := by field_simp [ne_of_gt hApos]
    have htri := abs_sub_le (decodeAdv p p0 p1 a) (ghat a / π0 h s a)
      (stateOcc M π0 h s * (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
        Vval M (fun _ s' a' => M.meanReward s' a') π0 h.1 s))
    linarith only [htri, hstep3, hstep4a, p.adv_err_bound]
  -- Step 4b: Convert Q^{π0} to Q^{piProbe} to Q^{piHatFinal}
  have hQ_conv : ∀ a : Fin A,
      |Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
        Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a| ≤
        ε / (20 * (H : ℝ)) := by
    intro a
    -- First: |Q^{π0} - Q^{piProbe}| <= eps / (40 * H) via condExp_sub_le_tv
    have hQ1 : |Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
        Qval M (fun _ s' a' => M.meanReward s' a') piProbe h s a| ≤ ε / (40 * (H : ℝ)) := by
      let E : Finset (Traj S A H) := Finset.univ.filter (fun τ => τ.states h.castSucc = s ∧ τ.actions h = a)
      let Z : Traj S A H → ℝ := fun τ =>
        ∑ h' : Fin H, if h.1 ≤ h'.1 then M.meanReward (τ.states h'.castSucc) (τ.actions h') else 0
      have hπ0_val : IsValidPolicy π0 := softmaxPolicy_valid hA1 (thetaAt p M tr k1)
      have hπ0_ev := sum_trajProb_event_and_suffix M hπ0_val h s a
      have hpr_ev := sum_trajProb_event_and_suffix M hpiProbe_val h s a
      have hμE_pos : 0 < ∑ τ ∈ E, trajProb M π0 τ := by
        rw [hπ0_ev.1]
        exact mul_pos (by linarith only [hd_k1, hd_pos]) (lt_of_lt_of_le (by positivity) (hp0_ge a))
      have hq_pos : 0 < 2 * p.delta_esc / (A : ℝ) := by positivity
      have hνE_ge : 2 * p.delta_esc / (A : ℝ) ≤ ∑ τ ∈ E, trajProb M piProbe τ := by
        rw [hpr_ev.1]
        have hpa : piProbe h s a = 1 / (A : ℝ) := by simp [piProbe, probeTargetPolicy]
        rw [hpa]
        have h1 : 2 * p.delta_esc * (1 / (A : ℝ)) ≤ stateOcc M piProbe h s * (1 / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hreach_probe, hd_pos]) (by positivity)
        linarith only [h1, show 2 * p.delta_esc * (1 / (A : ℝ)) = 2 * p.delta_esc / (A : ℝ) by ring]
      have hZ_bd : ∀ τ : Traj S A H, 0 ≤ Z τ ∧ Z τ ≤ (H : ℝ) := by
        intro τ; constructor
        · exact Finset.sum_nonneg (fun h' _ => by split_ifs; exact (M.meanReward_mem_Icc _ _).1; exact le_rfl)
        · calc
            Z τ ≤ ∑ _h' : Fin H, (1 : ℝ) := Finset.sum_le_sum (fun h' _ => by
              split_ifs; exact (M.meanReward_mem_Icc _ _).2; norm_num)
            _ = (H : ℝ) := by simp
      have hce := condExp_sub_le_tv (trajProb_nonneg M hπ0_val)
        (trajProb_sum_one M hπ0_val) (trajProb_sum_one M hpiProbe_val)
        E hZ_bd hμE_pos hq_pos hνE_ge
      have hQπ0_eq : (∑ τ ∈ E, trajProb M π0 τ * Z τ) / (∑ τ ∈ E, trajProb M π0 τ) =
          Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a := by
        rw [hπ0_ev.2, hπ0_ev.1]
        exact mul_div_cancel_left₀ _ (ne_of_gt (by rw [← hπ0_ev.1]; exact hμE_pos))
      have hQpr_eq : (∑ τ ∈ E, trajProb M piProbe τ * Z τ) / (∑ τ ∈ E, trajProb M piProbe τ) =
          Qval M (fun _ s' a' => M.meanReward s' a') piProbe h s a := by
        rw [hpr_ev.2, hpr_ev.1]
        exact mul_div_cancel_left₀ _ (ne_of_gt (lt_of_lt_of_le hq_pos (by rw [← hpr_ev.1]; exact hνE_ge)))
      rw [hQπ0_eq, hQpr_eq] at hce
      have htv_eq : (1 / 2 : ℝ) * ∑ τ : Traj S A H, |trajProb M π0 τ - trajProb M piProbe τ| =
          trajTV M π0 piProbe := rfl
      rw [htv_eq] at hce
      have hbound : 2 * (H : ℝ) * trajTV M π0 piProbe / (2 * p.delta_esc / (A : ℝ)) ≤ ε / (40 * (H : ℝ)) := by
        have hstep1 : 2 * (H : ℝ) * trajTV M π0 piProbe / (2 * p.delta_esc / (A : ℝ)) ≤
            2 * (H : ℝ) * p.eps_steer / (2 * p.delta_esc / (A : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htv_probe (by positivity)) (le_of_lt hq_pos)
        have heq : 2 * (H : ℝ) * p.eps_steer / (2 * p.delta_esc / (A : ℝ)) = ε / (80 * (H : ℝ)) := by
          rw [p.eps_steer_eq]
          field_simp [ne_of_gt hd_pos, ne_of_gt hApos, ne_of_gt hHpos]
        have h2 : ε / (80 * (H : ℝ)) ≤ ε / (40 * (H : ℝ)) := by
          apply div_le_div_of_nonneg_left (le_of_lt p.hε0) (by positivity)
          linarith only [hHpos]
        linarith only [hstep1, heq, h2]
      exact le_trans hce hbound
    -- Second: |Q^{piProbe} - Q^{detToPolicy piHatFinal}| <= H^2 * A * gamma <= eps / (40 * H)
    have hQ2 : |Qval M (fun _ s' a' => M.meanReward s' a') piProbe h s a -
        Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a| ≤ ε / (40 * (H : ℝ)) := by
      have hsuf := Qval_sub_le_suffix_tv p.hS M hpiProbe_val (detToPolicy_valid piHatFinal) h s a
      have hAγ : (A : ℝ) * p.gamma ≤ 1 := by linarith only [p.A_gamma_le]
      have hsum_le : ∑ h' : Fin H, (if h.1 < h'.1 then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, p.hS⟩⟩)
            (fun s' => actionTV (piProbe h' s') (detToPolicy piHatFinal h' s')) else 0) ≤
          (H : ℝ) * ((A : ℝ) * p.gamma) := by
        calc
          _ ≤ ∑ _h' : Fin H, (A : ℝ) * p.gamma := by
            apply Finset.sum_le_sum; intro h' _
            split_ifs with hlt
            · refine Finset.sup'_le _ _ (fun s' _ => ?_)
              have hnotlt : ¬ h'.1 < h.1 := by omega
              have hne : h' ≠ h := fun hc => by have := congrArg Fin.val hc; omega
              have heq_p : piProbe h' s' = smoothDetPolicy p.gamma piHatFinal h' s' := by
                funext a'; simp [piProbe, probeTargetPolicy, hnotlt, hne]
              rw [heq_p]
              have hcomm : actionTV (smoothDetPolicy p.gamma piHatFinal h' s') (detToPolicy piHatFinal h' s') =
                  actionTV (detToPolicy piHatFinal h' s') (smoothDetPolicy p.gamma piHatFinal h' s') := by
                unfold actionTV; congr 1; apply Finset.sum_congr rfl; intro a' _; exact abs_sub_comm _ _
              rw [hcomm, actionTV_detToPolicy_smooth hA1 (le_of_lt p.gamma_pos) piHatFinal h' s']
              linarith only [p.gamma_pos]
            · have := p.gamma_pos; positivity
          _ = (H : ℝ) * ((A : ℝ) * p.gamma) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsub_le : ((H - (h.1 + 1) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H (h.1 + 1)
      have hmul := mul_le_mul hsub_le hsum_le
        (Finset.sum_nonneg (fun h' _ => by
          split_ifs
          · exact le_trans (actionTV_nonneg _ _) (Finset.le_sup' (f := fun s' => actionTV (piProbe h' s') (detToPolicy piHatFinal h' s')) (Finset.mem_univ ⟨0, p.hS⟩))
          · exact le_rfl))
        (le_of_lt hHpos)
      have hH2 := p.H2_A_gamma_le
      linarith only [hsuf, hmul, hH2, show (H : ℝ) * ((H : ℝ) * ((A : ℝ) * p.gamma)) = (H : ℝ) ^ 2 * (A : ℝ) * p.gamma by ring]
    have htri := abs_sub_le (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a)
      (Qval M (fun _ s' a' => M.meanReward s' a') piProbe h s a)
      (Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a)
    linarith only [htri, hQ1, hQ2,
      show ε / (40 * (H : ℝ)) + ε / (40 * (H : ℝ)) = ε / (20 * (H : ℝ)) by ring]
  -- Combine Step 4a and Step 4b for argmaxFin (decodeAdv p p0 p1)
  intro a
  set aStar := argmaxFin hA1 (decodeAdv p p0 p1)
  have hmax : decodeAdv p p0 p1 a ≤ decodeAdv p p0 p1 aStar := le_argmaxFin hA1 (decodeAdv p p0 p1) a
  have ha_e := hadv_acc a
  have has_e := hadv_acc aStar
  rw [abs_le] at ha_e has_e
  have hd_diff : stateOcc M π0 h s *
      (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
        Qval M (fun _ s' a' => M.meanReward s' a') π0 h s aStar) ≤
      p.delta_esc * ε / (10 * (H : ℝ)) := by
    have h1 : stateOcc M π0 h s * (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
        Vval M (fun _ s' a' => M.meanReward s' a') π0 h.1 s) -
      stateOcc M π0 h s * (Qval M (fun _ s' a' => M.meanReward s' a') π0 h s aStar -
        Vval M (fun _ s' a' => M.meanReward s' a') π0 h.1 s) ≤
      p.delta_esc * ε / (10 * (H : ℝ)) := by
      linarith only [hmax, ha_e.1, has_e.2,
        show p.delta_esc * ε / (20 * (H : ℝ)) + p.delta_esc * ε / (20 * (H : ℝ)) =
          p.delta_esc * ε / (10 * (H : ℝ)) by ring]
    linarith only [h1]
  have hQ0_gap : Qval M (fun _ s' a' => M.meanReward s' a') π0 h s a -
      Qval M (fun _ s' a' => M.meanReward s' a') π0 h s aStar ≤ ε / (10 * (H : ℝ)) := by
    have hd_pos' : 0 < stateOcc M π0 h s := by linarith only [hd_k1, hd_pos]
    have h1 := (le_div_iff₀' hd_pos').mpr hd_diff
    have h2 : p.delta_esc * ε / (10 * (H : ℝ)) / stateOcc M π0 h s ≤
        p.delta_esc * ε / (10 * (H : ℝ)) / p.delta_esc :=
      div_le_div_of_nonneg_left (by have := p.hε0; positivity) hd_pos (by linarith only [hd_k1, hd_pos])
    have h3 : p.delta_esc * ε / (10 * (H : ℝ)) / p.delta_esc = ε / (10 * (H : ℝ)) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hHpos]
    linarith only [h1, h2, h3]
  have hca := hQ_conv a
  have hcas := hQ_conv aStar
  rw [abs_le] at hca hcas
  linarith only [hQ0_gap, hca.1, hcas.2,
    show ε / (10 * (H : ℝ)) + ε / (20 * (H : ℝ)) + ε / (20 * (H : ℝ)) = ε / (5 * (H : ℝ)) by ring]

-- 18.6 Full Phase 2 (BackwardInduction) Execution and Correctness on E_good (Lemma 9)
theorem backwardInduction_correct {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M)
    {kFrozen : ℕ} (hkF : kFrozen ≤ tr.length) (stFrozen : AlgoState S A H)
    (hstF : stateAt p M tr kFrozen = enterBackInd p (H * S) 0 stFrozen)
    (hcov : ∀ h s, stFrozen.reachSet h s = true →
      (5 / 2 : ℝ) * p.delta_esc ≤ stateOcc M (detToPolicy (stFrozen.coverPol h s)) h s) :
    ∃ (kPhase3 : ℕ) (_ : kPhase3 ≤ tr.length) (piHatFinal : Fin H → Fin S → Fin A),
      (stateAt p M tr kPhase3).phase =
        .steerOcc .final (smoothDetPolicy p.gamma piHatFinal) ⟨0, p.hH⟩ (fun _ _ => false) ∧
      ∀ (h : Fin H) (s : Fin S), stFrozen.reachSet h s = true →
        ∀ a : Fin A,
          Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a -
          Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s (piHatFinal h s) ≤
            ε / (5 * (H : ℝ)) := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  have hSpos : 0 < S := by have := p.hS; omega
  let hOf : ℕ → Fin H := fun idx =>
    ⟨H - 1 - idx / S, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt p.hH zero_lt_one)⟩
  let sOf : ℕ → Fin S := fun idx => ⟨idx % S, Nat.mod_lt _ hSpos⟩
  have hloop : ∀ (rem idx : ℕ), idx + rem = H * S →
      ∀ (k : ℕ) (hk : k ≤ tr.length) (stCur : AlgoState S A H),
        stCur.reachSet = stFrozen.reachSet →
        stCur.coverPol = stFrozen.coverPol →
        stateAt p M tr k = enterBackInd p rem idx stCur →
        ∃ (kP3 : ℕ) (hkP3 : kP3 ≤ tr.length) (piHatFinal : Fin H → Fin S → Fin A),
          (stateAt p M tr kP3).phase =
            .steerOcc .final (smoothDetPolicy p.gamma piHatFinal) ⟨0, p.hH⟩ (fun _ _ => false) ∧
          (∀ (h' : Fin H) (s' : Fin S),
            (∀ idx' : ℕ, idx ≤ idx' → idx' < H * S → hOf idx' ≠ h' ∨ sOf idx' ≠ s') →
            piHatFinal h' s' = stCur.piHat h' s') ∧
          (∀ idx' : ℕ, idx ≤ idx' → idx' < H * S →
            stFrozen.reachSet (hOf idx') (sOf idx') = true →
            ∀ a : Fin A,
              Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal)
                (hOf idx') (sOf idx') a -
              Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal)
                (hOf idx') (sOf idx') (piHatFinal (hOf idx') (sOf idx')) ≤ ε / (5 * (H : ℝ))) := by
    intro rem
    induction rem with
    | zero =>
      intro idx hsum k hk stCur _ _ hst
      refine ⟨k, hk, stCur.piHat, ?_, fun _ _ _ => rfl, fun idx' h1 h2 => by omega⟩
      rw [hst]; rfl
    | succ rem ih =>
      intro idx hsum k hk stCur hrs hcp hst
      have hlt : idx < H * S := by omega
      set h := hOf idx
      set s := sOf idx
      have hgt_untouched : ∀ (idx' : ℕ), idx + 1 ≤ idx' → idx' < H * S →
          ∀ (h' : Fin H), h.1 < h'.1 → hOf idx' ≠ h' := by
        intro idx' hge _ h' hlt' hc
        have hval := congrArg Fin.val hc
        dsimp only [hOf, h] at hval hlt'
        have hdiv : idx / S ≤ idx' / S := Nat.div_le_div_right (by omega)
        omega
      have hself_untouched : ∀ (idx' : ℕ), idx + 1 ≤ idx' → idx' < H * S →
          hOf idx' ≠ h ∨ sOf idx' ≠ s := by
        intro idx' hge hlt'
        by_contra hboth
        push_neg at hboth
        have hv1 := congrArg Fin.val hboth.1
        have hv2 := congrArg Fin.val hboth.2
        dsimp only [hOf, sOf, h, s] at hv1 hv2
        have hq1 : idx / S < H := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        have hq2 : idx' / S < H := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt')
        have hdiv_eq : idx' / S = idx / S := by omega
        have hmod_eq : idx' % S = idx % S := hv2
        have heq_idx : idx' = idx := by
          have h1 := Nat.div_add_mod idx S
          have h2 := Nat.div_add_mod idx' S
          rw [hdiv_eq, hmod_eq] at h2
          omega
        omega
      by_cases hreach : stCur.reachSet h s = true
      · have hreachF : stFrozen.reachSet h s = true := by rwa [hrs] at hreach
        have hph0 : (stateAt p M tr k).phase =
            .steerOcc (.backInd idx h s) (probeTargetPolicy p (stCur.coverPol h s) stCur.piHat h)
              ⟨0, p.hH⟩ (fun _ _ => false) := by
          rw [hst]; unfold enterBackInd
          simp only [hlt, ↓reduceDIte]
          change (if stCur.reachSet h s = true then (_ : AlgoState S A H) else _).phase = _
          rw [if_pos hreach]
        have hst_cur_fields :
            (stateAt p M tr k).reachSet = stFrozen.reachSet ∧
            (stateAt p M tr k).coverPol = stFrozen.coverPol ∧
            (stateAt p M tr k).piHat = stCur.piHat := by
          rw [hst]; unfold enterBackInd
          simp only [hlt, ↓reduceDIte]
          have h1 : (if stCur.reachSet h s = true then
              { stCur with
                phase := .steerOcc (.backInd idx h s)
                  (probeTargetPolicy p (stCur.coverPol h s) stCur.piHat h) ⟨0, p.hH⟩ (fun _ _ => false) }
              else enterBackInd p rem (idx + 1)
                { stCur with
                  piHat := fun h' s' => if h' = h ∧ s' = s then ⟨0, hA1⟩ else stCur.piHat h' s' }) =
              { stCur with
                phase := .steerOcc (.backInd idx h s)
                  (probeTargetPolicy p (stCur.coverPol h s) stCur.piHat h) ⟨0, p.hH⟩ (fun _ _ => false) } :=
            if_pos hreach
          rw [h1]; exact ⟨hrs, hcp, rfl⟩
        rcases steerBlock_accuracy p M htr hk hph0 with
          ⟨hk1, actFinal, hPart1, hPart2, hPart3, hph_m0, _, _, hrs_st, hcp_st, hpi_st, _⟩
        set k1 := k + H * (p.M_steer + 1)
        change (stateAt p M tr k1).phase = .backIndMeas0 idx h s at hph_m0
        have hk1_lt : k1 < tr.length :=
          lt_length_of_phase_ne_done p M htr hk1 (by rw [hph_m0]; intro hc; cases hc)
        have hdec0 : decideState p (stateAt p M tr k1) = .run (fun _ _ _ => 0) 0 p.B_meas := by
          unfold decideState; rw [hph_m0]
        set p0 := empCondAct h s (stripBatch (tr[k1]'hk1_lt))
        let stK1 := stateAt p M tr k1
        have hst_m1_pre : stateAt p M tr (k1 + 1) =
            { stK1 with
              phase := .backIndProbe idx h s p0
              shadow := shadowBatchUpdate stK1.shadow (fun _ _ _ => 0) 0
                (stripBatch (tr[k1]'hk1_lt))
              batch_count := stK1.batch_count + 1 } := by
          rw [stateAt_succ p M tr hk1_lt]; unfold stepState; rw [hdec0, hph_m0]
        have hph_pr : (stateAt p M tr (k1 + 1)).phase = .backIndProbe idx h s p0 := by rw [hst_m1_pre]
        have hk2_lt : k1 + 1 < tr.length :=
          lt_length_of_phase_ne_done p M htr hk1_lt (by rw [hph_pr]; intro hc; cases hc)
        have hdec1 : decideState p (stateAt p M tr (k1 + 1)) = .run (fun _ _ _ => 0) p.eta_probe p.B_probe := by
          unfold decideState; rw [hph_pr]
        let stK2 := stateAt p M tr (k1 + 1)
        have hst_m1 : stateAt p M tr (k1 + 2) =
            { stK2 with
              phase := .backIndMeas1 idx h s p0
              shadow := shadowBatchUpdate stK2.shadow (fun _ _ _ => 0) p.eta_probe
                (stripBatch (tr[k1 + 1]'hk2_lt))
              typeC_count := stK2.typeC_count + 1
              batch_count := stK2.batch_count + 1 } := by
          rw [stateAt_succ p M tr hk2_lt]; unfold stepState; rw [hdec1, hph_pr]
        have hph_m1 : (stateAt p M tr (k1 + 2)).phase = .backIndMeas1 idx h s p0 := by rw [hst_m1]
        have hk3_lt : k1 + 2 < tr.length :=
          lt_length_of_phase_ne_done p M htr hk2_lt (by rw [hph_m1]; intro hc; cases hc)
        have hdec2 : decideState p (stateAt p M tr (k1 + 2)) = .run (fun _ _ _ => 0) 0 p.B_meas := by
          unfold decideState; rw [hph_m1]
        set p1 := empCondAct h s (stripBatch (tr[k1 + 2]'hk3_lt))
        set aStar := argmaxFin hA1 (decodeAdv p p0 p1)
        let stK3 := stateAt p M tr (k1 + 2)
        let stBase2 : AlgoState S A H :=
          { stK3 with
            shadow := shadowBatchUpdate stK3.shadow (fun _ _ _ => 0) 0
              (stripBatch (tr[k1 + 2]'hk3_lt))
            batch_count := stK3.batch_count + 1 }
        let stNext : AlgoState S A H :=
          { stBase2 with piHat := fun h' s' => if h' = h ∧ s' = s then aStar else stBase2.piHat h' s' }
        have hst3 : stateAt p M tr (k1 + 3) = enterBackInd p rem (idx + 1) stNext := by
          rw [stateAt_succ p M tr hk3_lt]; unfold stepState; rw [hdec2]; dsimp only; rw [hph_m1]; dsimp only
          have hrem_eq : H * S - (idx + 1) = rem := by omega
          rw [hrem_eq]
          congr 1; dsimp only [stNext, stBase2, stK3]; rw [hph_m1]
        have hrs_next : stNext.reachSet = stFrozen.reachSet := by
          change (stateAt p M tr (k1 + 2)).reachSet = _
          rw [hst_m1]; dsimp only [stK2]; rw [hst_m1_pre]; exact hrs_st.trans hst_cur_fields.1
        have hcp_next : stNext.coverPol = stFrozen.coverPol := by
          change (stateAt p M tr (k1 + 2)).coverPol = _
          rw [hst_m1]; dsimp only [stK2]; rw [hst_m1_pre]; exact hcp_st.trans hst_cur_fields.2.1
        have hpi_base : stBase2.piHat = stCur.piHat := by
          change (stateAt p M tr (k1 + 2)).piHat = _
          rw [hst_m1]; dsimp only [stK2]; rw [hst_m1_pre]; exact hpi_st.trans hst_cur_fields.2.2
        rcases ih (idx + 1) (by omega) (k1 + 3) hk3_lt stNext hrs_next hcp_next hst3 with
          ⟨kP3, hkP3, piHatFinal, hph_P3, hunt_next, hQ_next⟩
        -- Verify piHatFinal matches stCur.piHat on h' > h, and equals aStar at (h, s)!
        have hpi_gt : ∀ (h' : Fin H) (s' : Fin S), h.1 < h'.1 → piHatFinal h' s' = stCur.piHat h' s' := by
          intro h' s' hlt'
          have h1 := hunt_next h' s' (fun idx' hge hlt'' => Or.inl (hgt_untouched idx' hge hlt'' h' hlt'))
          have hne : h' ≠ h := fun hc => by have := congrArg Fin.val hc; omega
          rw [h1]; dsimp only [stNext]; rw [if_neg (by intro hc; exact hne hc.1), hpi_base]
        have hpi_self : piHatFinal h s = aStar := by
          have h1 := hunt_next h s hself_untouched
          rw [h1]; dsimp only [stNext]; simp
        have hprobe_eq : probeTargetPolicy p (stCur.coverPol h s) stCur.piHat h =
            probeTargetPolicy p (stFrozen.coverPol h s) piHatFinal h := by
          funext h' s' a'
          unfold probeTargetPolicy
          rw [hcp]
          split_ifs with h1 h2
          · rfl
          · rfl
          · have hgt' : h.1 < h'.1 := by
              have hne : h'.1 ≠ h.1 := fun hc => h2 (Fin.ext hc)
              omega
            unfold smoothDetPolicy
            rw [hpi_gt h' s' hgt']
        rw [hprobe_eq] at hPart1 hPart2 hPart3
        have hstepQ := probe_step_Q_accuracy p M htr hk1 (hcov h s hreachF) hph_m0 hPart2
          (fun h' s' hrc => ⟨hPart1 h' s' (hPart3 h' s' hrc).1, (hPart3 h' s' hrc).2⟩)
        rcases hstepQ with ⟨_, _, _, _, _, _, _, _, _, hQ_self⟩
        refine ⟨kP3, hkP3, piHatFinal, hph_P3, ?_, ?_⟩
        · intro h' s' hunt
          have h1 := hunt_next h' s' (fun idx' hge hlt' => hunt idx' (by omega) hlt')
          have hne_self : h' ≠ h ∨ s' ≠ s := by
            rcases hunt idx le_rfl hlt with h1' | h2'
            · left; exact Ne.symm h1'
            · right; exact Ne.symm h2'
          rw [h1]; dsimp only [stNext]
          rw [if_neg (by rintro ⟨rfl, rfl⟩; rcases hne_self with hc | hc <;> exact hc rfl), hpi_base]
        · intro idx' hge hlt' hrc' a
          by_cases heq : idx' = idx
          · subst heq
            rw [hpi_self]
            exact hQ_self a
          · exact hQ_next idx' (by omega) hlt' hrc' a
      · -- Skipped unreachable state (reachSet h s = false)
        let stNext : AlgoState S A H :=
          { stCur with piHat := fun h' s' => if h' = h ∧ s' = s then ⟨0, hA1⟩ else stCur.piHat h' s' }
        have hst_next : stateAt p M tr k = enterBackInd p rem (idx + 1) stNext := by
          rw [hst]; conv_lhs => unfold enterBackInd
          simp only [hlt, ↓reduceDIte]
          change (if stCur.reachSet h s = true then _ else enterBackInd p rem (idx + 1) stNext) = _
          rw [if_neg hreach]
        rcases ih (idx + 1) (by omega) k hk stNext hrs hcp hst_next with
          ⟨kP3, hkP3, piHatFinal, hph_P3, hunt_next, hQ_next⟩
        refine ⟨kP3, hkP3, piHatFinal, hph_P3, ?_, ?_⟩
        · intro h' s' hunt
          have h1 := hunt_next h' s' (fun idx' hge hlt' => hunt idx' (by omega) hlt')
          have hne_self : h' ≠ h ∨ s' ≠ s := by
            rcases hunt idx le_rfl hlt with h1' | h2'
            · left; exact Ne.symm h1'
            · right; exact Ne.symm h2'
          rw [h1]; dsimp only [stNext]
          rw [if_neg (by rintro ⟨rfl, rfl⟩; rcases hne_self with hc | hc <;> exact hc rfl)]
        · intro idx' hge hlt' hrc' a
          by_cases heq : idx' = idx
          · subst heq
            rw [← hrs] at hrc'
            exact (hreach hrc').elim
          · exact hQ_next idx' (by omega) hlt' hrc' a
  rcases hloop (H * S) 0 (by omega) kFrozen hkF stFrozen rfl rfl hstF with
    ⟨kP3, hkP3, piHatFinal, hph_P3, _, hQ_all⟩
  refine ⟨kP3, hkP3, piHatFinal, hph_P3, fun h s hreach a => ?_⟩
  let idx : ℕ := (H - 1 - h.1) * S + s.1
  have hidx_lt : idx < H * S := by
    have h1 : H - 1 - h.1 < H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt p.hH zero_lt_one)
    have h2 : (H - 1 - h.1 + 1) * S ≤ H * S := Nat.mul_le_mul_right S h1
    have hs := s.2
    dsimp [idx]; nlinarith only [h2, hs]
  have hh_eq : hOf idx = h := by
    apply Fin.ext
    dsimp only [hOf, idx]
    have hdiv : ((H - 1 - h.1) * S + s.1) / S = H - 1 - h.1 := by
      rw [mul_comm (H - 1 - h.1) S, Nat.mul_add_div hSpos, Nat.div_eq_of_lt s.2, add_zero]
    rw [hdiv]
    have := h.2
    omega
  have hs_eq : sOf idx = s := by
    apply Fin.ext
    dsimp only [sOf, idx]
    rw [mul_comm (H - 1 - h.1) S, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  have hQ := hQ_all idx (Nat.zero_le _) hidx_lt (by rwa [hh_eq, hs_eq]) a
  rwa [hh_eq, hs_eq] at hQ

-- Section 19: Theorem 10 (Main Theorem — Full Affirmative Resolution of FRL-594)

lemma deterministic_suboptimality_on_E_good {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε)
    (M : TabularMDP S A H) {tr : FullTranscript S A H} (htr : tr ∈ E_good p M) :
    have hA1 : 1 ≤ A := by have := p.hA; omega
    JStar hA1 M - evalReturn reinforceBonusRule M ε tr ≤ ε := by
  have hA1 : 1 ≤ A := by have := p.hA; omega
  rcases explore_termination_and_coverage p M htr with
    ⟨kF, hkF, stFrozen, hstF, _, hcov, hunreach⟩
  rcases backwardInduction_correct p M htr hkF stFrozen hstF hcov with
    ⟨kP3, hkP3, piHatFinal, hph_P3, hQ_reach⟩
  -- Phase 3: Final Steer to smoothDetPolicy p.gamma piHatFinal
  rcases steerBlock_accuracy p M htr hkP3 hph_P3 with
    ⟨hkFinal, _, _, htv_final, _, hph_done, _, _, _, _, _, _⟩
  change (stateAt p M tr (kP3 + H * (p.M_steer + 1))).phase = .done at hph_done
  have hkFinal_eq : kP3 + H * (p.M_steer + 1) = tr.length := by
    by_contra hne
    have hlt : kP3 + H * (p.M_steer + 1) < tr.length := lt_of_le_of_ne hkFinal hne
    have hv := ValidTranscript_getElem reinforceBonusRule M.start ε htr.2.1 hlt
    rw [reinforceBonusRule_decide_eq p M.start (stripReturns (tr.take (kP3 + H * (p.M_steer + 1))))] at hv
    change match decideState p (stateAt p M tr (kP3 + H * (p.M_steer + 1))) with
      | .stop => False | .run _ _ B => _ at hv
    have hstop : decideState p (stateAt p M tr (kP3 + H * (p.M_steer + 1))) = .stop := by
      unfold decideState; rw [hph_done]
    rw [hstop] at hv
    exact hv
  have heval_eq : evalReturn reinforceBonusRule M ε tr =
      expectedReturn M (policyAt p M tr (kP3 + H * (p.M_steer + 1))) := by
    rw [evalReturn_reinforceBonusRule, hkFinal_eq]; unfold policyAt thetaAt; simp
  rw [heval_eq]
  -- 1. Performance Difference: JStar - J(piHatFinal) <= (2/5) * eps
  let piStar : MarkovPolicy S A H := detToMarkov (optDetPolicy hA1 M)
  have hpiStar_val : IsValidPolicy piStar := detToMarkov_valid (optDetPolicy hA1 M)
  have hJStar_eq : JStar hA1 M = expectedReturn M piStar :=
    (Vval_optDetPolicy hA1 M 0 (Nat.zero_le H) M.start).symm
  have hPDL : JStar hA1 M - expectedReturn M (detToPolicy piHatFinal) ≤ (2 / 5 : ℝ) * ε := by
    rw [hJStar_eq, performance_difference M hpiStar_val]
    have hstage : ∀ h : Fin H,
        ∑ s : Fin S, stateOcc M piStar h s *
          ∑ a : Fin A, piStar h s a *
            (Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a -
              Vval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h.1 s) ≤
        ε / (5 * (H : ℝ)) + 6 * (S : ℝ) * (H : ℝ) * p.delta_esc := by
      intro h
      let R : Finset (Fin S) := Finset.univ.filter (fun s => stFrozen.reachSet h s = true)
      rw [← Finset.sum_sdiff (Finset.subset_univ R)]
      have hV_det : ∀ s : Fin S,
          Vval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h.1 s =
          Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s (piHatFinal h s) := by
        intro s; rw [Vval_eq_sum_Qval]; simp [detToPolicy]
      have hR_bd : ∑ s ∈ R, stateOcc M piStar h s *
          ∑ a : Fin A, piStar h s a *
            (Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a -
              Vval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h.1 s) ≤
          ε / (5 * (H : ℝ)) := by
        calc
          _ ≤ ∑ s ∈ R, stateOcc M piStar h s * (ε / (5 * (H : ℝ))) := by
            apply Finset.sum_le_sum; intro s hs
            have hrc : stFrozen.reachSet h s = true := (Finset.mem_filter.mp hs).2
            refine mul_le_mul_of_nonneg_left ?_ (stateOcc_nonneg M hpiStar_val h s)
            calc
              _ ≤ ∑ a : Fin A, piStar h s a * (ε / (5 * (H : ℝ))) := by
                apply Finset.sum_le_sum; intro a _
                rw [hV_det s]
                exact mul_le_mul_of_nonneg_left (hQ_reach h s hrc a) (hpiStar_val.1 h s a)
              _ = ε / (5 * (H : ℝ)) := by rw [← Finset.sum_mul, hpiStar_val.2, one_mul]
          _ = (∑ s ∈ R, stateOcc M piStar h s) * (ε / (5 * (H : ℝ))) := by rw [← Finset.sum_mul]
          _ ≤ 1 * (ε / (5 * (H : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by have := p.hε0; have := p.H_pos; positivity)
            calc
              ∑ s ∈ R, stateOcc M piStar h s ≤ ∑ s : Fin S, stateOcc M piStar h s :=
                Finset.sum_le_univ_sum_of_nonneg (fun s => stateOcc_nonneg M hpiStar_val h s)
              _ = 1 := stateOcc_sum_one M hpiStar_val h
          _ = ε / (5 * (H : ℝ)) := one_mul _
      have hU_bd : ∑ s ∈ Finset.univ \ R, stateOcc M piStar h s *
          ∑ a : Fin A, piStar h s a *
            (Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a -
              Vval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h.1 s) ≤
          6 * (S : ℝ) * (H : ℝ) * p.delta_esc := by
        have hQV_le : ∀ (s : Fin S) (a : Fin A),
            Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a -
              Vval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h.1 s ≤ (H : ℝ) := by
          intro s a
          have hVnn : ∀ k, k ≤ H → ∀ s' : Fin S,
              0 ≤ Vval M (fun _ s'' a'' => M.meanReward s'' a'') (detToPolicy piHatFinal) k s' ∧
              Vval M (fun _ s'' a'' => M.meanReward s'' a'') (detToPolicy piHatFinal) k s' ≤ ((H - k : ℕ) : ℝ) := by
            suffices hrem : ∀ rem : ℕ, rem ≤ H → ∀ s' : Fin S,
                0 ≤ Vval M (fun _ s'' a'' => M.meanReward s'' a'') (detToPolicy piHatFinal) (H - rem) s' ∧
                Vval M (fun _ s'' a'' => M.meanReward s'' a'') (detToPolicy piHatFinal) (H - rem) s' ≤ (rem : ℝ) by
              intro k hk s'; have h1 := hrem (H - k) (by omega) s'
              rwa [show H - (H - k) = k by omega] at h1
            intro rem; induction rem with
            | zero => intro _ s'; simp [Vval_H]
            | succ rem ih =>
              intro hle s'
              let h' : Fin H := ⟨H - (rem + 1), by omega⟩
              have hstep : h'.1 + 1 = H - rem := by dsimp [h']; omega
              rw [show H - (rem + 1) = h'.1 from rfl, Vval_eq_sum_Qval]
              have hq : ∀ a' : Fin A,
                  0 ≤ Qval M (fun _ s'' a'' => M.meanReward s'' a'') (detToPolicy piHatFinal) h' s' a' ∧
                  Qval M (fun _ s'' a'' => M.meanReward s'' a'') (detToPolicy piHatFinal) h' s' a' ≤ (rem : ℝ) + 1 := by
                intro a'; unfold Qval; rw [hstep]; constructor
                · exact add_nonneg (M.meanReward_mem_Icc _ _).1
                    (Finset.sum_nonneg (fun s'' _ => mul_nonneg (M.trans_nonneg _ _ _) (ih (by omega) s'').1))
                · have hs_le : ∑ s'' : Fin S, M.trans s' a' s'' *
                      Vval M (fun _ s''' a''' => M.meanReward s''' a''') (detToPolicy piHatFinal) (H - rem) s'' ≤ (rem : ℝ) := by
                    calc
                      _ ≤ ∑ s'' : Fin S, M.trans s' a' s'' * (rem : ℝ) :=
                        Finset.sum_le_sum (fun s'' _ => mul_le_mul_of_nonneg_left (ih (by omega) s'').2 (M.trans_nonneg _ _ _))
                      _ = (rem : ℝ) := by rw [← Finset.sum_mul, M.trans_sum, one_mul]
                  linarith only [(M.meanReward_mem_Icc s' a').2, hs_le]
              constructor
              · exact Finset.sum_nonneg (fun a' _ => mul_nonneg ((detToPolicy_valid piHatFinal).1 h' s' a') (hq a').1)
              · calc
                  _ ≤ ∑ a' : Fin A, detToPolicy piHatFinal h' s' a' * ((rem : ℝ) + 1) :=
                    Finset.sum_le_sum (fun a' _ => mul_le_mul_of_nonneg_left (hq a').2 ((detToPolicy_valid piHatFinal).1 h' s' a'))
                  _ = ((rem + 1 : ℕ) : ℝ) := by rw [← Finset.sum_mul, (detToPolicy_valid piHatFinal).2, one_mul]; push_cast; ring
          have hQ_le : Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a ≤ (H : ℝ) := by
            unfold Qval
            have h1 : ∑ s' : Fin S, M.trans s a s' *
                Vval M (fun _ s'' a'' => M.meanReward s'' a'') (detToPolicy piHatFinal) (h.1 + 1) s' ≤
                ((H - (h.1 + 1) : ℕ) : ℝ) := by
              calc
                _ ≤ ∑ s' : Fin S, M.trans s a s' * ((H - (h.1 + 1) : ℕ) : ℝ) :=
                  Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (hVnn (h.1 + 1) h.2 s').2 (M.trans_nonneg _ _ _))
                _ = ((H - (h.1 + 1) : ℕ) : ℝ) := by rw [← Finset.sum_mul, M.trans_sum, one_mul]
            have hsub : ((H - (h.1 + 1) : ℕ) : ℝ) + 1 ≤ (H : ℝ) := by
              have : H - (h.1 + 1) + 1 ≤ H := by omega
              exact_mod_cast this
            linarith only [(M.meanReward_mem_Icc s a).2, h1, hsub]
          linarith only [hQ_le, (hVnn h.1 (Nat.le_of_lt h.2) s).1]
        calc
          _ ≤ ∑ s ∈ Finset.univ \ R, (6 * p.delta_esc) * (H : ℝ) := by
            apply Finset.sum_le_sum; intro s hs
            have hfalse : stFrozen.reachSet h s = false := by
              have hnotR : s ∉ R := (Finset.mem_sdiff.mp hs).2
              cases hb : stFrozen.reachSet h s with
              | false => rfl
              | true => exact (hnotR (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hb⟩)).elim
            have hd_lt : stateOcc M piStar h s < 6 * p.delta_esc := hunreach h s hfalse piStar hpiStar_val
            have hinner : ∑ a : Fin A, piStar h s a *
                (Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a -
                  Vval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h.1 s) ≤ (H : ℝ) := by
              calc
                _ ≤ ∑ a : Fin A, piStar h s a * (H : ℝ) :=
                  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hQV_le s a) (hpiStar_val.1 h s a))
                _ = (H : ℝ) := by rw [← Finset.sum_mul, hpiStar_val.2, one_mul]
            have h1 := mul_le_mul_of_nonneg_left hinner (stateOcc_nonneg M hpiStar_val h s)
            have h2 := mul_le_mul_of_nonneg_right (le_of_lt hd_lt) (le_of_lt p.H_pos)
            exact le_trans h1 h2
          _ = ((Finset.univ \ R).card : ℝ) * (6 * p.delta_esc * (H : ℝ)) := by simp [nsmul_eq_mul]
          _ ≤ (S : ℝ) * (6 * p.delta_esc * (H : ℝ)) := by
            have hcard : ((Finset.univ \ R).card : ℝ) ≤ (S : ℝ) := by
              have := Finset.card_le_univ (Finset.univ \ R); simpa using (Nat.cast_le (α := ℝ)).mpr this
            exact mul_le_mul_of_nonneg_right hcard (by have := p.delta_esc_pos; have := p.H_pos; positivity)
          _ = 6 * (S : ℝ) * (H : ℝ) * p.delta_esc := by ring
      linarith only [hR_bd, hU_bd]
    calc
      _ ≤ ∑ _h : Fin H, (ε / (5 * (H : ℝ)) + 6 * (S : ℝ) * (H : ℝ) * p.delta_esc) :=
        Finset.sum_le_sum (fun h _ => hstage h)
      _ = (H : ℝ) * (ε / (5 * (H : ℝ)) + 6 * (S : ℝ) * (H : ℝ) * p.delta_esc) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (2 / 5 : ℝ) * ε := by
        unfold AlgoParams.delta_esc AlgoParams.E
        have := p.S_pos; have := p.H_pos; have := p.hε0
        field_simp; ring
  -- 2. Smoothing error: |J(piHatFinal) - J(smoothDetPolicy piHatFinal)| <= eps / 40
  have hAγ : (A : ℝ) * p.gamma ≤ 1 := by linarith only [p.A_gamma_le]
  have hsmooth_val := smoothDetPolicy_valid (le_of_lt p.gamma_pos) hAγ piHatFinal
  have hsmooth_err : |expectedReturn M (detToPolicy piHatFinal) -
      expectedReturn M (smoothDetPolicy p.gamma piHatFinal)| ≤ ε / 40 := by
    have h1 := expectedReturn_sub_le_trajTV M (detToPolicy_valid piHatFinal) hsmooth_val
    have htv : trajTV M (detToPolicy piHatFinal) (smoothDetPolicy p.gamma piHatFinal) ≤
        (H : ℝ) * ((A : ℝ) * p.gamma) := by
      have ht := trajTV_le_sum_occ M (detToPolicy_valid piHatFinal) hsmooth_val
      calc
        _ ≤ ∑ _h : Fin H, (A : ℝ) * p.gamma := by
          refine le_trans ht (Finset.sum_le_sum (fun h _ => ?_))
          calc
            ∑ s : Fin S, stateOcc M (detToPolicy piHatFinal) h s *
                actionTV (detToPolicy piHatFinal h s) (smoothDetPolicy p.gamma piHatFinal h s)
                ≤ ∑ s : Fin S, stateOcc M (detToPolicy piHatFinal) h s * ((A : ℝ) * p.gamma) := by
              apply Finset.sum_le_sum; intro s _
              refine mul_le_mul_of_nonneg_left ?_ (stateOcc_nonneg M (detToPolicy_valid piHatFinal) h s)
              rw [actionTV_detToPolicy_smooth hA1 (le_of_lt p.gamma_pos) piHatFinal h s]
              linarith only [p.gamma_pos]
            _ = (A : ℝ) * p.gamma := by
              rw [← Finset.sum_mul, stateOcc_sum_one M (detToPolicy_valid piHatFinal), one_mul]
        _ = (H : ℝ) * ((A : ℝ) * p.gamma) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hH2 : (H : ℝ) ^ 2 * (A : ℝ) * p.gamma ≤ ε / 40 := by
      have h2 := p.H2_A_gamma_le
      have h3 : ε / (40 * (H : ℝ)) ≤ ε / 40 := by
        apply div_le_div_of_nonneg_left (le_of_lt p.hε0) (by norm_num); linarith only [p.H_ge_one]
      exact le_trans h2 h3
    have hmul := mul_le_mul_of_nonneg_left htv (le_of_lt p.H_pos)
    linarith only [h1, hmul, hH2, show (H : ℝ) * ((H : ℝ) * ((A : ℝ) * p.gamma)) = (H : ℝ) ^ 2 * (A : ℝ) * p.gamma by ring]
  -- 3. Final steering error: |J(smoothDetPolicy piHatFinal) - J(policyAt kFinal)| <= eps / 5
  have hsteer_err : |expectedReturn M (smoothDetPolicy p.gamma piHatFinal) -
      expectedReturn M (policyAt p M tr (kP3 + H * (p.M_steer + 1)))| ≤ ε / 5 := by
    have h1 := expectedReturn_sub_le_trajTV M
      (softmaxPolicy_valid hA1 (thetaAt p M tr (kP3 + H * (p.M_steer + 1)))) hsmooth_val
    rw [abs_sub_comm] at h1
    have hmul := mul_le_mul_of_nonneg_left htv_final (le_of_lt p.H_pos)
    exact le_trans h1 (le_trans hmul p.H_eps_steer_le)
  rw [abs_le] at hsmooth_err hsteer_err
  linarith only [hPDL, hsmooth_err.2, hsteer_err.2, p.hε0]

-- Edge case A = 1: every valid policy is optimal (J* - J(pi) = 0)
lemma expectedReturn_eq_JStar_of_A1 {S H : ℕ} (M : TabularMDP S 1 H)
    {π : MarkovPolicy S 1 H} (hπ : IsValidPolicy π) :
    expectedReturn M π = JStar (by omega) M := by
  have heq : π = detToMarkov (optDetPolicy (by omega) M) := by
    funext h s a
    have ha : a = ⟨0, by omega⟩ := Fin.eq_zero a
    have hopt : optDetPolicy (by omega) M h s = ⟨0, by omega⟩ := Fin.eq_zero _
    have hsum := hπ.2 h s
    rw [Fin.sum_univ_one] at hsum
    rw [ha, detToMarkov, hopt]
    simpa using hsum
  rw [heq]
  exact Vval_optDetPolicy (by omega) M 0 (Nat.zero_le H) M.start

-- Theorem 10: Complete Affirmative Resolution of FRL-594 for ALL S, A, H >= 1 and 0 < eps < 1
theorem main_theorem_FRL594 :
    ∃ (rule : PathOnlyRule),
      ∀ {S A H : ℕ} (_ : 1 ≤ S) (hA : 1 ≤ A) (_ : 1 ≤ H)
        (M : TabularMDP S A H) {ε : ℝ} (_ : 0 < ε) (_ : ε < 1),
        (∀ ph : PathHistory S A H,
          match rule.decide S A H M.start ε ph with
          | .stop => True
          | .run b _ _ => ∀ h s a, 0 ≤ b h s a ∧ b h s a ≤ Q_poly S A H (1 / ε)) ∧
        (∃ K_cap : ℕ,
          stopsWithin rule S A H M.start ε K_cap ∧
          ∀ K : ℕ, K_cap ≤ K →
            (∀ᵐ tr ∂(runMeasure rule M ε K),
              (totalEpisodes (stripReturns tr) : ℝ) ≤ P_poly S A H (1 / ε)) ∧
            (5 / 6 : ℝ) ≤ (runMeasure rule M ε K).real
              {tr | JStar hA M - evalReturn rule M ε tr ≤ ε} ∧
            (2 / 3 : ℝ) ≤ (runMeasure rule M ε K).real
              {tr | JStar hA M - evalReturn rule M ε tr ≤ ε}) := by
  refine ⟨reinforceBonusRule, ?_⟩
  intro S A H hS hA hH M ε hε0 hε1
  refine ⟨fun ph => ?_, ?_⟩
  · have hcaps := reinforceBonusRule_bonus_and_step_caps hS hA hH hε0 hε1 M.start ph
    cases hdec : reinforceBonusRule.decide S A H M.start ε ph with
    | stop => trivial
    | run b η B => rw [hdec] at hcaps; exact hcaps.1
  · by_cases hA2 : 2 ≤ A
    · let p : AlgoParams S A H ε := ⟨hS, hA2, hH, hε0, hε1⟩
      refine ⟨p.K_max, reinforceBonusRule_stopsWithin p M.start, fun K hK => ?_⟩
      have hstab : runMeasure reinforceBonusRule M ε K = runMeasure reinforceBonusRule M ε p.K_max :=
        runMeasure_stable_of_stopsWithin hA reinforceBonusRule M ε
          (reinforceBonusRule_stopsWithin p M.start) K hK
      rw [hstab]
      haveI := isProbabilityMeasure_runMeasure hA reinforceBonusRule M ε p.K_max
      have hae_ep : ∀ᵐ tr ∂(runMeasure reinforceBonusRule M ε p.K_max),
          (totalEpisodes (stripReturns tr) : ℝ) ≤ P_poly S A H (1 / ε) := by
        filter_upwards [ae_runMeasure_validTranscript hA reinforceBonusRule M ε p.K_max] with tr htr
        exact reinforceBonusRule_totalEpisodes_le_P_poly hS hA hH hε0 hε1 M.start tr htr.1
      have hsub : E_good p M ⊆ {tr | JStar hA M - evalReturn reinforceBonusRule M ε tr ≤ ε} :=
        fun tr htr => deterministic_suboptimality_on_E_good p M htr
      have hprob56 : (5 / 6 : ℝ) ≤ (runMeasure reinforceBonusRule M ε p.K_max).real
          {tr | JStar hA M - evalReturn reinforceBonusRule M ε tr ≤ ε} := by
        have h1 := runMeasure_E_good_ge_five_sixths p M
        have hmono : (runMeasure reinforceBonusRule M ε p.K_max).real (E_good p M) ≤
            (runMeasure reinforceBonusRule M ε p.K_max).real
              {tr | JStar hA M - evalReturn reinforceBonusRule M ε tr ≤ ε} := by
          unfold Measure.real
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        exact le_trans h1 hmono
      exact ⟨hae_ep, hprob56, by linarith only [hprob56]⟩
    · have hA1 : A = 1 := by omega
      subst hA1
      refine ⟨1, reinforceBonusRule_stopsWithin_A1 M.start ε, fun K hK => ?_⟩
      have hstab : runMeasure reinforceBonusRule M ε K = runMeasure reinforceBonusRule M ε 1 :=
        runMeasure_stable_of_stopsWithin (by omega) reinforceBonusRule M ε
          (reinforceBonusRule_stopsWithin_A1 M.start ε) K hK
      rw [hstab]
      haveI := isProbabilityMeasure_runMeasure (by omega) reinforceBonusRule M ε 1
      have hae_ep : ∀ᵐ tr ∂(runMeasure reinforceBonusRule M ε 1),
          (totalEpisodes (stripReturns tr) : ℝ) ≤ P_poly S 1 H (1 / ε) := by
        filter_upwards [ae_runMeasure_validTranscript (by omega) reinforceBonusRule M ε 1] with tr htr
        exact reinforceBonusRule_totalEpisodes_le_P_poly hS (by omega) hH hε0 hε1 M.start tr htr.1
      have huniv : {tr : FullTranscript S 1 H | JStar (by omega) M - evalReturn reinforceBonusRule M ε tr ≤ ε} =
          Set.univ := by
        ext tr
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rw [evalReturn_reinforceBonusRule, expectedReturn_eq_JStar_of_A1 M (softmaxPolicy_valid (by omega) _), sub_self]
        exact le_of_lt hε0
      have hprob1 : (runMeasure reinforceBonusRule M ε 1).real
          {tr | JStar (by omega) M - evalReturn reinforceBonusRule M ε tr ≤ ε} = 1 := by
        rw [huniv]; unfold Measure.real; simp
      rw [hprob1]
      exact ⟨hae_ep, by norm_num, by norm_num⟩

-- Section 20: Public Certificate Interface

namespace Certificate

def shadowContractionProp : Prop :=
  (∀ {A : ℕ} (_ : 1 ≤ A) {α : ℝ}, 0 ≤ α → α ≤ 2 → ∀ z z' : Fin A → ℝ,
    l2Norm (fun a => fAlpha α z a - fAlpha α z' a) ≤ l2Norm (fun a => z a - z' a)) ∧
  (∀ {S A H : ℕ} (_ : 1 ≤ A) (rule : PathOnlyRule) (start : Fin S) (ε : ℝ)
    (tr : FullTranscript S A H),
    allReturnsValid tr →
    (∀ ph b η B, rule.decide S A H start ε ph = .run b η B → ∀ τ, η * pathBonus b τ ≤ 1) →
    ∀ h s,
      l2Norm (fun a => currentLogits rule start ε tr h s a -
        currentShadowLogits rule start ε (stripReturns tr) h s a) ≤
      Real.sqrt 2 * (H : ℝ) * stepSizeSum rule start ε (stripReturns tr))

def surgicalLaserIsolationProp : Prop :=
  (∀ {S A H : ℕ} (_ : 1 ≤ A) (M : TabularMDP S A H) (θ : Logits S A H)
    (b : BonusTable S A H) (h : Fin H) (s : Fin S) (a : Fin A),
    let π := softmaxPolicy θ
    let ρ : Fin H → Fin S → Fin A → ℝ := fun h' s' a' => M.meanReward s' a' + b h' s' a'
    ∫ ep, (ep.2 + pathBonus b ep.1) * epLogGrad θ ep.1 h s a ∂(episodeMeasure M π) =
      stateOcc M π h s * π h s a * (Qval M ρ π h s a - Vval M ρ π h.1 s)) ∧
  (∀ {S A H : ℕ} (hA : 1 ≤ A) (M : TabularMDP S A H)
    (hStar : Fin H) (active : Fin S → Bool) (target : Fin S → Fin A → ℝ)
    (θ θhat : Logits S A H) {εθ : ℝ},
    (∀ s, active s = true → InOnePerp (target s)) →
    (∀ s, active s = true → InOnePerp (θhat hStar s)) →
    (∀ h s, l2Norm (fun a => θ h s a - θhat h s a) ≤ εθ) →
    (∀ h s, (h ≠ hStar ∨ active s ≠ true) →
      l2Norm (fun a => ∫ ep, pathBonus (surgicalLaserBonus hA hStar active target θhat) ep.1 *
        epLogGrad θ ep.1 h s a ∂(episodeMeasure M (softmaxPolicy θ))) ≤ εθ) ∧
    (∀ s, active s = true →
      l2Norm (fun a =>
        (∫ ep, pathBonus (surgicalLaserBonus hA hStar active target θhat) ep.1 *
          epLogGrad θ ep.1 hStar s a ∂(episodeMeasure M (softmaxPolicy θ))) -
        stateOcc M (softmaxPolicy θ) hStar s * laserVec hA (target s) (θhat hStar s) a) ≤ εθ))

def goodEventProbabilityProp : Prop :=
  ∀ {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H),
    (5 / 6 : ℝ) ≤ (runMeasure reinforceBonusRule M ε p.K_max).real (E_good p M)

def steerAccuracyProp : Prop :=
  ∀ {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H}, tr ∈ E_good p M →
    ∀ {k0 : ℕ}, k0 ≤ tr.length →
    ∀ {caller : SteerCaller S A H} {target : MarkovPolicy S A H} {activeInit : Fin H → Fin S → Bool},
    (stateAt p M tr k0).phase = .steerOcc caller target ⟨0, p.hH⟩ activeInit →
    let kEnd := k0 + H * (p.M_steer + 1)
    kEnd ≤ tr.length ∧
    trajTV M (policyAt p M tr kEnd) target ≤ p.eps_steer ∧
    (∀ (h : Fin H) (s : Fin S), (9 / 4 : ℝ) * p.delta_esc ≤ stateOcc M target h s →
      l2Norm (fun a => thetaAt p M tr kEnd h s a - targetLogits target h s a) ≤ 2 * p.delta_target ∧
      2 * p.delta_esc ≤ stateOcc M (policyAt p M tr kEnd) h s)

def exploreCoverageProp : Prop :=
  ∀ {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H}, tr ∈ E_good p M →
    ∃ (kFrozen : ℕ) (_ : kFrozen ≤ tr.length) (stFrozen : AlgoState S A H),
      stateAt p M tr kFrozen = enterBackInd p (H * S) 0 stFrozen ∧
      (∀ π : MarkovPolicy S A H, IsValidPolicy π →
        escProb M (isKnown p.m stFrozen.frozenBuf) π < (5 / 4 : ℝ) * p.delta_esc) ∧
      (∀ h s, stFrozen.reachSet h s = true →
        (5 / 2 : ℝ) * p.delta_esc ≤ stateOcc M (detToPolicy (stFrozen.coverPol h s)) h s) ∧
      (∀ h s, stFrozen.reachSet h s = false → ∀ π : MarkovPolicy S A H, IsValidPolicy π →
        stateOcc M π h s < 6 * p.delta_esc)

def backwardInductionReadoutProp : Prop :=
  ∀ {S A H : ℕ} {ε : ℝ} (p : AlgoParams S A H ε) (M : TabularMDP S A H)
    {tr : FullTranscript S A H}, tr ∈ E_good p M →
    ∀ {kFrozen : ℕ}, kFrozen ≤ tr.length →
    ∀ (stFrozen : AlgoState S A H),
    stateAt p M tr kFrozen = enterBackInd p (H * S) 0 stFrozen →
    (∀ h s, stFrozen.reachSet h s = true →
      (5 / 2 : ℝ) * p.delta_esc ≤ stateOcc M (detToPolicy (stFrozen.coverPol h s)) h s) →
    ∃ (kPhase3 : ℕ) (_ : kPhase3 ≤ tr.length) (piHatFinal : Fin H → Fin S → Fin A),
      (stateAt p M tr kPhase3).phase =
        .steerOcc .final (smoothDetPolicy p.gamma piHatFinal) ⟨0, p.hH⟩ (fun _ _ => false) ∧
      ∀ (h : Fin H) (s : Fin S), stFrozen.reachSet h s = true →
        ∀ a : Fin A,
          Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s a -
          Qval M (fun _ s' a' => M.meanReward s' a') (detToPolicy piHatFinal) h s (piHatFinal h s) ≤
            ε / (5 * (H : ℝ))

def mainAffirmativeTheoremProp : Prop :=
  ∃ (rule : PathOnlyRule),
    ∀ {S A H : ℕ} (_ : 1 ≤ S) (hA : 1 ≤ A) (_ : 1 ≤ H)
      (M : TabularMDP S A H) {ε : ℝ} (_ : 0 < ε) (_ : ε < 1),
      (∀ ph : PathHistory S A H,
        match rule.decide S A H M.start ε ph with
        | .stop => True
        | .run b _ _ => ∀ h s a, 0 ≤ b h s a ∧ b h s a ≤ Q_poly S A H (1 / ε)) ∧
      (∃ K_cap : ℕ,
        stopsWithin rule S A H M.start ε K_cap ∧
        ∀ K : ℕ, K_cap ≤ K →
          (∀ᵐ tr ∂(runMeasure rule M ε K),
            (totalEpisodes (stripReturns tr) : ℝ) ≤ P_poly S A H (1 / ε)) ∧
          (5 / 6 : ℝ) ≤ (runMeasure rule M ε K).real
            {tr | JStar hA M - evalReturn rule M ε tr ≤ ε} ∧
          (2 / 3 : ℝ) ≤ (runMeasure rule M ε K).real
            {tr | JStar hA M - evalReturn rule M ε tr ≤ ε})

theorem checkedShadowContraction : shadowContractionProp := by
  refine ⟨?_, ?_⟩
  · intro A hA α hα0 hα2 z z'
    exact fAlpha_l2_contraction hA hα0 hα2 z' z
  · intro S A H hA rule start ε tr hY hcap h s
    exact shadow_tracking_bound hA rule start ε tr hY hcap h s

theorem checkedSurgicalLaserIsolation : surgicalLaserIsolationProp := by
  refine ⟨?_, ?_⟩
  · intro S A H hA M θ b h s a
    exact reinforce_expectation_identity hA M θ b h s a
  · intro S A H hA M hStar active target θ θhat εθ ht hh htr
    exact ⟨fun h s hoff => surgicalLaser_offTarget hA M hStar active target θ θhat ht hh htr h s hoff,
      fun s hact => surgicalLaser_onTarget hA M hStar active target θ θhat ht hh htr s hact⟩

theorem checkedGoodEventProbability : goodEventProbabilityProp := by
  intro S A H ε p M
  exact runMeasure_E_good_ge_five_sixths p M

theorem checkedSteerAccuracy : steerAccuracyProp := by
  intro S A H ε p M tr htr k0 hk0 caller target activeInit hph0
  rcases steerBlock_accuracy p M htr hk0 hph0 with
    ⟨hkEnd, _, hP1, hP2, hP3, _, _, _, _, _, _, _⟩
  exact ⟨hkEnd, hP2, fun h s hrc => ⟨hP1 h s (hP3 h s hrc).1, (hP3 h s hrc).2⟩⟩

theorem checkedExploreCoverage : exploreCoverageProp := by
  intro S A H ε p M tr htr
  rcases explore_termination_and_coverage p M htr with
    ⟨kF, hkF, stF, hstF, hpol, hcov, hunr⟩
  exact ⟨kF, hkF, stF, hstF, fun π hπ => (hpol π hπ).1, hcov, hunr⟩

theorem checkedBackwardInductionReadout : backwardInductionReadoutProp := by
  intro S A H ε p M tr htr kFrozen hkF stF hstF hcov
  exact backwardInduction_correct p M htr hkF stF hstF hcov

theorem checkedMainAffirmativeTheorem : mainAffirmativeTheoremProp :=
  main_theorem_FRL594

end Certificate

end
end FrontierRL.ReinforceBonus594

-- Public target comparisons and axiom reports.
example : FrontierRL.ReinforceBonus594.Certificate.shadowContractionProp := FrontierRL.ReinforceBonus594.Certificate.checkedShadowContraction
#print axioms FrontierRL.ReinforceBonus594.Certificate.checkedShadowContraction
example : FrontierRL.ReinforceBonus594.Certificate.surgicalLaserIsolationProp := FrontierRL.ReinforceBonus594.Certificate.checkedSurgicalLaserIsolation
#print axioms FrontierRL.ReinforceBonus594.Certificate.checkedSurgicalLaserIsolation
example : FrontierRL.ReinforceBonus594.Certificate.goodEventProbabilityProp := FrontierRL.ReinforceBonus594.Certificate.checkedGoodEventProbability
#print axioms FrontierRL.ReinforceBonus594.Certificate.checkedGoodEventProbability
example : FrontierRL.ReinforceBonus594.Certificate.steerAccuracyProp := FrontierRL.ReinforceBonus594.Certificate.checkedSteerAccuracy
#print axioms FrontierRL.ReinforceBonus594.Certificate.checkedSteerAccuracy
example : FrontierRL.ReinforceBonus594.Certificate.exploreCoverageProp := FrontierRL.ReinforceBonus594.Certificate.checkedExploreCoverage
#print axioms FrontierRL.ReinforceBonus594.Certificate.checkedExploreCoverage
example : FrontierRL.ReinforceBonus594.Certificate.backwardInductionReadoutProp := FrontierRL.ReinforceBonus594.Certificate.checkedBackwardInductionReadout
#print axioms FrontierRL.ReinforceBonus594.Certificate.checkedBackwardInductionReadout
example : FrontierRL.ReinforceBonus594.Certificate.mainAffirmativeTheoremProp := FrontierRL.ReinforceBonus594.Certificate.checkedMainAffirmativeTheorem
#print axioms FrontierRL.ReinforceBonus594.Certificate.checkedMainAffirmativeTheorem

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr

/-!
# Reactive policies with two states per signal

We work with probabilities of fresh draws, indexed by occurrences and
by stages. Private choices can be exposed before the shared tests.
The contest in the second part is a different construction.
-/

open Finset
namespace Reactive
noncomputable section

def UnitRate (p : ℝ) := 0 ≤ p ∧ p ≤ 1

lemma unit_one : UnitRate 1 := ⟨zero_le_one,le_rfl⟩
lemma unit_zero : UnitRate 0 := ⟨le_rfl,zero_le_one⟩
lemma unit_bit (v : Prop) [Decidable v] : UnitRate (if v then 1 else 0) := by
  split
  · exact unit_one
  · exact unit_zero

lemma UnitRate.mul {p q : ℝ} (hp : UnitRate p) (hq : UnitRate q) : UnitRate (p*q) :=
  ⟨mul_nonneg hp.1 hq.1,mul_le_one₀ hp.2 hq.1 hq.2⟩

lemma UnitRate.miss {p : ℝ} (hp : UnitRate p) : UnitRate (1-p) :=
  ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩

lemma unit_prod {I : Type} (s : Finset I) (a : I → ℝ)
    (ha : ∀ i ∈ s, UnitRate (a i)) : UnitRate (∏ i ∈ s, a i) := by
  refine ⟨Finset.prod_nonneg (fun i hi => (ha i hi).1),?_⟩
  exact Finset.prod_le_one (fun i hi => (ha i hi).1) (fun i hi => (ha i hi).2)

lemma single_bound {I : Type} [DecidableEq I] (s : Finset I) (a : I → ℝ)
    (ha : ∀ i ∈ s, UnitRate (a i)) {i : I} (hi : i ∈ s) :
    ∏ j ∈ s, a j ≤ a i := by
  have h := unit_prod (s.erase i) a (fun j hj => ha j (mem_of_mem_erase hj))
  rw [← Finset.mul_prod_erase _ _ hi]
  exact mul_le_of_le_one_right (ha i hi).1 h.2

structure Formula (n m : ℕ) where
  varAt : Fin m → Fin 3 → Fin n
  wants : Fin m → Fin 3 → Bool

abbrev Truth (n : ℕ) := Fin n → Bool
abbrev Pick (m : ℕ) := Fin m → Fin 3
abbrev Policy (m : ℕ) := Fin m → Fin 3 → ℝ

variable {n m : ℕ}

def matchesAt (f : Formula n m) (a : Truth n) (i : Fin m) (j : Fin 3) :=
  a (f.varAt i j) = f.wants i j

instance (f : Formula n m) (a : Truth n) (i : Fin m) (j : Fin 3) :
    Decidable (matchesAt f a i j) := inferInstanceAs (Decidable (a (f.varAt i j) = f.wants i j))

def Satisfiable (f : Formula n m) : Prop :=
  ∃ a, ∀ i, ∃ j, matchesAt f a i j

def Valid (p : Policy m) := ∀ i j, UnitRate (p i j)

def required (f : Formula n m) (a : Truth n) (p : Policy m) (i : Fin m) (j : Fin 3) :=
  if matchesAt f a i j then 1 else 1-p i j

def clause (f : Formula n m) (a : Truth n) (b : Pick m) (p : Policy m) (i : Fin m) :=
  (∏ j, required f a p i j)*p i (b i)

def passProb (f : Formula n m) (a : Truth n) (b : Pick m) (p : Policy m) :=
  ∏ i, clause f a b p i

/-! The actual order of the variable scans is immaterial. All factors
off the relevant variable equal one. -/

def scan (f : Formula n m) (a : Truth n) (p : Policy m) (v : Fin n) :=
  ∏ i, ∏ j, if f.varAt i j = v then required f a p i j else 1

def trajectory (f : Formula n m) (a : Truth n) (b : Pick m) (p : Policy m) :=
  (∏ v, scan f a p v) * ∏ i, p i (b i)

def regroup_stmt : Prop :=
  ∀ n m (f : Formula n m) a b p, trajectory f a b p = passProb f a b p

theorem regroup : regroup_stmt := by
  intro n m f a b p
  unfold trajectory scan passProb clause
  rw [Finset.prod_comm,Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  simp

lemma gate_range (f : Formula n m) (a : Truth n) {p : Policy m} (hp : Valid p) (i j) :
    UnitRate (required f a p i j) := by
  unfold required
  split
  · exact unit_one
  · exact (hp i j).miss

lemma clause_range (f : Formula n m) (a : Truth n) (b : Pick m) {p : Policy m}
    (hp : Valid p) (i) : UnitRate (clause f a b p i) :=
  (unit_prod univ _ (fun j _ => gate_range f a hp i j)).mul (hp i (b i))

lemma trajectory_range (f : Formula n m) (a : Truth n) (b : Pick m) {p : Policy m}
    (hp : Valid p) : UnitRate (trajectory f a b p) := by
  rw [regroup n m f a b p]
  exact unit_prod univ _ (fun i _ => clause_range f a b hp i)

def conflict_stmt : Prop :=
  ∀ n m (f : Formula n m), ¬ Satisfiable f → ∀ a b p, Valid p →
    trajectory f a b p ≤ 1/4

theorem conflict : conflict_stmt := by
  intro n m f hf a b p hp
  have he : ∃ i, ¬ matchesAt f a i (b i) := by
    by_contra! h
    exact hf ⟨a,fun i => ⟨b i,h i⟩⟩
  obtain ⟨i,hi⟩ := he
  rw [regroup n m f a b p]
  refine (single_bound univ (clause f a b p) (fun j _ => clause_range f a b hp j)
    (mem_univ i)).trans ?_
  have hh := single_bound univ (required f a p i) (fun j _ => gate_range f a hp i j)
    (mem_univ (b i))
  have h1 : required f a p i (b i) = 1 - p i (b i) := if_neg hi
  rw [h1] at hh
  refine (mul_le_mul_of_nonneg_right hh (hp i (b i)).1).trans ?_
  nlinarith only [sq_nonneg (p i (b i) - 1/2)]

def witnessPolicy (f : Formula n m) (a : Truth n) : Policy m :=
  fun i j => if matchesAt f a i j then 1 else 0

lemma witness_valid (f : Formula n m) (a : Truth n) : Valid (witnessPolicy f a) :=
  fun _ _ => unit_bit _

lemma witness_gate (f : Formula n m) (a : Truth n) (i j) :
    required f a (witnessPolicy f a) i j = 1 := by
  by_cases h : matchesAt f a i j <;> simp [required,witnessPolicy,h]

def perfect_run_stmt : Prop :=
  ∀ n m (f : Formula n m), Satisfiable f →
    ∃ a b p, Valid p ∧ (∀ i j, p i j = 0 ∨ p i j = 1) ∧ trajectory f a b p = 1

theorem perfect_run : perfect_run_stmt := by
  intro n m f hf
  obtain ⟨a,ha⟩ := hf
  choose b hb using ha
  refine ⟨a,b,witnessPolicy f a,witness_valid f a,?_,?_⟩
  · intro i j
    unfold witnessPolicy
    split <;> simp
  · rw [regroup n m f a b _]
    unfold passProb
    apply Finset.prod_eq_one
    intro i _
    simp only [clause,witness_gate,Finset.prod_const_one,one_mul]
    exact if_pos (hb i)

/-! A linear list of distinct states for each variable path, a binary
clause tree and the two absorbing outcomes. The fourth leaf reuses
the last test. Observation equality is equality of the displayed keys. -/

inductive Place (n m : ℕ)
  | selectVar (v : Fin n)
  | pad (i : Fin m) (j : Fin 3)
  | rejectOne (i : Fin m) (j : Fin 3)
  | selectLeaf (i : Fin m) (j : Fin 3)
  | requireOne (i : Fin m) (j : Fin 3)
  | sink (win : Bool)
  deriving DecidableEq

def observe : Place n m → Sum (Place n m) (Fin m × Fin 3)
  | .rejectOne i j => .inr (i,j)
  | .requireOne i j => .inr (i,j)
  | v => .inl v

def observation_bound_stmt : Prop :=
  ∀ n m (x y z : Place n m), observe x = observe y → observe x = observe z →
    x = y ∨ x = z ∨ y = z

theorem observation_bound : observation_bound_stmt := by
  intro n m x y z hxy hxz
  have ht (v : Place n m) (t : Place n m) (h : observe v = .inl t) : v = t := by
    cases v <;> simp [observe] at h <;> exact h
  have hu (v : Place n m) (i : Fin m) (j : Fin 3) (h : observe v = .inr (i,j)) :
      v = .rejectOne i j ∨ v = .requireOne i j := by
    cases v <;> simp [observe] at h ⊢ <;> exact h
  cases he : observe x with
  | inl t => exact Or.inl ((ht x t he).trans (ht y t (hxy.symm.trans he)).symm)
  | inr pair =>
    obtain ⟨i,j⟩ := pair
    have hw := hu x i j he
    have hv := hu y i j (hxy.symm.trans he)
    have hk := hu z i j (hxz.symm.trans he)
    rcases hw with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hk with rfl|rfl <;> simp

def pathNode (f : Formula n m) (a : Truth n) (i : Fin m) (j : Fin 3) : Place n m :=
  if matchesAt f a i j then .pad i j else .rejectOne i j

def actual_clash_stmt : Prop :=
  ∀ n m (f : Formula n m), ¬ Satisfiable f → ∀ a (b : Pick m), ∃ i,
    pathNode f a i (b i) ≠ .requireOne i (b i) ∧
    observe (pathNode f a i (b i)) = observe (.requireOne i (b i))

theorem actual_clash : actual_clash_stmt := by
  intro n m f hf a b
  have ht : ∃ i, ¬ matchesAt f a i (b i) := by
    by_contra! h
    exact hf ⟨a,fun i => ⟨b i,h i⟩⟩
  obtain ⟨i,hi⟩ := ht
  exact ⟨i,by simp [pathNode,hi,observe]⟩

def decode (x y : Bool) : Fin 3 := if x then 2 else if y then 1 else 0

def private_tree_stmt : Prop :=
  (∀ j : Fin 3, ∃ x y, decode x y = j) ∧ decode true true = decode true false

theorem private_tree : private_tree_stmt := by
  refine ⟨?_,rfl⟩
  intro j
  fin_cases j
  · exact ⟨false,false,rfl⟩
  · exact ⟨false,true,rfl⟩
  · exact ⟨true,false,rfl⟩

/-! The conditional product bound even permits a joint distribution
of private selectors. Point masses supply the yes witnesses. -/
abbrev Plans (n m k : ℕ) := Fin k → Truth n × Pick m
abbrev Tests (m k : ℕ) := Fin k → Policy m

def Law {I : Type} [Fintype I] (w : I → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def AllValid {k : ℕ} (p : Tests m k) := ∀ i, Valid (p i)

def presampled {k : ℕ} (f : Formula n m) (p : Tests m k) (b : Plans n m k) :=
  ∏ i, trajectory f (b i).1 (b i).2 (p i)

def survival {k : ℕ} (f : Formula n m) (p : Tests m k) (w : Plans n m k → ℝ) :=
  ∑ b, w b * presampled f p b

def amplification_stmt : Prop :=
  ∀ n m (f : Formula n m), ¬ Satisfiable f → ∀ k (p : Tests m k) (w : Plans n m k → ℝ),
    AllValid p → Law w → survival f p w ≤ (1/4:ℝ)^k

theorem amplification : amplification_stmt := by
  intro n m f hf k p w hp hw
  have ht (b : Plans n m k) : presampled f p b ≤ (1/4:ℝ)^k := by
    have he : ∏ _ : Fin k, (1/4:ℝ) = (1/4:ℝ)^k := by simp
    rw [← he]
    exact Finset.prod_le_prod (fun i _ => (trajectory_range f (b i).1 (b i).2 (hp i)).1)
      (fun i _ => conflict n m f hf (b i).1 (b i).2 _ (hp i))
  calc
    survival f p w ≤ ∑ b, w b * (1/4:ℝ)^k :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ht b) (hw.1 b)
    _ = (1/4:ℝ)^k := by rw [← Finset.sum_mul,hw.2,one_mul]

def deterministic_witness_stmt : Prop :=
  ∀ n m (f : Formula n m), Satisfiable f → ∀ k, ∃ (p : Tests m k) (w : Plans n m k → ℝ),
    AllValid p ∧ Law w ∧ survival f p w = 1 ∧
    (∀ t i j, p t i j = 0 ∨ p t i j = 1) ∧ ∃ b, w b = 1

theorem deterministic_witness : deterministic_witness_stmt := by
  classical
  intro n m f hf k
  obtain ⟨a,b,p,hp,hd,hv⟩ := perfect_run n m f hf
  let x : Plans n m k := fun _ => (a,b)
  let w : Plans n m k → ℝ := fun y => if y = x then 1 else 0
  refine ⟨fun _ => p,w,fun _ => hp,⟨fun y => (unit_bit (y=x)).1,?_⟩,?_,
    fun _ => hd,x,if_pos rfl⟩
  · simp [w]
  · simp [survival,presampled,w,x,hv]

def disc {k : ℕ} (f : Formula n m) (p : Tests m k) (w : Plans n m k → ℝ)
    (γ : ℝ) (H : ℕ) := γ^H * survival f p w

def discounted_gap_stmt : Prop :=
  ∀ n m (f : Formula n m) k (γ : ℝ) H (c : ℝ), 0 < γ → (1/4:ℝ)^k < c → c ≤ 1 →
    (Satisfiable f ↔ ∃ (p : Tests m k) (w : Plans n m k → ℝ),
      AllValid p ∧ Law w ∧ c * γ^H ≤ disc f p w γ H)

theorem discounted_gap : discounted_gap_stmt := by
  intro n m f k γ H c hγ hc hc1
  constructor
  · intro hf
    obtain ⟨p,w,hp,hw,hv,_⟩ := deterministic_witness n m f hf k
    refine ⟨p,w,hp,hw,?_⟩
    rw [disc,hv,mul_one]
    exact mul_le_of_le_one_left (pow_nonneg hγ.le _) hc1
  · rintro ⟨p,w,hp,hw,hv⟩
    by_contra hf
    have h := (amplification n m f hf k p w hp hw).trans_lt hc
    rw [disc,mul_comm c] at hv
    exact (mul_lt_mul_of_pos_left h (pow_pos hγ H)).not_ge hv

/-! Mixing by restart. The base value uses normalized rewards.
The hypotheses in this section are finite balance and Bellman equations. -/

section Flow
variable {I : Type} [Fintype I]

def advance (P : I → I → ℝ) (μ : I → ℝ) (j : I) := ∑ i, μ i * P i j
def rewardAt (μ r : I → ℝ) := ∑ i, μ i * r i

def reset (P : I → I → ℝ) (ν : I → ℝ) (ρ : ℝ) :=
  fun i j => (1-ρ)*P i j + ρ*ν j

def balance (a : ℝ) (d μ : I → ℝ) (P : I → I → ℝ) :=
  ∀ j, d j = (1-a)*μ j + a*advance P d j

def valueEq (a : ℝ) (r v : I → ℝ) (P : I → I → ℝ) :=
  ∀ i, v i = (1-a)*r i + a*∑ j, P i j * v j

def pairing_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : I → I → ℝ) a d μ r v, a < 1 →
    balance a d μ P → valueEq a r v P → rewardAt d r = rewardAt μ v

theorem pairing : pairing_stmt := by
  intro I inst P a d μ r v ha hd hv
  have h1 : rewardAt d v = (1-a)*rewardAt μ v + a * rewardAt (advance P d) v := by
    unfold rewardAt
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hd j]
    ring
  have h2 : rewardAt d v = (1-a)*rewardAt d r + a * rewardAt (advance P d) v := by
    have he : rewardAt (advance P d) v = ∑ i, d i * ∑ j, P i j * v j := by
      simp only [rewardAt,advance,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    rw [he]
    unfold rewardAt
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hv i]
    ring
  exact mul_left_cancel₀ (sub_ne_zero.mpr ha.ne') (add_right_cancel (h2.symm.trans h1))

lemma reset_action (P : I → I → ℝ) (ν : I → ℝ) (ρ : ℝ) {d : I → ℝ}
    (hd : Law d) (j : I) :
    advance (reset P ν ρ) d j = (1-ρ)*advance P d j + ρ*ν j := by
  unfold advance reset
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rw [← Finset.sum_mul,hd.2,one_mul]

def reset_stationary_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : I → I → ℝ) ν ρ (d : I → ℝ) r v, 0 < ρ →
    Law d → (∀ j, d j = advance (reset P ν ρ) d j) → valueEq (1-ρ) r v P →
    rewardAt d r = rewardAt ν v

theorem reset_stationary : reset_stationary_stmt := by
  intro I inst P ν ρ d r v hρ hd hs hv
  refine pairing I P (1-ρ) d ν r v (by linarith) ?_ hv
  intro j
  exact (hs j).trans (by rw [reset_action P ν ρ hd j];ring)

def resetStart (γ ρ : ℝ) (μ ν : I → ℝ) :=
  fun i => ((1-γ)*μ i + γ*ρ*ν i)/(1-γ*(1-ρ))

def reset_discounted_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : I → I → ℝ) μ ν γ ρ (d : I → ℝ) r v,
    γ*(1-ρ) < 1 → Law d → balance γ d μ (reset P ν ρ) →
    valueEq (γ*(1-ρ)) r v P → rewardAt d r = rewardAt (resetStart γ ρ μ ν) v

theorem reset_discounted : reset_discounted_stmt := by
  intro I inst P μ ν γ ρ d r v ha hd hs hv
  refine pairing I P _ d _ r v ha ?_ hv
  intro j
  refine (hs j).trans ?_
  rw [reset_action P ν ρ hd j,resetStart]
  have hn : 1-γ*(1-ρ) ≠ 0 := sub_ne_zero.mpr ha.ne'
  field_simp
  ring

end Flow

/-! Paired restart states. A miss at the first state restarts.
A hit at the second state fails. We record both absorbing exits
of the attempt, with no reward on an endless succession of restarts. -/

def good : List ℝ → ℝ
  | [] => 1
  | p::ps => p*(1-p)*good ps

def bad : List ℝ → ℝ
  | [] => 0
  | p::ps => p^2 + p*(1-p)*bad ps

def bounded (ps : List ℝ) := ∀ p ∈ ps, UnitRate p
def Inside (ps : List ℝ) := ∀ p ∈ ps, 0 < p ∧ p < 1
def gain (ps : List ℝ) := good ps / (good ps + bad ps)
def excess (q : ℝ) (ps : List ℝ) := q*good ps - bad ps

variable {ps : List ℝ} {p q ε : ℝ}

lemma bounded_cons : bounded (p::ps) ↔ UnitRate p ∧ bounded ps := by
  simp [bounded]

lemma inside_cons : Inside (p::ps) ↔ (0 < p ∧ p < 1) ∧ Inside ps := by
  simp [Inside]

lemma Inside.bounded (h : Inside ps) : bounded ps :=
  fun x hx => ⟨(h x hx).1.le,(h x hx).2.le⟩

lemma Inside.good_pos (h : Inside ps) : 0 < good ps := by
  induction ps with
  | nil => exact one_pos
  | cons p ps ih =>
    obtain ⟨⟨hp,hq⟩,ht⟩ := inside_cons.mp h
    exact mul_pos (mul_pos hp (sub_pos.mpr hq)) (ih ht)

def exits_stmt : Prop :=
  ∀ ps, bounded ps → 0 ≤ good ps ∧ 0 ≤ bad ps ∧ good ps + bad ps ≤ 1

theorem exits : exits_stmt := by
  intro ps h
  induction ps with
  | nil => norm_num [good,bad]
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := bounded_cons.mp h
    obtain ⟨hs,hf,he⟩ := ih ht
    have hw := (hp.mul hp.miss).1
    rw [good,bad]
    exact ⟨mul_nonneg hw hs,add_nonneg (sq_nonneg _) (mul_nonneg hw hf),
      by linarith only [mul_le_mul_of_nonneg_left he hw,hp.2]⟩

def renewal_stmt : Prop :=
  ∀ ps, bounded ps →
    gain ps = good ps + (1-(good ps+bad ps))*gain ps ∧
    (∀ x, 0 ≤ x → x = good ps + (1-(good ps+bad ps))*x → gain ps ≤ x)

theorem renewal : renewal_stmt := by
  intro ps h
  obtain ⟨hs,hf,_⟩ := exits ps h
  by_cases he : good ps+bad ps = 0
  · have hg : good ps = 0 := by linarith
    have hz : gain ps = 0 := by rw [gain,hg,zero_div]
    rw [hz,hg]
    exact ⟨by ring,fun _ hx _ => hx⟩
  · have hi : gain ps * (good ps+bad ps) = good ps := div_mul_cancel₀ _ he
    refine ⟨by linarith only [hi],?_⟩
    intro x _ hx
    apply le_of_eq
    apply mul_right_cancel₀ he
    linarith only [hx,hi]

def gain_interior_stmt : Prop :=
  ∀ ps, bounded ps → 0 < gain ps → Inside ps

theorem gain_interior : gain_interior_stmt := by
  intro ps h hg
  have hn : good ps ≠ 0 := by
    intro he
    rw [gain,he,zero_div] at hg
    exact lt_irrefl _ hg
  clear hg
  induction ps with
  | nil => simp [Inside]
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := bounded_cons.mp h
    rw [good] at hn
    have hu := left_ne_zero_of_mul hn
    have hx := left_ne_zero_of_mul hu
    have hy := right_ne_zero_of_mul hu
    exact inside_cons.mpr ⟨⟨lt_of_le_of_ne hp.1 (Ne.symm hx),
      lt_of_le_of_ne hp.2 (Ne.symm (sub_ne_zero.mp hy))⟩,ih ht (right_ne_zero_of_mul hn)⟩

def odds (x : ℝ) := x/(1-x)

def odds_test_stmt : Prop :=
  ∀ ps ε, Inside ps → ε < 1 → (1-ε ≤ gain ps ↔ 0 ≤ excess (odds ε) ps)

theorem odds_test : odds_test_stmt := by
  intro ps ε h hε
  have hd := add_pos_of_pos_of_nonneg h.good_pos (exits ps h.bounded).2.1
  rw [gain,le_div_iff₀ hd,excess,sub_nonneg,odds,div_mul_eq_mul_div,
    le_div_iff₀ (sub_pos.mpr hε)]
  constructor <;> intro hx <;> linarith only [hx]

/-! Optimal control of the suffix for a prescribed error budget. -/

def update (x y : ℝ) := x*(1-x)*y-x^2
def clipRate (y : ℝ) := y/(1+y)
def peak (y : ℝ) := y^2/(4*(1+y))
def best (q : ℝ) : ℕ → ℝ
  | 0 => q
  | j+1 => peak (best q j)

def endpoint (ε : ℝ) (t : ℕ) := clipRate (best (odds ε) t)

def witnessTail (q : ℝ) : ℕ → List ℝ
  | 0 => []
  | t+1 => (clipRate (best q t) / 2)::witnessTail q t

lemma excess_cons (q p : ℝ) (ps : List ℝ) :
    excess q (p::ps) = update p (excess q ps) := by
  unfold excess update
  rw [good,bad]
  ring

lemma clip_inside {y : ℝ} (hy : 0 < y) : 0 < clipRate y ∧ clipRate y < 1 := by
  unfold clipRate
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma best_pos (hq : 0 < q) (t : ℕ) : 0 < best q t := by
  induction t with
  | zero => exact hq
  | succ t ih => rw [best,peak]; positivity

lemma odds_pos (he : 0 < ε) (hu : ε < 1) : 0 < odds ε :=
  div_pos he (sub_pos.mpr hu)

def complete_square_stmt : Prop :=
  ∀ (p y : ℝ), 0 < y →
    update p y = peak y - (1+y)*(p-clipRate y/2)^2

theorem complete_square : complete_square_stmt := by
  intro p y hy
  unfold update peak clipRate
  field_simp
  ring

def tail_bound_stmt : Prop :=
  ∀ q ps, 0 < q → bounded ps → excess q ps ≤ best q ps.length

theorem tail_bound : tail_bound_stmt := by
  intro q ps hq hp
  induction ps with
  | nil => simp [excess,good,bad,best]
  | cons p ps ih =>
    obtain ⟨hb,ht⟩ := bounded_cons.mp hp
    have hy := best_pos hq ps.length
    rw [excess_cons,List.length_cons,best]
    calc
      update p (excess q ps) ≤ update p (best q ps.length) :=
        sub_le_sub (mul_le_mul_of_nonneg_left (ih ht) (hb.mul hb.miss).1) le_rfl
      _ ≤ peak (best q ps.length) := by
        rw [complete_square _ _ hy]
        exact sub_le_self _ (by positivity)

def tail_equality_stmt : Prop :=
  ∀ q t, 0 < q → (witnessTail q t).length = t ∧ Inside (witnessTail q t) ∧
    excess q (witnessTail q t) = best q t

theorem tail_equality : tail_equality_stmt := by
  intro q t hq
  induction t with
  | zero => simp [witnessTail,Inside,excess,good,bad,best]
  | succ t ih =>
    have hy := best_pos hq t
    have hc := clip_inside hy
    rw [witnessTail,List.length_cons,ih.1,inside_cons,excess_cons,ih.2.2,
      complete_square _ _ hy,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,best]
    exact ⟨rfl,⟨⟨half_pos hc.1,by linarith only [hc.2]⟩,ih.2.1⟩,rfl⟩

lemma update_iff (hp : 0 < p) {y : ℝ} (hy : 0 < y) :
    0 ≤ update p y ↔ p ≤ clipRate y := by
  rw [clipRate,le_div_iff₀ (by positivity : 0 < 1+y)]
  rw [show update p y = p*(y-p*(1+y)) by unfold update;ring]
  exact (mul_nonneg_iff_of_pos_left hp).trans sub_nonneg

def feasible (ε : ℝ) (t : ℕ) (p : ℝ) :=
  ∃ ps : List ℝ, ps.length = t ∧ bounded (p::ps) ∧ 1-ε ≤ gain (p::ps)

def exact_threshold_stmt : Prop :=
  ∀ ε, 0 < ε → ε < 1 → ∀ t p, feasible ε t p ↔ 0 < p ∧ p ≤ endpoint ε t

theorem exact_threshold : exact_threshold_stmt := by
  intro ε he hu t p
  have hq := odds_pos he hu
  have hy := best_pos hq t
  constructor
  · rintro ⟨ps,ht,hb,hg⟩
    have hi := gain_interior _ hb ((sub_pos.mpr hu).trans_le hg)
    have hp := (inside_cons.mp hi).1.1
    have hx := (odds_test _ _ hi hu).mp hg
    rw [excess_cons] at hx
    obtain ⟨h1,h2⟩ := bounded_cons.mp hb
    have hm := tail_bound _ _ hq h2
    rw [ht] at hm
    exact ⟨hp,(update_iff hp hy).mp (hx.trans (sub_le_sub
      (mul_le_mul_of_nonneg_left hm (h1.mul h1.miss).1) le_rfl))⟩
  · rintro ⟨hp,hb⟩
    obtain ⟨hl,hw,hv⟩ := tail_equality _ t hq
    have hi := inside_cons.mpr (And.intro (And.intro hp (hb.trans_lt (clip_inside hy).2)) hw)
    refine ⟨_,hl,hi.bounded,(odds_test _ _ hi hu).mpr ?_⟩
    rw [excess_cons,hv]
    exact (update_iff hp hy).mpr hb

def endpoint_attained_stmt : Prop :=
  ∀ ε, 0 < ε → ε < 1 → ∀ t, feasible ε t (endpoint ε t) ∧
    ∀ p, feasible ε t p → p ≤ endpoint ε t

theorem endpoint_attained : endpoint_attained_stmt := by
  intro ε he hu t
  have h := exact_threshold ε he hu t
  exact ⟨(h _).mpr ⟨(clip_inside (best_pos (odds_pos he hu) t)).1,le_rfl⟩,
    fun p hp => ((h p).mp hp).2⟩

def squash (x : ℝ) := (x/(2-x))^2

lemma squash_clip (y : ℝ) (hy : 0 < y) : clipRate (peak y) = squash (clipRate y) := by
  have ht : 0 < 2-clipRate y := by linarith only [(clip_inside hy).2]
  have h1 : 0 < 1+peak y := by unfold peak; positivity
  rw [clipRate,squash,div_pow,div_eq_div_iff h1.ne' (pow_ne_zero _ ht.ne')]
  unfold peak clipRate
  field_simp
  ring

def threshold_recursion_stmt : Prop :=
  ∀ ε, 0 < ε → ε < 1 → endpoint ε 0 = ε ∧
    ∀ t, endpoint ε (t+1) = squash (endpoint ε t)

theorem threshold_recursion : threshold_recursion_stmt := by
  intro ε he hu
  constructor
  · have h := odds_pos he hu
    change clipRate (odds ε) = ε
    rw [clipRate,div_eq_iff (by positivity : 1 + odds ε ≠ 0)]
    have hn := sub_ne_zero.mpr hu.ne'
    unfold odds
    field_simp
    ring
  · exact fun t => squash_clip _ (best_pos (odds_pos he hu) t)

def forced_size_stmt : Prop :=
  ∀ ε, 0 < ε → ε < 1 → ∀ t p, feasible ε t p → 0 < p ∧ p ≤ ε^(2^t : ℕ)

theorem forced_size : forced_size_stmt := by
  intro ε he hu t p h
  obtain ⟨hp,hb⟩ := (exact_threshold _ he hu t p).mp h
  refine ⟨hp,hb.trans ?_⟩
  clear hp hb h p
  induction t with
  | zero => rw [pow_zero,pow_one,(threshold_recursion _ he hu).1]
  | succ t ih =>
    have hh : 0 < endpoint ε t ∧ endpoint ε t < 1 :=
      clip_inside (best_pos (odds_pos he hu) t)
    have hd : 1 ≤ 2-endpoint ε t := by linarith only [hh.2]
    rw [(threshold_recursion _ he hu).2 t,squash,pow_succ (2:ℕ) t,pow_mul]
    exact pow_le_pow_left₀ (div_nonneg hh.1.le (zero_le_one.trans hd))
      ((div_le_self hh.1.le hd).trans ih) 2

def denominator_floor_stmt : Prop :=
  ∀ ε, 0 < ε → ε < 1 → ∀ t (a b : ℕ), 0 < b → feasible ε t (a/b:ℝ) →
    1 ≤ (b:ℝ)*ε^(2^t : ℕ)

theorem denominator_floor : denominator_floor_stmt := by
  intro ε he hu t a b hb h
  obtain ⟨hp,hb1⟩ := forced_size _ he hu t _ h
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have ha : 0 < a := by
    by_contra! ha
    rw [Nat.eq_zero_of_le_zero ha,Nat.cast_zero,zero_div] at hp
    exact lt_irrefl _ hp
  have ha1 : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  rw [mul_comm]
  exact ha1.trans ((div_le_iff₀ hb0).mp hb1)

def dyadic_floor_stmt : Prop :=
  ∀ k t a b : ℕ, 0 < k → 0 < b → feasible ((1/2:ℝ)^k) t (a/b:ℝ) →
    2^(k * 2^t) ≤ b

theorem dyadic_floor : dyadic_floor_stmt := by
  intro k t a b hk hb h
  have hu := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk.ne'
  have he := denominator_floor _ (by positivity) hu t a b hb h
  rw [← pow_mul,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at he
  exact_mod_cast he

def closed (u : ℝ) := 4*u/(1+u)^2

def double_argument_stmt : Prop :=
  ∀ u, 0 < u → squash (closed u) = closed (u^2)

theorem double_argument : double_argument_stmt := by
  intro u hu
  have hd : 0 < 2-closed u := by
    rw [sub_pos,closed,div_lt_iff₀ (by positivity)]
    nlinarith only [sq_nonneg u]
  rw [squash,div_pow]
  change (closed u)^2/(2-closed u)^2 = 4*u^2/(1+u^2)^2
  rw [div_eq_div_iff (pow_ne_zero _ hd.ne') (by positivity)]
  unfold closed
  field_simp
  ring

def quadratic_iteration_stmt : Prop :=
  ∀ u, 0 < u → closed u < 1 → ∀ t,
    endpoint (closed u) t = closed (u^(2^t : ℕ))

theorem quadratic_iteration : quadratic_iteration_stmt := by
  intro u hu h1 t
  have he : 0 < closed u := by unfold closed;positivity
  have hr := threshold_recursion _ he h1
  induction t with
  | zero => rw [hr.1,pow_zero,pow_one]
  | succ t ih =>
    rw [hr.2,ih,pow_succ (2:ℕ) t,pow_mul,double_argument _ (by positivity)]

def no_maximum_stmt : Prop :=
  ∀ t : ℕ,
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ p, feasible ε t p) ∧
    (∀ (p : ℝ) (ps : List ℝ), ps.length = t → bounded (p::ps) → gain (p::ps) < 1)

theorem no_maximum : no_maximum_stmt := by
  intro t
  constructor
  · intro ε he hu
    exact ⟨_,(endpoint_attained _ he hu t).1⟩
  · intro p ps _ hb
    by_contra! hn
    have h := gain_interior _ hb (zero_lt_one.trans_le hn)
    have ht := (inside_cons.mp h).1
    have hx := (exits ps (bounded_cons.mp hb).2).2.1
    have hf : 0 < bad (p::ps) := by
      rw [bad]
      exact add_pos_of_pos_of_nonneg (pow_pos ht.1 _) (mul_nonneg
        (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) hx)
    have hg := h.good_pos
    exact ((div_lt_one (add_pos hg hf)).mpr (lt_add_of_pos_right _ hf)).not_ge hn

def fraction_step_stmt : Prop :=
  ∀ a b : ℕ, 0 < a → a < b →
    squash (a/b:ℝ) = ((a^2:ℕ):ℝ) / (((2*b-a)^2:ℕ):ℝ) ∧
    a^2 < (2*b-a)^2 ∧ (2*b-a)^2 < 4*b^2

theorem fraction_step : fraction_step_stmt := by
  intro a b ha hb
  have h0 : 0 < (b:ℝ) := by exact_mod_cast (ha.trans hb)
  have h1 : a ≤ 2*b := by omega
  refine ⟨?_,pow_lt_pow_left₀ (by omega) (Nat.zero_le a) (by decide),?_⟩
  · rw [squash,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub h1,Nat.cast_mul,Nat.cast_ofNat,
      ← div_pow]
    have h2 : (2:ℝ)*b-a ≠ 0 := by
      have hh : (a:ℝ) < b := by exact_mod_cast hb
      linarith
    have h3 : (2:ℝ)-a/b ≠ 0 := by
      rw [sub_ne_zero]
      exact (lt_trans ((div_lt_one h0).mpr (by exact_mod_cast hb)) (by norm_num : (1:ℝ)<2)).ne'
    congr 1
    field_simp
  · have hi := pow_lt_pow_left₀ (by omega : 2*b-a < 2*b) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)
    exact hi.trans_eq (by ring)

/-! Actual transition clock for the restart construction.
The empty suffix means already in success. On a nonempty suffix,
a first miss restarts after one step. A hit followed by a miss
advances after two. Two hits absorb in failure. -/

def within (base : List ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 1
  | 0, _::_ => 0
  | 1, _::_ => 0
  | t+2, x::xs => (1-x)*within base (t+1) base + x*(1-x)*within base t xs

def back (xs : List ℝ) := 1-(good xs + bad xs)
def endAttempt (xs : List ℝ) (v : ℝ) := good xs + back xs*v

lemma affine_step (x v : ℝ) (xs : List ℝ) :
    endAttempt (x::xs) v = (1-x)*v + x*(1-x)*endAttempt xs v := by
  unfold endAttempt back
  rw [good,bad]
  ring

lemma coeff_back (hb : bounded ps) : UnitRate (back ps) := by
  obtain ⟨hs,hf,he⟩ := exits ps hb
  exact (show UnitRate (good ps+bad ps) from ⟨add_nonneg hs hf,he⟩).miss

lemma gain_unit (hb : bounded ps) : UnitRate (gain ps) := by
  obtain ⟨hs,hf,_⟩ := exits ps hb
  have he := add_nonneg hs hf
  refine ⟨div_nonneg hs he,?_⟩
  rcases he.eq_or_lt with h|h
  · rw [gain,← h,div_zero]
    exact zero_le_one
  · exact (div_le_one h).mpr (le_add_of_nonneg_right hf)

lemma endAttempt_zero (v : ℝ) : endAttempt [] v = 1 := by
  simp [endAttempt,back,good,bad]

lemma within_bounds {base : List ℝ} (hb : bounded base) (t : ℕ) (xs : List ℝ)
    (hx : bounded xs) :
    0 ≤ within base t xs ∧ within base t xs ≤ endAttempt xs (gain base) := by
  induction t using Nat.strong_induction_on generalizing xs with
  | h t ih =>
    cases xs with
    | nil => rw [within,endAttempt_zero];exact ⟨zero_le_one,le_rfl⟩
    | cons p xs =>
      have hlo : 0 ≤ endAttempt (p::xs) (gain base) :=
        add_nonneg (exits _ hx).1 (mul_nonneg (coeff_back hx).1 (gain_unit hb).1)
      match t with
      | 0 => exact ⟨le_rfl,hlo⟩
      | 1 => exact ⟨le_rfl,hlo⟩
      | t+2 =>
        obtain ⟨hp,hs⟩ := bounded_cons.mp hx
        obtain ⟨hl,hh⟩ := ih (t+1) (by omega) base hb
        obtain ⟨hl',hh'⟩ := ih t (by omega) xs hs
        have he : endAttempt base (gain base) = gain base := (renewal _ hb).1.symm
        rw [he] at hh
        rw [within,affine_step]
        have hw := (hp.mul hp.miss).1
        exact ⟨add_nonneg (mul_nonneg hp.miss.1 hl) (mul_nonneg hw hl'),
          add_le_add (mul_le_mul_of_nonneg_left hh hp.miss.1)
            (mul_le_mul_of_nonneg_left hh' hw)⟩

lemma within_le (hb : bounded ps) (t : ℕ) : within ps t ps ≤ gain ps :=
  (within_bounds hb t ps hb).2.trans_eq (renewal _ hb).1.symm

lemma one_block (base : List ℝ) {v : ℝ} {T : ℕ}
    (hv : ∀ t, T ≤ t → v ≤ within base t base) (xs : List ℝ) (hb : bounded xs)
    (t : ℕ) (ht : T+2*xs.length ≤ t) :
    endAttempt xs v ≤ within base t xs := by
  induction xs generalizing t with
  | nil => rw [within,endAttempt_zero]
  | cons p xs ih =>
    rw [List.length_cons] at ht
    obtain ⟨hp,hx⟩ := bounded_cons.mp hb
    match t with
    | 0 => omega
    | 1 => omega
    | t+2 =>
      rw [affine_step,within]
      exact add_le_add (mul_le_mul_of_nonneg_left (hv _ (by omega)) hp.miss.1)
        (mul_le_mul_of_nonneg_left (ih hx t (by omega)) (hp.mul hp.miss).1)

def geometric_time_stmt : Prop :=
  ∀ ps, bounded ps → ∀ k t : ℕ, 2*ps.length*k ≤ t →
    gain ps * (1-(back ps)^k) ≤ within ps t ps ∧ within ps t ps ≤ gain ps

theorem geometric_time : geometric_time_stmt := by
  intro ps hb k t ht
  refine ⟨?_,within_le hb t⟩
  induction k generalizing t with
  | zero =>
    rw [pow_zero,sub_self,mul_zero]
    exact (within_bounds hb t ps hb).1
  | succ k ih =>
    have he : gain ps * (1-back ps^(k+1)) = endAttempt ps (gain ps*(1-back ps^k)) := by
      have h : gain ps = good ps + back ps * gain ps := (renewal ps hb).1
      rw [endAttempt,pow_succ]
      linarith only [h]
    rw [he]
    rw [Nat.mul_succ] at ht
    exact one_block ps ih ps hb t ht

def actualMean (ps : List ℝ) (T : ℕ) :=
  (∑ t ∈ range T, within ps t ps) / (T:ℝ)

def uniform_error_stmt : Prop :=
  ∀ ps, bounded ps → ∀ k T : ℕ, 2*ps.length*k ≤ T → 0 < T →
    gain ps - back ps^k - (2*ps.length*k:ℕ)/(T:ℝ) ≤ actualMean ps T ∧
    actualMean ps T ≤ gain ps

theorem uniform_error : uniform_error_stmt := by
  intro ps hb k T ht hT
  have h0 : 0 < (T:ℝ) := by exact_mod_cast hT
  let d := 2*ps.length*k
  let g := gain ps * (1-back ps^k)
  have hg : g ≤ 1 := by
    have hn := pow_nonneg (coeff_back hb).1 k
    exact (mul_le_of_le_one_right (gain_unit hb).1 (sub_le_self _ hn)).trans (gain_unit hb).2
  have hl (t : ℕ) (_ht' : t ∈ range T) :
      g ≤ within ps t ps + if t ∈ range d then 1 else 0 := by
    split
    · exact hg.trans (le_add_of_nonneg_left (within_bounds hb t ps hb).1)
    · rename_i h
      rw [add_zero]
      exact (geometric_time _ hb _ t (le_of_not_gt (mt mem_range.mpr h))).1
  have he := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at he
  have hset : (range T).filter (fun i => i ∈ range d) = range d := by
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨fun h => h.2,fun hi => ⟨hi.trans_le ht,hi⟩⟩
  rw [hset,Finset.sum_const,Finset.sum_const,card_range,card_range,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at he
  have hu : gain ps-back ps^k ≤ g := by
    unfold g
    linarith only [mul_le_of_le_one_left (pow_nonneg (coeff_back hb).1 k) (gain_unit hb).2]
  constructor
  · rw [actualMean,le_div_iff₀ h0,sub_mul,div_mul_cancel₀ _ h0.ne']
    change _ * (T:ℝ) - (d:ℝ) ≤ _
    linarith only [he,mul_le_mul_of_nonneg_right hu h0.le]
  · rw [actualMean,div_le_iff₀ h0]
    have hx := Finset.sum_le_sum (s:=range T) (fun t _ => within_le hb t)
    rw [Finset.sum_const,card_range,nsmul_eq_mul,mul_comm] at hx
    exact hx

open Filter Topology

def restart_average_stmt : Prop :=
  ∀ ps, bounded ps → Tendsto (actualMean ps) atTop (𝓝 (gain ps))

theorem restart_average : restart_average_stmt := by
  intro ps hb
  by_cases hn : good ps = 0
  · have h0 : gain ps = 0 := by rw [gain,hn,zero_div]
    have he : actualMean ps = fun _ => (0:ℝ) := by
      funext T
      have hu (t : ℕ) : within ps t ps = 0 :=
        le_antisymm ((within_le hb t).trans_eq h0) (within_bounds hb t ps hb).1
      simp [actualMean,hu]
    rw [he,h0]
    exact tendsto_const_nhds
  obtain ⟨hs,hf,_⟩ := exits _ hb
  have h1 : back ps < 1 := sub_lt_self _ (add_pos_of_pos_of_nonneg (hs.lt_of_ne (Ne.symm hn)) hf)
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos he) h1
  let d : ℕ := 2*ps.length*k
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (tendsto_const_div_atTop_nhds_zero_nat d)
    (ε/2) (half_pos he)
  refine ⟨N+d+1,?_⟩
  intro t ht
  have he1 := hN t (by omega)
  rw [Real.dist_eq,sub_zero] at he1
  have he2 := (le_abs_self _).trans_lt he1
  obtain ⟨hl,hu⟩ := uniform_error ps hb k t (by unfold d at ht;omega) (by omega)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu)]
  unfold d at he2
  linarith only [he2,hk,hl]

def limiting_policy (ε : ℝ) (t : ℕ) (p : ℝ) :=
  ∃ (xs : List ℝ) (v : ℝ), xs.length = t ∧ bounded (p::xs) ∧
    Tendsto (actualMean (p::xs)) atTop (𝓝 v) ∧ 1-ε ≤ v

def limiting_threshold_stmt : Prop :=
  ∀ ε, 0 < ε → ε < 1 → ∀ t p, limiting_policy ε t p ↔ 0 < p ∧ p ≤ endpoint ε t

theorem limiting_threshold : limiting_threshold_stmt := by
  intro ε he hu t p
  rw [← exact_threshold ε he hu t p]
  constructor
  · rintro ⟨xs,v,hl,hb,hv,hle⟩
    have heq := tendsto_nhds_unique hv (restart_average _ hb)
    exact ⟨xs,hl,hb,hle.trans_eq heq⟩
  · rintro ⟨xs,hl,hb,hv⟩
    exact ⟨xs,_,hl,hb,restart_average _ hb,hv⟩

/-! From the hitting-time law to a normalized discounted reward.
The finite sum starts just when the reward turns on. -/

def paid (γ : ℝ) (H t : ℕ) (x : ℝ) :=
  (1-γ) * ∑ j ∈ Finset.range t, γ^(H+j)*x

lemma paid_eq (γ : ℝ) (H t : ℕ) (x : ℝ) :
    paid γ H t x = γ^H*x*(1-γ^t) := by
  induction t with
  | zero => simp [paid]
  | succ t ih =>
    rw [paid,Finset.sum_range_succ,mul_add]
    unfold paid at ih
    rw [ih,pow_add,pow_succ]
    ring

def discounted_limit_stmt : Prop :=
  ∀ n m (f : Formula n m) k (p : Tests m k) (w : Plans n m k → ℝ) γ H,
    0 ≤ γ → γ < 1 →
    Tendsto (fun t => paid γ H t (survival f p w)) atTop (𝓝 (disc f p w γ H))

theorem discounted_limit : discounted_limit_stmt := by
  intro n m f k p w γ H hl hu
  simp only [paid_eq,disc]
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl hu)
  simpa using h.const_mul (γ^H * survival f p w)

lemma survive_unit {k : ℕ} (f : Formula n m) {p : Tests m k} {w : Plans n m k → ℝ}
    (hp : AllValid p) (hw : Law w) : UnitRate (survival f p w) := by
  have hu (b : Plans n m k) : UnitRate (presampled f p b) :=
    unit_prod univ _ (fun i _ => trajectory_range f (b i).1 (b i).2 (hp i))
  exact ⟨sum_nonneg (fun i _ => mul_nonneg (hw.1 i) (hu i).1),
    (sum_le_sum (s := univ) fun i _ => mul_le_of_le_one_right (hw.1 i) (hu i).2).trans_eq hw.2⟩

lemma bernoulli_miss (a : ℝ) (ha : UnitRate a) (H : ℕ) :
    1 - H * (1-a) ≤ a^H := by
  induction H with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih ha.1)
    have ht : 0 ≤ (t:ℝ) := by positivity
    nlinarith only [mul_nonneg ht (sq_nonneg (1-a))]

def mixing_horizon_stmt : Prop :=
  ∀ (H : ℕ) (τ : ℝ), 0 < H → 0 < τ → τ < 1 →
    let ρ := τ / (2*H)
    0 < ρ ∧ ρ < 1 ∧ ∀ a : ℝ, (1-ρ)*(1-ρ) ≤ a → a ≤ 1 →
      UnitRate a ∧ 1-τ ≤ a^H

theorem mixing_horizon : mixing_horizon_stmt := by
  intro H τ hH hτ hu
  dsimp only
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hone : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hρ : 0 < τ / (2*(H:ℝ)) := by positivity
  refine ⟨hρ,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  let ρ := τ / (2*(H:ℝ))
  intro a ha hb
  have hU : UnitRate a := ⟨(mul_self_nonneg _).trans ha,hb⟩
  refine ⟨hU,le_trans ?_ (bernoulli_miss a hU H)⟩
  have he : H*(2*ρ) = τ := by unfold ρ;field_simp
  have hx : 1-a ≤ 2*ρ := by
    change (1-ρ)*(1-ρ) ≤ a at ha
    nlinarith only [ha,sq_nonneg ρ]
  exact sub_le_sub_left ((mul_le_mul_of_nonneg_left hx hp.le).trans_eq he) 1

/-! Restart errors for both criteria, including the entrywise
minorization. The background law need not be uniform. -/
section Blend

variable {I : Type} [Fintype I]

def blend (σ : ℝ) (x y : I → ℝ) := fun i => (1-σ)*x i + σ*y i

lemma law_score {x v : I → ℝ} (hx : Law x) (hv : ∀ i, UnitRate (v i)) :
    UnitRate (rewardAt x v) :=
  ⟨sum_nonneg (fun i _ => mul_nonneg (hx.1 i) (hv i).1),
    (sum_le_sum (s := univ) fun i _ => mul_le_of_le_one_right (hx.1 i) (hv i).2).trans_eq hx.2⟩

lemma blend_law {σ : ℝ} {x y : I → ℝ} (hs : UnitRate σ) (hx : Law x) (hy : Law y) :
    Law (blend σ x y) := by
  refine ⟨fun i => add_nonneg (mul_nonneg hs.miss.1 (hx.1 i)) (mul_nonneg hs.1 (hy.1 i)),?_⟩
  simp only [blend,sum_add_distrib,← Finset.mul_sum,hx.2,hy.2]
  ring

lemma blend_error {σ : ℝ} {x y v : I → ℝ} (hs : UnitRate σ) (hx : Law x)
    (hy : Law y) (hv : ∀ i, UnitRate (v i)) :
    |rewardAt (blend σ x y) v - rewardAt x v| ≤ σ := by
  have he : rewardAt (blend σ x y) v = (1-σ)*rewardAt x v + σ*rewardAt y v := by
    simp only [rewardAt,blend,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]
  rw [he]
  obtain ⟨h0,h1⟩ := law_score hx hv
  obtain ⟨h2,h3⟩ := law_score hy hv
  exact abs_le.mpr ⟨by nlinarith only [mul_nonneg hs.1 h2,mul_le_of_le_one_right hs.1 h1],
    by nlinarith only [mul_nonneg hs.1 h0,mul_le_of_le_one_right hs.1 h3]⟩

def minorization_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : I → I → ℝ) e u ρ σ, (∀ i, Law (P i)) →
    Law e → Law u → UnitRate ρ → UnitRate σ → ∀ i,
    Law (reset P (blend σ e u) ρ i) ∧ ∀ j, ρ*σ*u j ≤ reset P (blend σ e u) ρ i j

theorem minorization : minorization_stmt := by
  intro I inst P e u ρ σ hP he hu hr hs i
  refine ⟨blend_law hr (hP i) (blend_law hs he hu),?_⟩
  intro j
  unfold reset blend
  rw [mul_assoc ρ σ]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg hs.miss.1 (he.1 j))) hr.1).trans
      (le_add_of_nonneg_left (mul_nonneg hr.miss.1 ((hP i).1 j)))

omit [Fintype I] in
lemma start_blend {γ ρ σ : ℝ} (e u : I → ℝ) (hg : UnitRate γ)
    (hr : UnitRate ρ) (hs : UnitRate σ) (ha : γ*(1-ρ) < 1) :
    ∃ β, UnitRate β ∧ β ≤ σ ∧
      resetStart γ ρ e (blend σ e u) = blend β e u := by
  have hp : 0 < 1-γ*(1-ρ) := sub_pos.mpr ha
  let a := γ*ρ/(1-γ*(1-ρ))
  have hU : UnitRate a := ⟨div_nonneg (hg.mul hr).1 hp.le,
    (div_le_one hp).mpr (by linarith [hg.2])⟩
  refine ⟨a*σ,hU.mul hs,mul_le_of_le_one_left hs.1 hU.2,?_⟩
  funext j
  unfold resetStart blend a
  field_simp
  ring

def stationary_error_stmt : Prop :=
  ∀ (I : Type) [Fintype I] P e u ρ σ (d r v : I → ℝ), Law d → Law e → Law u →
    UnitRate σ → 0 < ρ → (∀ i, UnitRate (v i)) →
    (∀ j, d j = advance (reset P (blend σ e u) ρ) d j) →
    valueEq (1-ρ) r v P → |rewardAt d r - rewardAt e v| ≤ σ

theorem stationary_error : stationary_error_stmt := by
  intro I inst P e u ρ σ d r v hd he hu hs hr hv h1 h2
  rw [reset_stationary I P _ _ _ _ _ hr hd h1 h2]
  exact blend_error hs he hu hv

def discounted_error_stmt : Prop :=
  ∀ (I : Type) [Fintype I] P e u γ ρ σ (d r v : I → ℝ), Law d → Law e → Law u →
    UnitRate γ → UnitRate ρ → UnitRate σ → γ*(1-ρ) < 1 → (∀ i, UnitRate (v i)) →
    balance γ d e (reset P (blend σ e u) ρ) →
    valueEq (γ*(1-ρ)) r v P → |rewardAt d r - rewardAt e v| ≤ σ

theorem discounted_error : discounted_error_stmt := by
  intro I inst P e u γ ρ σ d r v hd he hu hg hr hs ha hv h1 h2
  rw [reset_discounted I P _ _ _ _ _ _ _ ha hd h1 h2]
  obtain ⟨β,hβ,hσ,heq⟩ := start_blend e u hg hr hs ha
  rw [heq]
  exact (blend_error hβ he hu hv).trans hσ

end Blend

def mixing_gap_stmt : Prop :=
  ∀ n m (f : Formula n m) k (a : ℝ) H (τ σ : ℝ)
    (score : Tests m k → (Plans n m k → ℝ) → ℝ),
    UnitRate a → 1-τ ≤ a^H → (1/4:ℝ)^k+σ < 1-τ-σ →
    (∀ p w, AllValid p → Law w → |score p w - disc f p w a H| ≤ σ) →
    (Satisfiable f ↔ ∃ p w, AllValid p ∧ Law w ∧ 1-τ-σ ≤ score p w) ∧
    (¬ Satisfiable f → ∀ p w, AllValid p → Law w → score p w ≤ (1/4:ℝ)^k+σ)

theorem mixing_gap : mixing_gap_stmt := by
  intro n m f k a H τ σ score ha hv hgap herr
  have no (hf : ¬ Satisfiable f) (p : Tests m k) (w : Plans n m k → ℝ)
      (hp : AllValid p) (hw : Law w) : score p w ≤ (1/4:ℝ)^k+σ := by
    have h0 := (abs_le.mp (herr p w hp hw)).2
    have h1 := mul_le_of_le_one_left (survive_unit f hp hw).1
      (pow_le_one₀ ha.1 ha.2 (n := H))
    have h2 := amplification n m f hf k p w hp hw
    unfold disc at h0
    linarith only [h0,h1,h2]
  refine ⟨⟨?_,?_⟩,no⟩
  · intro hf
    obtain ⟨p,w,hp,hw,h1,_⟩ := deterministic_witness n m f hf k
    refine ⟨p,w,hp,hw,?_⟩
    have h0 := (abs_le.mp (herr p w hp hw)).1
    rw [disc,h1,mul_one] at h0
    linarith only [h0,hv]
  · rintro ⟨p,w,hp,hw,hv1⟩
    by_contra hf
    exact hgap.not_ge (hv1.trans (no hf p w hp hw))

/-! Certificate for the common-tree reduction.
A cut charge is paid once in the dual bound. A tree pays for the
additional exits as well. All costs and excesses here are integral. -/

def SameCap (K a b : ℕ) := min K a = min K b

lemma SameCap.refl (K a : ℕ) : SameCap K a a := rfl

lemma SameCap.add {K a b c d : ℕ} (ha : SameCap K a b) (hc : SameCap K c d) :
    SameCap K (a+c) (b+d) := by
  unfold SameCap at *
  omega

lemma SameCap.times {K a b : ℕ} (ha : SameCap K a b) (n : ℕ) :
    SameCap K (n*a) (n*b) := by
  induction n with
  | zero => simp [SameCap]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact ih.add ha

lemma sameCap_sum {I : Type} (s : Finset I) {K : ℕ} (a b : I → ℕ)
    (h : ∀ i ∈ s, SameCap K (a i) (b i)) :
    SameCap K (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SameCap]
  | @insert i s hn ih =>
    rw [sum_insert hn,sum_insert hn]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

section Costs
variable {E U : Type} [Fintype U]

def crossed (T : Finset E) (ℓ : E → U → ℕ) (u : U) := ∑ f ∈ T, ℓ f u
def allCrossed (T : Finset E) (ℓ : E → U → ℕ) := ∀ u, 1 ≤ crossed T ℓ u
def dual (z : U → ℕ) := ∑ u, z u
def toll (ℓ : E → U → ℕ) (s : E → ℕ) (z : U → ℕ) (f : E) :=
  s f + ∑ u, ℓ f u * z u

def fee (T : Finset E) (ℓ : E → U → ℕ) (s : E → ℕ) (z : U → ℕ) :=
  ∑ f ∈ T, toll ℓ s z f

def treeExcess (T : Finset E) (ℓ : E → U → ℕ) (s : E → ℕ) (z : U → ℕ) :=
  (∑ f ∈ T, s f) + ∑ u, (crossed T ℓ u - 1)*z u

def contract (T : Finset E) (ℓ : E → U → ℕ) (s : E → ℕ) (z : U → ℕ) :=
  (∀ f ∈ T, s f = 0) ∧ ∀ u, z u = 0 ∨ crossed T ℓ u = 1

def cost_decomposition_stmt : Prop :=
  ∀ (E U : Type) [Fintype U] (T : Finset E) (ℓ : E → U → ℕ) s z,
    allCrossed T ℓ → fee T ℓ s z = dual z + treeExcess T ℓ s z

theorem cost_decomposition : cost_decomposition_stmt := by
  intro E U inst T ℓ s z ht
  unfold fee toll dual treeExcess
  rw [sum_add_distrib,add_left_comm (∑ u, z u),Finset.sum_comm (s := T)]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [← Finset.sum_mul]
  change crossed T ℓ u * z u = _
  conv => lhs; lhs; rw [← Nat.sub_add_cancel (ht u)]
  rw [add_mul,one_mul,add_comm]

lemma contract_zero {T : Finset E} {ℓ : E → U → ℕ} {s z} (h : contract T ℓ s z) :
    treeExcess T ℓ s z = 0 := by
  unfold treeExcess
  rw [Finset.sum_eq_zero h.1,zero_add]
  refine sum_eq_zero ?_
  intro u _
  rcases h.2 u with he|he <;> simp [he]

def cap_cost_stmt : Prop :=
  ∀ (E U : Type) [Fintype U] (T : Finset E) (ℓ : E → U → ℕ)
    (s t : E → ℕ) (z w : U → ℕ) (K : ℕ),
    (∀ f, SameCap K (s f) (t f)) → (∀ u, SameCap K (z u) (w u)) →
    SameCap K (treeExcess T ℓ s z) (treeExcess T ℓ t w)

theorem cap_cost : cap_cost_stmt := by
  intro E U inst T ℓ s t z w K hs hz
  exact (sameCap_sum T s t fun f _ => hs f).add
    (sameCap_sum univ _ _ fun u _ => (hz u).times (crossed T ℓ u-1))

def price_transfer_stmt : Prop :=
  ∀ (E U : Type) [Fintype U] (R T : Finset E) (ℓ : E → U → ℕ)
    (s t : E → ℕ) (z w : U → ℕ) (K : ℕ),
    0 < K → allCrossed R ℓ → allCrossed T ℓ → contract R ℓ s z →
    (∀ f, SameCap K (s f) (t f)) → (∀ u, SameCap K (z u) (w u)) →
    fee R ℓ s z ≤ fee T ℓ s z ∧ fee R ℓ t w ≤ fee T ℓ t w ∧
      SameCap K (fee T ℓ s z - fee R ℓ s z) (fee T ℓ t w - fee R ℓ t w)

theorem price_transfer : price_transfer_stmt := by
  intro E U inst R T ℓ s t z w K hk hr ht h0 hs hz
  have he := contract_zero h0
  have hc := cap_cost E U R ℓ s t z w K hs hz
  have h1 : treeExcess R ℓ t w = 0 := by unfold SameCap at hc;omega
  rw [cost_decomposition E U R ℓ s z hr,cost_decomposition E U T ℓ s z ht,
    cost_decomposition E U R ℓ t w hr,cost_decomposition E U T ℓ t w ht,he,h1,add_zero,add_zero]
  refine ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,?_⟩
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact cap_cost E U T ℓ s t z w K hs hz

end Costs

/-! A single cap controls the total change on either side of the
tree ratio. The exponents are measured relative to a minimum tree. -/

lemma tail_anti {a b : ℕ} (hab : a ≤ b) : (1/2:ℝ)^b ≤ (1/2:ℝ)^a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

lemma tail_change {K a b : ℕ} {w : ℝ} (hc : SameCap K a b) (hw : UnitRate w) :
    |w*(1/2:ℝ)^a - w*(1/2:ℝ)^b| ≤ (1/2:ℝ)^K := by
  by_cases he : a = b
  · rw [he,sub_self,abs_zero]; positivity
  unfold SameCap at hc
  have h1 := (mul_le_of_le_one_left (by positivity : 0 ≤ (1/2:ℝ)^a) hw.2).trans
    (tail_anti (by omega : K ≤ a))
  have h2 := (mul_le_of_le_one_left (by positivity : 0 ≤ (1/2:ℝ)^b) hw.2).trans
    (tail_anti (by omega : K ≤ b))
  exact abs_le.mpr ⟨by linarith only [h2,mul_nonneg hw.1 (by positivity : 0 ≤ (1/2:ℝ)^a)],
    (sub_le_self _ (mul_nonneg hw.1 (by positivity))).trans h1⟩

def scaled {I : Type} (S : Finset I) (w : I → ℝ) (a : I → ℕ) :=
  ∑ i ∈ S, w i * (1/2:ℝ)^(a i)

def change_bound_stmt : Prop :=
  ∀ (I : Type) (S : Finset I) w a b K,
    (∀ i ∈ S, UnitRate (w i)) → (∀ i ∈ S, SameCap K (a i) (b i)) →
    |scaled S w a - scaled S w b| ≤ S.card * (1/2:ℝ)^K

theorem change_bound : change_bound_stmt := by
  intro I S w a b K hw hc
  unfold scaled
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := sum_le_sum (s := S) fun i hi => tail_change (hc i hi) (hw i hi)
  simpa only [sum_const,nsmul_eq_mul] using hh

def change_relative_stmt : Prop :=
  ∀ (I : Type) (S : Finset I) w a b K δ,
    (∀ i ∈ S, UnitRate (w i)) → (∀ i ∈ S, SameCap K (a i) (b i)) →
    S.card * (1/2:ℝ)^K ≤ δ * scaled S w a →
    (1-δ) * scaled S w a ≤ scaled S w b ∧ scaled S w b ≤ (1+δ) * scaled S w a

theorem change_relative : change_relative_stmt := by
  intro I S w a b K δ hw hc hb
  obtain ⟨h0,h1⟩ := abs_le.mp ((change_bound I S w a b K hw hc).trans hb)
  constructor <;> linarith only [h0,h1]

def stable_ratio_stmt : Prop :=
  ∀ N D N' D' δ : ℝ, 0 ≤ N → 0 < D → 0 < D' → UnitRate δ →
    (1-δ)*N ≤ N' → D' ≤ (1+δ)*D →
    (1-δ)/(1+δ)*(N/D) ≤ N'/D'

theorem stable_ratio : stable_ratio_stmt := by
  intro N D N' D' δ hn hd hd' hδ h1 h2
  have hp : 0 < 1+δ := add_pos_of_pos_of_nonneg zero_lt_one hδ.1
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hp hd) hd']
  exact mul_le_mul h1 h2 hd'.le ((mul_nonneg hδ.miss.1 hn).trans h1)

/-! Integer size after choosing generators. The height coordinate
is one. Subtract integral multiples only on height-zero rays. -/
section Rays
variable {I J : Type} [Fintype J]

def mix (g : J → I → ℕ) (t : J → ℝ) (i : I) := ∑ j, t j * g j i

def peel (g : J → I → ℕ) (t : J → ℝ) (h : I) (j : J) :=
  if g j h = 0 then ⌊t j⌋₊ else 0

def residue (g : J → I → ℕ) (t : J → ℝ) (h : I) (j : J) :=
  t j - peel g t h j

lemma ray_small {g : J → I → ℕ} {t : J → ℝ} {h : I}
    (ht : ∀ j, 0 ≤ t j) (hh : mix g t h = 1) (j : J) :
    UnitRate (residue g t h j) := by
  unfold residue peel
  split
  · exact ⟨sub_nonneg.mpr (Nat.floor_le (ht j)),by linarith [Nat.lt_floor_add_one (t j)]⟩
  · rename_i hn
    rw [Nat.cast_zero,sub_zero]
    have he : t j * g j h ≤ mix g t h :=
      single_le_sum (f := fun k => t k * (g k h:ℝ))
        (fun k _ => mul_nonneg (ht k) (by positivity)) (mem_univ j)
    rw [hh] at he
    have hp : 1 ≤ (g j h:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact ⟨ht j,(le_mul_of_one_le_right (ht j) hp).trans he⟩

lemma residue_eq (g : J → I → ℕ) (t : J → ℝ) (h i : I) :
    mix g (residue g t h) i =
      mix g t i - ((∑ j, peel g t h j * g j i : ℕ) : ℝ) := by
  simp only [mix,residue,sub_mul,sum_sub_distrib,Nat.cast_sum,Nat.cast_mul]

lemma ray_integral {g : J → I → ℕ} {t : J → ℝ} {h : I} {x : I → ℕ}
    (ht : ∀ j, 0 ≤ t j) (hh : mix g t h = 1) (hx : ∀ i, mix g t i = (x i:ℝ)) (i : I) :
    mix g (residue g t h) i = ((x i - ∑ j, peel g t h j * g j i : ℕ) : ℝ) := by
  have hp : 0 ≤ mix g (residue g t h) i :=
    sum_nonneg (fun j _ => mul_nonneg (ray_small ht hh j).1 (by positivity))
  rw [residue_eq,hx] at hp ⊢
  rw [Nat.cast_sub (by exact_mod_cast sub_nonneg.mp hp)]

lemma ray_height {g : J → I → ℕ} {t : J → ℝ} {h : I} (hh : mix g t h = 1) :
    mix g (residue g t h) h = 1 := by
  have he : ∑ j, peel g t h j * g j h = 0 := by
    refine sum_eq_zero ?_
    intro j _
    by_cases hz : g j h = 0 <;> simp [peel,hz]
  rw [residue_eq,he,hh,Nat.cast_zero,sub_zero]

def small_point_stmt : Prop :=
  ∀ (I J : Type) [Fintype J] (g : J → I → ℕ) (t : J → ℝ) (h : I) (x : I → ℕ) (B : ℕ),
    (∀ j, 0 ≤ t j) → x h = 1 → (∀ i, mix g t i = (x i:ℝ)) →
    (∀ j i, g j i ≤ B) →
    ∃ (y : I → ℕ) (u : J → ℝ), y h = 1 ∧ (∀ j, UnitRate (u j)) ∧
      (∀ i, mix g u i = (y i:ℝ)) ∧ ∀ i, y i ≤ Fintype.card J * B

theorem small_point : small_point_stmt := by
  intro I J inst g t h x B ht hh hx hg
  have h' : mix g t h = 1 := by rw [hx,hh,Nat.cast_one]
  let y : I → ℕ := fun i => x i - ∑ j, peel g t h j * g j i
  let u := residue g t h
  have he : ∀ i, mix g u i = (y i:ℝ) := ray_integral ht h' hx
  have hu : ∀ j, UnitRate (u j) := ray_small ht h'
  refine ⟨y,u,?_,hu,he,?_⟩
  · have h1 : (y h:ℝ) = 1 := (he h).symm.trans (ray_height h')
    exact_mod_cast h1
  intro i
  have hb : mix g u i ≤ ∑ _ : J, (B:ℝ) := by
    apply sum_le_sum
    intro j _
    exact (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ g j i)
      (hu j).2).trans (by exact_mod_cast hg j i)
  rw [he,sum_const,card_univ,nsmul_eq_mul] at hb
  exact_mod_cast hb

end Rays

/-! One subtraction-free elimination step. A is the block on
the retained vertices, x enters the deleted vertex, and y leaves
it. The new self-loop can be included on both sides of balance. -/
section Elimination
variable {I : Type} [Fintype I]

def flows (A : I → I → ℝ) (w : I → ℝ) :=
  ∀ j, w j * (∑ i, A j i) = ∑ i, w i * A i j

def extended (A : I → I → ℝ) (x y w : I → ℝ) (v : ℝ) :=
  v * (∑ i, y i) = rewardAt w x ∧
  ∀ j, w j * ((∑ i, A j i)+x j) = (∑ i, w i * A i j) + v*y j

def shortcut (A : I → I → ℝ) (x y : I → ℝ) :=
  fun j k => A j k + x j*y k/(∑ i, y i)

lemma shortcut_out (A : I → I → ℝ) (x y : I → ℝ) (hy : 0 < ∑ i, y i) (j) :
    ∑ i, shortcut A x y j i = (∑ i, A j i) + x j := by
  unfold shortcut
  rw [sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,mul_div_cancel_right₀ _ hy.ne']

lemma shortcut_in (A : I → I → ℝ) (x y w : I → ℝ) (j) :
    ∑ i, w i * shortcut A x y i j =
      (∑ i, w i * A i j) + (rewardAt w x/(∑ i, y i))*y j := by
  simp only [shortcut,mul_add,sum_add_distrib]
  rw [rewardAt,Finset.sum_div,Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

def elimination_equivalence_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (A : I → I → ℝ) x y w v, 0 < ∑ i, y i →
    (extended A x y w v ↔ flows (shortcut A x y) w ∧ v = rewardAt w x / ∑ i, y i)

theorem elimination_equivalence : elimination_equivalence_stmt := by
  intro I inst A x y w v hy
  unfold flows
  simp only [shortcut_out A x y hy,shortcut_in]
  constructor
  · rintro ⟨he,hs⟩
    have h1 := (eq_div_iff hy.ne').mpr he
    rw [← h1]
    exact ⟨hs,rfl⟩
  · rintro ⟨hs,rfl⟩
    exact ⟨div_mul_cancel₀ _ hy.ne',hs⟩

def delete_loops_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → I → ℝ) w,
    flows A w ↔ flows (fun i j => if i = j then 0 else A i j) w

theorem delete_loops : delete_loops_stmt := by
  intro I inst dec A w
  unfold flows
  apply forall_congr'
  intro j
  rw [← Finset.add_sum_erase _ (A j) (mem_univ j),
    ← Finset.add_sum_erase _ (fun i => w i * A i j) (mem_univ j),mul_add]
  have he : (∑ i, if j = i then (0:ℝ) else A j i) = ∑ i ∈ univ.erase j, A j i := by
    rw [← Finset.add_sum_erase _ _ (mem_univ j),if_pos rfl,zero_add]
    exact sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi).symm
  have hf : (∑ i, w i * (if i = j then (0:ℝ) else A i j)) =
      ∑ i ∈ univ.erase j, w i * A i j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ j),if_pos rfl,mul_zero,zero_add]
    exact sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
  rw [he,hf,add_right_inj]

def reset_persists_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (A : I → I → ℝ) x y b c, (∀ i, 0 ≤ x i) →
    (∀ i, 0 ≤ y i) → 0 < c → c ≤ y b → (∀ i, i ≠ b → c ≤ A i b) →
    0 < ∑ i, y i ∧ ∀ i, i ≠ b → c ≤ shortcut A x y i b

theorem reset_persists : reset_persists_stmt := by
  intro I inst A x y b c hx hy hc h1 h2
  have hs : 0 < ∑ i, y i :=
    (hc.trans_le h1).trans_le (single_le_sum (fun j _ => hy j) (mem_univ b))
  exact ⟨hs,fun i hi => (h2 i hi).trans (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (hx i) (hy b)) hs.le))⟩

end Elimination

/-! Losses from mantissa rounding, truncation and normalization. -/

lemma UnitRate.pow {x : ℝ} (hx : UnitRate x) (n : ℕ) : UnitRate (x^n) :=
  ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩

lemma product_loss {x y : ℝ} (hx : UnitRate x) (hy : UnitRate y) :
    1-x*y ≤ (1-x)+(1-y) := by
  nlinarith only [mul_nonneg hx.miss.1 hy.miss.1]

lemma miss_ratio {x y : ℝ} (hx : UnitRate x) (hy : 0 ≤ y) :
    UnitRate ((1-x)/(1+y)) ∧ 1-(1-x)/(1+y) ≤ x+y := by
  have hp : 0 < 1+y := add_pos_of_pos_of_nonneg zero_lt_one hy
  refine ⟨⟨div_nonneg hx.miss.1 hp.le,(div_le_one hp).mpr (by linarith [hx.1])⟩,?_⟩
  rw [sub_le_comm,le_div_iff₀ hp]
  nlinarith only [mul_nonneg hx.1 hy,sq_nonneg y]

def retention_stmt : Prop :=
  ∀ (n : ℕ) (ε δ : ℝ), 0 < n → UnitRate ε → 0 ≤ δ → 100*n*δ ≤ ε →
    1-ε/2 ≤ (1-ε/8)*(1/(1+δ))^n*((1-δ)/(1+δ))*((1-δ)/(1+2*δ))^n

theorem retention : retention_stmt := by
  intro n ε δ hn he hd h
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : 0 ≤ (n:ℝ) := by positivity
  have h3 : δ ≤ n*δ := le_mul_of_one_le_left hd h1
  have h4 : UnitRate δ := ⟨hd,by linarith [he.2]⟩
  have h5 : UnitRate (1-ε/8) := (show UnitRate (ε/8) from
    ⟨div_nonneg he.1 (by norm_num),by linarith [he.2]⟩).miss
  have h6 := miss_ratio unit_zero hd
  rw [sub_zero,zero_add] at h6
  obtain ⟨ha,ha'⟩ := h6
  obtain ⟨hb,hb'⟩ := miss_ratio h4 hd
  obtain ⟨hc,hc'⟩ := miss_ratio h4 (by positivity : 0 ≤ 2*δ)
  have l1 := product_loss h5 (ha.pow n)
  have l2 := product_loss (h5.mul (ha.pow n)) hb
  have l3 := product_loss ((h5.mul (ha.pow n)).mul hb) (hc.pow n)
  linarith only [l1,l2,l3,bernoulli_miss _ ha n,bernoulli_miss _ hc n,hb',
    mul_le_mul_of_nonneg_left ha' h2,mul_le_mul_of_nonneg_left hc' h2,h,h3,he.1]

/-! A uniformly valid grid for an ordinary policy row. -/
section Grid
variable {I : Type} [Fintype I]

def up (K : ℕ) (p : I → ℝ) (i : I) := ⌈K*p i⌉₊
def total (K : ℕ) (p : I → ℝ) := ∑ i, up K p i
def rounded (K : ℕ) (p : I → ℝ) := fun i => (up K p i:ℝ) / total K p

lemma up_bound (K : ℕ) {p : I → ℝ} (hp : Law p) (i : I) :
    K*p i ≤ (up K p i:ℝ) ∧ (up K p i:ℝ) ≤ K*p i+1 :=
  ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (mul_nonneg (by positivity) (hp.1 i))).le⟩

def grid_size_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (K : ℕ) (p : I → ℝ), Law p →
    K ≤ total K p ∧ total K p ≤ K+Fintype.card I

theorem grid_size : grid_size_stmt := by
  intro I inst K p hp
  have h1 := sum_le_sum (s := univ) fun i _ => (up_bound K hp i).1
  have h2 := sum_le_sum (s := univ) fun i _ => (up_bound K hp i).2
  rw [← Finset.mul_sum,hp.2,mul_one,← Nat.cast_sum] at h1
  rw [sum_add_distrib,← Finset.mul_sum,hp.2,mul_one,← Nat.cast_sum,
    sum_const,card_univ,nsmul_eq_mul,mul_one] at h2
  unfold total
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

def grid_policy_stmt : Prop :=
  ∀ (I : Type) [Fintype I] K (p : I → ℝ), 0 < K → Law p →
    Law (rounded K p) ∧ ∀ i, p i * (K/(K+(Fintype.card I:ℝ))) ≤ rounded K p i

theorem grid_policy : grid_policy_stmt := by
  intro I inst K p hk hp
  obtain ⟨hl,hu⟩ := grid_size I K p hp
  have h0 : 0 < (total K p:ℝ) := by exact_mod_cast hk.trans_le hl
  unfold rounded
  refine ⟨⟨fun i => by positivity,?_⟩,?_⟩
  · rw [← Finset.sum_div,← Nat.cast_sum]
    exact div_self h0.ne'
  intro i
  rw [← mul_div_assoc,mul_comm (p i)]
  exact div_le_div₀ (by positivity) (up_bound K hp i).1 h0 (by exact_mod_cast hu)

def row_error_stmt : Prop :=
  ∀ (I : Type) [Fintype I] K (p : I → ℝ), 0 < K → Law p →
    ∑ i, |rounded K p i - p i| ≤ 2*(Fintype.card I:ℝ)/K

theorem row_error : row_error_stmt := by
  intro I inst K p hk hp
  obtain ⟨hq,hl⟩ := grid_policy I K p hk hp
  let d := (Fintype.card I:ℝ)
  let a := (K:ℝ)/(K+d)
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hd : 0 ≤ d := by unfold d;positivity
  have hu : a ≤ 1 := (div_le_one (by positivity : 0 < (K:ℝ)+d)).mpr
    (le_add_of_nonneg_right hd)
  have h1 (i : I) : |rounded K p i - p i| ≤
      (rounded K p i - p i*a) + (p i - p i*a) := by
    have hx : p i*a ≤ rounded K p i := hl i
    have hy : p i*a ≤ p i := mul_le_of_le_one_right (hp.1 i) hu
    exact abs_le.mpr ⟨by linarith only [hx],by linarith only [hy]⟩
  refine (sum_le_sum (s := univ) fun i _ => h1 i).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← Finset.sum_mul,hp.2,hq.2]
  have he : 1-a = d/(K+d) := by
    unfold a
    field_simp
    ring
  rw [one_mul,he,← add_div,← two_mul]
  exact div_le_div_of_nonneg_left (by positivity) hk' (le_add_of_nonneg_right hd)

end Grid

end

end Reactive

-- Public statement comparisons and dependency reports.
example : Reactive.regroup_stmt := Reactive.regroup
#print axioms Reactive.regroup
example : Reactive.conflict_stmt := Reactive.conflict
#print axioms Reactive.conflict
example : Reactive.perfect_run_stmt := Reactive.perfect_run
#print axioms Reactive.perfect_run
example : Reactive.observation_bound_stmt := Reactive.observation_bound
#print axioms Reactive.observation_bound
example : Reactive.actual_clash_stmt := Reactive.actual_clash
#print axioms Reactive.actual_clash
example : Reactive.private_tree_stmt := Reactive.private_tree
#print axioms Reactive.private_tree
example : Reactive.amplification_stmt := Reactive.amplification
#print axioms Reactive.amplification
example : Reactive.deterministic_witness_stmt := Reactive.deterministic_witness
#print axioms Reactive.deterministic_witness
example : Reactive.discounted_gap_stmt := Reactive.discounted_gap
#print axioms Reactive.discounted_gap
example : Reactive.pairing_stmt := Reactive.pairing
#print axioms Reactive.pairing
example : Reactive.reset_stationary_stmt := Reactive.reset_stationary
#print axioms Reactive.reset_stationary
example : Reactive.reset_discounted_stmt := Reactive.reset_discounted
#print axioms Reactive.reset_discounted
example : Reactive.exits_stmt := Reactive.exits
#print axioms Reactive.exits
example : Reactive.renewal_stmt := Reactive.renewal
#print axioms Reactive.renewal
example : Reactive.gain_interior_stmt := Reactive.gain_interior
#print axioms Reactive.gain_interior
example : Reactive.odds_test_stmt := Reactive.odds_test
#print axioms Reactive.odds_test
example : Reactive.complete_square_stmt := Reactive.complete_square
#print axioms Reactive.complete_square
example : Reactive.tail_bound_stmt := Reactive.tail_bound
#print axioms Reactive.tail_bound
example : Reactive.tail_equality_stmt := Reactive.tail_equality
#print axioms Reactive.tail_equality
example : Reactive.exact_threshold_stmt := Reactive.exact_threshold
#print axioms Reactive.exact_threshold
example : Reactive.endpoint_attained_stmt := Reactive.endpoint_attained
#print axioms Reactive.endpoint_attained
example : Reactive.threshold_recursion_stmt := Reactive.threshold_recursion
#print axioms Reactive.threshold_recursion
example : Reactive.forced_size_stmt := Reactive.forced_size
#print axioms Reactive.forced_size
example : Reactive.denominator_floor_stmt := Reactive.denominator_floor
#print axioms Reactive.denominator_floor
example : Reactive.dyadic_floor_stmt := Reactive.dyadic_floor
#print axioms Reactive.dyadic_floor
example : Reactive.double_argument_stmt := Reactive.double_argument
#print axioms Reactive.double_argument
example : Reactive.quadratic_iteration_stmt := Reactive.quadratic_iteration
#print axioms Reactive.quadratic_iteration
example : Reactive.no_maximum_stmt := Reactive.no_maximum
#print axioms Reactive.no_maximum
example : Reactive.fraction_step_stmt := Reactive.fraction_step
#print axioms Reactive.fraction_step
example : Reactive.geometric_time_stmt := Reactive.geometric_time
#print axioms Reactive.geometric_time
example : Reactive.uniform_error_stmt := Reactive.uniform_error
#print axioms Reactive.uniform_error
example : Reactive.restart_average_stmt := Reactive.restart_average
#print axioms Reactive.restart_average
example : Reactive.limiting_threshold_stmt := Reactive.limiting_threshold
#print axioms Reactive.limiting_threshold
example : Reactive.discounted_limit_stmt := Reactive.discounted_limit
#print axioms Reactive.discounted_limit
example : Reactive.mixing_horizon_stmt := Reactive.mixing_horizon
#print axioms Reactive.mixing_horizon
example : Reactive.minorization_stmt := Reactive.minorization
#print axioms Reactive.minorization
example : Reactive.stationary_error_stmt := Reactive.stationary_error
#print axioms Reactive.stationary_error
example : Reactive.discounted_error_stmt := Reactive.discounted_error
#print axioms Reactive.discounted_error
example : Reactive.mixing_gap_stmt := Reactive.mixing_gap
#print axioms Reactive.mixing_gap
example : Reactive.cost_decomposition_stmt := Reactive.cost_decomposition
#print axioms Reactive.cost_decomposition
example : Reactive.cap_cost_stmt := Reactive.cap_cost
#print axioms Reactive.cap_cost
example : Reactive.price_transfer_stmt := Reactive.price_transfer
#print axioms Reactive.price_transfer
example : Reactive.change_bound_stmt := Reactive.change_bound
#print axioms Reactive.change_bound
example : Reactive.change_relative_stmt := Reactive.change_relative
#print axioms Reactive.change_relative
example : Reactive.stable_ratio_stmt := Reactive.stable_ratio
#print axioms Reactive.stable_ratio
example : Reactive.small_point_stmt := Reactive.small_point
#print axioms Reactive.small_point
example : Reactive.elimination_equivalence_stmt := Reactive.elimination_equivalence
#print axioms Reactive.elimination_equivalence
example : Reactive.delete_loops_stmt := Reactive.delete_loops
#print axioms Reactive.delete_loops
example : Reactive.reset_persists_stmt := Reactive.reset_persists
#print axioms Reactive.reset_persists
example : Reactive.retention_stmt := Reactive.retention
#print axioms Reactive.retention
example : Reactive.grid_size_stmt := Reactive.grid_size
#print axioms Reactive.grid_size
example : Reactive.grid_policy_stmt := Reactive.grid_policy
#print axioms Reactive.grid_policy
example : Reactive.row_error_stmt := Reactive.row_error
#print axioms Reactive.row_error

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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Order.Basic

/-! What one more inference step buys. Finite hidden experiments, selected
answers and reward filtering. The minimax comparisons are stated for
every feasible risk, so a minimum need not be presumed. -/
open Finset
open scoped Classical
open Filter Topology

namespace Allocation
noncomputable section

structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  pos : ∀ a, 0 ≤ p a
  mass : (∑ a, p a) = 1

def avg {A : Type} [Fintype A] (p : Law A) (x : A → ℝ) := ∑ i, p.p i*x i
def bit (b : Prop) : ℝ := if b then 1 else 0
def prob {A : Type} [Fintype A] (p : Law A) (v : A → Prop) := avg p (fun i => bit (v i))
def mass {A : Type} [Fintype A] (p : Law A) (S : Finset A) := prob p (fun i => i ∈ S)

section Averages
variable {A : Type} [Fintype A] (p : Law A)

lemma avg_const (c : ℝ) : avg p (fun _ => c) = c := by rw [avg,← sum_mul,p.mass,one_mul]

lemma avg_le {x y : A → ℝ} (h : ∀ i, x i ≤ y i) : avg p x ≤ avg p y :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i))

lemma avg_add (x y : A → ℝ) :
    avg p (fun i => x i+y i) = avg p x+avg p y := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_sub (x y : A → ℝ) :
    avg p (fun i => x i-y i) = avg p x-avg p y := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_scale (c : ℝ) (x : A → ℝ) :
    avg p (fun i => c*x i) = c*avg p x := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma avg_affine (a b : ℝ) (x : A → ℝ) :
    avg p (fun i => a*x i+b) = a*avg p x+b := by
  rw [avg_add,avg_scale,avg_const]

lemma avg_congr {x y : A → ℝ} (h : ∀ i, x i = y i) : avg p x = avg p y :=
  congrArg (avg p) (funext h)

lemma event_bounds (v : A → Prop) : 0 ≤ prob p v ∧ prob p v ≤ 1 := by
  have b (i : A) : 0 ≤ bit (v i) ∧ bit (v i) ≤ 1 := by
    unfold bit
    split <;> norm_num
  constructor
  · exact (avg_const p 0).symm.le.trans (avg_le p fun i => (b i).1)
  exact (avg_le p fun i => (b i).2).trans (avg_const p 1).le

lemma event_compare {v w : A → Prop} (f : ∀ i, v i → w i) : prob p v ≤ prob p w := by
  refine avg_le p ?_
  intro i
  unfold bit
  by_cases h : v i
  · rw [if_pos h,if_pos (f i h)]
  rw [if_neg h]
  split <;> norm_num

lemma event_false : prob p (fun _ => False) = 0 := by simp [prob,bit,avg]

lemma event_true : prob p (fun _ => True) = 1 := by simp [prob,bit,avg,p.mass]

lemma prob_compl (v : A → Prop) : prob p (fun i => ¬v i) = 1-prob p v := by
  have h (i : A) : bit (¬v i) = 1-bit (v i) := by by_cases e : v i <;> simp [bit,e]
  unfold prob
  simp_rw [h]
  rw [avg_sub,avg_const]

end Averages

/- A finite layer calculation. The comparison set can depend on the
realized random tape, and its members can be dependent. -/
def hit {A I : Type} [Fintype I] (p : Law I) (R : I → Finset A) (S : Finset A) :=
  prob p (fun i => ∃ a ∈ R i, a ∈ S)

def chooses {A I : Type} (R : I → Finset A) (r : A → ℝ) (b : I → A) : Prop :=
  ∀ i, b i ∈ R i ∧ ∀ x ∈ R i, r x ≤ r (b i)

def exceeds {A : Type} [Fintype A] (r : A → ℝ) := univ.filter (fun a => 0 < r a)
def shave {A : Type} (r : A → ℝ) (t : ℝ) (a : A) := max 0 (r a-t)
def visit {A : Type} (S : Finset A) (a : A) := bit (a ∈ S)

def layer_split_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (r : A → ℝ) (U : ℝ),
    (∀ x, 0 ≤ r x ∧ r x ≤ U) → (exceeds r).Nonempty →
    ∃ t : ℝ, 0 < t ∧ t ≤ U ∧ (exceeds (shave r t)).card < (exceeds r).card ∧
      ∀ a, (0 ≤ shave r t a ∧ shave r t a ≤ U-t) ∧
        r a = shave r t a+t*visit (exceeds r) a

theorem layer_split : layer_split_stmt := by
  intro A _ r U h e
  obtain ⟨x,hx,m⟩ := exists_min_image (exceeds r) r e
  have p : 0 < r x := (mem_filter.mp hx).2
  have u := (h x).2
  refine ⟨r x,p,u,?_,?_⟩
  · apply card_lt_card
    constructor
    · intro y hy
      have q : 0 < max 0 (r y-r x) := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ y,by rcases lt_max_iff.mp q with a|a <;> linarith⟩
    intro f
    have b : 0 < max 0 (r x-r x) := (mem_filter.mp (f hx)).2
    simp at b
  intro a
  refine ⟨⟨le_max_left _ _,max_le (sub_nonneg.mpr u) (sub_le_sub (h a).2 le_rfl)⟩,?_⟩
  by_cases v : a ∈ exceeds r
  · rw [visit,bit,if_pos v,shave,max_eq_right (sub_nonneg.mpr (m a v))]
    ring
  have l : r a = 0 := ((not_lt.mp (fun g => v (mem_filter.mpr ⟨mem_univ _,g⟩)))).antisymm (h a).1
  rw [visit,bit,if_neg v,shave,l,max_eq_left (by linarith)]
  ring

def maximum_hit_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (p : Law I) (R : I → Finset A) (r : A → ℝ)
    (b : I → A), chooses R r b →
    hit p R (exceeds r) = avg p (fun i => visit (exceeds r) (b i)) ∧
    ∀ t : ℝ, chooses R (shave r t) b

theorem maximum_hit : maximum_hit_stmt := by
  intro A I _ _ p R r b h
  constructor
  · apply avg_congr
    intro i
    change bit (∃ a ∈ R i, a ∈ exceeds r) = bit (b i ∈ exceeds r)
    apply congrArg bit
    apply propext
    constructor
    · rintro ⟨a,e,s⟩
      have k : 0 < r a := (mem_filter.mp s).2
      exact mem_filter.mpr ⟨mem_univ _,k.trans_le ((h i).2 a e)⟩
    exact fun u => ⟨b i,(h i).1,u⟩
  intro t i
  exact ⟨(h i).1,fun a ha => max_le_max le_rfl (sub_le_sub ((h i).2 a ha) le_rfl)⟩

def positive_layers_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (p : Law I) (π : Law A)
    (R : I → Finset A) (d : ℝ), 0 ≤ d →
    (∀ S : Finset A, mass π S - hit p R S ≤ d) →
    ∀ (N : ℕ) (r : A → ℝ) (U : ℝ) (b : I → A),
    (exceeds r).card ≤ N → 0 ≤ U → (∀ x, 0 ≤ r x ∧ r x ≤ U) → chooses R r b →
    avg π r - avg p (fun i => r (b i)) ≤ U*d

theorem positive_layers : positive_layers_stmt := by
  intro A I _ _ p π R d hd bound N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro r U b size hu h ch
    by_cases v : (exceeds r).Nonempty
    · obtain ⟨t,ht,up,lt,split⟩ := layer_split A r U h v
      obtain ⟨a,e⟩ := maximum_hit A I p R r b ch
      have prev := ih _ (lt.trans_le size) (shave r t) (U-t) b le_rfl
        (sub_nonneg.mpr up) (fun x => (split x).1) (e t)
      have cover := bound (exceeds r)
      rw [a] at cover
      have s : avg π r = avg π (shave r t) + t*mass π (exceeds r) := by
        have u := avg_congr π (x := r) (fun j => (split j).2)
        rw [avg_add,avg_scale] at u
        exact u
      have z : avg p (fun i => r (b i)) = avg p (fun i => shave r t (b i))+
          t*avg p (fun i => visit (exceeds r) (b i)) := by
        have u := avg_congr p (x := fun i => r (b i)) (fun j => (split (b j)).2)
        rw [avg_add,avg_scale] at u
        exact u
      rw [s,z]
      linarith only [prev,mul_le_mul_of_nonneg_left cover ht.le]
    have z : r = fun _ => 0 := by
      funext x
      exact (not_lt.mp (fun k => v ⟨x,mem_filter.mpr ⟨mem_univ _,k⟩⟩)).antisymm (h x).1
    rw [z,avg_const,avg_const,sub_self]
    exact mul_nonneg hu hd

def utility_bound_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (p : Law I) (π : Law A)
    (R : I → Finset A) (c : ℝ), 0 ≤ c →
    (∀ S : Finset A, 2*(mass π S-hit p R S) ≤ c) →
    ∀ (r : A → ℝ) (b : I → A), (∀ x, r x ∈ Set.Icc (-1:ℝ) 1) → chooses R r b →
    avg π r - avg p (fun i => r (b i)) ≤ c

theorem utility_bound : utility_bound_stmt := by
  intro A I _ _ p π R c hc bound r b h ch
  let u a := r a+1
  have a : chooses R u b :=
    fun i => ⟨(ch i).1,fun y v => add_le_add ((ch i).2 y v) le_rfl⟩
  have e := positive_layers A I p π R (c/2) (by positivity)
    (fun S => by linarith [bound S]) (exceeds u).card u 2 b le_rfl (by norm_num) (by
      intro x
      unfold u
      constructor <;> linarith [(h x).1,(h x).2]) a
  unfold u at e
  rw [avg_add,avg_add,avg_const,avg_const] at e
  linarith only [e]

/- A hidden index can encode a model and a comparator. A random tape
contains all noise and controller randomization. The controller sees
only its coin and the transcript. Distinct indices share the same rule.
Queries may themselves specify batches or synthetic histories. -/
structure Arena where
  Action : Type
  Tape : Type
  Coin : Type
  Prompt : Type
  Model : Type
  actions : Fintype Action
  tapes : Fintype Tape
  defaultAction : Action
  coin : Tape → Coin
  weight : Model → @Law Tape tapes
  compare : Model → @Law Action actions
  legal : List (Prompt × Action) → Prompt → Prop
  draw : Model → Tape → List (Prompt × Action) → Prompt → Action

attribute [instance] Arena.actions Arena.tapes
abbrev History (D : Arena) := List (D.Prompt × D.Action)
abbrev Pay (D : Arena) := D.Action → ℝ

def seen {D : Arena} (h : History D) : Finset D.Action := (h.map Prod.snd).toFinset
def mask {D : Arena} (h : History D) (r : Pay D) : Pay D :=
  fun i => if i ∈ seen h then r i else 0

structure Sampling (D : Arena) where
  ask : D.Coin → History D → Pay D → D.Prompt
  valid : ∀ u h r, D.legal h (ask u h r)

structure Rule (D : Arena) extends Sampling D where
  choose : D.Coin → History D → Pay D → D.Action
  returns : ∀ u h r, (seen h).Nonempty → choose u h r ∈ seen h

structure Plan (D : Arena) where
  ask : D.Coin → History D → D.Prompt
  valid : ∀ u h, D.legal h (ask u h)

def blind {D : Arena} (P : Plan D) : Sampling D :=
  ⟨fun u h _ => P.ask u h,fun u h _ => P.valid u h⟩

def report {D : Arena} (P : Sampling D) (r : Pay D) (u : D.Coin) (h : History D) :=
  P.ask u h (mask h r)

def transcript {D : Arena} (P : Sampling D) (m : D.Model) (w : D.Tape) (r : Pay D) :
    ℕ → History D
  | 0 => []
  | t+1 =>
    let h := transcript P m w r t
    let q := report P r (D.coin w) h
    (q,D.draw m w h q)::h

def sample {D : Arena} (P : Sampling D) (m : D.Model) (r : Pay D)
    (n : ℕ) (w : D.Tape) := seen (transcript P m w r n)
def output {D : Arena} (P : Rule D) (m : D.Model) (r : Pay D) (n : ℕ) (w : D.Tape) :=
  let h := transcript P.toSampling m w r n
  P.choose (D.coin w) h (mask h r)

def negative (D : Arena) : Pay D := fun _ => -1
def collection {D : Arena} (P : Plan D) (m : D.Model) (n : ℕ) :=
  sample (blind P) m (negative D) n

def sample_paths_stmt : Prop :=
  ∀ (D : Arena) (P : Sampling D) (m : D.Model) (w : D.Tape) (r : Pay D) (n : ℕ),
    sample P m r n w ⊆ sample P m r (n+1) w ∧
    (sample P m r (n+1) w).Nonempty ∧
    (sample P m r n w).card ≤ n

theorem sample_paths : sample_paths_stmt := by
  intro D P m w r n
  have add (j : ℕ) : ∃ a, sample P m r (j+1) w = insert a (sample P m r j w) := by
    unfold sample
    rw [transcript]
    simp only [seen,List.map_cons,List.toFinset_cons]
    exact ⟨_,rfl⟩
  obtain ⟨a,h⟩ := add n
  rw [h]
  refine ⟨subset_insert _ _,⟨a,mem_insert_self _ _⟩,?_⟩
  clear h a
  induction n with
  | zero => simp [sample,seen,transcript]
  | succ j ih =>
    obtain ⟨x,hx⟩ := add j
    rw [hx]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

lemma drawn {D : Arena} (P : Rule D) (m : D.Model) (w : D.Tape) (r : Pay D)
    (n : ℕ) (hn : 0 < n) : output P m r n w ∈ sample P.toSampling m r n w := by
  cases n with
  | zero => omega
  | succ t => exact P.returns _ _ _ (sample_paths D P.toSampling m w r t).2.1

def transform {D : Arena} (P : Sampling D) (f : ℝ → ℝ) : Sampling D :=
  ⟨fun u h r => P.ask u h (mask h (f ∘ r)),fun u h r => P.valid u h (mask h (f ∘ r))⟩

def pull_reports_stmt : Prop :=
  ∀ (D : Arena) (P : Sampling D) (f : ℝ → ℝ) (m : D.Model) (w : D.Tape)
    (r : Pay D) (n : ℕ),
    transcript (transform P f) m w r n = transcript P m w (f ∘ r) n ∧
    mask (transcript (transform P f) m w r n)
      (f ∘ mask (transcript (transform P f) m w r n) r) =
      mask (transcript P m w (f ∘ r) n) (f ∘ r)

theorem pull_reports : pull_reports_stmt := by
  intro D P f m w r n
  have h (x : History D) : mask x (f ∘ mask x r) = mask x (f ∘ r) := by
    funext i
    by_cases e : i ∈ seen x <;> simp [mask,e]
  have e : transcript (transform P f) m w r n = transcript P m w (f ∘ r) n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [transcript,transcript,ih]
      simp only [report,transform,h]
  exact ⟨e,by rw [e,h]⟩

def fictive {D : Arena} (P : Sampling D) : Plan D :=
  ⟨report P (negative D),fun u h => P.valid u h (mask h (negative D))⟩

def noHit {A : Type} (S R : Finset A) := ∀ x ∈ R, x ∉ S
lemma smaller_miss {A : Type} {S R T : Finset A} (h : noHit S T) (v : R ⊆ T) : noHit S R :=
  fun x hx => h x (v hx)

def common_prefix_stmt : Prop :=
  ∀ (D : Arena) (P : Sampling D) (m : D.Model) (w : D.Tape) (r : Pay D) (S : Finset D.Action),
    (∀ x, x ∉ S → r x = -1) → ∀ n : ℕ,
    noHit S (sample P m r n w) ∨ noHit S (collection (fictive P) m n w) →
    transcript P m w r n = transcript (blind (fictive P)) m w (negative D) n

theorem common_prefix : common_prefix_stmt := by
  intro D P m w r S outside n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    have q : noHit S (sample P m r n w) ∨ noHit S (collection (fictive P) m n w) :=
      h.imp (fun a => smaller_miss a (sample_paths D P m w r n).1)
        (fun a => smaller_miss a (sample_paths D _ m w _ n).1)
    have e := ih q
    let t := transcript P m w r n
    have b : noHit S (seen t) := by
      rcases q with u|u
      · exact u
      unfold t
      rw [e]
      exact u
    have a : mask t r = mask t (negative D) := by
      funext i
      by_cases v : i ∈ seen t
      · simp [mask,v,outside i (b i v),negative]
      simp [mask,v]
    have s : report P r (D.coin w) t = report (blind (fictive P)) (negative D) (D.coin w) t :=
      congrArg (P.ask (D.coin w) t) a
    unfold t at s
    rw [transcript,transcript,← e,s]

def hit_identity_stmt : Prop :=
  ∀ (D : Arena) (P : Sampling D) (m : D.Model) (r : Pay D) (S : Finset D.Action),
    (∀ x, x ∉ S → r x = -1) → ∀ n : ℕ,
    hit (D.weight m) (sample P m r n) S = hit (D.weight m) (collection (fictive P) m n) S

theorem hit_identity : hit_identity_stmt := by
  intro D P m r S h n
  refine avg_congr _ fun w => congrArg bit (propext ?_)
  apply not_iff_not.mp
  have none (R : Finset D.Action) : (¬ ∃ x ∈ R, x ∈ S) ↔ noHit S R := by simp [noHit]
  rw [none,none]
  constructor
  · intro a
    have e := common_prefix D P m w r S h n (Or.inl a)
    unfold sample at a
    rw [e] at a
    exact a
  intro a
  have e := common_prefix D P m w r S h n (Or.inr a)
  unfold sample
  rw [e]
  exact a

def prize {D : Arena} (h : History D) (r : Pay D) : D.Action :=
  if e : (seen h).Nonempty then Classical.choose (exists_max_image (seen h) r e)
  else D.defaultAction

lemma prize_spec {D : Arena} (h : History D) (r : Pay D) (e : (seen h).Nonempty) :
    prize h r ∈ seen h ∧ ∀ x ∈ seen h, r x ≤ r (prize h r) := by
  rw [prize,dif_pos e]
  exact Classical.choose_spec (exists_max_image (seen h) r e)

def greedy {D : Arena} (P : Sampling D) : Rule D :=
  ⟨P,fun _ h r => prize h r,fun _ h r e => (prize_spec h r e).1⟩

def maximize_stmt : Prop :=
  ∀ (D : Arena) (P : Sampling D) (m : D.Model) (r : Pay D) (n : ℕ), 0 < n →
    chooses (sample P m r n) r (output (greedy P) m r n)

theorem maximize : maximize_stmt := by
  intro D P m r n hn i
  let h := transcript P m i r n
  have b := drawn (greedy P) m i r n hn
  refine ⟨b,?_⟩
  intro x a
  change x ∈ seen h at a
  change prize h (mask h r) ∈ seen h at b
  have y := (prize_spec h (mask h r) ⟨_,b⟩).2 x a
  rw [show mask h r x = r x from if_pos a,
    show mask h r (prize h (mask h r)) = r (prize h (mask h r)) from if_pos b] at y
  exact y

def blind_identity_stmt : Prop :=
  ∀ (D : Arena) (P : Plan D) (m : D.Model) (r : Pay D) (n : ℕ),
    sample (blind P) m r n = collection P m n

theorem blind_identity : blind_identity_stmt := by
  intro D P m r n
  funext w
  have a : transcript (blind P) m w r n = transcript (blind P) m w (negative D) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [transcript,transcript,ih]
      rfl
  exact congrArg (seen (D := D)) a

def rewards {D : Arena} (r : Pay D) (a : D.Action) : Prop :=
  (∀ x, r x ∈ Set.Icc (-1:ℝ) 1) ∧ r a = 1 ∧ ∀ x, x ≠ a → r x < 1

def regret {D : Arena} (P : Rule D) (n : ℕ) (m : D.Model) (r : Pay D) :=
  avg (D.compare m) r - avg (D.weight m) (fun i => r (output P m r n i))

def uniformRisk {D : Arena} (P : Rule D) (n : ℕ) (c : ℝ) : Prop :=
  ∀ (m : D.Model) (r : Pay D) (a : D.Action), rewards r a → regret P n m r ≤ c

def covers {D : Arena} (P : Plan D) (n : ℕ) (c : ℝ) : Prop :=
  ∀ (m : D.Model) (S : Finset D.Action),
    2*(mass (D.compare m) S-hit (D.weight m) (collection P m n) S) ≤ c

def no_margin_upper_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (c : ℝ), 0 < n → 0 ≤ c →
    ∀ P : Plan D, covers P n c → uniformRisk (greedy (blind P)) n c

theorem no_margin_upper : no_margin_upper_stmt := by
  intro D n c hn hc P h m r a hr
  have e := maximize D (blind P) m r n hn
  rw [blind_identity] at e
  exact utility_bound _ _ _ _ _ _ hc (h m) _ _ hr.1 e

/- A near-indicator with one strict maximum. This avoids adding ties
to the class or assuming continuity of the policy in the scores. -/
def adversary {A : Type} (S : Finset A) (a : A) (ε : ℝ) (x : A) :=
  if x ∈ S then (if x=a then 1 else 1-ε) else -1

lemma valid_adversary (D : Arena) (S : Finset D.Action) (a : D.Action)
    (ha : a ∈ S) (ε : ℝ) (hp : 0 < ε) (hu : ε ≤ 2) :
    rewards (D := D) (adversary S a ε) a := by
  refine ⟨?_,by simp [adversary,ha],?_⟩
  · intro x
    unfold adversary
    split_ifs <;> constructor <;> linarith
  intro x hx
  by_cases u : x ∈ S <;> simp [adversary,hx,u,hp]

def lower_pay_stmt : Prop :=
  ∀ (D : Arena) (m : D.Model) (S : Finset D.Action) (a : D.Action)
    (ε : ℝ), 0 < ε → (2-ε)*mass (D.compare m) S-1 ≤
      avg (D.compare m) (adversary S a ε)

theorem lower_pay : lower_pay_stmt := by
  intro D m S a ε h
  rw [mass,prob,← avg_scale,← avg_const (D.compare m) 1,← avg_sub]
  refine avg_le _ ?_
  intro x
  unfold adversary bit
  split_ifs <;> linarith

def upper_pay_stmt : Prop :=
  ∀ (D : Arena) (P : Rule D) (n : ℕ), 0 < n →
    ∀ (m : D.Model) (S : Finset D.Action) (a : D.Action) (ε : ℝ), 0 < ε →
      let r : Pay D := adversary S a ε
      avg (D.weight m) (fun w => r (output P m r n w)) ≤
        2*hit (D.weight m) (collection (fictive P.toSampling) m n) S-1

theorem upper_pay : upper_pay_stmt := by
  intro D P n hn m S a ε hp r
  have outside (x : D.Action) (h : x ∉ S) : r x = -1 := if_neg h
  rw [← hit_identity D P.toSampling m r S outside n,hit,prob,← avg_scale,
    ← avg_const (D.weight m) 1,← avg_sub]
  refine avg_le _ ?_
  intro w
  have d := drawn P m w r n hn
  by_cases v : output P m r n w ∈ S
  · have b : ∃ x ∈ sample P.toSampling m r n w, x ∈ S := ⟨_,d,v⟩
    rw [bit,if_pos b]
    unfold r adversary
    split_ifs <;> linarith
  rw [outside _ v,bit]
  split <;> norm_num

def no_margin_lower_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (c : ℝ), 0 < n → 0 ≤ c →
    ∀ P : Rule D, uniformRisk P n c → covers (fictive P.toSampling) n c

theorem no_margin_lower : no_margin_lower_stmt := by
  intro D n c hn hc P h m S
  let b := mass (D.compare m) S
  let g := hit (D.weight m) (collection (fictive P.toSampling) m n) S
  have bg : 0 ≤ g := (event_bounds _ _).1
  have ub : b ≤ 1 := (event_bounds _ _).2
  change 2*(b-g) ≤ c
  by_contra! e
  obtain ⟨a,ha⟩ : S.Nonempty := by
    by_contra t
    have f : S = ∅ := not_nonempty_iff_eq_empty.mp t
    have q : b = 0 := by simp [b,mass,prob,bit,avg,f]
    linarith
  let ε := (2*(b-g)-c)/2
  have pos : 0 < ε := by unfold ε; linarith
  have lim : ε ≤ 2 := by unfold ε; linarith
  have u := h m _ a (valid_adversary D S a ha ε pos lim)
  have v := lower_pay D m S a ε pos
  have w := upper_pay D P n hn m S a ε pos
  unfold regret at u
  have z : (2-ε)*b-1-(2*g-1) ≤ c := (sub_le_sub v w).trans u
  have k : ε*b ≤ ε := mul_le_of_le_one_right pos.le ub
  unfold ε at z k
  linarith only [z,k,e]

def exact_minimax_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (c : ℝ), 0 < n → 0 ≤ c →
    ((∃ P : Rule D, uniformRisk P n c) ↔ ∃ Q : Plan D, covers Q n c)

theorem exact_minimax : exact_minimax_stmt := by
  intro D n c hn hc
  constructor
  · rintro ⟨P,h⟩
    exact ⟨fictive P.toSampling,no_margin_lower D n c hn hc P h⟩
  rintro ⟨Q,h⟩
  exact ⟨greedy (blind Q),no_margin_upper D n c hn hc Q h⟩

/- An imperfect scoring oracle. Each reward has one fixed reported
score, allowed to err by at most δ. Rules can use every reported score
to choose later prompts. The binary game keeps the same legal menus. -/
def readThrough {D : Arena} (P : Rule D) (f : ℝ → ℝ) : Rule D where
  toSampling := transform P.toSampling f
  choose := fun u h r => P.choose u h (mask h (f ∘ r))
  returns := fun u h _ e => P.returns u h _ e

def map_rule_stmt : Prop :=
  ∀ (D : Arena) (P : Rule D) (f : ℝ → ℝ) (m : D.Model) (n : ℕ) (r : Pay D),
    sample (readThrough P f).toSampling m r n = sample P.toSampling m (f ∘ r) n ∧
    output (readThrough P f) m r n = output P m (f ∘ r) n

theorem map_rule : map_rule_stmt := by
  intro D P f m n r
  constructor
  · funext w
    exact congrArg (seen (D := D)) (pull_reports D P.toSampling f m w r n).1
  funext w
  obtain ⟨e,h⟩ := pull_reports D P.toSampling f m w r n
  rw [e] at h
  simp only [output,readThrough,e,h]

def membership {D : Arena} (S : Finset D.Action) : Pay D := fun x => bit (x ∈ S)
def alwaysHit {D : Arena} (P : Rule D) (n : ℕ) : Prop :=
  ∀ (m : D.Model) (w : D.Tape) (S : Finset D.Action),
    (∃ x ∈ sample P.toSampling m (membership S) n w, x ∈ S) →
    output P m (membership S) n w ∈ S

def adjusted {D : Arena} (P : Rule D) : Rule D where
  toSampling := P.toSampling
  choose := fun u h r =>
    if 0 < r (P.choose u h r) then P.choose u h r else prize h r
  returns := by
    intro u h r e
    split
    · exact P.returns u h r e
    exact (prize_spec h r e).1

lemma membership_pos {D : Arena} (S : Finset D.Action) (x : D.Action) :
    0 < membership S x ↔ x ∈ S := by by_cases h : x ∈ S <;> simp [membership,bit,h]

def priority_rule_stmt : Prop :=
  ∀ (D : Arena) (P : Rule D) (n : ℕ), 0 < n → alwaysHit (adjusted P) n ∧
  ∀ (m : D.Model) (w : D.Tape) (S : Finset D.Action), output P m (membership S) n w ∈ S →
    output (adjusted P) m (membership S) n w = output P m (membership S) n w

theorem priority_rule : priority_rule_stmt := by
  intro D P n hn
  have e (m : D.Model) (w : D.Tape) (S : Finset D.Action) :
      output (adjusted P) m (membership S) n w =
      if output P m (membership S) n w ∈ S then output P m (membership S) n w
      else output (greedy P.toSampling) m (membership S) n w := by
    let h := transcript P.toSampling m w (membership S) n
    let x := output P m (membership S) n w
    have a : x ∈ seen h := drawn P m w _ n hn
    change (if 0 < mask h (membership S) x then x else prize h (mask h (membership S))) =
      if x ∈ S then x else prize h (mask h (membership S))
    rw [show mask h (membership S) x = membership S x from if_pos a]
    simp only [membership_pos]
  refine ⟨?_,fun m w S h => by rw [e,if_pos h]⟩
  intro m w S h
  rw [e]
  split
  · assumption
  obtain ⟨x,hx,hs⟩ := h
  have a := (maximize D P.toSampling m (membership S) n hn w).2 x hx
  exact (membership_pos S _).mp (((membership_pos S _).mpr hs).trans_le a)

def compatible {D : Arena} (δ : ℝ) (r s : Pay D) := ∀ x, |s x-r x| ≤ δ

def trueLoss {D : Arena} (P : Rule D) (m : D.Model) (n : ℕ) (r s : Pay D) :=
  avg (D.weight m) (fun i => 1-r (output P m s n i))
def robust {D : Arena} (P : Rule D) (n : ℕ) (δ c : ℝ) :=
  ∀ (m : D.Model) (r s : Pay D) (a : D.Action),
    rewards r a → compatible δ r s → trueLoss P m n r s ≤ c

def shortfall {A : Type} (δ : ℝ) (S : Finset A) (a x : A) :=
  2*(1-δ)*(1-bit (x ∈ S))+2*δ*(1-bit (x=a))

def binaryCost {D : Arena} (P : Rule D) (m : D.Model) (n : ℕ) (δ : ℝ)
    (S : Finset D.Action) (a : D.Action) :=
  2*(1-δ)*(1-hit (D.weight m) (sample P.toSampling m (membership S) n) S) +
  2*δ*(1-prob (D.weight m) (fun i => output P m (membership S) n i = a))

def successful {D : Arena} (P : Rule D) (n : ℕ) (δ c : ℝ) :=
  alwaysHit P n ∧ ∀ (m : D.Model) (S : Finset D.Action) (a : D.Action),
    a ∈ S → binaryCost P m n δ S a ≤ c

def membership_cost_stmt : Prop :=
  ∀ (D : Arena) (P : Rule D) (n : ℕ), 0 < n → alwaysHit P n →
  ∀ (m : D.Model) (δ : ℝ) (S : Finset D.Action) (a : D.Action),
    binaryCost P m n δ S a =
      avg (D.weight m) (fun i => shortfall δ S a (output P m (membership S) n i))

theorem membership_cost : membership_cost_stmt := by
  intro D P n hn hp m δ S a
  have e : hit (D.weight m) (sample P.toSampling m (membership S) n) S =
      prob (D.weight m) (fun i => output P m (membership S) n i ∈ S) := by
    refine avg_congr _ fun i => congrArg bit (propext ?_)
    exact ⟨hp m i S,fun h => ⟨_,drawn P m i _ n hn,h⟩⟩
  unfold binaryCost shortfall
  rw [e,avg_add,avg_scale,avg_scale,avg_sub,avg_sub,avg_const]
  rfl

def threshold (δ t : ℝ) := bit (1-δ ≤ t)
def passes {D : Arena} (δ : ℝ) (s : Pay D) := univ.filter fun x => 1-δ ≤ s x

def threshold_rule_stmt : Prop :=
  ∀ (D : Arena) (δ : ℝ) (r s : Pay D) (a : D.Action), rewards r a →
    compatible δ r s →
    (threshold δ ∘ s = membership (passes δ s)) ∧ a ∈ passes δ s ∧
    ∀ x, 1-r x ≤ shortfall δ (passes δ s) a x

theorem threshold_rule : threshold_rule_stmt := by
  intro D δ r s a h b
  have e : a ∈ passes δ s :=
    mem_filter.mpr ⟨mem_univ _,by linarith [(abs_le.mp (b a)).1,h.2.1]⟩
  refine ⟨?_,e,?_⟩
  · funext x
    simp [threshold,membership,passes]
  intro x
  rw [shortfall,bit,bit]
  by_cases k : x=a
  · subst x
    rw [if_pos rfl,if_pos e,h.2.1]
    linarith
  rw [if_neg k]
  split
  next g =>
    have u : 1-δ ≤ s x := (mem_filter.mp g).2
    linarith [(abs_le.mp (b x)).2]
  linarith [(h.1 x).1]

def noisy_upper_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (δ c : ℝ), 0 < n → ∀ P : Rule D,
    successful P n δ c → robust (readThrough P (threshold δ)) n δ c

theorem noisy_upper : noisy_upper_stmt := by
  intro D n δ c hn P h m r s a hr hs
  obtain ⟨e,v,k⟩ := threshold_rule D δ r s a hr hs
  have u := h.2 m (passes δ s) a v
  rw [membership_cost D P n hn h.1] at u
  unfold trueLoss
  rw [(map_rule D P _ m n s).2,e]
  exact (avg_le _ (fun i => k (output P m (membership (passes δ s)) n i))).trans u

def fake (δ t : ℝ) := if 0 < t then 1-δ else -1

def malicious_scores_stmt : Prop :=
  ∀ (D : Arena) (S : Finset D.Action) (a : D.Action), a ∈ S →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let r : Pay D := adversary S a (2*δ)
    rewards r a ∧ compatible δ r (fake δ ∘ membership S) ∧
    ∀ x, 1-r x = shortfall δ S a x

theorem malicious_scores : malicious_scores_stmt := by
  intro D S a ha δ hp hu r
  refine ⟨valid_adversary D S a ha _ (by positivity) (by linarith),?_,?_⟩
  · intro x
    simp only [Function.comp_apply,fake,membership_pos]
    unfold r adversary
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  intro x
  unfold r adversary shortfall bit
  by_cases h : x = a
  · subst x
    rw [if_pos ha,if_pos rfl,if_pos ha,if_pos rfl]
    ring
  split_ifs <;> ring

def adjusted_cost_stmt : Prop :=
  ∀ (D : Arena) (P : Rule D) (n : ℕ), 0 < n →
    ∀ (m : D.Model) (w : D.Tape) (S : Finset D.Action) (a : D.Action), a ∈ S →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    shortfall δ S a (output (adjusted P) m (membership S) n w) ≤
      shortfall δ S a (output P m (membership S) n w)

theorem adjusted_cost : adjusted_cost_stmt := by
  intro D P n hn m w S a ha δ hp hu
  by_cases e : output P m (membership S) n w ∈ S
  · rw [(priority_rule D P n hn).2 m w S e]
  have g : output P m (membership S) n w ≠ a := fun h => e (h.symm ▸ ha)
  rw [shortfall,shortfall,bit,bit,bit,bit,if_neg e,if_neg g]
  split_ifs <;> linarith

def noisy_lower_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (δ c : ℝ), 0 < n → 0 < δ → δ ≤ 1 →
    ∀ P : Rule D, robust P n δ c → successful (adjusted (readThrough P (fake δ))) n δ c

theorem noisy_lower : noisy_lower_stmt := by
  intro D n δ c hn hp hu P h
  let Q := readThrough P (fake δ)
  have yes := (priority_rule D Q n hn).1
  refine ⟨yes,?_⟩
  intro m S a ha
  obtain ⟨e,v,k⟩ := malicious_scores D S a ha δ hp hu
  have u := h m _ _ a e v
  rw [membership_cost D (adjusted Q) n hn yes]
  refine le_trans (avg_le _ fun w => adjusted_cost D Q n hn m w S a ha δ hp.le hu) ?_
  unfold Q
  rw [(map_rule D P _ _ _ _).2]
  unfold trueLoss at u
  simp_rw [k] at u
  exact u

def actionIndicator {D : Arena} (a x : D.Action) : ℝ := if x=a then 1 else -1

lemma negative_coupling (D : Arena) (P : Rule D) (n : ℕ) (m : D.Model) (a : D.Action)
    (S : Finset D.Action) (ha : a ∈ S) (h : 0 < n) :
    prob (D.weight m) (fun i => output P m (actionIndicator a) n i = a) ≤
      hit (D.weight m) (collection (fictive P.toSampling) m n) S := by
  have e (x : D.Action) (hx : x ∉ S) : actionIndicator a x = -1 :=
    if_neg fun g : x=a => hx (g.symm ▸ ha)
  rw [← hit_identity D P.toSampling m _ S e]
  apply event_compare
  intro i hi
  exact ⟨_,drawn P m i _ n h,by rwa [hi]⟩

def zero_noise_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (c : ℝ), 0 < n → ∀ P : Rule D, robust P n 0 c →
    successful (adjusted (greedy (blind (fictive P.toSampling)))) n 0 c

theorem zero_noise : zero_noise_stmt := by
  intro D n c hn P h
  let Q := greedy (blind (fictive P.toSampling))
  refine ⟨(priority_rule D Q n hn).1,?_⟩
  intro m S a ha
  let r : Pay D := actionIndicator a
  have e : rewards r a := by
    refine ⟨?_,if_pos rfl,fun x hx => ?_⟩
    · intro x
      unfold r actionIndicator
      split <;> constructor <;> norm_num
    rw [show r x = -1 from if_neg hx]
    norm_num
  have b := h m r r a e (by intro x; simp)
  let o := output P m r n
  have k (i : D.Tape) : 1-r (o i) = 2*(1-bit (o i=a)) := by
    unfold r actionIndicator bit
    split <;> norm_num
  have l : 2*(1-prob (D.weight m) (fun i => o i=a)) ≤ c := by
    change avg (D.weight m) (fun i => 1-r (o i)) ≤ c at b
    simp_rw [k] at b
    rw [avg_scale,avg_sub,avg_const] at b
    exact b
  have u : prob (D.weight m) (fun i => o i=a) ≤
      hit (D.weight m) (collection (fictive P.toSampling) m n) S :=
    negative_coupling D P n m a S ha hn
  simp only [binaryCost,adjusted,greedy,blind_identity D,zero_mul,mul_zero,add_zero]
  linarith only [u,l]

def exact_binary_game_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (δ c : ℝ), 0 < n → 0 ≤ δ → δ ≤ 1 →
    ((∃ P : Rule D, robust P n δ c) ↔ ∃ Q : Rule D, successful Q n δ c)

theorem exact_binary_game : exact_binary_game_stmt := by
  intro D n δ c hn hp hu
  constructor
  · rintro ⟨P,h⟩
    rcases hp.eq_or_lt with u|u
    · subst δ
      exact ⟨_,zero_noise D n c hn P h⟩
    exact ⟨_,noisy_lower D n δ c hn u hu P h⟩
  rintro ⟨Q,h⟩
  exact ⟨_,noisy_upper D n δ c hn Q h⟩

def selection_mass_stmt : Prop :=
  ∀ (I A : Type) [Fintype I] (p : Law I) (b : I → A) (S : Finset A),
    (∑ a ∈ S, prob p (fun i => b i=a)) = prob p (fun i => b i ∈ S)

theorem selection_mass : selection_mass_stmt := by
  intro I A _ p b S
  unfold prob avg
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← mul_sum]
  simp [bit]

def minorities_stmt : Prop :=
  ∀ (I A : Type) [Fintype I] (p : Law I) (b : I → A) (S : Finset A),
    S.Nonempty → ∃ a ∈ S, prob p (fun i => b i=a) ≤
      prob p (fun i => b i ∈ S)/(S.card:ℝ)

theorem minorities : minorities_stmt := by
  intro I A _ p b S h
  have u : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr h
  obtain ⟨a,ha,r⟩ := exists_min_image S (fun x => prob p (fun i => b i=x)) h
  refine ⟨a,ha,(le_div_iff₀ u).mpr ?_⟩
  have e := sum_le_sum (s := S) (fun x hx => r x hx)
  rw [selection_mass,sum_const,nsmul_eq_mul] at e
  rwa [mul_comm]

def groupRisk (δ k miss : ℝ) := 2*(1-δ)*miss + 2*δ*(1-(1-miss)/k)

def binary_floor_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (δ c : ℝ), 0 < n → 0 ≤ δ → ∀ P : Rule D, successful P n δ c →
    ∀ (m : D.Model) (S : Finset D.Action), S.Nonempty →
      groupRisk δ S.card
        (1-hit (D.weight m) (sample P.toSampling m (membership S) n) S) ≤ c

theorem binary_floor : binary_floor_stmt := by
  intro D n δ c hn hp P ok m S h
  let b := output P m (membership S) n
  obtain ⟨a,ha,q⟩ := minorities D.Tape D.Action (D.weight m) b S h
  have u : prob (D.weight m) (fun i => b i ∈ S) ≤
      hit (D.weight m) (sample P.toSampling m (membership S) n) S := by
    exact event_compare _ (fun i e => ⟨_,drawn P m i _ n hn,e⟩)
  have v := q.trans (div_le_div_of_nonneg_right u (Nat.cast_nonneg _))
  have f := ok.2 m S a ha
  unfold binaryCost at f
  unfold groupRisk
  rw [sub_sub_cancel]
  unfold b at v
  linarith only [f,mul_le_mul_of_nonneg_left v hp]

def manipulation_floor_stmt : Prop :=
  ∀ (D : Arena) (n : ℕ) (δ c : ℝ), 0 < n → 0 ≤ δ → δ ≤ 1 →
    D.Model → (∃ P : Rule D, robust P n δ c) →
      2*δ*(1-1/(Fintype.card D.Action:ℝ)) ≤ c

theorem manipulation_floor : manipulation_floor_stmt := by
  intro D n δ c hn hp hu m h
  obtain ⟨P,q⟩ := (exact_binary_game D n δ c hn hp hu).mp h
  have a : (univ : Finset D.Action).Nonempty := ⟨D.defaultAction,mem_univ _⟩
  have l := binary_floor D n δ c hn hp P q m univ a
  have e : hit (D.weight m) (sample P.toSampling m (membership univ) n) univ = 1 := by
    rw [← event_true (D.weight m)]
    apply avg_congr
    intro i
    exact congrArg bit (propext (iff_true_intro
      ⟨_,drawn P m i _ n hn,mem_univ _⟩))
  simpa [e,groupRisk] using l

/- Query barrier. Each query may use the entire past transcript. The
answer alphabet and all computation in choosing the next query are free.
The random tape of a randomized strategy can be fixed arbitrarily. -/
structure Reader (J : Type) where
  Q : Type
  Reply : Type
  touch : Q → Finset J
  size : ∀ q, (touch q).card ≤ 2
  respond : Q → (J → Bool) → Reply
  localReply : ∀ q u v, (∀ j ∈ touch q, u j = v j) → respond q u = respond q v
  query : List Reply → Q
  guess : List Reply → Bool

def inspect {J : Type} (D : Reader J) (u : J → Bool) : ℕ → List D.Reply × Finset J
  | 0 => ([],∅)
  | t+1 =>
    let old := inspect D u t
    let q := D.query old.1
    (D.respond q u :: old.1,D.touch q ∪ old.2)

def touched_stmt : Prop :=
  ∀ (J : Type) (D : Reader J) (u : J → Bool) (t : ℕ),
    (inspect D u t).2.card ≤ 2*t ∧
    ∀ v : J → Bool, (∀ i ∈ (inspect D u t).2, u i = v i) →
      inspect D u t = inspect D v t

theorem touched : touched_stmt := by
  intro J D u t
  induction t with
  | zero => simp [inspect]
  | succ t ih =>
    let q := D.query (inspect D u t).1
    constructor
    · change (D.touch q ∪ (inspect D u t).2).card ≤ _
      have h := card_union_le (D.touch q) (inspect D u t).2
      have := D.size q
      omega
    intro v a
    have e := ih.2 v fun i hi => a i (mem_union_right _ hi)
    have b := D.localReply q u v fun i hi => a i (mem_union_left _ hi)
    unfold q at b
    rw [inspect,inspect,← e,b]

lemma existsMissing {J : Type} [Fintype J] (T : Finset J)
    (h : T.card < Fintype.card J) : ∃ i : J, i ∉ T := by
  by_contra! a
  rw [show T=univ from eq_univ_iff_forall.mpr a,card_univ] at h
  exact h.false

def unseen {J : Type} [Fintype J] (T : Finset J)
    (h : T.card < Fintype.card J) : J :=
  Classical.choose (existsMissing T h)

lemma unseen_out {J : Type} [Fintype J] (T : Finset J) (h : T.card < Fintype.card J) :
    unseen T h ∉ T := by
  exact Classical.choose_spec (existsMissing T h)

def toggle {J : Type} (x : J) (u : J → Bool) := fun i => if i=x then !(u i) else u i
def paritySign (b : Bool) : ℝ := if b then -1 else 1
def orient {J : Type} [Fintype J] (u : J → Bool) := ∏ i, paritySign (u i)

def changed_parity_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (i : J) (u : J → Bool),
    toggle i (toggle i u) = u ∧ orient (toggle i u) = -orient u

theorem changed_parity : changed_parity_stmt := by
  intro J _ i u
  constructor
  · funext j
    by_cases h : j=i <;> simp [toggle,h]
  have e : paritySign (toggle i u i) = - paritySign (u i) := by
    simp only [toggle]
    cases u i <;> norm_num [paritySign]
  unfold orient
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => paritySign (u j))
    (mem_univ i),e,neg_mul]
  exact congrArg (fun z => -(paritySign (u i)*z))
    (prod_congr rfl fun j hj => by simp [toggle,(mem_erase.mp hj).1])

def blindIndex {J : Type} [Fintype J] (D : Reader J) (t : ℕ)
    (h : 2*t < Fintype.card J) (u : J → Bool) : J :=
  unseen (inspect D u t).2 (lt_of_le_of_lt (touched J D u t).1 h)

def twin {J : Type} [Fintype J] (D : Reader J) (t : ℕ)
    (h : 2*t < Fintype.card J) (u : J → Bool) := toggle (blindIndex D t h u) u

lemma unseen_congr {J : Type} [Fintype J] (T S : Finset J) (a : T.card < Fintype.card J)
    (b : S.card < Fintype.card J) (e : T=S) : unseen T a = unseen S b := by
  subst S
  rfl

def matching_flip_stmt : Prop :=
  ∀ (J : Type) [Fintype J] (D : Reader J) (t : ℕ) (h : 2*t < Fintype.card J),
    Function.Involutive (twin D t h) ∧
      ∀ u, inspect D (twin D t h u) t = inspect D u t ∧ orient (twin D t h u) = -orient u

theorem matching_flip : matching_flip_stmt := by
  intro J _ D t h
  have eq (u : J → Bool) : inspect D u t = inspect D (twin D t h u) t := by
    apply (touched J D u t).2
    intro i hi
    have n : i ≠ blindIndex D t h u := by
      intro e
      rw [e] at hi
      exact unseen_out _ _ hi
    simp [twin,toggle,n]
  constructor
  · intro u
    have b : blindIndex D t h (twin D t h u) = blindIndex D t h u :=
      unseen_congr _ _ _ _ (congrArg Prod.snd (eq u).symm)
    rw [twin,b]
    exact (changed_parity J _ u).1
  exact fun u => ⟨(eq u).symm,(changed_parity J _ u).2⟩

lemma orient_sq {J : Type} [Fintype J] (u : J → Bool) : orient u ^ 2 = 1 := by
  unfold orient
  rw [← prod_pow]
  exact prod_eq_one fun j _ => by cases u j <;> norm_num [paritySign]

def chance_stmt : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (D : Reader J) (t : ℕ), 2*t < Fintype.card J →
    (∑ u : J → Bool, bit (paritySign (D.guess (inspect D u t).1) = orient u)) =
      (Fintype.card (J → Bool) : ℝ)/2

theorem chance : chance_stmt := by
  intro J _ _ D t h
  let f (u : J → Bool) := bit (paritySign (D.guess (inspect D u t).1) = orient u)
  have m := matching_flip J D t h
  have pair (u : J → Bool) : f u + f (twin D t h u) = 1 := by
    dsimp only [f]
    rw [(m.2 u).1,(m.2 u).2]
    have e : orient u = 1 ∨ orient u = -1 := by
      have z : (orient u-1)*(orient u+1) = 0 := by nlinarith [orient_sq u]
      rcases mul_eq_zero.mp z with a|a
      · left; linarith
      right; linarith
    rcases e with a|a <;> cases (D.guess (inspect D u t).1) <;> norm_num [a,bit,paritySign]
  have b : ∑ u, f (twin D t h u) = ∑ u, f u :=
    Equiv.sum_comp m.1.toPerm f
  have eq : (∑ u, (f u + f (twin D t h u))) = ∑ _ : J → Bool, (1:ℝ) :=
    sum_congr rfl (fun i _ => pair i)
  simp only [sum_add_distrib,b,sum_const,card_univ,nsmul_eq_mul,mul_one] at eq
  change (∑ u, f u) = _
  linarith

/- A family of uncolored graphs. Labels here are the names before
permutation. The third field is zero at a root and positive at leaves.
Extra isolated names beyond the indicated end play no role. -/
def flipRow (a b : Bool) : Bool := if a then !b else b

lemma row_sign (a b : Bool) : paritySign (flipRow a b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [flipRow,paritySign]

lemma sign_sq (a : Bool) : paritySign a * paritySign a = 1 := by
  cases a <;> norm_num [paritySign]

abbrev Name := ℕ × Bool × ℕ
def root (j : ℕ) (b : Bool) : Name := (j,b,0)
def tags (j : ℕ) := 4*j+8
def liftBits {n : ℕ} (u : Fin n → Bool) (j : ℕ) : Bool := if h : j<n then u ⟨j,h⟩ else false

def right {n : ℕ} (u : Fin n → Bool) (x y : Name) : Prop :=
  (x.1 < n ∧ x.2.2 = 0 ∧ y = root (x.1+1) (flipRow (liftBits u x.1) x.2.1)) ∨
  (x.1 ≤ n ∧ x.2.2 = 0 ∧ x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ 0 < y.2.2 ∧ y.2.2 ≤ tags x.1)

def link {n : ℕ} (u : Fin n → Bool) (x y : Name) : Prop := right u x y ∨ right u y x

inductive Walk {n : ℕ} (u : Fin n → Bool) (s : Name) : Name → Prop
  | start : Walk u s s
  | step {x y : Name} : Walk u s x → link u x y → Walk u s y

def column (u : ℕ → Bool) (j : ℕ) := ∏ i ∈ range j, paritySign (u i)
def paint {n : ℕ} (u : Fin n → Bool) (x : Name) := column (liftBits u) x.1 * paritySign x.2.1

lemma along {n : ℕ} (u : Fin n → Bool) (x y : Name) (e : right u x y) :
    paint u x = paint u y := by
  rcases e with ⟨_,_,rfl⟩|⟨_,_,a,b,_⟩
  · simp only [paint,root,column,prod_range_succ,row_sign]
    linear_combination -(∏ i ∈ range x.1, paritySign (liftBits u i)) *
      paritySign x.2.1 * sign_sq (liftBits u x.1)
  simp only [paint,a,b]

def walk_color_stmt : Prop :=
  ∀ (n : ℕ) (u : Fin n → Bool) (s y : Name), Walk u s y → paint u s = paint u y

theorem walk_color : walk_color_stmt := by
  intro n u s y h
  induction h with
  | start => rfl
  | step _ e ih =>
    apply ih.trans
    exact e.elim (along u _ _) (fun a => (along u _ _ a).symm)

def route (u : ℕ → Bool) (a : Bool) : ℕ → Bool
  | 0 => a
  | j+1 => flipRow (u j) (route u a j)

def walk_exists_stmt : Prop :=
  ∀ (n : ℕ) (u : Fin n → Bool) (a : Bool) (j : ℕ), j ≤ n →
    Walk u (root 0 a) (root j (route (liftBits u) a j)) ∧
    paritySign (route (liftBits u) a j) = column (liftBits u) j * paritySign a

theorem walk_exists : walk_exists_stmt := by
  intro n u a j
  induction j with
  | zero =>
    intro _
    exact ⟨Walk.start,by simp [route,column]⟩
  | succ i ih =>
    intro b
    obtain ⟨p,h⟩ := ih (by omega)
    constructor
    · exact Walk.step p (.inl (.inl ⟨Nat.lt_of_succ_le b,rfl,rfl⟩))
    rw [route,row_sign,h,column,column,prod_range_succ]
    ring

lemma last_sign {n : ℕ} (u : Fin n → Bool) :
    column (liftBits u) n = orient u := by
  unfold column orient
  rw [← Fin.prod_univ_eq_prod_range (fun i => paritySign (liftBits u i)) n]
  exact prod_congr rfl fun i _ => by simp [liftBits]

def target_iff_stmt : Prop :=
  ∀ (n : ℕ) (u : Fin n → Bool) (a b : Bool),
    Walk u (root 0 a) (root n b) ↔ paritySign b = orient u * paritySign a

theorem target_iff : target_iff_stmt := by
  intro n u a b
  obtain ⟨w,r⟩ := walk_exists n u a n le_rfl
  rw [last_sign] at r
  constructor
  · intro h
    have eq := walk_color n u _ _ h
    simp only [paint,root,last_sign,show column (liftBits u) 0 = 1 by simp [column],one_mul] at eq
    rw [eq,← mul_assoc,← sq,orient_sq,one_mul]
  intro e
  have same := e.trans r.symm
  have en : b = route (liftBits u) a n := by
    generalize route (liftBits u) a n = c at same ⊢
    cases b <;> cases c <;> first | rfl | norm_num [paritySign] at same
  rwa [en]

def slot (n j : ℕ) : Finset (Fin n) := if h : j<n then {⟨j,h⟩} else ∅
def neighborhood (n : ℕ) (x : Name) := slot n x.1 ∪ slot n (x.1-1)

lemma one_slot (n j : ℕ) : (slot n j).card ≤ 1 := by
  unfold slot
  split <;> simp

lemma same_slot {n j : ℕ} {u v : Fin n → Bool} (a : ∀ i ∈ slot n j, u i = v i) :
    liftBits u j = liftBits v j := by
  by_cases h : j<n
  · simp only [liftBits,dif_pos h]
    exact a _ (by simp [slot,h])
  simp [liftBits,h]

lemma same_answer {n : ℕ} (x : Name) (u v : Fin n → Bool)
    (a : ∀ i ∈ neighborhood n x, u i = v i) : link u x = link v x := by
  funext y
  have e : liftBits u x.1 = liftBits v x.1 :=
    same_slot fun i h => a i (mem_union_left _ h)
  have f : liftBits u (x.1-1) = liftBits v (x.1-1) :=
    same_slot fun i h => a i (mem_union_right _ h)
  have r : right u x y = right v x y := by unfold right; rw [e]
  have l : right u y x = right v y x := by
    by_cases t : x.1 = y.1+1
    · rw [t,Nat.add_sub_cancel] at f
      unfold right
      rw [f]
    have d (b : Bool) : x ≠ root (y.1+1) b := fun z => t (congrArg Prod.fst z)
    simp only [right,d]
  rw [show link u x y = (right u x y ∨ right u y x) by rfl,r,l]
  rfl

def vertexReader (n : ℕ) (q : List (Name → Prop) → Name)
    (g : List (Name → Prop) → Bool) : Reader (Fin n) where
  Q := Name
  Reply := Name → Prop
  touch := neighborhood n
  size _ := (card_union_le _ _).trans (Nat.add_le_add (one_slot _ _) (one_slot _ _))
  respond x u := link u x
  localReply := same_answer
  query := q
  guess := g

def vertex_barrier_stmt : Prop :=
  ∀ (n t : ℕ) (q : List (Name → Prop) → Name) (g : List (Name → Prop) → Bool),
    2*t < n →
    (∑ u : Fin n → Bool, bit (Walk u (root 0 false)
      (root n (g (inspect (vertexReader n q g) u t).1)))) =
      (Fintype.card (Fin n → Bool) : ℝ)/2

theorem vertex_barrier : vertex_barrier_stmt := by
  intro n t q g a
  have b := chance (Fin n) (vertexReader n q g) t (by simpa using a)
  simp only [target_iff n,show paritySign false = 1 by rfl,mul_one]
  exact b

/- Local vertex rankings can reverse at every layer, independently of
one another and even as a function of the input. -/
def crossed (u rank : ℕ → Bool) (i : ℕ) := flipRow (rank i) (flipRow (u i) (rank (i+1)))

def names_cancel_stmt : Prop :=
  ∀ (u rank : ℕ → Bool) (n : ℕ),
    column (crossed u rank) n = paritySign (rank 0) * column u n * paritySign (rank n)

theorem names_cancel : names_cancel_stmt := by
  intro u rank n
  induction n with
  | zero => simpa [column] using (sign_sq (rank 0)).symm
  | succ n ih =>
    have step (v : ℕ → Bool) : column v (n+1) = column v n * paritySign (v n) :=
      prod_range_succ _ _
    rw [step,step,ih,crossed,row_sign,row_sign]
    linear_combination paritySign (rank 0) * column u n * paritySign (u n) *
      paritySign (rank (n+1)) * sign_sq (rank n)

def recovered_label_stmt : Prop :=
  ∀ (n : ℕ) (u : Fin n → Bool) (rank : ℕ → Bool) (a b : Bool),
    Walk u (root 0 a) (root n b) ↔
      paritySign (flipRow (rank n) b) =
        column (crossed (liftBits u) rank) n * paritySign (flipRow (rank 0) a)

theorem recovered_label : recovered_label_stmt := by
  intro n u rank a b
  rw [target_iff,names_cancel,last_sign,row_sign,row_sign]
  have aa : paritySign (rank 0)*orient u*paritySign (rank n) *
      (paritySign (rank 0)*paritySign a) = paritySign (rank n)*(orient u*paritySign a) := by
    linear_combination orient u * paritySign (rank n) * paritySign a * sign_sq (rank 0)
  rw [aa]
  exact ⟨fun e => congrArg _ e,fun e => mul_left_cancel₀
    (show paritySign (rank n) ≠ 0 by cases rank n <;> norm_num [paritySign]) e⟩

def leaves (j : ℕ) (b : Bool) : Finset Name :=
  (range (tags j)).image (fun i => (j,b,i+1))

def incident {n : ℕ} (u : Fin n → Bool) (T : Finset Name) (x : Name) :=
  T.filter (link u x)

def root_degree_stmt : Prop :=
  ∀ (n : ℕ) (u : Fin n → Bool) (T : Finset Name) (j : ℕ) (b : Bool), j ≤ n →
    leaves j b ⊆ T → tags j ≤ (incident u T (root j b)).card ∧
      (incident u T (root j b)).card ≤ tags j + 2

theorem root_degree : root_degree_stmt := by
  intro n u T j b hj t
  have size : (leaves j b).card = tags j := by
    unfold leaves
    rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => ((j,b,i+1) : Name))
      from fun i k h => by simpa using h),card_range]
  constructor
  · rw [← size]
    refine card_le_card ?_
    intro y hy
    have v := t hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨v,Or.inl (Or.inr ⟨hj,rfl,rfl,rfl,Nat.succ_pos i,mem_range.mp hi⟩)⟩
  let p := root (j+1) (flipRow (liftBits u j) b)
  let m := root (j-1) (flipRow (liftBits u (j-1)) b)
  have a : incident u T (root j b) ⊆ insert p (insert m (leaves j b)) := by
    rintro ⟨k,c,i⟩ hy
    obtain ⟨_,e⟩ := mem_filter.mp hy
    simp only [link,right,root] at e
    rcases e with (⟨_,_,h⟩|⟨_,_,rfl,rfl,h,g⟩)|(⟨_,rfl,h⟩|⟨_,_,_,_,w,_⟩)
    · exact mem_insert.mpr (.inl h)
    · apply mem_insert_of_mem
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨i-1,mem_range.mpr (by omega),by simp [Nat.sub_add_cancel h]⟩
    · have e := Prod.mk.inj h
      have v := Prod.mk.inj e.2
      have z : flipRow (liftBits u k) (flipRow (liftBits u k) c) = c := by
        cases liftBits u k <;> simp [flipRow]
      apply mem_insert_of_mem
      apply mem_insert.mpr
      left
      simp [m,root,e.1,v.1,z]
    exact False.elim (lt_irrefl _ w)
  have c := card_insert_le p (insert m (leaves j b))
  have d := card_insert_le m (leaves j b)
  exact (card_le_card a).trans (by omega)

def read_column_stmt : Prop :=
  ∀ (j k d : ℕ), tags j ≤ d → d ≤ tags j+2 → tags k ≤ d → d ≤ tags k+2 → j=k

theorem read_column : read_column_stmt := by
  intro j k d a b c e
  unfold tags at *
  omega

def leaf_degree_stmt : Prop :=
  ∀ (n : ℕ) (u : Fin n → Bool) (T : Finset Name) (j i : ℕ) (b : Bool),
    0 < i → (incident u T (j,b,i)).card ≤ 1

theorem leaf_degree : leaf_degree_stmt := by
  intro n u T j i b h
  suffices incident u T (j,b,i) ⊆ {root j b} by simpa using card_le_card this
  rintro ⟨k,c,l⟩ a
  have e := (mem_filter.mp a).2
  simp only [link,right,root,Prod.mk.injEq] at e
  rcases e with (⟨_,f,_⟩|⟨_,f,_⟩)|(⟨_,_,_,_,f⟩|⟨_,rfl,rfl,rfl,_⟩)
  · omega
  · omega
  · omega
  simp [root]

def gate (x : ℝ) := max x 0 - max (x-1) 0

lemma gate_on {x : ℝ} (a : 1 ≤ x) : gate x = 1 := by
  rw [gate,max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

lemma gate_off {x : ℝ} (a : x ≤ 0) : gate x = 0 := by
  rw [gate,max_eq_right a,max_eq_right (by linarith),sub_self]

def slot_ramp_stmt : Prop :=
  ∀ (P L x : ℝ), 0 < L → L ≤ P →
    (|x| ≤ 1/(8*P) → gate (4*P*x-1) = 0) ∧
    (|x-1/L| ≤ 1/(8*P) → gate (4*P*x-1) = 1)

theorem slot_ramp : slot_ramp_stmt := by
  intro P L x h e
  have a := h.trans_le e
  constructor
  · intro b
    apply gate_off
    linarith [(le_div_iff₀ (show 0<8*P by positivity)).mp (abs_le.mp b).2]
  intro b
  have w := (le_div_iff₀ (show 0<8*P by positivity)).mp
    (show -(x-1/L) ≤ 1/(8*P) by linarith [(abs_le.mp b).1])
  have v : 1 ≤ P*(1/L) := by rw [← mul_div_assoc,mul_one]; exact (le_div_iff₀ h).mpr (by simpa)
  apply gate_on
  linarith

def countGate (k t : ℕ) := gate ((t:ℝ)-k)
def parityBank (w t : ℕ) : ℝ := 1 - 2 * ∑ i ∈ range w, (-1:ℝ)^i * countGate i t

def integer_threshold_stmt : Prop :=
  ∀ (i t : ℕ), countGate i t = bit (i<t)

theorem integer_threshold : integer_threshold_stmt := by
  intro i t
  rw [countGate,bit]
  split
  next h =>
    apply gate_on
    have a : (i:ℝ)+1 ≤ t := by exact_mod_cast h
    linarith
  next h =>
    apply gate_off
    exact sub_nonpos.mpr (by exact_mod_cast le_of_not_gt h)

def parity_bank_stmt : Prop :=
  ∀ (w t : ℕ), t ≤ w → parityBank w t = (-1:ℝ)^t

theorem parity_bank : parity_bank_stmt := by
  intro w
  induction w with
  | zero =>
    intro t h
    simp [parityBank,Nat.eq_zero_of_le_zero h]
  | succ w ih =>
    intro t h
    by_cases a : t ≤ w
    · unfold parityBank
      rw [sum_range_succ,integer_threshold,bit,if_neg (not_lt.mpr a),mul_zero,add_zero]
      exact ih _ a
    have d : t=w+1 := by omega
    subst t
    have e : (∑ i ∈ range w, (-1:ℝ)^i * countGate i (w+1)) =
        ∑ i ∈ range w, (-1:ℝ)^i * countGate i w := by
      refine sum_congr rfl fun i hi => ?_
      have c := mem_range.mp hi
      rw [integer_threshold,integer_threshold,bit,bit,if_pos c,if_pos (by omega)]
    have b := ih w le_rfl
    unfold parityBank at b ⊢
    rw [sum_range_succ,e,integer_threshold,bit,if_pos (by omega),pow_succ]
    linarith

def countBits (u : ℕ → Bool) (n : ℕ) := ∑ i ∈ range n, if u i then 1 else (0:ℕ)

def direct_readout_stmt : Prop :=
  ∀ (u : ℕ → Bool) (n : ℕ), countBits u n ≤ n ∧
    parityBank n (countBits u n) = column u n

theorem direct_readout : direct_readout_stmt := by
  intro u n
  have h : countBits u n ≤ n ∧ (-1:ℝ)^countBits u n = column u n := by
    induction n with
    | zero => simp [countBits,column]
    | succ i ih =>
      unfold countBits column at *
      rw [sum_range_succ,prod_range_succ]
      cases u i
      · simp only [Bool.false_eq_true,if_false,add_zero,show paritySign false = 1 by rfl,mul_one]
        exact ⟨Nat.le.step ih.1,ih.2⟩
      simp only [if_true,pow_succ,show paritySign true = -1 by rfl,ih.2]
      exact ⟨Nat.succ_le_succ ih.1,trivial⟩
  exact ⟨h.1,(parity_bank _ _ h.1).trans h.2⟩

def decoder_stmt : Prop :=
  ∀ (n : ℕ) (u : Fin n → Bool) (rank : ℕ → Bool) (a b : Bool),
    Walk u (root 0 a) (root n b) ↔
    paritySign (flipRow (rank n) b) =
      parityBank n (countBits (crossed (liftBits u) rank) n) * paritySign (flipRow (rank 0) a)

theorem decoder : decoder_stmt := by
  intro n u rank a b
  rw [(direct_readout _ n).2,recovered_label]

/- The decoder may emit genuinely used intermediate bits. -/
def parityToken (u : ℕ → Bool) (d : ℕ) (i : ℕ) : Bool :=
  decide (parityBank d (countBits (fun j => u (d*i+j)) d) = -1)

lemma colSquare (u : ℕ → Bool) (d : ℕ) : column u d * column u d = 1 := by
  unfold column
  rw [← prod_mul_distrib]
  exact prod_eq_one fun _ _ => sign_sq _

lemma token_sign (u : ℕ → Bool) (d i : ℕ) :
    paritySign (parityToken u d i) = column (fun j => u (d*i+j)) d := by
  rw [parityToken,(direct_readout _ _).2]
  generalize  (fun j => u (d*i+j)) = v
  have z : (column v d + 1)*(column v d - 1) = 0 := by nlinarith [colSquare v d]
  rcases mul_eq_zero.mp z with h|h
  · norm_num [show column v d = -1 by linarith,paritySign]
  norm_num [show column v d = 1 by linarith,paritySign]

def block_parity_stmt : Prop :=
  ∀ (u : ℕ → Bool) (d k : ℕ),
    parityBank k (countBits (parityToken u d) k) = column u (d*k)

theorem block_parity : block_parity_stmt := by
  intro u d k
  rw [(direct_readout _ _).2]
  induction k with
  | zero => simp [column]
  | succ k ih =>
    unfold column at ih ⊢
    rw [prod_range_succ,ih,token_sign,Nat.mul_succ,prod_range_add]
    rfl

def blockVote {n : ℕ} (u : Fin n → Bool) (rank : ℕ → Bool) (d k : ℕ) :=
  parityBank k (countBits (parityToken (crossed (liftBits u) rank) d) k)

def growing_trace_stmt : Prop :=
  ∀ (c k : ℕ), 0 < k → 4*c < k →
    let n := 2^k*k
    (∀ (u : Fin n → Bool) (rank : ℕ → Bool) (a b : Bool),
      Walk u (root 0 a) (root n b) ↔
        paritySign (flipRow (rank n) b) = blockVote u rank (2^k) k *
          paritySign (flipRow (rank 0) a)) ∧
    (∀ (q : List (Name → Prop) → Name) (g : List (Name → Prop) → Bool),
      (∑ u : Fin n → Bool, bit (Walk u (root 0 false)
        (root n (g (inspect (vertexReader n q g) u (c*(k+1))).1)))) =
        (Fintype.card (Fin n → Bool) : ℝ)/2)

theorem growing_trace : growing_trace_stmt := by
  intro c k a e n
  constructor
  · intro u rank b f
    rw [recovered_label,blockVote,block_parity]
  intro q g
  apply vertex_barrier
  have b : k < 2^k := Nat.lt_two_pow_self
  have h : c ≤ c*k := by simpa using (Nat.mul_le_mul_left c a)
  have t := Nat.mul_lt_mul_of_pos_right (e.trans b) a
  dsimp [n]
  nlinarith

/- Independent chains with a fair rule at ties. wins n k asks for
at least k successes in n trials. No binomial tail formula assumed. -/
def wins (p : ℝ) : ℕ → ℕ → ℝ
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => (1-p)*wins p n (k+1) + p*wins p n k

lemma wins_step (p : ℝ) (n k : ℕ) :
    wins p (n+1) (k+1) = (1-p)*wins p n (k+1) + p*wins p n k := by rw [wins]

def weight (p : ℝ) (n k : ℕ) := (n.choose k:ℝ) * p^k * (1-p)^(n-k)

def pivotal_stmt : Prop :=
  ∀ (p : ℝ) (n k : ℕ), wins p n k - wins p n (k+1) = weight p n k

theorem pivotal : pivotal_stmt := by
  intro p n
  induction n with
  | zero =>
    intro k
    cases k <;> simp [wins,weight]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      have e := ih 0
      simp only [wins,weight,Nat.choose_zero_right,Nat.sub_zero,Nat.cast_one,one_mul,pow_zero,
        pow_succ] at e ⊢
      linear_combination (1-p)*e
    | succ k =>
      have e : wins p (n+1) (k+1)-wins p (n+1) (k+1+1) =
          (1-p)*weight p n (k+1)+p*weight p n k := by
        rw [wins_step p n k,wins_step p n (k+1),← ih,← ih]
        ring
      rw [e]
      unfold weight
      rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
      by_cases h : k<n
      · rw [show n-k = n-(k+1)+1 by omega,pow_succ,pow_succ]
        ring
      rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega),Nat.cast_zero,pow_succ]
      ring

def oddVote (p : ℝ) (j : ℕ) := wins p (2*j+1) (j+1)
def tiedVote (p : ℝ) (j : ℕ) := (wins p (2*j+2) (j+1)+wins p (2*j+2) (j+2))/2
def benefit (p : ℝ) (j : ℕ) := ((2*j+1).choose j:ℝ)*(p*(1-p))^(j+1)*(2*p-1)

lemma pivots (p : ℝ) (j : ℕ) :
    wins p (2*j+1) j - oddVote p j = (1-p)*((2*j+1).choose j:ℝ)*(p*(1-p))^j ∧
    oddVote p j - wins p (2*j+1) (j+2) = p*((2*j+1).choose j:ℝ)*(p*(1-p))^j := by
  unfold oddVote
  rw [pivotal,pivotal,weight,weight,Nat.choose_symm_half,show 2*j+1-j=j+1 by omega,
    show 2*j+1-(j+1)=j by omega,mul_pow,pow_succ,pow_succ]
  constructor <;> ring

def vote_increments_stmt : Prop :=
  ∀ (p : ℝ) (j : ℕ), tiedVote p j = oddVote p j ∧
    oddVote p (j+1) - oddVote p j = benefit p j

theorem vote_increments : vote_increments_stmt := by
  intro p j
  obtain ⟨a,b⟩ := pivots p j
  have l : wins p (2*j+2) (j+1) = oddVote p j +
      p*(1-p)*((2*j+1).choose j:ℝ)*(p*(1-p))^j := by
    rw [wins_step p (2*j+1)]
    unfold oddVote at a ⊢
    linear_combination p*a
  have r : wins p (2*j+2) (j+2) = oddVote p j -
      p*(1-p)*((2*j+1).choose j:ℝ)*(p*(1-p))^j := by
    rw [wins_step p (2*j+1)]
    unfold oddVote at b ⊢
    linear_combination -(1-p)*b
  constructor
  · rw [tiedVote,l,r]; ring
  calc
    _ = ((1-p)*wins p (2*j+2) (j+2)+p*wins p (2*j+2) (j+1)) - oddVote p j := by
      rw [oddVote,show 2*(j+1)+1=2*j+2+1 by omega,wins_step]
    _ = _ := by rw [benefit,pow_succ,l,r]; ring

lemma weight_pos {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (n k : ℕ) : 0 ≤ weight p n k := by
  have := sub_nonneg.mpr b
  unfold weight
  positivity

def wins_monotone_stmt : Prop :=
  ∀ (p q : ℝ) (n k : ℕ), 0 ≤ p → p ≤ q → q ≤ 1 → wins p n k ≤ wins q n k

theorem wins_monotone : wins_monotone_stmt := by
  intro p q n
  induction n with
  | zero => intro k _ _ _; cases k <;> simp [wins]
  | succ n ih =>
    intro k a b c
    cases k with
    | zero => simp [wins]
    | succ k =>
      have e : wins q n (k+1) ≤ wins q n k :=
        sub_nonneg.mp ((pivotal _ _ _).symm ▸ weight_pos (a.trans b) c n k)
      rw [wins,wins]
      have h := ih k a b c
      have t := ih (k+1) a b c
      calc
        _ ≤ (1-p)*wins q n (k+1)+p*wins q n k :=
          add_le_add (mul_le_mul_of_nonneg_left t (sub_nonneg.mpr (b.trans c)))
            (mul_le_mul_of_nonneg_left h a)
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr e)]

def takeVotes (p : ℝ) (r : ℕ) := if 1/2 ≤ p then r else 0

def votes_at_budget_stmt : Prop :=
  ∀ (p : ℝ) (r : ℕ), 0 ≤ p → p ≤ 1 →
    takeVotes p r ≤ r ∧ ∀ j ≤ r, oddVote p j ≤ oddVote p (takeVotes p r)

theorem votes_at_budget : votes_at_budget_stmt := by
  intro p r a b
  have nn (j : ℕ) : 0 ≤ ((2*j+1).choose j:ℝ)*(p*(1-p))^(j+1) :=
    mul_nonneg (by positivity) (pow_nonneg (mul_nonneg a (sub_nonneg.mpr b)) _)
  unfold takeVotes
  split
  next h =>
    refine ⟨le_rfl,fun j hj => ?_⟩
    have m : Monotone (oddVote p) := monotone_nat_of_le_succ fun i => by
      apply sub_nonneg.mp
      rw [(vote_increments p i).2]
      exact mul_nonneg (nn i) (by linarith)
    exact m hj
  next h =>
    refine ⟨Nat.zero_le _,fun j _ => ?_⟩
    have m : Antitone (oddVote p) := antitone_nat_of_succ_le fun i => by
      apply sub_nonpos.mp
      rw [(vote_increments p i).2]
      exact mul_nonpos_of_nonneg_of_nonpos (nn i) (by linarith)
    exact m (Nat.zero_le _)

def least_input_stmt : Prop :=
  ∀ (X : Type) (p : X → ℝ) (x : X) (r : ℕ),
    (∀ y, 0 ≤ p y ∧ p y ≤ 1) → (∀ y, p x ≤ p y) →
    (∀ j ≤ r, ∀ y, oddVote (p x) j ≤ oddVote (p y) (takeVotes (p x) r)) ∧
    (∀ j ≤ r, ∀ y, tiedVote (p x) j ≤ oddVote (p y) (takeVotes (p x) r))

theorem least_input : least_input_stmt := by
  intro X p x r a b
  have h (j : ℕ) (hj : j ≤ r) (y : X) :=
    ((votes_at_budget _ r (a x).1 (a x).2).2 j hj).trans
      (show oddVote (p x) (takeVotes (p x) r) ≤ oddVote (p y) (takeVotes (p x) r) from
        wins_monotone _ _ _ _ (a x).1 (b y) (a y).2)
  exact ⟨h,fun j hj y => by rw [(vote_increments _ _).1]; exact h j hj y⟩

def heterogeneous_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (q : Law X) (p : X → ℝ) (j : ℕ),
    avg q (fun x => oddVote (p x) j) =
      avg q p + ∑ i ∈ range j, avg q (fun x => benefit (p x) i)

theorem heterogeneous : heterogeneous_stmt := by
  intro X _ q p j
  induction j with
  | zero =>
    simp only [sum_range_zero,add_zero]
    exact avg_congr _ fun x => by norm_num [oddVote,wins]
  | succ j ih =>
    rw [sum_range_succ,← add_assoc,← ih,← avg_add]
    exact avg_congr _ fun x => by linarith [(vote_increments (p x) j).2]

def allocation_reverses_stmt : Prop :=
  oddVote (3/4) 1 = 27/32 ∧ oddVote (1/2) 1 = 1/2 ∧ oddVote 1 0 = 1 ∧
  (3/5:ℝ) * 1 + (2/5) * (1/5) > 1/2 ∧
  (3/5:ℝ) * oddVote 1 1 + (2/5) * oddVote (1/5) 1 < 3/5 + (2/5) * (1/5)

theorem allocation_reverses : allocation_reverses_stmt := by
  norm_num [allocation_reverses_stmt,oddVote,wins]

/- The covered probability at a scale is a set inequality, including
the boundary of the feasible scales. -/
def clipCost {A : Type} [Fintype A] (π q : Law A) (M : ℝ) :=
  ∑ x, max 0 (π.p x - M*q.p x)
def feasible {A : Type} [Fintype A] (π q : Law A) (ε M : ℝ) :=
  1 ≤ M ∧ clipCost π q M ≤ ε

lemma mass_eq {A : Type} [Fintype A] (p : Law A) (S : Finset A) :
    mass p S = ∑ x ∈ S, p.p x := by
  simp [mass,prob,avg,bit]

lemma one_mass {A : Type} [Fintype A] (p : Law A) (a : A) : mass p {a} = p.p a := by
  simp [mass_eq]

lemma bounded_mass {A : Type} [Fintype A] (p : Law A) (S : Finset A) :
    0 ≤ mass p S ∧ mass p S ≤ 1 := event_bounds _ _

def scales_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (π q : Law A) (ε M : ℝ),
    clipCost π q M ≤ ε ↔ ∀ S, mass π S ≤ ε + M*mass q S

theorem scales : scales_stmt := by
  intro A _ π q ε M
  let f := fun x => π.p x - M*q.p x
  have id (S : Finset A) : mass π S-M*mass q S = ∑ x ∈ S, f x := by
    rw [mass_eq,mass_eq,mul_sum,← sum_sub_distrib]
  constructor
  · intro h S
    apply sub_le_iff_le_add.mp
    rw [id]
    apply le_trans _ h
    have e : ∑ x ∈ S, f x ≤ ∑ x ∈ S, max 0 (f x) :=
      sum_le_sum fun _ _ => le_max_right _ _
    exact e.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => le_max_left _ _)
  intro h
  let H := exceeds f
  have eq : clipCost π q M = ∑ x ∈ H, f x := by
    unfold H exceeds
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by
      change max 0 (f x) = if 0 < f x then f x else 0
      split
      next e => exact max_eq_right e.le
      next e => exact max_eq_left (not_lt.mp e)
  rw [eq,← id]
  exact sub_le_iff_le_add.mpr (h _)

def two (p : ℝ) (a : 0 ≤ p) (b : p ≤ 1) : Law Bool where
  p x := if x then p else 1-p
  pos x := by cases x <;> simp [a,b]
  mass := by simp

def reversal_stmt : Prop :=
  ∀ (u ε : ℝ) (a : 0 < u) (b : u < 1/4), 0 < ε → ε < 1/4 →
    let π := two (1/2) (by norm_num) (by norm_num)
    let q := two u a.le (by linarith)
    let z := two (1-u) (by linarith) (by linarith)
    (∀ r, avg π r = (avg q r+avg z r)/2) ∧ feasible π π ε 1 ∧
    1 < (1/2-ε)/u ∧ (∀ M, feasible π q ε M ↔ (1/2-ε)/u ≤ M) ∧
    (∀ M, feasible π z ε M ↔ (1/2-ε)/u ≤ M) ∧
    q.p false > z.p false ∧ z.p true > q.p true

theorem reversal : reversal_stmt := by
  intro u ε a b c d π q z
  have l : 1 < (1/2-ε)/u := (lt_div_iff₀ a).mpr (by linarith)
  have k (M : ℝ) :
      (1 ≤ M ∧ max 0 (1/2-M*u) + max 0 (1/2-M*(1-u)) ≤ ε) ↔ (1/2-ε)/u ≤ M := by
    constructor
    · rintro ⟨_,h⟩
      apply (div_le_iff₀ a).mpr
      linarith [le_max_right 0 (1/2-M*u),le_max_left 0 (1/2-M*(1-u))]
    intro h
    have t := l.trans_le h
    have v : 1/2-M*(1-u) ≤ 0 := by nlinarith [mul_nonneg (by linarith : 0 ≤ M-1) (by linarith : 0 ≤ 1-u)]
    rw [max_eq_left v,add_zero]
    exact ⟨t.le,max_le c.le (by linarith [(div_le_iff₀ a).mp h])⟩
  refine ⟨?_,?_,l,?_,?_,?_,?_⟩
  · intro r
    simp [avg,π,q,z,two]
    ring
  · refine ⟨le_rfl,?_⟩
    simpa [clipCost] using c.le
  · intro M
    simpa [feasible,π,q,two,clipCost,show (1:ℝ)-2⁻¹=2⁻¹ by norm_num] using k M
  · intro M
    simpa [feasible,π,z,two,clipCost,add_comm,
      show (1:ℝ)-2⁻¹=2⁻¹ by norm_num] using k M
  · simp [q,z,two]; linarith
  simp [q,z,two]; linarith

def mix {A I : Type} [Fintype A] [Fintype I] (w : Law I) (q : I → Law A) : Law A where
  p x := avg w (fun i => (q i).p x)
  pos x := sum_nonneg fun i _ => mul_nonneg (w.pos i) ((q i).pos x)
  mass := by
    simp only [avg]
    rw [sum_comm]
    simp only [← mul_sum,Law.mass,mul_one]

def mass_mixture_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (w : Law I) (q : I → Law A) (S : Finset A),
    mass (mix w q) S = ∑ i, w.p i * mass (q i) S

theorem mass_mixture : mass_mixture_stmt := by
  intro A I _ _ w q S
  simp only [mass_eq,mix,avg,mul_sum]
  rw [sum_comm]

def meanLaw {I : Type} [Fintype I] (w : ℕ → Law I) (n : ℕ) (h : 0 < n) : Law I where
  p i := (∑ t ∈ range n, (w t).p i) / n
  pos i := div_nonneg (sum_nonneg fun t _ => (w t).pos _) (by positivity)
  mass := by
    rw [← sum_div,sum_comm]
    simp only [Law.mass,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact div_self (by positivity)

def average_purchase_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (w : ℕ → Law I) (q : I → Law A) (n : ℕ)
      (h : 0 < n) (S : Finset A),
    (n:ℝ)*mass (mix (meanLaw w n h) q) S =
      ∑ t ∈ range n, mass (mix (w t) q) S

theorem average_purchase : average_purchase_stmt := by
  intro A I _ _ w q n h S
  simp only [mass_mixture A I,meanLaw,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),sum_mul]

def resultAt {D : Arena} (P : Plan D) (m : D.Model) (t : ℕ) (i : D.Tape) :=
  let h := transcript (blind P) m i (negative D) t
  D.draw m i h (P.ask (D.coin i) h)

lemma add_one {D : Arena} (P : Plan D) (m : D.Model) (t : ℕ) (i : D.Tape) :
    collection P m (t+1) i = insert (resultAt P m t i) (collection P m t i) := by
  simp [collection,sample,seen,transcript,resultAt,report,blind]

def marginalHit {D : Arena} (P : Plan D) (m : D.Model) (t : ℕ) (S : Finset D.Action) :=
  prob (D.weight m) fun i => resultAt P m t i ∈ S

def visit_bound_stmt : Prop :=
  ∀ (D : Arena) (P : Plan D) (m : D.Model) (n : ℕ) (S : Finset D.Action),
    hit (D.weight m) (collection P m n) S ≤ ∑ t ∈ range n, marginalHit P m t S

theorem visit_bound : visit_bound_stmt := by
  intro D P m n S
  induction n with
  | zero => simp [hit,collection,sample,seen,transcript,prob,avg,bit]
  | succ t ih =>
    rw [sum_range_succ]
    apply le_trans _ (add_le_add ih (le_refl (marginalHit P m t S)))
    unfold marginalHit hit prob
    rw [← avg_add]
    apply avg_le
    intro i
    dsimp only
    rw [add_one]
    have e : (∃ a ∈ insert (resultAt P m t i) (collection P m t i), a ∈ S) ↔
        resultAt P m t i ∈ S ∨ ∃ a ∈ collection P m t i, a ∈ S := by simp
    rw [congrArg bit (propext e)]
    generalize (resultAt P m t i ∈ S) = X
    generalize (∃ a ∈ collection P m t i, a ∈ S) = Y
    by_cases hx : X <;> by_cases hy : Y <;> norm_num [bit,hx,hy]

def hull_floor_stmt : Prop :=
  ∀ (D : Arena) (I : Type) [Fintype I] (q : I → Law D.Action) (n : ℕ) (ε : ℝ)
    (P : Rule D) (m : D.Model) (w : ℕ → Law I),
    0 < n → 0 ≤ ε → uniformRisk P n (2*ε) →
    (∀ t < n, ∀ S, marginalHit (fictive P.toSampling) m t S = mass (mix (w t) q) S) →
    ∃ u : Law I, feasible (D.compare m) (mix u q) ε n

theorem hull_floor : hull_floor_stmt := by
  intro D I _ q n ε P m w h b risk marg
  refine ⟨meanLaw w n h,by exact_mod_cast h,(scales _ _ _ _ _).mpr ?_⟩
  intro S
  have p := no_margin_lower D n _ h (by positivity) P risk m S
  have v := visit_bound D (fictive P.toSampling) m n S
  have eq : (n:ℝ)*mass (mix (meanLaw w n h) q) S =
      ∑ t ∈ range n, marginalHit (fictive P.toSampling) m t S := by
    rw [average_purchase]
    exact sum_congr rfl fun i hi => (marg i (mem_range.mp hi) S).symm
  linarith

/- A chord argument proves the scale upper bound without a loss of ε
at the far endpoint. Independence is not needed. -/
def chord_stmt : Prop :=
  ∀ (u v t : ℝ) (n : ℕ), 0 ≤ v → v ≤ 1 → 0 ≤ t → t ≤ 1 →
    u = (1-t)+t*v → u^n ≤ 1-t+t*v^n

theorem chord : chord_stmt := by
  intro u v t n a b c d h
  have u₀ : 0 ≤ u := by nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = u^n*u := pow_succ _ _
      _ ≤ (1-t+t*v^n)*u := mul_le_mul_of_nonneg_right ih u₀
      _ ≤ _ := by
        have e := mul_nonneg (mul_nonneg c (sub_nonneg.mpr d)) (mul_nonneg
          (sub_nonneg.mpr b) (sub_nonneg.mpr (pow_le_one₀ a b (n:=n))))
        rw [h,pow_succ]
        nlinarith

def scale_envelope_stmt : Prop :=
  ∀ (r x y M α ε : ℝ) (n : ℕ),
    0 ≤ x → x ≤ 1 → r ≤ 1 → r ≤ ε+M*x → 0 ≤ α → α ≤ 1 →
    0 ≤ ε → ε < 1 → 1 ≤ M → M*y=1-ε →
    r-1+(1-α*x)^n ≤ max ε ((1-α*y)^n)

theorem scale_envelope : scale_envelope_stmt := by
  intro r x y M α ε n a b c d h k e l m g
  have yp : 0 < y := pos_of_mul_pos_right (g.symm ▸ sub_pos.mpr l : 0 < M*y) (by linarith)
  have ys : y ≤ 1 := by nlinarith
  have u : 0 ≤ 1-α*x := by nlinarith
  have v : 0 ≤ 1-α*y := by nlinarith
  have w : 1-α*y ≤ 1 := by nlinarith
  rcases le_total y x with f|f
  · have z := pow_le_pow_left₀ u (show 1-α*x ≤ 1-α*y by nlinarith) n
    exact le_trans (by linarith : r-1+(1-α*x)^n ≤ (1-α*y)^n) (le_max_right _ _)
  let t := x/y
  have tp : 0 ≤ t := div_nonneg a yp.le
  have ts : t ≤ 1 := (div_le_one yp).mpr f
  have xy : t*y = x := div_mul_cancel₀ _ yp.ne'
  have eq : 1-α*x = 1-t+t*(1-α*y) := by rw [← xy]; ring
  have z := chord _ _ _ n v w tp ts eq
  have i : M*x = t*(1-ε) := by rw [← xy,← g]; ring
  have j := mul_le_mul_of_nonneg_left (le_max_left ε ((1-α*y)^n)) (sub_nonneg.mpr ts)
  have o := mul_le_mul_of_nonneg_left (le_max_right ε ((1-α*y)^n)) tp
  linarith

def geometric_bound_stmt : Prop :=
  ∀ (x : ℝ) (n : ℕ), x ≤ 1 → (1-x)^n ≤ Real.exp (-(n:ℝ)*x)

theorem geometric_bound : geometric_bound_stmt := by
  intro x n h
  have u : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have v := pow_le_pow_left₀ (sub_nonneg.mpr h) u n
  rw [show -(n:ℝ)*x = n*(-x) by ring,Real.exp_nat_mul]
  exact v

def geometric_cost_stmt : Prop :=
  ∀ (y M α ε : ℝ) (n : ℕ), 0 ≤ α → α ≤ 1 → 0 < ε → ε < 1 → 1 ≤ M →
    M*y = 1-ε → M * Real.log (1/ε) ≤ α*n*(1-ε) → (1-α*y)^n ≤ ε

theorem geometric_cost : geometric_cost_stmt := by
  intro y M α ε n a b e l m g r
  have pos : 0 < M := by linarith
  have y₀ : 0 < y := pos_of_mul_pos_right (by linarith : 0 < M*y) pos.le
  have y₁ : y ≤ 1 := by nlinarith
  apply (geometric_bound _ n (show α*y ≤ 1 by nlinarith)).trans
  rw [← Real.exp_log e,Real.exp_le_exp]
  apply le_of_mul_le_mul_left _ pos
  rw [Real.log_div one_ne_zero e.ne',Real.log_one,← g] at r
  linarith

def miss {A I : Type} [Fintype I] (p : Law I) (R : ℕ → I → Finset A) (G : I → Prop)
    (S : Finset A) (t : ℕ) := prob p fun i => G i ∧ noHit S (R t i)

def miss_to_hit_stmt : Prop :=
  ∀ (A I : Type) [Fintype I] (p : Law I) (R : ℕ → I → Finset A) (G : I → Prop)
    (S : Finset A) (n : ℕ),
    1-hit p (R n) S ≤ 1-prob p G+miss p R G S n

theorem miss_to_hit : miss_to_hit_stmt := by
  intro A I _ p R G S n
  unfold hit miss
  rw [← prob_compl,← prob_compl]
  unfold prob
  rw [← avg_add]
  apply avg_le
  intro i
  have e : (¬ ∃ a ∈ R n i, a ∈ S) ↔ noHit S (R n i) := by simp [noHit]
  simp only [e,bit]
  split_ifs <;> norm_num
  tauto

def domination_stmt : Prop :=
  ∀ (z : ℕ → ℝ) (n : ℕ) (x : ℝ), x ≤ 1 → z 0 ≤ 1 →
    (∀ t < n, z (t+1) ≤ (1-x)*z t) → z n ≤ (1-x)^n

theorem domination : domination_stmt := by
  intro z n x b e f
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [pow_succ']
    exact (f n (by omega)).trans (mul_le_mul_of_nonneg_left
      (ih (fun t ht => f t (by omega))) (sub_nonneg.mpr b))

def stopped_steering_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (p : Law I) (π q : Law A)
    (R : ℕ → I → Finset A) (G : I → Prop) (ε δ M α : ℝ) (n : ℕ),
    0 ≤ ε → ε < 1 → 0 ≤ δ → 0 ≤ α → α ≤ 1 → feasible π q ε M →
    1-prob p G ≤ δ →
    (∀ (S : Finset A) (t : ℕ), t < n →
      miss p R G S (t+1) ≤ (1-α*mass q S)*miss p R G S t) →
    ∀ S, mass π S - hit p (R n) S ≤ δ+max ε ((1-α*((1-ε)/M))^n)

theorem stopped_steering : stopped_steering_stmt := by
  intro A I _ _ p π q R G ε δ M α n e l _ a b f high steer S
  obtain ⟨x,y⟩ := bounded_mass q S
  have w := domination (miss p R G S) n (α*mass q S) (by nlinarith)
    (event_bounds _ _).2 (steer S)
  have s := scale_envelope (mass π S) (mass q S) ((1-ε)/M) M α ε n
    x y (bounded_mass _ _).2 ((scales _ _ _ _ _).mp f.2 S) a b e l f.1
    (mul_div_cancel₀ _ (by linarith [f.1]))
  linarith [miss_to_hit A I p R G S n]

def discovery_tail_stmt : Prop :=
  ∀ (p : ℝ) (n m : ℕ), 0 ≤ p → p ≤ 1 →
    1-wins p n m ≤ (2:ℝ)^m * (1-p/2)^n

theorem discovery_tail : discovery_tail_stmt := by
  intro p n
  induction n with
  | zero =>
    intro m _ _
    cases m with
    | zero => norm_num [wins]
    | succ m =>
      simp only [wins,sub_zero,pow_zero,mul_one]
      exact one_le_pow₀ (by norm_num)
  | succ n ih =>
    intro m a b
    cases m with
    | zero =>
      have h : 0 ≤ 1-p/2 := by linarith
      rw [wins,sub_self]
      positivity
    | succ m =>
      have u := mul_le_mul_of_nonneg_left (ih (m+1) a b) (sub_nonneg.mpr b)
      have v := mul_le_mul_of_nonneg_left (ih m a b) a
      rw [wins,pow_succ,pow_succ]
      rw [pow_succ] at u
      linarith

def burn_in_stmt : Prop :=
  ∀ (p ε : ℝ) (n m : ℕ), 0 ≤ p → p ≤ 1 → 0 < ε →
    (m=0 ∨ 2*m+2*Real.log (1/ε) ≤ n*p) → 1-wins p n m ≤ ε

theorem burn_in : burn_in_stmt := by
  intro p ε n m a b e d
  rcases d with rfl|r
  · rw [wins,sub_self]
    exact e.le
  refine (discovery_tail p n m a b).trans ?_
  have h : (2:ℝ)^m ≤ Real.exp m := by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) m
    rwa [← Real.exp_nat_mul,mul_one] at t
  have g := geometric_bound (p/2) n (by linarith)
  apply (mul_le_mul h g (pow_nonneg (by linarith) n) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← Real.exp_log e,Real.exp_le_exp]
  rw [Real.log_div one_ne_zero e.ne',Real.log_one] at r
  linarith

def two_bills_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (p : Law I) (π q : Law A)
    (R : ℕ → I → Finset A) (G : I → Prop) (ε M y : ℝ) (n₀ n₁ m : ℕ),
    0 < ε → ε < 1 → feasible π q ε M → 0 ≤ y → y ≤ 1 →
    (m=0 ∨ 2*m+2*Real.log (1/ε) ≤ n₀*y) → 2*M*Real.log (1/ε) ≤ n₁*(1-ε) →
    wins y n₀ m ≤ prob p G →
    (∀ (S : Finset A) (t : ℕ), t < n₁ →
      miss p R G S (t+1) ≤ (1-(1/2)*mass q S)*miss p R G S t) →
    ∀ (r : A → ℝ) (b : I → A), (∀ x, r x ∈ Set.Icc (-1:ℝ) 1) →
    chooses (R n₁) r b → avg π r - avg p (fun i => r (b i)) ≤ 4*ε

theorem two_bills : two_bills_stmt := by
  intro A I _ _ p π q R G ε M y n₀ n₁ m e l f a b u v hitG step
  have i := burn_in y ε n₀ m a b e u
  have j := geometric_cost ((1-ε)/M) M (1/2) ε n₁ (by norm_num) (by norm_num) e l f.1
    (mul_div_cancel₀ _ (by linarith [f.1])) (by linarith)
  apply utility_bound A I p π (R n₁) _ (by positivity)
  intro S
  have h := stopped_steering A I p π q R G ε ε M (1/2) n₁ e.le l e.le
    (by norm_num) (by norm_num) f (by linarith) step S
  rw [max_eq_left j] at h
  linarith

/- Deterministic history design. Use affinity in place of a limiting
type argument. The greedy choice has a finite length guarantee. -/
def affinity {A : Type} [Fintype A] (p q : Law A) :=
  ∑ x, Real.sqrt (p.p x) * Real.sqrt (q.p x)

def affinity_strict_stmt : Prop :=
  ∀ (A : Type) [Fintype A] (p q : Law A), (∃ x, p.p x ≠ q.p x) →
    0 ≤ affinity p q ∧ affinity p q < 1

theorem affinity_strict : affinity_strict_stmt := by
  intro A _ p q h
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
  let d (x : A) := (Real.sqrt (p.p x)-Real.sqrt (q.p x))^2
  obtain ⟨a,e⟩ := h
  have ne : Real.sqrt (p.p a) ≠ Real.sqrt (q.p a) := by
    intro b
    apply e
    calc
      _ = (Real.sqrt (p.p a))^2 := (Real.sq_sqrt (p.pos a)).symm
      _ = _ := by rw [b,Real.sq_sqrt (q.pos a)]
  have pos : 0 < ∑ x, d x :=
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)).trans_le
      (single_le_sum (f:=d) (fun x _ => sq_nonneg _) (mem_univ a))
  have eq : ∑ x, d x = 2 - 2*affinity p q := by
    rw [affinity,show (2:ℝ) = (∑ x, p.p x) + ∑ x, q.p x by rw [p.mass,q.mass]; norm_num]
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold d
    rw [sum_add_distrib,p.mass,q.mass]
    nlinarith [Real.sq_sqrt (p.pos x),Real.sq_sqrt (q.pos x)]
  linarith

def altRoot {I : Type} [Fintype I] (j : I) (v : I → ℝ) :=
  ∑ i ∈ univ.erase j, Real.sqrt (v i)

def updateW {A I : Type} [Fintype A] (q : I → Law A) (v : I → ℝ) (x : A) (i : I) :=
  v i * (q i).p x

def steering_step_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (q : I → Law A)
    (j : I) (v : I → ℝ) (ρ : ℝ), (∀ i, 0 ≤ v i) →
    (∀ i, i ≠ j → affinity (q j) (q i) ≤ ρ) →
    ∃ x, 0 < (q j).p x ∧ altRoot j (updateW q v x) ≤
      ρ * altRoot j v * Real.sqrt ((q j).p x)

theorem steering_step : steering_step_stmt := by
  intro A I _ _ q j v ρ pos b
  have e : (∑ x, Real.sqrt ((q j).p x) * altRoot j (updateW q v x)) ≤ ρ*altRoot j v := by
    unfold altRoot
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (b i (mem_erase.mp hi).1) (Real.sqrt_nonneg (v i)))
    rw [affinity,sum_mul]
    apply le_of_eq
    refine sum_congr rfl fun x _ => ?_
    rw [updateW,Real.sqrt_mul (pos i)]
    ring
  obtain ⟨a,g⟩ : ∃ a, 0 < (q j).p a := by
    by_contra! n
    have z := sum_nonpos (s:=univ) (fun x _ => n x)
    rw [(q j).mass] at z
    norm_num at z
  by_contra! h
  have step (x : A) (hx : 0 < (q j).p x) : ρ*altRoot j v*(q j).p x <
      Real.sqrt ((q j).p x) * altRoot j (updateW q v x) := by
    have z := mul_lt_mul_of_pos_left (h x hx) (Real.sqrt_pos.mpr hx)
    apply lt_of_eq_of_lt _ z
    linear_combination -(ρ * altRoot j v) * Real.sq_sqrt ((q j).pos x)
  have lt : (∑ x, ρ*altRoot j v*(q j).p x) <
      ∑ x, Real.sqrt ((q j).p x)*altRoot j (updateW q v x) := by
    apply sum_lt_sum _ ⟨a,mem_univ _,step a g⟩
    intro x _
    rcases ((q j).pos x).eq_or_lt with t|t
    · simp [← t]
    exact (step x t).le
  rw [← mul_sum,(q j).mass,mul_one] at lt
  exact e.not_gt lt

def promptWeight {A I : Type} [Fintype A] (q : I → Law A) (v : I → ℝ) :
    List A → I → ℝ
  | [] => v
  | x::xs => updateW q (promptWeight q v xs) x

lemma prompt_pos {A I : Type} [Fintype A] (q : I → Law A) (v : I → ℝ)
    (h : ∀ i, 0 ≤ v i) (s : List A) (i : I) : 0 ≤ promptWeight q v s i := by
  induction s with
  | nil => exact h i
  | cons x _ ih => exact mul_nonneg ih ((q i).pos x)

def greedy_prompt_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (q : I → Law A)
    (j : I) (v : I → ℝ) (ρ : ℝ), (∀ i, 0 ≤ v i) → 0 < v j → 0 ≤ ρ →
    (∀ i, i ≠ j → affinity (q j) (q i) ≤ ρ) →
    ∀ n : ℕ, ∃ s : List A, s.length = n ∧ 0 < promptWeight q v s j ∧
      altRoot j (promptWeight q v s) ≤
        (ρ^n*altRoot j v/Real.sqrt (v j)) * Real.sqrt (promptWeight q v s j)

theorem greedy_prompt : greedy_prompt_stmt := by
  intro A I _ _ q j v ρ pos h e b n
  induction n with
  | zero =>
    refine ⟨[],rfl,h,?_⟩
    rw [promptWeight,pow_zero,one_mul,div_mul_cancel₀ _ (Real.sqrt_pos.mpr h).ne']
  | succ n ih =>
    obtain ⟨s,l,t,d⟩ := ih
    obtain ⟨x,z,a⟩ := steering_step A I q j _ ρ (prompt_pos q v pos s) b
    refine ⟨x::s,by simp [l],mul_pos t z,?_⟩
    rw [promptWeight]
    refine a.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d e) (Real.sqrt_nonneg _))
    rw [updateW,Real.sqrt_mul t.le,pow_succ]
    exact le_of_eq (by ring)

def alt_bound_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (j : I) (v : I → ℝ), (∀ i, 0 ≤ v i) →
    (∑ i ∈ univ.erase j, v i) ≤ altRoot j v ^ 2

theorem alt_bound : alt_bound_stmt := by
  intro I _ j v h
  have b (i : I) (hi : i ∈ univ.erase j) : Real.sqrt (v i) ≤ altRoot j v :=
    single_le_sum (f:=fun x => Real.sqrt (v x)) (fun _ _ => Real.sqrt_nonneg _) hi
  rw [sq]
  conv_rhs =>
    lhs
    unfold altRoot
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  exact le_trans (by rw [← sq,Real.sq_sqrt (h i)]) (mul_le_mul_of_nonneg_left
    (b i hi) (Real.sqrt_nonneg (v i)))

def prompt_certificate_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (q : I → Law A)
    (j : I) (v : I → ℝ) (ρ : ℝ), (∀ i, 0 ≤ v i) → 0 < v j → 0 ≤ ρ →
    (∀ i, i ≠ j → affinity (q j) (q i) ≤ ρ) →
    ∀ n : ℕ, ∃ s : List A, s.length = n ∧ 0 < promptWeight q v s j ∧
      (∑ i ∈ univ.erase j, promptWeight q v s i) ≤
        (ρ^n*altRoot j v/Real.sqrt (v j))^2 * promptWeight q v s j

theorem prompt_certificate : prompt_certificate_stmt := by
  intro A I _ _ q j v ρ pos h e b n
  obtain ⟨s,l,t,d⟩ := greedy_prompt A I q j v ρ pos h e b n
  refine ⟨s,l,t,(alt_bound I j _ (prompt_pos _ _ pos _)).trans ?_⟩
  have a : 0 ≤ altRoot j (promptWeight q v s) :=
    sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have f := pow_le_pow_left₀ a d 2
  rwa [mul_pow,Real.sq_sqrt t.le] at f

def predictive {A I : Type} [Fintype A] [Fintype I] (q : I → Law A)
    (v : I → ℝ) (S : Finset A) :=
  (∑ i, v i * mass (q i) S)/(∑ i, v i)

def posterior_control_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (q : I → Law A)
    (j : I) (v : I → ℝ) (d : ℝ), (∀ i, 0 ≤ v i) → 0 < v j → 0 ≤ d →
    (∑ i ∈ univ.erase j, v i) ≤ d*v j →
    ∀ S, mass (q j) S / (1+d) ≤ predictive q v S ∧
      |predictive q v S - mass (q j) S| ≤ d/(1+d)

theorem posterior_control : posterior_control_stmt := by
  intro A I _ _ q j v d h p b a S
  let T := univ.erase j
  let r := mass (q j) S
  let w := ∑ i ∈ T, v i
  let f := ∑ i ∈ T, v i*mass (q i) S
  have n : 0 ≤ w := sum_nonneg fun _ _ => h _
  have y : 0 ≤ f := sum_nonneg fun i _ => mul_nonneg (h i) (bounded_mass _ _).1
  have z : f ≤ w := sum_le_sum fun i _ => mul_le_of_le_one_right (h i) (bounded_mass _ _).2
  have a' : w ≤ d*v j := a
  have c : 0 ≤ r := (bounded_mass _ _).1
  have t : r ≤ 1 := (bounded_mass _ _).2
  have v' : 0 < w+v j := by positivity
  have d' : 0 < 1+d := by positivity
  have e : predictive q v S = (f+v j*r)/(w+v j) := by
    unfold predictive
    rw [← sum_erase_add _ v (mem_univ j),
      ← sum_erase_add _ (fun i => v i * mass (q i) S) (mem_univ j)]
  rw [e]
  change r/(1+d) ≤ _ ∧ |(f+v j*r)/(w+v j)-r| ≤ _
  constructor
  · rw [div_le_div_iff₀ d' v']
    nlinarith [mul_nonneg c (sub_nonneg.mpr a'),mul_nonneg b y]
  rw [div_sub' v'.ne',abs_div,abs_of_pos v',div_le_div_iff₀ v' d']
  have l : |f+v j*r-(w+v j)*r| ≤ w := by
    rw [abs_le]
    constructor <;> nlinarith
  exact (mul_le_mul_of_nonneg_right l d'.le).trans (by nlinarith)

def design_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (q : I → Law A)
    (j : I) (v : I → ℝ), (∀ i, 0 ≤ v i) → 0 < v j →
    (∀ i, i ≠ j → ∃ x, (q j).p x ≠ (q i).p x) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ s : List A,
      s.length = n ∧ 0 < promptWeight q v s j ∧
      ∀ S, |predictive q (promptWeight q v s) S - mass (q j) S| < ε

theorem design : design_stmt := by
  intro A I _ _ q j v pos h sep ε e
  let g (i : I) := if i=j then (0:ℝ) else affinity (q j) (q i)
  obtain ⟨k,_,m⟩ := exists_max_image univ g ⟨j,mem_univ _⟩
  have a : 0 ≤ g k := by simpa [g] using m j (mem_univ _)
  have b : g k < 1 := by
    by_cases u : k=j
    · simp [g,u]
    simpa [g,u] using (affinity_strict _ _ _ (sep k u)).2
  have f (i : I) (u : i ≠ j) : affinity (q j) (q i) ≤ g k := by
    simpa [g,u] using m i (mem_univ _)
  have l : Tendsto (fun n : ℕ => (g k^n * altRoot j v/Real.sqrt (v j))^2) atTop
      (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one a b).mul_const
      (altRoot j v)).div_const (Real.sqrt (v j))).pow 2
  filter_upwards [l.eventually (gt_mem_nhds e)] with n t
  obtain ⟨s,u,w,z⟩ := prompt_certificate A I q j v (g k) pos h a f n
  refine ⟨s,u,w,fun S => ?_⟩
  have d := posterior_control A I q j _ _ (prompt_pos q v pos s) w (sq_nonneg _) z S
  exact d.2.trans_lt ((div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg (g k^n * altRoot j v/Real.sqrt (v j))])).trans_lt t)

def odds_decay_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (q : I → Law A)
    (j : I) (v : I → ℝ) (s : List A) (β : ℝ),
    (∀ i, 0 ≤ v i) → 0 < v j → 0 ≤ β →
    (∀ x ∈ s, 0 < (q j).p x ∧ ∀ i, i ≠ j → (q i).p x ≤ β*(q j).p x) →
    0 < promptWeight q v s j ∧
    (∑ i ∈ univ.erase j, promptWeight q v s i) ≤
      (β^s.length*(∑ i ∈ univ.erase j, v i)/v j) * promptWeight q v s j

theorem odds_decay : odds_decay_stmt := by
  intro A I _ _ q j v s β pos h b g
  induction s with
  | nil =>
    refine ⟨h,?_⟩
    simp only [List.length_nil,promptWeight,pow_zero,one_mul,div_mul_cancel₀ _ h.ne',le_refl]
  | cons x s ih =>
    obtain ⟨p,u⟩ := ih (fun y hy => g y (List.mem_cons_of_mem _ hy))
    obtain ⟨t,m⟩ := g x (by simp)
    rw [promptWeight,List.length_cons]
    refine ⟨mul_pos p t,?_⟩
    calc
      _ ≤ ∑ i ∈ univ.erase j, promptWeight q v s i * (β*(q j).p x) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (m i (mem_erase.mp hi).1)
          (prompt_pos q v pos s i)
      _ ≤ _ := by
        rw [← sum_mul]
        apply (mul_le_mul_of_nonneg_right u (mul_nonneg b t.le)).trans
        rw [pow_succ,updateW]
        exact le_of_eq (by ring)

def after_threshold_stmt : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] (q : I → Law A)
    (j : I) (w : Law I) (s : List A) (Δ : ℝ),
    0 < w.p j → 0 < Δ → 1-w.p j ≤ Real.exp (s.length*Δ)*w.p j →
    (∀ x ∈ s, 0 < (q j).p x ∧ ∀ i, i ≠ j → (q i).p x ≤ Real.exp (-Δ)*(q j).p x) →
    ∀ S, (1/2)*mass (q j) S ≤ predictive q (promptWeight q w.p s) S

theorem after_threshold : after_threshold_stmt := by
  intro A I _ _ q j w s Δ h _ b fav S
  obtain ⟨t,a⟩ := odds_decay A I q j w.p s _ w.pos h (Real.exp_pos _).le fav
  have u : (Real.exp (-Δ)^s.length*(∑ i ∈ univ.erase j, w.p i)/w.p j) ≤ 1 := by
    rw [div_le_one h,← Real.exp_nat_mul,mul_neg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have e := sum_erase_add univ w.p (mem_univ j)
    rw [w.mass] at e
    linarith
  have m := posterior_control A I q j _ 1 (prompt_pos _ _ w.pos s) t zero_le_one
    (a.trans (mul_le_mul_of_nonneg_right u t.le)) S
  convert m.1 using 1
  ring

def sample_built_obstruction_stmt : Prop :=
  ∀ (v u w r : ℝ) (k : ℕ), 0 ≤ u → u < v → v < 1 → 0 < w → w < 1 →
    r = w*v+(1-w)*u →
    (w*(1-v)^k*v+(1-w)*(1-u)^k*u)/(w*(1-v)^k+(1-w)*(1-u)^k) ≤ r

theorem sample_built_obstruction : sample_built_obstruction_stmt := by
  intro v u w r k _ e a b d l
  have x := sub_pos.mpr a
  have y := sub_pos.mpr d
  have eu := sub_pos.mpr (e.trans a)
  have z := pow_le_pow_left₀ x.le (sub_le_sub_left e.le (1:ℝ)) k
  rw [l,div_le_iff₀ (by positivity : 0 < w*(1-v)^k+(1-w)*(1-u)^k)]
  have t := mul_nonneg (mul_nonneg (mul_nonneg b.le y.le) (sub_nonneg.mpr e.le))
    (sub_nonneg.mpr z)
  linarith

/- One accepted decoy. The probability of not seeing the goal admits
a direct real-variable proof of the full leading coefficient. -/
structure Ladder where
  hold : ℕ → ℝ
  climb : ℕ → ℝ
  base : ∀ j, 0 ≤ hold j
  up : ∀ j, 0 < climb j
  total : ∀ j, hold j + climb j ≤ 1

def survives (L : Ladder) (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => L.hold j * survives L j n + L.climb j * survives L (j+1) n

def survival_bounds_stmt : Prop :=
  ∀ (L : Ladder) (n j : ℕ), 0 < survives L j n ∧ survives L j n ≤ 1 ∧
    survives L j (n+1) ≤ survives L j n

theorem survival_bounds : survival_bounds_stmt := by
  intro L n
  induction n with
  | zero =>
    intro j
    simp [survives,L.total j]
  | succ n ih =>
    intro j
    obtain ⟨a,b,c⟩ := ih j
    obtain ⟨d,e,f⟩ := ih (j+1)
    have q := L.base j
    have h := L.up j
    refine ⟨?_,c.trans b,?_⟩
    · rw [survives]; positivity
    conv_lhs => rw [survives]
    conv_rhs => rw [survives]
    exact add_le_add (mul_le_mul_of_nonneg_left c q) (mul_le_mul_of_nonneg_left f h.le)

def bin (d n : ℕ) : ℝ := (n+d).choose d
def growth (d n : ℕ) : ℝ := 1+(d:ℝ)*(1/(n+1:ℝ))
def profile (R : ℝ) (d n : ℕ) := R^n * bin d n

def multiplicity_stmt : Prop :=
  ∀ (d n : ℕ),
    1 ≤ bin d n ∧ n+1 ≤ bin (d+1) n ∧
    bin (d+1) (n+1) = bin (d+1) n + bin d (n+1) ∧
    bin d (n+1) = growth d n * bin d n

theorem multiplicity : multiplicity_stmt := by
  intro d n
  have b (d n : ℕ) : (1:ℝ) ≤ bin d n := by
    unfold bin
    exact_mod_cast (show 1 ≤ (n+d).choose d from Nat.choose_pos (by omega))
  have p (n : ℕ) : bin (d+1) (n+1) = bin (d+1) n + bin d (n+1) := by
    unfold bin
    rw [show n+1+(d+1)=n+(d+1)+1 by omega,Nat.choose_succ_succ',Nat.cast_add,
      show n+1+d=n+(d+1) by omega,add_comm (_:ℝ)]
  refine ⟨b d n,?_,p n,?_⟩
  · induction n with
    | zero => simpa using b (d+1) 0
    | succ n ih =>
      rw [Nat.cast_succ,p]
      linarith [b d (n+1)]
  have m := Nat.succ_mul_choose_eq (n+d) n
  rw [Nat.choose_symm_of_eq_add (show n+d=n+d by rfl),
    Nat.choose_symm_of_eq_add (show (n+d).succ=n.succ+d by omega)] at m
  have h : ((n:ℝ)+d+1)*bin d n = bin d (n+1)*(n+1:ℝ) := by
    unfold bin
    rw [show n+1+d = (n+d).succ by omega]
    exact_mod_cast m
  rw [growth]
  field_simp
  linarith

lemma bin_pos (d n : ℕ) : 0 < bin d n := lt_of_lt_of_le zero_lt_one (multiplicity d n).1

lemma prof_pos {R : ℝ} (p : 0 < R) (d n : ℕ) : 0 < profile R d n :=
  mul_pos (pow_pos p n) (bin_pos d n)

lemma growth_limit (d : ℕ) : Tendsto (growth d) atTop (𝓝 1) := by
  unfold growth
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (d:ℝ)).const_add 1)

def leading (L : Ladder) (j : ℕ) (R : ℝ) (d : ℕ) (c : ℝ) :=
  0 < R ∧ 0 < c ∧ Tendsto (fun n => survives L j n / profile R d n) atTop (𝓝 c)

def geometric_comparison_stmt : Prop :=
  ∀ (x H : ℕ → ℝ) (r c : ℝ),
    0 ≤ r → (∀ n, 0 < H n) →
    (∀ N, Tendsto (fun n => r^n/H (n+N)) atTop (𝓝 0)) →
    (∀ᶠ n in atTop, r*H n < H (n+1)) →
    Tendsto (fun n => (x (n+1)-r*x n)/(H (n+1)-r*H n)) atTop (𝓝 c) →
    Tendsto (fun n => x n/H n) atTop (𝓝 c)

theorem geometric_comparison : geometric_comparison_stmt := by
  intro x H r c a h decay pos l
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨N,t⟩ := eventually_atTop.1
    (pos.and (Metric.tendsto_nhds.mp l (ε/2) (by positivity)))
  let D (n : ℕ) := x n-H n*c
  have step (n : ℕ) (g : N ≤ n) :
      |D (n+1)-r*D n| ≤ (ε/2)*(H (n+1)-r*H n) := by
    obtain ⟨p,b⟩ := t n g
    have z := sub_pos.mpr p
    rw [Real.dist_eq,div_sub' z.ne',abs_div,abs_of_pos z,div_lt_iff₀ z] at b
    unfold D
    rw [show x (n+1) - H (n+1)*c - r*(x n - H n*c) =
      (x (n+1)-r*x n) - (H (n+1)-r*H n)*c by ring]
    exact b.le
  have ctl (n : ℕ) :
      |D (n+N)| ≤ (ε/2)*H (n+N)+r^n*|D N| := by
    induction n with
    | zero =>
      simp only [zero_add,pow_zero,one_mul]
      linarith [mul_pos (by positivity : 0 < ε/2) (h N)]
    | succ n ih =>
      rw [Nat.succ_add,pow_succ]
      have v := mul_le_mul_of_nonneg_left ih a
      have b := abs_add_le (D (n+N+1)-r*D (n+N)) (r*D (n+N))
      rw [sub_add_cancel,abs_mul,abs_of_nonneg a] at b
      linarith [step (n+N) (by omega)]
  have p : Tendsto (fun n => r^n/H (n+N)*|D N|) atTop (𝓝 0) := by
    simpa using (decay N).mul_const |D N|
  obtain ⟨K,tK⟩ := eventually_atTop.1 (p.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
  filter_upwards [eventually_ge_atTop (K+N)] with m hm
  obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le (show N ≤ m by omega)
  rw [Nat.add_comm] at en
  subst m
  have b : r^n/H (n+N)*|D N| < ε/2 := tK n (by omega)
  rw [div_mul_eq_mul_div,div_lt_iff₀ (h _)] at b
  rw [Real.dist_eq,div_sub' (h _).ne',abs_div,abs_of_pos (h _),div_lt_iff₀ (h _)]
  exact (ctl n).trans_lt (by linarith)

def smaller_memory_stmt : Prop :=
  ∀ (r R : ℝ) (d : ℕ), 0 ≤ r → r < R →
    ∀ N, Tendsto (fun n => r^n/profile R d (n+N)) atTop (𝓝 0)

theorem smaller_memory : smaller_memory_stmt := by
  intro r R d a b N
  have p := a.trans_lt b
  have l : Tendsto (fun n : ℕ => (r/R)^n/R^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg a p.le)
      ((div_lt_one p).mpr b)).div_const (R^N)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
  · exact fun n => div_nonneg (by positivity) (prof_pos p _ _).le
  intro n
  dsimp only
  rw [profile,div_pow,div_div, pow_add]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) (multiplicity d (n+N)).1)

def tied_memory_stmt : Prop :=
  ∀ (R : ℝ) (d : ℕ), 0 < R →
    ∀ N, Tendsto (fun n => R^n/profile R (d+1) (n+N)) atTop (𝓝 0)

theorem tied_memory : tied_memory_stmt := by
  intro R d p N
  have l : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)/R^N) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (R^N)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
  · exact fun n => div_nonneg (by positivity) (prof_pos p _ _).le
  intro n
  have w : (n:ℝ)+1 ≤ bin (d+1) (n+N) := by
    have z := (multiplicity d (n+N)).2.1
    push_cast at z
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  dsimp only
  rw [profile,pow_add,div_div,div_le_div_iff₀
    (mul_pos (by positivity) (bin_pos _ _)) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ R^n * R^N by positivity) (sub_nonneg.mpr w)]

lemma prof_step (R : ℝ) (d n : ℕ) :
    profile R d (n+1) = (R * growth d n) * profile R d n := by
  rw [profile,profile,pow_succ,(multiplicity d n).2.2.2]
  ring

def absorb_level_stmt : Prop :=
  ∀ (L : Ladder) (j d e : ℕ) (R C D : ℝ) (factor : ℕ → ℝ),
    leading L (j+1) R d C → 0 < D → Tendsto factor atTop (𝓝 D) →
    (∀ n, profile R e (n+1)-L.hold j*profile R e n = factor n*profile R d n) →
    (∀ N, Tendsto (fun n => (L.hold j)^n/profile R e (n+N)) atTop (𝓝 0)) →
    leading L j R e (L.climb j*C/D)

theorem absorb_level : absorb_level_stmt := by
  intro L j d e R C D factor a b l step decay
  obtain ⟨p,c,h⟩ := a
  have u := L.up j
  refine ⟨p,by positivity,?_⟩
  apply geometric_comparison (survives L j) (profile R e) (L.hold j) _ (L.base j)
    (prof_pos p e) decay
  · filter_upwards [l.eventually (lt_mem_nhds b)] with n t
    exact sub_pos.mp (by rw [step]; exact mul_pos t (prof_pos p _ _))
  apply ((h.const_mul (L.climb j)).div l b.ne').congr'
  filter_upwards with n
  simp only [Pi.div_apply]
  rw [survives,add_sub_cancel_left,step,← div_div]
  ring

def easy_level_stmt : Prop :=
  ∀ (L : Ladder) (j d : ℕ) (R C : ℝ),
    leading L (j+1) R d C → L.hold j < R →
    leading L j R d (L.climb j*C/(R-L.hold j))

theorem easy_level : easy_level_stmt := by
  intro L j d R C a b
  refine absorb_level L j d d R C (R-L.hold j) (fun n => R*growth d n-L.hold j)
    a (sub_pos.mpr b) ?_ ?_ (smaller_memory _ _ d (L.base j) b)
  · simpa using (((growth_limit d).const_mul R).sub_const (L.hold j))
  intro n
  rw [prof_step]
  ring

def tied_level_stmt : Prop :=
  ∀ (L : Ladder) (j d : ℕ) (R C : ℝ),
    leading L (j+1) R d C → L.hold j = R →
    leading L j R (d+1) (L.climb j*C/R)

theorem tied_level : tied_level_stmt := by
  intro L j d R C a b
  apply absorb_level L j d (d+1) R C R (fun n => R*growth d n) a a.1
  · simpa using (growth_limit d).const_mul R
  · intro n
    rw [profile,profile,profile,b,pow_succ,(multiplicity d n).2.2.1,
      (multiplicity d n).2.2.2]
    ring
  rw [b]
  exact tied_memory _ _ a.1

def survival_ratio_stmt : Prop :=
  ∀ (L : Ladder) (j d : ℕ) (R C : ℝ), leading L j R d C →
    Tendsto (fun n => survives L j (n+1)/survives L j n) atTop (𝓝 R)

theorem survival_ratio : survival_ratio_stmt := by
  intro L j d R C a
  obtain ⟨p,b,l⟩ := a
  have t := (((tendsto_add_atTop_iff_nat 1).mpr l).div l b.ne').mul
    ((growth_limit d).const_mul R)
  rw [div_self b.ne',one_mul,mul_one] at t
  apply t.congr'
  filter_upwards with n
  simp only [Pi.div_apply]
  rw [prof_step]
  have i := prof_pos p d n
  have z : 0 < growth d n := by unfold growth; positivity
  have h := (survival_bounds L n j).1
  field_simp

def dominant_level_stmt : Prop :=
  ∀ (L : Ladder) (j d : ℕ) (R C : ℝ), leading L (j+1) R d C → R < L.hold j →
    let r := L.hold j
    let b := fun n => survives L (j+1) n / r^n
    Summable b ∧ leading L j r 0 (1+(L.climb j/r)*∑' n, b n)

theorem dominant_level : dominant_level_stmt := by
  intro L j d R C a h r b
  have p : 0 < r := a.1.trans h
  have pos (n : ℕ) : 0 < b n := div_pos (survival_bounds _ _ _).1 (pow_pos p _)
  have s : Summable b := by
    apply summable_of_ratio_test_tendsto_lt_one ((div_lt_one p).mpr h)
      (Eventually.of_forall fun n => (pos n).ne')
    apply ((survival_ratio _ _ _ _ _ a).div_const r).congr'
    filter_upwards with n
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pos _),abs_of_pos (pos _)]
    unfold b
    have z := (survival_bounds L n (j+1)).1
    rw [pow_succ]
    field_simp
  have eq (n : ℕ) : survives L j n / profile r 0 n =
      1+(L.climb j/r)*∑ k ∈ range n, b k := by
    induction n with
    | zero => simp [survives,profile,bin]
    | succ n ih =>
      simp only [profile,bin,Nat.choose_zero_right,Nat.cast_one,mul_one] at ih ⊢
      rw [sum_range_succ,mul_add,← add_assoc,← ih,survives]
      change (r*survives L j n + L.climb j*survives L (j+1) n)/r^(n+1) = _
      unfold b
      rw [pow_succ]
      field_simp
  have u := L.up j
  have v : 0 ≤ ∑' n, b n := tsum_nonneg (fun n => (pos n).le)
  refine ⟨s,p,by positivity,?_⟩
  exact ((s.hasSum.tendsto_sum_nat.const_mul (L.climb j/r)).const_add 1).congr'
    (Eventually.of_forall fun n => (eq n).symm)

def pass_level_stmt : Prop :=
  ∀ (L : Ladder) (j d : ℕ) (R C : ℝ), leading L (j+1) R d C →
    ∃ c, leading L j (max (L.hold j) R)
      (if L.hold j = R then d+1 else if L.hold j < R then d else 0) c

theorem pass_level : pass_level_stmt := by
  intro L j d R C a
  rcases lt_trichotomy (L.hold j) R with t|t|t
  · rw [if_neg t.ne,if_pos t,max_eq_right t.le]
    exact ⟨_,easy_level L j d _ _ a t⟩
  · rw [if_pos t,max_eq_right t.le]
    exact ⟨_,tied_level L j d _ _ a t⟩
  rw [if_neg t.ne',if_neg (not_lt.mpr t.le),max_eq_left t.le]
  exact ⟨_,(dominant_level L j d R C a t).2⟩

/- Successive differences in time cancel the limiting eigenmode.
This avoids complex continuation of the generating function. -/
def level (L : Ladder) (s : ℝ) (j n : ℕ) := survives L j n / s^n

lemma level_step (L : Ladder) (s : ℝ) (j n : ℕ) :
    level L s j (n+1) =
      (L.hold j*level L s j n+L.climb j*level L s (j+1) n)/s := by
  unfold level
  rw [survives,pow_succ,← div_div,add_div,mul_div_assoc,mul_div_assoc]
def temporal_difference_stmt : Prop :=
  ∀ (L : Ladder) (s θ δ A : ℝ) (J : ℕ), 0 < s → 0 ≤ θ → 0 ≤ δ → 0 ≤ A →
    (∀ j ≥ J, L.hold j + θ*L.climb j ≤ s*δ ∧
      |L.hold j + L.climb j - s| ≤ s*A*θ^j) →
    ∀ (n j : ℕ), J ≤ j →
      dist (level L s j n) (level L s j (n+1)) ≤ A*θ^j*δ^n

theorem temporal_difference : temporal_difference_stmt := by
  intro L s θ δ A J p a b c bounds n
  induction n with
  | zero =>
    intro j h
    have z := (bounds j h).2
    rw [Real.dist_eq,abs_sub_comm,pow_zero,mul_one]
    simp only [level,survives,mul_one,Nat.zero_add,pow_one,pow_zero,div_one]
    rw [div_sub' p.ne',mul_one,abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith
  | succ n ih =>
    intro j h
    have f := ih j h
    have t := ih (j+1) (by omega)
    rw [Real.dist_eq] at f t ⊢
    conv_lhs =>
      arg 1
      lhs
      rw [level_step]
    conv_lhs =>
      arg 1
      rhs
      rw [level_step]
    let r := L.hold j
    let u := L.climb j
    let x := level L s j n-level L s j (n+1)
    let y := level L s (j+1) n-level L s (j+1) (n+1)
    rw [← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p]
    have eq : (L.hold j*level L s j n+L.climb j*level L s (j+1) n) -
        (L.hold j*level L s j (n+1)+L.climb j*level L s (j+1) (n+1)) = r*x+u*y := by
      unfold r u x y; ring
    rw [eq]
    have r₀ : 0 ≤ r := L.base _
    have u₀ : 0 ≤ u := (L.up _).le
    have m := abs_add_le (r*x) (u*y)
    rw [abs_mul,abs_mul,abs_of_nonneg r₀,abs_of_nonneg u₀] at m
    apply m.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left f r₀) (mul_le_mul_of_nonneg_left t u₀)).trans
    rw [pow_succ,pow_succ]
    have l : r+θ*u ≤ s*δ := (bounds j h).1
    linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ A*θ^j*δ^n by positivity)]

def tail_convergence_stmt : Prop :=
  ∀ (L : Ladder) (s θ δ A : ℝ) (J : ℕ), 0 < s → 0 ≤ θ → 0 ≤ δ → δ < 1 → 0 ≤ A →
    (∀ j ≥ J, L.hold j + θ*L.climb j ≤ s*δ ∧
      |L.hold j + L.climb j - s| ≤ s*A*θ^j) → A*θ^J < 1-δ →
    ∃ C, leading L J s 0 C ∧ |1-C| ≤ A*θ^J/(1-δ) ∧
      ∀ n, |level L s J n-C| ≤ A*θ^J*δ^n/(1-δ)

theorem tail_convergence : tail_convergence_stmt := by
  intro L s θ δ A J p a b d c bounds g
  have ctl (n : ℕ) := temporal_difference L s θ δ A J p a b c bounds n J le_rfl
  obtain ⟨C,t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric δ _ d ctl)
  have e := dist_le_of_le_geometric_of_tendsto₀ δ _ d ctl t
  simp only [Real.dist_eq,level,survives,pow_zero,div_one] at e
  have w := (div_lt_one (sub_pos.mpr d)).mpr g
  have pos : 0 < C := by linarith [le_abs_self (1-C)]
  refine ⟨C,⟨p,pos,?_⟩,e,?_⟩
  · simpa [level,profile,bin] using t
  intro n
  simpa [Real.dist_eq] using dist_le_of_le_geometric_of_tendsto δ _ d ctl t n

def regular_tail (L : Ladder) (s : ℝ) : Prop :=
  0 < s ∧ ∃ θ A b : ℝ, 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ A ∧ 0 < b ∧
    ∀ j, b ≤ L.climb j ∧ |L.hold j+L.climb j-s| ≤ s*A*θ^j

def start_tail_stmt : Prop :=
  ∀ (L : Ladder) (s : ℝ), regular_tail L s →
    ∃ J, (∀ j ≥ J, L.hold j < s) ∧ ∃ C, leading L J s 0 C

theorem start_tail : start_tail_stmt := by
  intro L s h
  obtain ⟨p,θ,A,b,a,c,d,e,g⟩ := h
  let δ := max 0 (1-(1-θ)*b/(2*s))
  have l : 0 ≤ δ := le_max_left _ _
  have z : δ < 1 := max_lt zero_lt_one
    (sub_lt_self _ (div_pos (mul_pos (sub_pos.mpr c) e) (by positivity)))
  have v : s*(1-δ) ≤ (1-θ)*b/2 := by
    have f : 1-δ ≤ (1-θ)*b/(2*s) := by
      linarith [show 1-(1-θ)*b/(2*s) ≤ δ from le_max_right _ _]
    linarith [(le_div_iff₀ (by positivity : 0 < 2*s)).mp f]
  have f : Tendsto (fun n : ℕ => A*θ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one a c).const_mul A
  obtain ⟨J,t⟩ := eventually_atTop.1 (f.eventually (gt_mem_nhds (sub_pos.mpr z)))
  have ctl (j : ℕ) (m : j ≥ J) :
      L.hold j + θ*L.climb j ≤ s*δ ∧ |L.hold j + L.climb j - s| ≤ s*A*θ^j := by
    obtain ⟨w,x⟩ := g j
    have r : A*θ^j < 1-δ := t j m
    refine ⟨?_,x⟩
    linarith [mul_lt_mul_of_pos_left r p,mul_le_mul_of_nonneg_left w
      (sub_nonneg.mpr c.le),(abs_le.mp x).2]
  obtain ⟨C,q,_⟩ := tail_convergence L s θ δ A J p a l z d ctl (t J le_rfl)
  refine ⟨J,fun j hj => ?_,C,q⟩
  linarith [mul_nonneg a (L.up j).le,(ctl j hj).1,mul_lt_mul_of_pos_left z p]

/- d counts one fewer than the number of maximal entries among the
limiting rate s and the visited rejection probabilities. -/
def indexSpec (L : Ladder) (j : ℕ) (s R : ℝ) (d : ℕ) :=
  s ≤ R ∧ (∀ k ≥ j, L.hold k ≤ R) ∧
  ∃ U : Finset ℕ, (∀ i, i ∈ U ↔ j ≤ i ∧ L.hold i = R) ∧
    d+1 = U.card + if s=R then 1 else 0

def accumulate_stmt : Prop :=
  ∀ (L : Ladder) (j : ℕ) (s R : ℝ) (d : ℕ), indexSpec L (j+1) s R d →
    indexSpec L j s (max (L.hold j) R)
      (if L.hold j = R then d+1 else if L.hold j < R then d else 0)

theorem accumulate : accumulate_stmt := by
  intro L j s R d t
  obtain ⟨h,g,U,a,b⟩ := t
  have e : j ∉ U := fun v => Nat.not_succ_le_self j ((a j).mp v).1
  refine ⟨h.trans (le_max_right _ _),?_,?_⟩
  · intro k w
    rcases w.eq_or_lt with rfl|m
    · exact le_max_left _ _
    exact (g k m).trans (le_max_right _ _)
  rcases lt_trichotomy (L.hold j) R with z|z|z
  · rw [max_eq_right z.le,if_neg z.ne,if_pos z]
    refine ⟨U,fun i => ?_,b⟩
    rw [a]
    constructor
    · exact fun v => ⟨by omega,v.2⟩
    rintro ⟨u,v⟩
    have n : i ≠ j := fun f => z.ne (f ▸ v)
    exact ⟨by omega,v⟩
  · rw [max_eq_right z.le,if_pos z]
    refine ⟨insert j U,fun i => ?_,?_⟩
    · rw [mem_insert,a]
      rcases eq_or_ne i j with rfl|f
      · simp [z]
      simp only [f,false_or]
      exact and_congr_left' (by omega)
    rw [card_insert_of_notMem e]
    omega
  rw [max_eq_left z.le,if_neg z.ne',if_neg (not_lt.mpr z.le)]
  refine ⟨{j},fun i => ?_,by simp [(h.trans_lt z).ne]⟩
  rw [mem_singleton]
  constructor
  · rintro rfl; exact ⟨le_rfl,rfl⟩
  rintro ⟨u,v⟩
  by_contra f
  exact z.not_ge (v ▸ g i (by omega))

def full_tail_stmt : Prop :=
  ∀ (L : Ladder) (s : ℝ), regular_tail L s →
    ∃ R d C, indexSpec L 0 s R d ∧ leading L 0 R d C

theorem full_tail : full_tail_stmt := by
  intro L s h
  let P (j : ℕ) := ∃ R d C, indexSpec L j s R d ∧ leading L j R d C
  have a (j : ℕ) : P (j+1) → P j := by
    rintro ⟨R,d,C,e,t⟩
    obtain ⟨u,b⟩ := pass_level L j d R C t
    exact ⟨_,_,u,accumulate L j s R d e,b⟩
  have b (J : ℕ) : P J → P 0 := by
    induction J with
    | zero => exact id
    | succ k ih => exact fun v => ih (a k v)
  obtain ⟨J,z,C,v⟩ := start_tail L s h
  apply b J
  refine ⟨s,0,C,⟨le_rfl,fun j hj => (z j hj).le,∅,?_,by simp⟩,v⟩
  intro i
  simp only [notMem_empty,false_iff,not_and]
  exact fun f => (z i f).ne

def one_decoy_split_stmt : Prop :=
  ∀ (L : Ladder) (s : ℝ), regular_tail L s → s ≤ 1 →
    (s=1 → ∃ C, 0 < C ∧ Tendsto (survives L 0) atTop (𝓝 C)) ∧
    (s<1 → Summable (survives L 0) ∧ Tendsto (survives L 0) atTop (𝓝 0))

theorem one_decoy_split : one_decoy_split_stmt := by
  intro L s h _
  obtain ⟨R,d,C,⟨a,_,T,b,f⟩,m⟩ := full_tail L s h
  have g (i : ℕ) (hi : i ∈ T) : R < 1 := by linarith [(b i).mp hi |>.2,L.up i,L.total i]
  constructor
  · intro e
    have v : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by linarith [g i hi]
    rw [v,card_empty] at f
    split at f
    next t =>
      have k : d=0 := by omega
      rw [← t,e,k] at m
      exact ⟨C,m.2.1,by simpa [profile,bin] using m.2.2⟩
    omega
  intro e
  have u : R < 1 := by
    by_cases t : s=R
    · rwa [← t]
    rw [if_neg t] at f
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
    exact g i hi
  have z : Summable (survives L 0) := by
    apply summable_of_ratio_test_tendsto_lt_one u
      (Eventually.of_forall fun n => (survival_bounds L n 0).1.ne')
    apply (survival_ratio L 0 d R C m).congr'
    filter_upwards with n
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (survival_bounds L n 0).1,
      abs_of_pos (survival_bounds L (n+1) 0).1]
  exact ⟨z,z.tendsto_atTop_zero⟩

/- Normalize each likelihood by the largest decoy likelihood. All
formulae below allow ties, zero decoy probabilities and zero goal mass. -/
structure Pool (I : Type) [Fintype I] where
  w : Law I
  active : ∀ i, 0 < w.p i
  decoy : I → ℝ
  goal : I → ℝ
  decoy_nn : ∀ i, 0 ≤ decoy i
  goal_nn : ∀ i, 0 ≤ goal i
  budget : ∀ i, decoy i + goal i ≤ 1
  top : I
  positive : 0 < decoy top
  largest : ∀ i, decoy i ≤ decoy top

section Pools
variable {I : Type} [Fintype I] (P : Pool I)

def quality := P.decoy P.top
def exposure (n : ℕ) (i : I) := P.w.p i * (P.decoy i / quality P)^n
def normal (n : ℕ) := ∑ i, exposure P n i
def weighted (n : ℕ) (f : I → ℝ) := ∑ i, exposure P n i * f i
def rate (n : ℕ) (f : I → ℝ) := weighted P n f / normal P n
def topMass (f : I → ℝ) := ∑ i, if P.decoy i = quality P then P.w.p i * f i else 0
def leaders := topMass P (fun _ => 1)
def limiting := topMass P P.goal / leaders P

lemma share (n : ℕ) (i : I) : 0 ≤ exposure P n i ∧ exposure P n i ≤ P.w.p i := by
  have p : 0 < quality P := P.positive
  have u := div_nonneg (P.decoy_nn i) p.le
  have v := (div_le_one p).mpr (P.largest i)
  exact ⟨mul_nonneg (P.w.pos i) (pow_nonneg u n),
    mul_le_of_le_one_right (P.w.pos i) (pow_le_one₀ u v)⟩

lemma peak (n : ℕ) : exposure P n P.top = P.w.p P.top := by
  rw [exposure,quality,div_self P.positive.ne',one_pow,mul_one]

lemma norm_limits (n : ℕ) :
    P.w.p P.top ≤ normal P n ∧ normal P n ≤ 1 := by
  constructor
  · rw [← peak P n]
    exact single_le_sum (fun i _ => (share P n i).1) (mem_univ P.top)
  exact (sum_le_sum fun i _ => (share P n i).2).trans P.w.mass.le

lemma norm_pos (n : ℕ) : 0 < normal P n := (P.active _).trans_le (norm_limits P n).1

lemma heads : 0 < leaders P := by
  have h (i : I) : 0 ≤ if P.decoy i = quality P then P.w.p i * (1:ℝ) else 0 := by
    split
    · simpa using P.w.pos i
    exact le_rfl
  have e := single_le_sum (f:=fun i => if P.decoy i = quality P then P.w.p i * 1 else 0)
    (fun i _ => h i) (mem_univ P.top)
  exact (show 0 < if P.decoy P.top = quality P then P.w.p P.top * 1 else 0 by
    simpa [quality] using P.active P.top).trans_le e

lemma limit_range : 0 ≤ limiting P ∧ limiting P ≤ 1-quality P := by
  refine ⟨div_nonneg ?_ (heads P).le,(div_le_iff₀ (heads P)).mpr ?_⟩
  · apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg (P.w.pos _) (P.goal_nn _)
    exact le_rfl
  rw [leaders,topMass,topMass,mul_sum]
  apply sum_le_sum
  intro i _
  split
  next h =>
    have m : P.goal i ≤ 1-quality P := by linarith [P.budget i]
    rw [mul_one,mul_comm (1-quality P)]
    exact mul_le_mul_of_nonneg_left m (P.w.pos _)
  simp

lemma goal_positive_iff : limiting P = 0 ↔ ∀ i, P.decoy i = quality P → P.goal i = 0 := by
  rw [limiting,div_eq_zero_iff]
  have c := (heads P).ne'
  constructor
  · rintro (e|e) i h
    · have a (k : I) :
          0 ≤ (if P.decoy k = quality P then P.w.p k * P.goal k else 0) := by
        split
        · exact mul_nonneg (P.w.pos _) (P.goal_nn _)
        exact le_rfl
      have s := (sum_eq_zero_iff_of_nonneg (fun i _ => a i)).mp e i (mem_univ _)
      rw [if_pos h] at s
      exact (mul_eq_zero.mp s).resolve_left (P.active i).ne'
    exact (c e).elim
  intro v
  left
  refine sum_eq_zero fun i _ => ?_
  split
  next h => rw [v i h,mul_zero]
  rfl

lemma climb_bound (n : ℕ) :
    P.w.p P.top * quality P ≤ rate P n P.decoy := by
  rw [rate,le_div_iff₀ (norm_pos P _)]
  apply (mul_le_of_le_one_right (mul_nonneg (P.w.pos _) P.positive.le)
    (norm_limits P n).2).trans
  rw [← peak P n]
  exact single_le_sum (f:=fun i => exposure P n i * P.decoy i)
    (fun i _ => mul_nonneg (share P _ _).1 (P.decoy_nn i)) (mem_univ P.top)

lemma climb_goal (n : ℕ) : rate P n P.decoy + rate P n P.goal ≤ 1 := by
  rw [rate,rate,← add_div,div_le_one (norm_pos P _),weighted,weighted,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_of_le_one_right (share P _ _).1 (P.budget _)

def filterLadder : Ladder where
  hold j := 1-rate P j P.decoy-rate P j P.goal
  climb j := rate P j P.decoy
  base j := by linarith [climb_goal P j]
  up j := (mul_pos (P.active _) P.positive).trans_le (climb_bound P j)
  total j := by
    have s : 0 ≤ rate P j P.goal :=
      div_nonneg (sum_nonneg (fun i _ => mul_nonneg (share P _ i).1 (P.goal_nn _))) (norm_pos P _).le
    linarith

lemma second_peak : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
    ∀ i, P.decoy i ≠ quality P → P.decoy i/quality P ≤ θ := by
  let g := fun i => if P.decoy i = quality P then (0:ℝ) else P.decoy i/quality P
  obtain ⟨k,_,h⟩ := exists_max_image univ g ⟨P.top,mem_univ _⟩
  refine ⟨g k,?_,?_,?_⟩
  · have t := h P.top (mem_univ _)
    rw [show g P.top = 0 by simp [g,quality]] at t
    exact t
  · unfold g
    split
    · exact zero_lt_one
    next t => exact (div_lt_one P.positive).mpr (lt_of_le_of_ne (P.largest _) t)
  intro i n
  have m := h i (mem_univ _)
  rwa [show g i = P.decoy i / quality P by simp [g,n]] at m

lemma weight_gap {θ : ℝ} (a : 0 ≤ θ)
    (gap : ∀ i, P.decoy i ≠ quality P → P.decoy i/quality P ≤ θ)
    (n : ℕ) (f : I → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ weighted P n f - topMass P f ∧ weighted P n f - topMass P f ≤ θ^n := by
  let x (i : I) := exposure P n i*f i -
    (if P.decoy i = quality P then P.w.p i*f i else 0)
  have v (i : I) : 0 ≤ x i ∧ x i ≤ P.w.p i*θ^n := by
    unfold x
    split
    next e =>
      rw [exposure,e,div_self (show quality P ≠ 0 from P.positive.ne'),one_pow,mul_one,sub_self]
      exact ⟨le_rfl,mul_nonneg (P.w.pos i) (pow_nonneg a _)⟩
    next e =>
      rw [sub_zero]
      refine ⟨mul_nonneg (share P _ _).1 (h _).1,?_⟩
      exact (mul_le_of_le_one_right (share P n i).1 (h _).2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (div_nonneg (P.decoy_nn _) P.positive.le) (gap _ e) n) (P.w.pos _))
  rw [weighted,topMass,← sum_sub_distrib]
  refine ⟨sum_nonneg (fun i _ => (v i).1),?_⟩
  apply (sum_le_sum (s:=univ) fun i _ => (v i).2).trans
  rw [← sum_mul,P.w.mass,one_mul]

lemma hazard_gap {θ : ℝ} (a : 0 ≤ θ)
    (gap : ∀ i, P.decoy i ≠ quality P → P.decoy i/quality P ≤ θ) (j : ℕ) :
    |rate P j P.goal-limiting P| ≤ θ^j/P.w.p P.top := by
  obtain ⟨v,w⟩ := weight_gap P a gap j P.goal (fun i =>
    ⟨P.goal_nn i,by linarith [P.budget i,P.decoy_nn i]⟩)
  have z := weight_gap P a gap j (fun _ => 1) (by simp)
  have norm : 0 ≤ normal P j-leaders P ∧ normal P j-leaders P ≤ θ^j := by
    simpa [weighted,normal,leaders] using z
  have r := limit_range P
  have q : limiting P ≤ 1 := by linarith [r.2,show 0 < quality P from P.positive]
  have e : leaders P*limiting P = topMass P P.goal := mul_div_cancel₀ _ (heads P).ne'
  rw [rate,div_sub' (norm_pos P j).ne',abs_div,abs_of_pos (norm_pos P _)]
  refine div_le_div₀ (pow_nonneg a _) ?_ (P.active _) (norm_limits P j).1
  rw [abs_le]
  have m := mul_le_of_le_one_right norm.1 q
  have t := mul_nonneg norm.1 r.1
  constructor <;> linarith

lemma filter_regular : regular_tail (filterLadder P) (1-limiting P) := by
  have p : 0 < 1-limiting P := by linarith [(limit_range P).2,show 0 < quality P from P.positive]
  obtain ⟨θ,a,b,f⟩ := second_peak P
  have w := P.active P.top
  refine ⟨p,θ,1/P.w.p P.top/(1-limiting P),P.w.p P.top*quality P,a,b,by positivity,
    mul_pos w P.positive,fun j => ⟨climb_bound P j,?_⟩⟩
  change |1-rate P j P.decoy-rate P j P.goal+rate P j P.decoy-(1-limiting P)| ≤ _
  rw [show 1-rate P j P.decoy-rate P j P.goal+rate P j P.decoy-(1-limiting P)
    = -(rate P j P.goal-limiting P) by ring,abs_neg,mul_div_cancel₀ _ p.ne']
  convert hazard_gap P a f j using 1
  ring

end Pools

def bayes_stage_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Pool I) (f : I → ℝ) (n : ℕ),
    rate P n f = (∑ i, P.w.p i*P.decoy i^n*f i)/(∑ i, P.w.p i*P.decoy i^n) ∧
    (filterLadder P).climb n = (∑ i, P.w.p i*P.decoy i^(n+1))/(∑ i, P.w.p i*P.decoy i^n)

theorem bayes_stage : bayes_stage_stmt := by
  intro I _ P f n
  have eq (g : I → ℝ) : rate P n g =
      (∑ i, P.w.p i*P.decoy i^n*g i)/(∑ i, P.w.p i*P.decoy i^n) := by
    have t : quality P ^ n ≠ 0 := pow_ne_zero _ P.positive.ne'
    rw [rate,← mul_div_mul_right _ _ t,weighted,normal,sum_mul,sum_mul]
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [exposure,div_pow]
      field_simp
    apply sum_congr rfl
    intro i _
    rw [exposure,div_pow]
    field_simp
  refine ⟨eq f,?_⟩
  change rate P n P.decoy = _
  rw [eq]
  simp only [pow_succ,mul_assoc]

def exact_filter_tail_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (P : Pool I),
    let L := filterLadder P
    (∃ R d C, indexSpec L 0 (1-limiting P) R d ∧ 0 < R ∧ 0 < C ∧
      Tendsto (fun n => survives L 0 n / (R^n * ((n+d).choose d:ℝ))) atTop (𝓝 C)) ∧
    ((∀ i, P.decoy i = quality P → P.goal i = 0) ↔
      ∃ B, 0 < B ∧ Tendsto (survives L 0) atTop (𝓝 B)) ∧
    ((∃ i, P.decoy i = quality P ∧ 0 < P.goal i) →
      Summable (survives L 0) ∧ Tendsto (survives L 0) atTop (𝓝 0))

theorem exact_filter_tail : exact_filter_tail_stmt := by
  intro I _ P L
  have e := filter_regular P
  have z := one_decoy_split L _ e (sub_le_self 1 (limit_range P).1)
  refine ⟨full_tail _ _ e,?_,?_⟩
  · rw [← goal_positive_iff]
    constructor
    · exact fun h => z.1 (by linarith)
    rintro ⟨B,b,t⟩
    by_contra n
    have c := (limit_range P).1.lt_of_ne (Ne.symm n)
    exact b.ne (tendsto_nhds_unique (z.2 (by linarith)).2 t)
  rintro ⟨i,h,t⟩
  have b : 0 < limiting P :=
    (limit_range P).1.lt_of_ne (fun a => t.ne ((goal_positive_iff P).mp a.symm i h).symm)
  exact z.2 (by linarith)

/- Restarting the trap example at an interior length. The recurrence
conditions on the first call. After an accepted decoy, the surviving
likelihood is that of a mixture of the two active references. -/
def trap (σ α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (1-σ)*trap σ α n + σ*((1-α)+α*(1/2)^(n+1))

def trap_bounds_stmt : Prop :=
  ∀ (σ α : ℝ), 0 < σ → σ < 1 → 0 < α → α < 1 →
    ∀ n, 1-α ≤ trap σ α n ∧ trap σ α n ≤ 1

theorem trap_bounds : trap_bounds_stmt := by
  intro σ α a b c d n
  induction n with
  | zero => rw [trap]; constructor <;> linarith
  | succ n ih =>
    have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=n+1)
    have t : 0 ≤ α*(1/2)^(n+1) := by positivity
    rw [trap]
    constructor
    · linarith [mul_nonneg a.le t,mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr b.le)]
    have e : (1-α)+α*(1/2)^(n+1) ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left e a.le,mul_le_mul_of_nonneg_left ih.2
      (sub_nonneg.mpr b.le)]

def trap_equation_stmt : Prop :=
  ∀ (σ α : ℝ), σ ≠ 1/2 → ∀ n,
    trap σ α n = 1-α+α*(1-σ)^n + (α*σ/(1-2*σ))*((1-σ)^n-(1/2)^n)

theorem trap_equation : trap_equation_stmt := by
  intro σ α e n
  induction n with
  | zero => simp [trap]
  | succ n ih =>
    have a : 1-2*σ ≠ 0 := by intro t; apply e; linarith
    rw [trap,ih,pow_succ (1/2:ℝ),pow_succ (1-σ)]
    have t := div_mul_cancel₀ (α*σ) a
    linear_combination -((1/2:ℝ)^n/2) * t

def triple (n : ℕ) := trap (3/5) (5/6) n

def triples_stmt : Prop :=
  triple 3 = 149/400 ∧ ∀ n : ℕ, 0 < n →
    (149/400:ℝ)^n ≤ (triple n)^3 ∧ ((149/400:ℝ)^n = (triple n)^3 ↔ n=3)

theorem triples : triples_stmt := by
  refine ⟨by norm_num [triple,trap],?_⟩
  intro n h
  by_cases f : n ≤ 5
  · interval_cases n <;> norm_num [triple,trap]
  have z := (trap_bounds (3/5) (5/6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) n).1
  have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 149/400)
    (by norm_num) (show 6 ≤ n by omega)
  have v : (149/400:ℝ)^n < (triple n)^3 :=
    b.trans_lt ((by norm_num : (149/400:ℝ)^6 < (1-5/6)^3).trans_le
      (pow_le_pow_left₀ (by norm_num) z 3))
  exact ⟨v.le,iff_of_false v.ne (by omega)⟩

def jointMiss (p : ℕ → ℝ) (b : List ℕ) := (b.map p).prod

def optimal_layout_stmt : Prop :=
  ∀ b : List ℕ, (∀ n ∈ b, 0 < n) →
    (149/400:ℝ)^b.sum ≤ (jointMiss triple b)^3 ∧
    ((149/400:ℝ)^b.sum = (jointMiss triple b)^3 ↔ ∀ n ∈ b, n=3)

theorem optimal_layout : optimal_layout_stmt := by
  intro b
  induction b with
  | nil => simp [jointMiss]
  | cons n b ih =>
    intro h
    obtain ⟨a,c⟩ := triples.2 n (h n (by simp))
    obtain ⟨d,e⟩ := ih (fun i hi => h i (by simp [hi]))
    have p : (0:ℝ) < (149/400)^n := by positivity
    have q : (0:ℝ) < (149/400)^b.sum := by positivity
    rw [List.sum_cons,pow_add,show jointMiss triple (n::b)=triple n*jointMiss triple b
      by simp [jointMiss],mul_pow]
    refine ⟨mul_le_mul a d q.le (p.le.trans a),?_⟩
    rw [List.forall_mem_cons,← c,← e]
    constructor
    · intro g
      have m := mul_le_mul_of_nonneg_left d (p.le.trans a)
      have l := mul_le_mul_of_nonneg_right a q.le
      exact ⟨le_antisymm a (le_of_mul_le_mul_right (m.trans g.ge) q),
        le_antisymm d (le_of_mul_le_mul_left (g.ge.trans l) (p.trans_le a))⟩
    rintro ⟨v,w⟩
    rw [v,w]

/- Pooled feedback. Index batches from zero. The variables v and u
are the logarithms of c/z and c/a respectively. Empty batches cost
nothing and are allowed in the converse. -/
def spent (b : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range j, b i
def bill (a c z : ℝ) (b : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => z^(b j)*bill a c z b j + a^(spent b j)*(c^(b j)-z^(b j))

def splitPrice (u v : ℝ) (b : ℕ → ℕ) (J : ℕ) :=
  1 + ∑ i ∈ range J, Real.exp ((v-u)*spent b i)*(Real.exp (v*b i)-1)

def staircase (k : ℝ) (J : ℕ) := ∑ i ∈ range J, k^i

lemma spend_more (b : ℕ → ℕ) (j : ℕ) : spent b (j+1) = spent b j + b j :=
  sum_range_succ _ _

lemma one_batch (u v : ℝ) (b : ℕ → ℕ) (j : ℕ) :
    splitPrice u v b (j+1) = splitPrice u v b j +
      Real.exp ((v-u)*spent b j)*(Real.exp (v*b j)-1) := by
  rw [splitPrice,splitPrice,sum_range_succ,add_assoc]

lemma exp_units (t : ℝ) (n : ℕ) : Real.exp (t*n) = Real.exp t ^ n := by
  rw [mul_comm,Real.exp_nat_mul]

def price_identity_stmt : Prop :=
  ∀ (u v a c z : ℝ) (b : ℕ → ℕ) (J : ℕ),
    a = z*Real.exp (v-u) → c = z*Real.exp v →
    bill a c z b J = z^(spent b J) * splitPrice u v b J

theorem price_identity : price_identity_stmt := by
  intro u v a c z b J h g
  induction J with
  | zero => simp [spent,bill,splitPrice]
  | succ j ih =>
    rw [bill,ih,spend_more,one_batch,exp_units,exp_units,h,g,mul_pow,mul_pow,pow_add]
    ring

def disjoint_events_stmt : Prop :=
  ∀ (a c z : ℝ) (b : ℕ → ℕ) (J : ℕ),
    bill a c z b J = a^(spent b J) +
      ∑ i ∈ range J, a^(spent b i)*(c^(b i)-a^(b i))*z^(spent b J-spent b (i+1))

theorem disjoint_events : disjoint_events_stmt := by
  intro a c z b J
  induction J with
  | zero => simp [bill,spent]
  | succ j ih =>
    rw [bill,ih,sum_range_succ,Nat.sub_self,pow_zero]
    have t : (∑ i ∈ range j, a^(spent b i)*(c^(b i)-a^(b i))*z^(spent b (j+1)-spent b (i+1)))
        = z^(b j) * ∑ i ∈ range j, a^(spent b i)*(c^(b i)-a^(b i))*z^(spent b j-spent b (i+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have e : spent b (i+1) ≤ spent b j := sum_le_sum_of_subset_of_nonneg
        (range_mono (mem_range.mp hi)) (fun _ _ _ => Nat.zero_le _)
      rw [spend_more b j,show spent b j + b j - spent b (i+1) =
        spent b j-spent b (i+1)+b j by omega,pow_add]
      ring
    rw [t,spend_more b j,pow_add]
    ring

lemma stair_step (k : ℝ) (j : ℕ) : staircase k (j+1) = 1+k*staircase k j := by
  rw [staircase,staircase,sum_range_succ',mul_sum,pow_zero]
  simp only [pow_succ']
  ring

lemma stair_pos {k : ℝ} (h : 0 < k) {j : ℕ} (a : 0 < j) : 0 < staircase k j :=
  sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr a.ne')

lemma stair_geom (k : ℝ) (j : ℕ) : (1-k)*staircase k j = 1-k^j := by
  induction j with
  | zero => simp [staircase]
  | succ j ih =>
    rw [stair_step,pow_succ]
    linear_combination k*ih

def feedback_floor_stmt : Prop :=
  ∀ (u v : ℝ) (b : ℕ → ℕ) (j : ℕ), 0 < u → 0 < v →
    1 ≤ splitPrice u v b j ∧ Real.exp ((v-u)*spent b j) ≤ splitPrice u v b j ∧
    v*spent b j ≤ staircase (u/v) j * Real.log (splitPrice u v b j)

theorem feedback_floor : feedback_floor_stmt := by
  intro u v b j h p
  induction j with
  | zero => simp [splitPrice,staircase,spent]
  | succ i ih =>
    obtain ⟨base,before,bound⟩ := ih
    let z := splitPrice u v b (i+1)
    have g : splitPrice u v b i ≤ z := by
      unfold z
      rw [one_batch]
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
    have key : Real.exp (v*spent b (i+1)-u*spent b i) ≤ z := by
      unfold z
      rw [one_batch,spend_more,Nat.cast_add,show v*((spent b i:ℝ)+b i)-u*spent b i =
        (v-u)*spent b i+v*b i by ring,Real.exp_add]
      linarith
    have t := (Real.exp_le_exp).mp
      (key.trans (Real.exp_log (show 0 < z by linarith)).ge)
    have r : 0 ≤ staircase (u/v) i := sum_nonneg fun _ _ => by positivity
    have s := (bound.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (by linarith : 0 < splitPrice u v b i) g) r))
    refine ⟨base.trans g,?_,?_⟩
    · apply le_trans _ key
      rw [Real.exp_le_exp,spend_more,Nat.cast_add]
      nlinarith [mul_nonneg h.le (Nat.cast_nonneg (α:=ℝ) (b i))]
    rw [stair_step]
    have k : u*spent b i ≤ (u/v)*staircase (u/v) i*Real.log z := by
      have f := mul_le_mul_of_nonneg_left s (div_pos h p).le
      rw [← mul_assoc,div_mul_cancel₀ _ p.ne'] at f
      linarith
    change _ ≤ _ * Real.log z
    linarith

def uniform_lower_stmt : Prop :=
  ∀ (u v : ℝ) (b : ℕ → ℕ) (J : ℕ), 0 < u → 0 < v → 0 < J →
    Real.exp (v*spent b J / staircase (u/v) J) ≤ splitPrice u v b J

theorem uniform_lower : uniform_lower_stmt := by
  intro u v b J h p a
  obtain ⟨t,_,e⟩ := feedback_floor u v b J h p
  apply (Real.exp_le_exp.mpr ((div_le_iff₀ (stair_pos (div_pos h p) a)).mpr _)).trans
    (Real.exp_log (show 0 < splitPrice u v b J by linarith)).le
  linarith

/- A universal one-call base in each batch suffices. Only the remaining
B-J samples are divided using the equal-exponent fractions. -/
def leftover (k : ℝ) (B J : ℕ) := ((B:ℝ)-J) / staircase k J
def cut (k : ℝ) (B J i : ℕ) := i + ⌊leftover k B J * staircase k i⌋₊
def batch (k : ℝ) (B J i : ℕ) := cut k B J (i+1)-cut k B J i

lemma leftover_nn {k : ℝ} {B J : ℕ} (p : 0 < k) (a : 0 < J) (e : J ≤ B) :
    0 ≤ leftover k B J := div_nonneg (sub_nonneg.mpr (by exact_mod_cast e)) (stair_pos p a).le

def round_budget_stmt : Prop :=
  ∀ (k : ℝ) (B J : ℕ), 0 < k → 0 < J → J ≤ B →
    (∀ i, spent (batch k B J) i = cut k B J i ∧ 0 < batch k B J i) ∧
    spent (batch k B J) J = B

theorem round_budget : round_budget_stmt := by
  intro k B J p a e
  have h := leftover_nn p a e
  have inc (i : ℕ) : cut k B J i < cut k B J (i+1) := by
    have t : staircase k i ≤ staircase k (i+1) := by
      rw [staircase,staircase,sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)
    have m := Nat.floor_mono (mul_le_mul_of_nonneg_left t h)
    unfold cut
    omega
  have c (i : ℕ) : spent (batch k B J) i = cut k B J i := by
    induction i with
    | zero => simp [spent,cut,staircase]
    | succ i ih =>
      rw [spend_more,ih,batch,Nat.add_sub_of_le (inc i).le]
  refine ⟨fun i => ⟨c i,Nat.sub_pos_of_lt (inc i)⟩,?_⟩
  rw [c,cut,leftover,div_mul_cancel₀ _ (stair_pos p a).ne',← Nat.cast_sub e,Nat.floor_natCast]
  omega

def rounded_terms_stmt : Prop :=
  ∀ (u v : ℝ) (B J i : ℕ), 0 < u → 0 < v → 0 < J → J ≤ B →
    let k := u/v
    let b := batch k B J
    Real.exp ((v-u)*spent b i)*(Real.exp (v*b i)-1) ≤
      Real.exp (v*leftover k B J + v+u)*Real.exp (v-u)^i

theorem rounded_terms : rounded_terms_stmt := by
  intro u v B J i h p a e k b
  have t : 0 < k := div_pos h p
  have f := leftover_nn t a e
  have approx (j : ℕ) :
      (spent b j:ℝ) ≤ j+leftover k B J*staircase k j ∧
      j+leftover k B J*staircase k j < (spent b j:ℝ)+1 := by
    have hh : 0 ≤ staircase k j := sum_nonneg fun _ _ => by positivity
    unfold b
    rw [((round_budget k B J t a e).1 j).1,cut,Nat.cast_add]
    exact ⟨add_le_add le_rfl (Nat.floor_le (mul_nonneg f hh)),by
      linarith [Nat.lt_floor_add_one (leftover k B J*staircase k j)]⟩
  have x := (approx (i+1)).1
  have y := (approx i).2
  rw [spend_more,Nat.cast_succ,Nat.cast_add,stair_step] at x
  have eq : v*k=u := mul_div_cancel₀ u p.ne'
  have lin : (v-u)*spent b i + v*b i ≤ v*leftover k B J+v+u+(v-u)*i := by
    linarith only [mul_le_mul_of_nonneg_left x p.le,mul_lt_mul_of_pos_left y h,
      congrArg (fun w => w*leftover k B J*staircase k i) eq]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Real.exp_pos _).le)
  rw [← Real.exp_add,← exp_units,← Real.exp_add]
  exact Real.exp_le_exp.mpr lin

def offset_bound_stmt : Prop :=
  ∀ (u v : ℝ) (J : ℕ), 0 < u → 0 < v → 0 < J → u ≠ v →
    staircase (Real.exp (v-u)) J ≤
      Real.exp (v*J / staircase (u/v) J) / |Real.exp (v-u)-1|

theorem offset_bound : offset_bound_stmt := by
  intro u v J h p a ne
  let k := u/v
  have t : 0 < k := div_pos h p
  have s := stair_pos t a
  have z := stair_geom (Real.exp (v-u)) J
  have r : 1 ≤ Real.exp (v*J / staircase k J) := Real.one_le_exp (by positivity)
  rcases lt_or_gt_of_ne ne with m|m
  · have w := Real.one_lt_exp_iff.mpr (sub_pos.mpr m)
    rw [abs_of_pos (sub_pos.mpr w),le_div_iff₀ (sub_pos.mpr w)]
    have l : v-u ≤ v/staircase k J := by
      rw [le_div_iff₀ s]
      have w : v*k = u := mul_div_cancel₀ _ p.ne'
      linarith only [congrArg (fun b => v*b) (stair_geom k J),
        mul_nonneg p.le (pow_nonneg t.le J),congrArg (fun b => b*staircase k J) w]
    have b : Real.exp (v-u)^J ≤ Real.exp (v*J / staircase k J) := by
      rw [← exp_units,Real.exp_le_exp]
      simpa [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) J)
    unfold k at b
    linarith
  have w := Real.exp_lt_one_iff.mpr (sub_neg.mpr m)
  rw [abs_of_neg (sub_neg.mpr w),neg_sub,le_div_iff₀ (sub_pos.mpr w)]
  unfold k at r
  linarith [pow_pos (Real.exp_pos (v-u)) J]

def factorPrice (u v : ℝ) := 1+Real.exp (v+u)/|Real.exp (v-u)-1|

def uniform_upper_stmt : Prop :=
  ∀ (u v : ℝ) (B J : ℕ), 0 < u → 0 < v → 0 < J → J ≤ B → u ≠ v →
    let b := batch (u/v) B J
    spent b J = B ∧ (∀ i, 0 < b i) ∧
    splitPrice u v b J ≤ factorPrice u v * Real.exp (v*B / staircase (u/v) J)

theorem uniform_upper : uniform_upper_stmt := by
  intro u v B J h p a e ne b
  let k := u/v
  have t := div_pos h p
  have c := round_budget (u/v) B J t a e
  refine ⟨c.2,fun i => (c.1 i).2,?_⟩
  have z := sum_le_sum (s:=range J) (fun i _ => rounded_terms u v B J i h p a e)
  rw [← mul_sum] at z
  have m := z.trans (mul_le_mul_of_nonneg_left (offset_bound u v J h p a ne) (Real.exp_pos _).le)
  have q : 1 ≤ Real.exp (v*B / staircase (u/v) J) :=
    Real.one_le_exp (div_nonneg (by positivity) (stair_pos t a).le)
  have w : Real.exp (v*leftover (u/v) B J+v+u) *
      (Real.exp (v*J/staircase (u/v) J) / |Real.exp (v-u)-1|) =
      Real.exp (v+u)/|Real.exp (v-u)-1| * Real.exp (v*B/staircase (u/v) J) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add]
    unfold leftover
    congr 2
    ring
  rw [w] at m
  rw [factorPrice,add_mul,one_mul]
  exact add_le_add q m

/- At equality the normalized bill is separable with strictly
increasing successive differences. Its discrete supporting line is
exact at two consecutive integers. -/
def supportPrice (r : ℝ) (l n : ℕ) := r^l + ((n:ℝ)-l)*r^l*(r-1)

def integer_support_stmt : Prop :=
  ∀ (r : ℝ) (l n : ℕ), 1 < r →
    supportPrice r l n ≤ r^n ∧ (supportPrice r l n = r^n ↔ n=l ∨ n=l+1)

theorem integer_support : integer_support_stmt := by
  intro r l n h
  have p := zero_lt_one.trans h
  have a (i : ℕ) : r^(i+1) - r^i = r^i*(r-1) := by rw [pow_succ]; ring1
  have b (i : ℕ) : supportPrice r l (i+1)-supportPrice r l i = r^l*(r-1) := by
    unfold supportPrice
    rw [Nat.cast_succ]; ring1
  have s : supportPrice r l l = r^l := by simp [supportPrice]
  have z : supportPrice r l (l+1) = r^(l+1) := by linarith [a l,b l]
  rcases lt_trichotomy n l with g|g|g
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ l from g)
    have u (k : ℕ) (t : n+k < l) :
        supportPrice r l n - r^n < supportPrice r l (n+k+1) - r^(n+k+1) := by
      induction k with
      | zero =>
        rw [Nat.add_zero]
        linarith [a n,b n,mul_lt_mul_of_pos_right (pow_lt_pow_right₀ h g) (sub_pos.mpr h)]
      | succ k ih =>
        have m := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ h t) (sub_pos.mpr h)
        have y := ih (by omega)
        rw [show n+k+1=n+(k+1) by omega] at y
        linarith [a (n+(k+1)),b (n+(k+1))]
    have y := u k (by omega)
    rw [show n+k+1=l by omega,s] at y
    have i : supportPrice r l n < r^n := by linarith
    exact ⟨i.le,iff_of_false i.ne (by omega)⟩
  · subst n; exact ⟨s.le,iff_of_true s (.inl rfl)⟩
  by_cases t : n = l+1
  · subst n; exact ⟨z.le,iff_of_true z (.inr rfl)⟩
  have i : supportPrice r l n < r^n := by
    have y : l+2 ≤ n := by omega
    clear t g
    induction n, y using Nat.le_induction with
    | base =>
      have m := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ h (Nat.lt_succ_self l)) (sub_pos.mpr h)
      change supportPrice r l (l+1+1) < r^(l+1+1)
      change r^l*(r-1) < r^(l+1)*(r-1) at m
      linarith [a (l+1),b (l+1)]
    | succ k hk ih =>
      have m := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ h (show l<k by omega)) (sub_pos.mpr h)
      linarith [a k,b k]
  exact ⟨i.le,iff_of_false i.ne (by omega)⟩

def equalBill (r : ℝ) (b : ℕ → ℕ) (J : ℕ) :=
  1 + ∑ i ∈ range J, (r^(b i)-1)

def balancedPrice (r : ℝ) (J l e : ℕ) :=
  1 + ((J:ℝ)-e)*(r^l-1)+(e:ℝ)*(r^(l+1)-1)

def discrete_optimum_stmt : Prop :=
  ∀ (r : ℝ) (b : ℕ → ℕ) (J l e : ℕ), 1 < r → spent b J=J*l+e →
    balancedPrice r J l e ≤ equalBill r b J ∧
    (balancedPrice r J l e = equalBill r b J ↔ ∀ i < J, b i=l ∨ b i=l+1)

theorem discrete_optimum : discrete_optimum_stmt := by
  intro r b J l e h t
  have m : (∑ i ∈ range J, (b i:ℝ)) = (J:ℝ)*l+e := by
    unfold spent at t
    exact_mod_cast t
  let f := fun i => r^(b i)-supportPrice r l (b i)
  have a (i : ℕ) : 0 ≤ f i := sub_nonneg.mpr (integer_support r l (b i) h).1
  have z : equalBill r b J-balancedPrice r J l e = ∑ i ∈ range J, f i := by
    unfold f equalBill balancedPrice supportPrice
    simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,m,
      pow_succ]
    ring1
  constructor
  · exact sub_nonneg.mp (z.symm ▸ sum_nonneg (s:=range J) (fun i _ => a i))
  rw [eq_comm,← sub_eq_zero,z,sum_eq_zero_iff_of_nonneg (fun i _ => a i)]
  constructor
  · intro g i hi
    exact (integer_support r l _ h).2.mp (sub_eq_zero.mp (g i (mem_range.mpr hi))).symm
  intro g i hi
  exact sub_eq_zero.mpr ((integer_support r l _ h).2.mpr (g i (mem_range.mp hi))).symm

def balanced (l e i : ℕ) := l + if i<e then 1 else 0

def equal_allocation_stmt : Prop :=
  ∀ (v : ℝ) (J l e : ℕ), 0 < v → e ≤ J →
    spent (balanced l e) J = J*l+e ∧
    splitPrice v v (balanced l e) J = balancedPrice (Real.exp v) J l e ∧
    ∀ b, spent b J = J*l+e → splitPrice v v (balanced l e) J ≤ splitPrice v v b J

theorem equal_allocation : equal_allocation_stmt := by
  intro v J l e p h
  have s : spent (balanced l e) J = J*l+e := by
    have q : (range J).filter (fun i => i<e) = range e := by
      ext i; simp; omega
    unfold spent balanced
    rw [sum_add_distrib,← sum_filter,q]
    simp
  have t (b : ℕ → ℕ) : splitPrice v v b J = equalBill (Real.exp v) b J := by
    simp [splitPrice,equalBill,exp_units]
  have a := Real.one_lt_exp_iff.mpr p
  have r := ((discrete_optimum _ _ _ _ _ a s).2.mpr (by
    intro i _
    unfold balanced
    split <;> simp)).symm
  rw [t,r]
  refine ⟨s,rfl,fun b u => ?_⟩
  rw [t]
  exact (discrete_optimum _ _ _ _ _ a u).1

def quadratic_growth_stmt : Prop :=
  ∀ (r : ℝ) (l : ℕ), 1 < r →
    1 + l*(r-1) + l*((l:ℝ)-1)*(r-1)^2/2 ≤ r^l

theorem quadratic_growth : quadratic_growth_stmt := by
  intro r l h
  have b (n : ℕ) : 1+n*(r-1) ≤ r^n := by
    have z := (integer_support r 0 n h).1
    simpa [supportPrice] using z
  induction l with
  | zero => simp
  | succ l ih =>
    have t := mul_le_mul_of_nonneg_right (b l) (sub_nonneg.mpr h.le)
    rw [Nat.cast_succ,pow_succ r]
    linarith

def linear_rounds_stmt : Prop :=
  ∀ (r : ℝ) (J l e : ℕ), 1 < r → 0 < J → 0 < l → e ≤ J →
    let B := J*l+e
    ((l:ℝ)-1)*(r-1)^2/(4*r) ≤ balancedPrice r J l e / (1+B*(r-1)) ∧
    balancedPrice r J l e / (1+B*(r-1)) ≤ r^(l+1)/(r-1)

theorem linear_rounds : linear_rounds_stmt := by
  intro r J l e h a b d B
  have w : 0 < r-1 := sub_pos.mpr h
  have p : (1:ℝ) ≤ J := by exact_mod_cast a
  have q : (1:ℝ) ≤ l := by exact_mod_cast b
  have t : (e:ℝ) ≤ J := by exact_mod_cast d
  have c : (J:ℝ)*l ≤ B ∧ (B:ℝ) ≤ 2*(J*l:ℝ) := by
    unfold B
    push_cast
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) e]
  have f : (1:ℝ) ≤ B := by nlinarith [c.1]
  have g : 1+B*(r-1) ≤ (B:ℝ)*r := by nlinarith
  have i : (J:ℝ) ≤ B := by nlinarith [c.1]
  have m : r^l ≤ r^(l+1) := pow_le_pow_right₀ h.le (Nat.le_succ _)
  have s : (J:ℝ)*(r^l-1) ≤ balancedPrice r J l e := by
    unfold balancedPrice
    linarith [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) e)]
  have z : balancedPrice r J l e ≤ J*r^(l+1) := by
    unfold balancedPrice
    linarith [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr t)]
  have y : 0 < 1+(B:ℝ)*(r-1) := by positivity
  have r₀ : 0 < r := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) y]
    have j : (B:ℝ)*((l:ℝ)-1)*(r-1)^2 ≤ 4*balancedPrice r J l e := by
      have k := quadratic_growth r l h
      have o := mul_le_mul_of_nonneg_right c.2
        (mul_nonneg (sub_nonneg.mpr q) (sq_nonneg (r-1)))
      linarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) J),
        mul_nonneg (show 0 ≤ (J:ℝ)*l by positivity) w.le]
    linarith [mul_le_mul_of_nonneg_right j r₀.le,
      mul_le_mul_of_nonneg_left g (mul_nonneg (sub_nonneg.mpr q) (sq_nonneg (r-1)))]
  rw [div_le_div_iff₀ y w]
  have k : (J:ℝ)*(r-1) ≤ 1+B*(r-1) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right z w.le,mul_le_mul_of_nonneg_left k (pow_pos r₀ (l+1)).le]

/- The size of the optimal bill uniformly through a moving tie.
Use the tangent to exp at one common height. This works directly at
the integer prefix times without any continuous relaxation. -/
def rise (u v : ℝ) (b : ℕ → ℕ) (j : ℕ) :=
  v*spent b (j+1)-u*spent b j

def tilted (u v : ℝ) (b : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (u/v)*tilted u v b j + Real.exp (rise u v b j)

def exp_tangent_stmt : Prop :=
  ∀ (u v x : ℝ) (b : ℕ → ℕ) (J : ℕ), 0 < u → 0 < v →
    Real.exp x * (staircase (u/v) J * (1-x) + v * spent b J) ≤ tilted u v b J

theorem exp_tangent : exp_tangent_stmt := by
  intro u v x b J h p
  have z : 0 < u/v := div_pos h p
  induction J with
  | zero => simp [staircase,spent,tilted]
  | succ j ih =>
    have t (y : ℝ) : Real.exp x * (1-x+y) ≤ Real.exp y := by
      have eq : 1-x+y = y-x+1 := by ring1
      rw [eq]
      apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos x).le).trans
      rw [← Real.exp_add,show x+(y-x)=y by ring1]
    rw [stair_step,tilted]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ih z.le) (t _))
    rw [rise]
    apply le_of_eq
    linear_combination -(Real.exp x * spent b j) * div_mul_cancel₀ u p.ne'

def sumExp (u v : ℝ) (b : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ range j, Real.exp (rise u v b i)

def concentration (k : ℝ) := min k (1/k)

def spread_stmt : Prop :=
  ∀ (u v : ℝ) (b : ℕ → ℕ) (J : ℕ), 0 < u → 0 < v → 0 < J →
    staircase (u/v) J = max (u/v) 1 ^ (J-1) * staircase (concentration (u/v)) J ∧
    tilted u v b J ≤ max (u/v) 1 ^ (J-1) * sumExp u v b J

theorem spread : spread_stmt := by
  intro u v b J h p a
  let k := u/v
  have z : 0 < k := div_pos h p
  constructor
  · change staircase k J = max k 1 ^ (J-1) * staircase (concentration k) J
    unfold concentration
    rcases le_total k 1 with m|m
    · rw [min_eq_left (m.trans ((one_le_div z).mpr m)),max_eq_right m,one_pow,one_mul]
    rw [min_eq_right (((div_le_one z).mpr m).trans m),max_eq_left m]
    have g (n : ℕ) : k*staircase k n = k^n*staircase (1/k) n := by
      induction n with
      | zero => simp [staircase]
      | succ n ih =>
        have q : staircase k (n+1) = staircase k n+k^n := sum_range_succ _ _
        rw [q,stair_step,pow_succ]
        have e : k*(1/k)=1 := mul_div_cancel₀ _ z.ne'
        linear_combination ih - k^n * staircase (1/k) n * e
    apply mul_left_cancel₀ z.ne'
    rw [g,← mul_assoc,← pow_succ',Nat.sub_add_cancel a]
  · let M := max k 1
    have m : 1 ≤ M := le_max_right _ _
    have i : k ≤ M := le_max_left _ _
    have t (n : ℕ) : tilted u v b (n+1) ≤ M^n * sumExp u v b (n+1) := by
      induction n with
      | zero => simp [sumExp,tilted]
      | succ n ih =>
        have s : 0 ≤ sumExp u v b (n+1) := sum_nonneg fun _ _ => (Real.exp_pos _).le
        have d := (mul_le_mul_of_nonneg_left ih z.le).trans
          (mul_le_mul_of_nonneg_right i (mul_nonneg (pow_nonneg (by linarith) _) s))
        have f := le_mul_of_one_le_left (Real.exp_pos (rise u v b (n+1))).le
          (one_le_pow₀ m (n:=n+1))
        rw [tilted,show sumExp u v b (n+1+1)=sumExp u v b (n+1)+Real.exp (rise u v b (n+1))
            from sum_range_succ _ _,mul_add,pow_succ',mul_assoc]
        rw [pow_succ'] at f
        exact add_le_add d f
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    exact t n

def height (u v : ℝ) (B J : ℕ) := v*B/staircase (u/v) J
def widthAt (u v : ℝ) (J : ℕ) := staircase (concentration (u/v)) J

def tangent_bill_stmt : Prop :=
  ∀ (u v : ℝ) (b : ℕ → ℕ) (J : ℕ), 0 < u → 0 < v → 0 < J →
    widthAt u v J * Real.exp (height u v (spent b J) J) ≤ sumExp u v b J

theorem tangent_bill : tangent_bill_stmt := by
  intro u v b J h p a
  let x := height u v (spent b J) J
  obtain ⟨y,z⟩ := spread u v b J h p a
  have f := exp_tangent u v x b J h p
  have t : staircase (u/v) J*x = v * spent b J :=
    mul_div_cancel₀ _ (stair_pos (div_pos h p) a).ne'
  have g : staircase (u/v) J * (1-x)+v*spent b J = staircase (u/v) J := by linarith
  rw [g,y] at f
  apply le_of_mul_le_mul_left _ (show 0 < max (u/v) 1 ^ (J-1) from
    pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
  exact le_trans (le_of_eq (by unfold widthAt; change _ * (_ * Real.exp x) = _; ring1))
    (f.trans z)

def moving_lower_stmt : Prop :=
  ∀ (u v : ℝ) (b : ℕ → ℕ) (J : ℕ), 0 < u → 0 < v → 0 < J →
    (∀ i < J, 0 < b i) →
    (1-Real.exp (-v))*widthAt u v J * Real.exp (height u v (spent b J) J) ≤ splitPrice u v b J

theorem moving_lower : moving_lower_stmt := by
  intro u v b J h p a pos
  have t := tangent_bill u v b J h p a
  have e : 0 ≤ 1-Real.exp (-v) := sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p)).le
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left t e).trans
  rw [sumExp,mul_sum,splitPrice]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  refine sum_le_sum fun i hi => ?_
  have z : (1:ℝ) ≤ b i := by exact_mod_cast pos i (mem_range.mp hi)
  have m : (v-u)*spent b i ≤ -v+rise u v b i := by
    rw [rise,spend_more,Nat.cast_add]
    nlinarith
  have l := Real.exp_le_exp.mpr m
  have q : Real.exp (rise u v b i) = Real.exp ((v-u)*spent b i) * Real.exp (v*b i) := by
    rw [← Real.exp_add,rise,spend_more,Nat.cast_add]
    congr 1
    ring1
  rw [Real.exp_add] at l
  linarith

def dividing_batch_stmt : Prop :=
  ∀ (q r : ℝ) (a b : ℕ), 0 < q → q < r → 1 < r → 0 < a → 0 < b →
    (r^a-1)+q^a*(r^b-1) < r^(a+b)-1

theorem dividing_batch : dividing_batch_stmt := by
  intro q r a b h p t e f
  have i := pow_lt_pow_left₀ p h.le e.ne'
  have j := one_lt_pow₀ t f.ne'
  rw [pow_add]
  nlinarith [mul_pos (sub_pos.mpr i) (sub_pos.mpr j)]

lemma geometric_reverse {k : ℝ} (p : 0 < k) (J : ℕ) :
    k*staircase k J = k^J * staircase (1/k) J := by
  induction J with
  | zero => simp [staircase]
  | succ n ih =>
    have q : staircase k (n+1) = staircase k n+k^n := sum_range_succ _ _
    rw [q,stair_step,pow_succ]
    have e : k*(1/k)=1 := mul_div_cancel₀ _ p.ne'
    linear_combination ih - k^n * staircase (1/k) n * e

def concentration_info_stmt : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v →
    0 < concentration (u/v) ∧ concentration (u/v) ≤ 1 ∧
    max u v * (1-concentration (u/v)) = |v-u|

theorem concentration_info : concentration_info_stmt := by
  intro u v h p
  unfold concentration
  have f := div_pos h p
  rcases le_total u v with e|e
  · have m := (div_le_one p).mpr e
    rw [min_eq_left (m.trans ((one_le_div f).mpr m)),max_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
    exact ⟨f,m,by rw [mul_sub,mul_one,mul_div_cancel₀ _ p.ne']⟩
  have m := (one_le_div p).mpr e
  rw [min_eq_right (((div_le_one f).mpr m).trans m),max_eq_left e,
    abs_of_nonpos (sub_nonpos.mpr e),neg_sub,one_div,inv_div]
  exact ⟨div_pos p h,(div_le_one h).mpr e,by rw [mul_sub,mul_one,mul_div_cancel₀ _ h.ne']⟩

lemma staircase_le {q : ℝ} (a : 0 ≤ q) (b : q ≤ 1) (J : ℕ) : staircase q J ≤ J := by
  calc
    _ ≤ ∑ _ ∈ range J, (1:ℝ) := sum_le_sum fun _ _ => pow_le_one₀ a b
    _ = _ := by simp

def width_bound_stmt : Prop :=
  ∀ (u v : ℝ) (J : ℕ), 0 < u → 0 < v → 0 < J →
    staircase (Real.exp (-|v-u|)) J ≤ (1+(1+|v-u|)/max u v)*widthAt u v J

theorem width_bound : width_bound_stmt := by
  intro u v J h p e
  let D := |v-u|
  let m := max u v
  let τ := concentration (u/v)
  let q := Real.exp (-D)
  let W := staircase τ J
  let H := staircase q J
  have j : 0 < (J:ℝ) := by positivity
  have a : 0 < m := lt_of_lt_of_le h (le_max_left _ _)
  have d : 0 ≤ D := abs_nonneg _
  obtain ⟨l,t,w⟩ := concentration_info u v h p
  have y : 0 < W := stair_pos l e
  have z : 0 < q := Real.exp_pos _
  have b : 0 < H := stair_pos z e
  have k : H ≤ J := staircase_le z.le (Real.exp_le_one_iff.mpr (by linarith : -D ≤ 0)) J
  have f : D*H ≤ 1+D := by
    have c : (1+D)*q ≤ 1 := by
      unfold q
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp D]
    have i := mul_le_mul_of_nonneg_right c b.le
    have g := stair_geom q J
    change (1-q)*H=1-q^J at g
    have o := mul_nonneg (by linarith : 0 ≤ 1+D) (pow_nonneg z.le J)
    linarith [congrArg (fun x => (1+D)*x) g]
  have s (i : ℕ) (hi : i < J) : 1-τ^i ≤ (1-τ)*W := by
    have r : staircase τ i ≤ W := sum_le_sum_of_subset_of_nonneg (range_mono hi.le)
      (fun _ _ _ => pow_nonneg l.le _)
    rw [← stair_geom]
    exact mul_le_mul_of_nonneg_left r (sub_nonneg.mpr t)
  have o : (J:ℝ)-W ≤ J*((1-τ)*W) := by
    have c := sum_le_sum (s:=range J) fun i hi => s i (mem_range.mp hi)
    simpa [sum_sub_distrib,W,staircase] using c
  have n : H*(1-τ) ≤ (1+D)/m := by
    rw [le_div_iff₀ a]
    change m*(1-τ)=D at w
    rw [mul_assoc,mul_comm (1-τ),w,mul_comm]
    exact f
  change H ≤ (1+(1+D)/m)*W
  apply le_of_mul_le_mul_left _ j
  linarith [mul_le_mul_of_nonneg_right o b.le,
    mul_le_mul_of_nonneg_right n (mul_nonneg j.le y.le),mul_le_mul_of_nonneg_right k y.le]

def max_term_stmt : Prop :=
  ∀ (u v : ℝ) (J : ℕ), 0 < u → 0 < v → 0 < J →
    staircase (Real.exp (v-u)) J ≤
      Real.exp (height u v J J) * staircase (Real.exp (-|v-u|)) J

theorem max_term : max_term_stmt := by
  intro u v J h p a
  have z := div_pos h p
  have c := stair_pos z a
  rcases le_total v u with t|t
  · rw [abs_of_nonpos (sub_nonpos.mpr t),neg_neg]
    exact le_mul_of_one_le_left (stair_pos (Real.exp_pos _) a).le
      (Real.one_le_exp (div_nonneg (by positivity) c.le))
  have n : v-u ≤ v/staircase (u/v) J := by
    rw [le_div_iff₀ c]
    have w : v*(u/v) = u := mul_div_cancel₀ _ p.ne'
    linarith only [congrArg (fun b => v*b) (stair_geom (u/v) J),
      mul_nonneg p.le (pow_nonneg z.le J),congrArg (fun b => b*staircase (u/v) J) w]
  have k : Real.exp (v-u)^J ≤ Real.exp (height u v J J) := by
    rw [← exp_units,Real.exp_le_exp,height]
    simpa [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α:=ℝ) J)
  rw [abs_of_nonneg (sub_nonneg.mpr t),Real.exp_neg,← one_div]
  apply le_trans (le_mul_of_one_le_left (stair_pos (Real.exp_pos (v-u)) a).le
    (Real.one_le_exp (sub_nonneg.mpr t)))
  rw [geometric_reverse (Real.exp_pos (v-u))]
  exact mul_le_mul_of_nonneg_right k (stair_pos (by positivity) a).le

def throughTie (u v : ℝ) := 1+Real.exp (v+u)*(1+(1+|v-u|)/max u v)

def moving_upper_stmt : Prop :=
  ∀ (u v : ℝ) (B J : ℕ), 0 < u → 0 < v → 0 < J → J ≤ B →
    let b := batch (u/v) B J
    spent b J = B ∧ (∀ i, 0 < b i) ∧
    splitPrice u v b J ≤ throughTie u v * widthAt u v J * Real.exp (height u v B J)

theorem moving_upper : moving_upper_stmt := by
  intro u v B J h p a e b
  have t := div_pos h p
  have c := round_budget (u/v) B J t a e
  refine ⟨c.2,fun i => (c.1 i).2,?_⟩
  have z := sum_le_sum (s:=range J) (fun i _ => rounded_terms u v B J i h p a e)
  rw [← mul_sum] at z
  have m := (max_term u v J h p a).trans
    (mul_le_mul_of_nonneg_left (width_bound u v J h p a) (Real.exp_pos _).le)
  have f := z.trans (mul_le_mul_of_nonneg_left m (Real.exp_pos _).le)
  let M := Real.exp (height u v B J)
  have y : 1 ≤ M :=
    Real.one_le_exp (div_nonneg (by positivity) (stair_pos t a).le)
  have l : 1 ≤ widthAt u v J := by
    have q := (concentration_info u v h p).1
    simpa using (single_le_sum (f:=fun i : ℕ => concentration (u/v)^i)
      (fun i _ => pow_nonneg q.le _) (mem_range.mpr a))
  have w : Real.exp (v*leftover (u/v) B J+v+u) * Real.exp (height u v J J) =
      Real.exp (v+u)*M := by
    unfold M height leftover
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring1
  rw [← mul_assoc,w] at f
  have j := one_le_mul_of_one_le_of_one_le l y
  unfold splitPrice throughTie b
  change _ ≤ _ * M
  linarith only [j,f]

def feedbackScale (u v : ℝ) (B J : ℕ) :=
  B * concentration (u/v)^J / widthAt u v J

def gap_rate_stmt : Prop :=
  ∀ (u v : ℝ) (B J : ℕ), 0 < u → 0 < v → 0 < J →
    height u v B J = max 0 (v-u)*B + max u v * feedbackScale u v B J

theorem gap_rate : gap_rate_stmt := by
  intro u v B J h p a
  have z := div_pos h p
  have c := stair_pos z a
  unfold height feedbackScale widthAt concentration
  rcases le_total u v with t|t
  · have r := (div_le_one p).mpr t
    rw [min_eq_left (r.trans ((one_le_div z).mpr r)),max_eq_right t,
      max_eq_right (sub_nonneg.mpr t)]
    have m := stair_geom (u/v) J
    have w := mul_div_cancel₀ u p.ne'
    apply (div_eq_iff c.ne').mpr
    rw [add_mul,mul_assoc v,div_mul_cancel₀ _ c.ne']
    linarith only [congrArg (fun y => v * B * y) m,
      congrArg (fun y => y*B*staircase (u/v) J) w]
  have r := (one_le_div p).mpr t
  rw [min_eq_right (((div_le_one z).mpr r).trans r),max_eq_left t,
    max_eq_left (sub_nonpos.mpr t),zero_mul,zero_add,← mul_div_assoc]
  have e := geometric_reverse z J
  have w := pow_pos z J
  have b := stair_pos (div_pos zero_lt_one z) a
  rw [div_eq_div_iff c.ne' b.ne',one_div,inv_pow]
  apply mul_left_cancel₀ w.ne'
  calc
    _ = v*B*((u/v)^J*staircase (1/(u/v)) J) := by ring_nf
    _ = u*B*staircase (u/v) J := by
      rw [← e]; field_simp
    _ = _ := by field_simp

def relative_width_stmt : Prop :=
  ∀ (u v : ℝ) (B J : ℕ), 0 < u → 0 < v → 0 < J → J ≤ B →
    0 < feedbackScale u v B J ∧ feedbackScale u v B B ≤ 1 ∧
    widthAt u v J ≤ widthAt u v B ∧
    widthAt u v B ≤ widthAt u v J*(1+feedbackScale u v B J)

theorem relative_width : relative_width_stmt := by
  intro u v B J h p a e
  obtain ⟨l,t,_⟩ := concentration_info u v h p
  let τ := concentration (u/v)
  have d : 0 < B := a.trans_le e
  have q := stair_pos l a
  have w := stair_pos l d
  have m : (B:ℝ) * τ^B ≤ staircase τ B := by
    have z := sum_le_sum (s:=range B) (f:=fun _ => τ^B) (g:=fun i => τ^i)
      (fun i hi => pow_le_pow_of_le_one l.le t (mem_range.mp hi).le)
    simpa [staircase] using z
  unfold feedbackScale widthAt
  refine ⟨by positivity,(div_le_one w).mpr m,?_,?_⟩
  · exact sum_le_sum_of_subset_of_nonneg (range_mono e) (fun _ _ _ => pow_nonneg l.le _)
  rw [mul_add,mul_one,mul_div_cancel₀ _ q.ne']
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [staircase,staircase,sum_range_add]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _ ∈ range n, τ^J :=
      sum_le_sum fun i _ => pow_le_pow_of_le_one l.le t (Nat.le_add_right J i)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left n J) (pow_nonneg l.le _)

def gap_formula_stmt : Prop :=
  ∀ (u v : ℝ) (B J : ℕ), 0 < u → 0 < v →
    let τ := concentration (u/v)
    (τ=1 → feedbackScale u v B J = B/(J:ℝ)) ∧
    (τ<1 → feedbackScale u v B J = B*(1-τ)/((1/τ)^J-1))

theorem gap_formula : gap_formula_stmt := by
  intro u v B J h p τ
  have z : 0 < τ := (concentration_info u v h p).1
  change ((τ=1 → (B:ℝ)*τ^J/staircase τ J = _) ∧ (τ<1 → (B:ℝ)*τ^J/staircase τ J = _))
  constructor
  · intro e
    simp [e,staircase]
  intro e
  have f := stair_geom τ J
  have w : staircase τ J = (1-τ^J)/(1-τ) :=
    (eq_div_iff (sub_pos.mpr e).ne').mpr (by linarith)
  have eq : (1/τ)^J-1 = (1-τ^J)/τ^J := by
    rw [div_pow,one_pow,div_sub' (pow_pos z J).ne',mul_one]
  rw [eq,w,div_div_eq_mul_div,div_div_eq_mul_div]
  ring1

/- Multiple accepted answers. Symbols of zero mixture probability can
be assigned the old posterior without affecting any of the identities.
The normalizer d is M for the advancing chain and M+H for killed paths. -/
structure Panel (X I : Type) [Fintype X] where
  f : I → X → ℝ
  goal : I → ℝ
  nn : ∀ i x, 0 ≤ f i x
  gn : ∀ i, 0 ≤ goal i
  cap : ∀ i, (∑ x, f i x) + goal i ≤ 1

section Events
variable {X I : Type} [Fintype X] [Fintype I] (F : Panel X I) (w : Law I)

def decoys (i : I) := ∑ x, F.f i x
def gross := avg w (decoys F)
def clockRate := gross F w + avg w F.goal
def evidence (x : X) := avg w (fun i => F.f i x)

omit [Fintype I] in
lemma decoys_nn (i : I) : 0 ≤ decoys F i := sum_nonneg fun x _ => F.nn i x

lemma component (x : X) (i : I) : w.p i * F.f i x ≤ evidence F w x :=
  single_le_sum (f:=fun j => w.p j * F.f j x)
    (fun j _ => mul_nonneg (w.pos j) (F.nn j x)) (mem_univ i)

lemma gross_nn : 0 ≤ gross F w :=
  sum_nonneg fun i _ => mul_nonneg (w.pos i) (decoys_nn F i)

lemma clock_bounds : gross F w ≤ clockRate F w ∧ clockRate F w ≤ 1 := by
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (w.pos i) (F.gn i))
  rw [clockRate,gross,← avg_add]
  exact (avg_le w (y:=fun _ => 1) F.cap).trans (avg_const w 1).le

def revised (x : X) : Law I :=
  if h : 0 < evidence F w x then
    ⟨fun i => w.p i*F.f i x/evidence F w x,
      fun i => div_nonneg (mul_nonneg (w.pos i) (F.nn i x)) h.le,by
        rw [← sum_div]
        exact div_self h.ne'⟩
  else w

lemma revised_cancel (x : X) (i : I) :
    evidence F w x * (revised F w x).p i = w.p i * F.f i x := by
  have b := component F w x i
  have t := mul_nonneg (w.pos i) (F.nn i x)
  unfold revised
  split
  · rename_i h
    exact mul_div_cancel₀ _ h.ne'
  rename_i h
  have d := le_of_not_gt h
  rw [le_antisymm d (t.trans b),zero_mul]
  exact le_antisymm t (b.trans d)

def nextMass (d : ℝ) (g : Law I → ℝ) :=
  ∑ x, evidence F w x/d*g (revised F w x)

def event_kernel_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (w : Law I) (d : ℝ),
    (∑ x, evidence F w x) = gross F w ∧
    (∀ i, nextMass F w d (fun a => a.p i) = w.p i * decoys F i / d) ∧
    ∀ (g : I → ℝ), nextMass F w d (fun a => avg a g) =
        avg w (fun i => decoys F i * g i) / d

theorem event_kernel : event_kernel_stmt := by
  intro X I _ _ F w d
  have h (i : I) : nextMass F w d (fun a => a.p i) = w.p i * decoys F i / d := by
    rw [nextMass,decoys,mul_sum,sum_div]
    apply sum_congr rfl
    intro x _
    rw [div_mul_eq_mul_div,revised_cancel]
  refine ⟨?_,h,?_⟩
  · simp only [evidence,avg,gross,decoys,mul_sum]
    rw [sum_comm]
  intro g
  unfold nextMass avg
  simp only [mul_sum]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro i _
  simp_rw [← mul_assoc,← sum_mul]
  change nextMass F w d (fun a => a.p i)*g i = _
  rw [h,div_mul_eq_mul_div,mul_assoc]

end Events

section Dispersion
variable {X I : Type} [Fintype X] [Fintype I] (F : Panel X I) (w : Law I)

def varianceMass := avg w (fun i => (decoys F i-gross F w)^2)

lemma avg_distance (a : ℝ) :
    avg w (fun i => (a-decoys F i)^2) = (a-gross F w)^2+varianceMass F w := by
  have e (z : ℝ) : avg w (fun i => (z-decoys F i)^2) =
      z^2-(2*z)*gross F w + avg w (fun i => decoys F i*decoys F i) := by
    calc
      _ = avg w (fun i => (z^2-(2*z)*decoys F i)+decoys F i*decoys F i) :=
        avg_congr w fun _ => by ring
      _ = _ := by rw [avg_add,avg_sub,avg_const,avg_scale]; rfl
  have b : varianceMass F w = avg w (fun i => (gross F w-decoys F i)^2) :=
    avg_congr w fun _ => by ring
  rw [b,e,e]
  ring

def advancing_drift_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (w : Law I),
    0 < gross F w →
    (∑ x, evidence F w x/gross F w) = 1 ∧
    nextMass F w (gross F w) (gross F) - gross F w = varianceMass F w / gross F w ∧
    0 ≤ varianceMass F w ∧
    avg w (fun i => avg w (fun k => (decoys F i-decoys F k)^2)) = 2 * varianceMass F w

theorem advancing_drift : advancing_drift_stmt := by
  intro X I _ _ F w h
  have t := event_kernel X I F w (gross F w)
  refine ⟨by rw [← sum_div,t.1,div_self h.ne'],?_,sum_nonneg
    (fun i _ => mul_nonneg (w.pos i) (sq_nonneg _)),?_⟩
  · have b : varianceMass F w =
        avg w (fun i => decoys F i*decoys F i) - gross F w^2 := by
      have y := avg_distance F w 0
      simp only [zero_sub,neg_sq] at y
      simp only [sq] at y ⊢
      linarith
    change nextMass F w _ (fun a => avg a (decoys F)) - _ = _
    rw [t.2.2,b]
    field_simp
  simp_rw [avg_distance]
  rw [avg_add,avg_const, two_mul]
  rfl

def separatedMass (γ : ℝ) :=
  ∀ i k, decoys F i = decoys F k ∨ γ ≤ |decoys F i-decoys F k|

lemma absolute_gap (γ : ℝ) (p : 0 < γ) (s : separatedMass F γ) (i : I) :
    γ * |decoys F i-gross F w| ≤ (decoys F i-gross F w)^2 + varianceMass F w := by
  rw [← avg_distance]
  have z : decoys F i-gross F w = avg w (fun k => decoys F i-decoys F k) := by
    rw [avg_sub,avg_const]
    rfl
  rw [z]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) p.le).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [abs_mul,abs_of_nonneg (w.pos k),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (w.pos k)
  rcases s i k with e|e
  · simp [e]
  exact (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])

def summable_budget_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (w : Law I)
    (γ : ℝ), 0 < γ → separatedMass F γ → 0 < gross F w →
    γ * (∑ i, |nextMass F w (gross F w) (fun a => a.p i) - w.p i|) ≤
      2*(nextMass F w (gross F w) (gross F)-gross F w)

theorem summable_budget : summable_budget_stmt := by
  intro X I _ _ F w γ p s h
  have c := advancing_drift X I F w h
  have b := (event_kernel X I F w (gross F w)).2.1
  rw [c.2.1,← mul_div_assoc,← c.2.2.2,avg,sum_div,mul_sum]
  apply sum_le_sum
  intro i _
  rw [b,show w.p i*decoys F i/gross F w-w.p i =
      w.p i*(decoys F i-gross F w)/gross F w by field_simp,
      abs_div,abs_mul,abs_of_nonneg h.le,abs_of_nonneg (w.pos i),← mul_div_assoc,
      mul_left_comm,avg_distance]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (absolute_gap F w γ p s i) (w.pos i)) h.le

end Dispersion

/- Probability mass at the end of a finite cylinder. Both products
charge their normalizers along the same Bayesian path. -/
section Paths
variable {X I : Type} [Fintype X] [Fintype I] (F : Panel X I)

def evolve : Law I → List X → Law I
  | w, [] => w
  | w, x::xs => evolve (revised F w x) xs

def scorePath (d : Law I → X → ℝ) : Law I → List X → ℝ
  | _, [] => 1
  | w, x::xs => d w x * scorePath d (revised F w x) xs

def rawPath (i : I) : List X → ℝ
  | [] => 1
  | x::xs => F.f i x * rawPath i xs

def iidPath (i : I) : List X → ℝ
  | [] => 1
  | x::xs => F.f i x/decoys F i * iidPath i xs

def bayes_cylinder_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (w : Law I) (s : List X),
    let Z := scorePath F (evidence F) w s
    Z = ∑ i, w.p i * rawPath F i s ∧
      ∀ i, Z * (evolve F w s).p i = w.p i * rawPath F i s

theorem bayes_cylinder : bayes_cylinder_stmt := by
  intro X I _ _ F w s Z
  have h (i : I) : Z * (evolve F w s).p i = w.p i * rawPath F i s := by
    unfold Z
    induction s generalizing w with
    | nil => simp [scorePath,evolve,rawPath]
    | cons x xs ih =>
      rw [scorePath,evolve,mul_assoc,ih,← mul_assoc,revised_cancel,rawPath,mul_assoc]
  refine ⟨?_,h⟩
  simp_rw [← h]
  rw [← mul_sum,(evolve F w s).mass,mul_one]

def advancing (w : Law I) (x : X) := evidence F w x/gross F w
def surviveStep (w : Law I) (_ : X) := gross F w/clockRate F w
def densityStep (i : I) (w : Law I) (_ : X) := decoys F i/clockRate F w

lemma event_cancel (w : Law I) (x : X) (i : I) (h : 0 < decoys F i) :
    advancing F w x * surviveStep F w x * (revised F w x).p i =
      w.p i*(F.f i x/decoys F i)*densityStep F i w x := by
  have r : evidence F w x * (revised F w x).p i = w.p i * F.f i x :=
    revised_cancel F w x i
  unfold advancing surviveStep densityStep
  by_cases t : gross F w = 0
  · have e := single_le_sum (f:=fun k => w.p k*decoys F k)
      (fun k _ => mul_nonneg (w.pos k) (decoys_nn F k)) (mem_univ i)
    have b : w.p i = 0 := le_antisymm (le_of_mul_le_mul_right
      (by rw [zero_mul]; exact e.trans t.le) h) (w.pos i)
    simp [t,b]
  rw [div_mul_div_comm,div_mul_eq_mul_div]
  calc
    _ = (evidence F w x * (revised F w x).p i)/clockRate F w := by
      rw [mul_right_comm, mul_comm (gross F w) (clockRate F w),mul_div_mul_right _ _ t]
    _ = _ := by rw [r,← mul_div_assoc,mul_assoc (w.p i) (_ / _) (decoys F i),
      div_mul_cancel₀ _ h.ne']

def likelihood_cylinder_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (w : Law I)
    (i : I), 0 < decoys F i → ∀ s : List X,
    scorePath F (advancing F) w s * scorePath F (surviveStep F) w s *
      (evolve F w s).p i = w.p i * iidPath F i s * scorePath F (densityStep F i) w s

theorem likelihood_cylinder : likelihood_cylinder_stmt := by
  intro X I _ _ F w i h s
  induction s generalizing w with
  | nil => simp [evolve,scorePath,iidPath]
  | cons x xs ih =>
    rw [scorePath,scorePath,evolve,iidPath,scorePath,mul_mul_mul_comm,mul_assoc,
      ih,← mul_assoc,← mul_assoc,event_cancel F w x i h]
    ring

def likelihood_event_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (w : Law I)
    (i : I), 0 < decoys F i → ∀ (S : Finset (List X)),
      (∑ s ∈ S, scorePath F (advancing F) w s * scorePath F (surviveStep F) w s *
        (evolve F w s).p i) =
          w.p i * ∑ s ∈ S, iidPath F i s * scorePath F (densityStep F i) w s

theorem likelihood_event : likelihood_event_stmt := by
  intro X I _ _ F w i h S
  rw [mul_sum]
  exact sum_congr rfl fun s _ =>
    (likelihood_cylinder X I F w i h s).trans (mul_assoc _ _ _)

end Paths

/- Pathwise part of posterior concentration. The hypothesis on the
stream requires recurrence only for symbols of positive limiting mass. -/
def posterior_vertex_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (w : ℕ → Law I)
    (x : ℕ → X) (π : Law I), Function.Injective F.f →
    (∀ n, w (n+1) = revised F (w n) (x n)) →
    (∀ i, Tendsto (fun n => (w n).p i) atTop (𝓝 (π.p i))) →
    (∀ a, 0 < evidence F π a → ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧ ∀ n, x (t n) = a) →
    ∃ i, π.p i = 1 ∧ ∀ k, k ≠ i → π.p k = 0

theorem posterior_vertex : posterior_vertex_stmt := by
  intro X I _ _ F w x π distinct step cv recurs
  have fixed (i : I) (h : 0 < π.p i) (a : X) : evidence F π a = F.f i a := by
    by_cases t : 0 < evidence F π a
    · obtain ⟨s,u,v⟩ := recurs a t
      have l : Tendsto (fun n => evidence F (w (s n)) a) atTop (𝓝 (evidence F π a)) :=
        tendsto_finset_sum _ fun j _ => ((cv j).comp u).mul_const (F.f j a)
      have d : Tendsto (fun n => s n+1) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_succ (s n)) u
      have c : Tendsto (fun n => evidence F (w (s n)) a * (w (s n+1)).p i)
          atTop (𝓝 (π.p i*F.f i a)) := by
        refine (((cv i).comp u).mul_const (F.f i a)).congr' ?_
        filter_upwards with n
        rw [step,v,revised_cancel]
        rfl
      have b := tendsto_nhds_unique (l.mul ((cv i).comp d)) c
      exact mul_right_cancel₀ h.ne' (b.trans (mul_comm _ _))
    have e := component F π a i
    have y := le_of_not_gt t
    have b : F.f i a = 0 := le_antisymm
      (le_of_mul_le_mul_left (by rw [mul_zero]; exact e.trans y) h) (F.nn i a)
    rw [b] at e ⊢
    rw [mul_zero] at e
    exact le_antisymm y e
  have ne : ∃ i, 0 < π.p i := by
    by_contra! t
    have z : (∑ i, π.p i) ≤ 0 := sum_nonpos (fun i _ => t i)
    rw [π.mass] at z
    norm_num at z
  obtain ⟨i,h⟩ := ne
  have e (k : I) (u : k ≠ i) : π.p k = 0 := by
    exact le_antisymm (le_of_not_gt fun t => u (distinct
      (funext fun a => (fixed k t a).symm.trans (fixed i h a)))) (π.pos k)
  refine ⟨i,?_,e⟩
  have b := π.mass
  rw [sum_eq_single_of_mem i (mem_univ i) (fun k _ => e k)] at b
  exact b

section Control
variable {X I : Type} [Fintype X] [Fintype I] (F : Panel X I)

def densitySeries (w : ℕ → Law I) (i : I) (n : ℕ) :=
  ∏ t ∈ range n, (decoys F i/clockRate F (w t))

lemma variance_nn (w : Law I) : 0 ≤ varianceMass F w :=
  sum_nonneg (fun j _ => mul_nonneg (w.pos j) (sq_nonneg _))

lemma density_cost (w : Law I) (i : I) (γ : ℝ) (p : 0 < γ)
    (s : separatedMass F γ) (h : 0 < decoys F i) (a : 1/2 ≤ w.p i) :
    decoys F i / clockRate F w ≤ Real.exp (6/(γ*decoys F i) * varianceMass F w) := by
  have e : w.p i * decoys F i ≤ gross F w :=
    single_le_sum (f:=fun j => w.p j*decoys F j)
      (fun j _ => mul_nonneg (w.pos j) (decoys_nn F j)) (mem_univ i)
  have b : w.p i * (decoys F i-gross F w)^2 ≤ varianceMass F w :=
    single_le_sum (f:=fun j => w.p j*(decoys F j-gross F w)^2)
      (fun j _ => mul_nonneg (w.pos j) (sq_nonneg _)) (mem_univ i)
  have t := absolute_gap F w γ p s i
  have c : γ * (decoys F i-gross F w) ≤ 3 * varianceMass F w := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (decoys F i-gross F w)) p.le,
      mul_le_mul_of_nonneg_right a (sq_nonneg (decoys F i-gross F w))]
  have q : decoys F i/2 ≤ gross F w := by linarith [mul_le_mul_of_nonneg_right a h.le]
  have j := (clock_bounds F w).1
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [div_le_iff₀ (show 0 < clockRate F w by linarith)]
  have u := mul_le_mul_of_nonneg_left (q.trans j)
    (show 0 ≤ 6/(γ*decoys F i)*varianceMass F w from
      mul_nonneg (by positivity) (variance_nn F w))
  have k : 6/(γ*decoys F i)*varianceMass F w*(decoys F i/2) =
      3*varianceMass F w/γ := by field_simp; ring
  rw [k] at u
  have m : decoys F i-gross F w ≤ 3*varianceMass F w/γ :=
    (le_div_iff₀ p).mpr (by rw [mul_comm]; exact c)
  linarith

def bounded_density_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I)
    (w : ℕ → Law I) (γ : ℝ) (i : I), 0 < γ → separatedMass F γ → 0 < decoys F i →
    Tendsto (fun n => (w n).p i) atTop (𝓝 1) →
    Summable (fun n => varianceMass F (w n)) →
    ∃ C, ∀ᶠ n in atTop, densitySeries F w i n ≤ C

theorem bounded_density : bounded_density_stmt := by
  intro X I _ _ F w γ i p s h t summ
  obtain ⟨N,b⟩ := eventually_atTop.1 (t.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  let c := 6/(γ*decoys F i)
  have cp : 0 ≤ c := by unfold c; positivity
  have pos (n : ℕ) : 0 ≤ densitySeries F w i n := prod_nonneg fun j _ =>
    div_nonneg h.le ((gross_nn F (w j)).trans (clock_bounds F (w j)).1)
  have e (n : ℕ) (hn : N ≤ n) : densitySeries F w i n ≤
      densitySeries F w i N * Real.exp (c * ∑ j ∈ range n, varianceMass F (w j)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact le_mul_of_one_le_right (pos N) (Real.one_le_exp
        (mul_nonneg cp (sum_nonneg fun j _ => variance_nn F (w j))))
    | succ n hn ih =>
      rw [show densitySeries F w i (n+1) =
        densitySeries F w i n * (decoys F i / clockRate F (w n)) from prod_range_succ _ _,
        sum_range_succ,mul_add,Real.exp_add,← mul_assoc]
      exact mul_le_mul ih (density_cost F (w n) i γ p s h (b n hn))
        (div_nonneg h.le ((gross_nn F (w n)).trans (clock_bounds F (w n)).1))
        (mul_nonneg (pos N) (Real.exp_pos _).le)
  refine ⟨densitySeries F w i N * Real.exp (c * ∑' j, varianceMass F (w j)),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (e n hn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (summ.sum_le_tsum _ (fun j _ => variance_nn F (w j))) cp)) (pos N))

end Control

/- Log tests are made on the support. A rival missing a support
point is not a tie even though log 0 is totalized in the library. -/
section Ties
variable {X I : Type} [Fintype X] (F : Panel X I)

def coversRow (i k : I) := ∀ x, 0 < F.f i x → 0 < F.f k x
def logEdge (i k : I) (x : X) := Real.log (F.f k x/F.f i x)
def driftLog (i k : I) := ∑ x, F.f i x * logEdge F i k x
def tiedRow (i k : I) := i ≠ k ∧ coversRow F i k ∧ driftLog F i k = 0
def separates (i : I) :=
  ∃ η : Law X, (∀ x, 0 < η.p x → 0 < F.f i x) ∧
    ∀ k, tiedRow F i k → avg η (logEdge F i k) < 0

lemma log_line (a b : ℝ) (p : 0 ≤ a) (q : 0 ≤ b) (c : 0 < a → 0 < b) :
    a*Real.log (b/a) ≤ b-a ∧ (a ≠ b → a*Real.log (b/a) < b-a) := by
  rcases p.eq_or_lt with e|e
  · subst a
    refine ⟨by simpa using q,fun h => ?_⟩
    simpa using lt_of_le_of_ne q h
  have z := div_pos (c e) e
  have t : b-a = a*(b/a-1) := by rw [mul_sub,mul_div_cancel₀ _ e.ne',mul_one]
  rw [t]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos z) p,fun h =>
    mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos z ?_) e⟩
  exact fun u => h ((div_eq_one_iff_eq e.ne').mp u).symm

def heavier_rival_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] (F : Panel X I) (i k : I), F.f i ≠ F.f k →
    coversRow F i k → driftLog F i k < decoys F k-decoys F i ∧
      (0 ≤ driftLog F i k → decoys F i < decoys F k)

theorem heavier_rival : heavier_rival_stmt := by
  intro X I _ F i k ne h
  have b : driftLog F i k < decoys F k-decoys F i := by
    rw [decoys,decoys,← sum_sub_distrib]
    apply sum_lt_sum
    · intro x _
      exact (log_line _ _ (F.nn i x) (F.nn k x) (h x)).1
    have e : ∃ x, F.f i x ≠ F.f k x := by
      by_contra! t
      exact ne (funext t)
    obtain ⟨x,p⟩ := e
    exact ⟨x,mem_univ _,(log_line _ _ (F.nn i x) (F.nn k x) (h x)).2 p⟩
  exact ⟨b,fun a => by linarith⟩

def compare_product_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] (F : Panel X I) (i k : I) (r : ℝ) (n : X → ℕ),
    0 < r → coversRow F i k → (∀ x, (n x : ℝ) = r*F.f i x) →
    let a := ∏ x, (F.f k x/F.f i x)^(n x)
    (a < 1 ↔ driftLog F i k < 0) ∧ (a = 1 ↔ driftLog F i k = 0) ∧
    (1 < a ↔ 0 < driftLog F i k)

theorem compare_product : compare_product_stmt := by
  intro X I _ F i k r n p c e a
  have h (x : X) : 0 < (F.f k x/F.f i x)^(n x) := by
    rcases (F.nn i x).eq_or_lt with t|t
    · have z := e x
      rw [← t,mul_zero,Nat.cast_eq_zero] at z
      rw [z,pow_zero]
      exact one_pos
    exact pow_pos (div_pos (c x t) t) _
  have b : 0 < a := prod_pos fun x _ => h x
  have y : Real.log a = r*driftLog F i k := by
    unfold a
    rw [Real.log_prod _ _ (fun x _ => (h x).ne'),driftLog,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [Real.log_pow,e,mul_assoc]
    rfl
  have d : Real.log 1 = r*0 := by simp
  exact ⟨by rw [← Real.log_lt_log_iff b one_pos,y,d,mul_lt_mul_iff_right₀ p],
    by
      rw [← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr b) (Set.mem_Ioi.mpr one_pos),y,d]
      exact ⟨fun u => mul_left_cancel₀ p.ne' u,fun u => by rw [u]⟩,
    by rw [← Real.log_lt_log_iff one_pos b,d,y,mul_lt_mul_iff_right₀ p]⟩

end Ties

/- Empirical frequencies turn failure of strict separation into
a pathwise lower bound, with no uniform slack assumption. -/
section Frequencies
variable {X I : Type} [Fintype X] (F : Panel X I)

def visits : List X → X → ℝ
  | [], _ => 0
  | x::s, a => bit (a=x) + visits s a

omit [Fintype X] in
lemma visits_nn (s : List X) (a : X) : 0 ≤ visits s a := by
  induction s with
  | nil => exact le_rfl
  | cons x s ih =>
    rw [visits]
    refine add_nonneg ?_ ih
    unfold bit
    split <;> norm_num

lemma visits_total (s : List X) : (∑ a, visits s a) = (s.length:ℝ) := by
  induction s with
  | nil => simp [visits]
  | cons x s ih => simp [visits,bit,sum_add_distrib,ih,add_comm]

def empirical (s : List X) (p : 0 < (s.length:ℝ)) : Law X :=
  ⟨fun a => visits s a/s.length,fun a => div_nonneg (visits_nn s a) p.le,
    by rw [← sum_div,visits_total,div_self p.ne']⟩

lemma raw_nn (i : I) (s : List X) : 0 ≤ rawPath F i s := by
  induction s with
  | nil => exact zero_le_one
  | cons x s ih => exact mul_nonneg (F.nn i x) ih

lemma raw_positive (i : I) (x : X) (s : List X) (h : 0 < rawPath F i (x::s)) :
    0 < F.f i x ∧ 0 < rawPath F i s :=
  ⟨pos_of_mul_pos_left h (raw_nn F i s),pos_of_mul_pos_right h (F.nn i x)⟩

lemma visits_support (i : I) (s : List X) (a : X)
    (p : 0 < rawPath F i s) (e : 0 < visits s a) : 0 < F.f i a := by
  induction s with
  | nil => exact False.elim (lt_irrefl _ e)
  | cons x s ih =>
    have h := raw_positive F i x s p
    by_cases b : a=x
    · rw [b]; exact h.1
    exact ih h.2 (by simpa [visits,bit,b] using e)

def empirical_odds_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] (F : Panel X I) (i k : I) (s : List X),
    0 < rawPath F i s → coversRow F i k →
      0 < rawPath F k s ∧
      Real.log (rawPath F k s/rawPath F i s) = ∑ x, visits s x * logEdge F i k x

theorem empirical_odds : empirical_odds_stmt := by
  intro X I _ F i k s p c
  induction s with
  | nil => simp [rawPath,visits]
  | cons x s ih =>
    obtain ⟨a,b⟩ := raw_positive F i x s p
    obtain ⟨h,g⟩ := ih b
    have q := c x a
    refine ⟨mul_pos q h,?_⟩
    rw [rawPath,rawPath,mul_div_mul_comm,Real.log_mul (div_pos q a).ne'
      (div_pos h b).ne',g]
    simp [visits,add_mul,sum_add_distrib,bit,logEdge]

def unavoidable_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] (F : Panel X I) (i : I) (s : List X),
    0 < decoys F i → 0 < rawPath F i s → ¬separates F i →
      ∃ k, tiedRow F i k ∧ rawPath F i s ≤ rawPath F k s

theorem unavoidable : unavoidable_stmt := by
  intro X I _ F i s h t no
  have bad (v : Law X) (hv : ∀ a, 0 < v.p a → 0 < F.f i a) :
      ∃ k, tiedRow F i k ∧ 0 ≤ avg v (logEdge F i k) := by
    by_contra! q
    exact no ⟨v,hv,q⟩
  by_cases e : s=[]
  · let v : Law X := ⟨fun a => F.f i a/decoys F i,
      fun a => div_nonneg (F.nn i a) h.le,by rw [← sum_div]; exact div_self h.ne'⟩
    obtain ⟨k,b,_⟩ := bad v fun x m => (div_pos_iff_of_pos_right h).mp m
    exact ⟨k,b,by simp [e,rawPath]⟩
  have p : 0 < (s.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr e
  obtain ⟨k,b,l⟩ := bad (empirical s p) fun a ha =>
    visits_support F i s a t ((div_pos_iff_of_pos_right p).mp ha)
  have j := empirical_odds X I F i k s t b.2.1
  refine ⟨k,b,(one_le_div t).mp ((Real.log_nonneg_iff (div_pos j.1 t)).mp ?_)⟩
  rw [j.2]
  change 0 ≤ ∑ x, visits s x/s.length*logEdge F i k x at l
  simp_rw [div_mul_eq_mul_div,← sum_div] at l
  exact le_trans (zero_mul (s.length:ℝ)).symm.le ((le_div_iff₀ p).mp l)

end Frequencies

section Obstruction
variable {X I : Type} [Fintype X] [Fintype I] (F : Panel X I)

def higherShare (i : I) (w : Law I) :=
  prob w (fun k => decoys F i < decoys F k)

def cone_obstruction_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (i : I) (w : Law I),
    Function.Injective F.f → 0 < decoys F i → ¬separates F i →
    ∀ (δ : ℝ), 0 ≤ δ → (∀ k, tiedRow F i k → δ*w.p i ≤ w.p k) →
    ∀ (s : List X), 0 < scorePath F (evidence F) w s →
      δ*(evolve F w s).p i ≤ higherShare F i (evolve F w s)

theorem cone_obstruction : cone_obstruction_stmt := by
  intro X I _ _ F i w dist h no δ _ b s z
  let q := evolve F w s
  have eq := (bayes_cylinder X I F w s).2
  by_cases t : 0 < rawPath F i s
  · obtain ⟨k,e,g⟩ := unavoidable X I F i s h t no
    have y := (heavier_rival X I F i k (dist.ne e.1) e.2.1).2 e.2.2.ge
    have u : δ*q.p i ≤ q.p k := by
      apply le_of_mul_le_mul_left _ z
      rw [mul_left_comm,eq,eq,← mul_assoc]
      exact mul_le_mul (b k e) g t.le (w.pos k)
    refine u.trans ?_
    have d := single_le_sum (f:=fun j => q.p j * bit (decoys F i < decoys F j))
      (fun j _ => mul_nonneg (q.pos j)
        (show 0 ≤ bit _ by unfold bit; split <;> norm_num)) (mem_univ k)
    dsimp only at d
    rw [show bit (decoys F i < decoys F k)=1 from if_pos y,mul_one] at d
    exact d
  have c : rawPath F i s = 0 := le_antisymm (le_of_not_gt t) (raw_nn F i s)
  have l : q.p i = 0 := by
    apply mul_left_cancel₀ z.ne'
    rw [eq,c,mul_zero,mul_zero]
  rw [l,mul_zero]
  exact (event_bounds q _).1

def infeasible_certificate_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I) (i : I) (v : Law I),
    (∀ k, 0 < v.p k → tiedRow F i k) →
    (∀ x, 0 < F.f i x → 0 ≤ avg v (fun k => logEdge F i k x)) →
    ¬separates F i

theorem infeasible_certificate : infeasible_certificate_stmt := by
  intro X I _ _ F i v support cert h
  obtain ⟨w,p,b⟩ := h
  have t : avg v (fun k => avg w (logEdge F i k)) < 0 := by
    have u : ∃ j, 0 < v.p j := by
      by_contra! n
      have d := sum_nonpos (s:=univ) (fun j _ => n j)
      rw [v.mass] at d
      norm_num at d
    obtain ⟨j,q⟩ := u
    rw [← avg_const v 0]
    apply sum_lt_sum
    · intro k _
      rcases (v.pos k).eq_or_lt with e|e
      · simp [← e]
      exact mul_le_mul_of_nonneg_left (b k (support k e)).le e.le
    exact ⟨j,mem_univ j,mul_lt_mul_of_pos_left (b j (support j q)) q⟩
  apply t.not_ge
  simp only [avg,mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro x _
  simp_rw [mul_left_comm _ (w.p x),← mul_sum]
  rcases (w.pos x).eq_or_lt with e|e
  · rw [← e,zero_mul]
  exact mul_nonneg e.le (cert x (p x e))

end Obstruction

/- Remove smaller-mass references without losing a factor equal to
the horizon. The recursion is over successful decoy events only.
The absent probability in each transition represents a goal. -/
section Exclusion
variable {X I : Type} [Fintype X] [Fintype I] (F : Panel X I)

def killed (w : Law I) (g : Law I → ℝ) := nextMass F w (clockRate F w) g
def low (m : ℝ) (w : Law I) := prob w (fun i => decoys F i < m)
def portion (m : ℝ) (w : Law I) :=
  avg w (fun i => decoys F i * bit (decoys F i < m))
def spaced (m γ : ℝ) := ∀ i, decoys F i < m → decoys F i ≤ m-γ

lemma evidence_nn (w : Law I) (x : X) :
    0 ≤ evidence F w x := sum_nonneg fun i _ => mul_nonneg (w.pos i) (F.nn i x)

lemma killed_mono (w : Law I) (f g : Law I → ℝ)
    (h : ∀ v, f v ≤ g v) : killed F w f ≤ killed F w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _)
    (div_nonneg (evidence_nn F w x) ((gross_nn F w).trans (clock_bounds F w).1))

lemma killed_scale (w : Law I) (c : ℝ) (g : Law I → ℝ) :
    killed F w (fun v => c*g v) = c*killed F w g := by
  unfold killed nextMass
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma killed_unit (w : Law I) : killed F w (fun _ => 1) ≤ 1 := by
  simp only [killed,nextMass,mul_one,← sum_div,(event_kernel X I F w (clockRate F w)).1]
  rcases ((gross_nn F w).trans (clock_bounds F w).1).eq_or_lt with h|h
  · rw [← h,div_zero]; exact zero_le_one
  exact (div_le_one h).mpr (clock_bounds F w).1

def low_budget_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I)
    (m γ : ℝ) (w : Law I), spaced F m γ →
    let U := low F m w
    let T := portion F m w
    T ≤ (m-γ)*U ∧ m*(1-U) ≤ gross F w-T ∧ 0 ≤ T ∧
    killed F w (low F m) = T/clockRate F w ∧
    T + γ * U * (1-U) ≤ gross F w * U

theorem low_budget : low_budget_stmt := by
  intro X I _ _ F m γ w s U T
  have p : T ≤ (m-γ)*U := by
    unfold T portion U low prob
    rw [← avg_scale]
    apply avg_le
    intro i
    by_cases z : decoys F i < m
    · simpa [bit,z] using s i z
    simp [bit,z]
  have q : m*(1-U) ≤ gross F w-T := by
    unfold T portion U low prob gross
    rw [← avg_const w 1,← avg_sub,← avg_scale,← avg_sub]
    apply avg_le
    intro i
    by_cases z : decoys F i < m
    · simp [bit,z]
    simpa [bit,z] using le_of_not_gt z
  have a : 0 ≤ T := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (w.pos i) (mul_nonneg (decoys_nn F i)
      (show 0 ≤ bit (decoys F i < m) by unfold bit; split <;> norm_num))
  refine ⟨p,q,a,(event_kernel X I F w (clockRate F w)).2.2
    (fun i => bit (decoys F i < m)),?_⟩
  have b : 0 ≤ U ∧ U ≤ 1 := event_bounds w _
  linarith only [mul_le_mul_of_nonneg_right p (sub_nonneg.mpr b.2),
    mul_le_mul_of_nonneg_right q b.1]

end Exclusion

def lower_drift_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I)
    (m γ : ℝ) (w : Law I), 0 ≤ γ → γ ≤ 1 → spaced F m γ →
    let U := low F m w
    killed F w (low F m) ≤ U ∧
      (U ≤ 1/2 → killed F w (low F m) ≤ (1-γ/2)*U) ∧
      ∀ ε, U ≤ ε → ε < 1 → 0 < m → m/clockRate F w ≤ 1/(1-ε)

theorem lower_drift : lower_drift_stmt := by
  intro X I _ _ F m γ w p g s U
  obtain ⟨_,t,r,e,b⟩ := low_budget X I F m γ w s
  have h : 0 ≤ U ∧ U ≤ 1 := event_bounds w _
  have d := clock_bounds F w
  have pos := (gross_nn F w).trans d.1
  rw [e]
  have x : portion F m w + γ*U*(1-U) ≤ clockRate F w*U :=
    b.trans (mul_le_mul_of_nonneg_right d.1 h.1)
  refine ⟨?_,?_,?_⟩
  · rcases pos.eq_or_lt with a|a
    · rw [← a,div_zero]; exact h.1
    rw [div_le_iff₀ a]
    linarith only [x,mul_nonneg (mul_nonneg p h.1) (sub_nonneg.mpr h.2)]
  · intro z
    rcases pos.eq_or_lt with a|a
    · rw [← a,div_zero]
      exact mul_nonneg (by linarith) h.1
    rw [div_le_iff₀ a]
    have q : clockRate F w/2 ≤ 1-U := by linarith
    linarith only [x,mul_le_mul_of_nonneg_left q (mul_nonneg p h.1)]
  intro ε l f a
  have y : m*(1-ε) ≤ clockRate F w := by
    have v := mul_le_mul_of_nonneg_left (sub_le_sub_left l 1) a.le
    change m*(1-U) ≤ _ at t
    linarith [d.1]
  have j := sub_pos.mpr f
  rw [div_le_div_iff₀ ((mul_pos a j).trans_le y) j,one_mul]
  exact y

section Stopping
variable {X I : Type} [Fintype X] [Fintype I] (F : Panel X I)

def crossHigh (m r : ℝ) : ℕ → Law I → ℝ
  | 0, w => if r ≤ low F m w then 1 else 0
  | n+1, w => if r ≤ low F m w then 1 else killed F w (crossHigh m r n)

def restricted (m : ℝ) (f : Law I → ℝ) : ℕ → Law I → ℝ
  | 0, w => f w
  | n+1, w => if 1/2 ≤ low F m w then 0 else killed F w (restricted m f n)

def maximal_low_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I)
    (m r : ℝ), 0 < r → ∀ n w, crossHigh F m r n w ≤ low F m w/r

theorem maximal_low : maximal_low_stmt := by
  intro X I _ _ F m r p n w
  have s : spaced F m 0 := fun _ h => by simpa using h.le
  have a (q : Law I) := (lower_drift X I F m 0 q le_rfl zero_le_one s).1
  induction n generalizing w with
  | zero =>
    rw [crossHigh]
    split
    · exact (one_le_div p).mpr ‹_›
    exact div_nonneg (event_bounds w _).1 p.le
  | succ n ih =>
    rw [crossHigh]
    split
    · exact (one_le_div p).mpr ‹_›
    apply le_trans (killed_mono F w _ (fun q => low F m q/r) ih)
    simp only [div_eq_inv_mul,killed_scale]
    exact mul_le_mul_of_nonneg_left (a w) (inv_nonneg.mpr p.le)

def discard_small_stmt : Prop :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (F : Panel X I)
    (m γ r : ℝ), 0 ≤ γ → γ ≤ 1 → spaced F m γ → 0 < r →
    ∀ n k w, crossHigh F m (1/2) n w +
      restricted F m (crossHigh F m r k) n w ≤
      (2+(1-γ/2)^n/r)*low F m w

theorem discard_small : discard_small_stmt := by
  intro X I _ _ F m γ r p g s a n k w
  have y : 0 ≤ 1-γ/2 := by linarith
  have h (n : ℕ) (w : Law I) :
      restricted F m (crossHigh F m r k) n w ≤ (1-γ/2)^n/r * low F m w := by
    induction n generalizing w with
    | zero =>
      rw [restricted,pow_zero,div_mul_eq_mul_div,one_mul]
      exact maximal_low X I F m r a k w
    | succ n ih =>
      rw [restricted]
      split
      · exact mul_nonneg (by positivity) (event_bounds w _).1
      rename_i t
      have b := (lower_drift X I F m γ w p g s).2.1 (le_of_not_ge t)
      refine (killed_mono F w _ (fun q => (1-γ/2)^n/r*low F m q) ih).trans ?_
      rw [killed_scale,pow_succ,mul_div_right_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left b (by positivity)
  rw [add_mul]
  exact add_le_add ((maximal_low X I F m (1/2) (by norm_num) n w).trans_eq (by ring)) (h n w)

end Stopping

/- Two-reference boundary on the raw clock. Include rejection as one
zero increment, with its own (possibly different) mass in each row.
The second row omits goals and decoys that eliminate the first row.
At elimination all future excess values are zero. -/
structure PairRows (X : Type) [Fintype X] where
  f : Law X
  g : X → ℝ
  nn : ∀ x, 0 ≤ g x
  y : X → ℝ
  a : ℝ
  pos : 0 < a
  lt : a < 1
  sub : (∑ x, g x) ≤ a

def prior (z : ℝ) := Real.exp z / (1+Real.exp z)
def tilt (s z : ℝ) := Real.exp (s*z)

lemma prior_range (z : ℝ) : 0 < prior z ∧ prior z < 1 := by
  unfold prior
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma prior_odds (z : ℝ) : (1-prior z)*Real.exp z = prior z := by
  unfold prior
  field_simp
  ring

lemma prior_small (z : ℝ) : prior z ≤ Real.exp z :=
  (prior_odds z).symm.le.trans (mul_le_of_le_one_left (Real.exp_pos _).le
    (sub_le_self _ (prior_range z).1.le))

section Kernels
variable {X : Type} [Fintype X] (F : PairRows X)

def routeMass (z : ℝ) (x : X) := prior z * F.f.p x + (1-prior z) * F.g x
def transport (h : ℝ → ℝ) (z : ℝ) := ∑ x, routeMass F z x * h (z+F.y x)
def departure := F.a - ∑ x, F.g x
def fee (z : ℝ) := (1-F.a)*prior z
def excess : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, z => transport F (excess n) z + fee F z * F.a^n
def unhit (n : ℕ) (z : ℝ) := excess F n z + F.a^n

lemma route_nn (z : ℝ) (x : X) : 0 ≤ routeMass F z x :=
  add_nonneg (mul_nonneg (prior_range z).1.le (F.f.pos x))
    (mul_nonneg (sub_nonneg.mpr (prior_range z).2.le) (F.nn x))

lemma transport_le {f g : ℝ → ℝ} (z : ℝ)
    (h : ∀ x, f (z+F.y x) ≤ g (z+F.y x)) :
    transport F f z ≤ transport F g z :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (route_nn F z x)

lemma transport_add (f g : ℝ → ℝ) (z : ℝ) :
    transport F (fun r => f r + g r) z = transport F f z + transport F g z := by
  simp only [transport,mul_add,sum_add_distrib]

lemma transport_sub (f g : ℝ → ℝ) (z : ℝ) :
    transport F (fun r => f r - g r) z = transport F f z - transport F g z := by
  simp only [transport,mul_sub,sum_sub_distrib]

lemma transport_scale (c : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    transport F (fun r => c*f r) z = c*transport F f z := by
  rw [transport,transport,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma transport_one (c z : ℝ) :
    transport F (fun _ => c) z = (F.a+fee F z-(1-prior z)*departure F)*c := by
  unfold transport routeMass departure fee
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum,F.f.mass]
  ring

lemma excess_low (n : ℕ) (z : ℝ) : 0 ≤ excess F n z := by
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    rw [excess]
    exact add_nonneg (sum_nonneg (fun x _ => mul_nonneg (route_nn F z x) (ih _)))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr F.lt.le) (prior_range z).1.le)
        (pow_nonneg F.pos.le _))

def raw_clock_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (n : ℕ) (z : ℝ),
    unhit F (n+1) z = transport F (unhit F n) z + (1-prior z)*departure F*F.a^n ∧
    unhit F (n+1) z ≤ unhit F n z ∧ unhit F n z ≤ 1 ∧
    F.a^n ≤ unhit F n z ∧ fee F z * F.a^n ≤ excess F (n+1) z

theorem raw_clock : raw_clock_stmt := by
  intro X _ F n z
  have b (n : ℕ) (z : ℝ) : unhit F (n+1) z =
      transport F (unhit F n) z + (1-prior z)*departure F*F.a^n := by
    unfold unhit
    rw [excess,transport_add,transport_one,pow_succ]
    ring
  have d (t : ℕ) (y : ℝ) : unhit F (t+1) y ≤ unhit F t y := by
    induction t generalizing y with
    | zero =>
      simp only [unhit,excess,transport,mul_zero,sum_const_zero,zero_add,pow_one,pow_zero,mul_one]
      unfold fee
      nlinarith [F.lt,(prior_range y).2]
    | succ t ih =>
      rw [b (t+1),b t]
      have u : F.a^(t+1) ≤ F.a^t := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg F.pos.le _) F.lt.le
      exact add_le_add (transport_le F y (fun _ => ih _))
        (mul_le_mul_of_nonneg_left u (mul_nonneg
          (sub_nonneg.mpr (prior_range y).2.le) (sub_nonneg.mpr F.sub)))
  have m : Antitone (fun t => unhit F t z) := antitone_nat_of_succ_le fun t => d t z
  refine ⟨b n z,d n z,?_,le_add_of_nonneg_left (excess_low F n z),?_⟩
  · simpa [unhit,excess] using m (Nat.zero_le n)
  rw [excess]
  exact le_add_of_nonneg_left (sum_nonneg fun x _ =>
    mul_nonneg (route_nn F z x) (excess_low F n _))

end Kernels

section Moments
variable {X : Type} [Fintype X] (F : PairRows X)

def moment (g : X → ℝ) (s : ℝ) := ∑ x, g x * tilt s (F.y x)
def blendMoment (s z : ℝ) := prior z*moment F F.f.p s + (1-prior z)*moment F F.g s
def corrected (s C z : ℝ) := tilt s z - C*tilt (s+1) z

lemma tilt_one (z : ℝ) : tilt 1 z = Real.exp z := by rw [tilt,one_mul]
lemma tilt_add_one (s z : ℝ) : tilt (s+1) z = Real.exp z * tilt s z := by
  rw [tilt,tilt,← Real.exp_add]
  congr 1
  ring

lemma tilt_pos (s z : ℝ) : 0 < tilt s z := Real.exp_pos _
lemma tilt_moment (s z : ℝ) :
    transport F (tilt s) z = blendMoment F s z * tilt s z := by
  have b (y : ℝ) : tilt s (z+y) = tilt s y * tilt s z := by
    rw [tilt,tilt,tilt,← Real.exp_add,mul_add,add_comm]
  rw [transport,blendMoment,moment,moment,mul_sum,mul_sum,← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [b,routeMass]
  ring

def centered_tilt_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X),
    avg F.f F.y = 0 → (∃ x, 0 < F.f.p x ∧ F.y x ≠ 0) →
    ∀ s : ℝ, s ≠ 0 → 1 < moment F F.f.p s

theorem centered_tilt : centered_tilt_stmt := by
  intro X _ F center ne s h
  have b : avg F.f (fun x => s*F.y x+1) = 1 := by
    rw [avg_affine,center,mul_zero,zero_add]
  rw [← b]
  apply sum_lt_sum
  · exact fun x _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (F.f.pos x)
  obtain ⟨x,p,t⟩ := ne
  exact ⟨x,mem_univ _,mul_lt_mul_of_pos_left
    (Real.add_one_lt_exp (mul_ne_zero h t)) p⟩

def root_bounds_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (θ C z : ℝ),
    moment F F.g θ = 1 → 1 ≤ moment F F.f.p θ →
    0 ≤ C → C*Real.exp z ≤ 1/2 →
    (moment F F.f.p θ - 1 ≤ C*(moment F F.f.p (θ+1)-1)) →
    (moment F F.f.p θ - 1 ≤ C*(moment F F.g (θ+1)-1)) →
    tilt θ z / 2 ≤ corrected θ C z ∧ corrected θ C z ≤ tilt θ z ∧
      tilt θ z ≤ transport F (tilt θ) z ∧
      transport F (corrected θ C) z ≤ corrected θ C z

theorem root_bounds : root_bounds_stmt := by
  intro X _ F θ C z h a p t l r
  have b : blendMoment F θ z - 1 = prior z*(moment F F.f.p θ-1) := by
    rw [blendMoment,h]; ring
  have u : 1 ≤ blendMoment F θ z := sub_nonneg.mp
    (b.symm ▸ mul_nonneg (prior_range z).1.le (sub_nonneg.mpr a))
  have e : moment F F.f.p θ-1 ≤ C*(blendMoment F (θ+1) z-1) := by
    rw [blendMoment]
    linarith only [mul_le_mul_of_nonneg_left l (prior_range z).1.le,
      mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (prior_range z).2.le)]
  have j : blendMoment F θ z-1 ≤ Real.exp z*(C*(blendMoment F (θ+1) z-1)) := by
    rw [b]
    exact mul_le_mul (prior_small z) e (sub_nonneg.mpr a) (Real.exp_pos z).le
  refine ⟨?_,sub_le_self _ (mul_nonneg p (tilt_pos _ _).le),?_,?_⟩
  · rw [corrected,tilt_add_one]
    linarith only [mul_le_mul_of_nonneg_right t (tilt_pos θ z).le]
  · rw [tilt_moment]
    exact le_mul_of_one_le_left (tilt_pos _ _).le u
  unfold corrected
  rw [transport_sub,transport_scale,tilt_moment,tilt_moment,tilt_add_one]
  linarith only [mul_le_mul_of_nonneg_right j (tilt_pos θ z).le]

def first_decay_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (ρ : ℝ), moment F F.g 1 < ρ →
    ∃ cut, ∀ z, z ≤ cut → transport F Real.exp z ≤ ρ*Real.exp z

theorem first_decay : first_decay_stmt := by
  intro X _ F ρ h
  let t := (ρ-moment F F.g 1)/(|moment F F.f.p 1-moment F F.g 1|+1)
  have p : 0 < t := div_pos (sub_pos.mpr h) (by positivity)
  refine ⟨Real.log t,fun z s => ?_⟩
  have r := (prior_small z).trans ((Real.exp_le_exp.mpr s).trans_eq (Real.exp_log p))
  have c : blendMoment F 1 z ≤ ρ := by
    have b := (le_div_iff₀ (show 0 < |moment F F.f.p 1-moment F F.g 1|+1 by positivity)).mp r
    have y := mul_le_mul_of_nonneg_left (le_abs_self (moment F F.f.p 1-moment F F.g 1))
      (prior_range z).1.le
    rw [blendMoment]
    linarith [(prior_range z).1]
  rw [show Real.exp = tilt 1 from funext fun x => (tilt_one x).symm,tilt_moment]
  exact mul_le_mul_of_nonneg_right c (tilt_pos _ _).le

end Moments

/- A deterministic form of the stopped comparisons. Restrict to z ≤ b+D,
so each transition from z < b is either internal or in the strip [b,b+D].
The compact-interval estimate is used only on this strip. -/
structure Wing {X : Type} [Fintype X] (F : PairRows X) where
  b : ℝ
  D : ℝ
  θ : ℝ
  C : ℝ
  ρ : ℝ
  steps : ∀ x, F.y x ≤ D
  span : 0 ≤ D
  below : b+D ≤ 0
  root : 1 < θ
  factor : 0 < ρ
  faster : ρ < F.a
  decay : ∀ z, z < b → transport F Real.exp z ≤ ρ*Real.exp z
  sandwich : ∀ z, z ≤ b+D → tilt θ z / 2 ≤ corrected θ C z ∧ corrected θ C z ≤ tilt θ z
  minor : ∀ z, z < b → tilt θ z ≤ transport F (tilt θ) z
  major : ∀ z, z < b → transport F (corrected θ C) z ≤ corrected θ C z

section Left
variable {X : Type} [Fintype X] {F : PairRows X} (W : Wing F)

lemma wing_step (z : ℝ) (h : z < W.b) (x : X) :
    z+F.y x ≤ W.b+W.D := add_le_add h.le (W.steps x)

lemma wing_power (z : ℝ) (hz : z ≤ W.b+W.D) : tilt W.θ z ≤ Real.exp z :=
  Real.exp_le_exp.mpr (by nlinarith [hz.trans W.below,W.root])

lemma corrected_nn (z : ℝ) (hz : z ≤ W.b+W.D) :
    0 ≤ corrected W.θ W.C z :=
  (half_pos (tilt_pos W.θ z)).le.trans (W.sandwich z hz).1

lemma fee_upper (F : PairRows X) (z : ℝ) : fee F z ≤ Real.exp z :=
  (mul_le_of_le_one_left (prior_range z).1.le (sub_le_self _ F.pos.le)).trans (prior_small z)

lemma fee_lower (z : ℝ) (hz : z ≤ W.b+W.D) :
    ((1-F.a)/2)*Real.exp z ≤ fee F z := by
  have e := prior_odds z
  have y := Real.exp_le_one_iff.mpr (hz.trans W.below)
  have b : prior z ≤ 1/2 := by
    rw [prior,div_le_iff₀ (by positivity)]
    linarith
  unfold fee
  have g : Real.exp z / 2 ≤ prior z := by nlinarith [Real.exp_pos z]
  linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr F.lt.le)]

def wing_early_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (W : Wing F) (H : ℝ),
    0 < H → 1 ≤ H*Real.exp W.b → 1 ≤ H*(1-W.ρ) →
    ∀ (t : ℕ) (z : ℝ), z ≤ W.b+W.D → excess F t z ≤ H*Real.exp z

theorem wing_early : wing_early_stmt := by
  intro X _ F W H p g a t z hz
  induction t generalizing z with
  | zero => rw [excess]; positivity
  | succ t ih =>
    by_cases j : W.b ≤ z
    · have u := (raw_clock X F (t+1) z).2.2.1
      exact (le_add_of_nonneg_right (pow_nonneg F.pos.le (t+1))).trans
        (u.trans (g.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr j) p.le)))
    have b := lt_of_not_ge j
    have u := transport_le F (f:=excess F t) (g:=fun x => H*Real.exp x) z
      (fun x => ih _ (wing_step W z b x))
    rw [transport_scale] at u
    have e := u.trans (mul_le_mul_of_nonneg_left (W.decay z b) p.le)
    have l := mul_le_mul (fee_upper F z) (pow_le_one₀ F.pos.le F.lt.le (n:=t))
      (pow_nonneg F.pos.le _) (Real.exp_pos _).le
    rw [excess]
    linarith only [e,l,mul_le_mul_of_nonneg_right a (Real.exp_pos z).le]

end Left

/- The barrier constants exist whenever the indicated moment
inequalities hold. No hitting probability occurs in the premises. -/
def wing_exists_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (θ D : ℝ), 1 < θ →
    0 ≤ D → (∀ x, F.y x ≤ D) →
    moment F F.g θ = 1 → 1 ≤ moment F F.f.p θ →
    1 < moment F F.f.p (θ+1) → 1 < moment F F.g (θ+1) →
    moment F F.g 1 < F.a → ∃ W : Wing F, W.θ = θ ∧ W.D = D

theorem wing_exists : wing_exists_stmt := by
  intro X _ F θ D t d steps h j u l g
  have q : 0 ≤ moment F F.g 1 :=
    sum_nonneg fun x _ => mul_nonneg (F.nn x) (tilt_pos _ _).le
  obtain ⟨ρ,r,v⟩ := exists_between g
  obtain ⟨cut,a⟩ := first_decay X F ρ r
  let C := max 1 (max ((moment F F.f.p θ-1)/(moment F F.f.p (θ+1)-1))
                      ((moment F F.f.p θ-1)/(moment F F.g (θ+1)-1)))
  have p : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have e : moment F F.f.p θ-1 ≤ C*(moment F F.f.p (θ+1)-1) :=
    (div_le_iff₀ (sub_pos.mpr u)).mp ((le_max_left _ _).trans (le_max_right _ _))
  have f : moment F F.f.p θ-1 ≤ C*(moment F F.g (θ+1)-1) :=
    (div_le_iff₀ (sub_pos.mpr l)).mp ((le_max_right _ _).trans (le_max_right _ _))
  let b := min cut (min 0 (Real.log ((1/2)/C))-D)
  have s : b ≤ cut := min_le_left _ _
  have k : b+D ≤ min 0 (Real.log ((1/2)/C)) :=
    le_sub_iff_add_le.mp (min_le_right _ _)
  have y (z : ℝ) (hz : z ≤ b+D) : C*Real.exp z ≤ 1/2 := by
    rw [mul_comm,← le_div_iff₀ p]
    exact (Real.exp_le_exp.mpr (hz.trans (k.trans (min_le_right _ _)))).trans_eq
      (Real.exp_log (by positivity))
  have m (z : ℝ) (hz : z < b) : z ≤ b+D := hz.le.trans (le_add_of_nonneg_right d)
  refine ⟨⟨b,D,θ,C,ρ,steps,d,k.trans (min_le_left _ _),t,q.trans_lt r,v,
    fun z hz => a z (hz.le.trans s),?_,?_,?_⟩,rfl,rfl⟩
  · intro z hz
    have x := root_bounds X F θ C z h j p.le (y z hz) e f
    exact ⟨x.1,x.2.1⟩
  · exact fun z hz => (root_bounds X F θ C z h j p.le (y z (m z hz)) e f).2.2.1
  exact fun z hz => (root_bounds X F θ C z h j p.le (y z (m z hz)) e f).2.2.2

/- The early charge, late-entry charge and actual boundary value have
different scales. Bound all three before choosing the time split. -/
def upper_excursion_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (W : Wing F)
    (H L U : ℝ) (s : ℕ), 0 < H → 1 ≤ H*Real.exp W.b → 1 ≤ H*(1-W.ρ) →
    0 < L → 1 ≤ L*(F.a-W.ρ) → 0 ≤ U →
    (∀ t, s ≤ t → ∀ z, W.b ≤ z → z ≤ W.b+W.D →
      excess F t z ≤ U * corrected W.θ W.C z) →
    ∀ (k : ℕ) (z : ℝ), z ≤ W.b+W.D →
      excess F (s+k) z ≤ U*corrected W.θ W.C z +
        (L*F.a^(s+k) + H*W.ρ^k)*Real.exp z

theorem upper_excursion : upper_excursion_stmt := by
  intro X _ F W H L U s hp ha hb lp la p boundary k z hz
  have q := F.pos
  have r := W.factor
  induction k generalizing z with
  | zero =>
    rw [Nat.add_zero,pow_zero,mul_one]
    exact (wing_early X F W H hp ha hb s z hz).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ L*F.a^s))
        (Real.exp_pos z).le).trans
        (le_add_of_nonneg_left (mul_nonneg p (corrected_nn W z hz))))
  | succ k ih =>
    by_cases e : W.b ≤ z
    · exact (boundary _ (Nat.le_add_right _ _) _ e hz).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (Real.exp_pos z).le))
    have b := lt_of_not_ge e
    let M := L*F.a^(s+k)+H*W.ρ^k
    have m : 0 ≤ M := by unfold M; positivity
    have u := transport_le F (f:=excess F (s+k))
      (g:=fun x => U*corrected W.θ W.C x+M*Real.exp x) z
      (fun i => ih _ (wing_step W z b i))
    rw [transport_add,transport_scale,transport_scale] at u
    have j := u.trans (add_le_add (mul_le_mul_of_nonneg_left (W.major z b) p)
      (mul_le_mul_of_nonneg_left (W.decay z b) m))
    have l := mul_le_mul_of_nonneg_right (fee_upper F z) (pow_nonneg q.le (s+k))
    rw [← Nat.add_assoc,excess,pow_succ F.a,pow_succ W.ρ]
    unfold M at j
    linarith only [j,l,mul_le_mul_of_nonneg_right la
      (mul_nonneg (pow_nonneg q.le (s+k)) (Real.exp_pos z).le)]

def lower_excursion_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (W : Wing F)
    (L : ℝ) (n : ℕ), 0 ≤ L →
    (∀ t, t ≤ n → ∀ z, W.b ≤ z → z ≤ W.b+W.D →
      L * tilt W.θ z ≤ excess F (t+1) z) →
    ∀ z, z ≤ W.b+W.D →
      L * tilt W.θ z ≤ excess F (n+1) z + L*W.ρ^n*Real.exp z

theorem lower_excursion : lower_excursion_stmt := by
  intro X _ F W L n p boundary z hz
  have r := W.factor
  induction n generalizing z with
  | zero =>
    rw [pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_left (wing_power W z hz) p).trans
      (le_add_of_nonneg_left (excess_low F _ _))
  | succ n ih =>
    by_cases e : W.b ≤ z
    · exact (boundary _ le_rfl z e hz).trans (le_add_of_nonneg_right (by positivity))
    have b := lt_of_not_ge e
    have u := transport_le F (f:=fun x => L*tilt W.θ x)
      (g:=fun x => excess F (n+1) x + L*W.ρ^n*Real.exp x) z
      (fun i => ih (fun t h => boundary t (by omega)) _ (wing_step W z b i))
    rw [transport_scale,transport_add,transport_scale] at u
    have j := (mul_le_mul_of_nonneg_left (W.minor z b) p).trans u
    have l := mul_le_mul_of_nonneg_left (W.decay z b) (mul_nonneg p (pow_nonneg r.le n))
    rw [excess,pow_succ W.ρ]
    have a := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr F.lt.le) (prior_range z).1.le) (pow_nonneg F.pos.le (n+1))
    unfold fee
    linarith only [j,l,a]

def split_delay_stmt : Prop :=
  ∀ (a ρ : ℝ), 0 < ρ → ρ < a → a < 1 →
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∃ s k : ℕ,
      0 < s ∧ n+1=s+k ∧ Real.sqrt ((n+1:ℕ):ℝ) ≤ (M:ℝ)*Real.sqrt s ∧ ρ^k ≤ a^(n+1)/a^M

theorem split_delay : split_delay_stmt := by
  intro a ρ p q l
  have h := p.trans q
  have cv := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p.le h.le)
    ((div_lt_one h).mpr q)
  obtain ⟨m,t⟩ := (cv.eventually (gt_mem_nhds h)).exists
  rw [div_pow,div_lt_iff₀ (pow_pos h m),← pow_succ'] at t
  refine ⟨m+1,by omega,fun n => ?_⟩
  let r := n/(m+1)
  let b := n%(m+1)
  have d : b+(m+1)*r = n := Nat.mod_add_div n _
  have z : b < m+1 := Nat.mod_lt n (by omega)
  have e : n+1 ≤ (m+1)*(r+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  refine ⟨r+1,m*r+b,Nat.succ_pos r,?_,?_,?_⟩
  · rw [Nat.add_mul,Nat.one_mul] at d; omega
  · have a1 : 1 ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
    have a2 : ((n+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)*((r+1:ℕ):ℝ) := by exact_mod_cast e
    have f : ((m+1:ℕ):ℝ) * ((r+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)^2 * ((r+1:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity,a2.trans f⟩
  have y : ρ^(m*r+b) ≤ a^((m+1)*r) := by
    apply le_trans (pow_le_pow_of_le_one p.le (q.trans l).le (Nat.le_add_right _ _))
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg p.le m) t.le _
  rw [le_div_iff₀ (pow_pos h (m+1))]
  apply le_trans (mul_le_mul_of_nonneg_right y (pow_nonneg h.le (m+1)))
  rw [← pow_add]
  apply pow_le_pow_of_le_one h.le l.le
  omega

def leftScale {X : Type} [Fintype X] {F : PairRows X} (W : Wing F) (n : ℕ) (z : ℝ) :=
  Real.exp z * F.a^n + tilt W.θ z / Real.sqrt n

def stripLaw {X : Type} [Fintype X] {F : PairRows X} (W : Wing F) (l u : ℝ) :=
  ∀ (n : ℕ), 0 < n → ∀ z, W.b ≤ z → z ≤ W.b+W.D →
    l / Real.sqrt n ≤ excess F n z ∧ excess F n z ≤ u / Real.sqrt n

def sharp_left_lower_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (W : Wing F)
    (l u : ℝ), 0 < l → stripLaw W l u →
    ∃ C, 0 < C ∧ ∀ (t : ℕ), 0 < t → ∀ z, z ≤ W.b+W.D →
      leftScale W t z ≤ C*excess F t z

theorem sharp_left_lower : sharp_left_lower_stmt := by
  intro X _ F W l u p strip
  let r := (1-F.a)/2
  have a := F.pos
  have g := W.factor
  have q : 0 < r := half_pos (sub_pos.mpr F.lt)
  refine ⟨(1+l/r)/l+1/r,by positivity,fun t y z hz => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero y.ne'
  let N := n+1
  let B := Real.sqrt (N:ℝ)
  have v : 1 ≤ B := Real.one_le_sqrt.mpr (by exact_mod_cast y)
  have d : 0 < B := zero_lt_one.trans_le v
  have c : ∀ m : ℕ, m ≤ n → ∀ x, W.b ≤ x → x ≤ W.b+W.D →
      l/B * tilt W.θ x ≤ excess F (m+1) x := by
    intro m e x lo hi
    have w := (wing_power W x hi).trans (Real.exp_le_one_iff.mpr (hi.trans W.below))
    have j : (m+1:ℕ) ≤ N := by omega
    exact (mul_le_of_le_one_right (div_nonneg p.le d.le) w).trans
      ((div_le_div_of_nonneg_left p.le (by positivity)
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr j))).trans (strip _ (Nat.succ_pos m) x lo hi).1)
  have e := lower_excursion X F W (l/B) n (div_nonneg p.le d.le) c z hz
  have h : r*(Real.exp z*F.a^n) ≤ excess F N z := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (fee_lower W z hz)
      (pow_nonneg a.le n)).trans (raw_clock X F n z).2.2.2.2
  have b : Real.exp z*F.a^n ≤ (1/r)*excess F N z := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ q,mul_comm]
    exact h
  have k : l/B*W.ρ^n*Real.exp z ≤ l*(Real.exp z*F.a^n) := by
    have o := pow_le_pow_left₀ g.le W.faster.le n
    have f := mul_le_mul (div_le_self p.le v) o (pow_nonneg g.le _) p.le
    linarith only [mul_le_mul_of_nonneg_right f (Real.exp_pos z).le]
  have j : tilt W.θ z/B ≤ (1+l/r)/l*excess F N z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    change l/B*tilt W.θ z ≤ excess F N z + _ at e
    have q' := mul_le_mul_of_nonneg_left b p.le
    rw [← mul_assoc l (1/r),← mul_div_assoc,mul_one] at q'
    have h1 : tilt W.θ z/B*l = l/B*tilt W.θ z := by ring
    rw [h1]
    linarith only [e,k,q']
  have o : Real.exp z*F.a^N ≤ Real.exp z*F.a^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one a.le F.lt.le (Nat.le_succ _)) (Real.exp_pos z).le
  change Real.exp z*F.a^N+tilt W.θ z/B ≤ _ * excess F N z
  linarith only [j,b,o]

def sharp_left_upper_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (W : Wing F)
    (l u : ℝ), 0 < u → stripLaw W l u →
    ∃ C, 0 < C ∧ ∀ (t : ℕ), 0 < t → ∀ z, z ≤ W.b+W.D →
      excess F t z ≤ C*leftScale W t z

theorem sharp_left_upper : sharp_left_upper_stmt := by
  intro X _ F W l u p strip
  have a := F.pos
  have g := W.factor
  have y := W.faster.trans F.lt
  have d := sub_pos.mpr W.faster
  obtain ⟨M,m,e⟩ := split_delay F.a W.ρ g W.faster F.lt
  let H := max (1/Real.exp W.b) (1/(1-W.ρ))
  let L := 1/(F.a-W.ρ)
  let U := 2*u/tilt W.θ W.b
  have hp : 0 < H := (div_pos zero_lt_one (Real.exp_pos _)).trans_le (le_max_left _ _)
  have ha : 1 ≤ H*Real.exp W.b :=
    (div_le_iff₀ (Real.exp_pos W.b)).mp (le_max_left _ _)
  have hb : 1 ≤ H*(1-W.ρ) :=
    (div_le_iff₀ (sub_pos.mpr y)).mp (le_max_right _ _)
  have la : 1 ≤ L*(F.a-W.ρ) := (div_le_iff₀ d).mp le_rfl
  have lp := div_pos zero_lt_one d
  have v := tilt_pos W.θ W.b
  have up : 0 < U := by unfold U; positivity
  let J := L+H/F.a^M
  let K := U*M
  have jp : 0 < J := add_pos lp (by positivity)
  have kp : 0 < K := by unfold K; positivity
  refine ⟨max J K,jp.trans_le (le_max_left _ _),fun t ht z hz => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨s,k,q,h,b,f⟩ := e n
  let R := Real.sqrt s
  let T := Real.sqrt ((n+1:ℕ):ℝ)
  have r : 0 < R := by unfold R; positivity
  have w : 0 < T := by unfold T; positivity
  have bdry (t : ℕ) (st : s ≤ t) (x : ℝ) (lo : W.b ≤ x) (hi : x ≤ W.b+W.D) :
      excess F t x ≤ U/R*corrected W.θ W.C x := by
    have j : tilt W.θ W.b ≤ tilt W.θ x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left lo (zero_lt_one.trans W.root).le)
    have c := ((div_le_div_of_nonneg_right j (by norm_num : (0:ℝ) ≤ 2))).trans
      (W.sandwich x hi).1
    have g1 := (strip _ (q.trans_le st) x lo hi).2
    refine g1.trans ((div_le_div_of_nonneg_left p.le r
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr st))).trans ?_)
    have g2 := mul_le_mul_of_nonneg_left c (div_pos up r).le
    apply le_trans _ g2
    unfold U
    exact le_of_eq (by field_simp)
  have bound := upper_excursion X F W H L (U/R) s hp ha hb lp la
    (div_pos up r).le bdry k z hz
  rw [← h] at bound
  have first : U/R*corrected W.θ W.C z ≤ K*(tilt W.θ z/T) := by
    apply le_trans (mul_le_mul_of_nonneg_left (W.sandwich z hz).2 (div_pos up r).le)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ r w]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg up.le (tilt_pos W.θ z).le)]
  have second : (L*F.a^(n+1)+H*W.ρ^k)*Real.exp z ≤ J*(Real.exp z*F.a^(n+1)) := by
    unfold J
    have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f hp.le) (Real.exp_pos z).le
    calc
      _ ≤ L*F.a^(n+1)*Real.exp z + H*(F.a^(n+1)/F.a^M)*Real.exp z := by
        rw [add_mul]
        exact add_le_add le_rfl a1
      _ = _ := by ring
  apply bound.trans
  rw [leftScale,mul_add]
  exact (add_le_add first second).trans ((add_comm _ _).le.trans
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left J K) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right J K)
        (div_nonneg (tilt_pos _ _).le w.le))))

/- Finite-time barriers. Absorption on the other component can be
bounded above by holding at the current value. Work with t times
the time-t survival probability instead of a discounted transform. -/
section Price
variable {X : Type} [Fintype X] (F : PairRows X)

def liftCost (V : ℝ → ℝ) (z : ℝ) :=
  transport F V z + (1-prior z)*departure F*V z

lemma raw_upper (V : ℝ → ℝ) (n : ℕ) (p : ∀ z, 0 ≤ V z)
    (step : ∀ z, (n:ℝ) ≤ V z ∨ 1+liftCost F V z ≤ V z) :
    ∀ t ≤ n, ∀ z, (t:ℝ)*unhit F t z ≤ V z := by
  intro t h z
  induction t generalizing z with
  | zero => simpa using p z
  | succ t ih =>
    have b := raw_clock X F t z
    have l := (raw_clock X F (t+1) z).2.2.1
    have u : t ≤ n := by omega
    rcases step z with e|e
    · exact (mul_le_of_le_one_right (Nat.cast_nonneg _) l).trans ((Nat.cast_le.mpr h).trans e)
    have a := transport_le F (f:=fun x => (t:ℝ)*unhit F t x) (g:=V) z (fun _ => ih u _)
    rw [transport_scale] at a
    have g := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left b.2.2.2.1
      (Nat.cast_nonneg (α:=ℝ) t)).trans (ih u z))
      (mul_nonneg (sub_nonneg.mpr (prior_range z).2.le) (sub_nonneg.mpr F.sub))
    rw [Nat.cast_succ,add_mul,one_mul,b.1]
    rw [b.1] at l
    unfold liftCost at e
    unfold departure at e l ⊢
    linarith only [a,g,l,e]

def clipArch (R H C z : ℝ) :=
  let x := min R (max z 0)
  C*(H*R+2*R*x-x^2)

lemma arch_bounds (R H C z : ℝ) (r : 0 < R) (h : 0 < H) (p : 0 < C) :
    0 ≤ clipArch R H C z ∧ C*(H*R) ≤ clipArch R H C z ∧
    clipArch R H C z ≤ C*(H+2*max z 0)*R := by
  let x := min R (max z 0)
  have f : 0 ≤ x := le_min r.le (le_max_right _ _)
  have e : H*R ≤ H*R+2*R*x-x^2 := by nlinarith [show x ≤ R from min_le_left _ _]
  have a := mul_le_mul_of_nonneg_left e p.le
  refine ⟨(by positivity : 0 ≤ C*(H*R)).trans a,a,?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p.le
  change H*R+2*R*x-x^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (show x ≤ max z 0 from min_le_right _ _) r.le]

lemma lifting_difference (V : ℝ → ℝ) (z : ℝ) :
    liftCost F V z = V z + transport F (fun y => V y-V z) z -
      (1-F.a)*(1-prior z)*V z := by
  rw [transport_sub,transport_one,liftCost,fee]
  ring

lemma small_region (R H C D z : ℝ) (r : 1 ≤ R) (h : 0 < H) (p : 1 ≤ C)
    (d : 0 ≤ D) (s : ∀ i, F.y i ≤ D) (l : z ≤ D)
    (g : (4*D+1)*(1+Real.exp D) ≤ (1-F.a)*H) :
    1+liftCost F (clipArch R H C) z ≤ clipArch R H C z := by
  have a := zero_lt_one.trans_le r
  have c := zero_lt_one.trans_le p
  have b := arch_bounds R H C z a h c
  have j : (4*D+1) ≤ (1-F.a)*(1-prior z)*H := by
    have u := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr l)
      (show 0 ≤ 4*D+1 by linarith)
    rw [prior,show 1-Real.exp z/(1+Real.exp z)=1/(1+Real.exp z) by field_simp; ring]
    field_simp
    linarith
  have v : transport F (fun y => clipArch R H C y-clipArch R H C z) z ≤ C*4*D*R := by
    apply le_trans (transport_le F (g:=fun _ => C*4*D*R) z ?_)
    · rw [transport_one]
      apply mul_le_of_le_one_left (by positivity)
      have m := mul_nonneg (sub_nonneg.mpr (prior_range z).2.le)
        (show 0 ≤ departure F from sub_nonneg.mpr F.sub)
      unfold fee
      nlinarith [mul_nonneg (sub_nonneg.mpr F.lt.le) (sub_nonneg.mpr (prior_range z).2.le)]
    intro i
    have x : max (z+F.y i) 0 ≤ 2*D := max_le (by linarith [s i]) (by linarith)
    have y := (arch_bounds R H C (z+F.y i) a h c).2.2
    linarith only [y,b.2.1,mul_le_mul_of_nonneg_left x (mul_nonneg c.le a.le)]
  rw [lifting_difference]
  have k := mul_le_mul_of_nonneg_left b.2.1 (mul_nonneg
    (sub_nonneg.mpr F.lt.le) (sub_nonneg.mpr (prior_range z).2.le))
  linarith only [k,v,mul_le_mul_of_nonneg_right j (mul_nonneg c.le a.le),
    one_le_mul_of_one_le_of_one_le p r]

end Price

section Central
variable {X : Type} [Fintype X] (F : PairRows X)

def stepVar := avg F.f (fun i => F.y i ^ 2)
def secondMean := ∑ i, F.g i * F.y i

lemma arch_inside (R H C z : ℝ) (a : 0 ≤ z) (b : z ≤ R) :
    clipArch R H C z = C*(H*R+2*R*z-z^2) := by simp [clipArch,max_eq_left a,min_eq_right b]

lemma central_region (R H C D z : ℝ) (r : 1 ≤ R) (h : 0 < H) (p : 1 ≤ C)
    (d : 0 ≤ D) (s : ∀ i, |F.y i| ≤ D) (lo : D ≤ z) (hi : z ≤ R-D)
    (ce : avg F.f F.y = 0) (ne : secondMean F ≤ 0) (v : 2 ≤ C*stepVar F) :
    1+liftCost F (clipArch R H C) z ≤ clipArch R H C z := by
  have zp := d.trans lo
  have a := zero_lt_one.trans_le r
  have c := zero_lt_one.trans_le p
  let g := fun i => 2*(R-z)*F.y i-F.y i^2
  have e : transport F (fun y => clipArch R H C y-clipArch R H C z) z =
      C*(prior z*avg F.f g + (1-prior z)*(∑ i, F.g i*g i)) := by
    rw [transport,avg,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    obtain ⟨l,u⟩ := abs_le.mp (s i)
    rw [arch_inside R H C _ (by linarith : 0 ≤ z+F.y i) (by linarith),
      arch_inside R H C z zp (by linarith),routeMass]
    unfold g
    ring
  have b : avg F.f g = -stepVar F := by
    unfold g
    rw [avg_sub,avg_scale,ce,mul_zero,zero_sub]
    rfl
  have q : ∑ i, F.g i*g i ≤ 0 := by
    apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*(R-z) by linarith) ne)
    rw [secondMean,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm (2*(R-z))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (F.nn i)
  have j : 1/2 ≤ prior z := by
    rw [prior,le_div_iff₀ (by positivity)]
    linarith [Real.one_le_exp zp]
  have x := mul_nonneg (mul_nonneg (sub_nonneg.mpr F.lt.le)
    (sub_nonneg.mpr (prior_range z).2.le)) (arch_bounds R H C z a h c).1
  rw [lifting_difference,e,b]
  linarith only [x,mul_le_mul j v (by norm_num) (prior_range z).1.le,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg c.le
      (sub_nonneg.mpr (prior_range z).2.le)) q]

def sqrt_upper_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (H C D : ℝ), 0 < H → 1 ≤ C →
    0 ≤ D → (∀ i, |F.y i| ≤ D) → (4*D+1)*(1+Real.exp D) ≤ (1-F.a)*H →
    avg F.f F.y = 0 → secondMean F ≤ 0 → 2 ≤ C*stepVar F →
    ∀ (n : ℕ), 0 < n → ∀ z, unhit F n z ≤
      C*(H+2*max z 0)*(2+2*D)/Real.sqrt n

theorem sqrt_upper : sqrt_upper_stmt := by
  intro X _ F H C D h p d s g ce ne v n hn z
  let N := Real.sqrt (n:ℝ)
  let R := N+2*D+1
  have t : 1 ≤ N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have r : 1 ≤ R := by unfold R; linarith
  have a := zero_lt_one.trans_le r
  have c := zero_lt_one.trans_le p
  have step (x : ℝ) : (n:ℝ) ≤ clipArch R H C x ∨
      1+liftCost F (clipArch R H C) x ≤ clipArch R H C x := by
    rcases le_total x D with m|m
    · exact .inr (small_region F _ _ _ _ _ r h p d
        (fun i => (le_abs_self _).trans (s i)) m g)
    rcases le_total x (R-D) with j|j
    · exact .inr (central_region F _ _ _ _ _ r h p d s m j ce ne v)
    left
    let w := min R (max x 0)
    have l : R-D ≤ w := le_min (by linarith) (j.trans (le_max_left _ _))
    have u : w ≤ R := min_le_left _ _
    have b : N^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
    have y : (n:ℝ) ≤ H*R+2*R*w-w^2 := by
      have k : N+D ≤ R := by unfold R; linarith
      nlinarith [mul_pos h a,sq_nonneg (R-w),show 0 ≤ N by linarith]
    exact y.trans (le_mul_of_one_le_left ((Nat.cast_nonneg n).trans y) p)
  have l := raw_upper F (clipArch R H C) n (fun x => (arch_bounds _ _ _ x a h c).1) step n le_rfl z
  have e : R ≤ (2+2*D)*N := by unfold R; nlinarith
  have o : 0 ≤ C*(H+2*max z 0) := by positivity
  have u := l.trans ((arch_bounds _ _ _ z a h c).2.2.trans (mul_le_mul_of_nonneg_left e o))
  have k : 0 < N := zero_lt_one.trans_le t
  have b : N^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ k]
  apply le_of_mul_le_mul_right _ k
  rw [← b] at u
  linarith only [u]

end Central

section Escape
variable {X : Type} [Fintype X] (F : PairRows X)

lemma first_part (n : ℕ) (z : ℝ) :
    prior z * avg F.f (fun i => unhit F n (z+F.y i)) ≤ unhit F (n+1) z := by
  have d := (raw_clock X F n z).1
  rw [d,avg,mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (mul_nonneg
    (sub_nonneg.mpr (prior_range z).2.le) (show 0 ≤ departure F from sub_nonneg.mpr F.sub))
    (pow_nonneg F.pos.le _)))
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (prior_range z).2.le) (F.nn i)))
    ((pow_nonneg F.pos.le n).trans (raw_clock X F n _).2.2.2.1)

lemma small_killing (L z : ℝ) (l : 0 < L) (p : L/2 ≤ z) :
    (1-prior z)*L^2 ≤ 16 := by
  have b : L/4 ≤ Real.exp (z/2) := by linarith [Real.add_one_le_exp (z/2)]
  have c : Real.exp (z/2)^2 = Real.exp z := by
    rw [sq,← Real.exp_add,add_halves]
  have y : L^2 ≤ 16*Real.exp z := by nlinarith
  have f := mul_le_mul_of_nonneg_left y (sub_nonneg.mpr (prior_range z).2.le)
  linarith [prior_odds z,(prior_range z).2]

def far_right_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (K L : ℝ),
    avg F.f F.y = 0 → 0 ≤ K → 0 < L →
    ∀ (n : ℕ) (z : ℝ), L^2-((4*stepVar F+16)*n+4*(K+L-z)^2) ≤ L^2 * unhit F n z

theorem far_right : far_right_stmt := by
  intro X _ F K L h k l n z
  have v : 0 ≤ stepVar F := sum_nonneg fun i _ => mul_nonneg (F.f.pos i) (sq_nonneg _)
  let A := 4*stepVar F+16
  have p : 0 < A := by unfold A; positivity
  induction n generalizing z with
  | zero =>
    simp only [unhit,excess,pow_zero,zero_add,Nat.cast_zero]
    nlinarith [sq_nonneg (K+L-z)]
  | succ n ih =>
    rw [Nat.cast_succ]
    rcases le_total z (L/2) with u|u
    · have b := (pow_nonneg F.pos.le _).trans (raw_clock X F (n+1) z).2.2.2.1
      have t : L/2 ≤ K+L-z := by linarith
      have e : 0 ≤ (4*stepVar F+16)*((n:ℝ)+1) := by positivity
      nlinarith [mul_nonneg (sq_nonneg L) b]
    let x := K+L-z
    have j : avg F.f (fun i => L^2-(A*n+4*(K+L-(z+F.y i))^2)) =
        L^2-(A*n+4*(x^2+stepVar F)) := by
      calc
        _ = avg F.f (fun i => L^2-(A*n+4*((x^2-2*x*F.y i)+F.y i^2))) :=
          avg_congr F.f fun _ => by unfold x; ring
        _ = _ := by
          rw [avg_sub,avg_const,avg_add,avg_const,avg_scale,avg_add,avg_sub,avg_const,
            avg_scale,h,mul_zero,sub_zero]
          rfl
    have b := avg_le F.f (fun i => ih (z+F.y i))
    rw [avg_scale] at b
    change avg F.f (fun i => L^2-(A*n+4*(K+L-(z+F.y i))^2)) ≤ _ at b
    rw [j] at b
    have y := mul_le_mul_of_nonneg_left b (prior_range z).1.le
    have e : 0 ≤ A*n+4*(x^2+stepVar F) := by positivity
    have t := mul_le_mul_of_nonneg_left (first_part F n z) (sq_nonneg L)
    have f := mul_nonneg (sub_nonneg.mpr (prior_range z).2.le) e
    unfold A x at y f
    linarith only [y,t,f,small_killing L z l u]

end Escape

def slopeFloor (c x : ℝ) := x-c+c*Real.exp (-x/2)

lemma slope_range (c x : ℝ) (p : 0 < c) (l : c ≤ 1) (a : 0 ≤ x) :
    x/2 ≤ slopeFloor c x ∧ slopeFloor c x ≤ x := by
  unfold slopeFloor
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x/2)) p.le],
    by nlinarith [Real.exp_le_one_iff.mpr (show -x/2 ≤ 0 by linarith)]⟩

lemma slope_below (c D x : ℝ) (p : 0 < c) (k : c*Real.exp (D/2) ≤ 1)
    (h : -D ≤ x) (e : x ≤ 0) : slopeFloor c x ≤ 0 := by
  have b := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -x/2 ≤ D/2 by linarith)) p.le
  have d : Real.exp (x/2) * Real.exp (-x/2) = 1 := by
    rw [← Real.exp_add,show x/2 + -x/2=0 by ring,Real.exp_zero]
  have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/2))
    (mul_pos p (Real.exp_pos (-x/2))).le
  unfold slopeFloor
  linarith only [t,mul_le_mul_of_nonpos_right (b.trans k) e,
    congrArg (fun r => c*r) d,e]

def subharmonic_floor_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (K c : ℝ), avg F.f F.y = 0 →
    0 < c → c ≤ 1 → 2*Real.exp (-K) ≤ c*(moment F F.f.p (-1/2)-1) →
    ∀ z, K ≤ z → slopeFloor c (z-K) ≤
      prior z*avg F.f (fun i => slopeFloor c (z+F.y i-K))

theorem subharmonic_floor : subharmonic_floor_stmt := by
  intro X _ F K c h p l k z e
  let x := z-K
  have g : 0 ≤ x := sub_nonneg.mpr e
  have t : avg F.f (fun i => slopeFloor c (z+F.y i-K)) =
      slopeFloor c x + c*Real.exp (-x/2)*(moment F F.f.p (-1/2)-1) := by
    calc
      _ = avg F.f (fun i => x-c+F.y i+(c*Real.exp (-x/2))*tilt (-1/2) (F.y i)) := by
        apply avg_congr
        intro i
        rw [slopeFloor,tilt,mul_assoc c,← Real.exp_add,
          show -(z+F.y i-K)/2 = -x/2+-1/2*F.y i by unfold x; ring]
        unfold x; ring
      _ = _ := by
        rw [avg_add,avg_add,avg_const,h,avg_scale]
        unfold slopeFloor moment avg
        ring
  have a : Real.exp (-z)*slopeFloor c x ≤
      c*Real.exp (-x/2)*(moment F F.f.p (-1/2)-1) := by
    have b : x ≤ 2*Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
    have y := mul_le_mul_of_nonneg_left ((slope_range c x p l g).2.trans b) (Real.exp_pos (-z)).le
    rw [mul_left_comm,← Real.exp_add,show -z+x/2 = -K+ -x/2 by unfold x; ring,
      Real.exp_add] at y
    linarith only [y,mul_le_mul_of_nonneg_right k (Real.exp_pos (-x/2)).le]
  rw [t]
  have b : prior z * Real.exp (-z) = 1-prior z := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne',prior_odds]
  have j := mul_le_mul_of_nonneg_left a (prior_range z).1.le
  rw [← mul_assoc,b] at j
  change slopeFloor c x ≤ _
  linarith only [j]

def finite_floor_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (K c D L : ℝ) (N : ℕ),
    avg F.f F.y = 0 → 0 ≤ K → 0 < c → c ≤ 1 → 0 ≤ D → 0 < L →
    (∀ i, |F.y i| ≤ D) → c*Real.exp (D/2) ≤ 1 →
    2*Real.exp (-K) ≤ c*(moment F F.f.p (-1/2)-1) →
    2*(4*stepVar F+16)*N ≤ L^2 →
    ∀ n ≤ N, ∀ z, -D ≤ z-K → z-K ≤ L+D →
      slopeFloor c (z-K) ≤ 2*(L+D)*unhit F n z

theorem finite_floor : finite_floor_stmt := by
  intro X _ F K c D L N h k p l d a s t g b
  have v : 0 ≤ stepVar F := sum_nonneg fun i _ => mul_nonneg (F.f.pos i) (sq_nonneg _)
  intro n e z lo hi
  induction n generalizing z with
  | zero =>
    have j : unhit F 0 z = 1 := by simp [unhit,excess]
    rw [j,mul_one]
    rcases le_total (z-K) 0 with r|r
    · exact (slope_below _ _ _ p t lo r).trans (by positivity)
    linarith [(slope_range _ _ p l r).2]
  | succ n ih =>
    rcases le_total (z-K) 0 with r|r
    · exact (slope_below _ _ _ p t lo r).trans (mul_nonneg (by positivity)
        ((pow_nonneg F.pos.le _).trans (raw_clock X F (n+1) z).2.2.2.1))
    rcases le_total L (z-K) with j|j
    · have f := far_right X F K (z-K) h k (a.trans_le j) (n+1) z
      rw [show K+(z-K)-z=0 by ring] at f
      have o : 2*(4*stepVar F+16)*((n+1:ℕ):ℝ) ≤ (z-K)^2 :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (by positivity)).trans
          (b.trans (by nlinarith))
      have m : 1/2 ≤ unhit F (n+1) z := by
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos (a.trans_le j))
        linarith only [f,o]
      linarith only [hi,(slope_range _ _ p l r).2,
        mul_le_mul_of_nonneg_left m (show 0 ≤ L+D by positivity)]
    have w := avg_le F.f (x:=fun i => slopeFloor c (z+F.y i-K))
      (y:=fun i => 2*(L+D)*unhit F n (z+F.y i)) (fun i => by
        obtain ⟨q,u⟩ := abs_le.mp (s i)
        exact ih (by omega) _ (by linarith) (by linarith))
    rw [avg_scale] at w
    have m := subharmonic_floor X F K c h p l g z (sub_nonneg.mp r)
    linarith only [m,mul_le_mul_of_nonneg_left w (prior_range z).1.le,
      mul_le_mul_of_nonneg_left (first_part F n z) (show 0 ≤ 2*(L+D) by positivity)]

def force_right_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (x : X), 0 < F.y x →
    ∀ (b z : ℝ), b ≤ z → ∀ n t : ℕ,
      (prior b * F.f.p x)^t * unhit F n (z+t*F.y x) ≤ unhit F n z

theorem force_right : force_right_stmt := by
  intro X _ F x p b z h n t
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    have j : prior b ≤ prior z := by
      rw [prior,prior,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Real.exp_le_exp.mpr h]
    have l := single_le_sum (f:=fun i => F.f.p i*unhit F n (z+F.y i))
      (fun i _ => mul_nonneg (F.f.pos i)
        ((pow_nonneg F.pos.le _).trans (raw_clock X F n _).2.2.2.1)) (mem_univ x)
    rw [Nat.cast_succ,pow_succ',mul_assoc,show z+((t:ℝ)+1)*F.y x = z+F.y x+t*F.y x by ring]
    apply le_trans (mul_le_mul_of_nonneg_left (ih _ (by linarith))
      (mul_nonneg (prior_range b).1.le (F.f.pos x)))
    rw [mul_assoc]
    exact (mul_le_mul j l (mul_nonneg (F.f.pos x)
      ((pow_nonneg F.pos.le _).trans (raw_clock X F n _).2.2.2.1))
      (prior_range z).1.le).trans ((first_part F n z).trans (raw_clock X F n z).2.1)

def strip_estimate_stmt : Prop :=
  ∀ (X : Type) [Fintype X] (F : PairRows X) (W : Wing F)
    (K c H C A : ℝ) (x : X) (t : ℕ),
    avg F.f F.y = 0 → secondMean F ≤ 0 → (∀ i, |F.y i| ≤ W.D) →
    0 < H → 1 ≤ C → 2 ≤ C*stepVar F →
    (4*W.D+1)*(1+Real.exp W.D) ≤ (1-F.a)*H →
    0 ≤ K → 0 < c → c ≤ 1 → c*Real.exp (W.D/2) ≤ 1 →
    2*Real.exp (-K) ≤ c*(moment F F.f.p (-1/2)-1) →
    0 < A → 2*(4*stepVar F+16) ≤ A^2 → 0 < F.f.p x → 0 < F.y x →
    K+1 ≤ W.b+t*F.y x → t*F.y x ≤ A →
    ∃ l u, 0 < l ∧ 0 < u ∧ stripLaw W l u

theorem strip_estimate : strip_estimate_stmt := by
  intro X _ F W K c H C A x t h ne steps hp cp v gate k p l d g a s fx y jump len
  let Q := (prior W.b*F.f.p x)^t
  let m := Q/(4*(A+W.D))
  have b := W.span
  have r : 0 < Q := pow_pos (mul_pos (prior_range W.b).1 fx) _
  have f : 0 < m := div_pos r (by positivity)
  have w := F.pos
  have j := F.lt
  obtain ⟨N,u⟩ := eventually_atTop.1
    ((tendsto_self_mul_const_pow_of_lt_one w.le j).eventually (gt_mem_nhds (half_pos f)))
  let P := (1-F.a)/2*Real.exp W.b*F.a^N
  have q : 0 < P := mul_pos (mul_pos (half_pos (sub_pos.mpr j)) (Real.exp_pos _)) (pow_pos w N)
  have o := zero_lt_one.trans_le cp
  refine ⟨min (m/2) P,C*H*(2+2*W.D),lt_min (half_pos f) q,by positivity,?_⟩
  intro n hn z lo hi
  have nz := hi.trans W.below
  let R := Real.sqrt (n:ℝ)
  have re : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have rp := zero_lt_one.trans_le re
  have re2 : R^2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  constructor
  · rw [div_le_iff₀ rp]
    rcases le_total N n with e|e
    · let L := A*R
      have ba : A ≤ L := le_mul_of_one_le_right a.le re
      have nn : 2*(4*stepVar F+16)*n ≤ L^2 := by
        rw [show L^2=A^2*(n:ℝ) by unfold L; rw [mul_pow,re2]]
        exact mul_le_mul_of_nonneg_right s (Nat.cast_nonneg _)
      have ff : 1 ≤ z+t*F.y x-K := by linarith
      have upper : z+t*F.y x-K ≤ L+W.D := by linarith
      have l1 := finite_floor X F K c W.D L n h k p l b (a.trans_le ba) steps d g nn
        n le_rfl (z+t*F.y x) (by linarith) upper
      have l2 := force_right X F x y W.b z lo n t
      have l3 := (slope_range c _ p l (show 0 ≤ z+t*F.y x-K by linarith)).1
      have lower : 1 ≤ 4*(L+W.D)*unhit F n (z+t*F.y x) := by linarith
      have v1 : m ≤ unhit F n z*R := by
        unfold m
        rw [div_le_iff₀ (show 0 < 4*(A+W.D) by positivity)]
        change Q*unhit F n (z+t*F.y x) ≤ unhit F n z at l2
        have e1 := mul_le_mul_of_nonneg_left lower r.le
        have e2 := mul_le_mul_of_nonneg_left l2 (show 0 ≤ 4*(L+W.D) by positivity)
        have e3 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right b re)
          ((pow_nonneg w.le _).trans (raw_clock X F n z).2.2.2.1)
        unfold L at e1 e2
        linarith only [e1,e2,e3]
      have uk : (n:ℝ)*F.a^n < m/2 := u n e
      have e4 : R ≤ (n:ℝ) := by nlinarith
      unfold unhit at v1
      exact (min_le_left _ _).trans (by linarith [mul_le_mul_of_nonneg_right e4 (pow_nonneg w.le n)])
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have l1 := ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr lo)
      (half_pos (sub_pos.mpr j)).le).trans (fee_lower W z hi))
    have l2 := pow_le_pow_of_le_one w.le j.le (show i ≤ N by omega)
    have l3 := mul_le_mul l1 l2 (pow_nonneg w.le _) (mul_nonneg
      (sub_nonneg.mpr j.le) (prior_range z).1.le)
    exact (min_le_right _ _).trans ((l3.trans (raw_clock X F i z).2.2.2.2).trans
      (le_mul_of_one_le_right (excess_low F _ _) re))
  have ub := sqrt_upper X F H C W.D hp cp b steps gate h ne v n hn z
  rw [max_eq_right nz,mul_zero,add_zero] at ub
  exact (le_add_of_nonneg_right (pow_nonneg w.le n)).trans ub

end

end Allocation

-- Public statement comparisons and dependency reports.
example : Allocation.layer_split_stmt := Allocation.layer_split
#print axioms Allocation.layer_split
example : Allocation.maximum_hit_stmt := Allocation.maximum_hit
#print axioms Allocation.maximum_hit
example : Allocation.positive_layers_stmt := Allocation.positive_layers
#print axioms Allocation.positive_layers
example : Allocation.utility_bound_stmt := Allocation.utility_bound
#print axioms Allocation.utility_bound
example : Allocation.sample_paths_stmt := Allocation.sample_paths
#print axioms Allocation.sample_paths
example : Allocation.pull_reports_stmt := Allocation.pull_reports
#print axioms Allocation.pull_reports
example : Allocation.common_prefix_stmt := Allocation.common_prefix
#print axioms Allocation.common_prefix
example : Allocation.hit_identity_stmt := Allocation.hit_identity
#print axioms Allocation.hit_identity
example : Allocation.maximize_stmt := Allocation.maximize
#print axioms Allocation.maximize
example : Allocation.blind_identity_stmt := Allocation.blind_identity
#print axioms Allocation.blind_identity
example : Allocation.no_margin_upper_stmt := Allocation.no_margin_upper
#print axioms Allocation.no_margin_upper
example : Allocation.lower_pay_stmt := Allocation.lower_pay
#print axioms Allocation.lower_pay
example : Allocation.upper_pay_stmt := Allocation.upper_pay
#print axioms Allocation.upper_pay
example : Allocation.no_margin_lower_stmt := Allocation.no_margin_lower
#print axioms Allocation.no_margin_lower
example : Allocation.exact_minimax_stmt := Allocation.exact_minimax
#print axioms Allocation.exact_minimax
example : Allocation.map_rule_stmt := Allocation.map_rule
#print axioms Allocation.map_rule
example : Allocation.priority_rule_stmt := Allocation.priority_rule
#print axioms Allocation.priority_rule
example : Allocation.membership_cost_stmt := Allocation.membership_cost
#print axioms Allocation.membership_cost
example : Allocation.threshold_rule_stmt := Allocation.threshold_rule
#print axioms Allocation.threshold_rule
example : Allocation.noisy_upper_stmt := Allocation.noisy_upper
#print axioms Allocation.noisy_upper
example : Allocation.malicious_scores_stmt := Allocation.malicious_scores
#print axioms Allocation.malicious_scores
example : Allocation.adjusted_cost_stmt := Allocation.adjusted_cost
#print axioms Allocation.adjusted_cost
example : Allocation.noisy_lower_stmt := Allocation.noisy_lower
#print axioms Allocation.noisy_lower
example : Allocation.zero_noise_stmt := Allocation.zero_noise
#print axioms Allocation.zero_noise
example : Allocation.exact_binary_game_stmt := Allocation.exact_binary_game
#print axioms Allocation.exact_binary_game
example : Allocation.selection_mass_stmt := Allocation.selection_mass
#print axioms Allocation.selection_mass
example : Allocation.minorities_stmt := Allocation.minorities
#print axioms Allocation.minorities
example : Allocation.binary_floor_stmt := Allocation.binary_floor
#print axioms Allocation.binary_floor
example : Allocation.manipulation_floor_stmt := Allocation.manipulation_floor
#print axioms Allocation.manipulation_floor
example : Allocation.touched_stmt := Allocation.touched
#print axioms Allocation.touched
example : Allocation.changed_parity_stmt := Allocation.changed_parity
#print axioms Allocation.changed_parity
example : Allocation.matching_flip_stmt := Allocation.matching_flip
#print axioms Allocation.matching_flip
example : Allocation.chance_stmt := Allocation.chance
#print axioms Allocation.chance
example : Allocation.walk_color_stmt := Allocation.walk_color
#print axioms Allocation.walk_color
example : Allocation.walk_exists_stmt := Allocation.walk_exists
#print axioms Allocation.walk_exists
example : Allocation.target_iff_stmt := Allocation.target_iff
#print axioms Allocation.target_iff
example : Allocation.vertex_barrier_stmt := Allocation.vertex_barrier
#print axioms Allocation.vertex_barrier
example : Allocation.names_cancel_stmt := Allocation.names_cancel
#print axioms Allocation.names_cancel
example : Allocation.recovered_label_stmt := Allocation.recovered_label
#print axioms Allocation.recovered_label
example : Allocation.root_degree_stmt := Allocation.root_degree
#print axioms Allocation.root_degree
example : Allocation.read_column_stmt := Allocation.read_column
#print axioms Allocation.read_column
example : Allocation.leaf_degree_stmt := Allocation.leaf_degree
#print axioms Allocation.leaf_degree
example : Allocation.slot_ramp_stmt := Allocation.slot_ramp
#print axioms Allocation.slot_ramp
example : Allocation.integer_threshold_stmt := Allocation.integer_threshold
#print axioms Allocation.integer_threshold
example : Allocation.parity_bank_stmt := Allocation.parity_bank
#print axioms Allocation.parity_bank
example : Allocation.direct_readout_stmt := Allocation.direct_readout
#print axioms Allocation.direct_readout
example : Allocation.decoder_stmt := Allocation.decoder
#print axioms Allocation.decoder
example : Allocation.block_parity_stmt := Allocation.block_parity
#print axioms Allocation.block_parity
example : Allocation.growing_trace_stmt := Allocation.growing_trace
#print axioms Allocation.growing_trace
example : Allocation.pivotal_stmt := Allocation.pivotal
#print axioms Allocation.pivotal
example : Allocation.vote_increments_stmt := Allocation.vote_increments
#print axioms Allocation.vote_increments
example : Allocation.wins_monotone_stmt := Allocation.wins_monotone
#print axioms Allocation.wins_monotone
example : Allocation.votes_at_budget_stmt := Allocation.votes_at_budget
#print axioms Allocation.votes_at_budget
example : Allocation.least_input_stmt := Allocation.least_input
#print axioms Allocation.least_input
example : Allocation.heterogeneous_stmt := Allocation.heterogeneous
#print axioms Allocation.heterogeneous
example : Allocation.allocation_reverses_stmt := Allocation.allocation_reverses
#print axioms Allocation.allocation_reverses
example : Allocation.scales_stmt := Allocation.scales
#print axioms Allocation.scales
example : Allocation.reversal_stmt := Allocation.reversal
#print axioms Allocation.reversal
example : Allocation.mass_mixture_stmt := Allocation.mass_mixture
#print axioms Allocation.mass_mixture
example : Allocation.average_purchase_stmt := Allocation.average_purchase
#print axioms Allocation.average_purchase
example : Allocation.visit_bound_stmt := Allocation.visit_bound
#print axioms Allocation.visit_bound
example : Allocation.hull_floor_stmt := Allocation.hull_floor
#print axioms Allocation.hull_floor
example : Allocation.chord_stmt := Allocation.chord
#print axioms Allocation.chord
example : Allocation.scale_envelope_stmt := Allocation.scale_envelope
#print axioms Allocation.scale_envelope
example : Allocation.geometric_bound_stmt := Allocation.geometric_bound
#print axioms Allocation.geometric_bound
example : Allocation.geometric_cost_stmt := Allocation.geometric_cost
#print axioms Allocation.geometric_cost
example : Allocation.miss_to_hit_stmt := Allocation.miss_to_hit
#print axioms Allocation.miss_to_hit
example : Allocation.domination_stmt := Allocation.domination
#print axioms Allocation.domination
example : Allocation.stopped_steering_stmt := Allocation.stopped_steering
#print axioms Allocation.stopped_steering
example : Allocation.discovery_tail_stmt := Allocation.discovery_tail
#print axioms Allocation.discovery_tail
example : Allocation.burn_in_stmt := Allocation.burn_in
#print axioms Allocation.burn_in
example : Allocation.two_bills_stmt := Allocation.two_bills
#print axioms Allocation.two_bills
example : Allocation.affinity_strict_stmt := Allocation.affinity_strict
#print axioms Allocation.affinity_strict
example : Allocation.steering_step_stmt := Allocation.steering_step
#print axioms Allocation.steering_step
example : Allocation.greedy_prompt_stmt := Allocation.greedy_prompt
#print axioms Allocation.greedy_prompt
example : Allocation.alt_bound_stmt := Allocation.alt_bound
#print axioms Allocation.alt_bound
example : Allocation.prompt_certificate_stmt := Allocation.prompt_certificate
#print axioms Allocation.prompt_certificate
example : Allocation.posterior_control_stmt := Allocation.posterior_control
#print axioms Allocation.posterior_control
example : Allocation.design_stmt := Allocation.design
#print axioms Allocation.design
example : Allocation.odds_decay_stmt := Allocation.odds_decay
#print axioms Allocation.odds_decay
example : Allocation.after_threshold_stmt := Allocation.after_threshold
#print axioms Allocation.after_threshold
example : Allocation.sample_built_obstruction_stmt := Allocation.sample_built_obstruction
#print axioms Allocation.sample_built_obstruction
example : Allocation.survival_bounds_stmt := Allocation.survival_bounds
#print axioms Allocation.survival_bounds
example : Allocation.multiplicity_stmt := Allocation.multiplicity
#print axioms Allocation.multiplicity
example : Allocation.geometric_comparison_stmt := Allocation.geometric_comparison
#print axioms Allocation.geometric_comparison
example : Allocation.smaller_memory_stmt := Allocation.smaller_memory
#print axioms Allocation.smaller_memory
example : Allocation.tied_memory_stmt := Allocation.tied_memory
#print axioms Allocation.tied_memory
example : Allocation.absorb_level_stmt := Allocation.absorb_level
#print axioms Allocation.absorb_level
example : Allocation.easy_level_stmt := Allocation.easy_level
#print axioms Allocation.easy_level
example : Allocation.tied_level_stmt := Allocation.tied_level
#print axioms Allocation.tied_level
example : Allocation.survival_ratio_stmt := Allocation.survival_ratio
#print axioms Allocation.survival_ratio
example : Allocation.dominant_level_stmt := Allocation.dominant_level
#print axioms Allocation.dominant_level
example : Allocation.pass_level_stmt := Allocation.pass_level
#print axioms Allocation.pass_level
example : Allocation.temporal_difference_stmt := Allocation.temporal_difference
#print axioms Allocation.temporal_difference
example : Allocation.tail_convergence_stmt := Allocation.tail_convergence
#print axioms Allocation.tail_convergence
example : Allocation.start_tail_stmt := Allocation.start_tail
#print axioms Allocation.start_tail
example : Allocation.accumulate_stmt := Allocation.accumulate
#print axioms Allocation.accumulate
example : Allocation.full_tail_stmt := Allocation.full_tail
#print axioms Allocation.full_tail
example : Allocation.one_decoy_split_stmt := Allocation.one_decoy_split
#print axioms Allocation.one_decoy_split
example : Allocation.bayes_stage_stmt := Allocation.bayes_stage
#print axioms Allocation.bayes_stage
example : Allocation.exact_filter_tail_stmt := Allocation.exact_filter_tail
#print axioms Allocation.exact_filter_tail
example : Allocation.trap_bounds_stmt := Allocation.trap_bounds
#print axioms Allocation.trap_bounds
example : Allocation.trap_equation_stmt := Allocation.trap_equation
#print axioms Allocation.trap_equation
example : Allocation.triples_stmt := Allocation.triples
#print axioms Allocation.triples
example : Allocation.optimal_layout_stmt := Allocation.optimal_layout
#print axioms Allocation.optimal_layout
example : Allocation.price_identity_stmt := Allocation.price_identity
#print axioms Allocation.price_identity
example : Allocation.disjoint_events_stmt := Allocation.disjoint_events
#print axioms Allocation.disjoint_events
example : Allocation.feedback_floor_stmt := Allocation.feedback_floor
#print axioms Allocation.feedback_floor
example : Allocation.uniform_lower_stmt := Allocation.uniform_lower
#print axioms Allocation.uniform_lower
example : Allocation.round_budget_stmt := Allocation.round_budget
#print axioms Allocation.round_budget
example : Allocation.rounded_terms_stmt := Allocation.rounded_terms
#print axioms Allocation.rounded_terms
example : Allocation.offset_bound_stmt := Allocation.offset_bound
#print axioms Allocation.offset_bound
example : Allocation.uniform_upper_stmt := Allocation.uniform_upper
#print axioms Allocation.uniform_upper
example : Allocation.integer_support_stmt := Allocation.integer_support
#print axioms Allocation.integer_support
example : Allocation.discrete_optimum_stmt := Allocation.discrete_optimum
#print axioms Allocation.discrete_optimum
example : Allocation.equal_allocation_stmt := Allocation.equal_allocation
#print axioms Allocation.equal_allocation
example : Allocation.quadratic_growth_stmt := Allocation.quadratic_growth
#print axioms Allocation.quadratic_growth
example : Allocation.linear_rounds_stmt := Allocation.linear_rounds
#print axioms Allocation.linear_rounds
example : Allocation.exp_tangent_stmt := Allocation.exp_tangent
#print axioms Allocation.exp_tangent
example : Allocation.spread_stmt := Allocation.spread
#print axioms Allocation.spread
example : Allocation.tangent_bill_stmt := Allocation.tangent_bill
#print axioms Allocation.tangent_bill
example : Allocation.moving_lower_stmt := Allocation.moving_lower
#print axioms Allocation.moving_lower
example : Allocation.dividing_batch_stmt := Allocation.dividing_batch
#print axioms Allocation.dividing_batch
example : Allocation.concentration_info_stmt := Allocation.concentration_info
#print axioms Allocation.concentration_info
example : Allocation.width_bound_stmt := Allocation.width_bound
#print axioms Allocation.width_bound
example : Allocation.max_term_stmt := Allocation.max_term
#print axioms Allocation.max_term
example : Allocation.moving_upper_stmt := Allocation.moving_upper
#print axioms Allocation.moving_upper
example : Allocation.gap_rate_stmt := Allocation.gap_rate
#print axioms Allocation.gap_rate
example : Allocation.relative_width_stmt := Allocation.relative_width
#print axioms Allocation.relative_width
example : Allocation.gap_formula_stmt := Allocation.gap_formula
#print axioms Allocation.gap_formula
example : Allocation.event_kernel_stmt := Allocation.event_kernel
#print axioms Allocation.event_kernel
example : Allocation.advancing_drift_stmt := Allocation.advancing_drift
#print axioms Allocation.advancing_drift
example : Allocation.summable_budget_stmt := Allocation.summable_budget
#print axioms Allocation.summable_budget
example : Allocation.bayes_cylinder_stmt := Allocation.bayes_cylinder
#print axioms Allocation.bayes_cylinder
example : Allocation.likelihood_cylinder_stmt := Allocation.likelihood_cylinder
#print axioms Allocation.likelihood_cylinder
example : Allocation.likelihood_event_stmt := Allocation.likelihood_event
#print axioms Allocation.likelihood_event
example : Allocation.posterior_vertex_stmt := Allocation.posterior_vertex
#print axioms Allocation.posterior_vertex
example : Allocation.bounded_density_stmt := Allocation.bounded_density
#print axioms Allocation.bounded_density
example : Allocation.heavier_rival_stmt := Allocation.heavier_rival
#print axioms Allocation.heavier_rival
example : Allocation.compare_product_stmt := Allocation.compare_product
#print axioms Allocation.compare_product
example : Allocation.empirical_odds_stmt := Allocation.empirical_odds
#print axioms Allocation.empirical_odds
example : Allocation.unavoidable_stmt := Allocation.unavoidable
#print axioms Allocation.unavoidable
example : Allocation.cone_obstruction_stmt := Allocation.cone_obstruction
#print axioms Allocation.cone_obstruction
example : Allocation.infeasible_certificate_stmt := Allocation.infeasible_certificate
#print axioms Allocation.infeasible_certificate
example : Allocation.low_budget_stmt := Allocation.low_budget
#print axioms Allocation.low_budget
example : Allocation.lower_drift_stmt := Allocation.lower_drift
#print axioms Allocation.lower_drift
example : Allocation.maximal_low_stmt := Allocation.maximal_low
#print axioms Allocation.maximal_low
example : Allocation.discard_small_stmt := Allocation.discard_small
#print axioms Allocation.discard_small
example : Allocation.raw_clock_stmt := Allocation.raw_clock
#print axioms Allocation.raw_clock
example : Allocation.centered_tilt_stmt := Allocation.centered_tilt
#print axioms Allocation.centered_tilt
example : Allocation.root_bounds_stmt := Allocation.root_bounds
#print axioms Allocation.root_bounds
example : Allocation.first_decay_stmt := Allocation.first_decay
#print axioms Allocation.first_decay
example : Allocation.wing_early_stmt := Allocation.wing_early
#print axioms Allocation.wing_early
example : Allocation.wing_exists_stmt := Allocation.wing_exists
#print axioms Allocation.wing_exists
example : Allocation.upper_excursion_stmt := Allocation.upper_excursion
#print axioms Allocation.upper_excursion
example : Allocation.lower_excursion_stmt := Allocation.lower_excursion
#print axioms Allocation.lower_excursion
example : Allocation.split_delay_stmt := Allocation.split_delay
#print axioms Allocation.split_delay
example : Allocation.sharp_left_lower_stmt := Allocation.sharp_left_lower
#print axioms Allocation.sharp_left_lower
example : Allocation.sharp_left_upper_stmt := Allocation.sharp_left_upper
#print axioms Allocation.sharp_left_upper
example : Allocation.sqrt_upper_stmt := Allocation.sqrt_upper
#print axioms Allocation.sqrt_upper
example : Allocation.far_right_stmt := Allocation.far_right
#print axioms Allocation.far_right
example : Allocation.subharmonic_floor_stmt := Allocation.subharmonic_floor
#print axioms Allocation.subharmonic_floor
example : Allocation.finite_floor_stmt := Allocation.finite_floor
#print axioms Allocation.finite_floor
example : Allocation.force_right_stmt := Allocation.force_right
#print axioms Allocation.force_right
example : Allocation.strip_estimate_stmt := Allocation.strip_estimate
#print axioms Allocation.strip_estimate

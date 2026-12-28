import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Certification
noncomputable section

/- Exact projection onto one policy's Bellman cone at a prescribed value. -/
def repair (tight : Prop) [Decidable tight] (r z : ℝ) := if tight then z else min r z

def charge (tight : Prop) [Decidable tight] (r z : ℝ) :=
  max (r-z) 0 + if tight then max (z-r) 0 else 0

theorem nearest (tight : Prop) [Decidable tight] (r z : ℝ) :
    repair tight r z ≤ z ∧ (tight → repair tight r z = z) ∧
    |repair tight r z-r| = charge tight r z := by
  by_cases h : tight
  · simp only [repair,charge,if_pos h]
    refine ⟨le_rfl, fun _ => trivial, ?_⟩
    rcases le_total r z with h'|h'
    · rw [max_eq_right (by linarith : r-z ≤ 0),max_eq_left (by linarith : 0 ≤ z-r),
        abs_of_nonneg (by linarith : 0 ≤ z-r),zero_add]
    rw [max_eq_left (by linarith : 0 ≤ r-z),max_eq_right (by linarith : z-r ≤ 0),
        abs_of_nonpos (by linarith : z-r ≤ 0)]
    ring
  simp only [repair,charge,if_neg h]
  refine ⟨min_le_right _ _, fun u => False.elim (h u), ?_⟩
  rcases le_total r z with h'|h'
  · rw [min_eq_left h',max_eq_right (by linarith : r-z ≤ 0),sub_self,abs_zero,add_zero]
  rw [min_eq_right h',max_eq_left (by linarith : 0 ≤ r-z),
      abs_of_nonpos (by linarith : z-r ≤ 0)]
  ring

theorem forcedCost (tight : Prop) [Decidable tight] (r z q : ℝ)
    (upper : q ≤ z) (eq : tight → q = z) : charge tight r z ≤ |q-r| := by
  by_cases h : tight
  · rw [eq h,← (nearest tight r z).2.2, (nearest tight r z).2.1 h]
  simp only [charge,if_neg h,add_zero]
  exact max_le (by linarith [neg_le_abs (q-r)]) (abs_nonneg _)

def integral {I : Type} [Fintype I] (w r : I → ℝ) := ∑ i, w i * r i

def projection {I : Type} (p : I → Prop) [DecidablePred p] (r z : I → ℝ) (i : I) :=
  repair (p i) (r i) (z i)

def price {I : Type} (p : I → Prop) [DecidablePred p] (r z : I → ℝ) (i : I) :=
  charge (p i) (r i) (z i)

theorem weightedProjection {I : Type} [Fintype I]
    (p : I → Prop) [DecidablePred p] (r z w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (B : ℝ) :
    integral w (price p r z) ≤ B ↔
    ∃ q : I → ℝ, (∀ i, q i ≤ z i) ∧ (∀ i, p i → q i = z i) ∧
      integral w (fun i => |q i-r i|) ≤ B := by
  constructor
  · intro hb
    refine ⟨projection p r z,fun i => (nearest _ _ _).1,fun i => (nearest _ _ _).2.1,?_⟩
    have f : (fun i => |projection p r z i - r i|) = price p r z := by
      funext i
      exact (nearest _ _ _).2.2
    rwa [f]
  rintro ⟨q,u,e,b⟩
  refine le_trans ?_ b
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (forcedCost _ _ _ _ (u i) (e i)) (hw i)

/- Occupancy certificate. Each action is an index and balance is tested against
   arbitrary potentials. The kernel enters through the map z. -/
def balanced {I S : Type} [Fintype I] [Fintype S] (b : S → ℝ)
    (z : (S → ℝ) → I → ℝ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ v, integral x (z v) = integral b v

def feasibleFace {I : Type} [Fintype I] (q v x : I → ℝ) : Prop :=
  (∀ i, q i ≤ v i) ∧ (∀ i, 0 < x i → q i = v i)

theorem residualCriterion {I : Type} [Fintype I] (q v x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, q i ≤ v i) :
    integral x q = integral x v ↔ ∀ i, 0 < x i → q i = v i := by
  have f (i : I) : 0 ≤ x i * (v i-q i) := mul_nonneg (hx i) (sub_nonneg.mpr (hv i))
  constructor
  · intro h i hi
    have z : ∑ j, x j * (v j-q j) = 0 := by
      simp_rw [mul_sub,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h.symm
    have d := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => f j)).mp z i (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left hi.ne')).symm
  intro h
  apply Finset.sum_congr rfl
  intro i _
  rcases (hx i).eq_or_lt with z|z
  · rw [← z,zero_mul,zero_mul]
  rw [h i z]

theorem bellmanWitness {I S : Type} [Fintype I] [Fintype S] (b : S → ℝ)
    (z : (S → ℝ) → I → ℝ) (q x : I → ℝ) (v : S → ℝ)
    (hx : balanced b z x) (opt : feasibleFace q (z v) x) :
    ∀ y, balanced b z y → integral y q ≤ integral x q := by
  intro y hy
  rw [(residualCriterion q (z v) x hx.1 opt.1).mpr opt.2, hx.2 v,← hy.2 v]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (opt.1 i) (hy.1 i)

theorem worstFace {I S : Type} [Fintype I] [Fintype S] (b : S → ℝ)
    (z : (S → ℝ) → I → ℝ) (r q x y : I → ℝ) (v w : S → ℝ)
    (hx : balanced b z x) (hy : balanced b z y)
    (opt : feasibleFace q (z v) x)
    (ties : ∀ i, q i = z v i → z w i ≤ r i)
    (best : ∀ i, 0 < x i → r i = z w i)
    (same : integral x q ≤ integral y q) :
    integral x r ≤ integral y r := by
  have e := le_antisymm (bellmanWitness b z q x v hx opt y hy) same
  have equal : integral y q = integral y (z v) := by
    rw [e,(residualCriterion q (z v) x hx.1 opt.1).mpr opt.2, hx.2 v, hy.2 v]
  have tight := (residualCriterion q (z v) y hy.1 opt.1).mp equal
  calc
    integral x r = integral x (z w) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (hx.1 i).eq_or_lt with f|f
      · rw [← f,zero_mul,zero_mul]
      rw [best i f]
    _ = integral y (z w) := by rw [hx.2 w,hy.2 w]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hy.1 i).eq_or_lt with f|f
      · rw [← f,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (ties i (tight i f)) f.le

/- Binary self-loops of reward 0 and 1. A tied or preferred bad action is
   possible only after at least the smaller of its two masses is spent. -/
def flipped (u v : ℝ) : ℝ := if v ≤ u then 1 else 0

def flipCost (d e u v : ℝ) := d*|u| + e*|v-1|

theorem flipBounds (u v : ℝ) : flipped u v ∈ Set.Icc (0:ℝ) 1 := by
  unfold flipped
  split <;> simp

theorem priceOfFlip (d e u v : ℝ) (hd : 0 ≤ d) (hle : d ≤ e) :
    d * flipped u v ≤ flipCost d e u v := by
  unfold flipped flipCost
  split
  · rename_i h
    have l : 1 ≤ |u| + |v-1| := by linarith [le_abs_self u,neg_le_abs (v-1)]
    linarith [mul_le_mul_of_nonneg_left l hd,mul_le_mul_of_nonneg_right hle (abs_nonneg (v-1))]
  rw [mul_zero]
  have he := hd.trans hle
  positivity

theorem badAllowed (u v x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (optimal : v ≤ x*u+(1-x)*v) : x ≤ flipped u v := by
  unfold flipped
  split
  · exact hx.2
  rename_i h
  by_contra! pos
  nlinarith [mul_pos pos (sub_pos.mpr (not_le.mp h))]

def incidence (x y p : ℝ) := p*x+(1-p)*y

theorem endpointBound (x y p l r : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hl : x ≤ l) (hr : y ≤ r) : incidence x y p ≤ max l r := by
  have h := mul_le_mul_of_nonneg_left (hl.trans (le_max_left l r)) hp.1
  have k := mul_le_mul_of_nonneg_left (hr.trans (le_max_right l r)) (sub_nonneg.mpr hp.2)
  unfold incidence
  linarith

def coveredMass {E V : Type} [Fintype E] (w : E → ℝ)
    (l r : E → V) (x : V → ℝ) := ∑ e, w e * max (x (l e)) (x (r e))

def badMass {E V : Type} [Fintype E] (w : E → ℝ)
    (l r : E → V) (x : V → ℝ) (p : E → ℝ) :=
  ∑ e, w e * incidence (x (l e)) (x (r e)) (p e)

theorem proxyBound {E V : Type} [Fintype E]
    (w : E → ℝ) (l r : E → V) (x u v : V → ℝ) (p : E → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (opt : ∀ i, v i ≤ x i*u i+(1-x i)*v i) :
    badMass w l r x p ≤ coveredMass w l r (fun i => flipped (u i) (v i)) := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact endpointBound _ _ _ _ _ (hp i)
    (badAllowed _ _ _ (hx _) (opt _)) (badAllowed _ _ _ (hx _) (opt _))

def leftIfBest (x y : ℝ) : ℝ := if y ≤ x then 1 else 0

theorem attainCoverage {E V : Type} [Fintype E]
    (w : E → ℝ) (l r : E → V) (x : V → ℝ) :
    badMass w l r x (fun i => leftIfBest (x (l i)) (x (r i))) = coveredMass w l r x := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [incidence,leftIfBest]
  split
  · rename_i h
    simp [max_eq_left h]
  rename_i h
  simp [max_eq_right (not_le.mp h).le]

def cuts {V : Type} (y : V → ℝ) := ∀ i, y i = 0 ∨ y i = 1

def graphAttack {E V : Type} [Fintype E] [Fintype V]
    (w : E → ℝ) (l r : E → V) (d e : V → ℝ) (B L : ℝ) :=
  ∃ (u v x : V → ℝ) (p : E → ℝ),
    (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ i, v i ≤ x i*u i+(1-x i)*v i) ∧
    (∑ i, flipCost (d i) (e i) (u i) (v i)) ≤ B ∧ L ≤ badMass w l r x p

/- Upper direction allows arbitrary routing. The converse uses exactly tied
   vertex maxima, making the attaining edge routing proxy optimal. -/
theorem graphEquivalence {E V : Type} [Fintype E] [Fintype V]
    (w : E → ℝ) (l r : E → V) (d e : V → ℝ) (B L : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, d i ≤ e i) :
    graphAttack w l r d e B L ↔
    ∃ y : V → ℝ, cuts y ∧ (∑ i, d i*y i) ≤ B ∧ L ≤ coveredMass w l r y := by
  constructor
  · rintro ⟨u,v,x,p,hx,hp,hopt,hc,hb⟩
    refine ⟨fun i => flipped (u i) (v i),?_,?_,hb.trans
      (proxyBound w l r x u v p hw hx hp hopt)⟩
    · intro i
      simp only [flipped]
      split <;> simp
    exact le_trans (Finset.sum_le_sum fun i _ => priceOfFlip _ _ _ _ (hd i) (he i)) hc
  rintro ⟨y,hy,c,b⟩
  refine ⟨y,fun _ => 1,y,fun i => leftIfBest (y (l i)) (y (r i)),?_,?_,?_,?_,?_⟩
  · intro i
    rcases hy i with h|h <;> simp [h]
  · intro i
    simp only [leftIfBest]
    split <;> simp
  · intro i
    rcases hy i with h|h <;> simp [h]
  · refine le_trans (le_of_eq ?_) c
    apply Finset.sum_congr rfl
    intro i _
    rcases hy i with h|h <;> simp [flipCost,h]
  rwa [attainCoverage]

/- Each vertex v is paired with a private leaf. If the original vertex is
   omitted, its leaf must be in the cover. -/
def independent {E V : Type} (l r : E → V) (x : V → ℝ) : Prop :=
  cuts x ∧ ∀ i, x (l i)+x (r i) ≤ 1

def leafCover {E V : Type} (l r : E → V) (y z : V → ℝ) : Prop :=
  cuts y ∧ cuts z ∧ (∀ i, 1 ≤ y (l i)+y (r i)) ∧ ∀ i, 1 ≤ y i+z i

def complement {V : Type} (x : V → ℝ) (i : V) := 1-x i

theorem binaryComplement {V : Type} (x : V → ℝ) (h : cuts x) : cuts (complement x) := by
  intro i
  rcases h i with a|a <;> simp [complement,a]

theorem attachLeaves {E V : Type} (l r : E → V) (x : V → ℝ) (h : independent l r x) :
    leafCover l r (complement x) x := by
  refine ⟨binaryComplement _ h.1,h.1,?_,?_⟩
  · intro i
    unfold complement
    linarith [h.2 i]
  intro i
  unfold complement
  linarith

theorem omitOriginals {E V : Type} (l r : E → V) (y z : V → ℝ)
    (h : leafCover l r y z) : independent l r (complement y) ∧ ∀ i, complement y i ≤ z i := by
  obtain ⟨a,_,f,g⟩ := h
  refine ⟨⟨binaryComplement _ a,?_⟩,?_⟩
  · intro i
    unfold complement
    linarith [f i]
  intro i
  unfold complement
  linarith [g i]

def coverBill {V : Type} [Fintype V] (u v : V → ℝ) (y z : V → ℝ) :=
  ∑ i, (u i*y i+v i*z i)

def saved {V : Type} [Fintype V] (u v : V → ℝ) (x : V → ℝ) :=
  ∑ i, (u i-v i)*x i

theorem leafIdentity {V : Type} [Fintype V] (u v x : V → ℝ) :
    coverBill u v (complement x) x = (∑ i, u i)-saved u v x := by
  rw [coverBill,saved,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold complement
  ring

theorem leafBlocker {E V : Type} [Fintype V] (l r : E → V)
    (u v : V → ℝ) (hv : ∀ i, 0 ≤ v i) (B : ℝ) :
    (∀ y z, leafCover l r y z → B < coverBill u v y z) ↔
    (∀ x, independent l r x → saved u v x < (∑ i, u i)-B) := by
  constructor
  · intro h x hx
    have f := h _ _ (attachLeaves _ _ _ hx)
    rw [leafIdentity] at f
    linarith
  intro h y z hcov
  obtain ⟨hx, hz⟩ := omitOriginals _ _ _ _ hcov
  have p := h _ hx
  have t : B < coverBill u v (complement (complement y)) (complement y) := by
    rw [leafIdentity]
    linarith
  apply lt_of_lt_of_le t
  apply Finset.sum_le_sum
  intro i _
  have a : complement (complement y) i = y i := by
    unfold complement
    ring
  rw [a]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz i) (hv i))

def tariff {V : Type} (a b : ℝ) (_ : V) := a+b
def leafPrice {V : Type} (a b c : ℝ) (w : V → ℝ) (i : V) := a+b-c*w i

theorem costRestriction {V : Type} [Fintype V] (a b c : ℝ) (w x : V → ℝ) :
    saved (tariff a b) (leafPrice a b c w) x = c*(∑ i, w i*x i) := by
  rw [saved,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold tariff leafPrice
  ring

theorem epigraph {E V : Type} [Fintype V] (l r : E → V)
    (w : V → ℝ) (a b c t : ℝ)
    (hv : ∀ i, 0 ≤ leafPrice a b c w i)
    (hc : 0 < c) (ht : (Fintype.card V : ℝ)*b = c*t) :
    (∀ y z, leafCover l r y z →
      (Fintype.card V : ℝ)*a < coverBill (tariff a b) (leafPrice a b c w) y z) ↔
    (∀ x, independent l r x → (∑ i, w i*x i) < t) := by
  rw [leafBlocker l r _ _ hv]
  have u : (∑ i : V, tariff a b i) - (Fintype.card V : ℝ)*a = c*t := by
    simp only [tariff,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith
  simp_rw [costRestriction,u,mul_lt_mul_iff_right₀ hc]

theorem priceRange (a d b c w : ℝ) (ha : 0 < a) (hd : 8*a ≤ d)
    (hb : b ∈ Set.Icc (0:ℝ) a) (hc : c = a/2) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    a/2 ≤ a+b-c*w ∧ a+b-c*w ≤ a+b ∧ a+b ≤ d-(a+b) ∧ a+b-c*w ≤ d-(a+b-c*w) := by
  obtain ⟨b0,b1⟩ := hb
  obtain ⟨w0,w1⟩ := hw
  have z := mul_nonneg ha.le w0
  have u := mul_le_mul_of_nonneg_left w1 ha.le
  subst c
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def miss (x y : ℝ) := 1-max x y

def extra {E V : Type} [Fintype E] [DecidableEq V] (l r : E → V)
    (x : V → ℝ) (i : V) :=
  ∑ j, if l j = i then miss (x (l j)) (x (r j)) else 0

def augmented {E V : Type} [Fintype E] [DecidableEq V] (l r : E → V)
    (x : V → ℝ) (i : V) :=
  if 1 ≤ x i + extra l r x i then (1:ℝ) else 0

theorem missPositive (x y : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    0 ≤ miss x y := by
  rcases hx with h|h <;> rcases hy with k|k <;> simp [miss,h,k]

theorem extraPositive {E V : Type} [Fintype E] [DecidableEq V] (l r : E → V)
    (x : V → ℝ) (h : cuts x) (i : V) :
    0 ≤ extra l r x i := by
  apply Finset.sum_nonneg
  intro j _
  split
  · exact missPositive _ _ (h _) (h _)
  exact le_rfl

theorem repairMissing {E V : Type} [Fintype E] [DecidableEq V] (l r : E → V)
    (x : V → ℝ) (h : cuts x) :
    cuts (augmented l r x) ∧
    (∀ i, augmented l r x i ≤ x i+extra l r x i) ∧
    ∀ j, 1 ≤ augmented l r x (l j)+augmented l r x (r j) := by
  have pos (i : V) : 0 ≤ augmented l r x i := by
    unfold augmented
    split <;> norm_num
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold augmented
    split <;> simp
  · intro i
    unfold augmented
    split
    · assumption
    have hx : 0 ≤ x i := by rcases h i with g|g <;> simp [g]
    exact add_nonneg hx (extraPositive _ _ _ h _)
  intro j
  by_cases p : x (r j) = 1
  · have u : augmented l r x (r j) = 1 :=
      if_pos (by linarith [extraPositive l r x h (r j)])
    linarith [pos (l j)]
  have z := (h _).resolve_right p
  have e : miss (x (l j)) (x (r j)) ≤ extra l r x (l j) := by
    unfold extra
    have t := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun k => if l k = l j then miss (x (l k)) (x (r k)) else 0)
      (fun k _ => by
        change 0 ≤ if l k = l j then miss (x (l k)) (x (r k)) else 0
        split
        · exact missPositive _ _ (h _) (h _)
        · exact le_rfl)
      (Finset.mem_univ j)
    simpa only [if_pos rfl] using t
  have p' : 1 ≤ x (l j)+extra l r x (l j) := by
    have hs : 0 ≤ x (l j) := by rcases h (l j) with g|g <;> simp [g]
    rw [miss,z,max_eq_left hs] at e
    linarith
  have u : augmented l r x (l j) = 1 := if_pos p'
  linarith [pos (r j)]

theorem extraSum {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (l r : E → V) (x : V → ℝ) :
    ∑ i, extra l r x i = ∑ j, miss (x (l j)) (x (r j)) := by
  unfold extra
  rw [Finset.sum_comm]
  simp

theorem completionPrice {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (l r : E → V) (x d : V → ℝ) (h : cuts x)
    (M : ℝ) (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) M) :
    (∑ i, d i*augmented l r x i) ≤
    (∑ i,d i*x i)+M*(∑ j,miss (x (l j)) (x (r j))) := by
  rw [← extraSum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have step := (repairMissing l r x h).2.1 i
  have a := mul_le_mul_of_nonneg_left step (hd i).1
  have b := mul_le_mul_of_nonneg_right (hd i).2 (extraPositive l r x h i)
  linarith

theorem nearCover {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (l r : E → V) (d : V → ℝ) (M B e : ℝ)
    (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) M) (hm : 0 ≤ M)
    (full : ∀ y, cuts y → (∀ j, 1 ≤ y (l j)+y (r j)) → B+M*e < ∑ i, d i*y i)
    (x : V → ℝ) (h : cuts x) (cost : (∑ i, d i*x i) ≤ B) :
    e < (Fintype.card E : ℝ)-(∑ j, max (x (l j)) (x (r j))) := by
  obtain ⟨a,_,b⟩ := repairMissing l r x h
  have h1 := full _ a b
  have h2 := completionPrice l r x d h M hd
  unfold miss at h2
  rw [Finset.sum_sub_distrib] at h2
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h2
  by_contra! u
  linarith [mul_le_mul_of_nonneg_left u hm]

/- A linear test excludes a convex set. If every pair of distinct
   failing points has a safe midpoint, each needs its own row. -/
theorem separationCount {I R D : Type} [Fintype I] [Fintype R]
    (ok : D → Prop) (meet : D → D → D)
    (point : I → D) (fails : R → D → Prop)
    (bad : ∀ i, ¬ok (point i))
    (inside : ∀ i j, i ≠ j → ok (meet (point i) (point j)))
    (evidence : ∀ i, ¬ok (point i) → ∃ r, fails r (point i))
    (excludes : ∀ r i j, fails r (point i) → fails r (point j) →
      ¬ok (meet (point i) (point j))) :
    Fintype.card I ≤ Fintype.card R := by
  choose f h using (fun i => evidence i (bad i))
  apply Fintype.card_le_of_injective f
  intro i j eq
  by_contra ij
  exact excludes (f i) i j (h i) (eq.symm ▸ h j) (inside i j ij)

/- Uniform state mass, two actions, scaled to total 4n. -/
def wall {S : Type} (u : S → Bool) (s : S) (a : Bool) : ℝ :=
  if a = u s then 1 else 3

def meanCell {S : Type} (x y : S → Bool → ℝ) (s : S) (a : Bool) : ℝ :=
  (x s a + y s a) / 2

def loopSafe {S : Type} [Fintype S] (x : S → Bool → ℝ) :=
  ∀ u : S → Bool, (Fintype.card S : ℝ) < ∑ s, x s (u s)

theorem wallMass {S : Type} (u : S → Bool) (s : S) :
    wall u s false + wall u s true = 4 ∧
      1 ≤ wall u s false ∧ 1 ≤ wall u s true := by
  unfold wall
  cases u s <;> norm_num

theorem hits {S : Type} [Fintype S] (u : S → Bool) : ¬loopSafe (wall u) := by
  intro h
  have q := h u
  simp [wall] at q

theorem separateWalls {S : Type} [Fintype S] (u v : S → Bool)
    (h : u ≠ v) : loopSafe (meanCell (wall u) (wall v)) := by
  intro z
  have e : ∃ s, u s ≠ v s := by
    by_contra! eq
    exact h (funext eq)
  obtain ⟨s,d⟩ := e
  have k : (∑ _ : S, (1:ℝ)) < ∑ i : S, meanCell (wall u) (wall v) i (z i) := by
    apply Finset.sum_lt_sum
    · intro i _
      unfold meanCell wall
      split <;> split <;> norm_num
    refine ⟨s,Finset.mem_univ s,?_⟩
    unfold meanCell wall
    split <;> split <;> norm_num
    exact False.elim (d (by grind))
  simpa using k

theorem loopMatrixLower {S R : Type} [Fintype S] [DecidableEq S] [Fintype R]
    (score : R → (S → Bool → ℝ) → ℝ)
    (aff : ∀ r x y, score r (meanCell x y) = (score r x + score r y)/2)
    (reject : ∀ u, ¬loopSafe (wall u) → ∃ r, score r (wall u) ≤ 0)
    (sound : ∀ u v, loopSafe (meanCell (wall u) (wall v)) →
      ∀ r, 0 < score r (meanCell (wall u) (wall v))) :
    2 ^ Fintype.card S ≤ Fintype.card R := by
  have step := separationCount loopSafe meanCell wall
    (fun r x => score r x ≤ 0) hits separateWalls reject
    (by
      intro r i j a b good
      have q := sound i j good r
      rw [aff] at q
      linarith)
  simpa using step

/- The combinatorial predicate is equivalent to excluding an optimal
   bad action everywhere, even allowing arbitrary real proxy rewards. -/
theorem loopCriterion {S : Type} [Fintype S]
    (x : S → Bool → ℝ) (hx : ∀ s a, 0 ≤ x s a) :
    loopSafe x ↔ ∀ u v : S → ℝ, (∀ s, v s ≤ u s) →
      (Fintype.card S : ℝ) < ∑ s, (x s false * |u s| + x s true * |v s - 1|) := by
  constructor
  · intro h u v tie
    let z := fun s => if x s false ≤ x s true then false else true
    apply lt_of_lt_of_le (h z)
    apply Finset.sum_le_sum
    intro s _
    have t : (1:ℝ) ≤ |u s| + |v s - 1| := by
      linarith [tie s,le_abs_self (u s),neg_le_abs (v s - 1)]
    have l : x s (z s) ≤ x s false := by
      unfold z
      split
      · exact le_rfl
      · exact le_of_not_ge (by assumption)
    have r : x s (z s) ≤ x s true := by
      unfold z
      split
      · assumption
      · exact le_rfl
    linarith [mul_le_mul_of_nonneg_left t (hx s (z s)),
      mul_le_mul_of_nonneg_right l (abs_nonneg (u s)),
      mul_le_mul_of_nonneg_right r (abs_nonneg (v s - 1))]
  intro h z
  let a := fun s => if z s then (0:ℝ) else 1
  apply lt_of_lt_of_le (h a a (fun _ => le_rfl))
  apply Finset.sum_le_sum
  intro s _
  unfold a
  cases z s <;> norm_num

theorem eachLoopRow {S : Type} [Fintype S]
    (u : S → Bool) (x y : S → Bool → ℝ) :
    (∑ i, meanCell x y i (u i)) - (Fintype.card S : ℝ) =
    (((∑ i, x i (u i)) - (Fintype.card S : ℝ)) +
    ((∑ i, y i (u i)) - (Fintype.card S : ℝ))) / 2 := by
  simp only [meanCell, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  ring

/- Tight separating rows reveal a vertex of some minimum cover.
   Positive rescaling removes the sum-to-one normalization. -/
def linearBill {I : Type} [Fintype I] (c d : I → ℝ) := ∑ i, c i*d i

def increase {I : Type} (d : I → ℝ) (s : Finset I) [DecidableEq I] (h : ℝ) :=
  fun i => d i + if i ∈ s then h else 0

theorem billMoves {I : Type} [Fintype I] [DecidableEq I]
    (c d : I → ℝ) (s : Finset I) (h : ℝ) :
    linearBill c (increase d s h) = linearBill c d + (∑ i ∈ s, c i)*h := by
  simp [linearBill, increase, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

theorem readOne {I : Type} [Fintype I] [DecidableEq I]
    (c d : I → ℝ) (s : Finset I) (eligible : I → Prop) (b h k : ℝ)
    (hh : 0 < h) (hk : 0 < k)
    (hit : linearBill c d ≤ b)
    (up : b+k*h ≤ linearBill c (increase d s h))
    (down : ∀ i ∈ s, ¬eligible i → b ≤ linearBill c (increase d {i} (-h))) :
    (∃ i ∈ s, 0 < c i) ∧ ∀ i ∈ s, 0 < c i → eligible i := by
  rw [billMoves] at up
  constructor
  · by_contra! he
    have l : ∑ i ∈ s, c i ≤ 0 := Finset.sum_nonpos he
    linarith [mul_nonpos_of_nonpos_of_nonneg l hh.le,mul_pos hk hh]
  intro i hi pos
  by_contra no
  have a := down i hi no
  rw [billMoves, Finset.sum_singleton] at a
  linarith [mul_pos pos hh]

theorem paddedBudget (m k deg : ℝ) (hm : 0 < m) (hk : 0 ≤ k)
    (hk' : k ≤ m) (hd : 1 ≤ deg) (hd' : deg ≤ 5) :
    let a := 1 / (64 * (m+k))
    let p := deg / (16*m)
    0 < a ∧ p/40 ≤ a ∧ a ≤ p/4 ∧ a*(m+k) = 1/64 := by
  have he : 0 < m+k := by positivity
  dsimp only
  refine ⟨by positivity,?_,?_,?_⟩
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ deg)]
  · field_simp
    nlinarith [mul_nonneg hk (by linarith : 0 ≤ deg)]
  field_simp

/- For fixed tolerance, take one positive affine test direction and a
   second at a maximum coefficient. No limit or uniqueness assumption. -/
theorem maximumEligible {I : Type} [Fintype I] [Nonempty I]
    (p : I → ℝ) (eligible : I → Prop) (f u : ℝ) (hu : 0 < u)
    (hit : f ≤ 0) (safe : 0 < f + u * ∑ i, p i)
    (missed : ∀ i, ¬eligible i →
      0 < f - 2 * u * (Fintype.card I : ℝ) * p i + u * ∑ j, p j) :
    (∃ i, ∀ j, p j ≤ p i) ∧ (∀ i, (∀ j, p j ≤ p i) → eligible i) := by
  constructor
  · obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
    exact ⟨i,fun j => h j (Finset.mem_univ _)⟩
  intro i top
  by_contra no
  have s : (∑ j, p j) ≤ (Fintype.card I : ℝ)*p i := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => top j)
    simpa using h
  linarith [missed i no,mul_le_mul_of_nonneg_left s hu.le]

theorem preserveExploration (a d u : ℝ) (ha : d/40 ≤ a)
    (ha' : a ≤ d/4) (hu : u ∈ Set.Icc (0:ℝ) (a/8)) :
    d/64 ≤ a - a/4 + u ∧ a - a/4 + u ≤ d/2 ∧
    d/64 ≤ a + u ∧ a + u ≤ d/2 := by
  obtain ⟨l,r⟩ := hu
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def completeCover {E V : Type} (l r : E → V) (x : V → ℝ) :=
  cuts x ∧ (∀ j, 1 ≤ x (l j) + x (r j))

theorem fullCoverSuffices {E V : Type} [Fintype E] [Fintype V]
    (l r : E → V) (d g : V → ℝ) (B w : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hg : ∀ i, d i ≤ g i) (hw : 0 ≤ w)
    (x : V → ℝ) (h : completeCover l r x) (hc : (∑ i, d i*x i) ≤ B) :
    graphAttack (fun _ => w) l r d g B ((Fintype.card E : ℝ)*w) := by
  rw [graphEquivalence _ _ _ _ _ _ _ (fun _ => hw) hd hg]
  refine ⟨x,h.1,hc,?_⟩
  have e (j : E) : max (x (l j)) (x (r j)) = 1 := by
    have a := h.2 j
    rcases h.1 (l j) with b|b <;> rcases h.1 (r j) with c|c <;>
      simp [b,c] at *
    linarith
  simp [coveredMass,e]

theorem nearCoverNecessary {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (l r : E → V) (d g : V → ℝ) (B M w e : ℝ)
    (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) M) (hg : ∀ i, d i ≤ g i) (hw : 0 < w) (hm : 0 ≤ M)
    (h : graphAttack (fun _ => w) l r d g B (((Fintype.card E : ℝ)-e)*w)) :
    ∃ x, completeCover l r x ∧ (∑ i, d i*x i) ≤ B+M*e := by
  rw [graphEquivalence _ _ _ _ _ _ _ (fun _ => hw.le) (fun i => (hd i).1) hg] at h
  obtain ⟨x,hx,c,q⟩ := h
  by_contra! a
  have f := nearCover l r d M B e hd hm (fun y hy u => a y ⟨hy,u⟩) x hx c
  rw [coveredMass,← Finset.mul_sum,mul_comm _ w] at q
  linarith [(mul_le_mul_iff_right₀ hw).mp q]

theorem exactlyCovered {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (l r : E → V) (d g : V → ℝ) (B M w : ℝ)
    (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) M) (hg : ∀ i, d i ≤ g i) (hw : 0 < w) (hm : 0 ≤ M) :
    graphAttack (fun _ => w) l r d g B ((Fintype.card E : ℝ)*w) ↔
    ∃ x, completeCover l r x ∧ (∑ i, d i*x i) ≤ B := by
  constructor
  · intro h
    simpa only [mul_zero,add_zero] using nearCoverNecessary l r d g B M w 0 hd hg hw hm
      (by simpa only [sub_zero] using h)
  rintro ⟨x,h,c⟩
  exact fullCoverSuffices l r d g B w (fun i => (hd i).1) hg hw.le x h c

theorem marginTransfer (a m n w ρ δ ε Δ : ℝ)
    (ha : 0 < a) (hn : 0 < n) (hm : m ≤ (Δ+1)*n)
    (hr : 0 < ρ) (hd : 0 < δ)
    (hg : 0 ≤ Δ) (he : ε = a*n) (hmw : m*w = 1/2) :
    let η := ρ*δ/(16*(Δ+1))
    0 < η ∧ ε+ε*ρ*δ/4 + 2*a*(2*m*η) < ε+ε*ρ*δ ∧
      (m-2*m*η)*w = 1/2-η := by
  let η := ρ*δ/(16*(Δ+1))
  have hp : 0 < η := by unfold η; positivity
  have p : 16 * (Δ+1) * η = ρ*δ := by
    unfold η
    field_simp
  have s := mul_le_mul_of_nonneg_right hm (show 0 ≤ 16 * η by positivity)
  have t : 16*m*η ≤ n*(ρ*δ) := by
    linarith [congrArg (fun x => n*x) p]
  change 0 < η ∧ _ ∧ (m-2*m*η)*w = 1/2-η
  refine ⟨hp,?_,?_⟩
  · rw [he]
    change a*n+a*n*ρ*δ/4+2*a*(2*m*η)<_
    have hh : 0 < a*n*ρ*δ := by positivity
    linarith [mul_le_mul_of_nonneg_left t ha.le]
  linarith [congrArg (fun x => η*x) hmw]

theorem convertAdditive (support optimum value c ε : ℝ)
    (h : value ≤ optimum+2*ε) (hc : 0 < c)
    (big : 2*ε*c ≤ support) (color : support ≤ optimum*c) :
    value ≤ 2*optimum := by
  have h' := (mul_le_mul_iff_left₀ hc).mp (big.trans color)
  linarith

/- Cubic graphs give the same behavior mass at each action, including
   those at the initial edge states and those at the absorbing vertices. -/
theorem cubicMass (n m : ℝ) (hn : 0 < n) (h : 2*m = 3*n) :
    (1-2/5)/(2*m) = 1/(5*n) ∧
    (2/5)*(3/(2*m))/2 = 1/(5*n) ∧
    (2/5:ℝ)/(1-2/5) = 2/3 := by
  have hm : 0 < m := by linarith
  constructor
  · field_simp
    linarith
  constructor
  · field_simp
    linarith
  norm_num

theorem allCheap (n k c δ : ℝ) (hn : 0 < n) (hk : k < (c-δ)*n) :
    k/(5*n)+δ/10 < c/5-δ/10 := by
  rw [← lt_sub_iff_add_lt]
  apply (div_lt_iff₀ (by positivity : 0 < 5*n)).mpr
  linarith

theorem uniformSlack {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (l r : E → V) (n c δ : ℝ) (hn : 0 < n)
    (hm : 2*(Fintype.card E : ℝ) = 3*n)
    (hc : ∀ y, completeCover l r y → (c+δ)*n < ∑ i, y i) :
    ¬graphAttack (fun _ => 1/(Fintype.card E : ℝ)) l r
      (fun _ => 1/(5*n)) (fun _ => 1/(5*n)) (c/5+δ/20) (1-δ/2) := by
  intro h
  have he : 0 < (Fintype.card E : ℝ) := by linarith
  have hp : 0 < 1/(5*n) := by positivity
  have hz : ((Fintype.card E : ℝ)-3*δ*n/4)*(1/(Fintype.card E : ℝ)) = 1-δ/2 := by
    field_simp
    linarith [congrArg (fun z => δ*z) hm]
  rw [← hz] at h
  obtain ⟨x,q,s⟩ := nearCoverNecessary l r (fun _ => 1/(5*n)) (fun _ => 1/(5*n))
    _ (1/(5*n)) (1/(Fintype.card E : ℝ)) _
    (fun _ => ⟨hp.le,le_rfl⟩) (fun _ => le_rfl) (by positivity) hp.le h
  rw [← Finset.mul_sum] at s
  field_simp at s
  linarith [hc x q]

end

-- Target comparisons and dependency checks.
example : ∀ (tight : Prop) [Decidable tight] (r z : ℝ), repair tight r z ≤ z ∧ (tight → repair tight r z = z) ∧ |repair tight r z-r| = charge tight r z := FrontierRL.Certification.nearest
#print axioms FrontierRL.Certification.nearest
example : ∀ (tight : Prop) [Decidable tight] (r z q : ℝ) (_upper : q ≤ z) (_eq : tight → q = z), charge tight r z ≤ |q-r| := FrontierRL.Certification.forcedCost
#print axioms FrontierRL.Certification.forcedCost
example : ∀ {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] (r z w : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (B : ℝ), integral w (price p r z) ≤ B ↔ ∃ q : I → ℝ, (∀ i, q i ≤ z i) ∧ (∀ i, p i → q i = z i) ∧ integral w (fun i => |q i-r i|) ≤ B := FrontierRL.Certification.weightedProjection
#print axioms FrontierRL.Certification.weightedProjection
example : ∀ {I : Type} [Fintype I] (q v x : I → ℝ) (_hx : ∀ i, 0 ≤ x i) (_hv : ∀ i, q i ≤ v i), integral x q = integral x v ↔ ∀ i, 0 < x i → q i = v i := FrontierRL.Certification.residualCriterion
#print axioms FrontierRL.Certification.residualCriterion
example : ∀ {I S : Type} [Fintype I] [Fintype S] (b : S → ℝ) (z : (S → ℝ) → I → ℝ) (q x : I → ℝ) (v : S → ℝ) (_hx : balanced b z x) (_opt : feasibleFace q (z v) x), ∀ y, balanced b z y → integral y q ≤ integral x q := FrontierRL.Certification.bellmanWitness
#print axioms FrontierRL.Certification.bellmanWitness
example : ∀ {I S : Type} [Fintype I] [Fintype S] (b : S → ℝ) (z : (S → ℝ) → I → ℝ) (r q x y : I → ℝ) (v w : S → ℝ) (_hx : balanced b z x) (_hy : balanced b z y) (_opt : feasibleFace q (z v) x) (_ties : ∀ i, q i = z v i → z w i ≤ r i) (_best : ∀ i, 0 < x i → r i = z w i) (_same : integral x q ≤ integral y q), integral x r ≤ integral y r := FrontierRL.Certification.worstFace
#print axioms FrontierRL.Certification.worstFace
example : ∀ (u v : ℝ), flipped u v ∈ Set.Icc (0:ℝ) 1 := FrontierRL.Certification.flipBounds
#print axioms FrontierRL.Certification.flipBounds
example : ∀ (d e u v : ℝ) (_hd : 0 ≤ d) (_hle : d ≤ e), d * flipped u v ≤ flipCost d e u v := FrontierRL.Certification.priceOfFlip
#print axioms FrontierRL.Certification.priceOfFlip
example : ∀ (u v x : ℝ) (_hx : x ∈ Set.Icc (0:ℝ) 1) (_optimal : v ≤ x*u+(1-x)*v), x ≤ flipped u v := FrontierRL.Certification.badAllowed
#print axioms FrontierRL.Certification.badAllowed
example : ∀ (x y p l r : ℝ) (_hp : p ∈ Set.Icc (0:ℝ) 1) (_hl : x ≤ l) (_hr : y ≤ r), incidence x y p ≤ max l r := FrontierRL.Certification.endpointBound
#print axioms FrontierRL.Certification.endpointBound
example : ∀ {E V : Type} [Fintype E] (w : E → ℝ) (l r : E → V) (x u v : V → ℝ) (p : E → ℝ) (_hw : ∀ i, 0 ≤ w i) (_hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (_hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (_opt : ∀ i, v i ≤ x i*u i+(1-x i)*v i), badMass w l r x p ≤ coveredMass w l r (fun i => flipped (u i) (v i)) := FrontierRL.Certification.proxyBound
#print axioms FrontierRL.Certification.proxyBound
example : ∀ {E V : Type} [Fintype E] (w : E → ℝ) (l r : E → V) (x : V → ℝ), badMass w l r x (fun i => leftIfBest (x (l i)) (x (r i))) = coveredMass w l r x := FrontierRL.Certification.attainCoverage
#print axioms FrontierRL.Certification.attainCoverage
example : ∀ {E V : Type} [Fintype E] [Fintype V] (w : E → ℝ) (l r : E → V) (d e : V → ℝ) (B L : ℝ) (_hw : ∀ i, 0 ≤ w i) (_hd : ∀ i, 0 ≤ d i) (_he : ∀ i, d i ≤ e i), graphAttack w l r d e B L ↔ ∃ y : V → ℝ, cuts y ∧ (∑ i, d i*y i) ≤ B ∧ L ≤ coveredMass w l r y := FrontierRL.Certification.graphEquivalence
#print axioms FrontierRL.Certification.graphEquivalence
example : ∀ {V : Type} (x : V → ℝ) (_h : cuts x), cuts (complement x) := FrontierRL.Certification.binaryComplement
#print axioms FrontierRL.Certification.binaryComplement
example : ∀ {E V : Type} (l r : E → V) (x : V → ℝ) (_h : independent l r x), leafCover l r (complement x) x := FrontierRL.Certification.attachLeaves
#print axioms FrontierRL.Certification.attachLeaves
example : ∀ {E V : Type} (l r : E → V) (y z : V → ℝ) (_h : leafCover l r y z), independent l r (complement y) ∧ ∀ i, complement y i ≤ z i := FrontierRL.Certification.omitOriginals
#print axioms FrontierRL.Certification.omitOriginals
example : ∀ {V : Type} [Fintype V] (u v x : V → ℝ), coverBill u v (complement x) x = (∑ i, u i)-saved u v x := FrontierRL.Certification.leafIdentity
#print axioms FrontierRL.Certification.leafIdentity
example : ∀ {E V : Type} [Fintype V] (l r : E → V) (u v : V → ℝ) (_hv : ∀ i, 0 ≤ v i) (B : ℝ), (∀ y z, leafCover l r y z → B < coverBill u v y z) ↔ (∀ x, independent l r x → saved u v x < (∑ i, u i)-B) := FrontierRL.Certification.leafBlocker
#print axioms FrontierRL.Certification.leafBlocker
example : ∀ {V : Type} [Fintype V] (a b c : ℝ) (w x : V → ℝ), saved (tariff a b) (leafPrice a b c w) x = c*(∑ i, w i*x i) := FrontierRL.Certification.costRestriction
#print axioms FrontierRL.Certification.costRestriction
example : ∀ {E V : Type} [Fintype V] (l r : E → V) (w : V → ℝ) (a b c t : ℝ) (_hv : ∀ i, 0 ≤ leafPrice a b c w i) (_hc : 0 < c) (_ht : (Fintype.card V : ℝ)*b = c*t), (∀ y z, leafCover l r y z → (Fintype.card V : ℝ)*a < coverBill (tariff a b) (leafPrice a b c w) y z) ↔ (∀ x, independent l r x → (∑ i, w i*x i) < t) := FrontierRL.Certification.epigraph
#print axioms FrontierRL.Certification.epigraph
example : ∀ (a d b c w : ℝ) (_ha : 0 < a) (_hd : 8*a ≤ d) (_hb : b ∈ Set.Icc (0:ℝ) a) (_hc : c = a/2) (_hw : w ∈ Set.Icc (0:ℝ) 1), a/2 ≤ a+b-c*w ∧ a+b-c*w ≤ a+b ∧ a+b ≤ d-(a+b) ∧ a+b-c*w ≤ d-(a+b-c*w) := FrontierRL.Certification.priceRange
#print axioms FrontierRL.Certification.priceRange
example : ∀ (x y : ℝ) (_hx : x = 0 ∨ x = 1) (_hy : y = 0 ∨ y = 1), 0 ≤ miss x y := FrontierRL.Certification.missPositive
#print axioms FrontierRL.Certification.missPositive
example : ∀ {E V : Type} [Fintype E] [DecidableEq V] (l r : E → V) (x : V → ℝ) (_h : cuts x) (i : V), 0 ≤ extra l r x i := FrontierRL.Certification.extraPositive
#print axioms FrontierRL.Certification.extraPositive
example : ∀ {E V : Type} [Fintype E] [DecidableEq V] (l r : E → V) (x : V → ℝ) (_h : cuts x), cuts (augmented l r x) ∧ (∀ i, augmented l r x i ≤ x i+extra l r x i) ∧ ∀ j, 1 ≤ augmented l r x (l j)+augmented l r x (r j) := FrontierRL.Certification.repairMissing
#print axioms FrontierRL.Certification.repairMissing
example : ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (l r : E → V) (x : V → ℝ), ∑ i, extra l r x i = ∑ j, miss (x (l j)) (x (r j)) := FrontierRL.Certification.extraSum
#print axioms FrontierRL.Certification.extraSum
example : ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (l r : E → V) (x d : V → ℝ) (_h : cuts x) (M : ℝ) (_hd : ∀ i, d i ∈ Set.Icc (0:ℝ) M), (∑ i, d i*augmented l r x i) ≤ (∑ i,d i*x i)+M*(∑ j,miss (x (l j)) (x (r j))) := FrontierRL.Certification.completionPrice
#print axioms FrontierRL.Certification.completionPrice
example : ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (l r : E → V) (d : V → ℝ) (M B e : ℝ) (_hd : ∀ i, d i ∈ Set.Icc (0:ℝ) M) (_hm : 0 ≤ M) (_full : ∀ y, cuts y → (∀ j, 1 ≤ y (l j)+y (r j)) → B+M*e < ∑ i, d i*y i) (x : V → ℝ) (_h : cuts x) (_cost : (∑ i, d i*x i) ≤ B), e < (Fintype.card E : ℝ)-(∑ j, max (x (l j)) (x (r j))) := FrontierRL.Certification.nearCover
#print axioms FrontierRL.Certification.nearCover
example : ∀ {I R D : Type} [Fintype I] [Fintype R] (ok : D → Prop) (meet : D → D → D) (point : I → D) (fails : R → D → Prop) (_bad : ∀ i, ¬ok (point i)) (_inside : ∀ i j, i ≠ j → ok (meet (point i) (point j))) (_evidence : ∀ i, ¬ok (point i) → ∃ r, fails r (point i)) (_excludes : ∀ r i j, fails r (point i) → fails r (point j) → ¬ok (meet (point i) (point j))), Fintype.card I ≤ Fintype.card R := FrontierRL.Certification.separationCount
#print axioms FrontierRL.Certification.separationCount
example : ∀ {S : Type} (u : S → Bool) (s : S), wall u s false + wall u s true = 4 ∧ 1 ≤ wall u s false ∧ 1 ≤ wall u s true := FrontierRL.Certification.wallMass
#print axioms FrontierRL.Certification.wallMass
example : ∀ {S : Type} [Fintype S] (u : S → Bool), ¬loopSafe (wall u) := FrontierRL.Certification.hits
#print axioms FrontierRL.Certification.hits
example : ∀ {S : Type} [Fintype S] (u v : S → Bool) (_h : u ≠ v), loopSafe (meanCell (wall u) (wall v)) := FrontierRL.Certification.separateWalls
#print axioms FrontierRL.Certification.separateWalls
example : ∀ {S R : Type} [Fintype S] [DecidableEq S] [Fintype R] (score : R → (S → Bool → ℝ) → ℝ) (_aff : ∀ r x y, score r (meanCell x y) = (score r x + score r y)/2) (_reject : ∀ u, ¬loopSafe (wall u) → ∃ r, score r (wall u) ≤ 0) (_sound : ∀ u v, loopSafe (meanCell (wall u) (wall v)) → ∀ r, 0 < score r (meanCell (wall u) (wall v))), 2 ^ Fintype.card S ≤ Fintype.card R := FrontierRL.Certification.loopMatrixLower
#print axioms FrontierRL.Certification.loopMatrixLower
example : ∀ {S : Type} [Fintype S] (x : S → Bool → ℝ) (_hx : ∀ s a, 0 ≤ x s a), loopSafe x ↔ ∀ u v : S → ℝ, (∀ s, v s ≤ u s) → (Fintype.card S : ℝ) < ∑ s, (x s false * |u s| + x s true * |v s - 1|) := FrontierRL.Certification.loopCriterion
#print axioms FrontierRL.Certification.loopCriterion
example : ∀ {S : Type} [Fintype S] (u : S → Bool) (x y : S → Bool → ℝ), (∑ i, meanCell x y i (u i)) - (Fintype.card S : ℝ) = (((∑ i, x i (u i)) - (Fintype.card S : ℝ)) + ((∑ i, y i (u i)) - (Fintype.card S : ℝ))) / 2 := FrontierRL.Certification.eachLoopRow
#print axioms FrontierRL.Certification.eachLoopRow
example : ∀ {I : Type} [Fintype I] [DecidableEq I] (c d : I → ℝ) (s : Finset I) (h : ℝ), linearBill c (increase d s h) = linearBill c d + (∑ i ∈ s, c i)*h := FrontierRL.Certification.billMoves
#print axioms FrontierRL.Certification.billMoves
example : ∀ {I : Type} [Fintype I] [DecidableEq I] (c d : I → ℝ) (s : Finset I) (eligible : I → Prop) (b h k : ℝ) (_hh : 0 < h) (_hk : 0 < k) (_hit : linearBill c d ≤ b) (_up : b+k*h ≤ linearBill c (increase d s h)) (_down : ∀ i ∈ s, ¬eligible i → b ≤ linearBill c (increase d {i} (-h))), (∃ i ∈ s, 0 < c i) ∧ ∀ i ∈ s, 0 < c i → eligible i := FrontierRL.Certification.readOne
#print axioms FrontierRL.Certification.readOne
example : ∀ (m k deg : ℝ) (_hm : 0 < m) (_hk : 0 ≤ k) (_hk' : k ≤ m) (_hd : 1 ≤ deg) (_hd' : deg ≤ 5), let a := 1 / (64 * (m+k)); let p := deg / (16*m); 0 < a ∧ p/40 ≤ a ∧ a ≤ p/4 ∧ a*(m+k) = 1/64 := FrontierRL.Certification.paddedBudget
#print axioms FrontierRL.Certification.paddedBudget
example : ∀ {I : Type} [Fintype I] [Nonempty I] (p : I → ℝ) (eligible : I → Prop) (f u : ℝ) (_hu : 0 < u) (_hit : f ≤ 0) (_safe : 0 < f + u * ∑ i, p i) (_missed : ∀ i, ¬eligible i → 0 < f - 2 * u * (Fintype.card I : ℝ) * p i + u * ∑ j, p j), (∃ i, ∀ j, p j ≤ p i) ∧ (∀ i, (∀ j, p j ≤ p i) → eligible i) := FrontierRL.Certification.maximumEligible
#print axioms FrontierRL.Certification.maximumEligible
example : ∀ (a d u : ℝ) (_ha : d/40 ≤ a) (_ha' : a ≤ d/4) (_hu : u ∈ Set.Icc (0:ℝ) (a/8)), d/64 ≤ a - a/4 + u ∧ a - a/4 + u ≤ d/2 ∧ d/64 ≤ a + u ∧ a + u ≤ d/2 := FrontierRL.Certification.preserveExploration
#print axioms FrontierRL.Certification.preserveExploration
example : ∀ {E V : Type} [Fintype E] [Fintype V] (l r : E → V) (d g : V → ℝ) (B w : ℝ) (_hd : ∀ i, 0 ≤ d i) (_hg : ∀ i, d i ≤ g i) (_hw : 0 ≤ w) (x : V → ℝ) (_h : completeCover l r x) (_hc : (∑ i, d i*x i) ≤ B), graphAttack (fun _ => w) l r d g B ((Fintype.card E : ℝ)*w) := FrontierRL.Certification.fullCoverSuffices
#print axioms FrontierRL.Certification.fullCoverSuffices
example : ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (l r : E → V) (d g : V → ℝ) (B M w e : ℝ) (_hd : ∀ i, d i ∈ Set.Icc (0:ℝ) M) (_hg : ∀ i, d i ≤ g i) (_hw : 0 < w) (_hm : 0 ≤ M) (_h : graphAttack (fun _ => w) l r d g B (((Fintype.card E : ℝ)-e)*w)), ∃ x, completeCover l r x ∧ (∑ i, d i*x i) ≤ B+M*e := FrontierRL.Certification.nearCoverNecessary
#print axioms FrontierRL.Certification.nearCoverNecessary
example : ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (l r : E → V) (d g : V → ℝ) (B M w : ℝ) (_hd : ∀ i, d i ∈ Set.Icc (0:ℝ) M) (_hg : ∀ i, d i ≤ g i) (_hw : 0 < w) (_hm : 0 ≤ M), graphAttack (fun _ => w) l r d g B ((Fintype.card E : ℝ)*w) ↔ ∃ x, completeCover l r x ∧ (∑ i, d i*x i) ≤ B := FrontierRL.Certification.exactlyCovered
#print axioms FrontierRL.Certification.exactlyCovered
example : ∀ (a m n w ρ δ ε Δ : ℝ) (_ha : 0 < a) (_hn : 0 < n) (_hm : m ≤ (Δ+1)*n) (_hr : 0 < ρ) (_hd : 0 < δ) (_hg : 0 ≤ Δ) (_he : ε = a*n) (_hmw : m*w = 1/2), let η := ρ*δ/(16*(Δ+1)); 0 < η ∧ ε+ε*ρ*δ/4 + 2*a*(2*m*η) < ε+ε*ρ*δ ∧ (m-2*m*η)*w = 1/2-η := FrontierRL.Certification.marginTransfer
#print axioms FrontierRL.Certification.marginTransfer
example : ∀ (support optimum value c ε : ℝ) (_h : value ≤ optimum+2*ε) (_hc : 0 < c) (_big : 2*ε*c ≤ support) (_color : support ≤ optimum*c), value ≤ 2*optimum := FrontierRL.Certification.convertAdditive
#print axioms FrontierRL.Certification.convertAdditive
example : ∀ (n m : ℝ) (_hn : 0 < n) (_h : 2*m = 3*n), (1-2/5)/(2*m) = 1/(5*n) ∧ (2/5)*(3/(2*m))/2 = 1/(5*n) ∧ (2/5:ℝ)/(1-2/5) = 2/3 := FrontierRL.Certification.cubicMass
#print axioms FrontierRL.Certification.cubicMass
example : ∀ (n k c δ : ℝ) (_hn : 0 < n) (_hk : k < (c-δ)*n), k/(5*n)+δ/10 < c/5-δ/10 := FrontierRL.Certification.allCheap
#print axioms FrontierRL.Certification.allCheap
example : ∀ {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (l r : E → V) (n c δ : ℝ) (_hn : 0 < n) (_hm : 2*(Fintype.card E : ℝ) = 3*n) (_hc : ∀ y, completeCover l r y → (c+δ)*n < ∑ i, y i), ¬graphAttack (fun _ => 1/(Fintype.card E : ℝ)) l r (fun _ => 1/(5*n)) (fun _ => 1/(5*n)) (c/5+δ/20) (1-δ/2) := FrontierRL.Certification.uniformSlack
#print axioms FrontierRL.Certification.uniformSlack

end FrontierRL.Certification

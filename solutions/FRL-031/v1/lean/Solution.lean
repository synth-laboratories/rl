import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Archimedean

set_option autoImplicit false

namespace FrontierRL.Visitation
noncomputable section

structure Cell where
  lo : ℕ
  mid : ℕ
  hi : ℕ

def valid (M : ℕ) (c : Cell) : Prop :=
  c.lo < c.mid ∧ c.mid < c.hi ∧ c.hi ≤ M

-- Countdown from k reaches the absorbing goal at offset j just when k ≤ j.
def reached (k j : ℕ) : ℝ := if k ≤ j then 1 else 0

-- Choose the two endpoints with total probability p, otherwise the midpoint.
def visit (c : Cell) (p : ℝ) (j : ℕ) : ℝ :=
  (1-p) * reached c.mid j + p * (reached c.lo j + reached c.hi j) / 2

def bit (b : Bool) : ℝ := if b then 1 else 0

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card α : ℝ)

abbrev Draws (N B : ℕ) := Fin N → Fin B
abbrev Rule (N B : ℕ) (D : Type) := Draws N B → (D → Option Bool) → D → ℝ

variable {N B : ℕ} {D : Type}

def bounded (f : Rule N B D) : Prop :=
  ∀ i y d, 0 ≤ f i y d ∧ f i y d ≤ 1

-- The learner sees the ordered uniform start tickets and every sampled bit.
-- Extra transition coins and learner randomness can be integrated out in f.
def seen (e : D ↪ Fin B) (i : Draws N B) (x : D → Bool) (d : D) : Option Bool :=
  if ∃ t, i t = e d then some (x d) else none

def copyFair (N B : ℕ) (D : Type) : Rule N B D :=
  fun _ y d => match y d with
    | some b => bit b
    | none => 1/2

-- Unassigned tickets lead to the last countdown, with equal contribution
-- under all policies. Expectation is taken before testing any coordinate.
def bias [Fintype D] (c : D → Cell) (e : D ↪ Fin B) (f : Rule N B D)
    (x : D → Bool) (j : ℕ) : ℝ :=
  (∑ d, visit (c d) (avg fun i => f i (seen e i x) d) j -
    ∑ d, visit (c d) (bit (x d)) j) / B

def price (L N B : ℕ) : ℝ := (1 - 1/(B:ℝ))^N * L / (4 * B)

def minimax : Prop :=
  ∀ (L N B : ℕ), 2^L ≤ B →
  ∃ (D : Type) (_ : Fintype D) (c : D → Cell) (e : D ↪ Fin B),
    Fintype.card D + 1 = 2^L ∧
    (∀ d, valid (2^L) (c d)) ∧
    (∀ f : Rule N B D, bounded f →
      ∃ (x : D → Bool) (j : ℕ), j < 2^L ∧ price L N B ≤ bias c e f x j) ∧
    bounded (copyFair N B D) ∧
    (∀ (x : D → Bool) (j : ℕ), j < 2^L →
      |bias c e (copyFair N B D) x j| ≤ price L N B)

def logarithmic : Prop :=
  ∀ L N : ℕ, 1 ≤ N → 2^L ≤ 2*N → (L:ℝ)/(16*N) ≤ price L N (2*N)

end
end FrontierRL.Visitation

namespace FrontierRL.Visitation
noncomputable section
open Finset

variable {L N B : ℕ} {D : Type}

private def wave (c : Cell) (j : ℕ) : ℝ :=
  reached c.lo j + reached c.hi j - 2 * reached c.mid j

private def move (m : ℕ) (c : Cell) : Cell :=
  ⟨m + c.lo, m + c.mid, m + c.hi⟩

private theorem wave_left {m j : ℕ} (a : j < m) (c : Cell) :
    wave (move m c) j = 0 := by
  simp [wave, reached, move, show ¬m + c.lo ≤ j by omega,
    show ¬m + c.hi ≤ j by omega, show ¬m + c.mid ≤ j by omega]

private theorem wave_right {m : ℕ} (c : Cell) (hc : valid m c) (j : ℕ) :
    wave c (m+j) = 0 := by
  unfold valid at hc
  simp [wave, reached, show c.lo ≤ m+j by omega, show c.mid ≤ m+j by omega,
    show c.hi ≤ m+j by omega]
  norm_num

private theorem wave_move (m : ℕ) (c : Cell) (j : ℕ) :
    wave (move m c) (m+j) = wave c j := by
  simp [wave, reached, move]

private theorem root_left {m j : ℕ} (a : j < m) :
    wave ⟨0, m, m + m⟩ j = 1 := by
  simp [wave, reached, show ¬m ≤ j by omega, show ¬m+m ≤ j by omega]

private theorem root_right {m j : ℕ} (a : j < m) :
    wave ⟨0, m, m + m⟩ (m+j) = -1 := by
  simp [wave, reached, show ¬m ≤ j by omega]
  norm_num

private def sign (b : Bool) : ℝ := if b then -1 else 1

-- The selected time is a function of the expert alone. Changing a bit
-- may move this time but cannot change support membership for that bit.
private structure Design (L : ℕ) (D : Type) [Fintype D] where
  cell : D → Cell
  good : ∀ d, valid (2^L) (cell d)
  size : Fintype.card D + 1 = 2^L
  time : (D → Bool) → ℕ
  withinRange : ∀ x, time x < 2^L
  mass : ∀ j, j < 2^L → (∑ d, |wave (cell d) j|) = L
  align : ∀ x d, wave (cell d) (time x) = sign (x d) * |wave (cell d) (time x)|
  stable : ∀ x y d, (∀ k, k ≠ d → x k = y k) →
    |wave (cell d) (time x)| = |wave (cell d) (time y)|

private abbrev Double (D : Type) := Option (D ⊕ D)
private abbrev left (d : D) : Double D := some (.inl d)
private abbrev right (d : D) : Double D := some (.inr d)

private def doubleCell (m : ℕ) (c : D → Cell) : Double D → Cell
  | none => ⟨0, m, m + m⟩
  | some (.inl d) => c d
  | some (.inr d) => move m (c d)

private def doubleTime (m : ℕ) (t : (D → Bool) → ℕ) (x : Double D → Bool) : ℕ :=
  if x none then m + t (x ∘ right) else t (x ∘ left)

private def extend [Fintype D] (a : Design L D) : Design (L+1) (Double D) where
  cell := doubleCell (2^L) a.cell
  time := doubleTime (2^L) a.time
  good := by
    intro d
    rw [pow_succ]
    have pos : 0 < 2^L := by positivity
    rcases d with _ | (d|d)
    · simp only [doubleCell,valid]
      omega
    · have h := a.good d
      simp only [doubleCell,valid] at *
      omega
    · have h := a.good d
      simp only [doubleCell,valid,move] at *
      omega
  size := by
    have h := a.size
    simp only [Double,Fintype.card_option,Fintype.card_sum,pow_succ]
    omega
  withinRange := by
    intro x
    have h := a.withinRange (x ∘ left)
    have k := a.withinRange (x ∘ right)
    rw [pow_succ]
    unfold doubleTime
    split <;> omega
  mass := by
    intro j hj
    rw [pow_succ] at hj
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [doubleCell, Nat.cast_add, Nat.cast_one]
    by_cases l : j < 2^L
    · simp only [root_left l, wave_left l, abs_one, abs_zero, sum_const_zero,
        add_zero, a.mass j l, add_comm]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
      have hk : k < 2^L := by omega
      simp only [root_right hk, wave_move, fun d => wave_right _ (a.good d) k,
        abs_neg,abs_one,abs_zero,sum_const_zero,zero_add,a.mass k hk]
      exact add_comm _ _
  align := by
    intro x d
    have l := a.withinRange (x ∘ left)
    have r := a.withinRange (x ∘ right)
    rcases d with _ | (d|d) <;> cases b : x none
    · simp [doubleCell,doubleTime,b,root_left l,sign]
    · simp [doubleCell,doubleTime,b,root_right r,sign]
    · simpa only [doubleCell,doubleTime,b,Bool.false_eq_true,if_false,Function.comp_apply,left]
        using a.align (x ∘ left) d
    · simp [doubleCell,doubleTime,b,wave_right _ (a.good d)]
    · simp [doubleCell,doubleTime,b,wave_left l]
    · simpa only [doubleCell,doubleTime,b,if_true,wave_move,Function.comp_apply,right]
        using a.align (x ∘ right) d
  stable := by
    intro x y d h
    rcases d with _ | (d|d)
    · have root (z : Double D → Bool) :
          |wave (doubleCell (2^L) a.cell none) (doubleTime (2^L) a.time z)| = 1 := by
        cases b : z none <;> simp [doubleCell,doubleTime,b,
          root_left (a.withinRange (z ∘ left)), root_right (a.withinRange (z ∘ right))]
      rw [root,root]
    · have b := h none (by simp)
      cases v : y none
      · simp only [doubleCell,doubleTime,b,v,Bool.false_eq_true,if_false]
        exact a.stable _ _ d (fun k hk => h (left k) (by simp [left,hk]))
      · simp [doubleCell,doubleTime,b,v,wave_right _ (a.good d)]
    · have b := h none (by simp)
      cases v : y none
      · simp [doubleCell,doubleTime,b,v,wave_left (a.withinRange (x ∘ left)),
          wave_left (a.withinRange (y ∘ left))]
      · simp only [doubleCell,doubleTime,b,v,if_true,wave_move]
        exact a.stable _ _ d (fun k hk => h (right k) (by simp [right,hk]))

private theorem design (L : ℕ) :
    ∃ (D : Type) (_ : Fintype D), Nonempty (Design L D) := by
  induction L with
  | zero =>
    refine ⟨Empty,inferInstance,⟨⟨Empty.elim,fun d => d.elim,by simp,
      fun _ => 0,by simp,by simp,fun _ d => d.elim,fun _ _ d => d.elim⟩⟩⟩
  | succ _ ih =>
    obtain ⟨D,i,⟨a⟩⟩ := ih
    exact ⟨Double D,inferInstance,⟨extend a⟩⟩

private def blank (b : Fin B) (i : Draws N B) : ℝ :=
  if ∃ t, i t = b then 0 else 1

private def tailMass (N B : ℕ) : ℝ := (1 - 1/(B:ℝ))^N

private theorem unsampled (N : ℕ) (b : Fin B) :
    avg (fun i : Draws N B => blank b i) = tailMass N B := by
  let u := fun k : Fin B => (1:ℝ) - if k = b then 1 else 0
  have single : ∑ k, u k = (B:ℝ) - 1 := by
    simp [u, sum_sub_distrib]
  have factor (i : Draws N B) : blank b i = ∏ t, u (i t) := by
    by_cases h : ∃ t, i t = b
    · simp only [blank, h, if_true]
      obtain ⟨t,ht⟩ := h
      exact (prod_eq_zero (mem_univ t) (by simp [u,ht])).symm
    · simp only [blank, h, if_false]
      exact (prod_eq_one fun t _ => by simp [u, show i t ≠ b from fun ht => h ⟨t,ht⟩]).symm
  have pos : 0 < (B:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
  unfold avg tailMass
  simp only [factor]
  rw [← Fintype.prod_sum (fun (_ : Fin N) k => u k)]
  simp only [single,prod_const,card_univ,Fintype.card_fin,Draws,Fintype.card_fun,
    Nat.cast_pow,← div_pow,sub_div,div_self pos.ne']

private theorem mean_const {A : Type} [Fintype A] [Nonempty A] (v : ℝ) :
    avg (fun _ : A => v) = v := by
  have pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  simp [avg]

private theorem mean_delta {A : Type} [Fintype A] [Nonempty A] (p : A → ℝ) (b z : ℝ) :
    avg (fun i => (p i - b) * z) = (avg p - b) * z := by
  rw [show avg p - b = avg p - avg (fun _ : A => b) by rw [mean_const]]
  simp only [avg, ← sum_mul,sum_sub_distrib]
  ring

private def cost (e : D ↪ Fin B) (f : Rule N B D) (x : D → Bool) (d : D) : ℝ :=
  (avg (fun i => f i (seen e i x) d) - bit (x d)) * sign (x d)

private theorem pair {e : D ↪ Fin B} {f : Rule N B D} (hf : bounded f)
    (x y : D → Bool) (d : D) (hd : y d = !(x d)) (rest : ∀ k, k ≠ d → x k = y k) :
    tailMass N B ≤ cost e f x d + cost e f y d := by
  haveI : NeZero B := ⟨(Nat.zero_lt_of_lt (e d).isLt).ne'⟩
  unfold cost
  rw [← unsampled N (e d), ← mean_delta, ← mean_delta]
  unfold avg
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  have hx := hf i (seen e i x) d
  have hy := hf i (seen e i y) d
  by_cases h : ∃ t, i t = e d
  · cases b : x d <;> simp [blank,h,hd,b,sign,bit] <;> linarith
  have same : seen e i x = seen e i y := by
    funext k
    by_cases hk : k = d
    · subst k
      simp [seen,h]
    · simp [seen,rest k hk]
  rw [same]
  cases b : x d <;> simp [blank,h,hd,b,sign,bit]

private theorem fair_cost (N : ℕ) (e : D ↪ Fin B) (x : D → Bool) (d : D) :
    cost e (copyFair N B D) x d = tailMass N B / 2 := by
  haveI : NeZero B := ⟨(Nat.zero_lt_of_lt (e d).isLt).ne'⟩
  unfold cost
  rw [← unsampled N (e d), ← mean_delta]
  unfold avg
  rw [div_right_comm, div_eq_mul_inv (∑ i : Draws N B, blank (e d) i) 2, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : ∃ t, i t = e d
  · simp [copyFair,seen,blank,h]
  cases b : x d <;> norm_num [copyFair,seen,blank,h,b,sign,bit]

private def diff (c : D → Cell) (e : D ↪ Fin B) (f : Rule N B D)
    (x : D → Bool) (j : ℕ) (d : D) : ℝ :=
  visit (c d) (avg fun i => f i (seen e i x) d) j - visit (c d) (bit (x d)) j

private theorem difference (c : D → Cell) (e : D ↪ Fin B) (f : Rule N B D)
    (x : D → Bool) (j : ℕ) (d : D) :
    diff c e f x j d = (avg (fun i => f i (seen e i x) d) - bit (x d)) *
      wave (c d) j / 2 := by
  unfold diff visit wave
  ring

private theorem as_sum [Fintype D] (c : D → Cell) (e : D ↪ Fin B) (f : Rule N B D)
    (x : D → Bool) (j : ℕ) : bias c e f x j = (∑ d, diff c e f x j d) / B := by
  simp only [bias,diff,sum_sub_distrib]

private theorem aligned [Fintype D] (a : Design L D) (e : D ↪ Fin B) (f : Rule N B D)
    (x : D → Bool) (d : D) :
    diff a.cell e f x (a.time x) d =
      cost e f x d * |wave (a.cell d) (a.time x)| / 2 := by
  rw [difference]
  conv_lhs => rw [a.align x d, ← mul_assoc]
  rfl

private def invert [DecidableEq D] (d : D) (x : D → Bool) (k : D) : Bool :=
  if k = d then !(x k) else x k

private theorem reindex [Fintype D] [DecidableEq D] (d : D) (g : (D → Bool) → ℝ) :
    ∑ x, g (invert d x) = ∑ x, g x := by
  have inv : Function.Involutive (invert d) := by
    intro x
    funext k
    by_cases h : k = d <;> simp [invert,h]
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ inv) _ g (fun _ => rfl)

private theorem perCell [Fintype D] [DecidableEq D] (a : Design L D) (e : D ↪ Fin B)
    (f : Rule N B D) (hf : bounded f) (d : D) :
    (∑ x, tailMass N B * |wave (a.cell d) (a.time x)| / 4) ≤
      ∑ x, diff a.cell e f x (a.time x) d := by
  let g := fun x => diff a.cell e f x (a.time x) d
  have half : ∑ x, g x = ∑ x, (g x + g (invert d x)) / 2 := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, reindex d g]
    ring
  change _ ≤ ∑ x, g x
  rw [half]
  apply sum_le_sum
  intro x _
  have rest : ∀ k, k ≠ d → x k = invert d x k := fun k h => by simp [invert,h]
  have p := pair (e := e) hf x (invert d x) d (by simp [invert]) rest
  have h := mul_le_mul_of_nonneg_right p (abs_nonneg (wave (a.cell d) (a.time x)))
  dsimp only [g]
  rw [aligned,aligned,← a.stable x (invert d x) d rest]
  linarith

private theorem difficult [Fintype D] (a : Design L D) (e : D ↪ Fin B) (f : Rule N B D)
    (hf : bounded f) :
    ∃ (x : D → Bool) (j : ℕ), j < 2^L ∧ price L N B ≤ bias a.cell e f x j := by
  classical
  have total : (∑ _ : D → Bool, tailMass N B * L / 4) ≤
      ∑ x, ∑ d, diff a.cell e f x (a.time x) d := by
    have h := sum_le_sum (s := univ) (fun d _ => perCell a e f hf d)
    rw [sum_comm, sum_comm (f := fun d x => diff a.cell e f x (a.time x) d)] at h
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, fun x => a.mass _ (a.withinRange x)] at h ⊢
    exact h
  obtain ⟨x, hx⟩ : ∃ x, tailMass N B * L / 4 ≤ ∑ d, diff a.cell e f x (a.time x) d := by
    by_contra! h
    exact (not_lt_of_ge total) (sum_lt_sum_of_nonempty univ_nonempty fun x _ => h x)
  refine ⟨x,a.time x,a.withinRange x,?_⟩
  rw [as_sum,price,← div_div]
  exact div_le_div_of_nonneg_right hx (by positivity)

private theorem attainable [Fintype D] (a : Design L D) (e : D ↪ Fin B) (p : 0 < B)
    (N : ℕ) (x : D → Bool) (j : ℕ) (hj : j < 2^L) :
    |bias a.cell e (copyFair N B D) x j| ≤ price L N B := by
  have hn : 0 ≤ tailMass N B := by
    apply pow_nonneg
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (B:ℝ))).mpr
      (by rw [one_mul]; exact_mod_cast p))
  have coord (d : D) :
      |diff a.cell e (copyFair N B D) x j d| = tailMass N B / 2 * |wave (a.cell d) j| / 2 := by
    have h := congrArg (fun q : ℝ => |q|) (fair_cost N e x d)
    have hs : |sign (x d)| = 1 := by cases x d <;> simp [sign]
    dsimp only [cost] at h
    rw [abs_mul,hs,mul_one,abs_of_nonneg (by positivity : 0 ≤ tailMass N B / 2)] at h
    rw [difference,abs_div,abs_mul,h,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [as_sum,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ B),price,← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [coord, div_eq_mul_inv, ← sum_mul, ← mul_sum,a.mass j hj]
  unfold tailMass
  exact le_of_eq (by ring)

theorem checkedMinimax : minimax := by
  intro L N B h
  obtain ⟨D,i,⟨a⟩⟩ := design L
  have pos : 0 < B := lt_of_lt_of_le (by positivity) h
  have size : Fintype.card D ≤ Fintype.card (Fin B) := by
    have n := a.size
    rw [Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  refine ⟨D,i,a.cell,e,a.size,a.good,difficult a e,?_,attainable a e pos N⟩
  intro _ y d
  rcases h : y d with _ | (_|_) <;> norm_num [copyFair,h,bit]

theorem checkedLogarithmic : logarithmic := by
  intro L N h _
  have n : 1 ≤ (N:ℝ) := by exact_mod_cast h
  have npos : (0:ℝ) < N := by linarith
  have b : (-2:ℝ) ≤ -(1/(2*N)) := by
    rw [neg_le_neg_iff,div_le_iff₀ (by positivity : (0:ℝ) < 2*N)]
    linarith
  have mass : (1:ℝ)/2 ≤ (1-1/(2*N:ℝ))^N := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow b N)
    field_simp
    linarith
  simp only [price,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = (1:ℝ)/2 * L / (4 * (2*N)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right mass (by positivity))
      (by positivity)

end
end FrontierRL.Visitation

set_option autoImplicit false

namespace FrontierRL.Arrival
open Visitation
noncomputable section

-- Time zero has B uniform starts. Countdown 0 is absorbing.
abbrev Site (M B : ℕ) := Fin B ⊕ Fin (M+1)
abbrev Sample (M B : ℕ) := Fin (M+2) → Site M B × Bool
abbrev Learner (M N B : ℕ) := (Fin N → Sample M B) → Fin B → ℝ
abbrev Coins (N : ℕ) := Fin N → Bool

variable {M N B : ℕ} {D : Type}

def admissible (l : Learner M N B) : Prop :=
  ∀ records b, 0 ≤ l records b ∧ l records b ≤ 1

def decode (e : D ↪ Fin B) (b : Fin B) : Option D := by
  classical
  exact if h : ∃ d, e d = b then some h.choose else none

def slot (M k : ℕ) : Fin (M+1) := ⟨min k M, Nat.lt_succ_of_le (min_le_right _ _)⟩

def startCount (M : ℕ) (c : D → Cell) (e : D ↪ Fin B) (b : Fin B)
    (a coin : Bool) : Fin (M+1) :=
  match decode e b with
  | none => slot M M
  | some d => slot M (if a then (if coin then (c d).hi else (c d).lo) else (c d).mid)

-- A fair bit drives the first transition. Later transitions are deterministic.
def step (c : D → Cell) (e : D ↪ Fin B) (s : Site M B) (a coin : Bool) : Site M B :=
  match s with
  | .inl b => .inr (startCount M c e b a coin)
  | .inr k => .inr (slot M (k.val-1))

def states (M : ℕ) (c : D → Cell) (e : D ↪ Fin B) (b : Fin B)
    (actions coins : ℕ → Bool) : ℕ → Site M B
  | 0 => .inl b
  | t+1 => step c e (states M c e b actions coins t) (actions t) (coins t)

def action (e : D ↪ Fin B) (x : D → Bool) (b : Fin B) : Bool :=
  match decode e b with
  | none => false
  | some d => x d

def episode (M : ℕ) (c : D → Cell) (e : D ↪ Fin B) (x : D → Bool)
    (b : Fin B) (coin : Bool) : Sample M B :=
  let a := fun t : ℕ => if t = 0 then action e x b else false
  fun t => (states M c e b a (fun _ => coin) t.val, a t.val)

def data (M : ℕ) (c : D → Cell) (e : D ↪ Fin B) (x : D → Bool)
    (i : Draws N B) (w : Coins N) : Fin N → Sample M B :=
  fun t => episode M c e x (i t) (w t)

def goal (M : ℕ) (c : D → Cell) (e : D ↪ Fin B) (b : Fin B) (a coin : Bool)
    (j : ℕ) : ℝ :=
  if states M c e b (fun _ => a) (fun _ => coin) (j+1) = .inr 0 then 1 else 0

-- Later choices are immaterial by countdown. Integrate the learned first-action
-- probability at each start, including any randomness of the learner itself.
def occupancy (M : ℕ) (c : D → Cell) (e : D ↪ Fin B) (p : Fin B → ℝ) (j : ℕ) : ℝ :=
  avg fun b =>
    (1-p b) * avg (fun coin => goal M c e b false coin j) +
    p b * avg (fun coin => goal M c e b true coin j)

def error (c : D → Cell) (e : D ↪ Fin B) (l : Learner M N B)
    (x : D → Bool) (j : ℕ) : ℝ :=
  (avg fun i : Draws N B => avg fun w : Coins N =>
    occupancy M c e (l (data M c e x i w)) j) -
  occupancy M c e (fun b => bit (action e x b)) j

def countdown : Prop :=
  ∀ (M B : ℕ) (D : Type) (c : D → Cell) (e : D ↪ Fin B)
    (b : Fin B) (a w : ℕ → Bool) (j : ℕ),
    states M c e b a w (j+1) = .inr (slot M ((startCount M c e b (a 0) (w 0)).val - j))

def hard (L N : ℕ) (r : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (c : D → Cell) (e : D ↪ Fin (2*N)),
    Fintype.card D + 1 = 2^L ∧ (∀ d, valid (2^L) (c d)) ∧
    ∀ l : Learner (2^L) N (2*N), admissible l →
      ∃ (x : D → Bool) (j : ℕ), j < 2^L ∧ r < |error c e l x j|

def bound : Prop :=
  ∀ (L N : ℕ), 1 ≤ N → 2^L ≤ 2*N →
    ∀ r : ℝ, r < (L:ℝ)/(16*N) → hard L N r

def noUniversalConstant : Prop :=
  ∀ C : ℝ, ∃ L N : ℕ, 1 ≤ N ∧ N = 2^L ∧ hard L N (C/N)

end
end FrontierRL.Arrival
namespace FrontierRL.Arrival
open Visitation Finset
noncomputable section

variable {M N B : ℕ} {D : Type}

theorem checkedCountdown : countdown := by
  intro m n A c e b a w j
  let k := startCount m c e b (a 0) (w 0)
  have below (t : ℕ) : k.val - t ≤ m := by have := k.isLt; omega
  change states m c e b a w (j+1) = .inr (slot m (k.val - j))
  induction j with
  | zero =>
    change Sum.inr k = Sum.inr (slot m (k.val - 0))
    congr 1
    apply Fin.ext
    exact (min_eq_left (below 0)).symm
  | succ j ih =>
    rw [states, ih]
    change Sum.inr (slot m ((slot m (k.val-j)).val-1)) =
      Sum.inr (slot m (k.val-(j+1)))
    simp only [show (slot m (k.val-j)).val = k.val-j from min_eq_left (below j),
      Nat.sub_sub]

private theorem active (e : D ↪ Fin B) (d : D) :
    decode e (e d) = some d := by
  have h : ∃ d', e d' = e d := ⟨d, rfl⟩
  unfold decode
  rw [dif_pos h, e.injective h.choose_spec]

private theorem inactive (e : D ↪ Fin B) (b : Fin B) (h : b ∉ Set.range e) :
    decode e b = none := by
  unfold decode
  exact dif_neg h

private theorem hit (c : D → Cell) (e : D ↪ Fin B) (b : Fin B) (a w : Bool) (j : ℕ) :
    goal M c e b a w j = reached (startCount M c e b a w).val j := by
  unfold goal
  rw [checkedCountdown]
  let k := startCount M c e b a w
  have h : slot M (k.val - j) = 0 ↔ k.val ≤ j := by
    have : k.val - j ≤ M := by have := k.isLt; omega
    rw [Fin.ext_iff]
    change min (k.val-j) M = 0 ↔ k.val ≤ j
    rw [min_eq_left this, Nat.sub_eq_zero_iff_le]
  simp only [Sum.inr.injEq, h, reached, k]

private theorem average_bit (p : Bool → ℝ) : avg p = (p true + p false) / 2 := by
  simp [avg]

private theorem active_visit (c : D → Cell) (e : D ↪ Fin B) (d : D)
    (hc : valid M (c d)) (p : ℝ) (j : ℕ) :
    (1-p) * avg (fun w => goal M c e (e d) false w j) +
    p * avg (fun w => goal M c e (e d) true w j) = visit (c d) p j := by
  obtain ⟨h₁, h₂, h₃⟩ := hc
  have hm : (c d).mid ≤ M := h₂.le.trans h₃
  have hlo : (c d).lo ≤ M := h₁.le.trans hm
  simp only [average_bit, hit, startCount, active, Bool.false_eq_true, if_false, if_true,
    slot, min_eq_left hlo, min_eq_left hm, min_eq_left h₃, visit]
  ring

private theorem unused_visit (c : D → Cell) (e : D ↪ Fin B) (b : Fin B)
    (h : b ∉ Set.range e) (p : ℝ) (j : ℕ) :
    (1-p) * avg (fun w => goal M c e b false w j) +
    p * avg (fun w => goal M c e b true w j) = reached M j := by
  simp only [average_bit, hit, startCount, inactive e b h, slot, min_self]
  ring

private theorem difference [Fintype D] (c : D → Cell) (e : D ↪ Fin B)
    (hc : ∀ d, valid M (c d)) (p q : Fin B → ℝ) (j : ℕ) :
    occupancy M c e p j - occupancy M c e q j =
    (∑ d, visit (c d) (p (e d)) j - ∑ d, visit (c d) (q (e d)) j) / B := by
  unfold occupancy
  rw [avg, avg, Fintype.card_fin, ← sub_div, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro b hb
    dsimp only
    rw [unused_visit c e b hb, unused_visit c e b hb, sub_self]
  · intro d
    dsimp only
    rw [active_visit c e d (hc d), active_visit c e d (hc d)]

private theorem affine {A : Type} [Fintype A] [Nonempty A] (p : A → ℝ) (u v : ℝ) :
    avg (fun i => (1-p i) * u + p i * v) = (1-avg p) * u + avg p * v := by
  have pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [avg, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  field_simp

private theorem interchange {A C : Type} [Fintype A] [Fintype C] (g : A → C → ℝ) :
    avg (fun i => avg (g i)) = avg (fun b => avg fun i => g i b) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  ring

private theorem mixture {A : Type} [Fintype A] [Nonempty A]
    (c : D → Cell) (e : D ↪ Fin B) (p : A → Fin B → ℝ) (j : ℕ) :
    avg (fun i => occupancy M c e (p i) j) =
      occupancy M c e (fun b => avg fun i => p i b) j := by
  unfold occupancy
  rw [interchange]
  apply congrArg avg
  funext b
  exact affine (fun i => p i b) _ _

private def fill (y : D → Option Bool) (d : D) : Bool := (y d).getD false

private theorem observed (e : D ↪ Fin B) (i : Draws N B) (x : D → Bool) (t : Fin N) :
    action e (fill (seen e i x)) (i t) = action e x (i t) := by
  by_cases h : i t ∈ Set.range e
  · obtain ⟨d, hd⟩ := h
    have chosen : ∃ t', i t' = e d := ⟨t, hd.symm⟩
    rw [← hd]
    simp only [action, active, fill, seen, if_pos chosen, Option.getD_some]
  · simp only [action, inactive e (i t) h]

private theorem replay (c : D → Cell) (e : D ↪ Fin B) (i : Draws N B)
    (x : D → Bool) (w : Coins N) :
    data M c e (fill (seen e i x)) i w = data M c e x i w := by
  funext t
  unfold data episode
  rw [observed]

private def convert (c : D → Cell) (e : D ↪ Fin B) (l : Learner M N B) : Rule N B D :=
  fun i y d => avg fun w : Coins N => l (data M c e (fill y) i w) (e d)

private theorem range_convert (c : D → Cell) (e : D ↪ Fin B)
    {l : Learner M N B} (h : admissible l) : bounded (convert c e l) := by
  intro i y d
  have pos : 0 < (Fintype.card (Coins N) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold convert avg
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => (h _ _).1) pos.le
  · rw [div_le_iff₀ pos]
    apply le_trans (sum_le_sum (fun _ _ => (h _ _).2))
    simp

private theorem reduction [Fintype D] (c : D → Cell) (e : D ↪ Fin B)
    (hc : ∀ d, valid M (c d)) (l : Learner M N B) (x : D → Bool)
    (j : ℕ) [NeZero B] :
    error c e l x j = bias c e (convert c e l) x j := by
  unfold error
  simp only [mixture]
  rw [difference c e hc]
  simp only [bias, convert, replay, action, active]

theorem checkedBound : bound := by
  intro L N hn hm r hr
  haveI : NeZero (2*N) := ⟨by omega⟩
  obtain ⟨D, i, c, e, size, hc, low, _⟩ := checkedMinimax L N (2*N) hm
  refine ⟨D, i, c, e, size, hc, ?_⟩
  intro l hl
  obtain ⟨x, j, hj, h⟩ := low _ (range_convert c e hl)
  refine ⟨x, j, hj, ?_⟩
  rw [reduction c e hc]
  exact hr.trans_le ((checkedLogarithmic L N hn hm).trans (h.trans (le_abs_self _)))

theorem checkedNoConstant : noUniversalConstant := by
  intro C
  obtain ⟨L, hL⟩ := exists_nat_gt (16*C)
  have hp : 0 < 2^L := by positivity
  refine ⟨L, 2^L, hp, rfl, checkedBound L (2^L) hp (by omega) _ ?_⟩
  have h : 0 < ((2^L:ℕ) : ℝ) := by exact_mod_cast hp
  rw [← div_div, div_lt_div_iff_of_pos_right h,
    lt_div_iff₀ (by norm_num : (0:ℝ)<16), mul_comm C]
  exact hL

end
end FrontierRL.Arrival

-- Public target comparisons and axiom reports.
example : FrontierRL.Visitation.minimax := FrontierRL.Visitation.checkedMinimax
#print axioms FrontierRL.Visitation.checkedMinimax
example : FrontierRL.Visitation.logarithmic := FrontierRL.Visitation.checkedLogarithmic
#print axioms FrontierRL.Visitation.checkedLogarithmic
example : FrontierRL.Arrival.countdown := FrontierRL.Arrival.checkedCountdown
#print axioms FrontierRL.Arrival.checkedCountdown
example : FrontierRL.Arrival.bound := FrontierRL.Arrival.checkedBound
#print axioms FrontierRL.Arrival.checkedBound
example : FrontierRL.Arrival.noUniversalConstant := FrontierRL.Arrival.checkedNoConstant
#print axioms FrontierRL.Arrival.checkedNoConstant

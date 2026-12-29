import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Denominators from adjacent states in two stochastic chains

The natural parameters are k = m - 3 and p = r - 1 in the text.
Only positive exponents are supplied to delayed terms in the equations.
A common fractional-power grid need not be the coarsest grid. We
test minimality by recovering divisibility from coefficients.
-/

open Finset
namespace GameIndex
noncomputable section

def gap (k j : ℕ) := (k+3)^j - (k+2)^j
def mult (k p : ℕ) := (k+1)*(k+3)^p
def top (k p : ℕ) := mult k p - k*(k+2)^p
def full (k p : ℕ) := mult k p * gap k (p+1)
def start (k p : ℕ) := 2 * (k+3)^p * (k+2)^p
def lowerDelay (k p : ℕ) := top k p * (k+2)^p
def upperDelay (k p : ℕ) := gap k (p+1) * (k+2)^p

lemma adjacent (k : ℕ) : Nat.Coprime (k+2) (k+3) := by
  rw [show k+3=k+2+1 by omega,Nat.coprime_self_add_right]
  simp

lemma step_power (k j : ℕ) : (k+2)^j ≤ (k+3)^j :=
  Nat.pow_le_pow_left (by omega) _

lemma gap_spec (k j : ℕ) : gap k j + (k+2)^j = (k+3)^j :=
  Nat.sub_add_cancel (step_power k j)

lemma top_spec (k p : ℕ) : top k p + k*(k+2)^p = mult k p :=
  Nat.sub_add_cancel (Nat.mul_le_mul (by omega : k ≤ k+1) (step_power k p))

lemma gap_positive (k p : ℕ) : 0 < gap k (p+1) := by
  have h := Nat.mul_le_mul_right (k+2) (step_power k p)
  have e := gap_spec k (p+1)
  rw [pow_succ,pow_succ] at e
  have t : 0 < (k+3)^p := by positivity
  linarith

lemma top_positive (k p : ℕ) : 0 < top k p := by
  have h := Nat.mul_le_mul_left k (step_power k p)
  have e := top_spec k p
  unfold mult at e
  have t : 0 < (k+3)^p := by positivity
  linarith

def central_identity_stmt : Prop :=
  ∀ k p : ℕ, (k+3)*top k p = (k+1)*gap k (p+1) + 2*(k+2)^p

theorem central_identity : central_identity_stmt := by
  intro k p
  have t := top_spec k p
  unfold mult at t
  have g := gap_spec k (p+1)
  rw [pow_succ,pow_succ] at g
  linarith only [congrArg (fun z : ℕ => (k+3)*z) t,
    congrArg (fun z : ℕ => (k+1)*z) g]

def scale_identity_stmt : Prop :=
  ∀ k p : ℕ, full k p + start k p = (k+3)^(p+1) * top k p

theorem scale_identity : scale_identity_stmt := by
  intro k p
  unfold full start mult
  rw [pow_succ]
  calc
    _ = (k+3)^p * ((k+1)*gap k (p+1)+2*(k+2)^p) := by ring
    _ = _ := by rw [← central_identity k p];ring

def consecutive_gap_stmt : Prop :=
  ∀ k p : ℕ, gap k (p+1) = (k+3)*gap k p + (k+2)^p ∧
    gap k (p+1) = (k+2)*gap k p + (k+3)^p

theorem consecutive_gap : consecutive_gap_stmt := by
  intro k p
  have a := gap_spec k p
  have b := gap_spec k (p+1)
  rw [pow_succ,pow_succ] at b
  constructor
  · linarith only [b,congrArg (fun z : ℕ => (k+3)*z) a]
  · linarith only [b,congrArg (fun z : ℕ => (k+2)*z) a]

/-! Coprimality of the two successive delays. -/

lemma gap_coprime (k p : ℕ) :
    Nat.Coprime (gap k (p+1)) (k+2) ∧ Nat.Coprime (gap k (p+1)) (k+3) := by
  have h := ((adjacent k).symm.pow_left (p+1)).pow_right (p+1)
  have t := step_power k (p+1)
  constructor
  · apply (Nat.coprime_pow_right_iff (Nat.succ_pos p) _ _).mp
    exact (Nat.coprime_sub_self_left t).mpr h
  · apply (Nat.coprime_pow_right_iff (Nat.succ_pos p) _ _).mp
    exact (Nat.coprime_self_sub_left t).mpr h.symm

lemma gap_odd (k p : ℕ) : Nat.Coprime (gap k (p+1)) 2 := by
  obtain ⟨h1,h2⟩ := gap_coprime k p
  by_cases h : 2 ∣ k+2
  · exact h1.of_dvd_right h
  · exact h2.of_dvd_right (by omega)

lemma mult_coprime (k p : ℕ) : Nat.Coprime (mult k p) (k+2) := by
  apply Nat.coprime_mul_iff_left.mpr
  constructor
  · rw [show k+2=k+1+1 by omega,Nat.coprime_self_add_right]
    simp
  · exact (adjacent k).symm.pow_left _

def primitive_stmt : Prop :=
  ∀ k p, Nat.Coprime (gap k (p+1)) (top k p) ∧ Nat.Coprime (full k p) (k+2)

theorem primitive : primitive_stmt := by
  intro k p
  have hn := (gap_coprime k p).1
  have h : Nat.Coprime (gap k (p+1)) ((k+3)*top k p) := by
    rw [central_identity k p,Nat.coprime_mul_right_add_right]
    exact Nat.coprime_mul_iff_right.mpr ⟨gap_odd k p,hn.pow_right _⟩
  exact ⟨(Nat.coprime_mul_iff_right.mp h).2,
    Nat.coprime_mul_iff_left.mpr ⟨mult_coprime k p,hn⟩⟩

lemma mult_pos (k p : ℕ) : 0 < mult k p := by unfold mult;positivity
lemma full_pos (k p : ℕ) : 0 < full k p := Nat.mul_pos (mult_pos _ _) (gap_positive _ _)
lemma start_pos (k p : ℕ) : 0 < start k p := by unfold start;positivity
lemma first_pos (k p : ℕ) : 0 < lowerDelay k p :=
  Nat.mul_pos (top_positive k p) (by positivity)
lemma second_pos (k p : ℕ) : 0 < upperDelay k p :=
  Nat.mul_pos (gap_positive k p) (by positivity)

def recover_index_stmt : Prop :=
  ∀ k p t, full k p ∣ t*lowerDelay k p → full k p ∣ t*upperDelay k p → full k p ∣ t

theorem recover_index : recover_index_stmt := by
  intro k p t ha hb
  unfold full lowerDelay at ha
  unfold full upperDelay at hb
  rw [mul_comm (mult k p),← mul_assoc,mul_comm t (gap k (p+1)),mul_assoc] at hb
  have ht := ((mult_coprime k p).pow_right p).dvd_of_dvd_mul_right
    ((Nat.mul_dvd_mul_iff_left (gap_positive k p)).mp hb)
  obtain ⟨u,rfl⟩ := ht
  rw [mul_assoc (mult k p)] at ha
  have hu := (Nat.mul_dvd_mul_iff_left (mult_pos k p)).mp ha
  have hc : Nat.Coprime (gap k (p+1)) (top k p * (k+2)^p) :=
    Nat.coprime_mul_iff_right.mpr ⟨(primitive k p).1, (gap_coprime k p).1.pow_right _⟩
  exact Nat.mul_dvd_mul_left _ (hc.dvd_of_dvd_mul_right hu)

def attach_coprime_stmt : Prop :=
  ∀ k p t, full k p ∣ t → k+2 ∣ t → (k+2)*full k p ∣ t

theorem attach_coprime : attach_coprime_stmt := by
  intro k p t ha hb
  exact (primitive k p).2.symm.mul_dvd_of_dvd_of_dvd hb ha

/-! Power positions along the two sides. These are integer positions
on the full grid, with the shared edge indexed from below by p+1. -/
def low (k p i : ℕ) := top k p * (k+3)^(p+1-i) * gap k i
def high (k p j : ℕ) := (k+1)*(k+3)^(p-j)*gap k j*gap k (p+1)
def link (k p : ℕ) := low k p (p+1)

def lower_walk_stmt : Prop :=
  ∀ k p i, i ≤ p →
    low k p (i+1) = low k p i + top k p*(k+3)^(p-i)*(k+2)^i ∧
    (k+3)*low k p (i+1) = (k+2)*low k p i + (full k p + start k p)

theorem lower_walk : lower_walk_stmt := by
  intro k p i hi
  unfold low
  rw [show p+1-(i+1)=p-i by omega,show p+1-i=p-i+1 by omega,
    pow_succ (k+3) (p-i)]
  constructor
  · rw [(consecutive_gap k i).1]
    ring
  · rw [(consecutive_gap k i).2,scale_identity k p,
      show (k+3)^(p+1) = (k+3)^(p-i)*(k+3)^i*(k+3) by
        rw [← pow_add,Nat.sub_add_cancel hi,pow_succ]]
    ring

def upper_walk_stmt : Prop :=
  ∀ k p j, j < p →
    high k p (j+1) = high k p j + (k+1)*(k+3)^(p-(j+1))*(k+2)^j*gap k (p+1) ∧
    (k+3)*high k p (j+1) = (k+2)*high k p j + full k p

theorem upper_walk : upper_walk_stmt := by
  intro k p j hj
  unfold high full mult
  rw [show p-j=p-(j+1)+1 by omega,pow_succ (k+3) (p-(j+1))]
  constructor
  · rw [(consecutive_gap k j).1]
    ring
  · have ht : (k+3)^p = (k+3)^(p-(j+1))*(k+3)^j*(k+3) := by
      rw [← pow_add,← pow_succ]
      congr 1
      omega
    rw [(consecutive_gap k j).2,ht]
    ring

def shared_edge_stmt : Prop :=
  ∀ k p, link k p = low k p p + lowerDelay k p ∧ link k p = high k p p + upperDelay k p ∧
    (k+1)*link k p = k*high k p p + full k p

theorem shared_edge : shared_edge_stmt := by
  intro k p
  refine ⟨?_,?_,?_⟩
  · simpa only [link,lowerDelay,Nat.sub_self,pow_zero,mul_one] using
      (lower_walk k p p le_rfl).1
  · unfold link low high upperDelay
    simp only [Nat.sub_self,pow_zero,mul_one]
    have h : top k p = (k+1)*gap k p + (k+2)^p := by
      have hs := top_spec k p
      unfold mult at hs
      linarith only [hs,congrArg (fun z : ℕ => (k+1)*z) (gap_spec k p)]
    rw [h]
    ring
  · unfold link low high full
    simp only [Nat.sub_self,pow_zero,mul_one]
    have h : (k+1)*top k p = k*((k+1)*gap k p) + mult k p := by
      have hs := top_spec k p
      unfold mult at *
      linarith only [congrArg (fun z : ℕ => (k+1)*z) hs,
        congrArg (fun z : ℕ => k*(k+1)*z) (gap_spec k p)]
    rw [← mul_assoc,h]
    ring

lemma low_zero (k p : ℕ) : low k p 0 = 0 := by simp [low,gap]
lemma high_zero (k p : ℕ) : high k p 0 = 0 := by simp [high,gap]

lemma low_increases (k p i : ℕ) (hi : i ≤ p) : low k p i < low k p (i+1) := by
  rw [(lower_walk k p i hi).1]
  have := top_positive k p
  exact Nat.lt_add_of_pos_right (by positivity)

lemma high_increases (k p j : ℕ) (hj : j < p) : high k p j < high k p (j+1) := by
  rw [(upper_walk k p j hj).1]
  have := gap_positive k p
  exact Nat.lt_add_of_pos_right (by positivity)

/-! The initial signal occurs before every gap. -/
lemma start_estimate (k p : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    2*(k+3)*(k+2)^p < (k+1)*gap k (p+1) := by
  induction p, hp using Nat.le_induction with
  | base =>
    have h : gap k 3 + (k+2)^3 = (k+3)^3 := gap_spec k 3
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
    subst k
    have he : gap (2+j) 3 = 3*j^2 + 27*j + 61 := by linarith
    change _ < _ * gap (2+j) 3
    rw [he]
    linarith only [Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3)]
  | succ p _ ih =>
    rw [pow_succ (k+2) p,(consecutive_gap k (p+1)).2]
    have h := Nat.mul_lt_mul_of_pos_right ih (by positivity : 0 < k+2)
    linarith only [h,Nat.zero_le ((k+1)*(k+3)^(p+1))]

def initial_position_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p → (k+3)*start k p < full k p ∧
    start k p < low k p 1 ∧ start k p < high k p 1

theorem initial_position : initial_position_stmt := by
  intro k p hk hp
  have hx : (k+3)*start k p < full k p := by
    have h := Nat.mul_lt_mul_of_pos_right (start_estimate k p hk hp)
      (by positivity : 0 < (k+3)^p)
    unfold start full mult
    linarith only [h]
  have h1 := (lower_walk k p 0 (Nat.zero_le p)).2
  have h2 := (upper_walk k p 0 (by omega)).2
  rw [low_zero,mul_zero,zero_add] at h1
  rw [high_zero,mul_zero,zero_add] at h2
  have ht := start_pos k p
  refine ⟨hx,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (k+3))
    rw [h1]
    omega
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (k+3))
    rw [h2,zero_add]
    exact hx

def all_positions_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p →
    (∀ i < p+1, start k p < low k p (i+1)) ∧
    (∀ i < p, start k p < high k p (i+1))

theorem all_positions : all_positions_stmt := by
  intro k p hk hp
  obtain ⟨_,hl,hu⟩ := initial_position k p hk hp
  constructor
  · intro i hi
    induction i with
    | zero => exact hl
    | succ i ih => exact (ih (by omega)).trans (low_increases k p (i+1) (by omega))
  · intro i hi
    induction i with
    | zero => exact hu
    | succ i ih => exact (ih (by omega)).trans (high_increases k p (i+1) (by omega))

lemma gap_twice (k j : ℕ) :
    gap k (j+j) = gap k j * ((k+3)^j+(k+2)^j) := by
  have h := gap_spec k j
  have b := gap_spec k (j+j)
  rw [pow_add,pow_add] at b
  linarith only [b,congrArg (fun z : ℕ => ((k+3)^j+(k+2)^j)*z) h]

def uniform_even_stmt : Prop :=
  ∀ k p, 2 ≤ k → gap k ((p+1)+(p+1)) ≤ 4 * full k p

theorem uniform_even : uniform_even_stmt := by
  intro k p hk
  have h := step_power k (p+1)
  have u : (k+3)^(p+1)+(k+2)^(p+1) ≤ 4 * mult k p := by
    unfold mult
    rw [pow_succ (k+3) p] at h ⊢
    linarith only [h,Nat.mul_le_mul_right ((k+3)^p) hk,Nat.zero_le ((k+3)^p)]
  rw [gap_twice,mul_comm,full,← mul_assoc]
  exact Nat.mul_le_mul_right _ u

def uniform_odd_stmt : Prop :=
  ∀ k p, 2 ≤ k → gap k ((p+1)+(p+1)+1) ≤ 10 * ((k+2)*full k p)

theorem uniform_odd : uniform_odd_stmt := by
  intro k p hk
  have hu := uniform_even k p hk
  let j := (p+1)+(p+1)
  have hl : (k+2)^j ≤ (k+2)*gap k j := by
    let w := p+1+p
    have hw : j = w+1 := by unfold j w;omega
    rw [hw,pow_succ,(consecutive_gap k w).1]
    linarith only [Nat.zero_le ((k+2)*((k+3)*gap k w))]
  change gap k (j+1) ≤ _
  rw [(consecutive_gap k j).1]
  have hv : 4*((k+3)+(k+2)) ≤ 10*(k+2) := by omega
  change gap k j ≤ _ at hu
  linarith only [hl,Nat.mul_le_mul_left ((k+3)+(k+2)) hu,
    Nat.mul_le_mul_right (full k p) hv]

/-! Coefficient calculations. At positive degree the finite Cauchy
product below displays its two endpoints separately. This makes
the first-order contribution independent of all higher terms. -/
structure Series where
  value : ℕ → ℝ

def atDeg (k : ℕ) (x : Series) : ℝ := x.value k
def ct (x : Series) := atDeg 0 x
def constSeries (r : ℝ) : Series := ⟨fun j => if j = 0 then r else 0⟩

instance : Zero Series := ⟨⟨fun _ => 0⟩⟩
instance : One Series := ⟨constSeries 1⟩
instance : Add Series := ⟨fun x y => ⟨fun j => atDeg j x + atDeg j y⟩⟩
instance : Sub Series := ⟨fun x y => ⟨fun j => atDeg j x - atDeg j y⟩⟩

def inside (x y : Series) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, atDeg (i+1) x * atDeg (k-i) y

def convolution (x y : Series) : ℕ → ℝ
  | 0 => ct x * ct y
  | k+1 => atDeg (k+1) x * ct y + ct x * atDeg (k+1) y + inside x y k

instance : Mul Series := ⟨fun x y => ⟨convolution x y⟩⟩

def raised (x : Series) : ℕ → Series
  | 0 => 1
  | i+1 => raised x i * x

instance : Pow Series ℕ := ⟨raised⟩

lemma coeff_ext {x y : Series} (h : ∀ i, atDeg i x = atDeg i y) : x = y := by
  cases x
  cases y
  exact congrArg Series.mk (funext h)

lemma raised_zero (x : Series) : x^0 = 1 := rfl
lemma raised_succ (x : Series) (j : ℕ) : x^(j+1) = x^j*x := rfl
@[simp] lemma ct_one : ct 1 = 1 := rfl
@[simp] lemma ct_zero : ct 0 = 0 := rfl
lemma deg_zero (x : Series) : atDeg 0 x = ct x := rfl
@[simp] lemma ct_add (x y : Series) : ct (x+y) = ct x + ct y := rfl
@[simp] lemma ct_sub (x y : Series) : ct (x-y) = ct x - ct y := rfl
@[simp] lemma ct_mul (x y : Series) : ct (x*y) = ct x * ct y := rfl
@[simp] lemma ct_pow (x : Series) (p : ℕ) : ct (x^p) = ct x ^ p := by
  induction p with
  | zero => rw [raised_zero,ct_one,pow_zero]
  | succ p ih => rw [raised_succ,ct_mul,ih,pow_succ]
@[simp] lemma ct_const (a : ℝ) : ct (constSeries a) = a := rfl
@[simp] lemma deg_add (n : ℕ) (x y : Series) :
    atDeg n (x+y) = atDeg n x + atDeg n y := rfl
@[simp] lemma deg_sub (n : ℕ) (x y : Series) :
    atDeg n (x-y) = atDeg n x - atDeg n y := rfl
@[simp] lemma deg_empty (n : ℕ) : atDeg n 0 = 0 := rfl
lemma deg_prod (n : ℕ) (x y : Series) :
    atDeg (n+1) (x*y) = atDeg (n+1) x * ct y + ct x * atDeg (n+1) y + inside x y n := rfl

def delay (d : ℕ) (x : Series) : Series :=
  ⟨fun j => if d ≤ j then atDeg (j-d) x else 0⟩

lemma delay_coeff (d i : ℕ) (x : Series) :
    atDeg i (delay d x) = if d ≤ i then atDeg (i-d) x else 0 := rfl

lemma delay_at (d i : ℕ) (x : Series) :
    atDeg (i+d) (delay d x) = atDeg i x := by rw [delay_coeff,if_pos (by omega),Nat.add_sub_cancel]

def Jet (n : ℕ) (x y : Series) (u : ℝ) : Prop :=
  (∀ i < n, atDeg i x = atDeg i y) ∧ atDeg n x - atDeg n y = u

lemma delay_here (d : ℕ) (x : Series) : atDeg d (delay d x) = ct x := by
  rw [delay_coeff,if_pos le_rfl,Nat.sub_self,deg_zero]

lemma delay_ct {d : ℕ} (hd : 0 < d) (x : Series) : ct (delay d x) = 0 := by
  rw [← deg_zero,delay_coeff,if_neg (not_le.mpr hd)]

lemma delay_early {d n : ℕ} (hn : n < d) (x : Series) : atDeg n (delay d x) = 0 := by
  rw [delay_coeff,if_neg (not_le.mpr hn)]

variable {n : ℕ} {x y a b : Series} {u v : ℝ}

lemma Jet.refl (n : ℕ) (x : Series) : Jet n x x 0 :=
  ⟨fun _ _ => rfl,sub_self _⟩

lemma Jet.eq_zero (h : Jet n x x u) : u = 0 := h.2.symm.trans (sub_self _)

lemma Jet.earlier (h : Jet n x y u) {i : ℕ} (hi : i < n) : Jet i x y 0 :=
  ⟨fun j hj => h.1 j (hj.trans hi),sub_eq_zero.mpr (h.1 i hi)⟩

lemma Jet.add (h : Jet n x y u) (g : Jet n a b v) : Jet n (x+a) (y+b) (u+v) := by
  constructor
  · intro i hi
    rw [deg_add,deg_add,h.1 i hi,g.1 i hi]
  · rw [deg_add,deg_add,← h.2,← g.2]
    ring

lemma Jet.sub (h : Jet n x y u) (g : Jet n a b v) : Jet n (x-a) (y-b) (u-v) := by
  constructor
  · intro i hi
    rw [deg_sub,deg_sub,h.1 i hi,g.1 i hi]
  · rw [deg_sub,deg_sub,← h.2,← g.2]
    ring

lemma Jet.trans (h : Jet n x y u) (g : Jet n y b v) : Jet n x b (u+v) := by
  constructor
  · exact fun i hi => (h.1 i hi).trans (g.1 i hi)
  · rw [← h.2,← g.2]
    ring

lemma inside_congr {k : ℕ} (hk : k < n) (h : Jet n x y u) (g : Jet n a b v) :
    inside x a k = inside y b k := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [h.1 (i+1) (by omega),g.1 (k-i) (by omega)]

lemma Jet.mul (h : Jet n x y u) (g : Jet n a b v) :
    Jet n (x*a) (y*b) (u*ct a + ct y*v) := by
  constructor
  · intro i hi
    have hx : ct x = ct y := h.1 0 (by omega)
    have ha : ct a = ct b := g.1 0 (by omega)
    cases i with
    | zero => rw [deg_zero,deg_zero,ct_mul,ct_mul,hx,ha]
    | succ k =>
      rw [deg_prod,deg_prod,hx,ha,h.1 (k+1) hi,g.1 (k+1) hi,inside_congr (by omega : k < n) h g]
  · rw [← h.2,← g.2]
    cases n with
    | zero =>
      simp only [deg_zero,ct_mul]
      ring
    | succ k =>
      have hx : ct x = ct y := h.1 0 (Nat.succ_pos _)
      have ha : ct a = ct b := g.1 0 (Nat.succ_pos _)
      rw [deg_prod,deg_prod,inside_congr (Nat.lt_succ_self k) h g,hx,ha]
      ring

lemma Jet.power (h : Jet n x y u) (hx : ct x = 1) (hy : ct y = 1) (p : ℕ) :
    Jet n (x^p) (y^p) ((p:ℝ)*u) := by
  induction p with
  | zero => simp only [raised_zero,Nat.cast_zero,zero_mul];exact Jet.refl _ _
  | succ p ih =>
    rw [raised_succ,raised_succ]
    have ht := ih.mul h
    rw [hx,ct_pow,hy,one_pow,mul_one,one_mul] at ht
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ht

lemma Jet.later (h : Jet n x y u) {d : ℕ} (hd : 0 < d) :
    Jet n (delay d x) (delay d y) 0 := by
  have aux (i : ℕ) (hi : i ≤ n) : atDeg i (delay d x) = atDeg i (delay d y) := by
    rw [delay_coeff,delay_coeff]
    split
    · exact h.1 _ (by omega)
    · rfl
  exact ⟨fun i hi => aux i hi.le,sub_eq_zero.mpr (aux n le_rfl)⟩

lemma jet_here (n : ℕ) (x y : Series) :
    Jet n (delay n x) (delay n y) (ct x-ct y) := by
  constructor
  · intro i hi
    rw [delay_early hi,delay_early hi]
  · rw [delay_here,delay_here]

lemma jet_before {d : ℕ} (h : n < d) (x y : Series) :
    Jet n (delay d x) (delay d y) 0 := by
  constructor
  · intro i hi
    rw [delay_early (hi.trans h),delay_early (hi.trans h)]
  · rw [delay_early h,delay_early h,sub_self]

/-! Formal implicit equations over a possibly infinite set of coordinates.
Only the indices of the two finite chains will interact. -/
section Lifting
variable {I : Type}

abbrev System (I : Type) := (I → Series) → I → Series
abbrev Response (I : Type) := (I → ℝ) → I → ℝ

def Based (x : I → Series) := ∀ i, ct (x i) = 1
def PartialRoot (F : System I) (n : ℕ) (x : I → Series) :=
  Based x ∧ ∀ j ≤ n, ∀ i, atDeg j (F x i) = 0

def Root (F : System I) (x : I → Series) :=
  Based x ∧ ∀ i, F x i = 0

def RowJet (n : ℕ) (x y : I → Series) (v : I → ℝ) :=
  ∀ i, Jet n (x i) (y i) (v i)

def LinearAt (F : System I) (J : Response I) :=
  ∀ k : ℕ, 0 < k → ∀ (f g : I → Series) (v : I → ℝ),
    Based f → Based g → RowJet k f g v → RowJet k (F f) (F g) (J v)

structure LiftData (F : System I) (J : Response I) : Prop where
  startOK : ∀ i, ct (F (fun _ => 1) i) = 0
  firstOrder : LinearAt F J
  zero : J (fun _ => 0) = fun _ => 0
  solve : Function.Surjective J
  cancel : Function.Injective J

def lift_one_stmt : Prop :=
  ∀ I : Type, ∀ (F : System I) (J : Response I), LiftData F J →
    ∀ k : ℕ, ∃ f, PartialRoot F k f

theorem lift_one : lift_one_stmt := by
  intro I F J data k
  induction k with
  | zero =>
    refine ⟨fun _ => 1,fun _ => ct_one,?_⟩
    intro j hj i
    rw [Nat.eq_zero_of_le_zero hj,deg_zero]
    exact data.startOK i
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨v,hv⟩ := data.solve (fun i => -atDeg (k+1) (F f i))
    let g (i : I) := f i + delay (k+1) (constSeries (v i))
    have hg : Based g := by
      intro i
      unfold g
      rw [ct_add,hf.1 i,delay_ct (Nat.succ_pos k),add_zero]
    have hjet : RowJet (k+1) g f v := by
      intro i
      unfold g
      constructor
      · intro j hj
        rw [deg_add,delay_early hj,add_zero]
      · rw [deg_add,delay_here,ct_const,add_sub_cancel_left]
    have hstep := data.firstOrder (k+1) (Nat.succ_pos _) g f v hg hf.1 hjet
    rw [hv] at hstep
    refine ⟨g,hg,?_⟩
    intro j hj i
    rcases hj.eq_or_lt with rfl|hl
    · have h : atDeg (k+1) (F g i) - atDeg (k+1) (F f i) =
          -atDeg (k+1) (F f i) := (hstep i).2
      linarith
    · exact ((hstep i).1 j hl).trans (hf.2 j (Nat.le_of_lt_succ hl) i)

def lift_unique_stmt : Prop :=
  ∀ I : Type, ∀ (F : System I) (J : Response I), LiftData F J →
    ∀ (f g : I → Series) (n : ℕ), PartialRoot F n f → PartialRoot F n g →
      ∀ j ≤ n, ∀ i, atDeg j (f i) = atDeg j (g i)

theorem lift_unique : lift_unique_stmt := by
  intro I F J data f g t hf hg j
  induction j using Nat.strong_induction_on with
  | h k ih =>
    intro hk i
    by_cases he : k = 0
    · rw [he,deg_zero,deg_zero,hf.1 i,hg.1 i]
    let v (a : I) := atDeg k (f a) - atDeg k (g a)
    have hjet : RowJet k f g v :=
      fun a => ⟨fun l hl => ih l hl (hl.le.trans hk) a,rfl⟩
    have hs := data.firstOrder k (Nat.pos_of_ne_zero he) f g v hf.1 hg.1 hjet
    have hv : v = fun _ => 0 := by
      apply data.cancel
      rw [data.zero]
      funext a
      rw [← (hs a).2,hf.2 k hk a,hg.2 k hk a,sub_self]
    exact sub_eq_zero.mp (congrFun hv i)

def formal_lift_stmt : Prop :=
  ∀ I : Type, ∀ (F : System I) (J : Response I), LiftData F J →
    ∃! f, Root F f

theorem formal_lift : formal_lift_stmt := by
  intro I F J data
  choose w hw using lift_one I F J data
  let f (i : I) : Series := Series.mk fun k => atDeg k (w k i)
  have hdeg (k : ℕ) (i : I) : atDeg k (f i) = atDeg k (w k i) := by
    rfl
  have hbased : Based f := by
    intro i
    rw [← deg_zero,hdeg,deg_zero]
    exact (hw 0).1 i
  have hf (k : ℕ) : RowJet k f (w k) (fun _ => 0) := by
    have he (j) (hj : j ≤ k) (i : I) : atDeg j (f i) = atDeg j (w k i) := by
      rw [hdeg]
      have hp : PartialRoot F j (w k) :=
        ⟨(hw k).1,fun t ht => (hw k).2 t (ht.trans hj)⟩
      exact lift_unique I F J data _ _ j (hw j) hp j le_rfl i
    exact fun i => ⟨fun j hj => he j hj.le i,sub_eq_zero.mpr (he k le_rfl i)⟩
  have hroot : Root F f := by
    refine ⟨hbased,?_⟩
    intro i
    apply coeff_ext
    intro j
    change atDeg j (F f i) = atDeg j 0
    rw [deg_empty]
    have h := data.firstOrder (j+1) (Nat.succ_pos j) f (w (j+1)) (fun _ => 0)
      hbased (hw (j+1)).1 (hf (j+1))
    exact ((h i).1 j (Nat.lt_succ_self j)).trans ((hw (j+1)).2 j (by omega) i)
  refine ⟨f,hroot,?_⟩
  intro g hg
  funext i
  apply coeff_ext
  intro k
  have hp (x) (h : Root F x) : PartialRoot F k x := by
    refine ⟨h.1,?_⟩
    intro j _ a
    rw [h.2 a,deg_empty]
  exact lift_unique I F J data g f k (hp g hg) (hp f hroot) k le_rfl i

end Lifting

/-! Two independent switches prevent the disappearance of the powers
that determine the least denominator of a single coordinate. -/

def Fits (q M : ℕ) (x : Series) : Prop :=
  ∀ j, atDeg j x ≠ 0 → q ∣ M*j

def Minimal (q : ℕ) (x : Series) : Prop :=
  0 < q ∧ ∀ M, Fits q M x ↔ q ∣ M

def Changes (k : ℕ) (x y : Series) : Prop :=
  (∀ j < k, atDeg j x = atDeg j y) ∧ atDeg k x ≠ atDeg k y

lemma Jet.changes (h : Jet n x y u) (hu : u ≠ 0) : Changes n x y :=
  ⟨h.1,fun he => hu (h.2.symm.trans (sub_eq_zero.mpr he))⟩

lemma choose_one {a b : ℝ} (h : a ≠ b) : a ≠ 0 ∨ b ≠ 0 := by
  by_cases hb : b = 0
  · exact Or.inl (hb ▸ h)
  · exact Or.inr hb

lemma pick_in_order {d t : ℕ} (f : Bool → Bool → Series) (h : d ≤ t)
    (hf : ∀ b, Changes d (f true b) (f false b))
    (hg : ∀ a, Changes t (f a true) (f a false)) :
    ∃ a b, atDeg d (f a b) ≠ 0 ∧ atDeg t (f a b) ≠ 0 := by
  have he : ∃ a, atDeg d (f a false) ≠ 0 := by
    rcases choose_one (hf false).2 with ht|ht
    · exact ⟨true,ht⟩
    · exact ⟨false,ht⟩
  obtain ⟨a,ha⟩ := he
  rcases h.eq_or_lt with rfl|hlt
  · exact ⟨a,false,ha,ha⟩
  rcases choose_one (hg a).2 with hb|hb
  · exact ⟨a,true,by rw [(hg a).1 d hlt];exact ha,hb⟩
  · exact ⟨a,false,ha,hb⟩

def expose_both_stmt : Prop :=
  ∀ d t (f : Bool → Bool → Series),
    (∀ b, Changes d (f true b) (f false b)) →
    (∀ a, Changes t (f a true) (f a false)) →
    ∃ a b, atDeg d (f a b) ≠ 0 ∧ atDeg t (f a b) ≠ 0

theorem expose_both : expose_both_stmt := by
  intro d t f hf hg
  rcases le_total d t with h|h
  · exact pick_in_order f h hf hg
  · obtain ⟨b,a,h1,h2⟩ := pick_in_order (fun b a => f a b) h hg hf
    exact ⟨a,b,h2,h1⟩

lemma Fits.difference {q M j k : ℕ} (h : Fits q M x)
    (hj : atDeg j x ≠ 0) (hk : atDeg (j+k) x ≠ 0) : q ∣ M*k := by
  have he := h _ hk
  rw [mul_add] at he
  exact (Nat.dvd_add_right (h _ hj)).mp he

def switch_test_stmt : Prop :=
  ∀ k p s (f : Bool → Bool → Series),
    (∀ a b, atDeg s (f a b) ≠ 0) →
    (∀ b, Changes (s+lowerDelay k p) (f true b) (f false b)) →
    (∀ a, Changes (s+upperDelay k p) (f a true) (f a false)) →
    ∃ a b, Minimal (full k p) (f a b)

theorem switch_test : switch_test_stmt := by
  intro k p s f hs hl hu
  obtain ⟨a,b,ha,hb⟩ := expose_both _ _ f hl hu
  refine ⟨a,b,full_pos k p,?_⟩
  intro M
  constructor
  · intro h
    exact recover_index k p M (h.difference (hs a b) ha) (h.difference (hs a b) hb)
  · exact fun h j _ => dvd_mul_of_dvd_left h j

lemma Changes.delay {d t : ℕ} (h : Changes t x y) :
    Changes (d+t) (delay d x) (delay d y) := by
  constructor
  · intro i hi
    rw [delay_coeff,delay_coeff]
    split
    · exact h.1 _ (by omega)
    · rfl
  · rw [Nat.add_comm d t,delay_at,delay_at]
    exact h.2

lemma Changes.add_quiet {d : ℕ} (h : Changes d x y) (g : Jet d a b 0) :
    Changes d (x+a) (y+b) := by
  constructor
  · intro i hi
    rw [deg_add,deg_add,h.1 i hi,g.1 i hi]
  · rw [deg_add,deg_add,sub_eq_zero.mp g.2]
    exact fun he => h.2 (add_right_cancel he)

/-! The linear response system. The two sequences include an initial
coordinate and the two versions of the shared gap at depth p+1.
Indices beyond p+1 extend the recursions without feeding back. -/
inductive Slot where
  | hub
  | lo (j : ℕ)
  | hi (j : ℕ)
  deriving DecidableEq

open Slot
abbrev VectorR := Slot → ℝ
abbrev Block := Slot → Series
def above (k p j : ℕ) := if j = p then k+1 else k+3
def below (k : ℕ) := k+3

def slope (b : ℕ) : ℝ := (b:ℝ)-1

def jac (k p : ℕ) (v : VectorR) : VectorR
  | hub => v (lo (p+1)) - v (hi (p+1))
  | lo 0 => v (lo 0)
  | hi 0 => v (hi 0)
  | lo (j+1) => (below k : ℝ)*v (lo (j+1)) -
      (v hub + slope (below k)*v (lo j))
  | hi (j+1) => (above k p j : ℝ)*v (hi (j+1)) -
      slope (above k p j)*v (hi j)

lemma below_pos (k : ℕ) : 0 < (below k : ℝ) := by unfold below;positivity
lemma above_pos (k p j : ℕ) : 0 < (above k p j : ℝ) := by
  unfold above
  split <;> positivity

def fromLow (k : ℕ) (b : VectorR) (w : ℝ) : ℕ → ℝ
  | 0 => b (lo 0)
  | j+1 => (b (lo (j+1)) + (w + slope (below k)*fromLow k b w j)) / (below k:ℝ)

def fromHigh (k p : ℕ) (b : VectorR) : ℕ → ℝ
  | 0 => b (hi 0)
  | j+1 => (b (hi (j+1)) + slope (above k p j)*fromHigh k p b j) / (above k p j:ℝ)

def gain (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (1 + slope (below k)*gain k j) / (below k:ℝ)

lemma slope_nonneg (k : ℕ) : 0 ≤ slope (below k) := by
  unfold slope below
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma gain_nonneg (k j : ℕ) : 0 ≤ gain k j := by
  induction j with
  | zero => exact le_refl _
  | succ j ih =>
    rw [gain]
    exact div_nonneg (add_nonneg zero_le_one (mul_nonneg (slope_nonneg k) ih)) (below_pos k).le

lemma gain_pos (k j : ℕ) : 0 < gain k (j+1) := by
  rw [gain]
  have h := mul_nonneg (slope_nonneg k) (gain_nonneg k j)
  exact div_pos (by linarith) (below_pos _)

def propagate_signal_stmt : Prop :=
  ∀ (k j : ℕ) (b : VectorR) (w : ℝ),
    fromLow k b w j = fromLow k b 0 j + gain k j * w

theorem propagate_signal : propagate_signal_stmt := by
  intro k j b w
  induction j with
  | zero => simp [fromLow,gain]
  | succ j ih =>
    rw [fromLow,fromLow,gain,ih]
    ring

def readout (k p : ℕ) (b : VectorR) :=
  (b hub + fromHigh k p b (p+1) - fromLow k b 0 (p+1)) / gain k (p+1)

def response (k p : ℕ) (b : VectorR) : VectorR
  | hub => readout k p b
  | lo j => fromLow k b (readout k p b) j
  | hi j => fromHigh k p b j

def inverse_response_stmt : Prop :=
  ∀ k p (b : VectorR), jac k p (response k p b) = b

theorem inverse_response : inverse_response_stmt := by
  intro k p b
  funext i
  cases i with
  | hub =>
    change fromLow k b (readout k p b) (p+1) - fromHigh k p b (p+1) = b hub
    rw [propagate_signal k (p+1)]
    unfold readout
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (gain_pos k p).ne']
    ring
  | lo j =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [jac,response,response,response,fromLow]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (below_pos k).ne']
      ring
  | hi j =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [jac,response,response,fromHigh]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (above_pos k p j).ne']
      ring

lemma solve_low {k p : ℕ} {v b : VectorR} (h : jac k p v = b) (j : ℕ) :
    v (lo j) = fromLow k b (v hub) j := by
  induction j with
  | zero => exact congrFun h (lo 0)
  | succ j ih =>
    have hc := congrFun h (lo (j+1))
    rw [jac] at hc
    rw [fromLow,← ih,eq_div_iff (below_pos k).ne']
    linarith only [hc]

lemma solve_high {k p : ℕ} {v b : VectorR} (h : jac k p v = b) (j : ℕ) :
    v (hi j) = fromHigh k p b j := by
  induction j with
  | zero => exact congrFun h (hi 0)
  | succ j ih =>
    have hc := congrFun h (hi (j+1))
    rw [jac] at hc
    rw [fromHigh,← ih,eq_div_iff (above_pos k p j).ne']
    linarith only [hc]

def unique_response_stmt : Prop :=
  ∀ k p (v b : VectorR), jac k p v = b → v = response k p b

theorem unique_response : unique_response_stmt := by
  intro k p v b h
  have hb := congrFun h hub
  rw [jac,solve_low h,solve_high h,propagate_signal k (p+1)] at hb
  have hr : v hub = readout k p b := by
    rw [readout,eq_div_iff (gain_pos k p).ne']
    linarith only [hb]
  funext i
  cases i with
  | hub => exact hr
  | lo j => rw [solve_low h,hr];rfl
  | hi j => exact solve_high h j

lemma jac_zero (k p : ℕ) : jac k p (fun _ => 0) = fun _ => 0 := by
  funext i
  cases i with
  | hub => simp [jac]
  | lo j => cases j <;> simp [jac]
  | hi j => cases j <;> simp [jac]

lemma jac_injective (k p : ℕ) : Function.Injective (jac k p) := by
  intro x y h
  exact (unique_response k p x _ h).trans (unique_response k p y _ rfl).symm

lemma jac_surjective (k p : ℕ) : Function.Surjective (jac k p) :=
  fun b => ⟨_,inverse_response k p b⟩

def focal (p : ℕ) (side : Bool) :=
  if side then hi (p+1) else lo (p+1)

def impulse (p : ℕ) (side : Bool) (a : ℝ) : VectorR :=
  fun i => if i = focal p side then a else 0

lemma impulse_lower (p : ℕ) (side : Bool) (a : ℝ) {j : ℕ} (h : j ≤ p) :
    impulse p side a (lo j) = 0 := by
  have ht : j ≠ p+1 := by omega
  cases side <;> simp [impulse,focal,ht]

lemma impulse_upper (p : ℕ) (side : Bool) (a : ℝ) {j : ℕ} (h : j ≤ p) :
    impulse p side a (hi j) = 0 := by
  have ht : j ≠ p+1 := by omega
  cases side <;> simp [impulse,focal,ht]

lemma quiet_prefix {k p : ℕ} {side : Bool} {a : ℝ} {v : VectorR}
    (h : jac k p v = impulse p side a) (hv : v hub = 0) :
    ∀ j ≤ p, v (lo j) = 0 ∧ v (hi j) = 0 := by
  intro j hj
  induction j with
  | zero =>
    exact ⟨(congrFun h (lo 0)).trans (impulse_lower p side a hj),
      (congrFun h (hi 0)).trans (impulse_upper p side a hj)⟩
  | succ j ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    have hs := (congrFun h (lo (j+1))).trans (impulse_lower p side a hj)
    have ht := (congrFun h (hi (j+1))).trans (impulse_upper p side a hj)
    rw [jac,hv,hl,mul_zero,add_zero,sub_zero] at hs
    rw [jac,hu,mul_zero,sub_zero] at ht
    exact ⟨(mul_eq_zero.mp hs).resolve_left (below_pos k).ne',
      (mul_eq_zero.mp ht).resolve_left (above_pos k p j).ne'⟩

def visible_response_stmt : Prop :=
  ∀ k p side (a : ℝ) (v : VectorR), a ≠ 0 →
    jac k p v = impulse p side a → v hub ≠ 0

theorem visible_response : visible_response_stmt := by
  intro k p side a v ha h he
  obtain ⟨hl,hu⟩ := quiet_prefix h he p le_rfl
  have hs := congrFun h (lo (p+1))
  have ht := congrFun h (hi (p+1))
  have hc := congrFun h hub
  rw [jac,he,hl,mul_zero,add_zero,sub_zero] at hs
  rw [jac,hu,mul_zero,sub_zero] at ht
  rw [jac] at hc
  have hn : v (lo (p+1)) = v (hi (p+1)) := by
    apply sub_eq_zero.mp
    exact hc.trans (by cases side <;> simp [impulse,focal])
  apply ha
  cases side with
  | false =>
    rw [show impulse p false a (hi (p+1)) = 0 by simp [impulse,focal]] at ht
    rw [show impulse p false a (lo (p+1)) = a by simp [impulse,focal]] at hs
    have he' := (mul_eq_zero.mp ht).resolve_left (above_pos k p p).ne'
    exact hs.symm.trans (by rw [hn,he',mul_zero])
  | true =>
    rw [show impulse p true a (lo (p+1)) = 0 by simp [impulse,focal]] at hs
    rw [show impulse p true a (hi (p+1)) = a by simp [impulse,focal]] at ht
    have he' := (mul_eq_zero.mp hs).resolve_left (below_pos k).ne'
    exact ht.symm.trans (by rw [← hn,he',mul_zero])

/-! Series operations used by the two gap equations. -/
def seriesSum (t : ℕ) (f : ℕ → Series) : Series :=
  ⟨fun j => ∑ i ∈ range t, atDeg j (f i)⟩

lemma ct_seriesSum (t : ℕ) (f : ℕ → Series) :
    ct (seriesSum t f) = ∑ i ∈ range t, ct (f i) := rfl

lemma quiet_sum {t : ℕ} {f g : ℕ → Series} (h : ∀ i < t, Jet n (f i) (g i) 0) :
    Jet n (seriesSum t f) (seriesSum t g) 0 := by
  constructor
  · intro j hj
    exact Finset.sum_congr rfl fun i hi => (h i (mem_range.mp hi)).1 j hj
  · apply sub_eq_zero.mpr
    exact Finset.sum_congr rfl fun i hi => sub_eq_zero.mp (h i (mem_range.mp hi)).2

lemma quiet_ct {t : ℕ} {f : ℕ → Series} (h : ∀ i < t, ct (f i) = 0) :
    ct (seriesSum t f) = 0 := by
  rw [ct_seriesSum]
  exact Finset.sum_eq_zero fun i hi => h i (mem_range.mp hi)

lemma Jet.add_quiet (h : Jet n x y u) (g : Jet n a b 0) :
    Jet n (x+a) (y+b) u := by simpa only [add_zero] using h.add g

lemma Jet.sub_quiet (h : Jet n x y u) (g : Jet n a b 0) :
    Jet n (x-a) (y-b) u := by simpa only [sub_zero] using h.sub g

lemma Jet.mul_at_one (h : Jet n x y u) (g : Jet n a b v) (hy : ct y = 1) (ha : ct a = 1) :
    Jet n (x*a) (y*b) (u+v) := by simpa only [hy,ha,mul_one,one_mul] using h.mul g

def pickCoeff (p : ℕ) (s : Bool) (j : ℕ) : ℝ :=
  if s then
    ∑ l ∈ range (j+1), ((Nat.choose (p-1-j) l : ℕ) : ℝ) * ((j+1-l:ℕ):ℝ)
  else (j:ℝ)+1

lemma coeff_base (p : ℕ) (s : Bool) : pickCoeff p s 0 = 1 := by
  cases s <;> simp [pickCoeff]

lemma coeff_slope {p : ℕ} (hp : 2 ≤ p) (s : Bool) :
    pickCoeff p s 1 = 2 + if s then (p:ℝ)-2 else 0 := by
  cases s
  · norm_num [pickCoeff]
  · have h : p-1-1=p-2 := by omega
    simp only [pickCoeff,if_true,show 1+1=(2:ℕ) by rfl,Finset.sum_range_succ,
      Finset.sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right,h]
    norm_num [Nat.cast_sub hp]

def mono (p j : ℕ) (s : Bool) (x y : Series) :=
  constSeries (pickCoeff p s j) * x^j * y^(p-1-j)

def remainderTerms (p d : ℕ) (s : Bool) (x y : Series) :=
  seriesSum (p-2) fun i => delay ((i+2)*d) (mono p (i+2) s x y)

def den (p d : ℕ) (s : Bool) (x y : Series) :=
  y^(p-1) + delay d (mono p 1 s x y) + remainderTerms p d s x y

def residual (p d : ℕ) (s : Bool) (x y z : Series) :=
  x^p - z*den p d s x y

lemma rest_ct (p d : ℕ) (s : Bool) (x y : Series) (hd : 0 < d) :
    ct (remainderTerms p d s x y) = 0 :=
  quiet_ct fun _ _ => delay_ct (by positivity) _

lemma den_ct (p d : ℕ) (s : Bool) (x y : Series) (hd : 0 < d) (hy : ct y = 1) :
    ct (den p d s x y) = 1 := by
  unfold den
  rw [ct_add,ct_add,ct_pow,hy,one_pow,delay_ct hd,rest_ct _ _ _ _ _ hd,add_zero,add_zero]

lemma residual_ct (p d : ℕ) (s : Bool) (x y z : Series) (hd : 0 < d)
    (hx : ct x = 1) (hy : ct y = 1) (hz : ct z = 1) :
    ct (residual p d s x y z) = 0 := by
  unfold residual
  rw [ct_sub,ct_pow,hx,one_pow,ct_mul,hz,den_ct _ _ _ _ _ hd hy,one_mul,sub_self]

lemma mono_jet {d : ℕ} (hd : 0 < d) (p j : ℕ) (s : Bool)
    (hx : Jet n x y u) (ha : Jet n a b v)
    (hx0 : ct x = 1) (hy0 : ct y = 1) (ha0 : ct a = 1) (hb0 : ct b = 1) :
    Jet n (delay d (mono p j s x a)) (delay d (mono p j s y b)) 0 := by
  have h := (Jet.refl n (constSeries (pickCoeff p s j))).mul (hx.power hx0 hy0 j)
  exact (h.mul (ha.power ha0 hb0 (p-1-j))).later hd

lemma den_jet (p d : ℕ) (s : Bool) (hp : 1 ≤ p) (hd : 0 < d)
    (hx : Jet n x y u) (ha : Jet n a b v)
    (hx0 : ct x = 1) (hy0 : ct y = 1) (ha0 : ct a = 1) (hb0 : ct b = 1) :
    Jet n (den p d s x a) (den p d s y b) (slope p*v) := by
  have h := ha.power ha0 hb0 (p-1)
  rw [Nat.cast_sub hp,Nat.cast_one] at h
  unfold den
  refine (h.add_quiet (mono_jet hd p 1 s hx ha hx0 hy0 ha0 hb0)).add_quiet ?_
  refine quiet_sum ?_
  intro i _
  exact mono_jet (by positivity) p (i+2) s hx ha hx0 hy0 ha0 hb0

def linear_row_stmt : Prop :=
  ∀ (n p d : ℕ) (s : Bool) (x y a b z w : Series) (u v t : ℝ),
    1 ≤ p → 0 < d → Jet n x y u → Jet n a b v → Jet n z w t →
    ct x = 1 → ct y = 1 → ct a = 1 → ct b = 1 → ct w = 1 →
    Jet n (residual p d s x a z) (residual p d s y b w)
      ((p:ℝ)*u-(t+slope p*v))

theorem linear_row : linear_row_stmt := by
  intro n p d s x y a b z w u v t hp hd hx ha hz hx0 hy0 ha0 hb0 hw0
  have h := den_jet p d s hp hd hx ha hx0 hy0 ha0 hb0
  exact (hx.power hx0 hy0 p).sub (hz.mul_at_one h hw0 (den_ct p d s x a hd ha0))

def switch_row_stmt : Prop :=
  ∀ (p d : ℕ) (x y z : Series), 2 ≤ p → 0 < d → ct x = 1 → ct y = 1 → ct z = 1 →
    Jet d (residual p d true x y z) (residual p d false x y z) (-((p:ℝ)-2))

theorem switch_row : switch_row_stmt := by
  intro p d x y z hp hd hx hy hz
  have h1 := jet_here d (mono p 1 true x y) (mono p 1 false x y)
  have he (s : Bool) : ct (mono p 1 s x y) = pickCoeff p s 1 := by
    unfold mono
    rw [ct_mul,ct_mul,ct_const,ct_pow,ct_pow,hx,hy,one_pow,one_pow,mul_one,mul_one]
  rw [he,he,coeff_slope hp true,coeff_slope hp false] at h1
  have h2 : Jet d (remainderTerms p d true x y) (remainderTerms p d false x y) 0 := by
    refine quiet_sum ?_
    intro i _
    apply jet_before
    have h := Nat.mul_le_mul_right d (by omega : 2 ≤ i+2)
    omega
  have h3 := ((Jet.refl d (y^(p-1))).add h1).add_quiet h2
  have h4 := (Jet.refl d (x^p)).sub ((Jet.refl d z).mul h3)
  simp [hz] at h4
  rw [neg_sub]
  exact h4

/-! The length of each delay comes from the corresponding edge.
For the upper chain we accumulate the earlier lower gaps and the
upper gaps closer to the shared edge. -/

def loWait (k p j : ℕ) :=
  if j = p then lowerDelay k p else if j < p then low k p (j+1)-low k p j else 1

def hiWait (k p j : ℕ) :=
  if j = p then upperDelay k p else if j < p then high k p (j+1)-high k p j else 1

lemma loWait_pos (k p j : ℕ) : 0 < loWait k p j := by
  unfold loWait
  split
  · exact first_pos k p
  split
  · exact Nat.sub_pos_of_lt (low_increases k p j (by omega))
  · decide

lemma hiWait_pos (k p j : ℕ) : 0 < hiWait k p j := by
  unfold hiWait
  split
  · exact second_pos k p
  split
  · exact Nat.sub_pos_of_lt (high_increases k p j (by omega))
  · decide

def lowIn (k p j : ℕ) (f : Block) :=
  f hub + seriesSum (min j (p+1)) (fun i =>
    delay (low k p (i+1)-start k p) (f (lo (i+1))))

def highIn (k p j : ℕ) (f : Block) :=
  (1 - delay (start k p) (lowIn k p (p+1) f)) -
    seriesSum (p-j) (fun i => delay (high k p (j+i+1)) (f (hi (j+i+1))))

lemma lowIn_ct {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (j : ℕ) {f : Block} (hf : Based f) :
    ct (lowIn k p j f) = 1 := by
  unfold lowIn
  rw [ct_add,hf hub]
  apply add_eq_left.mpr
  refine quiet_ct ?_
  intro i hi
  exact delay_ct (Nat.sub_pos_of_lt ((all_positions k p hk hp).1 i (by omega))) _

lemma highIn_ct {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (j : ℕ) (f : Block) :
    ct (highIn k p j f) = 1 := by
  unfold highIn
  rw [ct_sub,ct_sub,ct_one,delay_ct (start_pos k p),sub_zero]
  apply sub_eq_self.mpr
  refine quiet_ct ?_
  intro i hi
  exact delay_ct ((start_pos k p).trans
    ((all_positions k p hk hp).2 (j+i) (by omega))) _

lemma lowIn_jet {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (j : ℕ)
    {f g : Block} {v : VectorR} (h : RowJet n f g v) :
    Jet n (lowIn k p j f) (lowIn k p j g) (v hub) := by
  unfold lowIn
  refine (h hub).add_quiet (quiet_sum ?_)
  intro i hi
  exact (h (lo (i+1))).later (Nat.sub_pos_of_lt ((all_positions k p hk hp).1 i (by omega)))

lemma highIn_jet {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (j : ℕ)
    {f g : Block} {v : VectorR} (h : RowJet n f g v) :
    Jet n (highIn k p j f) (highIn k p j g) 0 := by
  unfold highIn
  have ht := (lowIn_jet hk hp (p+1) h).later (start_pos k p)
  refine ((Jet.refl n 1).sub_quiet ht).sub_quiet (quiet_sum ?_)
  intro i hi
  exact (h (Slot.hi (j+i+1))).later ((start_pos k p).trans
    ((all_positions k p hk hp).2 (j+i) (by omega)))

def enable (p j : ℕ) (t : Bool) : Bool := if j = p then t else false

def equations (k p : ℕ) (s t : Bool) (f : Block) : Slot → Series
  | hub => f (lo (p+1)) - f (hi (p+1))
  | lo 0 => f (lo 0) - 1
  | hi 0 => f (hi 0) - 1
  | lo (j+1) => residual (below k) (loWait k p j) (enable p j s)
      (f (lo (j+1))) (f (lo j)) (lowIn k p j f)
  | hi (j+1) => residual (above k p j) (hiWait k p j) (enable p j t)
      (f (hi (j+1))) (f (hi j)) (highIn k p j f)

lemma eq_ct {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (s t : Bool) {f : Block} (h : Based f)
    (i : Slot) : ct (equations k p s t f i) = 0 := by
  cases i with
  | hub => rw [equations,ct_sub,h,h,sub_self]
  | lo j =>
    cases j with
    | zero => rw [equations,ct_sub,h,ct_one,sub_self]
    | succ j =>
      exact residual_ct _ _ _ _ _ _ (loWait_pos k p j) (h _) (h _) (lowIn_ct hk hp j h)
  | hi j =>
    cases j with
    | zero => rw [equations,ct_sub,h,ct_one,sub_self]
    | succ j =>
      exact residual_ct _ _ _ _ _ _ (hiWait_pos k p j) (h _) (h _) (highIn_ct hk hp j f)

def jacobian_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p → ∀ s t, LinearAt (equations k p s t) (jac k p)

theorem jacobian : jacobian_stmt := by
  intro k p hk hp s t n _ f g v hf hg h i
  cases i with
  | hub => exact (h (lo (p+1))).sub (h (hi (p+1)))
  | lo j =>
    cases j with
    | zero => exact (h (lo 0)).sub_quiet (Jet.refl n 1)
    | succ j =>
      exact linear_row n (below k) (loWait k p j) (enable p j s) _ _ _ _ _ _ _ _ _
        (by unfold below;omega) (loWait_pos k p j) (h (lo (j+1))) (h (lo j))
        (lowIn_jet hk hp j h) (hf _) (hg _) (hf _) (hg _) (lowIn_ct hk hp j hg)
  | hi j =>
    cases j with
    | zero => exact (h (hi 0)).sub_quiet (Jet.refl n 1)
    | succ j =>
      have hrow := linear_row n (above k p j) (hiWait k p j) (enable p j t)
        _ _ _ _ _ _ _ _ _ (by unfold above;split <;> omega) (hiWait_pos k p j)
        (h (hi (j+1))) (h (hi j)) (highIn_jet hk hp j h)
        (hf _) (hg _) (hf _) (hg _) (highIn_ct hk hp j g)
      rw [zero_add] at hrow
      exact hrow

lemma data_ok {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (s t : Bool) :
    LiftData (equations k p s t) (jac k p) :=
  ⟨eq_ct hk hp s t (fun _ => ct_one),jacobian k p hk hp s t,
    jac_zero k p,jac_surjective k p,jac_injective k p⟩

def positive_branch_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p → ∀ s t, ∃! f, Root (equations k p s t) f

theorem positive_branch : positive_branch_stmt := by
  intro k p hk hp s t
  exact formal_lift Slot _ _ (data_ok hk hp s t)

/-! Turning a local change at a single row into a first change at the
unknown common scale. We keep the two systems separate. -/

def Perturb (F G : System Slot) (d : ℕ) (w : VectorR) : Prop :=
  ∀ z, Based z → RowJet d (F z) (G z) w

lemma lift_across {F G : System Slot} {J : Response Slot}
    {f g : Block} {d : ℕ} {w : VectorR}
    (data : LiftData F J) (hf : Root F f) (hg : Root G g)
    (h : Perturb F G d w) (i : ℕ) (hi : i < d) (s : Slot) :
    atDeg i (f s) = atDeg i (g s) := by
  have pf : PartialRoot F i f := by
    refine ⟨hf.1,?_⟩
    intro j _ a
    rw [hf.2 a,deg_empty]
  have pg : PartialRoot F i g := by
    refine ⟨hg.1,?_⟩
    intro j hj a
    rw [(h g hg.1 a).1 j (hj.trans_lt hi),hg.2 a,deg_empty]
  exact lift_unique Slot _ _ data f g i pf pg i le_rfl s

def solve_jump_stmt : Prop :=
  ∀ (F G : System Slot) (f g : Block) (k p d : ℕ) (side : Bool) (a : ℝ),
    LiftData F (jac k p) → Root F f → Root G g → 0 < d → a ≠ 0 →
    Perturb F G d (impulse p side (-a)) →
      (∀ j < d, ∀ s, atDeg j (f s) = atDeg j (g s)) ∧ Changes d (f hub) (g hub)

theorem solve_jump : solve_jump_stmt := by
  intro F G f g k p d side a data hf hg hd ha h
  have he := lift_across data hf hg h
  let v : VectorR := fun s => atDeg d (f s) - atDeg d (g s)
  have hv : RowJet d f g v := fun i => ⟨fun j hj => he j hj i,rfl⟩
  have hr := data.firstOrder d hd f g v hf.1 hg.1 hv
  have hm : jac k p v = impulse p side a := by
    funext i
    have hu := ((hr i).trans (h g hg.1 i)).2
    rw [hf.2 i,hg.2 i,sub_self] at hu
    by_cases hy : i = focal p side
    · rw [impulse,if_pos hy] at hu ⊢
      linarith only [hu]
    · rw [impulse,if_neg hy] at hu ⊢
      linarith only [hu]
  exact ⟨he,(hv hub).changes (visible_response k p side a v ha hm)⟩

lemma impulse_lo_aux (p : ℕ) (a : ℝ) {j : ℕ} (hj : j ≠ p) :
    impulse p false a (lo (j+1)) = 0 := by
  simp [impulse,focal,hj]

lemma impulse_hi_aux (p : ℕ) (a : ℝ) {j : ℕ} (hj : j ≠ p) :
    impulse p true a (hi (j+1)) = 0 := by
  simp [impulse,focal,hj]

def flip_lower_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p → ∀ t,
    Perturb (equations k p true t) (equations k p false t)
      (lowerDelay k p) (impulse p false (-((below k:ℝ)-2)))

theorem flip_lower : flip_lower_stmt := by
  intro k p hk hp t f hf i
  cases i with
  | hub => exact Jet.refl _ _
  | hi j => cases j <;> exact Jet.refl _ _
  | lo j =>
    cases j with
    | zero => exact Jet.refl _ _
    | succ j =>
      by_cases he : j = p
      · subst j
        simp [equations,enable,loWait,impulse,focal]
        rw [← neg_sub]
        exact switch_row (below k) _ _ _ _ (by unfold below;omega)
          (first_pos k p) (hf _) (hf _) (lowIn_ct hk hp p hf)
      · rw [equations,equations,enable,enable,if_neg he,if_neg he,impulse_lo_aux p _ he]
        exact Jet.refl _ _

def flip_upper_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p → ∀ s,
    Perturb (equations k p s true) (equations k p s false)
      (upperDelay k p) (impulse p true (-((above k p p:ℝ)-2)))

theorem flip_upper : flip_upper_stmt := by
  intro k p hk hp s f hf i
  cases i with
  | hub => exact Jet.refl _ _
  | lo j => cases j <;> exact Jet.refl _ _
  | hi j =>
    cases j with
    | zero => exact Jet.refl _ _
    | succ j =>
      by_cases he : j = p
      · subst j
        simp [equations,enable,hiWait,impulse,focal]
        rw [← neg_sub]
        exact switch_row (above k p p) _ _ _ _ (by simp [above];omega)
          (second_pos k p) (hf _) (hf _) (highIn_ct hk hp p f)
      · rw [equations,equations,enable,enable,if_neg he,if_neg he,impulse_hi_aux p _ he]
        exact Jet.refl _ _

def signal (k p : ℕ) (f : Block) :=
  delay (full k p + start k p) (f hub)

def selected_branch_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p →
    ∃ s t f, Root (equations k p s t) f ∧ Minimal (full k p) (signal k p f)

theorem selected_branch : selected_branch_stmt := by
  intro k p hk hp
  choose f hf using fun s t => (positive_branch k p hk hp s t).exists
  let w := full k p + start k p
  have base (s t) : atDeg w (signal k p (f s t)) ≠ 0 := by
    rw [signal,delay_here,(hf s t).1 hub]
    exact one_ne_zero
  have bottom (t) : Changes (w+lowerDelay k p)
      (signal k p (f true t)) (signal k p (f false t)) := by
    have h : (below k:ℝ)-2 ≠ 0 := by
      have h1 : (2:ℝ) < (below k:ℝ) := by exact_mod_cast (by unfold below;omega : 2 < below k)
      exact sub_ne_zero.mpr h1.ne'
    have ht := solve_jump _ _ _ _ _ _ _ _ _ (data_ok hk hp true t)
      (hf true t) (hf false t) (first_pos k p) h (flip_lower k p hk hp t)
    exact ht.2.delay
  have upper (s) : Changes (w+upperDelay k p)
      (signal k p (f s true)) (signal k p (f s false)) := by
    have h : (above k p p:ℝ)-2 ≠ 0 := by
      have h1 : (2:ℝ) < (above k p p:ℝ) := by
        exact_mod_cast (by unfold above;split <;> omega : 2 < above k p p)
      exact sub_ne_zero.mpr h1.ne'
    have ht := solve_jump _ _ _ _ _ _ _ _ _ (data_ok hk hp s true)
      (hf s true) (hf s false) (second_pos k p) h (flip_upper k p hk hp s)
    exact ht.2.delay
  obtain ⟨s,t,h⟩ := switch_test k p w (fun s t => signal k p (f s t)) base bottom upper
  exact ⟨s,t,f s t,hf s t,h⟩

def even_witness_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p →
    ∃ s t f, Root (equations k p s t) f ∧
      ∀ M, 0 < M → Fits (full k p) M (signal k p f) →
        gap k ((p+1)+(p+1)) ≤ 4*M

theorem even_witness : even_witness_stmt := by
  intro k p hk hp
  obtain ⟨s,t,f,hf,hm⟩ := selected_branch k p hk hp
  refine ⟨s,t,f,hf,?_⟩
  intro M hM he
  have h := Nat.le_of_dvd hM ((hm.2 M).mp he)
  exact (uniform_even k p hk).trans (Nat.mul_le_mul_left _ h)

/-! The far end of the second chain includes all the interior gaps.
They enter strictly later than the first change in the common term. -/

def tip (k p : ℕ) (f : Block) : Series :=
  delay (start k p) (lowIn k p (p+1) f) +
    seriesSum p fun i => delay (high k p (i+1)) (f (hi (i+1)))

lemma tip_identity (k p : ℕ) (f : Block) :
    highIn k p 0 f = 1-tip k p f := by
  apply coeff_ext
  intro i
  simp only [highIn,tip,Nat.sub_zero,Nat.zero_add,deg_sub,deg_add]
  ring

lemma tip_zero {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (f : Block) :
    ct (tip k p f) = 0 := by
  have h := highIn_ct hk hp 0 f
  rw [tip_identity,ct_sub,ct_one] at h
  exact sub_eq_self.mp h

lemma tip_start {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) {f : Block} (hf : Based f) :
    atDeg (start k p) (tip k p f) = 1 := by
  unfold tip
  rw [deg_add,delay_here,lowIn_ct hk hp _ hf]
  apply add_eq_left.mpr
  exact Finset.sum_eq_zero fun i hi =>
    delay_early ((all_positions k p hk hp).2 i (mem_range.mp hi)) _

lemma delayed_late {i j d : ℕ} (h : Jet d x y u) (hij : i < j) :
    Jet (i+d) (delay j x) (delay j y) 0 := by
  have he (l : ℕ) (hl : l ≤ i+d) : atDeg l (delay j x) = atDeg l (delay j y) := by
    rw [delay_coeff,delay_coeff]
    split
    · exact h.1 _ (by omega)
    · rfl
  exact ⟨fun l hl => he l hl.le,sub_eq_zero.mpr (he _ le_rfl)⟩

def tip_change_stmt : Prop :=
  ∀ k p d, 2 ≤ k → 2 ≤ p → ∀ f g : Block,
    (∀ i < d, ∀ s, atDeg i (f s) = atDeg i (g s)) ∧ Changes d (f hub) (g hub) →
    Changes (start k p + d) (tip k p f) (tip k p g)

theorem tip_change : tip_change_stmt := by
  intro k p d hk hp f g h
  let v : VectorR := fun s => atDeg d (f s) - atDeg d (g s)
  have hv : RowJet d f g v := fun s => ⟨fun i hi => h.1 i hi s,rfl⟩
  have hc := (lowIn_jet hk hp (p+1) hv).changes (sub_ne_zero.mpr h.2.2)
  unfold tip
  refine hc.delay.add_quiet (quiet_sum ?_)
  intro i hi
  exact delayed_late (hv _) ((all_positions k p hk hp).2 i hi)

def tip_pair_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p → ∀ f : Bool → Bool → Block,
    (∀ s t, Root (equations k p s t) (f s t)) →
    (∀ t, Changes (start k p + lowerDelay k p)
      (tip k p (f true t)) (tip k p (f false t))) ∧
    (∀ s, Changes (start k p + upperDelay k p)
      (tip k p (f s true)) (tip k p (f s false)))

theorem tip_pair : tip_pair_stmt := by
  intro k p hk hp f hf
  constructor
  · intro t
    have h : (below k:ℝ)-2 ≠ 0 := by
      have h1 : (2:ℝ) < (below k:ℝ) := by exact_mod_cast (by unfold below;omega : 2 < below k)
      exact sub_ne_zero.mpr h1.ne'
    exact tip_change k p _ hk hp _ _ (solve_jump _ _ _ _ _ _ _ _ _ (data_ok hk hp true t)
      (hf true t) (hf false t) (first_pos k p) h (flip_lower k p hk hp t))
  · intro s
    have h : (above k p p:ℝ)-2 ≠ 0 := by
      have h1 : (2:ℝ) < (above k p p:ℝ) := by
        exact_mod_cast (by unfold above;split <;> omega : 2 < above k p p)
      exact sub_ne_zero.mpr h1.ne'
    exact tip_change k p _ hk hp _ _ (solve_jump _ _ _ _ _ _ _ _ _ (data_ok hk hp s true)
      (hf s true) (hf s false) (second_pos k p) h (flip_upper k p hk hp s))

/-! The extra state uses the first upper diagonal, with reward one.
The independent scalar system is solved on the finer grid. -/

def enlarged (d : ℕ) (x z : Series) := x + delay d z

def extra (m d : ℕ) (x : Series) : System Unit := fun f i =>
  residual m d false (f i) 1 (1 - enlarged d x (f i))

def dilate (m : ℕ) : Response Unit := fun v i => (m:ℝ)*v i

lemma unit_ct {d : ℕ} (hd : 0 < d) (hx : ct x = 0) (z : Series) :
    ct (1 - enlarged d x z) = 1 := by
  rw [enlarged,ct_sub,ct_one,ct_add,hx,delay_ct hd,add_zero,sub_zero]

def scalar_data_stmt : Prop :=
  ∀ m d, 2 ≤ m → 0 < d → ∀ x, ct x = 0 → LiftData (extra m d x) (dilate m)

theorem scalar_data : scalar_data_stmt := by
  intro m d hm hd x hx
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  constructor
  · intro i
    exact residual_ct m d false _ _ _ hd ct_one ct_one (unit_ct hd hx 1)
  · intro j _ f g v hf hg h i
    have ha := (Jet.refl j x).add_quiet ((h i).later hd)
    have hb := (Jet.refl j 1).sub_quiet ha
    have hc := linear_row j m d false _ _ 1 1 _ _ _ _ _ (by omega) hd (h i)
      (Jet.refl j 1) hb (hf i) (hg i) ct_one ct_one (unit_ct hd hx (g i))
    rw [mul_zero,add_zero,sub_zero] at hc
    exact hc
  · funext i
    exact mul_zero _
  · intro v
    refine ⟨fun i => v i / (m:ℝ),?_⟩
    funext i
    change (m:ℝ)*(v i / (m:ℝ)) = v i
    field_simp
  · intro v w h
    funext i
    exact mul_left_cancel₀ hm0 (congrFun h i)

def extra_branch_stmt : Prop :=
  ∀ m d, 2 ≤ m → 0 < d → ∀ x, ct x = 0 → ∃! f, Root (extra m d x) f

theorem extra_branch : extra_branch_stmt := by
  intro m d hm hd x hx
  exact formal_lift Unit _ _ (scalar_data m d hm hd x hx)

def extra_change_stmt : Prop :=
  ∀ m d, 2 ≤ m → 0 < d → ∀ x y j, ct x = 0 → Changes j x y →
    ∀ f g, Root (extra m d x) f → Root (extra m d y) g →
    Changes j (enlarged d x (f ())) (enlarged d y (g ()))

theorem extra_change : extra_change_stmt := by
  intro m d hm hd x y j hx h f g hf hg
  have he (t : ℕ) (ht : t < j) : atDeg t (f ()) = atDeg t (g ()) := by
    have pf : PartialRoot (extra m d x) t f := by
      refine ⟨hf.1,?_⟩
      intro l _ i
      rw [hf.2 i,deg_empty]
    have pg : PartialRoot (extra m d x) t g := by
      refine ⟨hg.1,?_⟩
      intro l hl i
      have hxj : Jet j x y (atDeg j x - atDeg j y) := ⟨h.1,rfl⟩
      have ha := (Jet.refl j 1).sub (hxj.add_quiet (Jet.refl j (delay d (g i))))
      have hb := (Jet.refl j ((g i)^m)).sub (ha.mul (Jet.refl j (den m d false (g i) 1)))
      refine (hb.1 l (hl.trans_lt ht)).trans ?_
      change atDeg l (extra m d y g i) = 0
      rw [hg.2 i,deg_empty]
    exact lift_unique Unit _ _ (scalar_data m d hm hd x hx) f g t pf pg _ le_rfl ()
  have hfg : Jet j (f ()) (g ()) (atDeg j (f ()) - atDeg j (g ())) := ⟨he,rfl⟩
  exact h.add_quiet (hfg.later hd)

/-! Changing the coefficient grid. Sampling the finer grid back on the
old one is enough to witness the two changes, even after appending. -/

def stretch (m : ℕ) (x : Series) : Series :=
  ⟨fun i => if m ∣ i then atDeg (i/m) x else 0⟩

def sample (m : ℕ) (x : Series) : Series :=
  ⟨fun i => atDeg (m*i) x⟩

lemma on_grid {m : ℕ} (hm : 0 < m) (i : ℕ) (x : Series) :
    atDeg (m*i) (stretch m x) = atDeg i x := by
  change (if m ∣ m*i then atDeg (m*i/m) x else 0) = _
  rw [if_pos (dvd_mul_right m i),Nat.mul_div_cancel_left _ hm]

lemma off_grid {m i : ℕ} (h : ¬m ∣ i) (x : Series) :
    atDeg i (stretch m x) = 0 := by
  change (if m ∣ i then atDeg (i/m) x else 0) = _
  rw [if_neg h]

lemma grid_ct {m : ℕ} (hm : 0 < m) (x : Series) :
    ct (stretch m x) = ct x := by
  have h := on_grid hm 0 x
  rw [mul_zero] at h
  exact h

lemma Changes.stretch {m : ℕ} (h : Changes n x y) (hm : 0 < m) :
    Changes (m*n) (GameIndex.stretch m x) (GameIndex.stretch m y) := by
  constructor
  · intro j hj
    by_cases hd : m ∣ j
    · obtain ⟨i,rfl⟩ := hd
      rw [on_grid hm,on_grid hm,h.1 i (lt_of_mul_lt_mul_left hj (Nat.zero_le m))]
    · rw [off_grid hd,off_grid hd]
  · rw [on_grid hm,on_grid hm]
    exact h.2

lemma Changes.sample {m : ℕ} (h : Changes (m*n) x y) (hm : 0 < m) :
    Changes n (GameIndex.sample m x) (GameIndex.sample m y) :=
  ⟨fun i hi => h.1 (m*i) (Nat.mul_lt_mul_of_pos_left hi hm),h.2⟩

def finer (k p : ℕ) (f : Block) := stretch (k+2) (tip k p f)
def endPoint (k p : ℕ) (f : Block) (z : Unit → Series) :=
  enlarged (full k p) (finer k p f) (z ())

lemma finer_ct {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (f : Block) :
    ct (finer k p f) = 0 := by
  rw [finer,grid_ct (by omega : 0 < k+2),tip_zero hk hp]

def threshold_preserved_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p → ∀ f : Block, Based f → ∀ z,
    atDeg (start k p) (sample (k+2) (endPoint k p f z)) = 1

theorem threshold_preserved : threshold_preserved_stmt := by
  intro k p hk hp f hf z
  have h := (initial_position k p hk hp).1
  have he : (k+2)*start k p < full k p :=
    (Nat.mul_le_mul_right _ (by omega : k+2 ≤ k+3)).trans_lt h
  change atDeg ((k+2)*start k p) (endPoint k p f z) = 1
  rw [endPoint,enlarged,deg_add,finer,on_grid (by omega : 0 < k+2),
    tip_start hk hp hf,delay_early he,add_zero]

def new_coefficient_stmt : Prop :=
  ∀ k p f z, Based z → atDeg (full k p) (endPoint k p f z) = 1

theorem new_coefficient : new_coefficient_stmt := by
  intro k p f z hz
  have he : ¬ k+2 ∣ full k p := by
    intro ht
    have hc : Nat.Coprime (k+2) (k+2) := (primitive k p).2.of_dvd_left ht
    unfold Nat.Coprime at hc
    rw [Nat.gcd_self] at hc
    omega
  rw [endPoint,enlarged,deg_add,finer,off_grid he,delay_here,hz (),zero_add]

/-! A legitimate common denominator sees both the inherited changes
and the coefficient contributed by the one extra state. -/

lemma Fits.on_sample {m d M : ℕ} (hm : 0 < m) (h : Fits (m*d) M x) :
    Fits d M (sample m x) := by
  intro i hi
  have hd := h (m*i) hi
  rw [mul_left_comm M m i] at hd
  exact (Nat.mul_dvd_mul_iff_left hm).mp hd

lemma Fits.remove_offset {q M : ℕ} (h : Fits q M (delay q (x-1))) : Fits q M x := by
  intro i hi
  by_cases h0 : i = 0
  · rw [h0,mul_zero]
    exact dvd_zero _
  have he : atDeg (i+q) (delay q (x-1)) ≠ 0 := by
    have ht : atDeg i 1 = 0 := if_neg h0
    rw [delay_at,deg_sub,ht,sub_zero]
    exact hi
  have hd := h _ he
  rw [mul_add] at hd
  exact (Nat.dvd_add_left (dvd_mul_left q M)).mp hd

def appendedValue (k p : ℕ) (f : Block) (z : Unit → Series) : Series :=
  delay ((k+2)*full k p) (endPoint k p f z - 1)

def implication_stmt : Prop :=
  ∀ k p f z, Based z → Minimal (full k p) (sample (k+2) (endPoint k p f z)) →
    Minimal ((k+2)*full k p) (appendedValue k p f z)

theorem implication : implication_stmt := by
  intro k p f z hz hm
  have hk : 0 < k+2 := by omega
  refine ⟨Nat.mul_pos hk (full_pos k p),?_⟩
  intro M
  constructor
  · intro h
    have hd := Fits.remove_offset h
    have he := (hm.2 M).mp (hd.on_sample hk)
    have hh := hd (full k p) (by rw [new_coefficient k p f z hz];exact one_ne_zero)
    rw [mul_comm (k+2),mul_comm M] at hh
    exact attach_coprime k p M he ((Nat.mul_dvd_mul_iff_left (full_pos k p)).mp hh)
  · exact fun h j _ => dvd_mul_of_dvd_left h j

lemma retain_change {k p j : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p)
    {f g : Block} {z w : Unit → Series}
    (h : Changes j (tip k p f) (tip k p g))
    (hz : Root (extra (k+2) (full k p) (finer k p f)) z)
    (hw : Root (extra (k+2) (full k p) (finer k p g)) w) :
    Changes j (sample (k+2) (endPoint k p f z)) (sample (k+2) (endPoint k p g w)) := by
  have hm : 0 < k+2 := by omega
  have hi := extra_change (k+2) (full k p) (by omega) (full_pos k p)
      _ _ _ (finer_ct hk hp f) (h.stretch hm) z w hz hw
  exact hi.sample hm

def odd_branch_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p →
    ∃ s t f z, Root (equations k p s t) f ∧
      Root (extra (k+2) (full k p) (finer k p f)) z ∧
      Minimal ((k+2)*full k p) (appendedValue k p f z)

theorem odd_branch : odd_branch_stmt := by
  intro k p hk hp
  choose f hf using fun s t => (positive_branch k p hk hp s t).exists
  choose z hz using fun s t => (extra_branch (k+2) (full k p) (by omega)
    (full_pos k p) _ (finer_ct hk hp (f s t))).exists
  obtain ⟨hb,ht⟩ := tip_pair k p hk hp f hf
  let u := fun s t => sample (k+2) (endPoint k p (f s t) (z s t))
  have h0 (s t) : atDeg (start k p) (u s t) ≠ 0 :=
    (threshold_preserved k p hk hp _ (hf s t).1 (z s t)).trans_ne one_ne_zero
  obtain ⟨s,t,hs⟩ := switch_test k p (start k p) u h0
    (fun t => retain_change hk hp (hb t) (hz true t) (hz false t))
    (fun s => retain_change hk hp (ht s) (hz s true) (hz s false))
  exact ⟨s,t,f s t,z s t,hf s t,hz s t,implication k p _ _ (hz s t).1 hs⟩

def odd_witness_stmt : Prop :=
  ∀ k p, 2 ≤ k → 2 ≤ p →
    ∃ s t f z, Root (equations k p s t) f ∧
      Root (extra (k+2) (full k p) (finer k p f)) z ∧
      ∀ M, 0 < M → Fits ((k+2)*full k p) M (appendedValue k p f z) →
        gap k ((p+1)+(p+1)+1) ≤ 10*M

theorem odd_witness : odd_witness_stmt := by
  intro k p hk hp
  obtain ⟨s,t,f,z,hf,hz,hm⟩ := odd_branch k p hk hp
  refine ⟨s,t,f,z,hf,hz,?_⟩
  intro M hM he
  exact (uniform_odd k p hk).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hM ((hm.2 M).mp he)))

/-! Equalizers for the actual stage matrices, including a possible
second upper diagonal. Distances count positions from the end, starting
at one. In a path of length h, l is the number of double steps. -/
section Matrices

def choices (s : Bool) (h a : ℕ) : ℝ :=
  if s then ∑ l ∈ range a, (Nat.choose h l : ℝ) else if a = 0 then 0 else 1

def totalChoices (s : Bool) (h a : ℕ) : ℝ :=
  if s then ∑ l ∈ range a, (Nat.choose h l : ℝ)*((a-l:ℕ):ℝ) else a

def walks (s : Bool) (h i : ℕ) := choices s h (i-h)

lemma choices_zero (s : Bool) (h : ℕ) : choices s h 0 = 0 := by
  cases s <;> simp [choices]

lemma walk_nonneg (s : Bool) (h i : ℕ) : 0 ≤ walks s h i := by
  unfold walks choices
  split
  · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  · split <;> norm_num

lemma walk_empty (s : Bool) (h i : ℕ) (ht : i ≤ h) : walks s h i = 0 := by
  rw [walks,Nat.sub_eq_zero_of_le ht,choices_zero]

lemma walk_start (s : Bool) (i : ℕ) : walks s 0 (i+1) = 1 := by
  cases s
  · simp [walks,choices]
  · simp only [walks,choices,Nat.sub_zero,if_true,Finset.sum_range_succ']
    simp

lemma choices_step (s : Bool) (h a : ℕ) :
    choices s (h+1) (a+1) = choices s h (a+1) + if s then choices s h a else 0 := by
  cases s
  · simp [choices]
  · simp only [choices,if_true,Finset.sum_range_succ',Nat.choose_zero_right,
      Nat.choose_succ_succ',Nat.cast_add,Finset.sum_add_distrib]
    ring

def path_step_stmt : Prop :=
  ∀ s h i, walks s (h+1) i =
    walks s h (i-1) + if s then walks s h (i-2) else 0

theorem path_step : path_step_stmt := by
  intro s h i
  by_cases he : i ≤ h+1
  · rw [walk_empty s _ _ he,walk_empty s h (i-1) (by omega),
      walk_empty s h (i-2) (by omega)]
    simp
  · unfold walks
    rw [show i-(h+1) = (i-2-h)+1 by omega,
      show i-1-h = (i-2-h)+1 by omega,choices_step]

lemma count_step (s : Bool) (h a : ℕ) :
    totalChoices s h (a+1) = totalChoices s h a + choices s h (a+1) := by
  cases s
  · simp [totalChoices,choices]
  · simp only [totalChoices,choices,if_true,Finset.sum_range_succ]
    have h1 : ∀ l ∈ range a, ((a+1-l:ℕ):ℝ) = ((a-l:ℕ):ℝ)+1 := by
      intro l hl
      have he := mem_range.mp hl
      rw [show a+1-l = a-l+1 by omega,Nat.cast_add,Nat.cast_one]
    have h2 : ∑ l ∈ range a, (Nat.choose h l : ℝ)*((a+1-l:ℕ):ℝ) =
        ∑ l ∈ range a, (Nat.choose h l : ℝ)*(((a-l:ℕ):ℝ)+1) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [h1 l hl]
    rw [h2,show a+1-a = 1 by omega,Nat.cast_one]
    simp only [mul_add,mul_one,Finset.sum_add_distrib]
    ring

lemma over_positions (s : Bool) (h p : ℕ) :
    ∑ i ∈ range p, walks s h (i+1) = totalChoices s h (p-h) := by
  induction p with
  | zero => cases s <;> simp [totalChoices]
  | succ p ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases h0 : p < h
    · rw [walk_empty _ _ _ (by omega),add_zero,Nat.sub_eq_zero_of_le h0.le,
        Nat.sub_eq_zero_of_le (by omega : p+1 ≤ h)]
    · unfold walks
      rw [show p+1-h = p-h+1 by omega,count_step]

def count_formula_stmt : Prop :=
  ∀ s h p, h < p → ∑ i ∈ range p, walks s h (i+1) = pickCoeff p s (p-1-h)

theorem count_formula : count_formula_stmt := by
  intro s h p hp
  rw [over_positions]
  cases s
  · simp only [totalChoices,pickCoeff,Bool.false_eq_true,if_false]
    rw [show p-h=p-1-h+1 by omega,Nat.cast_add,Nat.cast_one]
  · simp only [totalChoices,pickCoeff,if_true]
    rw [show p-1-(p-1-h)=h by omega,show p-1-h+1=p-h by omega]

def mass (s : Bool) (p : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  ∑ h ∈ range p, walks s h i * z^h

def scale (s : Bool) (p : ℕ) (z : ℝ) :=
  ∑ i ∈ range p, mass s p z (i+1)

lemma mass_zero (s : Bool) (p : ℕ) (z : ℝ) : mass s p z 0 = 0 := by
  unfold mass
  refine Finset.sum_eq_zero ?_
  intro h _
  rw [walk_empty s h 0 (Nat.zero_le h),zero_mul]

lemma mass_pos (s : Bool) {p : ℕ} {z : ℝ} (hp : 0 < p) (hz : 0 < z) (i : ℕ) :
    0 < mass s p z (i+1) := by
  apply Finset.sum_pos'
  · intro h _
    exact mul_nonneg (walk_nonneg s h _) (pow_nonneg hz.le h)
  · exact ⟨0,mem_range.mpr hp,by rw [walk_start,pow_zero,one_mul];exact one_pos⟩

lemma scale_pos (s : Bool) {p : ℕ} {z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    0 < scale s p z :=
  Finset.sum_pos (fun i _ => mass_pos s hp hz i) ⟨0,mem_range.mpr hp⟩

def mass_identity_stmt : Prop :=
  ∀ (s : Bool) p (z : ℝ) i, 0 < i → i ≤ p →
    mass s p z i = 1+z*(mass s p z (i-1) + if s then mass s p z (i-2) else 0)

theorem mass_identity : mass_identity_stmt := by
  intro s p z i hi hp
  have hc : walks s 0 i = 1 := by cases i with
    | zero => omega
    | succ t => exact walk_start s t
  have he : mass s p z i = ∑ h ∈ range (p+1), walks s h i*z^h := by
    rw [Finset.sum_range_succ,walk_empty s p i hp,zero_mul,add_zero,mass]
  rw [he,Finset.sum_range_succ',hc,pow_zero,one_mul,add_comm]
  congr 1
  cases s
  · rw [if_neg (by decide : ¬false=true),add_zero,mass,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [path_step false h i,if_neg (by decide : ¬false=true),add_zero,pow_succ]
    ring
  · rw [if_pos rfl,mass,mass,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [path_step true h i,if_pos rfl,pow_succ]
    ring

def scalarDen (s : Bool) (p : ℕ) (a b : ℝ) :=
  ∑ j ∈ range p, pickCoeff p s j * a^j * b^(p-1-j)

def denominator_formula_stmt : Prop :=
  ∀ (s : Bool) p (a b : ℝ), 0 < a →
    scalarDen s p a b = scale s p (b/a)*a^(p-1)

theorem denominator_formula : denominator_formula_stmt := by
  intro s p a b ha
  unfold scalarDen scale mass
  rw [Finset.sum_comm,Finset.sum_mul,← Finset.sum_range_reflect
    (fun j => pickCoeff p s j * a^j * b^(p-1-j)) p]
  refine Finset.sum_congr rfl ?_
  intro h hh
  have ht := mem_range.mp hh
  have he : a^(p-1) = a^(p-1-h)*a^h := by
    rw [← pow_add,show p-1-h+h=p-1 by omega]
  rw [show p-1-(p-1-h)=h by omega,← Finset.sum_mul,count_formula _ _ _ ht,he,div_pow]
  field_simp

end Matrices

/-! Mixed actions on the finite range from 0 to p-1. A right
equalizer uses the masses in reverse order. Reflection about the
anti-diagonal gives the left equalizer. -/

def mixed (p : ℕ) (q : ℕ → ℝ) :=
  (∀ i < p, 0 < q i) ∧ ∑ i ∈ range p, q i = 1

def normalized (s : Bool) (p : ℕ) (z : ℝ) (i : ℕ) :=
  mass s p z (p-i) / scale s p z

def reverseMix (p : ℕ) (q : ℕ → ℝ) := fun i => q (p-1-i)

lemma prob_reversed {p : ℕ} {q : ℕ → ℝ} (h : mixed p q) : mixed p (reverseMix p q) := by
  constructor
  · intro i hi
    exact h.1 _ (by omega : p-1-i < p)
  · exact (Finset.sum_range_reflect q p).trans h.2

def prob_masses_stmt : Prop :=
  ∀ s p z, 0 < p → 0 < z → mixed p (normalized s p z)

theorem prob_masses : prob_masses_stmt := by
  intro s p z hp hz
  have h := scale_pos s hp hz
  constructor
  · intro i hi
    unfold normalized
    rw [show p-i = p-1-i+1 by omega]
    exact div_pos (mass_pos s hp hz _) h
  · have hu : ∑ i ∈ range p, mass s p z (p-i) = scale s p z := by
      refine Eq.trans ?_ (Finset.sum_range_reflect (fun j => mass s p z (j+1)) p)
      refine Finset.sum_congr rfl ?_
      intro i hi
      have ht := mem_range.mp hi
      rw [show p-i = p-1-i+1 by omega]
    unfold normalized
    rw [← Finset.sum_div,hu,div_self h.ne']

lemma normalized_away (s : Bool) (p : ℕ) (z : ℝ) (i : ℕ) (hi : p ≤ i) :
    normalized s p z i = 0 := by
  rw [normalized,Nat.sub_eq_zero_of_le hi,mass_zero,zero_div]

def node (c : ℝ) (i j : ℕ) := if i = j then c else 0

def stage (s : Bool) (a b : ℝ) (i j : ℕ) :=
  node a i j - node b (i+1) j - node (if s then b else 0) (i+2) j

lemma node_sum (s : Bool) (p : ℕ) (z c : ℝ) (i : ℕ) :
    ∑ j ∈ range p, node c i j * normalized s p z j = c * normalized s p z i := by
  simp only [node,ite_mul,zero_mul,Finset.sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    rw [normalized_away _ _ _ i (by omega),mul_zero]

lemma reflect_entry {p i j : ℕ} (hi : i < p) (hj : j < p) (s : Bool) (a b : ℝ) :
    stage s a b (p-1-j) (p-1-i) = stage s a b i j := by
  have he : p-1-j=p-1-i ↔ i=j := by omega
  have h1 : p-1-j+1=p-1-i ↔ i+1=j := by omega
  have h2 : p-1-j+2=p-1-i ↔ i+2=j := by omega
  simp only [stage,node,he,h1,h2]

def left_by_reflection_stmt : Prop :=
  ∀ p (s : Bool) (a b v : ℝ) (q : ℕ → ℝ),
    (∀ i < p, ∑ j ∈ range p, stage s a b i j * q j = v) →
    ∀ j < p, ∑ i ∈ range p, reverseMix p q i * stage s a b i j = v

theorem left_by_reflection : left_by_reflection_stmt := by
  intro p s a b v q h j hj
  have ht : p-1-j < p := by omega
  refine Eq.trans ?_ (h _ ht)
  refine Eq.trans ?_ (Finset.sum_range_reflect (fun i => stage s a b (p-1-j) i * q i) p)
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [reverseMix,reflect_entry (mem_range.mp hi) hj,mul_comm]

def constant_row_stmt : Prop :=
  ∀ (s : Bool) p (a b : ℝ), 0 < p → 0 < a → 0 < b →
    ∀ i < p, ∑ j ∈ range p, stage s a b i j * normalized s p (b/a) j =
      a^p / scalarDen s p a b

theorem constant_row : constant_row_stmt := by
  intro s p a b hp ha hb i hi
  have hn := scale_pos s hp (div_pos hb ha)
  have he := mass_identity s p (b/a) (p-i) (by omega) (by omega)
  have hl : ∑ j ∈ range p, stage s a b i j * normalized s p (b/a) j =
      a / scale s p (b/a) := by
    simp only [stage,sub_mul,Finset.sum_sub_distrib,node_sum]
    unfold normalized
    rw [show p-(i+1)=p-i-1 by omega,show p-(i+2)=p-i-2 by omega,he]
    cases s <;> simp only [if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring
  rw [hl,denominator_formula _ _ _ _ ha]
  have hk : a^p = a^(p-1)*a := by
    rw [← pow_succ,show p-1+1=p by omega]
  rw [hk]
  field_simp

def matrix_certificate_stmt : Prop :=
  ∀ s p a b, 0 < p → 0 < a → 0 < b → 0 < scalarDen s p a b ∧
    ∃ u v, mixed p u ∧ mixed p v ∧
      ∀ c : ℝ, (∀ i < p, ∑ j ∈ range p, c*stage s a b i j*v j = c*(a^p/scalarDen s p a b)) ∧
      (∀ j < p, ∑ i ∈ range p, u i*(c*stage s a b i j) = c*(a^p/scalarDen s p a b))

theorem matrix_certificate : matrix_certificate_stmt := by
  intro s p a b hp ha hb
  let v := normalized s p (b/a)
  have hv := prob_masses s p (b/a) hp (div_pos hb ha)
  refine ⟨?_,reverseMix p v,v,prob_reversed hv,hv,?_⟩
  · rw [denominator_formula _ _ _ _ ha]
    exact mul_pos (scale_pos s hp (div_pos hb ha)) (pow_pos ha _)
  intro c
  have h := constant_row s p a b hp ha hb
  constructor
  · intro i hi
    rw [← h i hi,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  · intro j hj
    rw [← left_by_reflection _ _ _ _ _ _ h j hj,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end

end GameIndex

-- Public statement comparisons and dependency reports.
example : GameIndex.central_identity_stmt := GameIndex.central_identity
#print axioms GameIndex.central_identity
example : GameIndex.scale_identity_stmt := GameIndex.scale_identity
#print axioms GameIndex.scale_identity
example : GameIndex.consecutive_gap_stmt := GameIndex.consecutive_gap
#print axioms GameIndex.consecutive_gap
example : GameIndex.primitive_stmt := GameIndex.primitive
#print axioms GameIndex.primitive
example : GameIndex.recover_index_stmt := GameIndex.recover_index
#print axioms GameIndex.recover_index
example : GameIndex.attach_coprime_stmt := GameIndex.attach_coprime
#print axioms GameIndex.attach_coprime
example : GameIndex.lower_walk_stmt := GameIndex.lower_walk
#print axioms GameIndex.lower_walk
example : GameIndex.upper_walk_stmt := GameIndex.upper_walk
#print axioms GameIndex.upper_walk
example : GameIndex.shared_edge_stmt := GameIndex.shared_edge
#print axioms GameIndex.shared_edge
example : GameIndex.initial_position_stmt := GameIndex.initial_position
#print axioms GameIndex.initial_position
example : GameIndex.all_positions_stmt := GameIndex.all_positions
#print axioms GameIndex.all_positions
example : GameIndex.uniform_even_stmt := GameIndex.uniform_even
#print axioms GameIndex.uniform_even
example : GameIndex.uniform_odd_stmt := GameIndex.uniform_odd
#print axioms GameIndex.uniform_odd
example : GameIndex.lift_one_stmt := GameIndex.lift_one
#print axioms GameIndex.lift_one
example : GameIndex.lift_unique_stmt := GameIndex.lift_unique
#print axioms GameIndex.lift_unique
example : GameIndex.formal_lift_stmt := GameIndex.formal_lift
#print axioms GameIndex.formal_lift
example : GameIndex.expose_both_stmt := GameIndex.expose_both
#print axioms GameIndex.expose_both
example : GameIndex.switch_test_stmt := GameIndex.switch_test
#print axioms GameIndex.switch_test
example : GameIndex.propagate_signal_stmt := GameIndex.propagate_signal
#print axioms GameIndex.propagate_signal
example : GameIndex.inverse_response_stmt := GameIndex.inverse_response
#print axioms GameIndex.inverse_response
example : GameIndex.unique_response_stmt := GameIndex.unique_response
#print axioms GameIndex.unique_response
example : GameIndex.visible_response_stmt := GameIndex.visible_response
#print axioms GameIndex.visible_response
example : GameIndex.linear_row_stmt := GameIndex.linear_row
#print axioms GameIndex.linear_row
example : GameIndex.switch_row_stmt := GameIndex.switch_row
#print axioms GameIndex.switch_row
example : GameIndex.jacobian_stmt := GameIndex.jacobian
#print axioms GameIndex.jacobian
example : GameIndex.positive_branch_stmt := GameIndex.positive_branch
#print axioms GameIndex.positive_branch
example : GameIndex.solve_jump_stmt := GameIndex.solve_jump
#print axioms GameIndex.solve_jump
example : GameIndex.flip_lower_stmt := GameIndex.flip_lower
#print axioms GameIndex.flip_lower
example : GameIndex.flip_upper_stmt := GameIndex.flip_upper
#print axioms GameIndex.flip_upper
example : GameIndex.selected_branch_stmt := GameIndex.selected_branch
#print axioms GameIndex.selected_branch
example : GameIndex.even_witness_stmt := GameIndex.even_witness
#print axioms GameIndex.even_witness
example : GameIndex.tip_change_stmt := GameIndex.tip_change
#print axioms GameIndex.tip_change
example : GameIndex.tip_pair_stmt := GameIndex.tip_pair
#print axioms GameIndex.tip_pair
example : GameIndex.scalar_data_stmt := GameIndex.scalar_data
#print axioms GameIndex.scalar_data
example : GameIndex.extra_branch_stmt := GameIndex.extra_branch
#print axioms GameIndex.extra_branch
example : GameIndex.extra_change_stmt := GameIndex.extra_change
#print axioms GameIndex.extra_change
example : GameIndex.threshold_preserved_stmt := GameIndex.threshold_preserved
#print axioms GameIndex.threshold_preserved
example : GameIndex.new_coefficient_stmt := GameIndex.new_coefficient
#print axioms GameIndex.new_coefficient
example : GameIndex.implication_stmt := GameIndex.implication
#print axioms GameIndex.implication
example : GameIndex.odd_branch_stmt := GameIndex.odd_branch
#print axioms GameIndex.odd_branch
example : GameIndex.odd_witness_stmt := GameIndex.odd_witness
#print axioms GameIndex.odd_witness
example : GameIndex.path_step_stmt := GameIndex.path_step
#print axioms GameIndex.path_step
example : GameIndex.count_formula_stmt := GameIndex.count_formula
#print axioms GameIndex.count_formula
example : GameIndex.mass_identity_stmt := GameIndex.mass_identity
#print axioms GameIndex.mass_identity
example : GameIndex.denominator_formula_stmt := GameIndex.denominator_formula
#print axioms GameIndex.denominator_formula
example : GameIndex.prob_masses_stmt := GameIndex.prob_masses
#print axioms GameIndex.prob_masses
example : GameIndex.left_by_reflection_stmt := GameIndex.left_by_reflection
#print axioms GameIndex.left_by_reflection
example : GameIndex.constant_row_stmt := GameIndex.constant_row
#print axioms GameIndex.constant_row
example : GameIndex.matrix_certificate_stmt := GameIndex.matrix_certificate
#print axioms GameIndex.matrix_certificate

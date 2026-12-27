import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# Perturbed binary reachability graphs

A round evaluates a policy, then changes all strictly suboptimal decisions
simultaneously. At a tie the current choice persists. Bits start at index 1.
All comparisons are over real numbers. The fixed random vertices are
individual tosses, each chosen anywhere inside the stated interval.
-/

open Finset

namespace CoinPI
noncomputable section

def Bit (d i : ℕ) := 1 ≤ i ∧ i ≤ d

def clock (d i : ℕ) := d+4*i+8
def depth (d i : ℕ) := 12*(d-i)+6
def pre (d : ℕ) := 12*d+6
def last (d : ℕ) := pre d + clock d d
def radius (d : ℕ) : ℝ := 1/(256*d)
def prob (k : ℕ) := (1/2:ℝ)^k
def unitAt (d i : ℕ) := prob (depth d i)
def tiny (d : ℕ) := prob (pre d)

def geom_stmt : Prop :=
  ∀ l : ℕ, 0 < prob l ∧ prob (l+1) = prob l/2

theorem geom : geom_stmt := by
  intro l
  unfold prob
  constructor
  · positivity
  rw [pow_succ]
  ring

def antitone_prob_stmt : Prop := Antitone prob

theorem antitone_prob : antitone_prob_stmt := by
  apply antitone_nat_of_succ_le
  intro i
  rw [(geom i).2]
  linarith only [(geom i).1]

def sizes_stmt : Prop :=
  ∀ {d i}, Bit d i → 0 < tiny d ∧ 4096*tiny d ≤ unitAt d i ∧ unitAt d i ≤ 1/64

theorem sizes : sizes_stmt := by
  rintro d i ⟨h,f⟩
  refine ⟨(geom _).1,?_,?_⟩
  · have a : depth d i+12 ≤ pre d := by unfold depth pre; omega
    have e := antitone_prob (show depth d i+12 ≤ pre d from a)
    unfold unitAt tiny
    unfold prob at e ⊢
    rw [pow_add] at e
    linarith only [e]
  have e : 6 ≤ depth d i := by unfold depth; omega
  have a := antitone_prob e
  exact a.trans_eq (by norm_num [prob])

def radix_stmt : Prop :=
  ∀ {d i : ℕ}, i < d → unitAt d (i+1) = 4096 * unitAt d i

theorem radix : radix_stmt := by
  intro d i h
  have e : depth d i = depth d (i+1)+12 := by unfold depth; omega
  unfold unitAt prob
  rw [e,pow_add]
  ring

def apart_stmt : Prop :=
  ∀ {d i j : ℕ}, i < j → j ≤ d → 4096*unitAt d i ≤ unitAt d j

theorem apart : apart_stmt := by
  intro d i j h l
  rw [←radix (h.trans_le l)]
  exact antitone_prob (show depth d j ≤ depth d (i+1) by unfold depth; omega)

/-- Position l in a chain continues to position l-1 on heads. -/
def mass (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | l+1 => p (l+1) * mass p l

def Tosses (d : ℕ) (p : ℕ → ℝ) := ∀ j, 1/2-radius d ≤ p j ∧ p j ≤ 1/2+radius d

def relative_error_stmt : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {p}, Tosses d p → ∀ l : ℕ, l ≤ 41*d →
    (1-2*l*radius d)*prob l ≤ mass p l ∧ mass p l ≤ (1+4*l*radius d)*prob l

theorem relative_error : relative_error_stmt := by
  intro d h p e l hl
  have t : 1 ≤ (d:ℝ) := by exact_mod_cast h
  have a : 0 < radius d := by unfold radius; positivity
  have b : radius d ≤ 1/256 := by
    unfold radius
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [t])
  induction l with
  | zero => simp [mass,prob]
  | succ l ih =>
    obtain ⟨ll,uu⟩ := ih (by omega)
    have z : (l:ℝ)*radius d ≤ 1/4 := by
      have q : (l:ℝ) ≤ 41*d := by exact_mod_cast (show l ≤ 41*d by omega)
      unfold radius
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [q]
    obtain ⟨f,g⟩ := e (l+1)
    have n : 0 ≤ p (l+1) := by linarith only [f,b]
    rw [mass,(geom l).2]
    push_cast
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_left ll n)
      apply le_trans _ (mul_le_mul_of_nonneg_right f
        (mul_nonneg (show 0 ≤ 1-2*(l:ℝ)*radius d by linarith only [z]) (geom l).1.le))
      linarith only [show 0 ≤ (l:ℝ)*radius d^2*prob l by
        have := (geom l).1
        positivity]
    apply (mul_le_mul_of_nonneg_left uu n).trans
    have v := (geom l).1
    apply (mul_le_mul_of_nonneg_right g
      (show 0 ≤ (1+4*(l:ℝ)*radius d)*prob l by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right z (show 0 ≤ radius d*prob l by positivity)]

def product_window_stmt : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {p}, Tosses d p → ∀ l : ℕ, l ≤ 41*d →
    prob l/2 ≤ mass p l ∧ mass p l ≤ 2*prob l

theorem product_window : product_window_stmt := by
  intro d h p e l f
  have g : (l:ℝ) ≤ 41*d := by exact_mod_cast f
  have t : (0:ℝ) < d := by exact_mod_cast h
  have z : (l:ℝ)*radius d ≤ 1/4 := by
    unfold radius
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [g]
  have v := (geom l).1
  have s := mul_le_mul_of_nonneg_right z v.le
  obtain ⟨a,b⟩ := relative_error h e l f
  constructor <;> linarith only [s,v,a,b]

/-- Outside the used ranges the arrays may be extended by fair tosses. -/
structure Coins (d : ℕ) where
  positive : 1 ≤ d
  Z : ℝ
  goal : 1/2-radius d ≤ Z ∧ Z ≤ 1/2+radius d
  up : ℕ → ℕ → ℝ
  pay : ℕ → ℕ → ℝ
  gate : ℕ → ℕ → ℝ
  shared : ℕ → ℝ
  upOK : ∀ i, Tosses d (up i)
  payOK : ∀ i, Tosses d (pay i)
  gateOK : ∀ i, Tosses d (gate i)
  sharedOK : Tosses d shared

def fair {d : ℕ} (h : 1 ≤ d) : Coins d where
  positive := h
  Z := 1/2
  goal := ⟨sub_le_self _ (by unfold radius; positivity),
    le_add_of_nonneg_right (by unfold radius; positivity)⟩
  up _ _ := 1/2
  pay _ _ := 1/2
  gate _ _ := 1/2
  shared _ := 1/2
  upOK _ _ := ⟨sub_le_self _ (by unfold radius; positivity),
    le_add_of_nonneg_right (by unfold radius; positivity)⟩
  payOK _ _ := ⟨sub_le_self _ (by unfold radius; positivity),
    le_add_of_nonneg_right (by unfold radius; positivity)⟩
  gateOK _ _ := ⟨sub_le_self _ (by unfold radius; positivity),
    le_add_of_nonneg_right (by unfold radius; positivity)⟩
  sharedOK _ := ⟨sub_le_self _ (by unfold radius; positivity),
    le_add_of_nonneg_right (by unfold radius; positivity)⟩

def rho {d : ℕ} (p : Coins d) (i : ℕ) := mass (p.up i) (depth d i)
def loss {d : ℕ} (p : Coins d) (i : ℕ) := mass (p.pay i) (depth d i+6)
def alpha {d : ℕ} (p : Coins d) (i : ℕ) := mass (p.gate i) (last d+10)
def offer {d : ℕ} (p : Coins d) (x : ℝ) (j : ℕ) := (1-mass p.shared (pre d+j))*x
def reset {d : ℕ} (p : Coins d) (x : ℝ) := offer p x (clock d d+4)

def rates_stmt : Prop :=
  ∀ {d : ℕ} (p : Coins d) {i}, Bit d i →
    unitAt d i/2 ≤ rho p i ∧ rho p i ≤ 2*unitAt d i ∧
    unitAt d i/128 ≤ loss p i ∧ loss p i ≤ unitAt d i/32 ∧
    0 < alpha p i ∧ alpha p i ≤ prob (last d)/512

theorem rates : rates_stmt := by
  intro d p i h
  have a := p.positive
  have r := product_window a (p.upOK i) (depth d i) (by unfold depth; omega)
  have q := product_window a (p.payOK i) (depth d i+6) (by unfold depth; omega)
  have u := product_window a (p.gateOK i) (last d+10) (by unfold last pre clock; omega)
  refine ⟨r.1,r.2,?_,?_,?_,?_⟩
  · unfold loss unitAt
    unfold prob at q ⊢
    rw [pow_add] at q
    linarith only [q.1]
  · unfold loss unitAt
    unfold prob at q ⊢
    rw [pow_add] at q
    linarith only [q.2]
  · exact (half_pos (geom _).1).trans_le u.1
  unfold alpha
  unfold prob at u ⊢
  rw [pow_add] at u
  linarith only [u.2]

def coins_small_stmt : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → radius d ≤ 1/256

theorem coins_small : coins_small_stmt := by
  intro d h
  have a : 1 ≤ (d:ℝ) := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [a])

def mass_down_stmt : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {p}, Tosses d p → StrictAnti (mass p)

theorem mass_down : mass_down_stmt := by
  intro d h p e
  have r := coins_small h
  have pos : ∀ n, 0 < mass p n := by
    intro n
    induction n with
    | zero => exact zero_lt_one
    | succ n ih => exact mul_pos (by linarith only [r,(e (n+1)).1] : 0 < p (n+1)) ih
  apply strictAnti_nat_of_succ_lt
  intro i
  rw [mass]
  exact mul_lt_of_lt_one_left (pos i) (by linarith only [r,(e (i+1)).2])

def offer_rise_stmt : Prop :=
  ∀ {d : ℕ} (p : Coins d) {x : ℝ}, 0 < x → StrictMono (offer p x)

theorem offer_rise : offer_rise_stmt := by
  intro d p x h i j g
  exact mul_lt_mul_of_pos_right
    (sub_lt_sub_left (mass_down p.positive p.sharedOK (Nat.add_lt_add_left g (pre d))) _) h

def tax_order_stmt : Prop :=
  ∀ {d : ℕ} (p : Coins d) {i j}, Bit d i → Bit d j → i < j → loss p i < loss p j

theorem tax_order : tax_order_stmt := by
  intro d p i j a b h
  linarith only [apart h b.2,(rates p a).2.2.2.1,(rates p b).2.2.1,
    show 0 < unitAt d i from (geom _).1]

def tax_gap_stmt : Prop :=
  ∀ {d : ℕ} (p : Coins d) {i}, Bit d i → ∀ {x : ℝ}, 2/5 ≤ x → x ≤ 1 →
    unitAt d i/320 ≤ loss p i*x ∧ loss p i*x ≤ unitAt d i/32

theorem tax_gap : tax_gap_stmt := by
  intro d p i a x b c
  have r := rates p a
  have l : 0 < unitAt d i := (geom _).1
  have z : 0 ≤ loss p i := by linarith only [r.2.2.1,l]
  exact ⟨by linarith only [r.2.2.1,mul_le_mul_of_nonneg_left b z],
    (mul_le_of_le_one_right z c).trans r.2.2.2.1⟩

def Window (x : ℝ) := 49/100 ≤ x ∧ x ≤ 3/5

def reference_range_stmt : Prop :=
  ∀ {d : ℕ} (p : Coins d), 49/100 ≤ p.Z ∧ p.Z ≤ 51/100

theorem reference_range : reference_range_stmt := by
  intro d p
  constructor <;> linarith only [coins_small p.positive,p.goal.1,p.goal.2]

def reset_margin_stmt : Prop :=
  ∀ {d : ℕ} (p : Coins d) {x : ℝ}, Window x →
    x-tiny d ≤ offer p x 1 ∧ 2/5 ≤ reset p x ∧ reset p x < x

theorem reset_margin : reset_margin_stmt := by
  rintro d p x ⟨a,b⟩
  have h := p.positive
  have z : 0 < x := by linarith only [a]
  have s := sizes (show Bit d 1 from ⟨le_rfl,h⟩)
  have c := product_window h p.sharedOK (pre d+1) (by unfold pre; omega)
  rw [(geom _).2] at c
  have lo : x-tiny d ≤ offer p x 1 := by
    have t := (geom (pre d)).1
    unfold offer tiny
    linarith only [mul_le_mul_of_nonneg_right c.2 z.le,
      mul_le_mul_of_nonneg_left b t.le,t]
  refine ⟨lo,?_,?_⟩
  · have u : offer p x 1 < reset p x := offer_rise p z (by omega)
    linarith only [s.2.1,s.2.2,u,lo,a]
  have r := product_window h p.sharedOK (pre d+(clock d d+4)) (by unfold pre clock; omega)
  exact mul_lt_of_lt_one_left z (sub_lt_self _
    ((half_pos (geom _).1).trans_le r.1))

def gate_margins_stmt : Prop :=
  ∀ {d : ℕ} (p : Coins d) {i}, Bit d i → ∀ {x : ℝ}, Window x →
    ∀ {j}, 1 ≤ j → j ≤ clock d d →
      x-tiny d ≤ offer p x j ∧ offer p x j + alpha p i < reset p x ∧ alpha p i < tiny d

theorem gate_margins : gate_margins_stmt := by
  intro d p i bit x a j l u
  have z : 0 < x := by linarith only [a.1]
  have t := (geom (last d)).1
  have g := (rates p bit).2.2.2.2.2
  refine ⟨(reset_margin p a).1.trans ((offer_rise p z).monotone l),?_,?_⟩
  · have h := p.positive
    have e := (product_window h p.sharedOK (last d) (by unfold last pre clock; omega)).1
    have v := (product_window h p.sharedOK (last d+4)
      (by unfold last pre clock; omega)).2
    have q : mass p.shared (last d+4) ≤ prob (last d)/8 := by
      unfold prob at v ⊢
      rw [pow_add] at v
      linarith only [v]
    apply lt_of_le_of_lt (add_le_add_right ((offer_rise p z).monotone u) _)
    unfold reset offer
    rw [←Nat.add_assoc]
    change (1-mass p.shared (last d))*x+alpha p i <
      (1-mass p.shared (last d+4))*x
    linarith only [t,g,mul_le_mul_of_nonneg_right e z.le,mul_le_mul_of_nonneg_right q z.le,
      mul_le_mul_of_nonneg_left a.1 t.le]
  have r : prob (last d) ≤ tiny d := antitone_prob (Nat.le_add_right _ _)
  linarith only [t,r,g]

def mix (a y u : ℝ) := (1-a)*y+a*u

def blend {d : ℕ} (p : Coins d) (i : ℕ) (y u : ℝ) := mix (alpha p i) y u

def uplift {d : ℕ} (p : Coins d) (i : ℕ) (x : ℝ) := mix (rho p i) x 1

def score {d : ℕ} (p : Coins d) (i : ℕ) (x : ℝ) := (1-loss p i)*x

def blend_equal_stmt : Prop :=
  ∀ {d} (p : Coins d) i x, blend p i x x = x

theorem blend_equal : blend_equal_stmt := by
  intro d p i x
  unfold blend mix
  ring

def blend_gain_stmt : Prop :=
  ∀ {d} (p : Coins d) {i}, Bit d i → ∀ {y u : ℝ}, y < u → y < blend p i y u

theorem blend_gain : blend_gain_stmt := by
  intro d p i b y u h
  unfold blend mix
  linarith only [mul_pos (rates p b).2.2.2.2.1 (sub_pos.mpr h)]

def hidden_stmt : Prop :=
  ∀ {d} (p : Coins d) {i}, Bit d i → ∀ {x : ℝ}, Window x → ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
    x-2*tiny d < blend p i (offer p x (clock d i)) u ∧
    blend p i (offer p x (clock d i)) u < reset p x

theorem hidden : hidden_stmt := by
  intro d p i b x h u l r
  obtain ⟨c,e,f⟩ := gate_margins p b h (j:=clock d i) (by unfold clock; omega)
    (by have := b.2; unfold clock; omega)
  have a := (rates p b).2.2.2.2.1.le
  have v := (reset_margin p h).2.2
  have q := sizes b
  have s : 0 ≤ offer p x (clock d i) := by linarith only [h.1,c,q.2.1,q.2.2]
  have t : offer p x (clock d i) ≤ 1 := by linarith only [e,v,h.2,a]
  unfold blend mix
  constructor
  · linarith only [c,f,mul_nonneg a l,mul_le_of_le_one_right a t]
  linarith only [e,mul_nonneg a s,mul_le_of_le_one_right a r]

def smaller_score_stmt : Prop :=
  ∀ {d} (p : Coins d) {i j}, Bit d i → Bit d j → i < j →
    ∀ {x : ℝ}, 0 < x → score p j x < score p i x

theorem smaller_score : smaller_score_stmt := by
  intro d p i j a b h x e
  exact mul_lt_mul_of_pos_right (sub_lt_sub_left (tax_order p a b h) _) e

def score_bounds_stmt : Prop :=
  ∀ {d} (p : Coins d) {i}, Bit d i → ∀ {x : ℝ}, 2/5 ≤ x → x ≤ 1 →
    x-unitAt d i/32 ≤ score p i x ∧ score p i x ≤ x-unitAt d i/320

theorem score_bounds : score_bounds_stmt := by
  intro d p i b x l u
  obtain ⟨a,c⟩ := tax_gap p b l u
  unfold score
  constructor <;> linarith only [a,c]

abbrev Word := ℕ → Bool

/-- Reference suffix for a word. Position d+1 is the fixed coin. -/
def suf {d : ℕ} (p : Coins d) (I : Word) (i : ℕ) : ℝ :=
  if i ≤ d then
    let z := suf p I (i+1)
    if I i then score p i (uplift p i z) else z
  else p.Z
termination_by d + 1 - i

def upper {d : ℕ} (p : Coins d) (I : Word) (i : ℕ) := uplift p i (suf p I (i+1))

def showBit {d : ℕ} (p : Coins d) (I : Word) (i : ℕ) := score p i (upper p I i)

def root {d : ℕ} (p : Coins d) (I : Word) := suf p I 1

def suf_exit_stmt : Prop :=
  ∀ {d} (p : Coins d) (I : Word), suf p I (d+1) = p.Z

theorem suf_exit : suf_exit_stmt := by
  intro d p I
  rw [suf,if_neg (by omega)]

def read_bit_stmt : Prop :=
  ∀ {d} (p : Coins d) (I : Word) {i}, Bit d i →
    suf p I i = if I i then showBit p I i else suf p I (i+1)

theorem read_bit : read_bit_stmt := by
  intro d p I i b
  rw [suf,if_pos b.2]
  rfl

def lift_range_stmt : Prop :=
  ∀ {d} (p : Coins d) {i}, Bit d i → ∀ {x}, Window x →
    x+unitAt d i/5 ≤ uplift p i x ∧ uplift p i x ≤ x+2*unitAt d i

theorem lift_range : lift_range_stmt := by
  intro d p i b x s
  have v := rates p b
  have l : 0 < unitAt d i := (geom _).1
  have g : 0 ≤ rho p i := by linarith only [l,v.1]
  unfold uplift mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left s.2 g,v.1]
  linarith only [v.2.1,mul_nonneg g (show 0 ≤ x by linarith only [s.1])]

def net_rise_stmt : Prop :=
  ∀ {d} (p : Coins d) {i}, Bit d i → ∀ {x}, Window x →
    x+unitAt d i/8 < score p i (uplift p i x) ∧ score p i (uplift p i x) < uplift p i x

theorem net_rise : net_rise_stmt := by
  intro d p i b x s
  have t := lift_range p b s
  have l : 0 < unitAt d i := (geom _).1
  have g := score_bounds p b (x:=uplift p i x) (by linarith only [s.1,l,t.1])
    (by linarith only [s.2,t.2,(sizes b).2.2])
  constructor <;> linarith only [g.1,g.2,t.1,l]

def tail_budget_stmt : Prop :=
  ∀ {d} (p : Coins d) I (i : ℕ), 1 ≤ i → i ≤ d+1 →
    p.Z ≤ suf p I i ∧
      suf p I i ≤ p.Z+3/64-(if i ≤ d then unitAt d i/1000 else 0)

theorem tail_budget : tail_budget_stmt := by
  intro d p I i a b
  generalize he : d+1-i = r
  induction r generalizing i with
  | zero =>
    have e : i=d+1 := by omega
    rw [e,suf_exit,if_neg (by omega)]
    exact ⟨le_rfl,by linarith⟩
  | succ r ih =>
    have h : Bit d i := ⟨a,by omega⟩
    obtain ⟨f,g⟩ := ih (i+1) (by omega) (by omega) (by omega)
    have o : suf p I (i+1)+2*unitAt d i ≤ p.Z+3/64-unitAt d i/1000 := by
      split at g
      · rw [radix (by omega : i < d)] at g
        linarith only [g,show 0 < unitAt d i from (geom _).1]
      have e : i=d := by omega
      rw [show i+1=d+1 by omega,suf_exit]
      linarith only [(sizes h).2.2]
    have v : 0 < unitAt d i := (geom _).1
    obtain ⟨l,u⟩ := reference_range p
    have q : Window (suf p I (i+1)) := ⟨l.trans f,by linarith only [o,v,u]⟩
    have y := net_rise p h q
    rw [read_bit p I h,if_pos h.2]
    split
    · unfold showBit upper
      constructor <;> linarith only [o,v,f,y.1,y.2,(lift_range p h q).2]
    exact ⟨f,by linarith only [v,o]⟩

def suf_window_stmt : Prop :=
  ∀ {d} (p : Coins d) I (i : ℕ), 1 ≤ i → i ≤ d+1 → Window (suf p I i)

theorem suf_window : suf_window_stmt := by
  intro d p I i h l
  obtain ⟨a,b⟩ := tail_budget p I i h l
  have z := reference_range p
  refine ⟨z.1.trans a,?_⟩
  split at b <;> linarith only [z.2,b,show 0 < unitAt d i from (geom _).1]

def root_window_stmt : Prop :=
  ∀ {d} (p : Coins d) I, Window (root p I)

theorem root_window : root_window_stmt := by
  intro d p I
  exact suf_window p I 1 le_rfl (by omega)

def upper_budget_stmt : Prop :=
  ∀ {d} (p : Coins d) I {i}, Bit d i →
    Window (upper p I i) ∧ upper p I i ≤ suf p I (i+1)+2*unitAt d i

theorem upper_budget : upper_budget_stmt := by
  intro d p I i b
  have h := b.2
  have e : i+1 ≤ d+1 := by omega
  have f := suf_window p I (i+1) (by omega) e
  obtain ⟨l,u⟩ := lift_range p b f
  have s := (tail_budget p I (i+1) (by omega) e).2
  have v : 0 < unitAt d i := (geom _).1
  refine ⟨⟨?_,?_⟩,u⟩ <;> unfold upper
  · linarith only [f.1,v,l]
  split at s <;> linarith only [s,(reference_range p).2,u,(sizes b).2.2,
    show 0 < unitAt d (i+1) from (geom _).1]

def gain_stmt : Prop :=
  ∀ {d} (p : Coins d) I {i}, Bit d i →
    suf p I (i+1)+unitAt d i/8 < showBit p I i ∧
    showBit p I i < upper p I i ∧
    upper p I i-unitAt d i/32 ≤ showBit p I i ∧
    showBit p I i ≤ upper p I i-unitAt d i/320

theorem gain : gain_stmt := by
  intro d p I i b
  have f := net_rise p b (suf_window p I (i+1) (by omega) (Nat.succ_le_succ b.2))
  have v := (upper_budget p I b).1
  exact ⟨f.1,f.2,score_bounds p b (x:=upper p I i)
    (by linarith only [v.1]) (by linarith only [v.2])⟩

def suf_order_stmt : Prop :=
  ∀ {d} (p : Coins d) I {i}, Bit d i →
    suf p I (i+1) ≤ suf p I i ∧ suf p I i ≤ suf p I (i+1)+2*unitAt d i

theorem suf_order : suf_order_stmt := by
  intro d p I i b
  obtain ⟨g,s,_⟩ := gain p I b
  have t : 0 < unitAt d i := (geom _).1
  have u := (upper_budget p I b).2
  rw [read_bit p I b]
  split <;> constructor <;> linarith only [g,s,u,t]

def prefix_gap_stmt : Prop :=
  ∀ {d} (p : Coins d) I {i}, Bit d i →
    suf p I i ≤ root p I ∧ root p I < suf p I i+unitAt d i/2000

theorem prefix_gap : prefix_gap_stmt := by
  intro d p I i b
  induction i with
  | zero => exact absurd b.1 (by decide)
  | succ i ih =>
    have t : 0 < unitAt d (i+1) := (geom _).1
    by_cases a : i=0
    · subst i
      exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
    have h := b.2
    have f : Bit d i := ⟨by omega,by omega⟩
    obtain ⟨s,w⟩ := ih f
    obtain ⟨l,u⟩ := suf_order p I f
    refine ⟨l.trans s,?_⟩
    rw [radix (by omega : i < d)]
    linarith only [u,w,show 0 < unitAt d i from (geom _).1]

def active_edges_stmt : Prop :=
  ∀ {d} (p : Coins d) I {i}, Bit d i → I i = true →
    suf p I i = showBit p I i ∧ showBit p I i ≤ root p I ∧
    root p I < upper p I i ∧ upper p I i ≤ root p I+unitAt d i/32

theorem active_edges : active_edges_stmt := by
  intro d p I i b h
  have e := read_bit p I b
  rw [if_pos h] at e
  obtain ⟨l,u⟩ := prefix_gap p I b
  rw [e] at l u
  have g := gain p I b
  refine ⟨e,l,?_,?_⟩
  · linarith only [u,g.2.2.2,show 0 < unitAt d i from (geom _).1]
  linarith only [l,g.2.2.1]

def inactive_edges_stmt : Prop :=
  ∀ {d} (p : Coins d) I {i}, Bit d i → I i = false →
    suf p I i = suf p I (i+1) ∧
    root p I+unitAt d i/9 < showBit p I i ∧
    ∀ {v}, 2/5 ≤ v → v ≤ root p I → score p i v < suf p I (i+1)

theorem inactive_edges : inactive_edges_stmt := by
  intro d p I i b h
  have e := read_bit p I b
  rw [if_neg (by simp only [h,Bool.false_eq_true,not_false_eq_true])] at e
  have l : 0 < unitAt d i := (geom _).1
  have u := (prefix_gap p I b).2
  rw [e] at u
  refine ⟨e,?_,?_⟩
  · linarith only [u,l,(gain p I b).1]
  intro v a c
  have r := score_bounds p b a (show v ≤ 1 by linarith only [c,(root_window p I).2])
  linarith only [c,u,l,r.2]

def old_is_below_stmt : Prop :=
  ∀ {d} (p : Coins d) I {k}, Bit d k → I k = false →
    root p I < showBit p I k-2*tiny d ∧
    ∀ {j}, Bit d j → j < k → I j = true → upper p I j < showBit p I k-2*tiny d

theorem old_is_below : old_is_below_stmt := by
  intro d p I k b h
  have e := (inactive_edges p I b h).2.1
  have s := sizes b
  constructor
  · linarith only [s.1,s.2.1,e]
  intro j f g a
  linarith only [(active_edges p I f a).2.2.2,apart g b.2,s.1,s.2.1,e]

structure Head (d : ℕ) (I : Word) (h : ℕ) : Prop where
  le : h ≤ d
  set : 1 ≤ h → I h = true
  first : ∀ {i}, Bit d i → I i = true → 1 ≤ h ∧ h ≤ i

structure Gap (d : ℕ) (I : Word) (k : ℕ) : Prop where
  bit : Bit d k
  unset : I k = false
  lower : ∀ {i}, Bit d i → i < k → I i = true

def flipAt (I : Word) (k : ℕ) : Word :=
  fun i => if i < k then false else if i = k then true else I i

def flip_head_stmt : Prop :=
  ∀ {d I k}, Gap d I k → Head d (flipAt I k) k

theorem flip_head : flip_head_stmt := by
  intro d I k g
  refine ⟨g.bit.2,fun _ => by simp [flipAt],?_⟩
  intro i _ e
  refine ⟨g.bit.1,le_of_not_gt ?_⟩
  intro h
  simp [flipAt,h] at e

def idle_below_stmt : Prop :=
  ∀ {d I h}, Head d I h → ∀ {i}, Bit d i → (i < h ∨ h = 0) → I i = false

theorem idle_below : idle_below_stmt := by
  intro d I h a i b c
  by_contra! e
  obtain ⟨u,v⟩ := a.first b (Bool.eq_true_of_not_eq_false e)
  omega

def uncluttered_stmt : Prop :=
  ∀ {d I h} (p : Coins d), Head d I h → ∀ {i}, 1 ≤ i → i ≤ d+1 →
    (i ≤ h ∨ h = 0) → suf p I i = root p I

theorem uncluttered : uncluttered_stmt := by
  intro d I h p a i l u g
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases v : i=0
    · subst i
      rfl
    have b : Bit d i := ⟨by omega,by omega⟩
    have f := idle_below a b (by omega)
    have e := read_bit p I b
    rw [if_neg (by simp [f])] at e
    exact e.symm.trans (ih b.1 (by omega) (by omega))

def head_value_stmt : Prop :=
  ∀ {d I h} (p : Coins d), Head d I h →
    (h = 0 → root p I = p.Z) ∧
    (1 ≤ h → showBit p I h = root p I ∧ p.Z+unitAt d h/8 < root p I)

theorem head_value : head_value_stmt := by
  intro d I h p a
  constructor
  · intro e
    exact (uncluttered p a (i:=d+1) (by omega) le_rfl (Or.inr e)).symm.trans (suf_exit p I)
  intro e
  have b : Bit d h := ⟨e,a.le⟩
  have f := (active_edges p I b (a.set e)).1.symm.trans
    (uncluttered p a e (by have := a.le; omega) (Or.inl le_rfl))
  exact ⟨f,by linarith only [f,(gain p I b).1,
    (tail_budget p I (h+1) (by omega) (Nat.succ_le_succ a.le)).1]⟩

def behind_head_stmt : Prop :=
  ∀ {d I h} (p : Coins d), Head d I h → 1 ≤ h → ∀ {i}, Bit d i → h < i →
    suf p I i < root p I

theorem behind_head : behind_head_stmt := by
  intro d I h p a b i f j
  have g := ((head_value p a).2 b).1
  have r := (gain p I (show Bit d h from ⟨b,a.le⟩)).1
  have v : 0 < unitAt d h := (geom _).1
  have u : suf p I (h+1) < root p I := by linarith only [r,g,v]
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=h
    · rwa [e]
    have t := f.2
    have m : Bit d i := ⟨by omega,by omega⟩
    exact (suf_order p I m).1.trans_lt (ih m (by omega))

def same_upper_stmt : Prop :=
  ∀ {d} (p : Coins d) I k i, k ≤ i → i ≤ d →
    upper p (flipAt I k) i = upper p I i

theorem same_upper : same_upper_stmt := by
  intro d p I k i l u
  unfold upper
  suffices h : suf p (flipAt I k) (i+1) = suf p I (i+1) by rw [h]
  generalize e : d-i = n
  induction n generalizing i with
  | zero =>
    have : i=d := by omega
    rw [this,suf_exit,suf_exit]
  | succ n ih =>
    have b : Bit d (i+1) := ⟨by omega,by omega⟩
    have f := ih (i+1) (by omega) b.2 (by omega)
    have g : flipAt I k (i+1) = I (i+1) := by
      rw [flipAt,if_neg (by omega),if_neg (by omega)]
    rw [read_bit p _ b,read_bit p I b,g]
    unfold showBit upper
    rw [f]

def new_root_stmt : Prop :=
  ∀ {d I k} (p : Coins d), Gap d I k → root p (flipAt I k) = showBit p I k

theorem new_root : new_root_stmt := by
  intro d I k p g
  rw [←((head_value p (flip_head g)).2 g.bit.1).1]
  unfold showBit
  rw [same_upper p I k k le_rfl g.bit.2]

def first_or_empty_stmt : Prop :=
  ∀ {d I h k}, Head d I h → Gap d I k →
    (k = 1 ∧ (h = 0 ∨ 1 < h)) ∨ (1 < k ∧ h = 1)

theorem first_or_empty : first_or_empty_stmt := by
  intro d I h k q g
  have r := g.bit.1
  by_cases a : k=1
  · refine Or.inl ⟨a,?_⟩
    by_contra! e
    have v : k=h := by omega
    have c : I k = true := v.symm ▸ q.set (by omega)
    exact Bool.false_ne_true (g.unset.symm.trans c)
  have b : Bit d 1 := ⟨le_rfl,g.bit.1.trans g.bit.2⟩
  have c := q.first b (g.lower b (by omega))
  exact Or.inr ⟨by omega,le_antisymm c.2 c.1⟩

/-! ## Exact policy evaluation and simultaneous strict improvement

The two successors are in action order. At equality the previous
action remains selected. All tests below use a single assignment v.
Chains of fixed random states are written as their entry values.
-/

open scoped Classical

def Select (q : Prop) (v l r : ℝ) := (¬q → v=l) ∧ (q → v=r)

def Improve (q q' : Prop) (l r : ℝ) := q' ↔ l<r ∨ (q ∧ l=r)

def Move (q q' : Prop) (v l r : ℝ) := Select q v l r ∧ Improve q q' l r

def keep_left_stmt : Prop :=
  ∀ {q q' : Prop} {v l r : ℝ}, ¬q → ¬q' → v=l → r ≤ l → Move q q' v l r

theorem keep_left : keep_left_stmt := by
  intro q q' v l r a b e s
  simp only [Move,Select,Improve,a,b,e,not_lt.mpr s]
  tauto

def keep_right_stmt : Prop :=
  ∀ {q q' : Prop} {v l r : ℝ}, q → q' → v=r → l ≤ r → Move q q' v l r

theorem keep_right : keep_right_stmt := by
  intro q q' v l r a b e s
  simp only [Move,Select,Improve,a,b,e]
  rcases s.eq_or_lt with h|h <;> tauto

def turn_left_stmt : Prop :=
  ∀ {q q' : Prop} {v l r : ℝ}, q → ¬q' → v=r → r < l → Move q q' v l r

theorem turn_left : turn_left_stmt := by
  intro q q' v l r a b e s
  simp only [Move,Select,Improve,a,b,e,s.not_gt,s.ne']
  tauto

def turn_right_stmt : Prop :=
  ∀ {q q' : Prop} {v l r : ℝ}, ¬q → q' → v=l → l < r → Move q q' v l r

theorem turn_right : turn_right_stmt := by
  intro q q' v l r a b e s
  simp only [Move,Select,Improve,a,b,e,s]
  tauto

structure Policy where
  B : ℕ → Prop
  A : ℕ → Prop
  C : ℕ → Prop
  D : ℕ → Prop
  W : ℕ → Prop
  T : ℕ → ℕ → Prop

structure Values where
  X : ℝ
  Y : ℝ
  B : ℕ → ℝ
  A : ℕ → ℝ
  C : ℕ → ℝ
  D : ℕ → ℝ
  W : ℕ → ℝ
  T : ℕ → ℕ → ℝ

def gate {d} (p : Coins d) (v : Values) (i : ℕ) :=
  blend p i (v.T i (clock d i)) (uplift p i (v.D (i+1)))

structure Step {d} (p : Coins d) (q q' : Policy) (v : Values) : Prop where
  top : v.D (d+1) = p.Z
  base : v.W 0 = p.Z
  x : v.X = v.W d
  y : v.Y = v.D 1
  orig : ∀ {i}, Bit d i → v.T i 0 = v.B i
  B : ∀ {i}, Bit d i → Move (q.B i) (q'.B i) (v.B i) (reset p v.X) (v.A i)
  A : ∀ {i}, Bit d i → Move (q.A i) (q'.A i) (v.A i) v.Y (gate p v i)
  C : ∀ {i}, Bit d i → Move (q.C i) (q'.C i) (v.C i) (v.D (i+1)) (score p i (v.B i))
  D : ∀ {i}, Bit d i → Move (q.D i) (q'.D i) (v.D i) (v.D (i+1)) (v.C i)
  W : ∀ {i}, Bit d i → Move (q.W i) (q'.W i) (v.W i) (v.W (i-1)) (score p i (v.B i))
  T : ∀ {i j}, Bit d i → Bit (clock d i) j →
    Move (q.T i j) (q'.T i j) (v.T i j) (offer p v.X j) (v.T i (j-1))

def ThereIsChange (d : ℕ) (q q' : Policy) := ∃ i, Bit d i ∧
  (¬(q.B i ↔ q'.B i) ∨ ¬(q.A i ↔ q'.A i) ∨ ¬(q.C i ↔ q'.C i) ∨ ¬(q.D i ↔ q'.D i) ∨
    ¬(q.W i ↔ q'.W i) ∨ ∃ j, Bit (clock d i) j ∧ ¬(q.T i j ↔ q'.T i j))

def Round (d : ℕ) (q q' : Policy) :=
  ThereIsChange d q q' ∧ ∀ p : Coins d, ∃ v, Step p q q' v

def chooseW (h i : ℕ) := 0 < h ∧ (i=1 ∨ i=h)

def acts (d : ℕ) (I : Word) (h k r : ℕ) : Policy where
  B i := I i = true ∨ h < r
  A i := I i = true ∨ r < h ∨ i=k ∧ clock d k < r
  C i := I i = true ∨ i+r < h ∨ i=k ∧ clock d k + 2 ≤ r
  D i := I i = true ∨ i+r < h
  W := chooseW (if clock d k + 2 ≤ r then k else h)
  T i j := I i = true ∨ j ≤ r

def fresh (d : ℕ) (I : Word) (h : ℕ) := acts d I h 0 0

def age_zero_stmt : Prop := ∀ d I h k, acts d I h k 0 = fresh d I h

theorem age_zero : age_zero_stmt := by
  intro d I h k
  simp [fresh,acts]

structure Stage (d : ℕ) where
  I : Word
  h : ℕ
  k : ℕ
  r : ℕ
  head : Head d I h
  gap : Gap d I k
  bound : r ≤ clock d k + 2

def now {d} (s : Stage d) := acts d s.I s.h s.k s.r
def exposed {d} (s : Stage d) := clock d s.k + 2 ≤ s.r
def raised {d} (s : Stage d) := clock d s.k < s.r
def incoming {d} (s : Stage d) := flipAt s.I s.k

def after {d} (s : Stage d) :=
  if exposed s then fresh d (incoming s) s.k else acts d s.I s.h s.k (s.r+1)

def active {d} (s : Stage d) (i : ℕ) := s.I i = true ∨ (i=s.k ∧ raised s)

def high {d} (s : Stage d) (i : ℕ) := s.I i = true ∧ s.k < i

def advancing {d} (s : Stage d) (i : ℕ) := s.I i = false ∧ s.r < clock d i

def new_word_stmt : Prop :=
  ∀ {d} (s : Stage d) i, incoming s i = true ↔ i=s.k ∨ high s i

theorem new_word : new_word_stmt := by
  intro d s i
  unfold incoming flipAt high
  by_cases a : i < s.k
  · simp [a,ne_of_lt a,not_lt.mpr a.le]
  by_cases b : i=s.k
  · simp [b]
  simp [a,b,show s.k < i by omega]

def age_bounds_stmt : Prop :=
  ∀ {d} (s : Stage d), 1 ≤ s.k ∧ s.k ≤ d ∧ s.h ≤ d ∧ d+1 < clock d s.k ∧
    (exposed s → raised s) ∧ (raised s → s.h < s.r) ∧
    (s.r ≤ s.h → ¬raised s ∧ ¬exposed s)

theorem age_bounds : age_bounds_stmt := by
  intro d s
  have h := s.head.le
  obtain ⟨a,b⟩ := s.gap.bit
  unfold exposed raised clock
  omega

def first_gap_stmt : Prop :=
  ∀ {d} (s : Stage d) {i}, Bit d i → s.I i = false →
    s.k ≤ i ∧ (i=s.k ∨ clock d s.k+4 ≤ clock d i)

theorem first_gap : first_gap_stmt := by
  intro d s i b e
  have f : s.k ≤ i := le_of_not_gt (fun h => Bool.false_ne_true
    (e.symm.trans (s.gap.lower b h)))
  unfold clock
  omega

def stage_cases_stmt : Prop :=
  ∀ {d} (s : Stage d) {i}, Bit d i →
    active s i ∨ advancing s i ∨ (i=s.k ∧ s.r=clock d s.k)

theorem stage_cases : stage_cases_stmt := by
  intro d s i b
  cases e : s.I i with
  | true => exact Or.inl (Or.inl e)
  | false =>
    have u := s.bound
    have v := (first_gap s b e).2
    by_cases a : s.r < clock d i
    · exact Or.inr (Or.inl ⟨e,a⟩)
    have z : i=s.k := by omega
    subst i
    by_cases t : clock d s.k < s.r
    · exact Or.inl (Or.inr ⟨rfl,t⟩)
    exact Or.inr (Or.inr ⟨rfl,by omega⟩)

/-! ## Value assignment at every age -/

def display {d} (p : Coins d) (s : Stage d) :=
  if exposed s then showBit p s.I s.k else root p s.I

def idle {d} (p : Coins d) (s : Stage d) :=
  if s.h < s.r then root p s.I else reset p (root p s.I)

def principal {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  if active s i then upper p s.I i else idle p s

def localScore {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  score p i (principal p s i)

def readD {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  if i+s.r < s.h then score p i (idle p s) else suf p s.I i

def readC {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  if exposed s ∧ i = s.k then showBit p s.I s.k else readD p s i

def readW {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  if i=0 then p.Z else
  if exposed s ∧ s.k ≤ i then showBit p s.I s.k else
  if s.h=0 then p.Z else
  if i<s.h then localScore p s 1 else root p s.I

def readT {d} (p : Coins d) (s : Stage d) (i j : ℕ) :=
  if s.I i = true ∨ j ≤ s.r then principal p s i else offer p (display p s) j

def input {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  blend p i (readT p s i (clock d i)) (uplift p i (readD p s (i+1)))

def readA {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  if (now s).A i then input p s i else readD p s 1

def solution {d} (p : Coins d) (s : Stage d) : Values where
  X := display p s
  Y := readD p s 1
  B := principal p s
  A := readA p s
  C := readC p s
  D := readD p s
  W := readW p s
  T := readT p s

def display_ok_stmt : Prop := ∀ {d} (p : Coins d) (s : Stage d),
  Window (display p s) ∧ root p s.I ≤ display p s

theorem display_ok : display_ok_stmt := by
  intro d p s
  unfold display
  split
  · have v := root_window p (incoming s)
    unfold incoming at v
    rw [new_root p s.gap] at v
    exact ⟨v,by linarith only [(old_is_below p s.I s.gap.bit s.gap.unset).1,
      (sizes s.gap.bit).1]⟩
  exact ⟨root_window p s.I,le_rfl⟩

def idle_ok_stmt : Prop := ∀ {d} (p : Coins d) (s : Stage d),
  2/5 ≤ idle p s ∧ root p s.I-tiny d ≤ idle p s ∧ idle p s ≤ root p s.I

theorem idle_ok : idle_ok_stmt := by
  intro d p s
  have a := root_window p s.I
  have f := (sizes s.gap.bit).1
  unfold idle
  split
  · exact ⟨by linarith only [a.1],by linarith only [f],le_rfl⟩
  obtain ⟨l,e,u⟩ := reset_margin p a
  have z : offer p (root p s.I) 1 < reset p (root p s.I) :=
    offer_rise p (by linarith only [a.1]) (by omega)
  exact ⟨e,l.trans z.le,u.le⟩

def idle_score_stmt : Prop := ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i →
    root p s.I-tiny d-unitAt d i/32 ≤ score p i (idle p s) ∧
    score p i (idle p s) < root p s.I-2*tiny d

theorem idle_score : idle_score_stmt := by
  intro d p s i b
  obtain ⟨l,e,u⟩ := idle_ok p s
  obtain ⟨a,c⟩ := score_bounds p b l (by linarith only [u,(root_window p s.I).2])
  have r := sizes b
  constructor <;> linarith only [r.1,r.2.1,a,c,e,u]

def display_alias_stmt : Prop := ∀ {d} (p : Coins d) (s : Stage d), display p s = readW p s d

theorem display_alias : display_alias_stmt := by
  intro d p s
  have z : d ≠ 0 := Nat.ne_of_gt p.positive
  have k := s.gap.bit.2
  have h := s.head.le
  simp only [readW,display,if_neg z,k,and_true,if_neg (not_lt_of_ge h)]
  by_cases e : s.h=0
  · rw [if_pos e,(head_value p s.head).1 e]
  rw [if_neg e]

def live_score_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, active s i → localScore p s i = showBit p s.I i

theorem live_score : live_score_stmt := by
  intro d p s i a
  unfold localScore principal
  rw [if_pos a]
  rfl

def inactive_here_stmt : Prop :=
  ∀ {d} (s : Stage d) {i}, Bit d i → advancing s i → ¬ active s i

theorem inactive_here : inactive_here_stmt := by
  rintro d s i _ ⟨e,f⟩ (q | ⟨rfl,g⟩)
  · exact Bool.false_ne_true (e.symm.trans q)
  exact not_lt.mpr f.le g

def y_bounds_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d),
    readD p s 1 ≤ root p s.I ∧
    (1+s.r < s.h → readD p s 1 < root p s.I-2*tiny d) ∧
    (s.h ≤ 1+s.r → readD p s 1 = root p s.I)

theorem y_bounds : y_bounds_stmt := by
  intro d p s
  have e := (idle_score p s (show Bit d 1 from ⟨le_rfl,p.positive⟩)).2
  unfold readD
  split
  · exact ⟨by linarith only [e,(sizes s.gap.bit).1],fun _ => e,by intro; omega⟩
  exact ⟨le_rfl,by intro; omega,fun _ => rfl⟩

def readD_range_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, 1 ≤ i → i ≤ d+1 →
    0 ≤ readD p s i ∧ readD p s i ≤ 1

theorem readD_range : readD_range_stmt := by
  intro d p s i e f
  unfold readD
  split
  · have b : Bit d i := ⟨e,by have := s.head.le; omega⟩
    have t := sizes b
    have g := idle_score p s b
    have h := root_window p s.I
    constructor <;> linarith only [h.1,h.2,t.1,t.2.1,t.2.2,g.1,g.2]
  have h := suf_window p s.I i e f
  constructor <;> linarith only [h.1,h.2]

def waiting_bounds_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → advancing s i →
    display p s-2*tiny d < input p s i ∧ input p s i < reset p (display p s)

theorem waiting_bounds : waiting_bounds_stmt := by
  intro d p s i b a
  have y := readD_range p s (i:=i+1) (by omega) (Nat.succ_le_succ b.2)
  have l := rates p b
  have t : 0 ≤ rho p i := by linarith only [l.1,show 0 < unitAt d i from (geom _).1]
  have r : 0 ≤ 1-rho p i := by linarith only [l.2.1,(sizes b).2.2]
  unfold input readT
  rw [if_neg (not_or_intro (by simp [a.1]) a.2.not_ge)]
  apply hidden p b (display_ok p s).1
  · exact add_nonneg (mul_nonneg r y.1) (mul_nonneg t zero_le_one)
  unfold uplift mix
  linarith only [mul_le_of_le_one_right r y.2]

def settled_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → active s i →
    readD p s (i+1) = suf p s.I (i+1) ∧ (s.I i = true ∨ clock d i ≤ s.r)

theorem settled : settled_stmt := by
  intro d p s i b a
  unfold readD
  rcases a with e | ⟨e,t⟩
  · have c := (s.head.first b e).2
    exact ⟨if_neg (by omega),Or.inl e⟩
  subst i
  have f := s.head.le
  unfold raised clock at t
  exact ⟨if_neg (by omega),Or.inr (by unfold clock; omega)⟩

def closed_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → active s i →
    principal p s i = upper p s.I i ∧ input p s i = upper p s.I i ∧
    readA p s i = upper p s.I i ∧ root p s.I < upper p s.I i

theorem closed : closed_stmt := by
  intro d p s i b a
  obtain ⟨e,t⟩ := settled p s b a
  have f : principal p s i = upper p s.I i := if_pos a
  have m : input p s i = upper p s.I i := by
    unfold input readT
    rw [if_pos t,e,f]
    exact blend_equal p _ _
  have y : (now s).A i := a.imp_right Or.inr
  refine ⟨f,m,(if_pos y).trans m,?_⟩
  rcases a with g|⟨g,_⟩
  · exact (active_edges p s.I b g).2.2.1
  subst i
  linarith only [(old_is_below p s.I b s.gap.unset).1,(sizes b).1,(gain p s.I b).2.1]

/-! ## The suffix readout -/

def suffixMoves {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  Move ((now s).C i) ((after s).C i) (readC p s i) (readD p s (i+1)) (localScore p s i) ∧
  Move ((now s).D i) ((after s).D i) (readD p s i) (readD p s (i+1)) (readC p s i)

def stored_bit_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → s.I i = true → suffixMoves p s i

theorem stored_bit : stored_bit_stmt := by
  intro d p s i b a
  have j := (s.head.first b a).2
  have n : i ≠ s.k := by
    intro e
    subst i
    exact Bool.false_ne_true (s.gap.unset.symm.trans a)
  have m : (after s).C i ∧ (after s).D i := by
    by_cases e : exposed s
    · rw [after,if_pos e]
      change (acts d (incoming s) s.k 0 0).C i ∧ (acts d (incoming s) s.k 0 0).D i
      rcases lt_or_gt_of_ne n with l|l
      · exact ⟨Or.inr (Or.inl (by omega)),Or.inr (by omega)⟩
      have f := (new_word s i).2 (Or.inr ⟨a,l⟩)
      exact ⟨Or.inl f,Or.inl f⟩
    rw [after,if_neg e]
    exact ⟨Or.inl a,Or.inl a⟩
  have g : suf p s.I (i+1) ≤ showBit p s.I i := by
    linarith only [(gain p s.I b).1,show 0 < unitAt d i from (geom _).1]
  have c : readC p s i = readD p s i := if_neg (fun h => n h.2)
  have v : readD p s i = showBit p s.I i := (if_neg (by omega : ¬i+s.r<s.h)).trans
    (active_edges p s.I b a).1
  have y := (settled p s b (Or.inl a)).1
  unfold suffixMoves
  rw [c,v,y,live_score p s (Or.inl a)]
  exact ⟨keep_right (Or.inl a) m.1 rfl g,keep_right (Or.inl a) m.2 rfl g⟩

def clearing_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → i+s.r < s.h → suffixMoves p s i

theorem clearing : clearing_stmt := by
  intro d p s i b f
  have e := idle_below s.head b (Or.inl (by omega))
  have h := s.head.le
  have k : d+1 < clock d s.k := by unfold clock; omega
  have t : ¬exposed s := by unfold exposed; omega
  have a : ¬active s i := by simp [active,e,raised,show ¬clock d s.k < s.r by omega]
  have g : (now s).C i := Or.inr (Or.inl f)
  have u : (now s).D i := Or.inr f
  have w : readC p s i = readD p s i := if_neg (fun j => t j.1)
  have v : readD p s i = score p i (idle p s) := if_pos f
  have l : localScore p s i = score p i (idle p s) := by
    unfold localScore principal
    rw [if_neg a]
  unfold suffixMoves
  rw [w,v,l,after,if_neg t]
  by_cases z : i+1+s.r < s.h
  · have next : Bit d (i+1) := ⟨by omega,by omega⟩
    have order := smaller_score p b next (by omega) (x:=idle p s)
      (by linarith only [(idle_ok p s).1])
    have y : readD p s (i+1) = score p (i+1) (idle p s) := if_pos z
    rw [y]
    have n : i+(s.r+1) < s.h := by omega
    exact ⟨keep_right g (Or.inr (Or.inl n)) rfl order.le,keep_right u (Or.inr n) rfl order.le⟩
  have y : readD p s (i+1) = root p s.I := by
    unfold readD
    rw [if_neg z]
    exact uncluttered p s.head (by omega) (by omega) (Or.inl (by omega))
  rw [y]
  have l' : score p i (idle p s) < root p s.I := by
    linarith only [(idle_score p s b).2,(sizes b).1]
  constructor
  · exact turn_left g (by simp [acts,e]; omega) rfl l'
  exact turn_left u (by simp [acts,e]; omega) rfl l'

def skipped_bit_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → s.I i = false →
    s.h ≤ i+s.r → ¬active s i → suffixMoves p s i

theorem skipped_bit : skipped_bit_stmt := by
  intro d p s i b e f a
  have t : ¬(i=s.k ∧ clock d s.k < s.r) := fun h => a (Or.inr h)
  have u : ¬(now s).C i ∧ ¬(now s).D i := by simp [now,acts,e]; omega
  have w : ¬(after s).C i ∧ ¬(after s).D i := by
    by_cases j : exposed s
    · have l := (first_gap s b e).1
      have y : i ≠ s.k := fun v => t ⟨v,by unfold exposed at j; omega⟩
      have g : incoming s i ≠ true := by
        intro f'
        rcases (new_word s i).1 f' with r|⟨r,_⟩
        · exact y r
        exact Bool.false_ne_true (e.symm.trans r)
      rw [after,if_pos j]
      simp [fresh,acts,g,not_lt.mpr l]
    rw [after,if_neg j]
    simp [acts,e]
    omega
  have m : ¬(exposed s ∧ i=s.k) := by unfold exposed; omega
  have z := inactive_edges p s.I b e
  have n := z.2.2 (idle_ok p s).1 (idle_ok p s).2.2
  have l : readD p s i = suf p s.I (i+1) := by rw [readD,if_neg f.not_gt,z.1]
  have r : readD p s (i+1) = suf p s.I (i+1) := if_neg (by omega)
  have c : readC p s i = readD p s i := if_neg m
  unfold suffixMoves localScore principal
  rw [c,l,r,if_neg a]
  exact ⟨keep_left u.1 w.1 rfl n.le,keep_left u.2 w.2 rfl le_rfl⟩

def new_signal_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), raised s → suffixMoves p s s.k

theorem new_signal : new_signal_stmt := by
  intro d p s a
  have j := s.gap.unset
  have b := s.gap.bit
  have h := s.head.le
  have c : d < clock d s.k := by unfold clock; omega
  have y : clock d s.k < s.r := a
  have g := inactive_edges p s.I b j
  have l : readD p s s.k = suf p s.I (s.k+1) := by rw [readD,if_neg (by omega),g.1]
  have r : readD p s (s.k+1) = suf p s.I (s.k+1) := if_neg (by omega)
  have v : suf p s.I (s.k+1) < showBit p s.I s.k := by
    linarith only [(gain p s.I b).1,show 0 < unitAt d s.k from (geom _).1]
  have o : ¬(now s).D s.k := by simp [now,acts,j]; omega
  have s' := live_score p s (i:=s.k) (Or.inr ⟨rfl,a⟩)
  unfold suffixMoves
  rw [s',l,r]
  by_cases e : exposed s
  · have f := (new_word s s.k).2 (Or.inl rfl)
    have u : (now s).C s.k := Or.inr (Or.inr ⟨rfl,e⟩)
    rw [readC,if_pos ⟨e,rfl⟩,after,if_pos e]
    exact ⟨keep_right u (Or.inl f) rfl v.le,turn_right o (Or.inl f) rfl v⟩
  have n : ¬(now s).C s.k := by unfold exposed at e; simp [now,acts,j]; omega
  rw [readC,if_neg (fun u => e u.1),l,after,if_neg e]
  exact ⟨turn_right n (Or.inr (Or.inr ⟨rfl,by omega⟩)) rfl v,
    keep_left o (by simp [acts,j]; omega) rfl le_rfl⟩

def suffix_readout_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → suffixMoves p s i

theorem suffix_readout : suffix_readout_stmt := by
  intro d p s i b
  cases e : s.I i with
  | true => exact stored_bit p s b e
  | false =>
    by_cases h : i+s.r < s.h
    · exact clearing p s b h
    by_cases t : active s i
    · rcases t with g|⟨rfl,g⟩
      · exact absurd g (by simp [e])
      exact new_signal p s g
    exact skipped_bit p s b e (by omega) t

/-! ## Which clocks transmit and which reset -/

def passes {d} (s : Stage d) (i : ℕ) := ¬exposed s ∨ incoming s i = true

def exposed_late_stmt : Prop :=
  ∀ {d} (s : Stage d), exposed s → s.h < s.r ∧ raised s

theorem exposed_late : exposed_late_stmt := by
  intro d s e
  have h := s.head.le
  unfold exposed clock at e
  unfold raised clock
  omega

def entering_stmt : Prop :=
  ∀ {d} (s : Stage d) {i}, exposed s → incoming s i = true →
    active s i ∧ (s.I i = true ∨ clock d i ≤ s.r) ∧ s.k ≤ i

theorem entering : entering_stmt := by
  intro d s i h e
  rcases (new_word s i).1 e with a|⟨a,b⟩
  · subst i
    have z := (exposed_late s h).2
    exact ⟨Or.inr ⟨rfl,z⟩,Or.inr (le_of_lt z),le_rfl⟩
  exact ⟨Or.inl a,Or.inl a,b.le⟩

def transmitting_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → passes s i →
    reset p (display p s) ≤ principal p s i

theorem transmitting : transmitting_stmt := by
  intro d p s i b a
  by_cases h : exposed s
  · have t := a.resolve_left (not_not.mpr h)
    obtain ⟨u,_,l⟩ := entering s h t
    have g := (active_edges p (incoming s) b t).2.2.1
    unfold incoming at g
    rw [new_root p s.gap,same_upper p s.I _ _ l b.2] at g
    rw [display,if_pos h,(closed p s b u).1]
    have w := (display_ok p s).1
    rw [display,if_pos h] at w
    exact ((reset_margin p w).2.2.trans g).le
  rw [display,if_neg h]
  have g := (reset_margin p (root_window p s.I)).2.2.le
  by_cases t : active s i
  · rw [(closed p s b t).1]
    exact g.trans (closed p s b t).2.2.2.le
  rw [principal,if_neg t,idle]
  split
  · exact g
  exact le_rfl

def resetting_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → ¬passes s i →
    principal p s i < display p s-2*tiny d

theorem resetting : resetting_stmt := by
  intro d p s i b a
  have h : exposed s := of_not_not (fun e => a (Or.inl e))
  have n : ¬(i=s.k ∨ high s i) := fun e => a (Or.inr ((new_word s i).2 e))
  rw [display,if_pos h]
  have g := old_is_below p s.I s.gap.bit s.gap.unset
  by_cases v : active s i
  · rw [(closed p s b v).1]
    rcases v with t|⟨t,_⟩
    · have f : ¬s.k < i := fun e => n (Or.inr ⟨t,e⟩)
      have z : i ≠ s.k := fun e => n (Or.inl e)
      exact g.2 b (by omega) t
    exact absurd (Or.inl t) n
  rw [principal,if_neg v]
  exact (idle_ok p s).2.2.trans_lt g.1

def clock_next_stmt : Prop :=
  ∀ {d} (s : Stage d) {i j}, Bit (clock d i) j →
    ((after s).T i j ↔ passes s i ∧ (s.I i = true ∨ j ≤ s.r+1))

theorem clock_next : clock_next_stmt := by
  intro d s i j g
  by_cases e : exposed s
  · rw [after,if_pos e]
    have a := g.1
    simp only [fresh,acts,passes,e,not_true_eq_false,false_or,show ¬j ≤ 0 by omega,
      or_false]
    constructor
    · intro h
      refine ⟨h,?_⟩
      rcases (entering s e h).2.1 with h'|h'
      · exact Or.inl h'
      exact Or.inr (g.2.trans (by omega))
    exact And.left
  rw [after,if_neg e]
  simp [acts,passes,e]

def clock_switch_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i j}, Bit d i → Bit (clock d i) j →
    Move ((now s).T i j) ((after s).T i j) (readT p s i j)
      (offer p (display p s) j) (readT p s i (j-1))

theorem clock_switch : clock_switch_stmt := by
  intro d p s i j b a
  have l := a.1
  have k : j ≤ clock d d := a.2.trans (by have := b.2; unfold clock; omega)
  have x := (display_ok p s).1
  obtain ⟨u,g,_⟩ := gate_margins p b x l k
  have o : offer p (display p s) j < reset p (display p s) := by
    linarith only [g,(rates p b).2.2.2.2.1]
  have m := clock_next s a
  unfold readT
  by_cases e : s.I i = true ∨ j-1 ≤ s.r
  · rw [if_pos e]
    have v : s.I i = true ∨ j ≤ s.r+1 := e.imp_right (fun _ => by omega)
    by_cases t : passes s i
    · have n := m.2 ⟨t,v⟩
      have y := o.trans_le (transmitting p s b t)
      by_cases c : s.I i = true ∨ j ≤ s.r
      · rw [if_pos c]
        exact keep_right c n rfl y.le
      rw [if_neg c]
      exact turn_right c n rfl y
    have n : ¬(after s).T i j := fun h => t (m.mp h).1
    have y : principal p s i < offer p (display p s) j := by
      linarith only [u,resetting p s b t,(sizes b).1]
    by_cases c : s.I i = true ∨ j ≤ s.r
    · rw [if_pos c]
      exact turn_left c n rfl y
    rw [if_neg c]
    exact keep_left c n rfl y.le
  have c : ¬(s.I i = true ∨ j ≤ s.r) := fun q => e (q.imp_right (fun _ => by omega))
  have t : ¬(after s).T i j := fun q => e ((m.1 q).2.imp_right (fun _ => by omega))
  rw [if_neg e,if_neg c]
  exact keep_left c t rfl ((offer_rise p (by linarith only [x.1]) (by omega)).le)

def switchAB {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  Move ((now s).A i) ((after s).A i) (readA p s i) (readD p s 1) (input p s i) ∧
  Move ((now s).B i) ((after s).B i) (principal p s i) (reset p (display p s)) (readA p s i)

def active_actions_stmt : Prop :=
  ∀ {d} (s : Stage d) {i}, active s i →
    (now s).A i ∧ (after s).A i ∧ (now s).B i ∧ ((after s).B i ↔ passes s i)

theorem active_actions : active_actions_stmt := by
  intro d s i a
  have b : s.I i = true ∨ s.h < s.r := by
    rcases a with e | ⟨_,e⟩
    · exact Or.inl e
    have := s.head.le
    unfold raised clock at e
    exact Or.inr (by omega)
  refine ⟨a.imp_right Or.inr,?_,b,?_⟩
  · unfold after
    split
    · exact Or.inr (Or.inl s.gap.bit.1)
    rcases a with e|⟨e,t⟩
    · exact Or.inl e
    exact Or.inr (Or.inr ⟨e,lt_trans t (Nat.lt_succ_self _)⟩)
  by_cases e : exposed s
  · rw [after,if_pos e]
    simp [fresh,acts,passes,e]
  have m : (after s).B i := by
    rw [after,if_neg e]
    exact b.imp_right (fun _ => by omega)
  exact iff_of_true m (Or.inl e)

def active_switch_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → active s i → switchAB p s i

theorem active_switch : active_switch_stmt := by
  intro d p s i b a
  obtain ⟨r,w,z,n⟩ := active_actions s a
  obtain ⟨c,g,v,u⟩ := closed p s b a
  have o : readA p s i = principal p s i := v.trans c.symm
  refine ⟨keep_right r w (v.trans g.symm) ?_,?_⟩
  · rw [g]
    exact (y_bounds p s).1.trans u.le
  by_cases t : passes s i
  · exact keep_right z (n.2 t) o.symm (o.symm ▸ transmitting p s b t)
  have y : readA p s i < reset p (display p s) := by
    have x := (display_ok p s).1
    have m := (reset_margin p x).1
    have f : offer p (display p s) 1 < reset p (display p s) :=
      offer_rise p (by linarith only [x.1]) (by omega)
    linarith only [m,f,resetting p s b t,o,(sizes b).1]
  exact turn_left z (mt n.mp t) o.symm y

def wait_actions_stmt : Prop :=
  ∀ {d} (s : Stage d) {i}, advancing s i →
    ((now s).A i ↔ s.r<s.h) ∧ ((now s).B i ↔ s.h<s.r) ∧
    ((after s).A i ↔ s.r+1<s.h ∨ exposed s) ∧ ((after s).B i ↔ s.h ≤ s.r ∧ ¬exposed s)

theorem wait_actions : wait_actions_stmt := by
  intro d s i a
  have f := a.1
  have z : i=s.k → s.r < clock d s.k := by intro h; rw [←h]; exact a.2
  have n : ¬(i=s.k ∧ clock d s.k < s.r) := fun h => (z h.1).not_gt h.2
  have m : ¬(i=s.k ∧ clock d s.k < s.r+1) := fun h => (z h.1).not_ge (Nat.le_of_lt_succ h.2)
  refine ⟨by simp [now,acts,f,n],by simp [now,acts,f],?_⟩
  by_cases e : exposed s
  · have c : incoming s i ≠ true := by
      intro h
      have t := (entering s e h).1
      rcases t with g|g
      · exact Bool.false_ne_true (f.symm.trans g)
      exact n g
    rw [after,if_pos e]
    simp [fresh,acts,c,e,show 0<s.k from s.gap.bit.1]
  rw [after,if_neg e]
  simp [acts,e,f,m]
  omega

def wait_switch_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → advancing s i → switchAB p s i

theorem wait_switch : wait_switch_stmt := by
  intro d p s i b a
  obtain ⟨g,w,z,n⟩ := wait_actions s a
  obtain ⟨l,u⟩ := waiting_bounds p s b a
  have y := y_bounds p s
  have r : principal p s i = idle p s := if_neg (inactive_here s b a)
  by_cases e : exposed s
  · have t := (exposed_late s e).1
    have c := g.not.2 t.not_gt
    have m : readD p s 1 = root p s.I := y.2.2 (by omega)
    have o : readA p s i = root p s.I := by rw [readA,if_neg c,m]
    have q : root p s.I < input p s i := by
      rw [display,if_pos e] at l
      exact (old_is_below p s.I s.gap.bit s.gap.unset).1.trans l
    rw [idle,if_pos t] at r
    refine ⟨turn_right c (z.2 (Or.inr e)) (o.trans m.symm) (m.trans_lt q),?_⟩
    exact turn_left (w.2 t) (fun h => (n.1 h).2 e) (r.trans o.symm) (o.trans_lt (q.trans u))
  have m : display p s = root p s.I := if_neg e
  have v := (reset_margin p (root_window p s.I)).2.2
  rw [m] at l u
  have t := fun h : s.h ≤ s.r+1 => y.2.2 (show s.h ≤ 1+s.r by omega)
  by_cases h : s.r < s.h
  · have c := g.2 h
    have o : readA p s i = input p s i := if_pos c
    have k : ¬(after s).B i := fun q => h.not_ge (n.1 q).1
    rw [idle,if_neg h.not_gt] at r
    refine ⟨?_,keep_left (w.not.2 h.not_gt) k (by rw [r,m]) (by rw [m,o]; exact u.le)⟩
    by_cases f : s.r+1 < s.h
    · exact keep_right c (z.2 (Or.inl f)) o ((y.2.1 (by omega)).trans l).le
    exact turn_left c (fun q => (z.1 q).elim f e) o (by rw [t (by omega)]; exact u.trans v)
  have c := g.not.2 h
  have o : readA p s i = readD p s 1 := if_neg c
  have q : readA p s i = root p s.I := o.trans (t (by omega))
  refine ⟨keep_left c (fun j => (z.1 j).elim (by omega) e) o
    (by rw [t (by omega)]; exact (u.trans v).le),?_⟩
  have f := n.2 ⟨not_lt.mp h,e⟩
  by_cases k : s.h < s.r
  · rw [idle,if_pos k] at r
    exact keep_right (w.2 k) f (r.trans q.symm) (by rw [q,m]; exact v.le)
  rw [idle,if_neg k] at r
  exact turn_right (w.not.2 k) f (by rw [r,m]) (by rw [m,q]; exact v)

def trigger_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), s.r=clock d s.k → switchAB p s s.k

theorem trigger : trigger_stmt := by
  intro d p s e
  have b := s.gap.bit
  have u := s.gap.unset
  have t := s.head.le
  have l : d+1 < clock d s.k := by unfold clock; omega
  have h : s.h < s.r := by omega
  have f : ¬exposed s := by unfold exposed; omega
  have a : ¬active s s.k := by simp [active,u,raised,e]
  have g : ¬(now s).A s.k := by simp [now,acts,u,e]; omega
  have z : (after s).A s.k ∧ (after s).B s.k := by
    rw [after,if_neg f]
    exact ⟨Or.inr (Or.inr ⟨rfl,by omega⟩),Or.inr (by omega)⟩
  have y := (y_bounds p s).2.2 (by omega)
  have v : principal p s s.k = root p s.I := by rw [principal,if_neg a,idle,if_pos h]
  have r : readA p s s.k = root p s.I := by rw [readA,if_neg g,y]
  have m : root p s.I < upper p s.I s.k := by
    linarith only [(old_is_below p s.I b u).1,(sizes b).1,(gain p s.I b).2.1]
  have n : readD p s 1 < input p s s.k := by
    unfold input readT
    rw [y,if_pos (Or.inr e.ge),v,readD,if_neg (by omega)]
    exact blend_gain p b m
  refine ⟨turn_right g z.1 (if_neg g) n,keep_right (Or.inr h) z.2 (v.trans r.symm) ?_⟩
  rw [r,display,if_neg f]
  exact (reset_margin p (root_window p s.I)).2.2.le

def both_moves_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → switchAB p s i

theorem both_moves : both_moves_stmt := by
  intro d p s i b
  rcases stage_cases s b with a|a|⟨v,e⟩
  · exact active_switch p s b a
  · exact wait_switch p s b a
  subst i
  exact trigger p s e

/-! ## Prefix comparisons

The value at position one can change before the root. For a while the
old least significant one still cuts off that new value.
-/

def Wmove {d} (p : Coins d) (s : Stage d) (i : ℕ) :=
  Move ((now s).W i) ((after s).W i) (readW p s i) (readW p s (i-1)) (localScore p s i)

def lead_choices_stmt : Prop :=
  ∀ {d} (s : Stage d) i,
    (now s).W i = chooseW (if exposed s then s.k else s.h) i ∧
    (after s).W i = chooseW (if raised s then s.k else s.h) i

theorem lead_choices : lead_choices_stmt := by
  intro d s i
  refine ⟨?_,?_⟩
  · by_cases e : exposed s
    · rw [if_pos e]
      unfold exposed at e
      simp only [now,acts,if_pos e]
    rw [if_neg e]
    unfold exposed at e
    simp only [now,acts,if_neg e]
  by_cases e : exposed s
  · rw [after,if_pos e,if_pos (exposed_late s e).2]
    simp [fresh,acts]
  rw [after,if_neg e]
  have l : clock d s.k + 2 ≤ s.r+1 ↔ raised s := by unfold raised; omega
  simp only [acts,l]

def carry_score_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), raised s →
    localScore p s s.k = showBit p s.I s.k ∧ root p s.I < localScore p s s.k

theorem carry_score : carry_score_stmt := by
  intro d p s a
  have g := live_score p s (i:=s.k) (Or.inr ⟨rfl,a⟩)
  exact ⟨g,by linarith only [g,(old_is_below p s.I s.gap.bit s.gap.unset).1,
    (sizes s.gap.bit).1]⟩

def head_score_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), 0 < s.h →
    localScore p s s.h = root p s.I ∧ p.Z < root p s.I

theorem head_score : head_score_stmt := by
  intro d p s a
  have g := live_score p s (i:=s.h) (Or.inl (s.head.set a))
  obtain ⟨l,u⟩ := (head_value p s.head).2 a
  exact ⟨g.trans l,by linarith only [u,show 0 < unitAt d s.h from (geom _).1]⟩

def cold_score_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → ¬active s i →
    localScore p s i = score p i (idle p s) ∧ localScore p s i < root p s.I

theorem cold_score : cold_score_stmt := by
  intro d p s i b a
  unfold localScore principal
  rw [if_neg a]
  exact ⟨rfl,by linarith only [(idle_score p s b).2,(sizes b).1]⟩

def first_head_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), s.h=1 → localScore p s 1 = root p s.I

theorem first_head : first_head_stmt := by
  intro d p s a
  rw [←a]
  exact (head_score p s (by omega)).1

def first_carried_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), s.k=1 → raised s →
    localScore p s 1 = showBit p s.I s.k ∧ root p s.I < localScore p s 1

theorem first_carried : first_carried_stmt := by
  intro d p s a e
  rw [←a]
  exact carry_score p s e

def first_idle_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), 1 < s.h → ¬raised s →
    localScore p s 1 = score p 1 (idle p s) ∧ p.Z < localScore p s 1 ∧
    localScore p s 1 < root p s.I

theorem first_idle : first_idle_stmt := by
  intro d p s e n
  have b : Bit d 1 := ⟨le_rfl,p.positive⟩
  have t := idle_below s.head b (Or.inl e)
  have a := cold_score p s b (by simp [active,n,t])
  refine ⟨a.1,?_,a.2⟩
  have g := ((head_value p s.head).2 (by omega)).2
  have v := sizes b
  linarith only [a.1,g,(idle_score p s b).1,apart e s.head.le,v.1,v.2.1]

def small_k_stmt : Prop := ∀ {d} (s : Stage d), s.h ≠ 1 → s.k=1

theorem small_k : small_k_stmt := by
  intro d s e
  rcases first_or_empty s.head s.gap with t|t
  · exact t.1
  exact absurd t.2 e

def below_head_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, 1 ≤ i → i < s.h → readW p s i = localScore p s 1

theorem below_head : below_head_stmt := by
  intro d p s i a b
  rw [readW,if_neg (by omega)]
  by_cases h : exposed s
  · have l := small_k s (by omega)
    rw [if_pos ⟨h,by omega⟩]
    exact ((first_carried p s l (exposed_late s h).2).1).symm
  rw [if_neg (fun q => h q.1),if_neg (by omega),if_pos b]

def past_head_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, 1 ≤ i → s.h ≤ i →
    readW p s i = if exposed s ∧ s.k ≤ i then showBit p s.I s.k else root p s.I

theorem past_head : past_head_stmt := by
  intro d p s i a b
  rw [readW,if_neg (by omega),if_neg b.not_gt]
  by_cases h : s.h=0
  · rw [if_pos h,(head_value p s.head).1 h]
  rw [if_neg h]

def first_value_stmt : Prop := ∀ {d} (p : Coins d) (s : Stage d),
  (now s).W 1 → readW p s 1 = localScore p s 1

theorem first_value : first_value_stmt := by
  intro d p s q
  by_cases e : 1 < s.h
  · exact below_head p s le_rfl e
  rw [past_head p s le_rfl (by omega)]
  split
  next h =>
    have u := s.gap.bit.1
    exact ((first_carried p s (by omega) (exposed_late s h.1).2).1).symm
  next h =>
    have g : 0 < s.h := by
      by_contra! v
      have r : s.k=1 := small_k s (by omega)
      have a : ¬exposed s := fun t => h ⟨t,r.le⟩
      rw [(lead_choices s 1).1,if_neg a] at q
      exact (not_lt.mpr v) q.1
    exact (first_head p s (by omega)).symm

def first_prefix_stmt : Prop := ∀ {d} (p : Coins d) (s : Stage d), Wmove p s 1

theorem first_prefix : first_prefix_stmt := by
  intro d p s
  have u := s.gap.bit.1
  have a := lead_choices s 1
  have z : readW p s (1-1) = p.Z := if_pos rfl
  unfold Wmove
  rw [z]
  by_cases h : s.h=0
  · have k := small_k s (by omega)
    have y := (head_value p s.head).1 h
    by_cases t : raised s
    · have f : (after s).W 1 := by rw [a.2,if_pos t]; exact ⟨u,Or.inl rfl⟩
      have l : p.Z < localScore p s 1 := y.symm.trans_lt (first_carried p s k t).2
      by_cases n : (now s).W 1
      · exact keep_right n f (first_value p s n) l.le
      have e : ¬exposed s := fun v => n (by rw [a.1,if_pos v]; exact ⟨u,Or.inl rfl⟩)
      exact turn_right n f (by simp [readW,e,h]) l
    have e : ¬exposed s := fun v => t (exposed_late s v).2
    have b : Bit d 1 := ⟨le_rfl,p.positive⟩
    have g := idle_below s.head b (Or.inr h)
    have v := (cold_score p s b (by simp [active,g,t])).2
    exact keep_left (by rw [a.1,if_neg e]; simp [chooseW,h])
      (by rw [a.2,if_neg t]; simp [chooseW,h]) (by simp [readW,e,h]) (v.le.trans_eq y)
  have g : 0 < s.h := by omega
  have n : (now s).W 1 := by rw [a.1]; exact ⟨by split <;> omega,Or.inl rfl⟩
  have f : (after s).W 1 := by rw [a.2]; exact ⟨by split <;> omega,Or.inl rfl⟩
  refine keep_right n f (first_value p s n) ?_
  have v := (head_score p s g).2
  by_cases e : s.h=1
  · rw [first_head p s e]
    exact v.le
  by_cases t : raised s
  · exact (v.trans (first_carried p s (small_k s e) t).2).le
  exact (first_idle p s (by omega) t).2.1.le

def lead_before_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → 1 < i → i < s.h → Wmove p s i

theorem lead_before : lead_before_stmt := by
  intro d p s i b v h
  have k := small_k s (by omega)
  have m := idle_below s.head b (Or.inl h)
  have c := cold_score p s b (by simp [active,m,show i≠s.k by omega])
  have a : localScore p s i ≤ localScore p s 1 := by
    by_cases e : raised s
    · exact (c.2.trans (first_carried p s k e).2).le
    rw [c.1,(first_idle p s (by omega) e).1]
    exact (smaller_score p ⟨le_rfl,p.positive⟩ b v
      (by linarith only [(idle_ok p s).1])).le
  have x := below_head p s (i:=i-1) (by omega) (by omega)
  have z := (below_head p s b.1 h).trans x.symm
  have g := lead_choices s i
  unfold Wmove
  rw [g.1,g.2]
  apply keep_left _ _ z (a.trans_eq x.symm)
  · unfold chooseW; split <;> omega
  unfold chooseW; split <;> omega

def lead_at_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), 1 < s.h → Wmove p s s.h

theorem lead_at : lead_at_stmt := by
  intro d p s a
  have k := small_k s (by omega)
  have g := lead_choices s s.h
  have v := (head_score p s (by omega)).1
  have x := below_head p s (i:=s.h-1) (by omega) (by omega)
  have w := past_head p s (i:=s.h) (by omega) le_rfl
  have q : chooseW s.h s.h := ⟨by omega,Or.inr rfl⟩
  have n : ¬chooseW s.k s.h := by unfold chooseW; omega
  unfold Wmove
  rw [g.1,g.2,x,v,w]
  by_cases e : exposed s
  · have t := (exposed_late s e).2
    obtain ⟨f,l⟩ := first_carried p s k t
    rw [if_pos e,if_pos t,if_pos ⟨e,by omega⟩]
    exact keep_left n n f.symm l.le
  rw [if_neg e,if_neg (show ¬(exposed s ∧ s.k ≤ s.h) from fun r => e r.1)]
  by_cases y : raised s
  · rw [if_pos y]
    exact turn_left q n rfl (first_carried p s k y).2
  rw [if_neg y]
  exact keep_right q q rfl (first_idle p s a y).2.2.le

def lead_incoming_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), 1 < s.k → Wmove p s s.k

theorem lead_incoming : lead_incoming_stmt := by
  intro d p s a
  have v := first_or_empty s.head s.gap
  have h : s.h=1 := by omega
  have g := lead_choices s s.k
  have q : chooseW s.k s.k := ⟨by omega,Or.inr rfl⟩
  have n : ¬chooseW s.h s.k := by unfold chooseW; omega
  have x := past_head p s (i:=s.k-1) (by omega) (by omega)
  have w := past_head p s (i:=s.k) (by omega) (by omega)
  rw [if_neg (by omega : ¬(exposed s ∧ s.k ≤ s.k-1))] at x
  unfold Wmove
  rw [g.1,g.2,x,w]
  by_cases e : exposed s
  · have t := (exposed_late s e).2
    rw [if_pos e,if_pos t,if_pos ⟨e,le_rfl⟩]
    exact keep_right q q (carry_score p s t).1.symm (carry_score p s t).2.le
  rw [if_neg e,if_neg (show ¬(exposed s ∧ s.k ≤ s.k) from fun r => e r.1)]
  by_cases t : raised s
  · rw [if_pos t]
    exact turn_right n q rfl (carry_score p s t).2
  rw [if_neg t]
  have r := s.gap.unset
  exact keep_left n n rfl (cold_score p s s.gap.bit (by simp [active,r,t])).2.le

def lead_beyond_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → 1 < i → s.h < i → i ≠ s.k → Wmove p s i

theorem lead_beyond : lead_beyond_stmt := by
  intro d p s i b a h f
  have o := past_head p s b.1 h.le
  have y := past_head p s (i:=i-1) (by omega) (by omega)
  have t : readW p s i = readW p s (i-1) := by
    rw [o,y]
    simp only [show s.k ≤ i ↔ s.k ≤ i-1 by omega]
  have v : root p s.I ≤ readW p s (i-1) := by
    rw [y]
    split
    · linarith only [(old_is_below p s.I s.gap.bit s.gap.unset).1,(sizes b).1]
    exact le_rfl
  have m : localScore p s i ≤ root p s.I := by
    cases z : s.I i with
    | false => exact (cold_score p s b (by simp [active,z,f])).2.le
    | true =>
      rw [live_score p s (Or.inl z)]
      exact (active_edges p s.I b z).2.1
  have g := lead_choices s i
  unfold Wmove
  rw [g.1,g.2]
  apply keep_left _ _ t (m.trans v)
  · unfold chooseW; split <;> omega
  unfold chooseW; split <;> omega

def prefix_readout_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d) {i}, Bit d i → Wmove p s i

theorem prefix_readout : prefix_readout_stmt := by
  intro d p s i b
  have t := b.1
  by_cases f : i=1
  · subst i
    exact first_prefix p s
  by_cases e : i=s.k
  · subst i
    exact lead_incoming p s (by omega)
  rcases lt_trichotomy i s.h with a|a|a
  · exact lead_before p s b (by omega) a
  · subst i
    exact lead_at p s (by omega)
  exact lead_beyond p s b (by omega) a e

def all_comparisons_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Stage d), Step p (now s) (after s) (solution p s)

theorem all_comparisons : all_comparisons_stmt := by
  intro d p s
  have t := s.head.le
  constructor
  · change readD p s (d+1) = p.Z
    rw [readD,if_neg (by omega),suf_exit]
  · simp [solution,readW]
  · exact display_alias p s
  · rfl
  · intro i _
    exact if_pos (Or.inr (Nat.zero_le _))
  · intro i h
    exact (both_moves p s h).2
  · intro i h
    exact (both_moves p s h).1
  · intro i h
    exact (suffix_readout p s h).1
  · intro i h
    exact (suffix_readout p s h).2
  · intro i h
    exact prefix_readout p s h
  intro i j b e
  exact clock_switch p s b e

/-! ## Complete rounds and concatenation -/

def strict_change_stmt : Prop :=
  ∀ {d} (s : Stage d), ThereIsChange d (now s) (after s)

theorem strict_change : strict_change_stmt := by
  intro d s
  have u := s.gap.unset
  have c := s.bound
  have b := s.head.le
  have k : d+1 < clock d s.k := by unfold clock; omega
  refine ⟨s.k,s.gap.bit,?_⟩
  by_cases e : exposed s
  · have f := (new_word s s.k).2 (Or.inl rfl)
    have a := (exposed_late s e).1
    have n : ¬(now s).D s.k := by simp [now,acts,u]; omega
    have v : (after s).D s.k := by rw [after,if_pos e]; exact Or.inl f
    exact Or.inr (Or.inr (Or.inr (Or.inl (fun t => n (t.mpr v)))))
  rw [after,if_neg e]
  unfold now
  unfold exposed at e
  by_cases f : s.r < clock d s.k
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s.r+1,⟨by omega,f⟩,?_⟩))))
    simp [acts,u]
  by_cases h : s.r = clock d s.k
  · refine Or.inr (Or.inl ?_)
    simp [acts,u]
    omega
  refine Or.inr (Or.inr (Or.inl ?_))
  simp [acts,u]
  omega

def one_round_stmt : Prop := ∀ {d} (s : Stage d), Round d (now s) (after s)

theorem one_round : one_round_stmt := by
  intro d s
  exact ⟨strict_change s,fun p => ⟨solution p s,all_comparisons p s⟩⟩

/-- A single sequence of policies valid for every allowed perturbation. -/
inductive Run (d : ℕ) : Policy → Policy → ℕ → Prop
  | done (q) : Run d q q 0
  | more {q q' w n} : Round d q q' → Run d q' w n → Run d q w (n+1)

def join_runs_stmt : Prop :=
  ∀ {d q r s n m}, Run d q r n → Run d r s m → Run d q s (n+m)

theorem join_runs : join_runs_stmt := by
  intro d q r s n m u v
  induction u with
  | done => rwa [Nat.zero_add]
  | @more a b w i t _ ih =>
    rw [show i+1+m=i+m+1 by omega]
    exact Run.more t (ih v)

def rest_of_word_stmt : Prop :=
  ∀ {d I h k}, Head d I h → Gap d I k → ∀ r, r ≤ clock d k + 2 →
    Run d (acts d I h k r) (fresh d (flipAt I k) k) (clock d k + 3 - r)

theorem rest_of_word : rest_of_word_stmt := by
  intro d I h k a b r e
  generalize f : clock d k+3-r = n
  induction n generalizing r with
  | zero => omega
  | succ i ih =>
    let s : Stage d := ⟨I,h,k,r,a,b,e⟩
    refine Run.more (one_round s) ?_
    unfold after
    split
    next v =>
      change clock d k+2 ≤ r at v
      rw [show i=0 by omega]
      exact Run.done _
    next v =>
      change ¬clock d k+2 ≤ r at v
      exact ih (r+1) (by omega) (by omega)

def one_word_stmt : Prop :=
  ∀ {d I h k}, Head d I h → Gap d I k →
    Run d (fresh d I h) (fresh d (flipAt I k) k) (d+4*k+11)

theorem one_word : one_word_stmt := by
  intro d I h k a b
  have f := rest_of_word a b 0 (Nat.zero_le _)
  rw [age_zero] at f
  exact f

def number (I : Word) : ℕ → ℕ
  | 0 => 0
  | d+1 => number I d + if I (d+1) then 2^d else 0

def weight (I : Word) : ℕ → ℕ
  | 0 => 0
  | d+1 => weight I d + if I (d+1) then 1 else 0

def Full (d : ℕ) (I : Word) := ∀ {i}, Bit d i → I i = true
def Empty (d : ℕ) (I : Word) := ∀ {i}, Bit d i → I i = false

def num_cap_stmt : Prop := ∀ I d, number I d + 1 ≤ 2^d

theorem num_cap : num_cap_stmt := by
  intro I d
  induction d with
  | zero => simp [number]
  | succ d ih =>
    rw [number,pow_succ]
    split <;> omega

def all_set_stmt : Prop := ∀ {I d}, Full d I → number I d+1=2^d ∧ weight I d=d

theorem all_set : all_set_stmt := by
  intro I d h
  induction d with
  | zero => simp [number,weight]
  | succ d ih =>
    have x := h (i:=d+1) ⟨by omega,le_rfl⟩
    obtain ⟨l,u⟩ := ih (fun b => h ⟨b.1,Nat.le.step b.2⟩)
    rw [number,weight,if_pos x,if_pos x,pow_succ]
    omega

def all_clear_stmt : Prop := ∀ {I d}, Empty d I → number I d=0 ∧ weight I d=0

theorem all_clear : all_clear_stmt := by
  intro I d h
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    have x := h (i:=d+1) ⟨by omega,le_rfl⟩
    obtain ⟨l,u⟩ := ih (fun b => h ⟨b.1,Nat.le.step b.2⟩)
    simp [number,weight,l,u,x]

def carry_stmt : Prop :=
  ∀ {d I k}, Gap d I k → number (flipAt I k) d = number I d+1 ∧
    weight (flipAt I k) d + k = weight I d+2

theorem carry : carry_stmt := by
  intro d I k a
  induction d with
  | zero => have := a.bit; unfold Bit at this; omega
  | succ d ih =>
    have h := a.bit.2
    by_cases e : k=d+1
    · subst k
      have l : Full d I := fun b => a.lower ⟨b.1,Nat.le.step b.2⟩
        (Nat.lt_succ_of_le b.2)
      have r : Empty d (flipAt I (d+1)) := by
        intro i b
        exact if_pos (Nat.lt_succ_of_le b.2)
      have j := all_set l
      have f := all_clear r
      have y : flipAt I (d+1) (d+1) = true := by simp [flipAt]
      simp only [number,weight,y,if_true,a.unset,Bool.false_eq_true,if_false]
      omega
    have m : Gap d I k := ⟨⟨a.bit.1,by omega⟩,a.unset,
      fun b => a.lower ⟨b.1,Nat.le.step b.2⟩⟩
    have o := ih m
    have g : flipAt I k (d+1) = I (d+1) := by rw [flipAt,if_neg (by omega),if_neg (by omega)]
    simp only [number,weight,g]
    omega

def gap_or_full_stmt : Prop := ∀ d I, Full d I ∨ ∃ k, Gap d I k

theorem gap_or_full : gap_or_full_stmt := by
  intro d I
  induction d with
  | zero =>
    left
    intro i b
    unfold Bit at b
    omega
  | succ d ih =>
    rcases ih with q|⟨k,g⟩
    · cases h : I (d+1) with
      | true =>
        left
        intro i b
        have v := b.2
        by_cases e : i=d+1
        · rwa [e]
        exact q ⟨b.1,by omega⟩
      | false => exact Or.inr ⟨d+1,⟨by omega,le_rfl⟩,h,fun b e => q ⟨b.1,by omega⟩⟩
    right
    refine ⟨k,⟨g.bit.1,Nat.le.step g.bit.2⟩,g.unset,?_⟩
    intro i b e
    exact g.lower ⟨b.1,e.le.trans g.bit.2⟩ e

/-- The weight correction makes the price per integer increment constant. -/
def counter_path_stmt : Prop :=
  ∀ {d}, 1 ≤ d → ∀ r I h, Head d I h → number I d+1+r=2^d →
    ∃ J n, Full d J ∧ Run d (fresh d I h) (fresh d J 1) n ∧
      n+4*d=(d+19)*r+4*weight I d

theorem counter_path : counter_path_stmt := by
  intro d t r
  induction r with
  | zero =>
    intro I h a e
    rcases gap_or_full d I with f|⟨k,g⟩
    · have z : Bit d 1 := ⟨le_rfl,t⟩
      have c := a.first z (f z)
      have u := (all_set f).2
      refine ⟨I,0,f,?_,by rw [u]; simp⟩
      rw [show h=1 by omega]
      exact Run.done _
    have m := (carry g).1
    have b := num_cap (flipAt I k) d
    omega
  | succ r ih =>
    intro I h a e
    rcases gap_or_full d I with f|⟨k,g⟩
    · have m := (all_set f).1
      omega
    obtain ⟨m,w⟩ := carry g
    obtain ⟨J,n,l,y,u⟩ := ih (flipAt I k) k (flip_head g) (by omega)
    refine ⟨J,_,l,join_runs (one_word a g) y,?_⟩
    rw [Nat.mul_succ]
    omega

def duration (d : ℕ) := (d+19)*2^d-(5*d+19)
def start (d : ℕ) := fresh d (fun _ => false) 0

def starting_policy_stmt : Prop :=
  ∀ d i, Bit d i → ¬(start d).B i ∧ ¬(start d).A i ∧ ¬(start d).C i ∧
    ¬(start d).D i ∧ ¬(start d).W i ∧ ∀ j, Bit (clock d i) j → ¬(start d).T i j

theorem starting_policy : starting_policy_stmt := by
  intro d i _
  simp [start,fresh,acts,chooseW,Bit]
  intro j
  omega

def reach_full_stmt : Prop :=
  ∀ {d}, 1 ≤ d → ∃ I, Full d I ∧ Run d (start d) (fresh d I 1) (duration d)

theorem reach_full : reach_full_stmt := by
  intro d h
  let I : Word := fun _ => false
  have f : Empty d I := fun _ => rfl
  have a : Head d I 0 := ⟨Nat.zero_le d,by intro; omega,by intro i _; simp [I]⟩
  obtain ⟨x,y⟩ := all_clear f
  have k : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  obtain ⟨J,n,b,v,z⟩ := counter_path h (2^d-1) I 0 a (by omega)
  have e : (d+19)*(2^d-1)+(d+19) = (d+19)*2^d := by
    rw [←Nat.mul_succ]
    exact congrArg (fun x : ℕ => (d+19)*x) (show Nat.succ (2^d-1) = 2^d by omega)
  refine ⟨J,b,?_⟩
  rw [show duration d=n by unfold duration; omega]
  exact v

def duration_bound_stmt : Prop := ∀ {d}, 1 ≤ d → 2^d ≤ duration d

theorem duration_bound : duration_bound_stmt := by
  intro d h
  have k : d+1 ≤ 2^d := by
    induction d with
    | zero => omega
    | succ d ih =>
      rw [pow_succ]
      by_cases e : d=0
      · subst d; decide
      have f := ih (by omega)
      omega
  unfold duration
  rw [Nat.add_mul]
  omega

def allValues {d} (p : Coins d) (I : Word) : Values where
  X := root p I
  Y := root p I
  B := upper p I
  A := upper p I
  C := suf p I
  D := suf p I
  W i := if i = 0 then p.Z else root p I
  T i _ := upper p I i

def final_stable_stmt : Prop :=
  ∀ {d} (p : Coins d) {I}, Full d I →
    Step p (fresh d I 1) (fresh d I 1) (allValues p I)

theorem final_stable : final_stable_stmt := by
  intro d p I f
  have t := p.positive
  have g : Head d I 1 := ⟨t,fun _ => f ⟨le_rfl,t⟩,fun b _ => ⟨le_rfl,b.1⟩⟩
  have r : reset p (root p I) < root p I := (reset_margin p (root_window p I)).2.2
  have a : ∀ {i}, Bit d i → root p I < upper p I i := fun b =>
    (active_edges p I b (f b)).2.2.1
  have y : ∀ {i}, Bit d i → suf p I (i+1) ≤ suf p I i := fun b => (suf_order p I b).1
  constructor
  · exact suf_exit p I
  · rfl
  · simp [allValues,show d ≠ 0 by omega]
  · rfl
  · intro i _
    rfl
  · intro i b
    exact keep_right (Or.inl (f b)) (Or.inl (f b)) rfl (r.trans (a b)).le
  · intro i b
    have e : gate p (allValues p I) i = upper p I i := blend_equal p i _
    exact keep_right (Or.inl (f b)) (Or.inl (f b)) e.symm
      (le_trans (a b).le (le_of_eq e.symm))
  · intro i b
    have eq := (active_edges p I b (f b)).1
    exact keep_right (Or.inl (f b)) (Or.inl (f b)) eq ((y b).trans_eq eq)
  · intro i b
    exact keep_right (Or.inl (f b)) (Or.inl (f b)) rfl (y b)
  · intro i b
    by_cases e : i=1
    · subst i
      have m : (fresh d I 1).W 1 := by simp [fresh,acts,chooseW]
      have z : p.Z ≤ root p I := (tail_budget p I 1 le_rfl (by omega)).1
      have h := (active_edges p I b (f b)).1
      exact keep_right m m h (z.trans_eq h)
    have u := b.1
    have n : ¬(fresh d I 1).W i := by simp [fresh,acts,chooseW,e]
    have l : (allValues p I).W (i-1) = root p I := by
      simp [allValues,show i-1 ≠ 0 by omega]
    have m : (allValues p I).W i = root p I := by simp [allValues,show i ≠ 0 by omega]
    exact keep_left n n (m.trans l.symm) ((active_edges p I b (f b)).2.1.trans_eq l.symm)
  intro i j b e
  have o : offer p (root p I) j < reset p (root p I) :=
    offer_rise p (by linarith only [(root_window p I).1])
      (by have := b.2; have := e.2; unfold clock at *; omega)
  exact keep_right (Or.inl (f b)) (Or.inl (f b)) rfl ((o.trans r).trans (a b)).le

def stable_path_stmt : Prop :=
  ∀ {d}, 1 ≤ d → ∃ q, Run d (start d) q (duration d) ∧
    ∀ p : Coins d, ∃ v, Step p q q v

theorem stable_path : stable_path_stmt := by
  intro d h
  obtain ⟨I,f,t⟩ := reach_full h
  exact ⟨_,t,fun p => ⟨_,final_stable p f⟩⟩

/-! ## The finite state space before eliminating coin vertices

Valid indices start at one. Positions with index zero in the preceding
arrays stand for aliases. They do not contribute extra vertices.
-/

inductive Node where
  | loss | win | seed
  | P (j : ℕ)
  | U (i j : ℕ)
  | S (i j : ℕ)
  | H (i j : ℕ)
  | B (i : ℕ)
  | A (i : ℕ)
  | C (i : ℕ)
  | D (i : ℕ)
  | W (i : ℕ)
  | T (i j : ℕ)
  deriving DecidableEq

def Legal (d : ℕ) : Node → Prop
  | .loss | .win | .seed => True
  | .P j => Bit (last d+4) j
  | .U i j => Bit d i ∧ Bit (depth d i) j
  | .S i j => Bit d i ∧ Bit (depth d i+6) j
  | .H i j => Bit d i ∧ Bit (last d+10) j
  | .T i j => Bit d i ∧ Bit (clock d i) j
  | .B i | .A i | .C i | .D i | .W i => Bit d i

def lineOf (f : ℕ → Node) (k : ℕ) := (Icc 1 k).image f

def bank (d i : ℕ) : Finset Node :=
  {Node.B i, Node.A i, Node.C i, Node.D i, Node.W i} ∪
  lineOf (Node.T i) (clock d i) ∪ lineOf (Node.U i) (depth d i) ∪
  lineOf (Node.S i) (depth d i+6) ∪ lineOf (Node.H i) (last d+10)

def states (d : ℕ) : Finset Node :=
  {Node.loss,Node.win,Node.seed} ∪ lineOf Node.P (last d+4) ∪
  (Icc 1 d).biUnion (bank d)

def membership_stmt : Prop := ∀ d s, s ∈ states d ↔ Legal d s

set_option maxHeartbeats 950000 in
theorem membership : membership_stmt := by
  intro d s
  simp only [states,mem_union,mem_biUnion,bank,lineOf,mem_image,mem_insert,
    mem_singleton,mem_Icc]
  cases s <;> simp [Legal,Bit]

def line_size_stmt : Prop :=
  ∀ {f : ℕ → Node}, Function.Injective f → ∀ k, (lineOf f k).card=k

theorem line_size : line_size_stmt := by
  intro f e k
  rw [lineOf,card_image_of_injective _ e,Nat.card_Icc]
  omega

def bank_size_stmt : Prop := ∀ d i,
  (bank d i).card = 5 + clock d i + depth d i + (depth d i+6) + (last d+10)

theorem bank_size : bank_size_stmt := by
  intro d i
  have u : Function.Injective (Node.U i) := by intro x y h; cases h; rfl
  have s : Function.Injective (Node.S i) := by intro x y h; cases h; rfl
  have t : Function.Injective (Node.T i) := by intro x y h; cases h; rfl
  have a : Function.Injective (Node.H i) := by intro x y h; cases h; rfl
  unfold bank
  rw [card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint,
    card_union_of_disjoint,line_size a,line_size s,line_size u,line_size t]
  · simp
  all_goals
    apply disjoint_left.mpr
    intro x m n
    cases x <;> simp [lineOf] at m n

def banks_size_stmt : Prop :=
  ∀ d n, n ≤ d → (∑ i ∈ Icc 1 n, (bank d i).card) + 10*n*(n+1) = n*(42*d+55)

theorem banks_size : banks_size_stmt := by
  intro d n h
  induction n with
  | zero => simp
  | succ n ih =>
    have u := ih (by omega)
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [e,sum_insert (by simp),bank_size]
    have t : 5+clock d (n+1)+depth d (n+1)+(depth d (n+1)+6)+(last d+10)+
        20*(n+1)=42*d+55 := by unfold last clock depth pre; omega
    nlinarith only [u,t]

def tag : Node → ℕ
  | .U i _ | .S i _ | .H i _ | .T i _ => i
  | .B i | .A i | .C i | .D i | .W i => i
  | _ => 0

def tagged_stmt : Prop := ∀ d i v, v ∈ bank d i → tag v = i

set_option maxHeartbeats 800000 in
theorem tagged : tagged_stmt := by
  intro d i v m
  cases v <;> simp [bank,lineOf] at m <;> simp_all only [tag]

def stateCount (d : ℕ) := 32*d^2+62*d+21

def graph_size_stmt : Prop := ∀ d, (states d).card = stateCount d

theorem graph_size : graph_size_stmt := by
  intro d
  have p : Function.Injective Node.P := by intro x y h; cases h; rfl
  have b : (↑(Icc 1 d) : Set ℕ).PairwiseDisjoint (bank d) := by
    intro i _ j _ n
    apply disjoint_left.mpr
    intro v a c
    exact n ((tagged d i v a).symm.trans (tagged d j v c))
  unfold states
  rw [card_union_of_disjoint,card_union_of_disjoint,line_size p,card_biUnion b]
  · have c : ({Node.loss,Node.win,Node.seed} : Finset Node).card = 3 := by simp
    rw [c]
    unfold stateCount last pre clock
    nlinarith only [banks_size d d le_rfl]
  · apply disjoint_left.mpr
    intro v a c
    cases v <;> simp [lineOf] at a c
  apply disjoint_left.mpr
  intro v a c
  obtain ⟨i,e,f⟩ := mem_biUnion.mp c
  have h := (mem_Icc.mp e).1
  have l := tagged d i v f
  cases v <;> simp [lineOf] at a <;> simp [tag] at l <;> omega

/-- At a random vertex use the second successor with probability a.
Terminals are absorbing. A binary vertex has two point-mass actions. -/
inductive Rule where
  | target
  | dead
  | toss (a : ℝ) (tail head : Node)
  | binary (left right : Node)

def anchor (f : ℕ → Node) (startNode : Node) (j : ℕ) := if j=0 then startNode else f j
def dNext (d i : ℕ) := if i=d then Node.seed else Node.D (i+1)
def wPrev (i : ℕ) := anchor Node.W .seed (i-1)
def tPrev (i j : ℕ) := anchor (Node.T i) (.B i) (j-1)

def rule {d} (p : Coins d) : Node → Rule
  | .loss => .dead
  | .win => .target
  | .seed => .toss p.Z .loss .win
  | .P j => .toss (p.shared j) (.W d) (anchor Node.P .loss (j-1))
  | .U i j => .toss (p.up i j) (dNext d i) (anchor (Node.U i) .win (j-1))
  | .S i j => .toss (p.pay i j) (.B i) (anchor (Node.S i) .loss (j-1))
  | .H i j => .toss (p.gate i j) (.T i (clock d i))
      (anchor (Node.H i) (.U i (depth d i)) (j-1))
  | .B i => .binary (.P (last d+4)) (.A i)
  | .A i => .binary (.D 1) (.H i (last d+10))
  | .C i => .binary (dNext d i) (.S i (depth d i+6))
  | .D i => .binary (dNext d i) (.C i)
  | .W i => .binary (wPrev i) (.S i (depth d i+6))
  | .T i j => .binary (.P (pre d+j)) (tPrev i j)

def action (q : Policy) : Node → Prop
  | .B i => q.B i
  | .A i => q.A i
  | .C i => q.C i
  | .D i => q.D i
  | .W i => q.W i
  | .T i j => q.T i j
  | _ => False

/-- Every random head and both actions at each decision go downhill.
Tails may return to higher vertices. -/
def height (d : ℕ) : Node → ℕ
  | .loss | .win => 0
  | .seed => 1
  | .P j | .U _ j | .S _ j => j
  | .H i j => depth d i + j
  | .C i => 60*d + 2*(d-i) + 1
  | .D i => 60*d + 2*(d-i) + 2
  | .W i => 60*d + i
  | .A _ => 70*d
  | .B _ => 71*d
  | .T _ j => 71*d + j

def validRule (d : ℕ) (s : Node) : Rule → Prop
  | .dead | .target => True
  | .toss _ y z => Legal d y ∧ Legal d z ∧ y ≠ z ∧ height d z < height d s
  | .binary y z => Legal d y ∧ Legal d z ∧ y ≠ z ∧
    height d y < height d s ∧ height d z < height d s

def toss_ok_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Node) a y z, rule p s = .toss a y z →
    1/2-radius d ≤ a ∧ a ≤ 1/2+radius d

theorem toss_ok : toss_ok_stmt := by
  intro d p s a y z e
  cases s <;> simp [rule] at e
  all_goals
    rcases e with ⟨rfl,rfl,rfl⟩
    first | exact p.goal | exact p.sharedOK _ | exact p.upOK _ _ |
      exact p.payOK _ _ | exact p.gateOK _ _

def coin_shape_stmt : Prop :=
  ∀ {d} (p : Coins d) s, Legal d s → validRule d s (rule p s)

set_option maxHeartbeats 850000 in
theorem coin_shape : coin_shape_stmt := by
  intro d p s v
  have a := p.positive
  cases s <;>
    simp [rule,validRule,anchor,tPrev,dNext,wPrev,Legal,Bit,clock,depth,last,pre,height] at v ⊢
  all_goals try split_ifs
  all_goals simp_all <;> omega

def strictly_inside_stmt : Prop :=
  ∀ {d} (p : Coins d) (s : Node) a y z, rule p s = .toss a y z → 0 < a ∧ a < 1

theorem strictly_inside : strictly_inside_stmt := by
  intro d p s u y z e
  obtain ⟨l,r⟩ := toss_ok p s u y z e
  constructor <;> linarith only [l,r,coins_small p.positive]

/-! ## Reachability without reward or discount

For goal=true pay one at the target and zero at the other terminal.
For goal=false interchange them. A chain receives no payment until
it reaches a terminal. The at-most-n-step hit probabilities increase
to the eventual hit probability.
-/

def valueAt (goal : Bool) (v : Node → ℝ) (b : Prop) : Rule → ℝ
  | .target => if goal then 1 else 0
  | .dead => if goal then 0 else 1
  | .toss a y z => mix a (v y) (v z)
  | .binary y z => if b then v z else v y

def backup {d} (p : Coins d) (q : Policy) (goal : Bool) (v : Node → ℝ) (s : Node) :=
  valueAt goal v (action q s) (rule p s)

def hitBy {d} (p : Coins d) (q : Policy) (goal : Bool) : ℕ → Node → ℝ
  | 0, .win => if goal then 1 else 0
  | 0, .loss => if goal then 0 else 1
  | 0, _ => 0
  | n+1, s => backup p q goal (hitBy p q goal n) s

def reach {d} (p : Coins d) (q : Policy) (goal : Bool) (s : Node) :=
  ⨆ n, hitBy p q goal n s

def Harmonic {d} (p : Coins d) (q : Policy) (goal : Bool) (v : Node → ℝ) :=
  ∀ s, Legal d s → v s = backup p q goal v s

def backup_order_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal {v w : Node → ℝ}, v ≤ w → backup p q goal v ≤ backup p q goal w

theorem backup_order : backup_order_stmt := by
  intro d p q goal v w h s
  unfold backup
  cases e : rule p s with
  | toss a y z =>
    obtain ⟨l,u⟩ := strictly_inside p s a y z e
    exact add_le_add (mul_le_mul_of_nonneg_left (h y) (sub_nonneg.mpr u.le))
      (mul_le_mul_of_nonneg_left (h z) l.le)
  | binary y z => simp only [valueAt]; split <;> exact h _
  | _ => exact le_rfl

def backup_bounded_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal {v : Node → ℝ}, (∀ s, 0 ≤ v s ∧ v s ≤ 1) →
    ∀ s, 0 ≤ backup p q goal v s ∧ backup p q goal v s ≤ 1

theorem backup_bounded : backup_bounded_stmt := by
  intro d p q goal v h s
  unfold backup
  cases e : rule p s with
  | toss a y z =>
    obtain ⟨l,u⟩ := strictly_inside p s a y z e
    have t := sub_nonneg.mpr u.le
    simp only [valueAt,mix]
    constructor
    · exact add_nonneg (mul_nonneg t (h y).1) (mul_nonneg l.le (h z).1)
    linarith only [mul_le_of_le_one_right t (h y).2,mul_le_of_le_one_right l.le (h z).2]
  | binary y z => simp only [valueAt]; split <;> exact h _
  | _ => cases goal <;> simp [valueAt]

def hit_bounds_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal n s, 0 ≤ hitBy p q goal n s ∧ hitBy p q goal n s ≤ 1

theorem hit_bounds : hit_bounds_stmt := by
  intro d p q goal n
  induction n with
  | zero =>
    intro s
    cases goal <;> cases s <;> simp [hitBy]
  | succ n ih =>
    intro s
    rw [hitBy]
    exact backup_bounded p q goal ih s

def hit_order_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal s, Monotone (fun n => hitBy p q goal n s)

theorem hit_order : hit_order_stmt := by
  intro d p q goal s
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    have a := (hit_bounds p q goal 1 s).1
    cases s <;> first | exact a | exact le_rfl
  | succ n ih =>
    rw [hitBy,hitBy]
    exact backup_order p q goal ih s

def convergence_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal s, Filter.Tendsto (fun n => hitBy p q goal n s)
    Filter.atTop (nhds (reach p q goal s))

theorem convergence : convergence_stmt := by
  intro d p q goal s
  apply tendsto_atTop_ciSup (hit_order p q goal s)
  exact ⟨1,by rintro _ ⟨i,rfl⟩; exact (hit_bounds p q goal i s).2⟩

def backup_limit_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal s, Filter.Tendsto (fun n => backup p q goal (hitBy p q goal n) s)
    Filter.atTop (nhds (backup p q goal (reach p q goal) s))

theorem backup_limit : backup_limit_stmt := by
  intro d p q goal s
  unfold backup
  cases rule p s with
  | binary y z =>
    simp only [valueAt]
    by_cases e : action q s
    · simp only [if_pos e]; exact convergence p q goal z
    simp only [if_neg e]; exact convergence p q goal y
  | toss a y z =>
    simp only [valueAt,mix]
    exact (tendsto_const_nhds.mul (convergence p q goal y)).add
      (tendsto_const_nhds.mul (convergence p q goal z))
  | _ => exact tendsto_const_nhds

def harmonic_reach_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal, Harmonic p q goal (reach p q goal)

theorem harmonic_reach : harmonic_reach_stmt := by
  intro d p q goal s _
  apply tendsto_nhds_unique _ (backup_limit p q goal s)
  have e := (convergence p q goal s).comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,hitBy] using e

def maximum_principle_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal {v w}, Harmonic p q goal v → Harmonic p q goal w →
    ∀ s, Legal d s → v s ≤ w s

theorem maximum_principle : maximum_principle_stmt := by
  intro d p q goal v w h g u a
  obtain ⟨x,e,b⟩ := exists_max_image (states d) (fun s => v s-w s)
    ⟨u,(membership d u).2 a⟩
  have m := b u ((membership d u).2 a)
  let R := v x-w x
  by_contra! c
  have r : 0 < R := (sub_pos.mpr c).trans_le m
  have f : ∀ n s, height d s < n → Legal d s → v s-w s < R := by
    intro n
    induction n with
    | zero => intro s e; omega
    | succ n ih =>
      intro s l t
      have y := coin_shape p s t
      rw [h s t,g s t]
      unfold backup
      cases z : rule p s with
      | toss a j k =>
        rw [z] at y
        obtain ⟨u',v',_,e'⟩ := y
        have f := ih k (by omega) v'
        have m' : v j-w j ≤ R := b j ((membership d j).2 u')
        obtain ⟨l',r'⟩ := strictly_inside p s a j k z
        simp only [valueAt,mix]
        linarith only [mul_lt_mul_of_pos_left f l',mul_le_mul_of_nonneg_left m'
          (sub_nonneg.mpr r'.le)]
      | binary j k =>
        rw [z] at y
        obtain ⟨u',v',_,j',k'⟩ := y
        simp only [valueAt]
        split
        · exact ih k (by omega) v'
        exact ih j (by omega) u'
      | _ => simpa only [valueAt,sub_self] using r
  exact (lt_irrefl R) (f (height d x+1) x (by omega) ((membership d x).1 e))

def unique_value_stmt : Prop :=
  ∀ {d} (p : Coins d) q goal {v}, Harmonic p q goal v →
    ∀ s, Legal d s → v s = reach p q goal s

theorem unique_value : unique_value_stmt := by
  intro d p q goal v h s a
  have g := harmonic_reach p q goal
  exact le_antisymm (maximum_principle p q goal h g s a) (maximum_principle p q goal g h s a)

def absorption_stmt : Prop :=
  ∀ {d} (p : Coins d) q s, Legal d s → reach p q true s + reach p q false s = 1

theorem absorption : absorption_stmt := by
  intro d p q s a
  have h : Harmonic p q true (fun y => 1-reach p q false y) := by
    intro t v
    change 1-reach p q false t = _
    rw [harmonic_reach p q false t v]
    unfold backup
    cases rule p t with
    | toss => simp only [valueAt,mix]; ring
    | binary => simp only [valueAt]; split <;> rfl
    | _ => norm_num [valueAt]
  have m := unique_value p q true h s a
  linarith only [m]

/-! ## Restoring every eliminated vertex -/

def expand {d} (p : Coins d) (v : Values) : Node → ℝ
  | .win => 1
  | .loss => 0
  | .seed => p.Z
  | .P j => mix (mass p.shared j) v.X 0
  | .U i j => mix (mass (p.up i) j) (v.D (i+1)) 1
  | .S i j => mix (mass (p.pay i) j) (v.B i) 0
  | .H i j => mix (mass (p.gate i) j) (v.T i (clock d i)) (uplift p i (v.D (i+1)))
  | .B i => v.B i
  | .A i => v.A i
  | .C i => v.C i
  | .D i => v.D i
  | .W i => v.W i
  | .T i j => v.T i j

def chain_identity_stmt : Prop :=
  ∀ (u : Node → ℝ) (f : ℕ → Node) e (θ : ℕ → ℝ) y z, u e=z →
    (∀ j, u (f j) = mix (mass θ j) y z) →
    ∀ j, 1 ≤ j → u (f j) = mix (θ j) y (u (anchor f e (j-1)))

theorem chain_identity : chain_identity_stmt := by
  intro u f e θ y z h g j a
  have p : u (anchor f e (j-1)) = mix (mass θ (j-1)) y z := by
    unfold anchor
    split
    next b => simp [h,b,mix,mass]
    exact g _
  rw [g j,p]
  have v : mass θ j = θ j * mass θ (j-1) := by
    cases j with
    | zero => omega
    | succ => rfl
  rw [v]
  unfold mix
  ring

def aliases_stmt : Prop :=
  ∀ {d} {p : Coins d} {q q' v}, Step p q q' v → ∀ {i}, Bit d i →
    expand p v (dNext d i) = v.D (i+1) ∧
    expand p v (wPrev i) = v.W (i-1) ∧
    ∀ j, expand p v (tPrev i j) = v.T i (j-1)

theorem aliases : aliases_stmt := by
  intro d p q q' v a i b
  refine ⟨?_,?_,?_⟩
  · unfold dNext
    split
    next h =>
      subst i
      exact a.top.symm
    rfl
  · unfold wPrev anchor
    split
    next h =>
      rw [h]
      exact a.base.symm
    rfl
  intro j
  unfold tPrev anchor
  split
  next h =>
    rw [h]
    exact (a.orig b).symm
  rfl

def fixed_tosses_stmt : Prop :=
  ∀ {d} {p : Coins d} {q q' v}, Step p q q' v → ∀ s, Legal d s →
    ∀ a y z, rule p s = .toss a y z →
    expand p v s = mix a (expand p v y) (expand p v z)

theorem fixed_tosses : fixed_tosses_stmt := by
  intro d p q q' v h s e a y z g
  cases s <;> simp [rule] at g
  all_goals rcases g with ⟨rfl,rfl,rfl⟩
  case seed => simp [expand,mix]
  case P j =>
    have f := chain_identity (expand p v) Node.P .loss p.shared v.X 0 rfl (fun _ => rfl)
      j (show Bit (last d+4) j from e).1
    rw [h.x] at f
    exact f
  case U i j =>
    change Bit d i ∧ Bit (depth d i) j at e
    rw [(aliases h e.1).1]
    exact chain_identity (expand p v) (Node.U i) .win (p.up i) (v.D (i+1)) 1 rfl
      (fun _ => rfl) j e.2.1
  case S i j =>
    change Bit d i ∧ Bit (depth d i+6) j at e
    exact chain_identity (expand p v) (Node.S i) .loss (p.pay i) (v.B i) 0 rfl
      (fun _ => rfl) j e.2.1
  case H i j =>
    change Bit d i ∧ Bit (last d+10) j at e
    exact chain_identity (expand p v) (Node.H i) (.U i (depth d i)) (p.gate i)
      (v.T i (clock d i)) (uplift p i (v.D (i+1))) rfl (fun _ => rfl) j e.2.1

def restored_score_stmt : Prop :=
  ∀ {d} (p : Coins d) v i, expand p v (.S i (depth d i+6)) = score p i (v.B i)

theorem restored_score : restored_score_stmt := by
  intro d p v i
  simp [expand,score,loss,mix]

def restored_offers_stmt : Prop :=
  ∀ {d} (p : Coins d) v j, expand p v (.P (pre d+j)) = offer p v.X j

theorem restored_offers : restored_offers_stmt := by
  intro d p v j
  simp [expand,offer,mix]

def actual_moves_stmt : Prop :=
  ∀ {d} {p : Coins d} {q q' v}, Step p q q' v → ∀ s, Legal d s →
    ∀ y z, rule p s = .binary y z →
    Move (action q s) (action q' s) (expand p v s) (expand p v y) (expand p v z)

theorem actual_moves : actual_moves_stmt := by
  intro d p q q' v h s e y z g
  cases s <;> simp [rule] at g
  all_goals rcases g with ⟨rfl,rfl⟩
  case B i =>
    have r : last d+4=pre d+(clock d d+4) := Nat.add_assoc _ _ _
    rw [r,restored_offers]
    exact h.B e
  case A i =>
    have r : expand p v (.D 1) = v.Y := h.y.symm
    rw [r]
    exact h.A e
  case C i =>
    change Bit d i at e
    rw [(aliases h e).1,restored_score]
    exact h.C e
  case D i =>
    change Bit d i at e
    rw [(aliases h e).1]
    exact h.D e
  case W i =>
    change Bit d i at e
    rw [(aliases h e).2.1,restored_score]
    exact h.W e
  case T i j =>
    change Bit d i ∧ Bit (clock d i) j at e
    rw [restored_offers,(aliases h e.1).2.2]
    exact h.T e.1 e.2

def evaluation_stmt : Prop :=
  ∀ {d} {p : Coins d} {q q' v}, Step p q q' v → Harmonic p q true (expand p v)

theorem evaluation : evaluation_stmt := by
  intro d p q q' v h s e
  unfold backup
  cases g : rule p s with
  | toss a y z => exact fixed_tosses h s e a y z g
  | binary y z =>
    have z' := (actual_moves h s e y z g).1
    rw [valueAt]
    split
    next r => exact z'.2 r
    next r => exact z'.1 r
  | dead | target =>
    cases s <;> simp [rule] at g
    rfl

/-! ## Quantifying over perturbed transition rows

Each nontrivial row has exactly two successors. Its two entries must
sum to one, so controlling the second entry controls both. A point mass
on a fixed support has no free coordinate. The two terminal labels stay
fixed. No assumptions on unused indices are needed.
-/

abbrev Model := Node → Rule

def nearRow (ε : ℝ) : Rule → Rule → Prop
  | .toss a y z, r => ∃ b, r = .toss b y z ∧ |b-a| ≤ ε ∧ 0 ≤ b ∧ b ≤ 1
  | u, r => r = u

def Allowed (d : ℕ) (ε : ℝ) (M V : Model) :=
  ∀ s, Legal d s → nearRow ε (M s) (V s)

def rawProb : Rule → ℝ
  | .toss a _ _ => a
  | _ => 1/2

def measureCoin (d : ℕ) (V : Model) (s : Node) :=
  if |rawProb (V s)-1/2| ≤ radius d then rawProb (V s) else 1/2

def measured_ok_stmt : Prop :=
  ∀ d V s, 1/2-radius d ≤ measureCoin d V s ∧ measureCoin d V s ≤ 1/2+radius d

theorem measured_ok : measured_ok_stmt := by
  intro d V s
  unfold measureCoin
  split
  next h =>
    obtain ⟨l,u⟩ := abs_le.mp h
    constructor <;> linarith only [l,u]
  have r : 0 ≤ radius d := by unfold radius; positivity
  exact ⟨sub_le_self _ r,le_add_of_nonneg_right r⟩

def decode {d} (h : 1 ≤ d) (V : Model) : Coins d where
  positive := h
  Z := measureCoin d V .seed
  goal := measured_ok _ _ _
  up i j := measureCoin d V (.U i j)
  pay i j := measureCoin d V (.S i j)
  gate i j := measureCoin d V (.H i j)
  shared j := measureCoin d V (.P j)
  upOK _ _ := measured_ok _ _ _
  payOK _ _ := measured_ok _ _ _
  gateOK _ _ := measured_ok _ _ _
  sharedOK _ := measured_ok _ _ _

def extract_row_stmt : Prop :=
  ∀ {d ε} {V : Model} {s y z}, ε ≤ radius d → nearRow ε (.toss (1/2) y z) (V s) →
    Rule.toss (measureCoin d V s) y z = V s

theorem extract_row : extract_row_stmt := by
  rintro d ε V s y z a ⟨t,e,l,_,_⟩
  simp only [measureCoin,e,rawProb,if_pos (l.trans a)]

def decode_rows_stmt : Prop :=
  ∀ {d} (h : 1 ≤ d) {V ε}, ε ≤ radius d → Allowed d ε (rule (fair h)) V →
    ∀ s, Legal d s → rule (decode h V) s = V s

theorem decode_rows : decode_rows_stmt := by
  intro d h V ε a e s l
  have g := e s l
  cases s <;> first | exact extract_row a g | exact Eq.symm g

def feasible_center_stmt : Prop :=
  ∀ {d} (h : 1 ≤ d) {ε}, 0 ≤ ε → Allowed d ε (rule (fair h)) (rule (fair h))

theorem feasible_center : feasible_center_stmt := by
  intro d h ε a s _
  cases s <;> first | exact rfl | exact ⟨1/2,rfl,by simpa [fair] using a,by norm_num,by norm_num⟩

def parallel_step_stmt : Prop :=
  ∀ {d} {p : Coins d} {q q' v}, Step p q q' v →
    ∀ s, Legal d s → ∀ y z, rule p s = .binary y z →
      Improve (action q s) (action q' s) (reach p q true y) (reach p q true z)

theorem parallel_step : parallel_step_stmt := by
  intro d p q q' v h s a y z g
  have f := (actual_moves h s a y z g).2
  have e := coin_shape p s a
  rw [g] at e
  obtain ⟨l,r,_⟩ := e
  rw [unique_value p q true (evaluation h) y l,unique_value p q true (evaluation h) z r] at f
  exact f

def horizonValue (M : Model) (q : Policy) (b : Bool) : ℕ → Node → ℝ
  | 0, .win => if b then 1 else 0
  | 0, .loss => if b then 0 else 1
  | 0, _ => 0
  | n+1, s => valueAt b (horizonValue M q b n) (action q s) (M s)

def eventuallyHit (M : Model) (q : Policy) (b : Bool) (s : Node) :=
  ⨆ n, horizonValue M q b n s

def same_reach_stmt : Prop :=
  ∀ {d} {p : Coins d} {M : Model}, (∀ s, Legal d s → rule p s = M s) →
    ∀ q b s, Legal d s → eventuallyHit M q b s = reach p q b s

theorem same_reach : same_reach_stmt := by
  intro d p M e q b s l
  apply iSup_congr
  intro n
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    rw [horizonValue,hitBy,backup,←e s l]
    have v := coin_shape p s l
    cases g : rule p s with
    | binary y z | toss _ y z =>
      rw [g] at v
      obtain ⟨r,t,_⟩ := v
      simp only [valueAt,ih y r,ih z t]
    | _ => rfl

def Howard (d : ℕ) (M : Model) (q q' : Policy) :=
  ∀ s, s ∈ states d → ∀ y z, M s = .binary y z →
    (action q' s ↔ eventuallyHit M q true y < eventuallyHit M q true z ∨
      (action q s ∧ eventuallyHit M q true y = eventuallyHit M q true z))

def Changes (d : ℕ) (M : Model) (q q' : Policy) :=
  ∃ s ∈ states d, ∃ y z, M s = .binary y z ∧ ¬(action q s ↔ action q' s)

def howard_step_stmt : Prop :=
  ∀ {d} {p : Coins d} {q q' v}, Step p q q' v → ∀ {M : Model},
    (∀ s, Legal d s → rule p s = M s) → Howard d M q q'

theorem howard_step : howard_step_stmt := by
  intro d p q q' v h M e s a y z g
  have l := (membership d s).mp a
  have j := (e s l).trans g
  have f := coin_shape p s l
  rw [j] at f
  obtain ⟨b,c,_⟩ := f
  rw [same_reach e q true y b,same_reach e q true z c]
  exact parallel_step h s l y z j

def actual_change_stmt : Prop :=
  ∀ {d} {p : Coins d} {M : Model}, (∀ s, Legal d s → rule p s = M s) →
    ∀ {q q'}, ThereIsChange d q q' → Changes d M q q'

theorem actual_change : actual_change_stmt := by
  rintro d p M h q q' ⟨i,b,v⟩
  have w : ∀ s, Legal d s → (∃ y z, rule p s = .binary y z) →
      ¬(action q s ↔ action q' s) → Changes d M q q' := by
    rintro s a ⟨y,z,r⟩ f
    exact ⟨s,(membership d s).2 a,y,z,(h s a).symm.trans r,f⟩
  rcases v with g|g|g|g|g|⟨j,c,g⟩
  · exact w (.B i) b ⟨_,_,rfl⟩ g
  · exact w (.A i) b ⟨_,_,rfl⟩ g
  · exact w (.C i) b ⟨_,_,rfl⟩ g
  · exact w (.D i) b ⟨_,_,rfl⟩ g
  · exact w (.W i) b ⟨_,_,rfl⟩ g
  exact w (.T i j) ⟨b,c⟩ ⟨_,_,rfl⟩ g

def strict_gain_stmt : Prop :=
  ∀ {d M q q'}, Howard d M q q' → Changes d M q q' →
    ∃ s ∈ states d, ∃ y z, M s = .binary y z ∧
      valueAt true (eventuallyHit M q true) (action q s) (M s) <
      valueAt true (eventuallyHit M q true) (action q' s) (M s)

theorem strict_gain : strict_gain_stmt := by
  rintro d M q q' h ⟨s,a,y,z,e,t⟩
  refine ⟨s,a,y,z,e,?_⟩
  have g := h s a y z e
  rw [e,valueAt,valueAt]
  by_cases f : action q s
  · have o : ¬action q' s := fun k => t (iff_of_true f k)
    rw [if_pos f,if_neg o]
    exact lt_of_not_ge (fun l => o (g.mpr (l.lt_or_eq.imp_right (fun r => ⟨f,r⟩))))
  have o : action q' s := of_not_not (fun k => t (iff_of_false f k))
  rw [if_neg f,if_pos o]
  exact (g.mp o).resolve_right (fun v => f v.1)

def tape_stmt : Prop :=
  ∀ {d q w n}, Run d q w n →
    ∃ π : ℕ → Policy, π 0 = q ∧ π n = w ∧ ∀ t, t < n → Round d (π t) (π (t+1))

theorem tape : tape_stmt := by
  intro d q w n h
  induction h with
  | done x => exact ⟨fun _ => x,rfl,rfl,by intro t; omega⟩
  | @more x y z k r _ ih =>
    obtain ⟨π,b,e,j⟩ := ih
    refine ⟨fun t => Nat.casesOn t x π,rfl,e,?_⟩
    intro t g
    cases t with
    | zero =>
      change Round d x (π 0)
      rwa [b]
    | succ t => exact j t (by omega)

def zero_actions_stmt : Prop :=
  ∀ d s, s ∈ states d → ¬action (start d) s

theorem zero_actions : zero_actions_stmt := by
  intro d s h
  have l := (membership d s).1 h
  cases s <;> simp [Legal,Bit,action,start,fresh,acts,chooseW] at l ⊢
  omega

/-- The same start and the same tape of actions for the whole box. -/
def Robust (d : ℕ) (M : Model) (ε : ℝ) (n : ℕ) :=
  Allowed d ε M M ∧ ∃ π : ℕ → Policy, (∀ s ∈ states d, ¬action (π 0) s) ∧
  ∀ V, Allowed d ε M V →
    (∀ s ∈ states d, validRule d s (V s)) ∧
    (∀ q s, s ∈ states d → eventuallyHit V q true s + eventuallyHit V q false s = 1) ∧
    (∀ t, t < n → Howard d V (π t) (π (t+1)) ∧ Changes d V (π t) (π (t+1))) ∧
    Howard d V (π n) (π n)

def robust_count_stmt : Prop :=
  ∀ {d} (h : 1 ≤ d) {ε}, 0 ≤ ε → ε ≤ radius d →
    Robust d (rule (fair h)) ε ((d+19)*2^d-(5*d+19))

theorem robust_count : robust_count_stmt := by
  intro d h ε a b
  obtain ⟨w,r,g⟩ := stable_path h
  obtain ⟨π,t,u,f⟩ := tape r
  refine ⟨feasible_center h a,π,by rw [t]; exact zero_actions d,?_⟩
  intro V v
  have j := decode_rows h b v
  refine ⟨?_,?_,?_,?_⟩
  · intro s m
    have l := (membership d s).1 m
    rw [←j s l]
    exact coin_shape (decode h V) s l
  · intro q s m
    have l := (membership d s).1 m
    rw [same_reach j q true s l,same_reach j q false s l]
    exact absorption (decode h V) q s l
  · intro i l
    obtain ⟨c,x⟩ := f i l
    obtain ⟨z,e⟩ := x (decode h V)
    exact ⟨howard_step e j,actual_change j c⟩
  change Howard d V (π (duration d)) (π (duration d))
  rw [u]
  obtain ⟨z,e⟩ := g (decode h V)
  exact howard_step e j

def Agree (d : ℕ) (V : Model) (q q' : Policy) :=
  ∀ s ∈ states d, ∀ y z, V s = .binary y z → (action q s ↔ action q' s)

def agree_value_stmt : Prop :=
  ∀ {d V q q'}, Agree d V q q' → (∀ s ∈ states d, validRule d s (V s)) →
    ∀ s, Legal d s → eventuallyHit V q true s = eventuallyHit V q' true s

theorem agree_value : agree_value_stmt := by
  intro d V q q' h a s e
  apply iSup_congr
  intro n
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    have l := (membership d s).2 e
    have f := a s l
    rw [horizonValue,horizonValue]
    cases g : V s with
    | binary y z =>
      rw [g] at f
      obtain ⟨u,v,_⟩ := f
      simp only [valueAt,ih y u,ih z v,h s l y z g]
    | toss x y z =>
      rw [g] at f
      obtain ⟨u,v,_⟩ := f
      simp only [valueAt,ih y u,ih z v]
    | _ => rfl

def same_successor_stmt : Prop :=
  ∀ {d V q r q' r'}, (∀ s ∈ states d, validRule d s (V s)) →
    Agree d V q r → Howard d V q q' → Howard d V r r' → Agree d V q' r'

theorem same_successor : same_successor_stmt := by
  intro d V q r q' r' a h u v s l y z e
  have f := a s l
  rw [e] at f
  obtain ⟨b,c,_⟩ := f
  rw [u s l y z e,v s l y z e,agree_value h a y b,agree_value h a z c,h s l y z e]

def same_change_stmt : Prop :=
  ∀ {d V q r q' r'}, Agree d V q r → Agree d V q' r' → Changes d V q q' → Changes d V r r'

theorem same_change : same_change_stmt := by
  rintro d V q r q' r' a b ⟨s,l,y,z,e,h⟩
  refine ⟨s,l,y,z,e,?_⟩
  rwa [←a s l y z e,←b s l y z e]

def exact_length_stmt : Prop :=
  ∀ {d M ε n}, Robust d M ε n → ∀ {V}, Allowed d ε M V →
    ∀ π : ℕ → Policy, (∀ s ∈ states d, ¬action (π 0) s) →
    (∀ t, Howard d V (π t) (π (t+1))) →
    (∀ t, t < n → Changes d V (π t) (π (t+1))) ∧ ¬Changes d V (π n) (π (n+1))

theorem exact_length : exact_length_stmt := by
  rintro d M ε n ⟨_,σ,g,a⟩ V e π z h
  obtain ⟨c,_,u,v⟩ := a V e
  have f : ∀ t, t ≤ n → Agree d V (σ t) (π t) := by
    intro t j
    induction t with
    | zero =>
      intro s l _ _ _
      exact iff_of_false (g s l) (z s l)
    | succ t ih =>
      exact same_successor c (ih (by omega)) (u t j).1 (h t)
  constructor
  · intro t l
    exact same_change (f t l.le) (f (t+1) l) (u t l).2
  have o := f n le_rfl
  have y := same_successor c o v (h n)
  rintro ⟨s,l,i,j,m,r⟩
  exact r ((o s l i j m).symm.trans (y s l i j m))

/-! ## The square-root exponent and perturbation budget -/

def states_interval_stmt : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → 4*(d:ℝ) ≤ Real.sqrt (stateCount d) ∧
    Real.sqrt (stateCount d) ≤ 11*(d:ℝ)

theorem states_interval : states_interval_stmt := by
  intro d h
  have a : 1 ≤ (d:ℝ) := by exact_mod_cast h
  have l := Real.sq_sqrt (show 0 ≤ (stateCount d:ℝ) by positivity)
  have v := Real.sqrt_nonneg (stateCount d:ℝ)
  have t : (stateCount d:ℝ) = 32*(d:ℝ)^2+62*d+21 := by
    unfold stateCount
    push_cast
    rfl
  have g : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith only [a]
  constructor <;> nlinarith only [l,t,a,g,v]

def small_radii_stmt : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → 1/(64*Real.sqrt (stateCount d)) ≤ radius d ∧
    (6 ≤ d → 1/(stateCount d:ℝ) ≤ radius d)

theorem small_radii : small_radii_stmt := by
  intro d h
  have a : 1 ≤ (d:ℝ) := by exact_mod_cast h
  have t : 0 < 256*(d:ℝ) := by positivity
  constructor
  · exact one_div_le_one_div_of_le t (by linarith only [(states_interval h).1])
  intro v
  have f : (6:ℝ) ≤ d := by exact_mod_cast v
  apply one_div_le_one_div_of_le t
  unfold stateCount
  push_cast
  nlinarith only [f,sq_nonneg ((d:ℝ)-6)]

def exponential_stmt : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → Real.exp (Real.log 2/11*Real.sqrt (stateCount d)) ≤ duration d

theorem exponential : exponential_stmt := by
  intro d h
  have s := (states_interval h).2
  have v := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have t : Real.log 2/11*Real.sqrt (stateCount d) ≤ (d:ℝ)*Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_left s v.le]
  apply (Real.exp_le_exp.mpr t).trans
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  exact_mod_cast duration_bound h

def robust_reachability_stmt : Prop :=
  ∀ {d : ℕ} (h : 1 ≤ d),
    (states d).card = 32*d^2+62*d+21 ∧
    Real.exp (Real.log 2/11*Real.sqrt (states d).card) ≤ duration d ∧
    Robust d (rule (fair h)) (1/(64*Real.sqrt (states d).card)) (duration d) ∧
    (6 ≤ d → Robust d (rule (fair h)) (1/((states d).card:ℝ)) (duration d))

theorem robust_reachability : robust_reachability_stmt := by
  intro d h
  rw [graph_size]
  refine ⟨rfl,exponential h,robust_count h (by positivity) (small_radii h).1,?_⟩
  intro a
  exact robust_count h (by positivity) ((small_radii h).2 a)

def unbounded_sizes_stmt : Prop :=
  ∀ K : ℕ, ∃ d, ∃ h : 1 ≤ d, K < (states d).card ∧
    Robust d (rule (fair h)) (1/((states d).card:ℝ)) (duration d) ∧
    Real.exp (Real.log 2/11*Real.sqrt (states d).card) ≤ duration d

theorem unbounded_sizes : unbounded_sizes_stmt := by
  intro K
  have h : 1 ≤ K+6 := by omega
  obtain ⟨e,v,_,t⟩ := robust_reachability h
  exact ⟨K+6,h,by omega,t (by omega),v⟩

end

end CoinPI

-- Public statement comparisons and dependency reports.
example : CoinPI.geom_stmt := CoinPI.geom
#print axioms CoinPI.geom
example : CoinPI.antitone_prob_stmt := CoinPI.antitone_prob
#print axioms CoinPI.antitone_prob
example : CoinPI.sizes_stmt := CoinPI.sizes
#print axioms CoinPI.sizes
example : CoinPI.radix_stmt := CoinPI.radix
#print axioms CoinPI.radix
example : CoinPI.apart_stmt := CoinPI.apart
#print axioms CoinPI.apart
example : CoinPI.relative_error_stmt := CoinPI.relative_error
#print axioms CoinPI.relative_error
example : CoinPI.product_window_stmt := CoinPI.product_window
#print axioms CoinPI.product_window
example : CoinPI.rates_stmt := CoinPI.rates
#print axioms CoinPI.rates
example : CoinPI.coins_small_stmt := CoinPI.coins_small
#print axioms CoinPI.coins_small
example : CoinPI.mass_down_stmt := CoinPI.mass_down
#print axioms CoinPI.mass_down
example : CoinPI.offer_rise_stmt := CoinPI.offer_rise
#print axioms CoinPI.offer_rise
example : CoinPI.tax_order_stmt := CoinPI.tax_order
#print axioms CoinPI.tax_order
example : CoinPI.tax_gap_stmt := CoinPI.tax_gap
#print axioms CoinPI.tax_gap
example : CoinPI.reference_range_stmt := CoinPI.reference_range
#print axioms CoinPI.reference_range
example : CoinPI.reset_margin_stmt := CoinPI.reset_margin
#print axioms CoinPI.reset_margin
example : CoinPI.gate_margins_stmt := CoinPI.gate_margins
#print axioms CoinPI.gate_margins
example : CoinPI.blend_equal_stmt := CoinPI.blend_equal
#print axioms CoinPI.blend_equal
example : CoinPI.blend_gain_stmt := CoinPI.blend_gain
#print axioms CoinPI.blend_gain
example : CoinPI.hidden_stmt := CoinPI.hidden
#print axioms CoinPI.hidden
example : CoinPI.smaller_score_stmt := CoinPI.smaller_score
#print axioms CoinPI.smaller_score
example : CoinPI.score_bounds_stmt := CoinPI.score_bounds
#print axioms CoinPI.score_bounds
example : CoinPI.suf_exit_stmt := CoinPI.suf_exit
#print axioms CoinPI.suf_exit
example : CoinPI.read_bit_stmt := CoinPI.read_bit
#print axioms CoinPI.read_bit
example : CoinPI.lift_range_stmt := CoinPI.lift_range
#print axioms CoinPI.lift_range
example : CoinPI.net_rise_stmt := CoinPI.net_rise
#print axioms CoinPI.net_rise
example : CoinPI.tail_budget_stmt := CoinPI.tail_budget
#print axioms CoinPI.tail_budget
example : CoinPI.suf_window_stmt := CoinPI.suf_window
#print axioms CoinPI.suf_window
example : CoinPI.root_window_stmt := CoinPI.root_window
#print axioms CoinPI.root_window
example : CoinPI.upper_budget_stmt := CoinPI.upper_budget
#print axioms CoinPI.upper_budget
example : CoinPI.gain_stmt := CoinPI.gain
#print axioms CoinPI.gain
example : CoinPI.suf_order_stmt := CoinPI.suf_order
#print axioms CoinPI.suf_order
example : CoinPI.prefix_gap_stmt := CoinPI.prefix_gap
#print axioms CoinPI.prefix_gap
example : CoinPI.active_edges_stmt := CoinPI.active_edges
#print axioms CoinPI.active_edges
example : CoinPI.inactive_edges_stmt := CoinPI.inactive_edges
#print axioms CoinPI.inactive_edges
example : CoinPI.old_is_below_stmt := CoinPI.old_is_below
#print axioms CoinPI.old_is_below
example : CoinPI.flip_head_stmt := CoinPI.flip_head
#print axioms CoinPI.flip_head
example : CoinPI.idle_below_stmt := CoinPI.idle_below
#print axioms CoinPI.idle_below
example : CoinPI.uncluttered_stmt := CoinPI.uncluttered
#print axioms CoinPI.uncluttered
example : CoinPI.head_value_stmt := CoinPI.head_value
#print axioms CoinPI.head_value
example : CoinPI.behind_head_stmt := CoinPI.behind_head
#print axioms CoinPI.behind_head
example : CoinPI.same_upper_stmt := CoinPI.same_upper
#print axioms CoinPI.same_upper
example : CoinPI.new_root_stmt := CoinPI.new_root
#print axioms CoinPI.new_root
example : CoinPI.first_or_empty_stmt := CoinPI.first_or_empty
#print axioms CoinPI.first_or_empty
example : CoinPI.keep_left_stmt := CoinPI.keep_left
#print axioms CoinPI.keep_left
example : CoinPI.keep_right_stmt := CoinPI.keep_right
#print axioms CoinPI.keep_right
example : CoinPI.turn_left_stmt := CoinPI.turn_left
#print axioms CoinPI.turn_left
example : CoinPI.turn_right_stmt := CoinPI.turn_right
#print axioms CoinPI.turn_right
example : CoinPI.age_zero_stmt := CoinPI.age_zero
#print axioms CoinPI.age_zero
example : CoinPI.new_word_stmt := CoinPI.new_word
#print axioms CoinPI.new_word
example : CoinPI.age_bounds_stmt := CoinPI.age_bounds
#print axioms CoinPI.age_bounds
example : CoinPI.first_gap_stmt := CoinPI.first_gap
#print axioms CoinPI.first_gap
example : CoinPI.stage_cases_stmt := CoinPI.stage_cases
#print axioms CoinPI.stage_cases
example : CoinPI.display_ok_stmt := CoinPI.display_ok
#print axioms CoinPI.display_ok
example : CoinPI.idle_ok_stmt := CoinPI.idle_ok
#print axioms CoinPI.idle_ok
example : CoinPI.idle_score_stmt := CoinPI.idle_score
#print axioms CoinPI.idle_score
example : CoinPI.display_alias_stmt := CoinPI.display_alias
#print axioms CoinPI.display_alias
example : CoinPI.live_score_stmt := CoinPI.live_score
#print axioms CoinPI.live_score
example : CoinPI.inactive_here_stmt := CoinPI.inactive_here
#print axioms CoinPI.inactive_here
example : CoinPI.y_bounds_stmt := CoinPI.y_bounds
#print axioms CoinPI.y_bounds
example : CoinPI.readD_range_stmt := CoinPI.readD_range
#print axioms CoinPI.readD_range
example : CoinPI.waiting_bounds_stmt := CoinPI.waiting_bounds
#print axioms CoinPI.waiting_bounds
example : CoinPI.settled_stmt := CoinPI.settled
#print axioms CoinPI.settled
example : CoinPI.closed_stmt := CoinPI.closed
#print axioms CoinPI.closed
example : CoinPI.stored_bit_stmt := CoinPI.stored_bit
#print axioms CoinPI.stored_bit
example : CoinPI.clearing_stmt := CoinPI.clearing
#print axioms CoinPI.clearing
example : CoinPI.skipped_bit_stmt := CoinPI.skipped_bit
#print axioms CoinPI.skipped_bit
example : CoinPI.new_signal_stmt := CoinPI.new_signal
#print axioms CoinPI.new_signal
example : CoinPI.suffix_readout_stmt := CoinPI.suffix_readout
#print axioms CoinPI.suffix_readout
example : CoinPI.exposed_late_stmt := CoinPI.exposed_late
#print axioms CoinPI.exposed_late
example : CoinPI.entering_stmt := CoinPI.entering
#print axioms CoinPI.entering
example : CoinPI.transmitting_stmt := CoinPI.transmitting
#print axioms CoinPI.transmitting
example : CoinPI.resetting_stmt := CoinPI.resetting
#print axioms CoinPI.resetting
example : CoinPI.clock_next_stmt := CoinPI.clock_next
#print axioms CoinPI.clock_next
example : CoinPI.clock_switch_stmt := CoinPI.clock_switch
#print axioms CoinPI.clock_switch
example : CoinPI.active_actions_stmt := CoinPI.active_actions
#print axioms CoinPI.active_actions
example : CoinPI.active_switch_stmt := CoinPI.active_switch
#print axioms CoinPI.active_switch
example : CoinPI.wait_actions_stmt := CoinPI.wait_actions
#print axioms CoinPI.wait_actions
example : CoinPI.wait_switch_stmt := CoinPI.wait_switch
#print axioms CoinPI.wait_switch
example : CoinPI.trigger_stmt := CoinPI.trigger
#print axioms CoinPI.trigger
example : CoinPI.both_moves_stmt := CoinPI.both_moves
#print axioms CoinPI.both_moves
example : CoinPI.lead_choices_stmt := CoinPI.lead_choices
#print axioms CoinPI.lead_choices
example : CoinPI.carry_score_stmt := CoinPI.carry_score
#print axioms CoinPI.carry_score
example : CoinPI.head_score_stmt := CoinPI.head_score
#print axioms CoinPI.head_score
example : CoinPI.cold_score_stmt := CoinPI.cold_score
#print axioms CoinPI.cold_score
example : CoinPI.first_head_stmt := CoinPI.first_head
#print axioms CoinPI.first_head
example : CoinPI.first_carried_stmt := CoinPI.first_carried
#print axioms CoinPI.first_carried
example : CoinPI.first_idle_stmt := CoinPI.first_idle
#print axioms CoinPI.first_idle
example : CoinPI.small_k_stmt := CoinPI.small_k
#print axioms CoinPI.small_k
example : CoinPI.below_head_stmt := CoinPI.below_head
#print axioms CoinPI.below_head
example : CoinPI.past_head_stmt := CoinPI.past_head
#print axioms CoinPI.past_head
example : CoinPI.first_value_stmt := CoinPI.first_value
#print axioms CoinPI.first_value
example : CoinPI.first_prefix_stmt := CoinPI.first_prefix
#print axioms CoinPI.first_prefix
example : CoinPI.lead_before_stmt := CoinPI.lead_before
#print axioms CoinPI.lead_before
example : CoinPI.lead_at_stmt := CoinPI.lead_at
#print axioms CoinPI.lead_at
example : CoinPI.lead_incoming_stmt := CoinPI.lead_incoming
#print axioms CoinPI.lead_incoming
example : CoinPI.lead_beyond_stmt := CoinPI.lead_beyond
#print axioms CoinPI.lead_beyond
example : CoinPI.prefix_readout_stmt := CoinPI.prefix_readout
#print axioms CoinPI.prefix_readout
example : CoinPI.all_comparisons_stmt := CoinPI.all_comparisons
#print axioms CoinPI.all_comparisons
example : CoinPI.strict_change_stmt := CoinPI.strict_change
#print axioms CoinPI.strict_change
example : CoinPI.one_round_stmt := CoinPI.one_round
#print axioms CoinPI.one_round
example : CoinPI.join_runs_stmt := CoinPI.join_runs
#print axioms CoinPI.join_runs
example : CoinPI.rest_of_word_stmt := CoinPI.rest_of_word
#print axioms CoinPI.rest_of_word
example : CoinPI.one_word_stmt := CoinPI.one_word
#print axioms CoinPI.one_word
example : CoinPI.num_cap_stmt := CoinPI.num_cap
#print axioms CoinPI.num_cap
example : CoinPI.all_set_stmt := CoinPI.all_set
#print axioms CoinPI.all_set
example : CoinPI.all_clear_stmt := CoinPI.all_clear
#print axioms CoinPI.all_clear
example : CoinPI.carry_stmt := CoinPI.carry
#print axioms CoinPI.carry
example : CoinPI.gap_or_full_stmt := CoinPI.gap_or_full
#print axioms CoinPI.gap_or_full
example : CoinPI.counter_path_stmt := CoinPI.counter_path
#print axioms CoinPI.counter_path
example : CoinPI.starting_policy_stmt := CoinPI.starting_policy
#print axioms CoinPI.starting_policy
example : CoinPI.reach_full_stmt := CoinPI.reach_full
#print axioms CoinPI.reach_full
example : CoinPI.duration_bound_stmt := CoinPI.duration_bound
#print axioms CoinPI.duration_bound
example : CoinPI.final_stable_stmt := CoinPI.final_stable
#print axioms CoinPI.final_stable
example : CoinPI.stable_path_stmt := CoinPI.stable_path
#print axioms CoinPI.stable_path
example : CoinPI.membership_stmt := CoinPI.membership
#print axioms CoinPI.membership
example : CoinPI.line_size_stmt := CoinPI.line_size
#print axioms CoinPI.line_size
example : CoinPI.bank_size_stmt := CoinPI.bank_size
#print axioms CoinPI.bank_size
example : CoinPI.banks_size_stmt := CoinPI.banks_size
#print axioms CoinPI.banks_size
example : CoinPI.tagged_stmt := CoinPI.tagged
#print axioms CoinPI.tagged
example : CoinPI.graph_size_stmt := CoinPI.graph_size
#print axioms CoinPI.graph_size
example : CoinPI.toss_ok_stmt := CoinPI.toss_ok
#print axioms CoinPI.toss_ok
example : CoinPI.coin_shape_stmt := CoinPI.coin_shape
#print axioms CoinPI.coin_shape
example : CoinPI.strictly_inside_stmt := CoinPI.strictly_inside
#print axioms CoinPI.strictly_inside
example : CoinPI.backup_order_stmt := CoinPI.backup_order
#print axioms CoinPI.backup_order
example : CoinPI.backup_bounded_stmt := CoinPI.backup_bounded
#print axioms CoinPI.backup_bounded
example : CoinPI.hit_bounds_stmt := CoinPI.hit_bounds
#print axioms CoinPI.hit_bounds
example : CoinPI.hit_order_stmt := CoinPI.hit_order
#print axioms CoinPI.hit_order
example : CoinPI.convergence_stmt := CoinPI.convergence
#print axioms CoinPI.convergence
example : CoinPI.backup_limit_stmt := CoinPI.backup_limit
#print axioms CoinPI.backup_limit
example : CoinPI.harmonic_reach_stmt := CoinPI.harmonic_reach
#print axioms CoinPI.harmonic_reach
example : CoinPI.maximum_principle_stmt := CoinPI.maximum_principle
#print axioms CoinPI.maximum_principle
example : CoinPI.unique_value_stmt := CoinPI.unique_value
#print axioms CoinPI.unique_value
example : CoinPI.absorption_stmt := CoinPI.absorption
#print axioms CoinPI.absorption
example : CoinPI.chain_identity_stmt := CoinPI.chain_identity
#print axioms CoinPI.chain_identity
example : CoinPI.aliases_stmt := CoinPI.aliases
#print axioms CoinPI.aliases
example : CoinPI.fixed_tosses_stmt := CoinPI.fixed_tosses
#print axioms CoinPI.fixed_tosses
example : CoinPI.restored_score_stmt := CoinPI.restored_score
#print axioms CoinPI.restored_score
example : CoinPI.restored_offers_stmt := CoinPI.restored_offers
#print axioms CoinPI.restored_offers
example : CoinPI.actual_moves_stmt := CoinPI.actual_moves
#print axioms CoinPI.actual_moves
example : CoinPI.evaluation_stmt := CoinPI.evaluation
#print axioms CoinPI.evaluation
example : CoinPI.measured_ok_stmt := CoinPI.measured_ok
#print axioms CoinPI.measured_ok
example : CoinPI.extract_row_stmt := CoinPI.extract_row
#print axioms CoinPI.extract_row
example : CoinPI.decode_rows_stmt := CoinPI.decode_rows
#print axioms CoinPI.decode_rows
example : CoinPI.feasible_center_stmt := CoinPI.feasible_center
#print axioms CoinPI.feasible_center
example : CoinPI.parallel_step_stmt := CoinPI.parallel_step
#print axioms CoinPI.parallel_step
example : CoinPI.same_reach_stmt := CoinPI.same_reach
#print axioms CoinPI.same_reach
example : CoinPI.howard_step_stmt := CoinPI.howard_step
#print axioms CoinPI.howard_step
example : CoinPI.actual_change_stmt := CoinPI.actual_change
#print axioms CoinPI.actual_change
example : CoinPI.strict_gain_stmt := CoinPI.strict_gain
#print axioms CoinPI.strict_gain
example : CoinPI.tape_stmt := CoinPI.tape
#print axioms CoinPI.tape
example : CoinPI.zero_actions_stmt := CoinPI.zero_actions
#print axioms CoinPI.zero_actions
example : CoinPI.robust_count_stmt := CoinPI.robust_count
#print axioms CoinPI.robust_count
example : CoinPI.agree_value_stmt := CoinPI.agree_value
#print axioms CoinPI.agree_value
example : CoinPI.same_successor_stmt := CoinPI.same_successor
#print axioms CoinPI.same_successor
example : CoinPI.same_change_stmt := CoinPI.same_change
#print axioms CoinPI.same_change
example : CoinPI.exact_length_stmt := CoinPI.exact_length
#print axioms CoinPI.exact_length
example : CoinPI.states_interval_stmt := CoinPI.states_interval
#print axioms CoinPI.states_interval
example : CoinPI.small_radii_stmt := CoinPI.small_radii
#print axioms CoinPI.small_radii
example : CoinPI.exponential_stmt := CoinPI.exponential
#print axioms CoinPI.exponential
example : CoinPI.robust_reachability_stmt := CoinPI.robust_reachability
#print axioms CoinPI.robust_reachability
example : CoinPI.unbounded_sizes_stmt := CoinPI.unbounded_sizes
#print axioms CoinPI.unbounded_sizes

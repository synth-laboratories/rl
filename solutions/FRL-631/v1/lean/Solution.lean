import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When the policy chooses the test

We describe a finite comparison tree. A node compares two continuation
laws by measuring their shorter tests. The empirical parent experiment
and the empirical experiment after resetting a window need not agree.
A branch can lead to a marked window. At that point a cost of two permits
the comparison to stop altogether. Each node may have a different
finite alphabet, depth of observation and reward function.

The main theorem bounds the error for a bounded terminal statistic
over the whole tree. It takes as input local accuracy and visibility,
not a recurrence for the error of the tree. A later argument bounds
covers of disjoint pairs by rectangles avoiding single intersections.
-/

namespace AdaptiveTests
noncomputable section
open Finset

abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n m d : ℕ}

def mean (p x : Vec n) : ℝ := ∑ i, p i * x i
def Prob (p : Vec n) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1
def unitTest (x : Vec n) : Prop := ∀ i, |x i| ≤ 1
def dist (x y : Vec n) : ℝ := ∑ i, |x i - y i|
def scale (r : ℝ) (x : Vec n) : Vec n := fun i => r*x i

def mean_add_stmt : Prop :=
  ∀ {n} (p x y : Vec n), mean p (fun i => x i + y i) = mean p x + mean p y

theorem mean_add : mean_add_stmt := by
  intro n p x y
  simp only [mean, mul_add, Finset.sum_add_distrib]

def mean_sub_stmt : Prop :=
  ∀ {n} (p x y : Vec n), mean p x - mean p y = mean p (fun i => x i - y i)

theorem mean_sub : mean_sub_stmt := by
  intro n p x y
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

def mean_mono_stmt : Prop :=
  ∀ {n} {p x y : Vec n}, (∀ i, 0 ≤ p i) → (∀ i, x i ≤ y i) → mean p x ≤ mean p y

theorem mean_mono : mean_mono_stmt := by
  intro n p x y hp h
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

def mean_const_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ r, mean p (fun _ => r) = r

theorem mean_const : mean_const_stmt := by
  intro n p hp r
  unfold mean
  rw [← Finset.sum_mul, hp.2, one_mul]

def mean_abs_stmt : Prop :=
  ∀ {n} {p : Vec n}, (∀ i, 0 ≤ p i) → ∀ x, |mean p x| ≤ mean p (fun i => |x i|)

theorem mean_abs : mean_abs_stmt := by
  intro n p hp x
  unfold mean
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hp i)]

def value_limit_stmt : Prop :=
  ∀ {n} {p x : Vec n}, Prob p → unitTest x → |mean p x| ≤ 1

theorem value_limit : value_limit_stmt := by
  intro n p x hp hx
  apply (mean_abs hp.1 x).trans
  exact (mean_mono (x := fun i => |x i|) (y := fun _ => 1) hp.1 hx).trans_eq (mean_const hp 1)

def dual_test_stmt : Prop :=
  ∀ {n} (p q : Vec n) {x : Vec n}, unitTest x →
    |mean p x - mean q x| ≤ dist p q

theorem dual_test : dual_test_stmt := by
  intro n p q x hx
  unfold mean dist
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i)

def distance_range_stmt : Prop :=
  ∀ {n} {p q : Vec n}, Prob p → Prob q → 0 ≤ dist p q ∧ dist p q ≤ 2

theorem distance_range : distance_range_stmt := by
  intro n p q hp hq
  constructor
  · exact Finset.sum_nonneg fun i _ => abs_nonneg _
  calc
    _ ≤ ∑ i, (p i + q i) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hp.1 i),
        abs_of_nonneg (hq.1 i)] using (abs_sub_le (p i) 0 (q i))
    _ = 2 := by rw [Finset.sum_add_distrib, hp.2, hq.2]; norm_num

def distance_chain_stmt : Prop :=
  ∀ {n} (p q r : Vec n), dist p r ≤ dist p q + dist q r

theorem distance_chain : distance_chain_stmt := by
  intro n p q r
  unfold dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (p i) (q i) (r i)

def distance_flip_stmt : Prop :=
  ∀ {n} (p q : Vec n), dist p q = dist q p

theorem distance_flip : distance_flip_stmt := by
  intro n p q
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm (p i) (q i)

def same_scale_stmt : Prop :=
  ∀ {n} (x y : Vec n) {a : ℝ}, 0 ≤ a → dist (scale a x) (scale a y) = a*dist x y

theorem same_scale : same_scale_stmt := by
  intro n x y a ha
  simp only [dist, scale, ← mul_sub, abs_mul, abs_of_nonneg ha, Finset.mul_sum]

def changed_mass_stmt : Prop :=
  ∀ {n} {x : Vec n}, Prob x → ∀ a b, dist (scale a x) (scale b x) = |a-b|

theorem changed_mass : changed_mass_stmt := by
  intro n x hx a b
  calc
    _ = ∑ i, |a-b| * x i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [scale, ← sub_mul, abs_mul, abs_of_nonneg (hx.1 i)]
    _ = _ := by rw [← Finset.mul_sum, hx.2, mul_one]

def reset_change_stmt : Prop :=
  ∀ {n} {x y : Vec n}, Prob x → ∀ {a b ε : ℝ}, 0 ≤ b → dist x y ≤ ε →
    dist (scale a x) (scale b y) ≤ |a-b| + b*ε

theorem reset_change : reset_change_stmt := by
  intro n x y hx a b ε hb he
  apply (distance_chain _ (scale b x) _).trans
  rw [changed_mass hx, same_scale _ _ hb]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hb)

def triangle_four_stmt : Prop :=
  ∀ {n} (a b c d : Vec n), dist a d ≤ dist b c + dist a b + dist d c

theorem triangle_four : triangle_four_stmt := by
  intro n a b c d
  have h := distance_chain a b d
  have h' := distance_chain b c d
  rw [distance_flip d c]
  linarith only [h, h']

def short_change_stmt : Prop :=
  ∀ {m} (x y u v : Vec m) {p q ε : ℝ}, 0 ≤ p → 0 ≤ q → Prob y → dist y v ≤ ε →
    p * dist x y ≤ q * dist u v + dist (scale p x) (scale q u) + |p-q| + q*ε

theorem short_change : short_change_stmt := by
  intro m x y u v p q ε hp hq hy he
  have h := triangle_four (scale p x) (scale q u) (scale q v) (scale p y)
  rw [same_scale _ _ hp, same_scale _ _ hq] at h
  linarith only [h, reset_change hy (a := p) hq he]

def marked_change_stmt : Prop :=
  ∀ {m} {x y : Vec m} {p q ε b : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ ε → 0 ≤ b →
    Prob x → Prob y → p * dist x y ≤ 2*q + b + 2*|p-q| + q*ε

theorem marked_change : marked_change_stmt := by
  intro m x y p q ε b hp hq he hb hx hy
  linarith only [mul_le_mul_of_nonneg_left (distance_range hx hy).2 hp,
    le_abs_self (p-q), mul_nonneg hq he, hb]

/-- A prefix map can encode any short experiment on the same path space. -/
def marginal (f : Fin d → Fin m) (p : Vec d) : Vec m :=
  fun j => ∑ i, if f i = j then p i else 0

def image_mass_stmt : Prop :=
  ∀ {d m} (f : Fin d → Fin m) {p : Vec d}, Prob p → Prob (marginal f p)

theorem image_mass : image_mass_stmt := by
  intro d m f p hp
  constructor
  · intro j
    apply Finset.sum_nonneg
    intro i _
    split
    · exact hp.1 i
    · exact le_rfl
  · unfold marginal
    rw [Finset.sum_comm]
    simpa using hp.2

def shorter_paths_stmt : Prop :=
  ∀ {d m} (f : Fin d → Fin m) (p q : Vec d),
    dist (marginal f p) (marginal f q) ≤ dist p q

theorem shorter_paths : shorter_paths_stmt := by
  intro d m f p q
  unfold dist marginal
  calc
    _ ≤ ∑ j, ∑ i, if f i = j then |p i - q i| else 0 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      by_cases e : f i = j <;> simp [e]
    _ = _ := by rw [Finset.sum_comm]; simp

/-- A fixed policy chooses the action for each observation.
    For each possible outcome we retain full conditional paths and
    their projection onto the shorter observation experiment. -/
structure Link (n m d : ℕ) where
  p : Vec n
  q : Vec n
  current : Fin n → Vec d
  restart : Fin n → Vec d
  reward : Fin n → Vec d
  read : Fin n → Fin d → Fin m
  estimated : Fin n → Vec m
  fresh : Fin n → Vec m
  marked : Fin n → Bool

def old (e : Link n m d) (i : Fin n) := marginal (e.read i) (e.current i)
def newLaw (e : Link n m d) (i : Fin n) := marginal (e.read i) (e.restart i)
def jointError (e : Link n m d) (i : Fin n) :=
  dist (scale (e.p i) (old e i)) (scale (e.q i) (e.estimated i))

def price (e : Link n m d) (i : Fin n) :=
  if e.marked i then 2 else dist (e.estimated i) (e.fresh i)

def charge (e : Link n m d) := mean e.q (price e)
def truth (e : Link n m d) (i : Fin n) := mean (e.current i) (e.reward i)
def continued (e : Link n m d) (i : Fin n) := mean (e.restart i) (e.reward i)
def now (e : Link n m d) := mean e.p (truth e)
def residual (e : Link n m d) := mean e.p fun i => dist (old e i) (newLaw e i)

structure Ready (e : Link n m d) (C η : ℝ) : Prop where
  input : Prob e.p
  fit : Prob e.q
  law : ∀ i, Prob (e.current i)
  reset : ∀ i, Prob (e.restart i)
  bounded : ∀ i, unitTest (e.reward i)
  short : ∀ i, Prob (e.estimated i)
  fitted : ∀ i, Prob (e.fresh i)
  visible : ∀ i, dist (e.current i) (e.restart i) ≤ C * dist (old e i) (newLaw e i)
  marginalError : dist e.p e.q ≤ η
  table : (∑ i, jointError e i) ≤ η
  successor : ∀ i, e.marked i = false → dist (newLaw e i) (e.fresh i) ≤ η

def branch_residual_stmt : Prop :=
  ∀ {n m d} {e : Link n m d} {C η}, Ready e C η → 0 ≤ η → ∀ i,
   e.p i * dist (old e i) (newLaw e i) ≤
   e.q i * price e i + jointError e i + 2*|e.p i-e.q i| + e.q i*η

theorem branch_residual : branch_residual_stmt := by
  intro n m d e C η h he i
  have a : Prob (old e i) := image_mass _ (h.law i)
  have b : Prob (newLaw e i) := image_mass _ (h.reset i)
  have hp := h.input.1 i
  have hq := h.fit.1 i
  cases hs : e.marked i with
  | false =>
    have t := short_change (old e i) (newLaw e i) (e.estimated i) (e.fresh i)
      hp hq b (h.successor i hs)
    simp only [price, hs, Bool.false_eq_true, if_false, jointError]
    linarith only [t, abs_nonneg (e.p i-e.q i)]
  | true =>
    have hn : 0 ≤ jointError e i := by
      unfold jointError dist
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    simpa only [price, hs, if_true, mul_comm (e.q i) 2] using
      (marked_change hp hq he hn a b)

def residual_cost_stmt : Prop :=
  ∀ {n m d} {e : Link n m d} {C η}, Ready e C η → 0 ≤ η →
    residual e ≤ charge e + 5*η

theorem residual_cost : residual_cost_stmt := by
  intro n m d e C η h he
  have a := Finset.sum_le_sum (s := univ) fun i _ => branch_residual h he i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    h.fit.2, one_mul] at a
  have b := h.marginalError
  unfold dist at b
  unfold residual charge mean
  linarith only [a, h.table, b, he]

def estimate_range_stmt : Prop :=
  ∀ {n m d} {e : Link n m d} {C η}, Ready e C η →
    0 ≤ charge e ∧ charge e ≤ 2

theorem estimate_range : estimate_range_stmt := by
  intro n m d e C η h
  have hc (i : Fin n) : 0 ≤ price e i ∧ price e i ≤ 2 := by
    unfold price
    split
    · norm_num
    · exact distance_range (h.short i) (h.fitted i)
  constructor
  · unfold charge mean
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h.fit.1 i) (hc i).1
  · exact (mean_mono (x := price e) (y := fun _ => 2)
      h.fit.1 (fun i => (hc i).2)).trans_eq (mean_const h.fit 2)

def continuation_locked_stmt : Prop :=
  ∀ {n m d} {e : Link n m d} {C η}, Ready e C η →
    unitTest (continued e) ∧ unitTest (truth e)

theorem continuation_locked : continuation_locked_stmt := by
  intro n m d e C η h
  exact ⟨fun i => value_limit (h.reset i) (h.bounded i),
    fun i => value_limit (h.law i) (h.bounded i)⟩

def full_replacement_stmt : Prop :=
  ∀ {n m d} {e : Link n m d} {C η}, Ready e C η →
    |now e - mean e.p (continued e)| ≤ C*residual e

theorem full_replacement : full_replacement_stmt := by
  intro n m d e C η h
  unfold now
  rw [mean_sub]
  apply (mean_abs h.input.1 _).trans
  unfold residual mean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hu := (dual_test (e.current i) (e.restart i) (h.bounded i)).trans (h.visible i)
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hu (h.input.1 i)

def sum_three_stmt : Prop :=
  ∀ x y v w : ℝ, |x-w| ≤ |x-y| + |y-v| + |v-w|

theorem sum_three : sum_three_stmt := by
  intro x y v w
  exact (abs_sub_le x v w).trans (add_le_add (abs_sub_le x y v) le_rfl)

def iterate_error_stmt : Prop :=
  ∀ {n} {p y z c : Vec n} {C r : ℝ}, Prob p → (∀ i, |y i-z i| ≤ C*c i + r) →
    |mean p y - mean p z| ≤ C*mean p c + r

theorem iterate_error : iterate_error_stmt := by
  intro n p y z c C r hp hb
  rw [mean_sub]
  apply (mean_abs hp.1 _).trans
  apply (mean_mono (x := fun i => |y i-z i|) (y := fun i => C*c i + r) hp.1 hb).trans
  rw [mean_add p (fun i => C*c i) (fun _ => r), mean_const hp r]
  unfold mean
  rw [Finset.mul_sum]
  exact add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ =>
    mul_left_comm (p i) C (c i))) le_rfl

def one_layer_stmt : Prop :=
  ∀ {n m d} {e : Link n m d} {C η r : ℝ} {y c : Vec n},
    Ready e C η → 1 ≤ C → 0 ≤ η →
    (∀ i, |continued e i-y i| ≤ C*c i + r) →
    |now e - mean e.q y| ≤ C*(charge e + mean e.q c) + 6*C*η + r

theorem one_layer : one_layer_stmt := by
  intro n m d e C η r y c h hc he hb
  have h₁ := (full_replacement h).trans
    (mul_le_mul_of_nonneg_left (residual_cost h he) (by linarith only [hc]))
  have h₂ := (dual_test e.p e.q (continuation_locked h).1).trans h.marginalError
  have h₃ := iterate_error (y := continued e) (z := y) (c := c) h.fit hb
  apply (sum_three _ (mean e.p (continued e)) (mean e.q (continued e)) _).trans
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_right hc he]

/-- A tree is evaluated from its leaves. A stop disposes of the whole
remaining comparison at a marked window. At a node each child's
reference value must equal the expectation under the reset law. -/
inductive Comparison (C η : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop where
  | leaf (x : ℝ) : Comparison C η 0 x x 0
  | stop (k : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Comparison C η (k+1) x y 2
  | join {k n m d : ℕ} (e : Link n m d) (y c : Vec n)
      (valid : Ready e C η)
      (child : ∀ i, Comparison C η k (continued e i) (y i) (c i)) :
    Comparison C η (k+1) (now e) (mean e.q y) (charge e + mean e.q c)

def local_certificate_stmt : Prop :=
  ∀ {C η : ℝ} {H : ℕ} {x y cost : ℝ}, 1 ≤ C → 0 ≤ η →
    Comparison C η H x y cost →
    |x-y| ≤ C*cost + 6*C*H*η

theorem local_certificate : local_certificate_stmt := by
  intro C η H x y cost hc he tree
  induction tree with
  | leaf x => simp
  | @stop k x y hx hy =>
    have hb := abs_sub_le x 0 y
    rw [sub_zero, zero_sub, abs_neg] at hb
    have hp : 0 ≤ 6*C*((k+1:ℕ):ℝ)*η := by
      have : 0 ≤ C := by linarith only [hc]
      positivity
    linarith only [hb, hx, hy, hc, hp]
  | @join k n m d e y c valid child ih =>
    have hj := one_layer (r := 6*C*k*η) (y := y) (c := c) valid hc he ih
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hj]

def accumulated_charge_stmt : Prop :=
  ∀ {C η : ℝ} {k : ℕ} {x y cost : ℝ}, Comparison C η k x y cost → 0 ≤ cost

theorem accumulated_charge : accumulated_charge_stmt := by
  intro C η k x y cost t
  induction t with
  | leaf => exact le_rfl
  | stop => norm_num
  | @join k n m d e y c valid child ih =>
    apply add_nonneg (estimate_range valid).1
    unfold mean
    exact Finset.sum_nonneg fun i _ => mul_nonneg (valid.fit.1 i) (ih i)

def choose_policy_stmt : Prop :=
  ∀ {C η θ x x' y y' c c' : ℝ} {H : ℕ},
    1 ≤ C → 0 ≤ η → Comparison C η H x x' c → Comparison C η H y y' c' →
    c ≤ θ → c' ≤ θ → x' ≤ y' →
    x-y ≤ 2*(C*θ+6*C*H*η)

theorem choose_policy : choose_policy_stmt := by
  intro C η θ x x' y y' c c' H hc he hx hy h₁ h₂ hu
  have hc0 : 0 ≤ C := by linarith only [hc]
  have h := (abs_le.mp (local_certificate hc he hx)).2
  have g := (abs_le.mp (local_certificate hc he hy)).1
  linarith only [h,g,hu,mul_le_mul_of_nonneg_left h₁ hc0,
    mul_le_mul_of_nonneg_left h₂ hc0]

def sign_choice (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

def attaining_test_stmt : Prop :=
  ∀ {n} (p q : Vec n), ∃ x, unitTest x ∧ mean p x - mean q x = dist p q

theorem attaining_test : attaining_test_stmt := by
  intro n p q
  refine ⟨fun i => sign_choice (p i - q i), ?_, ?_⟩
  · intro i
    change |sign_choice (p i-q i)| ≤ 1
    unfold sign_choice
    split <;> norm_num
  · unfold mean dist
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [← sub_mul, sign_choice]
    split
    · rename_i h
      rw [mul_one, abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      ring

def uniform_model_stmt : Prop :=
  ∀ {n H} (p q : Vec n) {C η θ : ℝ}, 1 ≤ C → 0 ≤ η →
    (∀ x, unitTest x → ∃ cost, cost ≤ θ ∧
      Comparison C η H (mean p x) (mean q x) cost) →
    dist p q ≤ C*θ + 6*C*H*η

theorem uniform_model : uniform_model_stmt := by
  intro n H p q C η θ hc he ha
  obtain ⟨x,hx,hv⟩ := attaining_test p q
  obtain ⟨cost, hb, ht⟩ := ha x hx
  rw [← hv]
  apply le_trans (le_abs_self _) ((local_certificate hc he ht).trans _)
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by linarith only [hc])) le_rfl

/-- A genuine unmarked node, with different references and a
    tight certificate. The observation is certain but the subsequent
    two-outcome statistic changes under the reset. -/
def binary (b : Bool) : Vec 2 :=
  fun i => if b then (if i = 0 then 1 else 0) else (if i = 0 then 0 else 1)

def exampleNode : Link 1 2 2 where
  p := fun _ => 1
  q := fun _ => 1
  current := fun _ => binary true
  restart := fun _ => binary false
  reward := fun _ => fun i => if i = 0 then 1 else -1
  read := fun _ => id
  estimated := fun _ => binary true
  fresh := fun _ => binary false
  marked := fun _ => false

def reset_example_stmt : Prop :=
  Ready exampleNode 1 0

theorem reset_example : reset_example_stmt := by
  constructor
  · norm_num [Prob, exampleNode]
  · norm_num [Prob, exampleNode]
  · intro i; constructor
    · intro j; fin_cases j <;> norm_num [exampleNode, binary]
    · norm_num [exampleNode, binary, Fin.sum_univ_two]
  · intro i; constructor
    · intro j; fin_cases j <;> norm_num [exampleNode, binary]
    · norm_num [exampleNode, binary, Fin.sum_univ_two]
  · intro i j; fin_cases j <;> norm_num [exampleNode]
  · intro i; constructor
    · intro j; fin_cases j <;> norm_num [exampleNode, binary]
    · norm_num [exampleNode, binary, Fin.sum_univ_two]
  · intro i; constructor
    · intro j; fin_cases j <;> norm_num [exampleNode, binary]
    · norm_num [exampleNode, binary, Fin.sum_univ_two]
  · intro i; norm_num [dist, old, newLaw, marginal, exampleNode, binary, Fin.sum_univ_two]
  · norm_num [dist, exampleNode]
  · norm_num [jointError, dist, scale, old, marginal, exampleNode, binary, Fin.sum_univ_two]
  · intro i _
    norm_num [newLaw, marginal, dist, exampleNode, binary, Fin.sum_univ_two]

def tight_example_stmt : Prop :=
  Comparison 1 0 1 1 (-1) 2 ∧
  ¬ ∃ c, c < 2 ∧ Comparison 1 0 1 1 (-1) c

theorem tight_example : tight_example_stmt := by
  constructor
  · have t := Comparison.join exampleNode (continued exampleNode) (fun _ => 0)
      reset_example (fun i => Comparison.leaf (continued exampleNode i))
    norm_num [now, mean, truth, continued, charge, price, exampleNode, binary, dist,
      Fin.sum_univ_two] at t
    exact t
  · rintro ⟨c, hc, t⟩
    have h := local_certificate (by norm_num) (by norm_num) t
    norm_num at h
    linarith

/- Counting disjoint pairs. The recursive traversal has exactly three
   choices at every position. We do not enumerate all pairs and then
   infer their count from computational evidence. -/
inductive Mask : ℕ → Type where
  | empty : Mask 0
  | push {n} (bit : Bool) (rest : Mask n) : Mask (n+1)

def lo (x : Mask n) := Mask.push false x
def hi (x : Mask n) := Mask.push true x

def overlap : {n : ℕ} → Mask n → Mask n → ℕ
  | 0, .empty, .empty => 0
  | _+1, .push a x, .push b y => (if a && b then 1 else 0) + overlap x y

abbrev Table (n : ℕ) := Mask n → Mask n → ℕ
def stepCount (f : Table (n+1)) : Table n :=
  fun x y => f (lo x) (lo y) + f (lo x) (hi y) + f (hi x) (lo y)

def countPairs : (n : ℕ) → Table n → ℕ
  | 0, f => f Mask.empty Mask.empty
  | n+1, f => countPairs n (stepCount f)

def overlap_cases_stmt : Prop :=
  ∀ {n} (x y : Mask n),
    overlap (lo x) (lo y) = overlap x y ∧
    overlap (lo x) (hi y) = overlap x y ∧
    overlap (hi x) (lo y) = overlap x y ∧
    overlap (hi x) (hi y) = 1+overlap x y

theorem overlap_cases : overlap_cases_stmt := by
  intro n x y
  simp [overlap, lo, hi]

def count_mono_stmt : Prop :=
  ∀ n (f g : Table n), (∀ x y, overlap x y = 0 → f x y ≤ g x y) →
    countPairs n f ≤ countPairs n g

theorem count_mono : count_mono_stmt := by
  intro n
  induction n with
  | zero =>
    intro f g h
    exact h .empty .empty rfl
  | succ n ih =>
    intro f g h
    apply ih (stepCount f) (stepCount g)
    intro x y e
    obtain ⟨h₁,h₂,h₃,_⟩ := overlap_cases x y
    exact Nat.add_le_add (Nat.add_le_add (h _ _ (h₁.trans e)) (h _ _ (h₂.trans e)))
      (h _ _ (h₃.trans e))

def count_add_stmt : Prop :=
  ∀ n (f g : Table n), countPairs n (fun x y => f x y + g x y) =
    countPairs n f + countPairs n g

theorem count_add : count_add_stmt := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro f g
    simp only [countPairs]
    rw [← ih (stepCount f) (stepCount g)]
    apply congrArg (countPairs n)
    funext x y
    simp only [stepCount]
    ring

def total_disjoint_stmt : Prop :=
  ∀ n (k : ℕ), countPairs n (fun _ _ => k) = 3^n*k

theorem total_disjoint : total_disjoint_stmt := by
  intro n
  induction n with
  | zero => intro k; simp [countPairs]
  | succ n ih =>
    intro k
    change countPairs n (fun _ _ => k+k+k) = _
    rw [ih, pow_succ]
    ring

def count_sum_stmt : Prop :=
  ∀ n k (f : Fin k → Table n), countPairs n (fun x y => ∑ i, f i x y) =
    ∑ i, countPairs n (f i)

theorem count_sum : count_sum_stmt := by
  intro n k
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    have hs : stepCount (fun x y => ∑ i, f i x y) =
        fun x y => ∑ i, stepCount (f i) x y := by
      funext x y
      simp only [stepCount, Finset.sum_add_distrib]
    rw [countPairs, hs, ih (fun i => stepCount (f i))]
    rfl

def flag (x : Prop) : ℕ := by
  classical
  exact if x then 1 else 0

def rectangle (A B : Mask n → Prop) : Table n := fun x y => flag (A x ∧ B y)
def Avoid (A B : Mask n → Prop) : Prop :=
  ∀ x y, A x → B y → overlap x y ≠ 1

def three_lifts_stmt : Prop :=
  ∀ a b c d : Prop, ¬(b ∧ d) →
    flag (a ∧ c) + flag (a ∧ d) + flag (b ∧ c) ≤
      flag (a ∧ (c ∨ d)) + flag ((a ∨ b) ∧ c)

theorem three_lifts : three_lifts_stmt := by
  intro a b c d h
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    by_cases hd : d <;> simp [flag, ha, hb, hc, hd] at h ⊢

def first_projection_stmt : Prop :=
  ∀ {n} {A B : Mask (n+1) → Prop}, Avoid A B →
    Avoid (fun x => A (lo x)) (fun y => B (lo y) ∨ B (hi y))

theorem first_projection : first_projection_stmt := by
  intro n A B h x y hx hy
  obtain ⟨e, e', _, _⟩ := overlap_cases x y
  rcases hy with hy | hy
  · exact fun hu => h _ _ hx hy (e.trans hu)
  · exact fun hu => h _ _ hx hy (e'.trans hu)

def second_projection_stmt : Prop :=
  ∀ {n} {A B : Mask (n+1) → Prop}, Avoid A B →
    Avoid (fun x => A (lo x) ∨ A (hi x)) (fun y => B (lo y))

theorem second_projection : second_projection_stmt := by
  intro n A B h x y hx hy
  obtain ⟨e, _, e', _⟩ := overlap_cases x y
  rcases hx with hx | hx
  · exact fun hu => h _ _ hx hy (e.trans hu)
  · exact fun hu => h _ _ hx hy (e'.trans hu)

def projection_cover_stmt : Prop :=
  ∀ {n} {A B : Mask (n+1) → Prop}, Avoid A B →
    countPairs (n+1) (rectangle A B) ≤
      countPairs n (rectangle (fun x => A (lo x)) (fun y => B (lo y) ∨ B (hi y))) +
      countPairs n (rectangle (fun x => A (lo x) ∨ A (hi x)) (fun y => B (lo y)))

theorem projection_cover : projection_cover_stmt := by
  intro n A B h
  rw [countPairs, ← count_add]
  apply count_mono
  intro x y hxy
  have hn : ¬(A (hi x) ∧ B (hi y)) := by
    rintro ⟨a,b⟩
    apply h _ _ a b
    rw [(overlap_cases x y).2.2.2, hxy]
  exact three_lifts (A (lo x)) (A (hi x)) (B (lo y)) (B (hi y)) hn

def single_rectangle_stmt : Prop :=
  ∀ n (A B : Mask n → Prop), Avoid A B → countPairs n (rectangle A B) ≤ 2^n

theorem single_rectangle : single_rectangle_stmt := by
  intro n
  induction n with
  | zero =>
    intro A B _
    simp only [countPairs, rectangle, flag, pow_zero]
    split <;> omega
  | succ n ih =>
    intro A B h
    apply (projection_cover h).trans
    have ha := ih _ _ (first_projection h)
    have hb := ih _ _ (second_projection h)
    rw [pow_succ]
    omega

def rectangle_cover_stmt : Prop :=
  ∀ {n s} (A B : Fin s → Mask n → Prop),
    (∀ k, Avoid (A k) (B k)) →
    (∀ x y, overlap x y = 0 → ∃ k, A k x ∧ B k y) → 3^n ≤ s*2^n

theorem rectangle_cover : rectangle_cover_stmt := by
  intro n s A B ha hb
  let R : Fin s → Table n := fun i => rectangle (A i) (B i)
  have block (x y : Mask n) (h : overlap x y = 0) : 1 ≤ ∑ i, R i x y := by
    obtain ⟨j,hx,hy⟩ := hb x y h
    have hj : R j x y = 1 := by simp [R, rectangle, flag, hx, hy]
    rw [← hj]
    exact Finset.single_le_sum (f := fun i => R i x y)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have t := count_mono n (fun _ _ => 1) (fun x y => ∑ i, R i x y) block
  rw [total_disjoint, mul_one, count_sum n s R] at t
  calc
    _ ≤ ∑ i, countPairs n (R i) := t
    _ ≤ ∑ _i : Fin s, 2^n := by
      exact Finset.sum_le_sum fun i _ => single_rectangle _ _ _ (ha i)
    _ = _ := by simp

def exact_realization_stmt : Prop :=
  ∀ {n s} (P Q : Fin s → Mask n → ℝ) {a : ℝ}, 0 < a →
    (∀ i x, 0 ≤ P i x) → (∀ i y, 0 ≤ Q i y) →
    (∀ x y, (∑ i, P i x * Q i y) = a * (1 - (overlap x y : ℝ))^2) →
    3^n ≤ s*2^n

theorem exact_realization : exact_realization_stmt := by
  intro n s P Q a ha hp hq ht
  apply rectangle_cover (n := n) (s := s)
    (fun i x => 0 < P i x) (fun i y => 0 < Q i y)
  · intro i x y h₁ h₂ hi
    have h := Finset.single_le_sum (s := univ) (f := fun j => P j x * Q j y)
      (fun j _ => mul_nonneg (hp j x) (hq j y)) (Finset.mem_univ i)
    have ht' := (mul_pos h₁ h₂).trans_le h
    rw [ht, hi] at ht'
    norm_num at ht'
  · intro x y hxy
    by_contra hn
    have hz (i : Fin s) : P i x * Q i y = 0 := by
      by_cases hx : 0 < P i x
      · have hy : ¬ 0 < Q i y := fun h => hn ⟨i, hx, h⟩
        rw [le_antisymm (le_of_not_gt hy) (hq i y), mul_zero]
      · rw [le_antisymm (le_of_not_gt hx) (hp i x), zero_mul]
    have h := ht x y
    simp [hz, hxy] at h
    linarith

/-! ### Conditional expectations on a finite experiment -/

def integral_scale_stmt : Prop :=
  ∀ {n} (p x : Vec n) (a : ℝ), mean p (fun i => a*x i) = a*mean p x

theorem integral_scale : integral_scale_stmt := by
  intro n p x a
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def mean_difference_stmt : Prop :=
  ∀ {n} (p x y : Vec n), mean p (fun i => x i-y i) = mean p x - mean p y

theorem mean_difference : mean_difference_stmt := by
  intro n p x y
  exact (mean_sub p x y).symm

def mean_positive_stmt : Prop :=
  ∀ {n} {p x : Vec n}, Prob p → (∀ i, 0 ≤ x i) → 0 ≤ mean p x

theorem mean_positive : mean_positive_stmt := by
  intro n p x h f
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i) (f i)

def variance_limit_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ f, (mean p f)^2 ≤ mean p (fun i => (f i)^2)

theorem variance_limit : variance_limit_stmt := by
  intro n p hp f
  have h := mean_mono (x := fun i => 2 * mean p f * f i)
    (y := fun i => (f i)^2 + (mean p f)^2) hp.1
    (fun i => by nlinarith only [sq_nonneg (f i - mean p f)])
  rw [integral_scale p f, mean_add p (fun i => (f i)^2) (fun _ => (mean p f)^2),
    mean_const hp] at h
  linarith only [h]

def root_mean_stmt : Prop :=
  ∀ {n} {p f : Vec n}, Prob p → (∀ i, 0 ≤ f i) →
    (mean p (fun i => Real.sqrt (f i)))^2 ≤ mean p f

theorem root_mean : root_mean_stmt := by
  intro n p f hp hf
  have h := variance_limit hp (fun i => Real.sqrt (f i))
  simpa only [Real.sq_sqrt (hf _)] using h

def center (p z : Vec n) := mean p z
def around (p z : Vec n) (a : ℝ) := mean p (fun i => |z i - a|)
def spread (p z : Vec n) := around p z (center p z)

def center_bound_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ z a, |center p z - a| ≤ around p z a

theorem center_bound : center_bound_stmt := by
  intro n p hp z a
  have h := mean_abs hp.1 (fun i => z i - a)
  rw [mean_difference p z (fun _ => a), mean_const hp] at h
  exact h

def spread_bounds_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ z a, 0 ≤ spread p z ∧ spread p z ≤ 2 * around p z a

theorem spread_bounds : spread_bounds_stmt := by
  intro n p hp z a
  constructor
  · exact mean_positive hp (fun i => abs_nonneg _)
  have h := mean_mono (x := fun i => |z i - center p z|)
    (y := fun i => |z i - a| + |a - center p z|) hp.1
    (fun i => abs_sub_le (z i) a (center p z))
  rw [mean_add p (fun i => |z i - a|) (fun _ => |a - center p z|),
    mean_const hp, abs_sub_comm a] at h
  change spread p z ≤ around p z a + |center p z - a| at h
  linarith only [h, center_bound hp z a]

/-- The posterior after the experiment may contain arbitrary signed
information in the terminal statistic. Each row is its conditional law
on a fixed finite set. -/
structure Split (p : Vec d) (q : Vec n) (T : Fin n → Vec d) : Prop where
  mass : Prob q
  rows : ∀ i, Prob (T i)
  tower : ∀ x, mean q (fun i => mean (T i) x) = mean p x

def next_center_stmt : Prop :=
  ∀ {n d} {p : Vec d} {q : Vec n} {T : Fin n → Vec d}, Split p q T →
    ∀ z, mean q (fun i => center (T i) z) = center p z

theorem next_center : next_center_stmt := by
  intro n d p q T h z
  exact h.tower z

def later_spread_stmt : Prop :=
  ∀ {n d} {p : Vec d} {q : Vec n} {T : Fin n → Vec d}, Split p q T →
    ∀ z a, mean q (fun i => spread (T i) z) ≤ 2 * around p z a

theorem later_spread : later_spread_stmt := by
  intro n d p q T h z a
  apply (mean_mono (x := fun i => spread (T i) z)
    (y := fun i => 2 * around (T i) z a) h.mass.1
    (fun i => (spread_bounds (h.rows i) z a).2)).trans
  rw [integral_scale q (fun i => around (T i) z a)]
  unfold around
  rw [h.tower]

def root_transport_stmt : Prop :=
  ∀ {n d} {p : Vec d} {q : Vec n} {T : Fin n → Vec d}, Split p q T →
    ∀ z, mean q (fun i => Real.sqrt (spread (T i) z)) ≤
      3/2 * Real.sqrt (spread p z)

theorem root_transport : root_transport_stmt := by
  intro n d p q T h z
  have hb := (root_mean (f := fun i => spread (T i) z) h.mass
    (fun i => (spread_bounds (h.rows i) z 0).1)).trans (later_spread h z (center p z))
  change _ ≤ 2*spread p z at hb
  have hn : 0 ≤ spread p z := by
    linarith only [hb, sq_nonneg (mean q (fun i => Real.sqrt (spread (T i) z)))]
  nlinarith only [hb, Real.sq_sqrt hn, hn, Real.sqrt_nonneg (spread p z)]

/-! ### The clipped quadratic as a supremum of tangents -/

def slope (x : ℝ) := if x < -65 then -65 else if 65 < x then 65 else x
def tangent (a x : ℝ) := a*x - a^2/2
def potential (x : ℝ) := tangent (slope x) x

def slope_range_stmt : Prop := ∀ x, |slope x| ≤ 65

theorem slope_range : slope_range_stmt := by
  intro x
  rw [abs_le]
  unfold slope
  split
  · norm_num
  split
  · norm_num
  constructor <;> linarith

def central_slope_stmt : Prop := ∀ {x}, |x| ≤ 64 → slope x = x

theorem central_slope : central_slope_stmt := by
  intro x h
  rw [abs_le] at h
  unfold slope
  split
  · linarith
  split
  · linarith
  rfl

def optimal_slope_stmt : Prop := ∀ x {v}, |v| ≤ 65 → tangent v x ≤ potential x

theorem optimal_slope : optimal_slope_stmt := by
  intro x v hv
  rw [abs_le] at hv
  unfold potential tangent slope
  split
  · rename_i hx
    have hm := mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hx.le)
    nlinarith only [hm, sq_nonneg (v+65)]
  split
  · rename_i hx
    have hm := mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hx.le)
    nlinarith only [hm, sq_nonneg (v-65)]
  nlinarith only [sq_nonneg (v-x)]

def potential_range_stmt : Prop := ∀ x, 0 ≤ potential x ∧ potential x ≤ 65*|x|

theorem potential_range : potential_range_stmt := by
  intro x
  constructor
  · simpa only [tangent, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div,
      sub_zero] using (optimal_slope x (v := 0) (by norm_num))
  have h := mul_le_mul_of_nonneg_right (slope_range x) (abs_nonneg x)
  rw [← abs_mul] at h
  unfold potential tangent
  linarith only [h, le_abs_self (slope x*x), sq_nonneg (slope x)]

def convex_increment_stmt : Prop :=
  ∀ x y, slope x*(y-x) ≤ potential y - potential x

theorem convex_increment : convex_increment_stmt := by
  intro x y
  have h := optimal_slope y (slope_range x)
  change _ ≤ potential y - tangent (slope x) x
  unfold tangent at *
  linarith only [h]

def shifted_increment_stmt : Prop :=
  ∀ {x a : ℝ}, |x| ≤ 64 → 0 ≤ a → a ≤ 1 → ∀ y,
    slope x*(y-x) + a*|y-x| - a^2/2 ≤ potential y - potential x

theorem shifted_increment : shifted_increment_stmt := by
  intro x a hx ha hb y
  change _ ≤ potential y - tangent (slope x) x
  rw [central_slope hx]
  have hc := abs_le.mp hx
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hr : |x+a| ≤ 65 := by rw [abs_le]; constructor <;> linarith
    have ht := optimal_slope y hr
    unfold tangent at *
    linarith only [ht]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have hr : |x-a| ≤ 65 := by rw [abs_le]; constructor <;> linarith
  have ht := optimal_slope y hr
  unfold tangent at *
  linarith only [ht]

def progress (q y : Vec n) (x : ℝ) := mean q (fun i => potential (y i)) - potential x

def no_loss_stmt : Prop :=
  ∀ {n} {q y : Vec n} {x}, Prob q → mean q y = x → 0 ≤ progress q y x

theorem no_loss : no_loss_stmt := by
  intro n q y x hq hm
  have h := mean_mono (x := fun i => slope x*(y i-x))
    (y := fun i => potential (y i) - potential x) hq.1
    (fun i => convex_increment x (y i))
  rw [integral_scale q (fun i => y i-x), mean_difference q y (fun _ => x),
    hm, mean_const hq, sub_self, mul_zero, mean_difference q
    (fun i => potential (y i)) (fun _ => potential x), mean_const hq] at h
  exact h

def movement_stmt : Prop :=
  ∀ {n} {q y : Vec n} {x a}, Prob q → mean q y = x → |x| ≤ 64 →
    0 ≤ a → a ≤ 1 → a * around q y x - a^2/2 ≤ progress q y x

theorem movement : movement_stmt := by
  intro n q y x a hq hm hx ha hb
  have h := mean_mono
    (x := fun i => slope x*(y i-x) + a*|y i-x| - a^2/2)
    (y := fun i => potential (y i) - potential x) hq.1
    (fun i => shifted_increment hx ha hb (y i))
  rw [mean_difference q (fun i => slope x*(y i-x) + a*|y i-x|) (fun _ => a^2/2),
    mean_add q (fun i => slope x*(y i-x)) (fun i => a*|y i-x|),
    integral_scale q (fun i => y i-x), mean_difference q y (fun _ => x),
    hm, mean_const hq, sub_self, mul_zero, zero_add, integral_scale q (fun i => |y i-x|),
    mean_const hq, mean_difference q (fun i => potential (y i)) (fun _ => potential x),
    mean_const hq] at h
  exact h

def price_of_motion_stmt : Prop :=
  ∀ {n} {q y : Vec n} {x r C : ℝ}, Prob q → mean q y = x → 1 ≤ C →
    0 ≤ r → r ≤ C*around q y x →
    Real.sqrt r ≤ 192*C^2 * progress q y x + 1/24 + (1+r+|x|)/16

theorem price_of_motion : price_of_motion_stmt := by
  intro n q y x r C hq hm hc hr hv
  have hsq := Real.sq_sqrt hr
  have hc0 : 0 < C := by linarith only [hc]
  by_cases hx : |x| ≤ 64
  · let a := 1/(48*C)
    have ha : 0 ≤ a := by unfold a; positivity
    have hb : a ≤ 1 := by
      rw [show a = 1/(48*C) from rfl, div_le_iff₀ (by positivity)]
      linarith only [hc]
    have hp := mul_le_mul_of_nonneg_left (movement hq hm hx ha hb)
      (show 0 ≤ 192*C^2 by positivity)
    have he : 192*C^2*(a * around q y x - a^2/2) =
        4*C*around q y x - 1/24 := by
      unfold a
      field_simp
      ring
    rw [he] at hp
    linarith only [hp, hv, hr, abs_nonneg x, hsq, sq_nonneg (Real.sqrt r-1/8)]
  have hp := mul_nonneg (show 0 ≤ 192*C^2 by positivity) (no_loss hq hm)
  linarith only [hp, hx, hsq, sq_nonneg (Real.sqrt r-8)]

/-- Conditional experiment at each time, its next step, and its
projection to the last time of the block. The width can be padded.
Marginal consistency is required as an identity on test functions. -/
structure Block (n d : ℕ) where
  z : Vec d
  prior : Vec d
  weight : ℕ → Vec n
  post : ℕ → Fin n → Vec d
  step : ℕ → Fin n → Vec n
  last : ℕ → Fin n → Vec n

def Y (B : Block n d) (j : ℕ) : Vec n := fun i => center (B.post j i) B.z
def R (B : Block n d) (j : ℕ) : Vec n := fun i => spread (B.post j i) B.z
def roots (B : Block n d) (j : ℕ) := mean (B.weight j) (fun i => Real.sqrt (R B j i))
def energy (B : Block n d) (j : ℕ) := mean (B.weight j) (fun i => potential (Y B j i))

structure Experiments (B : Block n d) (k : ℕ) : Prop where
  marginal : ∀ j, j ≤ k → Split B.prior (B.weight j) (B.post j)
  refineStep : ∀ j, j < k → ∀ i, Split (B.post j i) (B.step j i) (B.post (j+1))
  refineLast : ∀ j, j < k → ∀ i, Split (B.post j i) (B.last j i) (B.post k)
  nextLaw : ∀ j, j < k → ∀ f,
    mean (B.weight j) (fun i => mean (B.step j i) f) = mean (B.weight (j+1)) f
  endLaw : ∀ j, j < k → ∀ f,
    mean (B.weight j) (fun i => mean (B.last j i) f) = mean (B.weight k) f

def Observed (B : Block n d) (k : ℕ) (C : ℝ) :=
  ∀ j, j < k → ∀ i, R B j i ≤ C * around (B.step j i) (Y B (j+1)) (Y B j i)

def block_bounds_stmt : Prop :=
  ∀ {n d k} {B : Block n d}, Experiments B k → around B.prior B.z 0 ≤ 1 →
    ∀ j, j ≤ k →
      mean (B.weight j) (fun i => |Y B j i|) ≤ 1 ∧ mean (B.weight j) (R B j) ≤ 2

theorem block_bounds : block_bounds_stmt := by
  intro n d k B h hz j hj
  have hp := h.marginal j hj
  constructor
  · apply (mean_mono (x := fun i => |Y B j i|) (y := fun i => around (B.post j i) B.z 0)
      hp.mass.1 (fun i => by
        simpa only [Y, sub_zero] using (center_bound (hp.rows i) B.z 0))).trans
    unfold around
    rw [hp.tower]
    exact hz
  change mean (B.weight j) (fun i => spread (B.post j i) B.z) ≤ 2
  linarith only [later_spread hp B.z 0, hz]

def link_to_last_stmt : Prop :=
  ∀ {n d k} {B : Block n d}, Experiments B k →
    ∀ j, j < k → roots B k ≤ 3/2 * roots B j

theorem link_to_last : link_to_last_stmt := by
  intro n d k B h j hj
  unfold roots
  rw [← h.endLaw j hj, ← integral_scale]
  apply mean_mono (h.marginal j hj.le).mass.1
  intro i
  exact root_transport (h.refineLast j hj i) B.z

def energy_range_stmt : Prop :=
  ∀ {n d k} {B : Block n d}, Experiments B k → around B.prior B.z 0 ≤ 1 →
    ∀ j, j ≤ k → 0 ≤ energy B j ∧ energy B j ≤ 65

theorem energy_range : energy_range_stmt := by
  intro n d k B h hz j hj
  have hp := (h.marginal j hj).mass
  constructor
  · exact mean_positive hp fun i => (potential_range (Y B j i)).1
  apply (mean_mono (x := fun i => potential (Y B j i)) (y := fun i => 65*|Y B j i|)
    hp.1 (fun i => (potential_range _).2)).trans
  rw [integral_scale (B.weight j) (fun i => |Y B j i|)]
  linarith only [(block_bounds h hz j hj).1]

def expected_progress_stmt : Prop :=
  ∀ {n d k} {B : Block n d}, Experiments B k → ∀ j, j < k →
    mean (B.weight j) (fun i => progress (B.step j i) (Y B (j+1)) (Y B j i)) =
      energy B (j+1) - energy B j

theorem expected_progress : expected_progress_stmt := by
  intro n d k B h j hj
  unfold progress energy
  rw [mean_difference (B.weight j) (fun i => mean (B.step j i)
    (fun t => potential (Y B (j+1) t))) (fun i => potential (Y B j i)), h.nextLaw j hj]

def integrate_price_stmt : Prop :=
  ∀ {n} {p r y s g : Vec n} {A : ℝ}, Prob p →
    (∀ i, s i ≤ A*g i + 1/24 + (1+r i+|y i|)/16) →
    mean p (fun i => |y i|) ≤ 1 → mean p r ≤ 2 →
    mean p s ≤ A*mean p g + 7/24

theorem integrate_price : integrate_price_stmt := by
  intro n p r y s g A hp h hy hr
  apply (mean_mono (x := s)
    (y := fun i => A*g i + 1/24 + (1+r i+|y i|)/16) hp.1 h).trans
  have e : (fun i => (1 + r i + |y i|) / 16) =
      (fun i => (1/16 : ℝ)*(1 + r i + |y i|)) := by
    funext i
    ring
  rw [mean_add p (fun i => A*g i + 1/24) (fun i => (1+r i+|y i|)/16), e,
    integral_scale p (fun i => 1+r i+|y i|),
    mean_add p (fun i => 1+r i) (fun i => |y i|),
    mean_add p (fun _ => 1) r, mean_const hp,
    mean_add p (fun i => A*g i) (fun _ => 1/24), mean_const hp, integral_scale p g]
  linarith only [hy,hr]

def block_step_stmt : Prop :=
  ∀ {n d k} {B : Block n d} {C}, Experiments B k → Observed B k C → 1 ≤ C →
    around B.prior B.z 0 ≤ 1 →
    ∀ j, j < k → roots B j ≤ 192*C^2*(energy B (j+1)-energy B j) + 7/24

theorem block_step : block_step_stmt := by
  intro n d k B C h hv hc hz j hj
  have hp := h.marginal j hj.le
  have hb := block_bounds h hz j hj.le
  rw [← expected_progress h j hj]
  apply integrate_price (y := Y B j) (r := R B j) hp.mass _ hb.1 hb.2
  intro i
  have hs := h.refineStep j hj i
  exact price_of_motion hs.mass (next_center hs B.z) hc
    (spread_bounds (hp.rows i) B.z 0).1 (hv j hj i)

def telescope_price_stmt : Prop :=
  ∀ (f : ℕ → ℝ) (k : ℕ) {A : ℝ}, (∀ j, j < k → 1 ≤ A*(f (j+1)-f j)) →
    (k : ℝ) ≤ A*(f k-f 0)

theorem telescope_price : telescope_price_stmt := by
  intro f k A h
  have ha := Finset.sum_le_sum (s := Finset.range k)
    (fun j hj => h j (Finset.mem_range.mp hj))
  rw [← Finset.mul_sum, Finset.sum_range_sub] at ha
  simpa using ha

/-- A normalized finite martingale contracts over one long block.
The terminal experiment is allowed to be finer than every visible
experiment including the last. No common bound on its entries is needed. -/
def contraction_stmt : Prop :=
  ∀ {n d k} {B : Block n d} {C}, Experiments B k → Observed B k C → 1 ≤ C →
    around B.prior B.z 0 ≤ 1 → 524288*C^2 ≤ (k : ℝ) → roots B k ≤ 1/2

theorem contraction : contraction_stmt := by
  intro n d k B C h hv hc hz hk
  by_contra! ht
  have hh (j) (hj : j < k) : 1 ≤ 4608*C^2*(energy B (j+1)-energy B j) := by
    linarith only [ht, link_to_last h j hj, block_step h hv hc hz j hj]
  have h₁ := telescope_price (energy B) k hh
  have h₂ : energy B k - energy B 0 ≤ 65 := by
    linarith only [(energy_range h hz k le_rfl).2,
      (energy_range h hz 0 (Nat.zero_le k)).1]
  have hh' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4608*C^2 by positivity)
  linarith only [hh', h₁, hk, mul_le_mul_of_nonneg_left hc
    (show 0 ≤ C by linarith only [hc]), hc]

def recode (z : Vec n) (a b : ℝ) : Vec n := fun i => a * (z i - b)
def rescale (B : Block n d) (a b : ℝ) := { B with z := recode B.z a b }

def center_recode_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ z a b,
    center p (recode z a b) = a * (center p z-b)

theorem center_recode : center_recode_stmt := by
  intro n p hp z a b
  unfold center recode
  rw [integral_scale p (fun i => z i-b), mean_difference p z (fun _ => b), mean_const hp]

def around_recode_stmt : Prop :=
  ∀ {n} (p z : Vec n) {a : ℝ}, 0 ≤ a → ∀ b x,
    around p (recode z a b) (a*(x-b)) = a * around p z x

theorem around_recode : around_recode_stmt := by
  intro n p z a ha b x
  unfold around recode
  rw [← integral_scale]
  unfold mean
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg ha]

def spread_recode_stmt : Prop :=
  ∀ {n} {p : Vec n}, Prob p → ∀ z {a : ℝ}, 0 ≤ a → ∀ b,
    spread p (recode z a b) = a * spread p z

theorem spread_recode : spread_recode_stmt := by
  intro n p hp z a ha b
  unfold spread
  rw [center_recode hp, around_recode p z ha]

def rescale_experiment_stmt : Prop :=
  ∀ {n d k} {B : Block n d}, Experiments B k → ∀ a b, Experiments (rescale B a b) k

theorem rescale_experiment : rescale_experiment_stmt := by
  intro n d k B h a b
  exact ⟨h.marginal, h.refineStep, h.refineLast, h.nextLaw, h.endLaw⟩

def recode_means_stmt : Prop :=
  ∀ {n d k} {B : Block n d}, Experiments B k → ∀ a b j, j ≤ k →
    Y (rescale B a b) j = recode (Y B j) a b

theorem recode_means : recode_means_stmt := by
  intro n d k B h a b j hj
  funext i
  exact center_recode ((h.marginal j hj).rows i) B.z a b

def rescale_observed_stmt : Prop :=
  ∀ {n d k} {B : Block n d} {C a : ℝ}, Experiments B k → Observed B k C →
    0 ≤ a → ∀ b, Observed (rescale B a b) k C

theorem rescale_observed : rescale_observed_stmt := by
  intro n d k B C a h hv ha b j hj i
  rw [recode_means h a b (j+1) hj, recode_means h a b j hj.le]
  change spread (B.post j i) (recode B.z a b) ≤
    C * around (B.step j i) (recode (Y B (j+1)) a b) (a*(Y B j i-b))
  rw [spread_recode ((h.marginal j hj.le).rows i) B.z ha, around_recode _ _ ha,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hv j hj i) ha

def rescale_roots_stmt : Prop :=
  ∀ {n d k} {B : Block n d} {a}, Experiments B k → 0 ≤ a → ∀ b,
    roots (rescale B a b) k = Real.sqrt a * roots B k

theorem rescale_roots : rescale_roots_stmt := by
  intro n d k B a h ha b
  unfold roots
  rw [← integral_scale]
  unfold mean
  apply Finset.sum_congr rfl
  intro i _
  change B.weight k i * Real.sqrt (spread (B.post k i) (recode B.z a b)) = _
  rw [spread_recode ((h.marginal k le_rfl).rows i) B.z ha, Real.sqrt_mul ha]
  rfl

/-- Half contraction without a restriction on the prior dispersion.
This includes the case of a variable already determined at the start. -/
def half_contraction_stmt : Prop :=
  ∀ {n d k} {B : Block n d} {C}, Prob B.prior → Experiments B k → Observed B k C →
    1 ≤ C → 524288*C^2 ≤ (k : ℝ) → roots B k ≤ Real.sqrt (spread B.prior B.z)/2

theorem half_contraction : half_contraction_stmt := by
  intro n d k B C hp h hv hc hk
  rcases (spread_bounds hp B.z 0).1.eq_or_lt with hz | hz
  · have hb : roots B k ≤ 3/2 * Real.sqrt (spread B.prior B.z) :=
      root_transport (h.marginal k le_rfl) B.z
    rw [← hz, Real.sqrt_zero] at hb ⊢
    linarith only [hb]
  let a := (spread B.prior B.z)⁻¹
  let b := center B.prior B.z
  have ha : 0 < a := inv_pos.mpr hz
  have hn : around B.prior (recode B.z a b) 0 ≤ 1 := by
    have hh := around_recode B.prior B.z ha.le b b
    rw [sub_self, mul_zero] at hh
    rw [hh]
    exact (inv_mul_cancel₀ hz.ne').le
  have ht := contraction (rescale_experiment h a b) (rescale_observed h hv ha.le b) hc hn hk
  rw [rescale_roots h ha.le] at ht
  change Real.sqrt ((spread B.prior B.z)⁻¹) * roots B k ≤ 1/2 at ht
  rw [Real.sqrt_inv, inv_mul_eq_div] at ht
  have hs := (div_le_iff₀ (Real.sqrt_pos.2 hz)).mp ht
  linarith only [hs]

/-! ### Likelihood ratios and visibility -/

/-- The local likelihood equation uses multiplication, so a branch of
zero reference mass does not need a designated ratio. -/
def Ratio (p q y : Vec n) (x : ℝ) := ∀ i, q i * y i = x*p i

def ratio_center_stmt : Prop :=
  ∀ {n} {p q y : Vec n} {x}, Prob p → Ratio p q y x → mean q y = x

theorem ratio_center : ratio_center_stmt := by
  intro n p q y x hp h
  calc
    _ = ∑ i, x*p i := Finset.sum_congr rfl fun i _ => h i
    _ = x := by rw [← Finset.mul_sum, hp.2, mul_one]

def ratio_deviation_stmt : Prop :=
  ∀ {n} {p q y : Vec n} {x}, Prob q → 0 ≤ x → Ratio p q y x →
    around q y x = x * dist p q

theorem ratio_deviation : ratio_deviation_stmt := by
  intro n p q y x hq hx h
  unfold around mean dist
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = |q i * (y i-x)| := by rw [abs_mul, abs_of_nonneg (hq.1 i)]
    _ = |x * (p i-q i)| := by rw [mul_sub, h i, mul_comm (q i) x, ← mul_sub]
    _ = _ := by rw [abs_mul, abs_of_nonneg hx]

def same_policy_test_stmt : Prop :=
  ∀ {n d} {p q y : Vec n} {P Q z : Vec d} {x C : ℝ},
    Prob q → Prob Q → Prob P → 0 ≤ x →
    Ratio p q y x → Ratio P Q z x → dist P Q ≤ C*dist p q →
    spread Q z ≤ C*around q y x

theorem same_policy_test : same_policy_test_stmt := by
  intro n d p q y P Q z x C hq hQ hP hx h₁ h₂ hv
  unfold spread center
  rw [ratio_center hP h₂, ratio_deviation hQ hx h₂, ratio_deviation hq hx h₁,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hv hx

def likelihood_experiment_stmt : Prop :=
  ∀ {n d k} {B : Block n d} {C}, Experiments B k →
    (∀ j, j < k → ∀ i, ∃ (p : Vec n) (P : Vec d), Prob P ∧ 0 ≤ Y B j i ∧
      Ratio p (B.step j i) (Y B (j+1)) (Y B j i) ∧
      Ratio P (B.post j i) B.z (Y B j i) ∧
      dist P (B.post j i) ≤ C*dist p (B.step j i)) →
    Observed B k C

theorem likelihood_experiment : likelihood_experiment_stmt := by
  intro n d k B C h hv j hj i
  obtain ⟨p,P,hP,hx,h₁,h₂,hd⟩ := hv j hj i
  exact same_policy_test (h.refineStep j hj i).mass ((h.marginal j hj.le).rows i)
    hP hx h₁ h₂ hd

def change_of_measure_stmt : Prop :=
  ∀ {n} {p q y : Vec n} {r e : Vec n}, Ratio p q y 1 →
    (∀ i, r i = y i * e i) → mean p e = mean q r

theorem change_of_measure : change_of_measure_stmt := by
  intro n p q y r e h he
  exact Finset.sum_congr rfl fun i _ => by rw [he, ← mul_assoc, h i, one_mul]

def root_payoff_stmt : Prop :=
  ∀ {n} {q r : Vec n} {a : ℝ}, Prob q → (∀ i, 0 ≤ r i) →
    (∀ i, r i ≤ a) → mean q r ≤ Real.sqrt a * mean q (fun i => Real.sqrt (r i))

theorem root_payoff : root_payoff_stmt := by
  intro n q r a hq hr hb
  rw [← integral_scale]
  apply mean_mono hq.1
  intro i
  calc
    r i = Real.sqrt (r i) * Real.sqrt (r i) := (Real.mul_self_sqrt (hr i)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hb i)) (Real.sqrt_nonneg _)

def iterate_root_stmt : Prop :=
  ∀ (f : ℕ → ℝ) (k : ℕ), (∀ j, j < k → f (j+1) ≤ f j / 2) →
    f k ≤ f 0 * (1/2)^k

theorem iterate_root : iterate_root_stmt := by
  intro f k h
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ih (fun j hj => h j (by omega))
    rw [pow_succ, ← mul_assoc]
    linarith only [h k (by omega), ht]

def prediction_error_stmt : Prop :=
  ∀ {n} {p q y r e : Vec n} {a : ℝ} (f : ℕ → ℝ) (k : ℕ), Prob q →
    Ratio p q y 1 → (∀ i, r i = y i * e i) → (∀ i, 0 ≤ r i) →
    (∀ i, r i ≤ a) → f 0 ≤ Real.sqrt 2 →
    (∀ j, j < k → f (j+1) ≤ f j / 2) →
    f k = mean q (fun i => Real.sqrt (r i)) →
    mean p e ≤ Real.sqrt a * (Real.sqrt 2 * (1/2)^k)

theorem prediction_error : prediction_error_stmt := by
  intro n p q y r e a f k hq ht he hr hb h₀ hh hk
  rw [change_of_measure ht he]
  apply (root_payoff hq hr hb).trans
  rw [← hk]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (iterate_root f k hh).trans (mul_le_mul_of_nonneg_right h₀ (by positivity))

/-! ### Seeing a report depends on how one acts -/

/-- The player replies to a fair bit. A mismatch reveals the label.
The outcome after a match is independent of this label. -/
def reports (π : Bool → Bool) (b : Bool) : ℝ := if π b = b then 0 else 1
def visiblePart (π : Bool → Bool) (p q : Vec n) : ℝ :=
  reports π false * dist (scale (1/2) p) (scale (1/2) q) +
  reports π true * dist (scale (1/2) p) (scale (1/2) q)

def committed_action_stmt : Prop :=
  ∀ {n} (p q : Vec n) (b : Bool), 2*visiblePart (fun _ => b) p q = dist p q

theorem committed_action : committed_action_stmt := by
  intro n p q b
  unfold visiblePart
  rw [same_scale p q (show (0 : ℝ) ≤ 1/2 by norm_num)]
  cases b <;> norm_num [reports] <;> ring

def matching_action_stmt : Prop :=
  ∀ {n} (p q : Vec n), visiblePart id p q = 0

theorem matching_action : matching_action_stmt := by
  intro n p q
  simp [visiblePart, reports]

def order_obstruction_stmt : Prop :=
  ∀ C, ∃ p q : Vec 2, Prob p ∧ Prob q ∧
    (∀ b, dist p q = 2*visiblePart (fun _ => b) p q) ∧
    C*visiblePart id p q < dist p q

theorem order_obstruction : order_obstruction_stmt := by
  intro C
  refine ⟨binary true, binary false, reset_example.law 0, reset_example.reset 0,
    fun b => (committed_action _ _ b).symm, ?_⟩
  rw [matching_action]
  norm_num [dist, binary, Fin.sum_univ_two]

/-- The two representative histories are a companion and a mixture
with that companion. The testing action reads half the active mass. -/
def reportX (u v : ℝ) := (u+v/2)/2
def reportY (v : ℝ) := v/4
def readX (x y : ℝ) := 2*x-2*y
def readY (y : ℝ) := 4*y

def active_inverse_stmt : Prop :=
  (∀ u v, readX (reportX u v) (reportY v) = u ∧ readY (reportY v) = v) ∧
  (∀ x y, reportX (readX x y) (readY y) = x ∧ reportY (readY y) = y)

theorem active_inverse : active_inverse_stmt := by
  constructor <;> intros <;> constructor <;> simp only [readX, readY, reportX, reportY] <;> ring

def active_one_stmt : Prop :=
  ∀ x y, |readX x y| + |readY y| ≤ 6*(|x|+|y|)

theorem active_one : active_one_stmt := by
  intro x y
  have hb := abs_sub_le (2*x) 0 (2*y)
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  unfold readX readY
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [hb, abs_nonneg x]

def active_square_stmt : Prop :=
  ∀ x y, (readX x y)^2 + (readY y)^2 ≤ 24*(x^2+y^2)

theorem active_square : active_square_stmt := by
  intro x y
  unfold readX readY
  linarith only [sq_nonneg (x+y), sq_nonneg x]

def active_uniform_stmt : Prop :=
  ∀ {x y a}, |x| ≤ a → |y| ≤ a → |readX x y| ≤ 4*a ∧ |readY y| ≤ 4*a

theorem active_uniform : active_uniform_stmt := by
  intro x y a hx hy
  rw [abs_le] at hx hy
  unfold readX readY
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

def terminal_inverse_stmt : Prop :=
  ∀ u v w : ℝ,
    let x := u+v/2+w/2
    let y := v/2
    let z := w/2
    x-y-z = u ∧ 2*y = v ∧ 2*z = w

theorem terminal_inverse : terminal_inverse_stmt := by
  intro u v w
  dsimp
  constructor
  · ring
  constructor <;> ring

def terminal_square_stmt : Prop :=
  ∀ x y z : ℝ, (x-y-z)^2 + (2*y)^2 + (2*z)^2 ≤ 7*(x^2+y^2+z^2)

theorem terminal_square : terminal_square_stmt := by
  intro x y z
  linarith only [sq_nonneg (x+y), sq_nonneg (x+z), sq_nonneg (y-z), sq_nonneg x]

/-! ### Signed registers producing the rectangle matrix -/

def bits : {n : ℕ} → Mask n → Vec n
  | 0, .empty => Fin.elim0
  | _+1, .push b x => Fin.cons (if b then 1 else 0) (bits x)

def products (x y : Mask n) : Vec n := fun i => bits x i * bits y i
def cell (c x y : ℝ) := (x-c)*(y-c)
def signedTotal (v : Vec n) (c : ℝ) := ∑ i, ∑ j, cell c (v i) (v j)

def mask_sum_stmt : Prop :=
  ∀ {n} (x y : Mask n), (∑ i, products x y i) = (overlap x y : ℝ)

theorem mask_sum : mask_sum_stmt := by
  intro n x
  induction x with
  | empty =>
    intro y
    cases y
    simp [overlap]
  | push a x ih =>
    intro y
    cases y with
    | push b y =>
      have h := ih y
      unfold products at h ⊢
      rw [Fin.sum_univ_succ]
      cases a <;> cases b <;> simp [bits, overlap, h]

def overlap_max_stmt : Prop :=
  ∀ {n} (x y : Mask n), overlap x y ≤ n

theorem overlap_max : overlap_max_stmt := by
  intro n x
  induction x with
  | empty => intro y; cases y; exact le_rfl
  | push a x ih =>
    intro y
    cases y with
    | push b y =>
      have h := ih y
      have ht : overlap (.push a x) (.push b y) =
          (if a && b then 1 else 0) + overlap x y := rfl
      rw [ht]
      split <;> omega

def signed_formula_stmt : Prop :=
  ∀ {n} (v : Vec n) c, signedTotal v c = ((∑ i, v i) - n*c)^2

theorem signed_formula : signed_formula_stmt := by
  intro n v c
  unfold signedTotal cell
  have hh : (∑ i, v i)-n*c = ∑ i, (v i-c) := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [hh, sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

def mask_square_stmt : Prop :=
  ∀ {n}, 0 < n → ∀ x y : Mask n,
    signedTotal (products x y) (1/n) = (1-(overlap x y : ℝ))^2

theorem mask_square : mask_square_stmt := by
  intro n hn x y
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [signed_formula, mask_sum, one_div, mul_inv_cancel₀ h]
  ring

def ordinary_range_stmt : Prop :=
  ∀ {n}, 0 < n → ∀ x y : Mask n,
    0 ≤ signedTotal (products x y) (1/n) ∧
    signedTotal (products x y) (1/n) ≤ (n:ℝ)^2

theorem ordinary_range : ordinary_range_stmt := by
  intro n hn x y
  have h : (overlap x y : ℝ) ≤ n := by exact_mod_cast overlap_max x y
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 ≤ (overlap x y : ℝ) := by positivity
  rw [mask_square hn]
  refine ⟨sq_nonneg _, ?_⟩
  have h₁ : 0 ≤ (n:ℝ) - (1-(overlap x y : ℝ)) := by linarith
  have h₂ : 0 ≤ (n:ℝ) + (1-(overlap x y : ℝ)) := by linarith
  linarith only [mul_nonneg h₁ h₂]

def calibration_range_stmt : Prop :=
  ∀ {c x y : ℝ}, 0 ≤ c → c ≤ 1 → 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    0 ≤ (1+cell c x y)/2 ∧ (1+cell c x y)/2 ≤ 1

theorem calibration_range : calibration_range_stmt := by
  intro c x y hc hc' hx hx' hy hy'
  have h₁ : |x-c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h₂ : |y-c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h : |cell c x y| ≤ 1 := by
    rw [cell, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁
  rw [abs_le] at h
  constructor <;> linarith

def negative_column_stmt : Prop :=
  cell (1/2) 0 1 = -1/4 ∧ (1+cell (1/2) 0 1)/2 = 3/8

theorem negative_column : negative_column_stmt := by
  norm_num [negative_column_stmt, cell]

def register_obstruction_stmt : Prop :=
  ∀ {n s}, 0 < n → ∀ (p q : Fin s → Mask n → ℝ) {a : ℝ}, 0 < a →
    (∀ i x, 0 ≤ p i x) → (∀ i y, 0 ≤ q i y) →
    (∀ x y, (∑ i, p i x * q i y) = a * signedTotal (products x y) (1/n)) →
    3^n ≤ s*2^n

theorem register_obstruction : register_obstruction_stmt := by
  intro n s hn p q a ha hp hq h
  apply exact_realization p q ha hp hq
  intro x y
  rw [h, mask_square hn]

/-! ### The within-policy trace bound without diagonalization

The rank hypothesis is stated as dependence of any set of more
than d columns. Keep the row sums fixed and move the column weights
in a direction with nondecreasing weighted trace until at least one
more weight is zero. The trace with at most d remaining columns is
bounded by d, since every entry lies in the unit interval. -/

abbrev Rows (n : ℕ) := Fin n → Vec n

def diag (M : Rows n) : Vec n := fun i => M i i
def Supported (s : Finset (Fin n)) (v : Vec n) := ∀ i, i ∉ s → v i = 0
def Dependence (M : Rows n) (s : Finset (Fin n)) (v : Vec n) : Prop :=
  Supported s v ∧ (∃ i, v i ≠ 0) ∧ ∀ i, mean (M i) v = 0

def ColumnBound (M : Rows n) (d : ℕ) :=
  ∀ s : Finset (Fin n), d < s.card → ∃ v, Dependence M s v

def PositiveRows (M : Rows n) := (∀ i j, 0 ≤ M i j) ∧ (∀ i, 0 < M i i)

def Feasible (M : Rows n) (s : Finset (Fin n)) (w : Vec n) :=
  Supported s w ∧ (∀ i, 0 ≤ w i) ∧ ∀ i, mean (M i) w = 1

def positive_direction_stmt : Prop :=
  ∀ {n} {M : Rows n} {s v}, PositiveRows M → Dependence M s v → ∃ i, 0 < v i

theorem positive_direction : positive_direction_stmt := by
  intro n M s v h e
  obtain ⟨i, hi⟩ := e.2.1
  by_contra! hn
  have hc : mean (M i) v < ∑ _j : Fin n, (0:ℝ) := by
    apply Finset.sum_lt_sum
    · exact fun j _ => mul_nonpos_of_nonneg_of_nonpos (h.1 i j) (hn j)
    exact ⟨i, mem_univ _, mul_neg_of_pos_of_neg (h.2 i) (lt_of_le_of_ne (hn i) hi)⟩
  rw [e.2.2 i, Finset.sum_const_zero] at hc
  exact (lt_irrefl _ hc)

def orient_direction_stmt : Prop :=
  ∀ {n} {M : Rows n} {s v}, Dependence M s v →
    ∃ u, Dependence M s u ∧ mean (diag M) u ≤ 0

theorem orient_direction : orient_direction_stmt := by
  intro n M s v h
  rcases le_total (mean (diag M) v) 0 with he | he
  · exact ⟨v,h,he⟩
  refine ⟨fun i => (-1)*v i, ⟨?_,?_,?_⟩, ?_⟩
  · intro i hi
    simp only [h.1 i hi, mul_zero]
  · obtain ⟨i, hi⟩ := h.2.1
    exact ⟨i, mul_ne_zero (by norm_num) hi⟩
  · intro i
    rw [integral_scale (M i) v, h.2.2 i, mul_zero]
  rw [integral_scale (diag M) v]
  linarith only [he]

def leave_column_stmt : Prop :=
  ∀ {n} {w v : Vec n}, (∀ i, 0 ≤ w i) → (∃ i, 0 < v i) →
    ∃ (t : ℝ) (i : Fin n), 0 ≤ t ∧ 0 < v i ∧ w i = t*v i ∧ ∀ j, t*v j ≤ w j

theorem leave_column : leave_column_stmt := by
  intro n w v hw hv
  let S := univ.filter fun i => 0 < v i
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := hv
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i,hi,ht⟩ := Finset.exists_min_image S (fun i => w i / v i) hn
  have hx := (mem_filter.mp hi).2
  have hp := div_nonneg (hw i) hx.le
  refine ⟨w i/v i, i, hp, hx, (div_mul_cancel₀ _ hx.ne').symm, ?_⟩
  intro j
  rcases lt_or_ge 0 (v j) with hj | hj
  · exact (le_div_iff₀ hj).mp (ht j (mem_filter.mpr ⟨mem_univ _, hj⟩))
  exact (mul_nonpos_of_nonneg_of_nonpos hp hj).trans (hw j)

def reduce_column_stmt : Prop :=
  ∀ {n} {M : Rows n} {s w v}, PositiveRows M → Feasible M s w →
    Dependence M s v → ∃ (i : Fin n) (u : Vec n), i ∈ s ∧ Feasible M (s.erase i) u ∧
      mean (diag M) w ≤ mean (diag M) u

theorem reduce_column : reduce_column_stmt := by
  intro n M s w v h hf hv
  obtain ⟨b, hb, ho⟩ := orient_direction hv
  obtain ⟨t,i,ht,hi,he,hg⟩ := leave_column hf.2.1 (positive_direction h hb)
  have hs : i ∈ s := by
    by_contra e
    exact hi.ne' (hb.1 i e)
  refine ⟨i,fun j => w j-t*b j,hs,⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    change w j - t*b j = 0
    by_cases hj' : j = i
    · rw [hj', he, sub_self]
    have hk : j ∉ s := fun e => hj (mem_erase.mpr ⟨hj', e⟩)
    rw [hf.1 j hk, hb.1 j hk, mul_zero, sub_zero]
  · exact fun j => sub_nonneg.mpr (hg j)
  · intro j
    rw [mean_difference (M j) w (fun i => t*b i), integral_scale (M j) b,
      hb.2.2 j, hf.2.2 j, mul_zero, sub_zero]
  rw [mean_difference (diag M) w (fun i => t*b i), integral_scale (diag M) b]
  linarith only [mul_nonpos_of_nonneg_of_nonpos ht ho]

def diagonal_budget_stmt : Prop :=
  ∀ {n} {M : Rows n} {s w}, PositiveRows M → Feasible M s w →
    mean (diag M) w ≤ s.card

theorem diagonal_budget : diagonal_budget_stmt := by
  intro n M s w h hf
  unfold mean diag
  have hi (i : Fin n) : M i i * w i ≤ 1 := by
    have ha := Finset.single_le_sum (s := univ) (f := fun j => M i j * w j)
      (fun j _ => mul_nonneg (h.1 i j) (hf.2.1 j)) (mem_univ i)
    exact ha.trans_eq (hf.2.2 i)
  calc
    _ = ∑ i ∈ s, M i i * w i := by
      symm
      apply Finset.sum_subset (subset_univ s)
      intro i _ hn
      rw [hf.1 i hn, mul_zero]
    _ ≤ ∑ _i ∈ s, (1:ℝ) := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp

def rank_budget_stmt : Prop :=
  ∀ {n d} {M : Rows n}, PositiveRows M → ColumnBound M d →
    ∀ (k : ℕ) (s : Finset (Fin n)) w, s.card ≤ k → Feasible M s w → mean (diag M) w ≤ d

theorem rank_budget : rank_budget_stmt := by
  intro n d M h hd k
  induction k with
  | zero =>
    intro s w hc hf
    exact (diagonal_budget h hf).trans (Nat.cast_le.mpr (hc.trans (Nat.zero_le _)))
  | succ k ih =>
    intro s w hc hf
    rcases le_or_gt s.card d with he | he
    · exact (diagonal_budget h hf).trans (Nat.cast_le.mpr he)
    obtain ⟨b,hb⟩ := hd s he
    obtain ⟨i,u,hi,hu,ht⟩ := reduce_column h hf hb
    apply ht.trans
    apply ih (s.erase i) u _ hu
    rw [Finset.card_erase_of_mem hi]
    omega

def trace_bound_stmt : Prop :=
  ∀ {n d} {M : Rows n}, (∀ i, Prob (M i)) → (∀ i, 0 < M i i) →
    ColumnBound M d → (∑ i, M i i) ≤ d

theorem trace_bound : trace_bound_stmt := by
  intro n d M hm hp hd
  have h : PositiveRows M := ⟨fun i => (hm i).1, hp⟩
  have hf : Feasible M univ (fun _ => 1) := by
    refine ⟨?_, fun _ => zero_le_one, fun i => mean_const (hm i) 1⟩
    intro i hi
    exact (hi (mem_univ i)).elim
  simpa only [mean, diag, mul_one] using rank_budget h hd _ _ _ le_rfl hf

/-- Choose one test per history. Each row of the table is the posterior
on histories conditional on the corresponding test. -/
def posterior (w : Vec n) (P : Rows n) : Rows n :=
  fun i j => w j * P i j / mean w (P i)

def posterior_rows_stmt : Prop :=
  ∀ {n} {w : Vec n} {P : Rows n}, (∀ i, 0 < w i) → (∀ i j, 0 ≤ P i j) →
    (∀ i, 0 < P i i) → ∀ i,
    0 < mean w (P i) ∧ Prob (posterior w P i) ∧ 0 < posterior w P i i

theorem posterior_rows : posterior_rows_stmt := by
  intro n w P hw hp h i
  have he : 0 < mean w (P i) := by
    exact (mul_pos (hw i) (h i)).trans_le (Finset.single_le_sum
      (s := univ) (f := fun j => w j * P i j)
      (fun j _ => mul_nonneg (hw j).le (hp i j)) (mem_univ i))
  refine ⟨he, ⟨fun j => div_nonneg (mul_nonneg (hw j).le (hp i j)) he.le, ?_⟩,
    div_pos (mul_pos (hw i) (h i)) he⟩
  unfold posterior
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ he.ne'

def transfer_columns_stmt : Prop :=
  ∀ {n d} {w : Vec n} {P : Rows n}, (∀ i, 0 < w i) →
    ColumnBound P d → ColumnBound (posterior w P) d

theorem transfer_columns : transfer_columns_stmt := by
  intro n d w P hw h s hs
  obtain ⟨v,hv,⟨i,hi⟩,ht⟩ := h s hs
  refine ⟨fun j => v j / w j, ?_, ⟨i, div_ne_zero hi (hw i).ne'⟩, ?_⟩
  · intro j hj
    change v j / w j = 0
    rw [hv j hj, zero_div]
  intro j
  calc
    _ = mean (P j) v / mean w (P j) := by
      let a := mean w (P j)
      change (∑ k, w k * P j k / a * (v k / w k)) = (∑ k, P j k * v k) / a
      rw [div_eq_mul_inv (∑ k, P j k * v k) a, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have he := (hw k).ne'
      simp only [div_eq_mul_inv]
      calc
        _ = P j k * v k * a⁻¹ * (w k * (w k)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ he, mul_one]
    _ = _ := by rw [ht j, zero_div]

def coverage_price_stmt : Prop :=
  ∀ {n d} {w : Vec n} {P : Rows n}, (∀ i, 0 < w i) → (∀ i j, 0 ≤ P i j) →
    (∀ i, 0 < P i i) → ColumnBound P d →
    mean w (fun i => P i i / mean w (P i)) ≤ d

theorem coverage_price : coverage_price_stmt := by
  intro n d w P hw hp h hd
  have r := posterior_rows hw hp h
  have hb := trace_bound (fun i => (r i).2.1) (fun i => (r i).2.2) (transfer_columns hw hd)
  simpa only [mean, posterior, ← mul_div_assoc] using hb

/-! ### Margins in the planning and promise problems -/

def detection_threshold_stmt : Prop :=
  ∀ {H η θ b : ℝ}, 1 ≤ H → 0 ≤ η → 100*H^2*η = θ →
    b ≤ H*(14*η+8*H*η) → b ≤ θ

theorem detection_threshold : detection_threshold_stmt := by
  intro H η θ b hh he ha hb
  have hp : 0 ≤ H*η := mul_nonneg (by linarith only [hh]) he
  linarith only [hb, ha, mul_le_mul_of_nonneg_right hh hp, hp]

def accuracy_budget_stmt : Prop :=
  ∀ {H C η θ ε : ℝ}, 1 ≤ H → 1 ≤ C → 0 ≤ η →
    100*H^2*η = θ → 8*H*C*θ = ε →
    H * (C*θ + 6*C*H*η) ≤ ε/2

theorem accuracy_budget : accuracy_budget_stmt := by
  intro H C η θ ε hh hc he ha hb
  rw [← hb, ← ha]
  have hp : 0 ≤ H^2*C*η := by
    have hc' : 0 ≤ C := by linarith only [hc]
    positivity
  linarith only [hp, mul_le_mul_of_nonneg_right hh hp]

def planning_margin_stmt : Prop :=
  ∀ {H : ℕ} {C η θ ε x x' y y' c c' : ℝ}, 1 ≤ (H:ℝ) → 1 ≤ C → 0 ≤ η →
    100*(H:ℝ)^2*η = θ → 8*(H:ℝ)*C*θ = ε →
    Comparison C η H x x' c → Comparison C η H y y' c' →
    c ≤ θ → c' ≤ θ → x' ≤ y' → H*x-H*y ≤ ε

theorem planning_margin : planning_margin_stmt := by
  intro H C η θ ε x x' y y' c c' hh hc he ha hb tx ty h₁ h₂ hxy
  have ht := choose_policy hc he tx ty h₁ h₂ hxy
  have ht' := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg H)
  linarith only [ht', accuracy_budget hh hc he ha hb]

def no_case_stmt : Prop :=
  ∀ {a s : ℝ}, a ≤ 3/8 → s ≤ 1/2 → a/2 + s/16 ≤ 7/32

theorem no_case : no_case_stmt := by
  intro a s h g
  linarith only [h,g]

def value_gap_stmt : Prop :=
  ∀ {B x y : ℝ}, 1/3 ≤ x → y ≤ 7/32 →
    11/192 ≤ (B+x/2) - (B+y/2)

theorem value_gap : value_gap_stmt := by
  intro B x y h g
  linarith only [h,g]

def midpoint_rule_stmt : Prop :=
  ∀ {B V v r : ℝ}, V-1/128 ≤ v → v ≤ V → |r-v| ≤ 1/128 →
    (B+1/6 ≤ V → B+53/384 < r) ∧ (V ≤ B+7/64 → r < B+53/384)

theorem midpoint_rule : midpoint_rule_stmt := by
  intro B V v r h₁ h₂ h₃
  rw [abs_le] at h₃
  constructor <;> intro h <;> linarith

end

end AdaptiveTests

-- Public statement comparisons and dependency reports.
example : AdaptiveTests.mean_add_stmt := AdaptiveTests.mean_add
#print axioms AdaptiveTests.mean_add
example : AdaptiveTests.mean_sub_stmt := AdaptiveTests.mean_sub
#print axioms AdaptiveTests.mean_sub
example : AdaptiveTests.mean_mono_stmt := AdaptiveTests.mean_mono
#print axioms AdaptiveTests.mean_mono
example : AdaptiveTests.mean_const_stmt := AdaptiveTests.mean_const
#print axioms AdaptiveTests.mean_const
example : AdaptiveTests.mean_abs_stmt := AdaptiveTests.mean_abs
#print axioms AdaptiveTests.mean_abs
example : AdaptiveTests.value_limit_stmt := AdaptiveTests.value_limit
#print axioms AdaptiveTests.value_limit
example : AdaptiveTests.dual_test_stmt := AdaptiveTests.dual_test
#print axioms AdaptiveTests.dual_test
example : AdaptiveTests.distance_range_stmt := AdaptiveTests.distance_range
#print axioms AdaptiveTests.distance_range
example : AdaptiveTests.distance_chain_stmt := AdaptiveTests.distance_chain
#print axioms AdaptiveTests.distance_chain
example : AdaptiveTests.distance_flip_stmt := AdaptiveTests.distance_flip
#print axioms AdaptiveTests.distance_flip
example : AdaptiveTests.same_scale_stmt := AdaptiveTests.same_scale
#print axioms AdaptiveTests.same_scale
example : AdaptiveTests.changed_mass_stmt := AdaptiveTests.changed_mass
#print axioms AdaptiveTests.changed_mass
example : AdaptiveTests.reset_change_stmt := AdaptiveTests.reset_change
#print axioms AdaptiveTests.reset_change
example : AdaptiveTests.triangle_four_stmt := AdaptiveTests.triangle_four
#print axioms AdaptiveTests.triangle_four
example : AdaptiveTests.short_change_stmt := AdaptiveTests.short_change
#print axioms AdaptiveTests.short_change
example : AdaptiveTests.marked_change_stmt := AdaptiveTests.marked_change
#print axioms AdaptiveTests.marked_change
example : AdaptiveTests.image_mass_stmt := AdaptiveTests.image_mass
#print axioms AdaptiveTests.image_mass
example : AdaptiveTests.shorter_paths_stmt := AdaptiveTests.shorter_paths
#print axioms AdaptiveTests.shorter_paths
example : AdaptiveTests.branch_residual_stmt := AdaptiveTests.branch_residual
#print axioms AdaptiveTests.branch_residual
example : AdaptiveTests.residual_cost_stmt := AdaptiveTests.residual_cost
#print axioms AdaptiveTests.residual_cost
example : AdaptiveTests.estimate_range_stmt := AdaptiveTests.estimate_range
#print axioms AdaptiveTests.estimate_range
example : AdaptiveTests.continuation_locked_stmt := AdaptiveTests.continuation_locked
#print axioms AdaptiveTests.continuation_locked
example : AdaptiveTests.full_replacement_stmt := AdaptiveTests.full_replacement
#print axioms AdaptiveTests.full_replacement
example : AdaptiveTests.sum_three_stmt := AdaptiveTests.sum_three
#print axioms AdaptiveTests.sum_three
example : AdaptiveTests.iterate_error_stmt := AdaptiveTests.iterate_error
#print axioms AdaptiveTests.iterate_error
example : AdaptiveTests.one_layer_stmt := AdaptiveTests.one_layer
#print axioms AdaptiveTests.one_layer
example : AdaptiveTests.local_certificate_stmt := AdaptiveTests.local_certificate
#print axioms AdaptiveTests.local_certificate
example : AdaptiveTests.accumulated_charge_stmt := AdaptiveTests.accumulated_charge
#print axioms AdaptiveTests.accumulated_charge
example : AdaptiveTests.choose_policy_stmt := AdaptiveTests.choose_policy
#print axioms AdaptiveTests.choose_policy
example : AdaptiveTests.attaining_test_stmt := AdaptiveTests.attaining_test
#print axioms AdaptiveTests.attaining_test
example : AdaptiveTests.uniform_model_stmt := AdaptiveTests.uniform_model
#print axioms AdaptiveTests.uniform_model
example : AdaptiveTests.reset_example_stmt := AdaptiveTests.reset_example
#print axioms AdaptiveTests.reset_example
example : AdaptiveTests.tight_example_stmt := AdaptiveTests.tight_example
#print axioms AdaptiveTests.tight_example
example : AdaptiveTests.overlap_cases_stmt := AdaptiveTests.overlap_cases
#print axioms AdaptiveTests.overlap_cases
example : AdaptiveTests.count_mono_stmt := AdaptiveTests.count_mono
#print axioms AdaptiveTests.count_mono
example : AdaptiveTests.count_add_stmt := AdaptiveTests.count_add
#print axioms AdaptiveTests.count_add
example : AdaptiveTests.total_disjoint_stmt := AdaptiveTests.total_disjoint
#print axioms AdaptiveTests.total_disjoint
example : AdaptiveTests.count_sum_stmt := AdaptiveTests.count_sum
#print axioms AdaptiveTests.count_sum
example : AdaptiveTests.three_lifts_stmt := AdaptiveTests.three_lifts
#print axioms AdaptiveTests.three_lifts
example : AdaptiveTests.first_projection_stmt := AdaptiveTests.first_projection
#print axioms AdaptiveTests.first_projection
example : AdaptiveTests.second_projection_stmt := AdaptiveTests.second_projection
#print axioms AdaptiveTests.second_projection
example : AdaptiveTests.projection_cover_stmt := AdaptiveTests.projection_cover
#print axioms AdaptiveTests.projection_cover
example : AdaptiveTests.single_rectangle_stmt := AdaptiveTests.single_rectangle
#print axioms AdaptiveTests.single_rectangle
example : AdaptiveTests.rectangle_cover_stmt := AdaptiveTests.rectangle_cover
#print axioms AdaptiveTests.rectangle_cover
example : AdaptiveTests.exact_realization_stmt := AdaptiveTests.exact_realization
#print axioms AdaptiveTests.exact_realization
example : AdaptiveTests.integral_scale_stmt := AdaptiveTests.integral_scale
#print axioms AdaptiveTests.integral_scale
example : AdaptiveTests.mean_difference_stmt := AdaptiveTests.mean_difference
#print axioms AdaptiveTests.mean_difference
example : AdaptiveTests.mean_positive_stmt := AdaptiveTests.mean_positive
#print axioms AdaptiveTests.mean_positive
example : AdaptiveTests.variance_limit_stmt := AdaptiveTests.variance_limit
#print axioms AdaptiveTests.variance_limit
example : AdaptiveTests.root_mean_stmt := AdaptiveTests.root_mean
#print axioms AdaptiveTests.root_mean
example : AdaptiveTests.center_bound_stmt := AdaptiveTests.center_bound
#print axioms AdaptiveTests.center_bound
example : AdaptiveTests.spread_bounds_stmt := AdaptiveTests.spread_bounds
#print axioms AdaptiveTests.spread_bounds
example : AdaptiveTests.next_center_stmt := AdaptiveTests.next_center
#print axioms AdaptiveTests.next_center
example : AdaptiveTests.later_spread_stmt := AdaptiveTests.later_spread
#print axioms AdaptiveTests.later_spread
example : AdaptiveTests.root_transport_stmt := AdaptiveTests.root_transport
#print axioms AdaptiveTests.root_transport
example : AdaptiveTests.slope_range_stmt := AdaptiveTests.slope_range
#print axioms AdaptiveTests.slope_range
example : AdaptiveTests.central_slope_stmt := AdaptiveTests.central_slope
#print axioms AdaptiveTests.central_slope
example : AdaptiveTests.optimal_slope_stmt := AdaptiveTests.optimal_slope
#print axioms AdaptiveTests.optimal_slope
example : AdaptiveTests.potential_range_stmt := AdaptiveTests.potential_range
#print axioms AdaptiveTests.potential_range
example : AdaptiveTests.convex_increment_stmt := AdaptiveTests.convex_increment
#print axioms AdaptiveTests.convex_increment
example : AdaptiveTests.shifted_increment_stmt := AdaptiveTests.shifted_increment
#print axioms AdaptiveTests.shifted_increment
example : AdaptiveTests.no_loss_stmt := AdaptiveTests.no_loss
#print axioms AdaptiveTests.no_loss
example : AdaptiveTests.movement_stmt := AdaptiveTests.movement
#print axioms AdaptiveTests.movement
example : AdaptiveTests.price_of_motion_stmt := AdaptiveTests.price_of_motion
#print axioms AdaptiveTests.price_of_motion
example : AdaptiveTests.block_bounds_stmt := AdaptiveTests.block_bounds
#print axioms AdaptiveTests.block_bounds
example : AdaptiveTests.link_to_last_stmt := AdaptiveTests.link_to_last
#print axioms AdaptiveTests.link_to_last
example : AdaptiveTests.energy_range_stmt := AdaptiveTests.energy_range
#print axioms AdaptiveTests.energy_range
example : AdaptiveTests.expected_progress_stmt := AdaptiveTests.expected_progress
#print axioms AdaptiveTests.expected_progress
example : AdaptiveTests.integrate_price_stmt := AdaptiveTests.integrate_price
#print axioms AdaptiveTests.integrate_price
example : AdaptiveTests.block_step_stmt := AdaptiveTests.block_step
#print axioms AdaptiveTests.block_step
example : AdaptiveTests.telescope_price_stmt := AdaptiveTests.telescope_price
#print axioms AdaptiveTests.telescope_price
example : AdaptiveTests.contraction_stmt := AdaptiveTests.contraction
#print axioms AdaptiveTests.contraction
example : AdaptiveTests.center_recode_stmt := AdaptiveTests.center_recode
#print axioms AdaptiveTests.center_recode
example : AdaptiveTests.around_recode_stmt := AdaptiveTests.around_recode
#print axioms AdaptiveTests.around_recode
example : AdaptiveTests.spread_recode_stmt := AdaptiveTests.spread_recode
#print axioms AdaptiveTests.spread_recode
example : AdaptiveTests.rescale_experiment_stmt := AdaptiveTests.rescale_experiment
#print axioms AdaptiveTests.rescale_experiment
example : AdaptiveTests.recode_means_stmt := AdaptiveTests.recode_means
#print axioms AdaptiveTests.recode_means
example : AdaptiveTests.rescale_observed_stmt := AdaptiveTests.rescale_observed
#print axioms AdaptiveTests.rescale_observed
example : AdaptiveTests.rescale_roots_stmt := AdaptiveTests.rescale_roots
#print axioms AdaptiveTests.rescale_roots
example : AdaptiveTests.half_contraction_stmt := AdaptiveTests.half_contraction
#print axioms AdaptiveTests.half_contraction
example : AdaptiveTests.ratio_center_stmt := AdaptiveTests.ratio_center
#print axioms AdaptiveTests.ratio_center
example : AdaptiveTests.ratio_deviation_stmt := AdaptiveTests.ratio_deviation
#print axioms AdaptiveTests.ratio_deviation
example : AdaptiveTests.same_policy_test_stmt := AdaptiveTests.same_policy_test
#print axioms AdaptiveTests.same_policy_test
example : AdaptiveTests.likelihood_experiment_stmt := AdaptiveTests.likelihood_experiment
#print axioms AdaptiveTests.likelihood_experiment
example : AdaptiveTests.change_of_measure_stmt := AdaptiveTests.change_of_measure
#print axioms AdaptiveTests.change_of_measure
example : AdaptiveTests.root_payoff_stmt := AdaptiveTests.root_payoff
#print axioms AdaptiveTests.root_payoff
example : AdaptiveTests.iterate_root_stmt := AdaptiveTests.iterate_root
#print axioms AdaptiveTests.iterate_root
example : AdaptiveTests.prediction_error_stmt := AdaptiveTests.prediction_error
#print axioms AdaptiveTests.prediction_error
example : AdaptiveTests.committed_action_stmt := AdaptiveTests.committed_action
#print axioms AdaptiveTests.committed_action
example : AdaptiveTests.matching_action_stmt := AdaptiveTests.matching_action
#print axioms AdaptiveTests.matching_action
example : AdaptiveTests.order_obstruction_stmt := AdaptiveTests.order_obstruction
#print axioms AdaptiveTests.order_obstruction
example : AdaptiveTests.active_inverse_stmt := AdaptiveTests.active_inverse
#print axioms AdaptiveTests.active_inverse
example : AdaptiveTests.active_one_stmt := AdaptiveTests.active_one
#print axioms AdaptiveTests.active_one
example : AdaptiveTests.active_square_stmt := AdaptiveTests.active_square
#print axioms AdaptiveTests.active_square
example : AdaptiveTests.active_uniform_stmt := AdaptiveTests.active_uniform
#print axioms AdaptiveTests.active_uniform
example : AdaptiveTests.terminal_inverse_stmt := AdaptiveTests.terminal_inverse
#print axioms AdaptiveTests.terminal_inverse
example : AdaptiveTests.terminal_square_stmt := AdaptiveTests.terminal_square
#print axioms AdaptiveTests.terminal_square
example : AdaptiveTests.mask_sum_stmt := AdaptiveTests.mask_sum
#print axioms AdaptiveTests.mask_sum
example : AdaptiveTests.overlap_max_stmt := AdaptiveTests.overlap_max
#print axioms AdaptiveTests.overlap_max
example : AdaptiveTests.signed_formula_stmt := AdaptiveTests.signed_formula
#print axioms AdaptiveTests.signed_formula
example : AdaptiveTests.mask_square_stmt := AdaptiveTests.mask_square
#print axioms AdaptiveTests.mask_square
example : AdaptiveTests.ordinary_range_stmt := AdaptiveTests.ordinary_range
#print axioms AdaptiveTests.ordinary_range
example : AdaptiveTests.calibration_range_stmt := AdaptiveTests.calibration_range
#print axioms AdaptiveTests.calibration_range
example : AdaptiveTests.negative_column_stmt := AdaptiveTests.negative_column
#print axioms AdaptiveTests.negative_column
example : AdaptiveTests.register_obstruction_stmt := AdaptiveTests.register_obstruction
#print axioms AdaptiveTests.register_obstruction
example : AdaptiveTests.positive_direction_stmt := AdaptiveTests.positive_direction
#print axioms AdaptiveTests.positive_direction
example : AdaptiveTests.orient_direction_stmt := AdaptiveTests.orient_direction
#print axioms AdaptiveTests.orient_direction
example : AdaptiveTests.leave_column_stmt := AdaptiveTests.leave_column
#print axioms AdaptiveTests.leave_column
example : AdaptiveTests.reduce_column_stmt := AdaptiveTests.reduce_column
#print axioms AdaptiveTests.reduce_column
example : AdaptiveTests.diagonal_budget_stmt := AdaptiveTests.diagonal_budget
#print axioms AdaptiveTests.diagonal_budget
example : AdaptiveTests.rank_budget_stmt := AdaptiveTests.rank_budget
#print axioms AdaptiveTests.rank_budget
example : AdaptiveTests.trace_bound_stmt := AdaptiveTests.trace_bound
#print axioms AdaptiveTests.trace_bound
example : AdaptiveTests.posterior_rows_stmt := AdaptiveTests.posterior_rows
#print axioms AdaptiveTests.posterior_rows
example : AdaptiveTests.transfer_columns_stmt := AdaptiveTests.transfer_columns
#print axioms AdaptiveTests.transfer_columns
example : AdaptiveTests.coverage_price_stmt := AdaptiveTests.coverage_price
#print axioms AdaptiveTests.coverage_price
example : AdaptiveTests.detection_threshold_stmt := AdaptiveTests.detection_threshold
#print axioms AdaptiveTests.detection_threshold
example : AdaptiveTests.accuracy_budget_stmt := AdaptiveTests.accuracy_budget
#print axioms AdaptiveTests.accuracy_budget
example : AdaptiveTests.planning_margin_stmt := AdaptiveTests.planning_margin
#print axioms AdaptiveTests.planning_margin
example : AdaptiveTests.no_case_stmt := AdaptiveTests.no_case
#print axioms AdaptiveTests.no_case
example : AdaptiveTests.value_gap_stmt := AdaptiveTests.value_gap
#print axioms AdaptiveTests.value_gap
example : AdaptiveTests.midpoint_rule_stmt := AdaptiveTests.midpoint_rule
#print axioms AdaptiveTests.midpoint_rule

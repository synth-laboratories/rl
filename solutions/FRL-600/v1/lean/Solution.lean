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
# Policy changes under random subsets

The last theorem, no_polynomial, quantifies over arbitrary constants
and powers. Its inputs do not include an MDP, an execution, a schedule
or a lower bound. Ordinary asserts stochasticity with a single discount.
legal_moves identifies the nonempty subsets on which expected recurses.

The proof first derives a pathwise bound for lists, then builds and
checks a finite instance of every list. scheduled_mdp transfers that
bound to a stochastic model with a sink. random_subsets combines it with
finite summation over independent fair marks. This version uses direct
affine averages, padding and a comb of binary comparisons. It does not
require strict comparisons off the run or a bound on row support.

Time t denotes the policy *before* update t. On a list of length n,
the input has index 0, and decision j (0 ≤ j < n) has value at index j+1.
Schedules may mark any set of states at a tick. The comparisons permit
arbitrary choices at ties. All selected-row values in a tick are simultaneous.
-/

open Finset Filter Topology

namespace RandomPI
noncomputable section

def During (a b : ℕ) (P : ℕ → Prop) : Prop := ∀ t, a ≤ t → t < b → P t

def advance_stmt : Prop :=
  ∀ (P : ℕ → Prop) (a b : ℕ), a ≤ b → P a →
    (∀ t, a ≤ t → t < b → P t → P (t+1)) → P b

theorem advance : advance_stmt := by
  intro P a b h
  induction b, h using Nat.le_induction with
  | base => exact fun p _ => p
  | succ t hat ih =>
    intro p next
    apply next t hat (Nat.lt_succ_self _)
    exact ih p (fun k h l => next k h (by omega))

/-- A list of binary decisions. The two alternatives at position j
are the preceding value and the local offer. -/
structure Line where
  n : ℕ
  pos : 0 < n
  val : ℕ → ℕ → ℝ
  offer : ℕ → ℕ → ℝ
  go : ℕ → ℕ → Prop
  hit : ℕ → ℕ → Prop
  forward : ∀ t i, i < n → go t i → val t (i+1) = val t i
  taking : ∀ t i, i < n → ¬go t i → val t (i+1) = offer t i
  persistent : ∀ t i, i < n → ¬hit t i → (go (t+1) i ↔ go t i)
  better : ∀ t i, i < n → hit t i → offer t i < val t i → go (t+1) i
  worse : ∀ t i, i < n → hit t i → val t i < offer t i → ¬go (t+1) i
  improve : ∀ t i, i < n → hit t i → offer t i ≤ val (t+1) (i+1)
  monotone : ∀ i, i ≤ n → Monotone (fun t => val t i)

def Line.out (w : Line) (t : ℕ) : ℝ := w.val t w.n
def Line.src (w : Line) (t : ℕ) : ℝ := w.val t 0
def Line.Head (w : Line) (t j : ℕ) : Prop := ∀ i < j, w.go t i
def Line.Thru (w : Line) (t : ℕ) : Prop := w.Head t w.n
def Line.Tail (w : Line) (t j : ℕ) : Prop := ∀ i, j ≤ i → i < w.n → ¬w.go t i
def Line.Reset (w : Line) (t : ℕ) : Prop := w.Tail t 0
def Line.Rising (w : Line) (t : ℕ) : Prop :=
  ∀ i j, i < j → j < w.n → w.offer t i < w.offer t j
def Line.Under (w : Line) (t : ℕ) : Prop :=
  ∀ i < w.n, w.src t < w.offer t i
def Line.Above (w : Line) (t : ℕ) : Prop :=
  ∀ i < w.n, w.offer t i < w.src t
def Line.Fair (w : Line) (m : ℕ) : Prop :=
  ∀ a i, i < w.n → ∃ t, a ≤ t ∧ t < a+m ∧ w.hit t i
def Line.Ordered (w : Line) (m : ℕ) : Prop :=
  ∀ a : ℕ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ i < w.n, a ≤ σ i ∧ σ i < a+(m+4*w.n) ∧ w.hit (σ i) i

def head_eq_stmt : Prop :=
  ∀ (w : Line) (t j : ℕ), j ≤ w.n → w.Head t j → w.val t j = w.src t

theorem head_eq : head_eq_stmt := by
  intro w t j h p
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [w.forward t j h (p j (by omega))]
    exact ih (by omega) (fun i a => p i (by omega))

def thru_eq_stmt : Prop := ∀ (w : Line) t, w.Thru t → w.out t = w.src t

theorem thru_eq : thru_eq_stmt := by
  intro w t h
  exact head_eq w t w.n le_rfl h

def last_local_stmt : Prop :=
  ∀ (w : Line) (t j : ℕ), j ≤ w.n → ¬w.Head t j →
    ∃ i < j, w.val t j = w.offer t i

theorem last_local : last_local_stmt := by
  intro w t j h p
  induction j with
  | zero => exact (p (fun i g => (Nat.not_lt_zero _ g).elim)).elim
  | succ j ih =>
    by_cases k : w.go t j
    · have a : ¬w.Head t j := by
        intro e
        apply p
        intro i g
        rcases Nat.lt_succ_iff_lt_or_eq.mp g with q|rfl
        · exact e i q
        exact k
      obtain ⟨i,f,b⟩ := ih (by omega) a
      exact ⟨i,by omega,(w.forward t j h k).trans b⟩
    exact ⟨j,by omega,w.taking t j h k⟩

def end_cases_stmt : Prop :=
  ∀ (w : Line) (t : ℕ), w.out t = w.src t ∨ ∃ i < w.n, w.out t = w.offer t i

theorem end_cases : end_cases_stmt := by
  intro w t
  by_cases h : w.Thru t
  · exact Or.inl (thru_eq w t h)
  exact Or.inr (last_local w t w.n le_rfl h)

def tail_block_stmt : Prop :=
  ∀ (w : Line) (t j : ℕ), w.Tail t j → j < w.n → ¬w.Thru t

theorem tail_block : tail_block_stmt := by
  intro w t j p h full
  exact p j le_rfl h (full j h)

def hold_local_stmt : Prop :=
  ∀ (w : Line) t i, i < w.n → w.val t i < w.offer t i →
    ¬w.go t i → ¬w.go (t+1) i

theorem hold_local : hold_local_stmt := by
  intro w t i h p q
  by_cases f : w.hit t i
  · exact w.worse t i h f p
  exact fun e => q ((w.persistent t i h f).mp e)

def hold_forward_stmt : Prop :=
  ∀ (w : Line) t i, i < w.n → w.offer t i < w.val t i →
    w.go t i → w.go (t+1) i

theorem hold_forward : hold_forward_stmt := by
  intro w t i h p q
  by_cases f : w.hit t i
  · exact w.better t i h f p
  exact (w.persistent t i h f).mpr q

/-- No front can cross two consecutive local positions at one tick. -/
def shield_step_stmt : Prop :=
  ∀ (w : Line) t j, w.Rising t → w.Tail t j → w.Tail (t+1) (j+1)

theorem shield_step : shield_step_stmt := by
  intro w t j r h i a b
  apply hold_local w t i b _ (h i (by omega) b)
  rw [←Nat.sub_add_cancel (show 1 ≤ i by omega)] at b ⊢
  rw [w.taking t (i-1) (by omega) (h _ (by omega) (by omega))]
  exact r _ _ (by omega) b

def shield_stmt : Prop :=
  ∀ (w : Line) a b j, a ≤ b → w.Tail a j → During a b w.Rising →
    w.Tail b (j+(b-a))

theorem shield : shield_stmt := by
  intro w a b j hab start r
  apply advance (fun t => w.Tail t (j+(t-a))) a b hab
  · simpa using start
  intro t hat ht p
  rw [show j+(t+1-a)=j+(t-a)+1 by omega]
  exact shield_step w t _ (r t hat ht) p

def payment (w : Line) (cost : ℕ → ℕ) : Prop :=
  ∀ t i, i < w.n → ¬w.go t i → w.go (t+1) i → cost t < cost (t+1)

/-- Lower bound in actual policy changes even when no-change ticks occur. -/
def pay_length_stmt : Prop :=
  ∀ (w : Line) (cost : ℕ → ℕ) (a b : ℕ), Monotone cost → payment w cost →
    a ≤ b → w.Reset a → During a b w.Rising → w.Thru b →
    cost a+w.n ≤ cost b

theorem pay_length : pay_length_stmt := by
  intro w cost a b inc pay h reset r full
  have e : w.Tail b (cost b-cost a) := by
    apply advance (fun t => w.Tail t (cost t-cost a)) a b h
    · simpa [Line.Reset] using reset
    intro t hat ht p i hi u v
    by_cases z : cost (t+1) = cost t
    · rw [z] at hi
      exact (Nat.ne_of_lt (pay t i u (p _ hi u) v)) z.symm
    exact shield_step w t _ (r t hat ht) p i (by
      have h1 : cost t ≤ cost (t+1) := inc (by omega)
      have h2 := inc hat
      omega) u v
  have d := inc h
  by_contra bad
  exact tail_block w b _ e (by omega) full

def thru_step_stmt : Prop :=
  ∀ (w : Line) t, w.Thru t → w.Above t → w.Thru (t+1)

theorem thru_step : thru_step_stmt := by
  intro w t h p i hi
  apply hold_forward w t i hi _ (h i hi)
  rw [head_eq w t i hi.le (fun j l => h j (l.trans hi))]
  exact p i hi

def reset_at_stmt : Prop :=
  ∀ (w : Line) m a b, w.Fair m → a+m ≤ b →
  During a b (fun t => w.Rising t ∧ w.Under t) → w.Reset b

theorem reset_at : reset_at_stmt := by
  intro w m a b fair hab h i _ hi
  obtain ⟨t,l,u,f⟩ := fair a i hi
  have small : During a b (fun s => w.val s i < w.offer s i) := by
    intro s hs ht
    obtain ⟨r,d⟩ := h s hs ht
    by_cases p : w.Head s i
    · rw [head_eq w s i hi.le p]
      exact d _ hi
    obtain ⟨k,g,e⟩ := last_local w s i hi.le p
    rw [e]
    exact r k i g hi
  exact advance (fun s => ¬w.go s i) (t+1) b (by omega)
    (w.worse t i hi f (small t l (by omega)))
    (fun j hj hk => hold_local w j i hi (small _ (by omega) hk))

def ordered_fill_stmt : Prop :=
  ∀ (w : Line) m a b, w.Ordered m → a+(m+4*w.n) ≤ b →
    During a b w.Above → w.Thru b

theorem ordered_fill : ordered_fill_stmt := by
  intro w m a b ordered hab p
  obtain ⟨σ,h,f⟩ := ordered a
  suffices aux : ∀ i < w.n, ∀ t, σ i < t → t ≤ b → w.go t i by
    exact fun i q => aux i q b (lt_of_lt_of_le (f i q).2.1 hab) le_rfl
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro t hl hu
    have smaller : ∀ s, σ i ≤ s → s < b → w.offer s i < w.val s i := by
      intro s g u
      rw [head_eq w s i hi.le (fun j hj => ih j hj (hj.trans hi) s
        (lt_of_lt_of_le (h hj) g) u.le)]
      exact p s ((f i hi).1.trans g) u i hi
    exact advance (fun s => w.go s i) (σ i+1) t hl
      (w.better _ _ hi (f i hi).2.2 (smaller _ le_rfl (by omega)))
      (fun s lo up => hold_forward w s i hi (smaller _ (by omega) (by omega)))

def Line.Falling (w : Line) (t : ℕ) : Prop :=
  ∀ i j, i < j → j < w.n → w.offer t j < w.offer t i
def Line.Armed (w : Line) (t : ℕ) : Prop :=
  ¬w.go t 0 ∧ ∀ i < w.n, 0 < i → w.go t i

def armed_chain_stmt : Prop :=
  ∀ (w : Line) t j, 0 < j → j ≤ w.n → w.Armed t → w.val t j = w.offer t 0

theorem armed_chain : armed_chain_stmt := by
  intro w t j a b p
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j = 0
    · subst j
      exact w.taking _ _ b p.1
    rw [w.forward t j b (p.2 j b (by omega))]
    exact ih (by omega) (by omega)

def armed_hold_stmt : Prop :=
  ∀ (w : Line) t, w.Armed t → w.Falling t → w.src t < w.offer t 0 → w.Armed (t+1)

theorem armed_hold : armed_hold_stmt := by
  intro w t h p q
  refine ⟨hold_local w t 0 w.pos q h.1,?_⟩
  intro i hi hu
  apply hold_forward w t i hi _ (h.2 i hi hu)
  rw [armed_chain w t i hu hi.le h]
  exact p 0 i hu hi

def force_fwd_stmt : Prop :=
  ∀ (w : Line) m i a b, w.Fair m → i < w.n → a+m ≤ b →
    During a b (fun t => w.offer t i < w.val t i) → w.go b i

theorem force_fwd : force_fwd_stmt := by
  intro w m i a b f hi h p
  obtain ⟨t,l,u,k⟩ := f a i hi
  exact advance (fun s => w.go s i) (t+1) b (by omega)
    (w.better _ _ hi k (p _ l (by omega)))
    (fun j x y => hold_forward w j i hi (p _ (by omega) y))

def force_back_stmt : Prop :=
  ∀ (w : Line) m i a b, w.Fair m → i < w.n → a+m ≤ b →
    During a b (fun t => w.val t i < w.offer t i) → ¬w.go b i

theorem force_back : force_back_stmt := by
  intro w m i a b f hi h p
  obtain ⟨t,l,u,k⟩ := f a i hi
  exact advance (fun s => ¬w.go s i) (t+1) b (by omega)
    (w.worse _ _ hi k (p _ l (by omega)))
    (fun j x y => hold_local w j i hi (p _ (by omega) y))

/-- Two ordinary coverage blocks prepare a descending line from any policy. -/
def train_stmt : Prop :=
  ∀ (w : Line) m a b, w.Fair m → a+2*m ≤ b →
    During a b (fun t => w.Falling t ∧ w.src t < w.offer t 0 ∧ ∀ i < w.n, w.offer t i = w.offer a i) →
    w.Armed b

theorem train : train_stmt := by
  intro w m a b fair h p
  refine ⟨force_back w m 0 a b fair w.pos (by omega) (fun t l u => (p t l u).2.1),?_⟩
  intro i hi lo
  apply force_fwd w m i (a+m) b fair hi (by omega)
  intro t l u
  obtain ⟨k,hk,lk,mark⟩ := fair a (i-1) (by omega)
  have lt : i-1 < w.n := by omega
  have low : w.offer k (i-1) ≤ w.val t i := by
    have g := w.improve k _ lt mark
    rw [Nat.sub_add_cancel lo] at g
    exact g.trans (w.monotone i hi.le (show k+1 ≤ t by omega))
  have e : w.offer k (i-1) = w.offer t (i-1) :=
    ((p k hk (by omega)).2.2 _ lt).trans ((p t (by omega) u).2.2 _ lt).symm
  rw [e] at low
  exact ((p t (by omega) u).1 (i-1) i (by omega) hi).trans_le low

def launch_step_stmt : Prop :=
  ∀ (w : Line) t, w.Falling t → w.Above t → w.Armed t →
    w.Armed (t+1) ∨ w.Thru (t+1)

theorem launch_step : launch_step_stmt := by
  intro w t p u h
  have later : ∀ i < w.n, 0 < i → w.go (t+1) i := by
    intro i h1 h0
    apply hold_forward w t i h1 _ (h.2 i h1 h0)
    rw [armed_chain _ _ _ h0 h1.le h]
    exact p 0 i h0 h1
  by_cases a : w.go (t+1) 0
  · right
    intro i l
    by_cases e : i = 0
    · exact e.symm ▸ a
    exact later _ l (by omega)
  exact Or.inl ⟨a,later⟩

def launch_stmt : Prop :=
  ∀ (w : Line) m a b, w.Fair m → a+m ≤ b → w.Armed a →
    During a b w.Above → During a (a+m) w.Falling → w.Thru b

theorem launch : launch_stmt := by
  intro w m a b fair ab h above fall
  have z := advance (fun t => w.Armed t ∨ w.Thru t) a (a+m)
    (by omega) (Or.inl h) (by
      intro t ht ut y
      rcases y with y|y
      · exact launch_step w t (fall t ht ut) (above _ ht (by omega)) y
      exact Or.inr (thru_step w t y (above _ ht (by omega))))
  have g : w.go (a+m) 0 := force_fwd w m 0 a (a+m) fair w.pos le_rfl
    (fun t l u => above t l (by omega) 0 w.pos)
  exact advance w.Thru (a+m) b ab (z.resolve_left (fun e => e.1 g))
    (fun t l u p => thru_step w t p (above _ (by omega) u))

def final_local_stmt : Prop :=
  ∀ (w : Line) t j, j < w.n → w.Tail t j → w.out t = w.offer t (w.n-1)

theorem final_local : final_local_stmt := by
  intro w t j a h
  have e := w.taking t (w.n-1) (by omega) (h _ (by omega) (by omega))
  rw [Nat.sub_add_cancel w.pos] at e
  exact e

/-! ### Register interfaces

The data below isolate the input and output of the small binary maximum
trees from the lists. The time and position variables of distinct lines
are independent. Only the scalar inputs and outputs are shared. -/

def eps : ℝ := 1/256

structure Code (ι : Type) where
  m : ℕ
  scale : 1 ≤ m
  M : ℕ
  bit : ℕ → ι → Prop
  r : ℝ
  positive : 0 < r
  loss : r < 1
  close : ∀ n : ℕ, n ≤ M → (n:ℝ)-eps < r*n

def Code.η {ι : Type} (p : Code ι) : ℝ := 1-p.r
def Code.B {ι : Type} (p : Code ι) (n : ℕ) : ℝ := p.r*n-1/4
def Code.q {ι : Type} (p : Code ι) (n : ℕ) : ℝ := p.r*n-1/8
def Code.P {ι : Type} (p : Code ι) (n : ℕ) : ℝ := p.r*n-1/16

structure Reg (ι : Type) where
  K : Line
  Z : Line
  D : Line
  Q : Line
  R : Line
  C : ι → Line
  V : ι → Line

variable {ι : Type}

def Reg.x (A : Reg ι) (t : ℕ) : ℝ := A.K.out t
def Digit (w : Line) (t j : ℕ) (on : Prop) : Prop :=
  (on → w.Thru t) ∧ (¬on → w.Tail t j)
def Pattern (p : Code ι) (A : Reg ι) (n t j : ℕ) : Prop :=
  A.Z.Thru t ∧ ∀ u, Digit (A.C u) t j (p.bit n u)
def ShowWord (p : Code ι) (A : Reg ι) (n t j : ℕ) : Prop :=
  A.K.Thru t ∧ Pattern p A n t j
def Cleared (A : Reg ι) (t : ℕ) : Prop :=
  A.D.Reset t ∧ A.Q.Reset t ∧ ∀ u, (A.V u).Reset t

def Relative (p : Code ι) (A : Reg ι) (n t : ℕ) : Prop :=
  ∀ u, (p.bit n u → (A.C u).out t = A.x t + eps) ∧
       (¬p.bit n u → (A.C u).out t = A.x t)
def Read (p : Code ι) (A : Reg ι) (n t : ℕ) : Prop :=
  A.x t = n ∧ Relative p A n t
def Codes (q c : ℝ) (b : Prop) : Prop := (b → q < c) ∧ (¬b → c < q)

def blend (w : Line) (z v : ℝ) (i : ℕ) : ℝ :=
  v + (((i:ℝ)+1)/w.n)*(z-v)

structure Timed (m len : ℕ) (w : Line) : Prop where
  length : w.n = len
  fair : w.Fair m
  ordered : w.Ordered m
  slope : ∀ t, w.Rising t

structure Wiring (p : Code ι) (A Y : Reg ι) : Prop where
  k : Timed p.m (650*p.m) A.K
  z : Timed p.m (2*p.m) A.Z
  d : Timed p.m (140*p.m) A.D
  q : Timed p.m (32*p.m) A.Q
  v : ∀ u, Timed p.m (5*p.m) (A.V u)
  c : ∀ u, (A.C u).n = 7000*p.m
  cf : ∀ u, (A.C u).Fair p.m
  one : A.R.n = 1
  rf : A.R.Fair p.m
  early : ∀ t, A.R.offer t 0 = p.r*Y.x t-1/4
  late : ∀ t, A.R.src t = A.D.out t
  din : ∀ t, A.D.src t = p.r*Y.x t-1/16
  qin : ∀ t, A.Q.src t = p.r*Y.x t-1/8
  dout : ∀ t i, i < A.D.n →
    p.r*A.x t-1/32 ≤ A.D.offer t i ∧ A.D.offer t i ≤ p.r*A.x t-3/128
  qout : ∀ t i, i < A.Q.n →
    p.r*A.x t-7/64 ≤ A.Q.offer t i ∧ A.Q.offer t i ≤ p.r*A.x t-13/128
  vout : ∀ u t i, i < (A.V u).n →
    p.r*A.x t-7/64 ≤ (A.V u).offer t i ∧ (A.V u).offer t i ≤ p.r*A.x t-13/128
  zin : ∀ t, A.Z.src t = A.x t
  zout : ∀ t i, i < A.Z.n →
    A.Q.out t-1/64 ≤ A.Z.offer t i ∧ A.Z.offer t i ≤ A.Q.out t
  zlast : ∀ t, A.Z.offer t (A.Z.n-1) = A.Q.out t
  kout : ∀ t i, i < A.K.n →
    A.R.out t-p.η/4 ≤ A.K.offer t i ∧ A.K.offer t i ≤ A.R.out t
  klast : ∀ t, A.K.offer t (A.K.n-1) = A.R.out t
  cin : ∀ u t, (A.C u).src t = A.x t+eps
  cout : ∀ u t i, i < (A.C u).n →
    (A.C u).offer t i = blend (A.C u) (A.Z.out t) ((A.V u).out t) i
  /-- Feedback on exact digit endpoints, even while the root is on the bridge. -/
  cost : ∀ n t, n ≤ p.M → Relative p A n t → A.K.src t = p.r*A.x t + p.η*n
  /-- Raw bounds and settling time at the roots of the comparison trees. -/
  leaf : ∀ u t y, (∀ l, (Y.C l).out t ≤ y+eps) →
    (A.V u).src t ≤ p.r*y-1/8+eps
  range : ∀ u n t, n < p.M → Read p Y n t →
    p.q n-eps ≤ (A.V u).src t ∧ (A.V u).src t ≤ p.q n+eps
  settle : ∀ u n a b, n < p.M → During a b (Read p Y n) →
    ∃ x, Codes (p.q n) x (p.bit (n+1) u) ∧
      During (a+5*p.m) b (fun t => (A.V u).src t = x)

def eta_pos_stmt : Prop := ∀ {ι : Type} (p : Code ι), 0 < p.η

theorem eta_pos : eta_pos_stmt := by
  intro ι p
  exact sub_pos.mpr p.loss

def blend_last_stmt : Prop := ∀ (w : Line) (z v : ℝ), blend w z v (w.n-1) = z

theorem blend_last : blend_last_stmt := by
  intro w z v
  have g : 0 < (w.n:ℝ) := by exact_mod_cast w.pos
  unfold blend
  rw [←Nat.cast_succ,show (w.n-1).succ = w.n by have := w.pos; omega,div_self g.ne']
  ring

def blend_rise_stmt : Prop :=
  ∀ (w : Line) (z v : ℝ) (i j : ℕ), i < j → v < z →
    blend w z v i < blend w z v j

theorem blend_rise : blend_rise_stmt := by
  intro w z v i j a b
  unfold blend
  apply add_lt_add_left
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ a)
      (by exact_mod_cast w.pos)) (sub_pos.mpr b)

def blend_fall_stmt : Prop :=
  ∀ (w : Line) (z v : ℝ) (i j : ℕ), i < j → z < v →
    blend w z v j < blend w z v i

theorem blend_fall : blend_fall_stmt := by
  intro w z v i j a b
  unfold blend
  apply add_lt_add_left
  exact mul_lt_mul_of_neg_right
    (div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ a)
      (by exact_mod_cast w.pos)) (sub_neg.mpr b)

def blend_bound_stmt : Prop :=
  ∀ (w : Line) (z v h : ℝ) (i : ℕ), i < w.n → z ≤ h → v ≤ h →
    blend w z v i ≤ h

theorem blend_bound : blend_bound_stmt := by
  intro w z v h i u l r
  unfold blend
  have wp : 0 < (w.n:ℝ) := by exact_mod_cast w.pos
  have x : ((i:ℝ)+1)/w.n ≤ 1 := by
    rw [div_le_iff₀ wp,one_mul]
    exact_mod_cast u
  linarith only [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr r),
    mul_nonneg (show 0 ≤ ((i:ℝ)+1)/w.n by positivity) (sub_nonneg.mpr l)]

def blend_low_stmt : Prop :=
  ∀ (w : Line) (z v h : ℝ) (i : ℕ), i < w.n → h < z → h < v →
    h < blend w z v i

theorem blend_low : blend_low_stmt := by
  intro w z v h i u l r
  have e := blend_bound w (-z) (-v) (max (-z) (-v)) i u (le_max_left ..) (le_max_right ..)
  have g : max (-z) (-v) < -h := max_lt (by linarith) (by linarith)
  unfold blend at e ⊢
  linarith only [g,e]

def blend_start_stmt : Prop :=
  ∀ (w : Line) (z v h : ℝ), 2 ≤ w.n → z < v → h < (z+v)/2 →
    h < blend w z v 0

theorem blend_start : blend_start_stmt := by
  intro w z v h pos hv hi
  have left : (2:ℝ) ≤ w.n := by exact_mod_cast pos
  have small : ((0:ℝ)+1)/w.n ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  unfold blend
  push_cast
  linarith only [hi,mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hv.le)]

def digit_slope_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y → ∀ u t,
    (A.V u).out t < A.Z.out t → (A.C u).Rising t

theorem digit_slope : digit_slope_stmt := by
  intro ι p A Y w u t h i j a b
  rw [w.cout u t i (a.trans b),w.cout u t j b]
  exact blend_rise _ _ _ i j a h

def digit_desc_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y → ∀ u t,
    A.Z.out t < (A.V u).out t → (A.C u).Falling t

theorem digit_desc : digit_desc_stmt := by
  intro ι p A Y w u t h i j a b
  rw [w.cout u t i (a.trans b),w.cout u t j b]
  exact blend_fall _ _ _ i j a h

def digit_pass_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y → ∀ u t,
    (A.V u).out t ≤ A.x t → A.Z.out t ≤ A.x t → (A.C u).Above t

theorem digit_pass : digit_pass_stmt := by
  intro ι p A Y w u t h k i hi
  rw [w.cin,w.cout u t i hi]
  exact (blend_bound _ _ _ _ _ hi k h).trans_lt (by unfold eps; linarith)

def pattern_write_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y →
    ∀ n t j, j < 7000*p.m → Pattern p A n t j → Relative p A n t

theorem pattern_write : pattern_write_stmt := by
  intro ι p A Y w n t j hj h u
  constructor
  · intro on
    exact (thru_eq _ _ ((h.2 u).1 on)).trans (w.cin u t)
  intro off
  have b := (A.C u).pos
  rw [final_local _ _ j (by rw [w.c]; exact hj) ((h.2 u).2 off),
    w.cout u t _ (by omega),blend_last,thru_eq _ _ h.1,w.zin]

def read_display_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y →
    ∀ n t j, n ≤ p.M → j < 7000*p.m → ShowWord p A n t j → Read p A n t

theorem read_display : read_display_stmt := by
  intro ι p A Y w n t j hn hj h
  have e := pattern_write w n t j hj h.2
  refine ⟨?_,e⟩
  have k : A.x t = p.r*A.x t+p.η*n :=
    (thru_eq _ _ h.1).trans (w.cost n t hn e)
  apply mul_left_cancel₀ (eta_pos p).ne'
  unfold Code.η at k ⊢
  linarith only [k]

def loosen_stmt : Prop :=
  ∀ {ι : Type} (p : Code ι) (A : Reg ι) n t j k, j ≤ k →
    ShowWord p A n t j → ShowWord p A n t k

theorem loosen : loosen_stmt := by
  intro ι p A n t j k h e
  refine ⟨e.1,e.2.1,?_⟩
  intro u
  exact ⟨(e.2.2 u).1,fun off i a b => (e.2.2 u).2 off i (h.trans a) b⟩

def advance_pattern_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y →
    ∀ n t j, Pattern p A n t j → A.Q.out t < A.x t →
    (∀ u, (A.V u).out t < A.x t) → Pattern p A n (t+1) (j+1)

theorem advance_pattern : advance_pattern_stmt := by
  intro ι p A Y w n t j h q v
  have z := (thru_eq _ _ h.1).trans (w.zin t)
  refine ⟨thru_step _ _ h.1 ?_,?_⟩
  · intro i h1
    rw [w.zin]
    exact (w.zout t i h1).2.trans_lt q
  intro u
  constructor
  · intro b
    exact thru_step _ _ ((h.2 u).1 b) (digit_pass w u t (v u).le z.le)
  intro b
  exact shield_step _ _ _ (digit_slope w u t (by rw [z]; exact v u)) ((h.2 u).2 b)

def end_limit_stmt : Prop :=
  ∀ (w : Line) t h, w.src t ≤ h → (∀ i < w.n, w.offer t i ≤ h) → w.out t ≤ h

theorem end_limit : end_limit_stmt := by
  intro w t h a b
  rcases end_cases w t with f|⟨i,u,c⟩
  · exact f.le.trans a
  exact c.le.trans (b i u)

def damp_stmt : Prop :=
  ∀ {ι : Type} (p : Code ι) (x : ℝ), 0 ≤ x → p.r*x ≤ x

theorem damp : damp_stmt := by
  intro ι p x h
  exact mul_le_of_le_one_left h p.loss.le

def head_limit_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y →
    ∀ n t, n < p.M → Read p Y n t → A.x t ≤ n →
    ∀ u, (A.C u).out t ≤ (n:ℝ)+eps

theorem head_limit : head_limit_stmt := by
  intro ι p A Y w n t hn h g u
  have a : p.r*A.x t ≤ n :=
    (mul_le_mul_of_nonneg_left g p.positive.le).trans (damp p _ (by positivity))
  have b := damp p (n:ℝ) (by positivity)
  have q : A.Q.out t ≤ n := by
    apply end_limit
    · rw [w.qin,h.1]
      linarith
    intro i hi
    linarith [(w.qout t i hi).2]
  have z : A.Z.out t ≤ n := by
    apply end_limit
    · rw [w.zin]
      exact g
    exact fun i hi => (w.zout t i hi).2.trans q
  have v : (A.V u).out t ≤ n := by
    apply end_limit
    · have r := (w.range u n t hn h).2
      unfold Code.q eps at r
      linarith
    intro i hi
    linarith [(w.vout u t i hi).2]
  apply end_limit
  · rw [w.cin]
    linarith
  intro i hi
  rw [w.cout u t i hi]
  exact (blend_bound _ _ _ _ i hi z v).trans (by unfold eps; linarith)

/-! ### Holding a display while the other register is being rewritten -/

def Quiet {ι : Type} (A : Reg ι) (t : ℕ) : Prop :=
  A.D.Under t ∧ A.Q.Under t ∧ (∀ u, (A.V u).Under t) ∧
  A.K.Above t ∧ A.Q.out t < A.x t ∧ ∀ u, (A.V u).out t < A.x t

def held_low_stmt : Prop :=
  ∀ (w : Line) t h, w.Under t → (∀ i < w.n, w.offer t i < h) → w.out t < h

theorem held_low : held_low_stmt := by
  intro w t h low lt
  rcases end_cases w t with e|⟨i,d,e⟩
  · exact e.le.trans_lt ((low 0 w.pos).trans (lt _ w.pos))
  exact e.le.trans_lt (lt i d)

def quiet_side_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {Y A : Reg ι}, Wiring p Y A →
    ∀ t, Y.K.Thru t → 0 ≤ Y.x t → A.x t ≤ Y.x t → (∀ u, (A.C u).out t ≤ Y.x t+eps) → Quiet Y t

theorem quiet_side : quiet_side_stmt := by
  intro ι p Y A w t full y x digits
  have small := damp p _ y
  have comp := mul_le_mul_of_nonneg_left x p.positive.le
  have d : Y.D.Under t := by
    intro i h
    rw [w.din]
    linarith only [comp,(w.dout t i h).1]
  have q : Y.Q.Under t := by
    intro i h
    rw [w.qin]
    linarith only [comp,(w.qout t i h).1]
  have v : ∀ u, (Y.V u).Under t := by
    intro u i h
    have f := w.leaf u t _ digits
    unfold eps at f
    linarith only [f,(w.vout u t i h).1]
  have d0 : Y.D.out t < Y.x t := held_low _ _ _ d
    (fun i h => by linarith only [small,(w.dout t i h).2])
  have r : Y.R.out t < Y.x t := by
    rcases end_cases Y.R t with e|⟨i,h,e⟩
    · rwa [e,w.late]
    rw [w.one] at h
    rw [e,show i=0 by omega,w.early]
    linarith only [small,comp]
  have xq := held_low Y.Q t (Y.x t) q
    (fun i h => by linarith only [small,(w.qout t i h).2])
  refine ⟨d,q,v,?_,xq,?_⟩
  · intro i h
    have k : Y.K.src t = Y.x t := by
      exact (thru_eq _ _ full).symm
    rw [k]
    exact (w.kout t i h).2.trans_lt r
  intro u
  exact held_low _ _ _ (v u)
    (fun i h => by linarith only [small,(w.vout u t i h).2])

def held_step_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {Y A : Reg ι}, Wiring p Y A →
    ∀ n t j, ShowWord p Y n t j → Quiet Y t → ShowWord p Y n (t+1) (j+1)

theorem held_step : held_step_stmt := by
  intro ι p Y A w n t j h q
  obtain ⟨_,_,_,a,b,c⟩ := q
  exact ⟨thru_step _ _ h.1 a,advance_pattern w n t j h.2 b c⟩

def cleared_hold_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {Y A : Reg ι}, Wiring p Y A →
    ∀ a b, a+p.m ≤ b → During a b (Quiet Y) → Cleared Y b

theorem cleared_hold : cleared_hold_stmt := by
  intro ι p Y A w a b h u
  exact ⟨reset_at _ _ a b w.d.fair h (fun t l q => ⟨w.d.slope t,(u t l q).1⟩),
    reset_at _ _ a b w.q.fair h (fun t l q => ⟨w.q.slope t,(u t l q).2.1⟩),
    fun k => reset_at _ _ a b (w.v k).fair h
      (fun t l q => ⟨(w.v k).slope t,(u t l q).2.2.1 k⟩)⟩

/-! ### The opening interval and the first return to an all-forward cycle -/

structure Start {ι : Type} (p : Code ι) (A Y : Reg ι) (n a : ℕ) : Prop where
  positive : 1 ≤ n
  room : n < p.M
  write : Wiring p A Y
  keep : Wiring p Y A
  old : ShowWord p A (n-1) a (6400*p.m)
  clear : Cleared A a
  fresh : ShowWord p Y n a (3200*p.m)

def open_nonneg_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a : ℕ}, Start p A Y n a →
    ∀ t, a ≤ t → 0 ≤ A.x t

theorem open_nonneg : open_nonneg_stmt := by
  intro ι p A Y n a s t h
  have m := p.scale
  have q := s.room
  have init := (read_display s.write (n-1) a (6400*p.m) (by omega) (by omega) s.old).1
  have g : A.x a ≤ A.x t := A.K.monotone _ le_rfl h
  exact (show 0 ≤ A.x a by rw [init]; positivity).trans g

def open_pattern_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a : ℕ}, Start p A Y n a →
    ∀ t, a ≤ t → t ≤ a+5*p.m → Pattern p A (n-1) t (6400*p.m+(t-a))

theorem open_pattern : open_pattern_stmt := by
  intro ι p A Y n a s b g l
  have w := s.write
  apply advance (fun t => Pattern p A (n-1) t (6400*p.m+(t-a))) a b g
  · simpa using s.old.2
  intro t ht kt z
  have f := damp p _ (open_nonneg s t ht)
  rw [show 6400*p.m+(t+1-a)=6400*p.m+(t-a)+1 by omega]
  apply advance_pattern w _ _ _ z
  · obtain ⟨i,u,e⟩ := last_local A.Q t A.Q.n le_rfl
      (tail_block A.Q _ _ (shield A.Q a t 0 ht s.clear.2.1 (fun t _ _ => w.q.slope t))
        (by rw [w.q.length]; omega))
    unfold Line.out
    linarith only [e,(w.qout t i u).2,f]
  intro u
  obtain ⟨i,k,e⟩ := last_local (A.V u) t (A.V u).n le_rfl
    (tail_block _ _ _ (shield _ a t 0 ht (s.clear.2.2 u) (fun t _ _ => (w.v u).slope t))
      (by rw [(w.v u).length]; omega))
  unfold Line.out
  linarith only [e,(w.vout u t i k).2,f]

def early_delta_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a : ℕ}, Start p A Y n a →
    ∀ t, a ≤ t → t < a+140*p.m → A.D.out t < A.x t

theorem early_delta : early_delta_stmt := by
  intro ι p A Y n a s t h k
  have w := s.write
  have x := damp p _ (open_nonneg s t h)
  obtain ⟨i,l,e⟩ := last_local A.D t A.D.n le_rfl
    (tail_block A.D t _ (shield A.D a t 0 h s.clear.1 (fun j _ _ => w.d.slope j))
      (by rw [w.d.length]; omega))
  unfold Line.out
  linarith only [x,e,(w.dout t i l).2]

def bridge_eval_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y → ∀ t,
    (A.R.go t 0 → A.R.out t = A.D.out t) ∧
    (¬A.R.go t 0 → A.R.out t = p.r*Y.x t-1/4)

theorem bridge_eval : bridge_eval_stmt := by
  intro ι p A Y w t
  unfold Line.out
  rw [w.one]
  exact ⟨fun h => (A.R.forward t 0 A.R.pos h).trans (w.late t),
    fun h => (A.R.taking t 0 A.R.pos h).trans (w.early t)⟩

def k_cut_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y → ∀ t,
    ¬A.K.Thru t → A.x t ≤ A.R.out t

theorem k_cut : k_cut_stmt := by
  intro ι p A Y w t h
  obtain ⟨i,g,k⟩ := last_local A.K t A.K.n le_rfl h
  exact k.le.trans (w.kout t i g).2

def d_below_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y → ∀ n t,
    Read p Y n t → 0 ≤ A.x t → A.x t ≤ A.D.out t →
    A.D.Thru t ∧ A.D.out t = p.P n

theorem d_below : d_below_stmt := by
  intro ι p A Y w n t y x h
  by_cases d : A.D.Thru t
  · refine ⟨d,?_⟩
    rw [thru_eq _ _ d,w.din,y.1]
    rfl
  obtain ⟨i,g,k⟩ := last_local A.D t A.D.n le_rfl d
  unfold Line.out at h
  linarith only [h,k,(w.dout t i g).2,damp p _ x]

def root_ceiling_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a : ℕ}, Start p A Y n a →
    ∀ t, a ≤ t → Read p Y n t → (a+2*p.m ≤ t → ¬A.K.Thru t) →
      A.x t ≤ p.P n ∧ (t < a+140*p.m → A.x t ≤ p.B n)

theorem root_ceiling : root_ceiling_stmt := by
  intro ι p A Y n a s t h y cut
  have w := s.write
  have gap : p.B n ≤ p.P n := by unfold Code.B Code.P; linarith
  by_cases f : A.K.Thru t
  · have end0 : t < a+2*p.m := lt_of_not_ge (fun k => cut k f)
    have hs := s.positive
    have hu := s.room
    have e := (read_display w (n-1) t (6400*p.m+(t-a)) (by omega)
      (by omega) ⟨f,open_pattern s t h (by omega)⟩).1
    have x : A.x t ≤ p.B n := by
      rw [e,Nat.cast_sub hs,Nat.cast_one]
      have r := p.close n hu.le
      unfold Code.B
      unfold eps at r
      linarith only [r]
    exact ⟨x.trans gap,fun _ => x⟩
  have x := k_cut w t f
  by_cases g : A.R.go t 0
  · rw [(bridge_eval w t).1 g] at x
    have e := (d_below w n t y (open_nonneg s t h) x).2
    exact ⟨x.trans e.le,fun a1 => (not_lt_of_ge x (early_delta s t h a1)).elim⟩
  rw [(bridge_eval w t).2 g,y.1] at x
  exact ⟨x.trans gap,fun _ => x⟩

/-- Stop at the first all-forward policy after time a+2m,
or at the stated time limit if that happens earlier. -/
structure Interval {ι : Type} (p : Code ι) (A Y : Reg ι) (n a b : ℕ) : Prop
    extends Start p A Y n a where
  lower : a+2*p.m ≤ b
  upper : b ≤ a+3200*p.m
  stop : ∀ t, a+2*p.m ≤ t → t < b → ¬A.K.Thru t

def window_limit_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Interval p A Y n a b →
    ∀ t, a ≤ t → t < b → Read p Y n t →
      A.x t ≤ p.P n ∧ (t < a+140*p.m → A.x t ≤ p.B n)

theorem window_limit : window_limit_stmt := by
  intro ι p A Y n a b w t h u y
  exact root_ceiling w.toStart t h y (fun k => w.stop t k u)

def window_quiet_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Interval p A Y n a b →
    ∀ t, a ≤ t → t < b → Y.K.Thru t → Read p Y n t → Quiet Y t

theorem window_quiet : window_quiet_stmt := by
  intro ι p A Y n a b w t h u k y
  have cap := (window_limit w t h u y).1
  have lim : A.x t ≤ n := by
    unfold Code.P at cap
    linarith only [cap,damp p (n:ℝ) (by positivity)]
  apply quiet_side w.keep t k
  · rw [y.1]
    positivity
  · rw [y.1]
    exact lim
  rw [y.1]
  exact head_limit w.write n t w.room y lim

def holder_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Interval p A Y n a b →
    ∀ t, a ≤ t → t ≤ b →
      ShowWord p Y n t (3200*p.m+(t-a)) ∧ Read p Y n t

theorem holder : holder_stmt := by
  intro ι p A Y n a b w t h u
  have m := p.scale
  have upper := w.upper
  have init : ShowWord p Y n t (3200*p.m+(t-a)) := by
    apply advance (fun j => ShowWord p Y n j (3200*p.m+(j-a))) a t h
    · simpa using w.fresh
    intro j l r f
    have y := read_display w.keep n j (3200*p.m+(j-a)) w.room.le (by omega) f
    rw [show 3200*p.m+(j+1-a)=3200*p.m+(j-a)+1 by omega]
    exact held_step w.keep n j _ f (window_quiet w j l (r.trans_le u) f.1 y)
  exact ⟨init,read_display w.keep n t (3200*p.m+(t-a)) w.room.le (by omega) init⟩

def holder_ready_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Interval p A Y n a b →
    ShowWord p Y n b (6400*p.m) ∧ Cleared Y b

theorem holder_ready : holder_ready_stmt := by
  intro ι p A Y n a b w
  have e := w.lower
  have u := w.upper
  refine ⟨loosen p Y n b (3200*p.m+(b-a)) _ (by omega) (holder w b (by omega) le_rfl).1,?_⟩
  apply cleared_hold w.keep a b (by omega)
  intro t l r
  obtain ⟨d,y⟩ := holder w t l r.le
  exact window_quiet w t l r d.1 y

def early_bound_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Interval p A Y n a b →
    ∀ t, a ≤ t → t < b → t < a+140*p.m →
      A.D.out t < p.B n ∧ A.x t ≤ p.B n

theorem early_bound : early_bound_stmt := by
  intro ι p A Y n a b v t l r u
  have cap := (window_limit v t l r (holder v t l r.le).2).2 u
  exact ⟨(early_delta v.toStart t l u).trans_le cap,cap⟩

def initial_bridge_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Interval p A Y n a b →
    ∀ t, a+p.m ≤ t → t < b → t < a+140*p.m → A.R.out t = p.B n

theorem initial_bridge : initial_bridge_stmt := by
  intro ι p A Y n a b v t ht q u
  have w := v.write
  have z : ¬A.R.go t 0 := by
    apply force_back A.R p.m 0 a t w.rf A.R.pos ht
    intro j x y
    change A.R.src j < _
    rw [w.late,w.early,(holder v j x (by omega)).2.1]
    exact (early_bound v j x (by omega) (by omega)).1
  rw [(bridge_eval w t).2 z,(holder v t (by omega) q.le).2.1]
  rfl

def previous_loss_stmt : Prop :=
  ∀ {ι : Type} (p : Code ι) n x, 1 ≤ n → n < p.M → x ≤ p.B n →
    p.r*x+p.η*((n-1:ℕ):ℝ) < p.B n-p.η/4

theorem previous_loss : previous_loss_stmt := by
  intro ι p n x l q g
  rw [Nat.cast_sub l,Nat.cast_one]
  have h := p.close n q.le
  have v : (n:ℝ)-1+1/4 < p.B n := by
    unfold Code.B
    unfold eps at h
    linarith
  have r := mul_lt_mul_of_pos_left v (eta_pos p)
  have s := mul_le_mul_of_nonneg_left g p.positive.le
  unfold Code.η at r ⊢
  linarith only [r,s]

def reset_cycle_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Interval p A Y n a b →
    A.K.Reset (a+2*p.m)

theorem reset_cycle : reset_cycle_stmt := by
  intro ι p A Y n a b v
  have w := v.write
  have e := v.lower
  apply reset_at A.K p.m (a+p.m) _ w.k.fair (by omega)
  intro t l u
  refine ⟨w.k.slope t,?_⟩
  have m := p.scale
  have r := initial_bridge v t l (by omega) (by omega)
  have x := (early_bound v t (by omega) (by omega) (by omega)).2
  have y := open_pattern v.toStart t (by omega) (by omega)
  have f := v.room
  have g := pattern_write w (n-1) t (6400*p.m+(t-a)) (by omega) y
  have k := w.cost (n-1) t (by omega) g
  intro i hi
  rw [k]
  apply (previous_loss p n _ v.positive f x).trans_le
  rw [←r]
  exact (w.kout t i hi).1

def cycle_delay_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Interval p A Y n a b →
    ∀ t, a+2*p.m ≤ t → t < a+652*p.m →
      ¬A.K.Thru t ∧ A.x t = A.R.out t

theorem cycle_delay : cycle_delay_stmt := by
  intro ι p A Y n a b v t h k
  have w := v.write
  have y := shield A.K _ t 0 h (reset_cycle v) (fun j _ _ => w.k.slope j)
  have len : 0+(t-(a+2*p.m)) < A.K.n := by rw [w.k.length]; omega
  exact ⟨tail_block _ _ _ y len,(final_local A.K t _ len y).trans (w.klast t)⟩

structure Run {ι : Type} (p : Code ι) (A Y : Reg ι) (n a b : ℕ) : Prop
    extends Interval p A Y n a b where
  long : a+652*p.m ≤ b
  done : A.K.Thru b ∨ b = a+3200*p.m

def first_return_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a : ℕ}, Start p A Y n a →
    ∃ b, Run p A Y n a b

theorem first_return : first_return_stmt := by
  classical
  intro ι p A Y n a s
  have hit : ∃ t, a+2*p.m ≤ t ∧ (A.K.Thru t ∨ t = a+3200*p.m) :=
    ⟨a+3200*p.m,by omega,Or.inr rfl⟩
  let b := Nat.find hit
  have y : a+2*p.m ≤ b ∧ (A.K.Thru b ∨ b = a+3200*p.m) := Nat.find_spec hit
  have u : b ≤ a+3200*p.m := Nat.find_min' hit ⟨by omega,Or.inr rfl⟩
  have h : Interval p A Y n a b :=
    ⟨s,y.1,u,fun _ lo hi full => Nat.find_min hit hi ⟨lo,Or.inl full⟩⟩
  refine ⟨b,h,?_,y.2⟩
  by_contra! e
  exact (cycle_delay h b y.1 e).1 (y.2.resolve_right (by omega))

def writer_limits_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ t, a ≤ t → t < b → A.x t ≤ p.P n ∧ p.r*A.x t ≤ p.P n ∧
      Read p Y n t

theorem writer_limits : writer_limits_stmt := by
  intro ι p A Y n a b w t h u
  have y := (holder w.toInterval t h u.le).2
  have x := (window_limit w.toInterval t h u y).1
  exact ⟨x,(damp p _ (open_nonneg w.toStart t h)).trans x,y⟩

def high_pulse_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ t, a ≤ t → t < b → A.D.Above t ∧ A.Q.Above t ∧ ∀ i, (A.V i).Above t

theorem high_pulse : high_pulse_stmt := by
  intro ι p A Y n a b w t h u
  obtain ⟨_,l,r⟩ := writer_limits w t h u
  unfold Code.P at l
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [w.write.din,r.1]
    linarith only [l,(w.write.dout t i hi).2]
  · intro i hi
    rw [w.write.qin,r.1]
    linarith only [l,(w.write.qout t i hi).2]
  intro i j hj
  have e := (w.write.range i n t w.room r).1
  unfold Code.q eps at e
  linarith only [e,l,(w.write.vout i t j hj).2]

def pulse_d_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ t, a+561*p.m ≤ t → t < b → A.D.Thru t ∧ A.D.out t = p.P n

theorem pulse_d : pulse_d_stmt := by
  intro ι p A Y n a b w t h u
  have r := w.write.d
  have ok := ordered_fill _ _ a t r.ordered (by rw [r.length]; omega)
    (fun s l q => (high_pulse w s l (q.trans u)).1)
  refine ⟨ok,?_⟩
  have y := (writer_limits w t (by omega) u).2.2
  rw [thru_eq _ _ ok,w.write.din,y.1]
  rfl

def pulse_q_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ t, a+129*p.m ≤ t → t < b → A.Q.out t = p.q n

theorem pulse_q : pulse_q_stmt := by
  intro ι p A Y n a b w t h u
  have r := w.write.q
  have ok := ordered_fill _ _ a t r.ordered (by rw [r.length]; omega)
    (fun s l q => (high_pulse w s l (q.trans u)).2.1)
  have y := (writer_limits w t (by omega) u).2.2
  rw [thru_eq _ _ ok,w.write.qin,y.1]
  rfl

def pulse_v_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ i, ∃ x, Codes (p.q n) x (p.bit (n+1) i) ∧ p.q n-eps ≤ x ∧ x ≤ p.q n+eps ∧
      During (a+26*p.m) b (fun t => (A.V i).out t = x)

theorem pulse_v : pulse_v_stmt := by
  intro ι p A Y n a b w i
  obtain ⟨x,c,v⟩ := w.write.settle i n a b w.room
    (fun t l u => (writer_limits w t l u).2.2)
  have m := p.scale
  have e := w.long
  have y := (writer_limits w (a+26*p.m) (by omega) (by omega)).2.2
  have q := w.write.range i n _ w.room y
  rw [v (a+26*p.m) (by omega) (by omega)] at q
  refine ⟨x,c,q.1,q.2,?_⟩
  intro t l u
  have r := w.write.v i
  have ok := ordered_fill _ _ (a+5*p.m) t r.ordered (by rw [r.length]; omega)
    (fun s h k => (high_pulse w s (by omega) (k.trans u)).2.2 i)
  exact (thru_eq _ _ ok).trans (v t (by omega) u)

def q_bound_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ t, a ≤ t → t < b → A.Q.out t ≤ p.q n

theorem q_bound : q_bound_stmt := by
  intro ι p A Y n a b w t l u
  have e := (writer_limits w t l u).2.2
  have f : A.Q.src t = p.q n := by rw [w.write.qin,e.1]; rfl
  rw [←f]
  exact end_limit _ _ _ le_rfl (fun i hi => ((high_pulse w t l u).2.1 i hi).le)

structure Release {ι : Type} (p : Code ι) (A Y : Reg ι) (n a b s : ℕ) : Prop
    extends Run p A Y n a b where
  earliest : a+140*p.m ≤ s
  latest : s ≤ a+562*p.m
  base : During (a+2*p.m) s (fun t => A.x t = p.B n)
  peak : During s b (fun t => A.x t = p.P n)

def bridge_range_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ t, a+2*p.m ≤ t → t < a+652*p.m → A.x t = p.B n ∨ A.x t = p.P n

theorem bridge_range : bridge_range_stmt := by
  intro ι p A Y n a b v t l r
  have m := v.long
  have x := (cycle_delay v.toInterval t l r).2
  have y := (writer_limits v t (by omega) (by omega)).2.2
  by_cases g : A.R.go t 0
  · right
    have e := x.trans ((bridge_eval v.write t).1 g)
    exact e.trans (d_below v.write n t y (open_nonneg v.toStart t (by omega)) e.le).2
  left
  rw [x,(bridge_eval v.write t).2 g,y.1]
  rfl

def bridge_late_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    A.x (a+562*p.m) = p.P n

theorem bridge_late : bridge_late_stmt := by
  intro ι p A Y n a b w
  have l := w.long
  have m := p.scale
  have h : A.R.go (a+562*p.m) 0 := by
    apply force_fwd _ _ 0 (a+561*p.m) _ w.write.rf A.R.pos (by omega)
    intro j lo hi
    have f := (pulse_d w j lo (by omega)).2
    have y := (writer_limits w j (by omega) (by omega)).2.2
    change A.R.offer j 0 < A.R.src j
    rw [w.write.early,w.write.late,y.1,f]
    unfold Code.P
    linarith
  rw [(cycle_delay w.toInterval (a+562*p.m) (by omega) (by omega)).2]
  exact ((bridge_eval w.write _).1 h).trans
    (pulse_d w (a+562*p.m) (by omega) (by omega)).2

def release_time_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∃ s, Release p A Y n a b s

theorem release_time : release_time_stmt := by
  intro ι p A Y n a b v
  have hit : ∃ t, a+2*p.m ≤ t ∧ A.x t = p.P n :=
    ⟨a+562*p.m,by omega,bridge_late v⟩
  let s := Nat.find hit
  have h : a+2*p.m ≤ s ∧ A.x s = p.P n := Nat.find_spec hit
  have u : s ≤ a+562*p.m := Nat.find_min' hit ⟨by omega,bridge_late v⟩
  have l := v.long
  have m := p.scale
  refine ⟨s,v,?_,u,?_,?_⟩
  · by_contra! z
    have x := (early_bound v.toInterval s (by omega) (by omega) z).2
    rw [h.2] at x
    unfold Code.B Code.P at x
    linarith
  · intro t ht lt
    exact (bridge_range v t ht (by omega)).resolve_right (fun e =>
      Nat.find_min hit lt ⟨ht,e⟩)
  intro t ht lt
  have start := h.1
  apply le_antisymm (writer_limits v t (by omega) lt).1
  rw [←h.2]
  exact A.K.monotone _ le_rfl ht

def bridge_paid_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ cost : ℕ → ℕ, Monotone cost → payment A.D cost → cost a+140*p.m ≤ cost b

theorem bridge_paid : bridge_paid_stmt := by
  intro ι p A Y n a b w cost mon h
  have v := w.long
  have m := p.scale
  have done := (pulse_d w (a+561*p.m) le_rfl (by omega)).1
  rw [←w.write.d.length]
  exact (pay_length A.D cost a (a+561*p.m) mon h (by omega) w.clear.1
    (fun t _ _ => w.write.d.slope t) done).trans (mon (by omega))

def early_z_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b : ℕ}, Run p A Y n a b →
    ∀ t, a ≤ t → t ≤ a+32*p.m → A.Z.Thru t ∧ A.Z.out t = A.x t

theorem early_z : early_z_stmt := by
  intro ι p A Y n a b v t ht hi
  have w := v.write
  have z : A.Z.Thru t := by
    apply advance A.Z.Thru a t ht v.old.2.1
    intro j g l pz
    apply thru_step _ _ pz
    intro i h
    have r := damp p _ (open_nonneg v.toStart j g)
    have u := shield A.Q a j 0 g v.clear.2.1 (fun e _ _ => w.q.slope e)
    have f := final_local A.Q j (0+(j-a)) (by rw [w.q.length]; omega) u
    have q : A.Q.out j < A.x j := by
      rw [f]
      have k := A.Q.pos
      linarith only [r,(w.qout j (A.Q.n-1) (by omega)).2]
    rw [w.zin]
    exact (w.zout j i h).2.trans_lt q
  exact ⟨z,(thru_eq _ _ z).trans (w.zin t)⟩

def test_z_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ t, a+130*p.m ≤ t → t ≤ s → A.Z.Reset t ∧ A.Z.out t = p.q n

theorem test_z : test_z_stmt := by
  intro ι p A Y n a b s v t l r
  have w := v.write
  have e := v.latest
  have k := v.long
  have m := p.scale
  have full : A.Z.Reset t := by
    apply reset_at A.Z p.m (a+129*p.m) _ w.z.fair (by omega)
    intro j hj u
    refine ⟨w.z.slope j,?_⟩
    intro i hi
    have q := (w.zout j i hi).1
    rw [pulse_q v.toRun j hj (by omega)] at q
    rw [w.zin,v.base j (by omega) (by omega)]
    unfold Code.B
    unfold Code.q at q
    linarith only [q]
  refine ⟨full,?_⟩
  rw [final_local _ _ 0 A.Z.pos full,w.zlast]
  exact pulse_q v.toRun t (by omega) (by omega)

def training_z_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ t, a+26*p.m ≤ t → t < s → p.B n ≤ A.Z.out t ∧ A.Z.out t ≤ p.q n

theorem training_z : training_z_stmt := by
  intro ι p A Y n a b s v t l r
  have w := v.write
  have e := v.latest
  have k := v.long
  have m := p.scale
  have y : A.Z.out (a+26*p.m) = p.B n :=
    (early_z v.toRun (a+26*p.m) (by omega) (by omega)).2.trans
      (v.base (a+26*p.m) (by omega) (by omega))
  refine ⟨y.ge.trans (A.Z.monotone _ le_rfl l),?_⟩
  apply end_limit
  · rw [w.zin,v.base t (by omega) r]
    unfold Code.B Code.q
    linarith
  exact fun i hi => (w.zout t i hi).2.trans (q_bound v.toRun t (by omega) (by omega))

def after_z_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ t, s ≤ t → t < b → p.q n ≤ A.Z.out t ∧ A.Z.out t ≤ p.P n ∧
      A.Z.Above t ∧ (t < s+2*p.m → A.Z.out t = p.q n)

theorem after_z : after_z_stmt := by
  intro ι p A Y n a b s v t h r
  have w := v.write
  have e := v.earliest
  obtain ⟨hs,q⟩ := test_z v s (by omega) le_rfl
  have d := pulse_q v.toRun t (by omega) r
  have z : A.Z.src t = p.P n := (w.zin t).trans (v.peak t h r)
  have top : A.Z.Above t := by
    intro i hi
    rw [z]
    apply (w.zout t i hi).2.trans_lt
    rw [d]
    unfold Code.q Code.P
    linarith
  refine ⟨q.ge.trans (A.Z.monotone _ le_rfl h),
    end_limit A.Z t _ z.le (fun i hi => (top i hi).le.trans z.le),top,?_⟩
  intro l
  have x := shield A.Z s t 0 h hs (fun j _ _ => w.z.slope j)
  rw [final_local A.Z t (0+(t-s)) (by rw [w.z.length]; omega) x,w.zlast]
  exact d

def late_z_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ t, s+9*p.m ≤ t → t ≤ b → A.Z.Thru t

theorem late_z : late_z_stmt := by
  intro ι p A Y n a b s v t h u
  apply ordered_fill _ _ s t v.write.z.ordered (by rw [v.write.z.length]; omega)
  exact fun j l r => (after_z v j l (by omega)).2.2.1

def local_profile_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι}, Wiring p A Y →
    ∀ u t k, A.Z.out t = A.Z.out k → (A.V u).out t = (A.V u).out k →
      ∀ i < (A.C u).n, (A.C u).offer t i = (A.C u).offer k i

theorem local_profile : local_profile_stmt := by
  intro ι p A Y w u t k a b i h
  rw [w.cout _ _ i h,w.cout _ _ i h,a,b]

def initially_low_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ u t, a+26*p.m ≤ t → t < s → A.Z.out t < (A.V u).out t →
      (A.C u).src t < (A.C u).offer t 0

theorem initially_low : initially_low_stmt := by
  intro ι p A Y n a b s v u t l r h
  have w := v.write
  have m := p.scale
  have q := v.long
  have d := v.latest
  have z := (training_z v t l r).1
  obtain ⟨x,_,g,_,e⟩ := pulse_v v.toRun u
  rw [w.cin,v.base t (by omega) r,w.cout _ _ 0 (A.C u).pos]
  apply blend_start _ _ _ _ (by rw [w.c]; omega) h
  rw [e t l (by omega)]
  unfold Code.q eps at g
  unfold Code.B at z
  unfold Code.B eps
  linarith only [z,g]

def start_train_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ u, (A.C u).Armed (a+28*p.m)

theorem start_train : start_train_stmt := by
  intro ι p A Y n a b s v u
  have w := v.write
  have m := p.scale
  have l := v.earliest
  have k := v.long
  obtain ⟨x,_,g,_,e⟩ := pulse_v v.toRun u
  have z : During (a+26*p.m) (a+28*p.m) (fun t => A.Z.out t = p.B n) := by
    intro t d r
    exact (early_z v.toRun t (by omega) (by omega)).2.trans (v.base t (by omega) (by omega))
  apply train _ _ (a+26*p.m) _ (w.cf u) (by omega)
  intro t h f
  have y : A.Z.out t < (A.V u).out t := by
    rw [z t h f,e t h (by omega)]
    unfold Code.B
    unfold Code.q eps at g
    linarith
  refine ⟨digit_desc w u t y,initially_low v u t h (by omega) y,?_⟩
  have y0 := z (a+26*p.m) le_rfl (by omega)
  have y1 := e (a+26*p.m) le_rfl (by omega)
  exact local_profile w u t _ ((z t h f).trans y0.symm) ((e t h (by omega)).trans y1.symm)

def test_one_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ u, p.bit (n+1) u → (A.C u).Armed s

theorem test_one : test_one_stmt := by
  intro ι p A Y n a b s v u on
  have m := p.scale
  have e := v.earliest
  have h := v.latest
  have l := v.long
  obtain ⟨x,c,_,_,f⟩ := pulse_v v.toRun u
  apply advance (A.C u).Armed (a+28*p.m) s (by omega) (start_train v u)
  intro t ht k r
  have g : A.Z.out t < (A.V u).out t := by
    rw [f t (by omega) (by omega)]
    exact (training_z v t (by omega) k).2.trans_lt (c.1 on)
  exact armed_hold _ _ r (digit_desc v.write u t g) (initially_low v u t (by omega) k g)

def test_zero_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ u, ¬p.bit (n+1) u → (A.C u).Reset s

theorem test_zero : test_zero_stmt := by
  intro ι p A Y n a b s v u off
  have e := v.earliest
  have h := v.latest
  have l := v.long
  obtain ⟨x,c,g,_,f⟩ := pulse_v v.toRun u
  apply reset_at _ _ (a+130*p.m) _ (v.write.cf u) (by omega)
  intro t ht k
  have z := (test_z v t ht k.le).2
  have y := f t (by omega) (by omega)
  refine ⟨digit_slope v.write u t (by rw [z,y]; exact c.2 off),?_⟩
  intro i hi
  rw [v.write.cin,v.base t (by omega) k,v.write.cout u t i hi,z,y]
  apply blend_low _ _ _ _ i hi
  · unfold Code.B Code.q eps
    linarith
  unfold Code.B eps
  unfold Code.q eps at g
  linarith only [g]

def light_one_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ t, s+p.m ≤ t → t ≤ b → ∀ u, p.bit (n+1) u → (A.C u).Thru t

theorem light_one : light_one_stmt := by
  intro ι p A Y n a b s v t l h u on
  have e := v.earliest
  obtain ⟨x,c,_,g,f⟩ := pulse_v v.toRun u
  apply launch _ _ s t (v.write.cf u) l (test_one v u on)
  · intro j hj u1
    apply digit_pass v.write u j
    · rw [v.peak j hj (by omega),f j (by omega) (by omega)]
      unfold Code.P
      unfold Code.q eps at g
      linarith only [g]
    rw [v.peak j hj (by omega)]
    exact (after_z v j hj (by omega)).2.1
  intro j hj u1
  apply digit_desc v.write u j
  rw [(after_z v j hj (by omega)).2.2.2 (by omega),f j (by omega) (by omega)]
  exact c.1 on

def light_zero_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ t, s ≤ t → t ≤ b → ∀ u, ¬p.bit (n+1) u → (A.C u).Tail t (3200*p.m)

theorem light_zero : light_zero_stmt := by
  intro ι p A Y n a b s v t l h u off
  have e := v.earliest
  have m := v.upper
  obtain ⟨x,c,_,_,f⟩ := pulse_v v.toRun u
  have w : During s t (A.C u).Rising := by
    intro j hj u1
    apply digit_slope v.write u j
    rw [f j (by omega) (by omega)]
    exact (c.2 off).trans_le (after_z v j hj (by omega)).1
  intro i y k
  exact shield _ s t 0 l (test_zero v u off) w i (by omega) k

def written_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    ∀ t, a+571*p.m ≤ t → t ≤ b → Pattern p A (n+1) t (3200*p.m)

theorem written : written_stmt := by
  intro ι p A Y n a b s v t l u
  have e := v.latest
  exact ⟨late_z v t (by omega) u,fun i =>
    ⟨light_one v t (by omega) u i,light_zero v t (by omega) u i⟩⟩

def cycle_high_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    During (a+571*p.m) b A.K.Above

theorem cycle_high : cycle_high_stmt := by
  intro ι p A Y n a b s v t l u
  have h := v.latest
  have m := p.scale
  have y := (writer_limits v.toRun t (by omega) u).2.2
  have r : A.R.out t ≤ p.P n := by
    by_cases g : A.R.go t 0
    · rw [(bridge_eval v.write t).1 g,(pulse_d v.toRun t (by omega) u).2]
    rw [(bridge_eval v.write t).2 g,y.1]
    unfold Code.P
    linarith
  have res := pattern_write v.write (n+1) t (3200*p.m) (by omega) (written v t l u.le)
  have old : p.P n < (↑(n+1:ℕ):ℝ) := by
    unfold Code.P
    push_cast
    linarith only [damp p n (by positivity)]
  have val := mul_lt_mul_of_pos_left old (eta_pos p)
  intro i hi
  apply ((v.write.kout t i hi).2.trans r).trans_lt
  rw [v.write.cost (n+1) t v.room res,v.peak t (by omega) u]
  unfold Code.η at val ⊢
  linarith only [val]

def cycle_closed_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a b s : ℕ}, Release p A Y n a b s →
    A.K.Thru b ∧ ShowWord p A (n+1) b (3200*p.m) ∧ A.x b = (↑(n+1:ℕ):ℝ)

theorem cycle_closed : cycle_closed_stmt := by
  intro ι p A Y n a b s v
  have f : A.K.Thru b := by
    rcases v.done with f|e
    · exact f
    exact ordered_fill _ _ (a+571*p.m) b v.write.k.ordered
      (by rw [v.write.k.length]; omega) (cycle_high v)
  have k := v.long
  have g : ShowWord p A (n+1) b (3200*p.m) := ⟨f,written v b (by omega) le_rfl⟩
  have m := p.scale
  exact ⟨f,g,(read_display v.write (n+1) b (3200*p.m) v.room (by omega) g).1⟩

/-- The clocks in the two registers share only the count of actual changes. -/
def increment_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} {n a : ℕ}, Start p A Y n a →
    ∀ cost : ℕ → ℕ, Monotone cost → payment A.D cost →
    ∃ b : ℕ, a+140*p.m ≤ b ∧ b ≤ a+3200*p.m ∧ cost a+140*p.m ≤ cost b ∧
      A.x b = (↑(n+1:ℕ):ℝ) ∧ Y.x b = n ∧
      (n+1 < p.M → Start p Y A (n+1) b)

theorem increment : increment_stmt := by
  intro ι p A Y n a s cost mon pay
  obtain ⟨b,v⟩ := first_return s
  obtain ⟨t,r⟩ := release_time v
  obtain ⟨_,word,x⟩ := cycle_closed r
  obtain ⟨other,reset⟩ := holder_ready v.toInterval
  have h := v.long
  refine ⟨b,by omega,v.upper,bridge_paid v cost mon pay,x,
    (holder v.toInterval b (by omega) le_rfl).2.1,?_⟩
  intro e
  exact ⟨by omega,e,s.keep,s.write,other,reset,word⟩

def many_updates_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} (cost : ℕ → ℕ), Monotone cost →
    ∀ j : ℕ, ∀ {A Y : Reg ι} {n a : ℕ}, Start p A Y n a → payment A.D cost →
    payment Y.D cost → n+j ≤ p.M →
    cost a+j*(140*p.m) ≤ cost (a+j*(3200*p.m))

theorem many_updates : many_updates_stmt := by
  intro ι p cost mon j
  induction j with
  | zero =>
    intro A Y n a s x y h
    simp
  | succ j ih =>
    intro A Y n a s x y h
    obtain ⟨b,_,u,k,_,_,next⟩ := increment s cost mon x
    rw [Nat.succ_mul j (140*p.m),Nat.succ_mul j (3200*p.m)]
    have end1 : b+j*(3200*p.m) ≤ a+(j*(3200*p.m)+3200*p.m) := by omega
    apply le_trans _ (mon end1)
    by_cases z : j = 0
    · simpa [z] using k
    have e := ih (next (by omega)) y x (by omega)
    omega

/-- Pathwise count on a scheduled evaluation of the two registers.
The prerequisites refer to selected local rows, clock coverage,
the binary readout and the settling of the comparison trees. -/
def counter_stmt : Prop :=
  ∀ {ι : Type} {p : Code ι} {A Y : Reg ι} (d : ℕ), p.M = 2^d-1 →
    Start p A Y 1 0 → ∀ cost : ℕ → ℕ, Monotone cost →
    payment A.D cost → payment Y.D cost →
    (2^d-2)*(140*p.m) ≤ cost (3200*p.m*2^d)

theorem counter : counter_stmt := by
  intro ι p A Y d md s cost mon pa py
  have room := s.room
  have e := many_updates cost mon (2^d-2) s pa py (by omega)
  have cap : 0+(2^d-2)*(3200*p.m) ≤ 3200*p.m*2^d := by
    rw [zero_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact (Nat.le_add_left _ _).trans (e.trans (mon cap))

/-! ### Binary inputs and explicit rewards -/

def digit (n : ℕ) : ℕ → Bool
  | 0 => decide (n%2=1)
  | j+1 => digit (n/2) j
termination_by j => j

def Carry (n i : ℕ) : Prop := ∀ j < i, digit n j = true

def carry_step_stmt : Prop :=
  ∀ n i, Carry n (i+1) ↔ n%2=1 ∧ Carry (n/2) i

theorem carry_step : carry_step_stmt := by
  intro n i
  constructor
  · intro h
    exact ⟨by simpa [digit] using h 0 (by omega),
      fun j hj => by simpa [digit] using h (j+1) (by omega)⟩
  rintro ⟨h,g⟩ (_|j) hj
  · simp [digit,h]
  simpa [digit] using g j (by omega)

def next_digit_stmt : Prop :=
  ∀ n i, (Carry n i → digit (n+1) i = !digit n i) ∧
         (¬Carry n i → digit (n+1) i = digit n i)

theorem next_digit : next_digit_stmt := by
  intro n i
  induction i generalizing n with
  | zero =>
    refine ⟨fun _ => ?_,fun g => (g (fun j f => by omega)).elim⟩
    by_cases h : n%2=1
    · simp [digit,h,show (n+1)%2≠1 by omega]
    simp [digit,h,show (n+1)%2=1 by omega]
  | succ i ih =>
    rw [carry_step n i]
    simp only [digit]
    by_cases h : n%2=1
    · rw [show (n+1)/2=n/2+1 by omega]
      exact ⟨fun g => (ih _).1 g.2,fun g => (ih _).2 (fun f => g ⟨h,f⟩)⟩
    rw [show (n+1)/2=n/2 by omega]
    exact ⟨fun g => (h g.1).elim,fun _ => rfl⟩

def binary_sum_stmt : Prop :=
  ∀ n d : ℕ, n < 2^d → (∑ i ∈ range d, 2^i*(if digit n i then 1 else 0 : ℝ)) = n

theorem binary_sum : binary_sum_stmt := by
  intro n d h
  induction d generalizing n with
  | zero =>
    simp at h
    simp [h]
  | succ d ih =>
    have hd : n/2 < 2^d := by
      rw [pow_succ] at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
    rw [sum_range_succ']
    have step : (∑ i ∈ range d, (2:ℝ)^(i+1)*(if digit n (i+1) then 1 else 0)) =
        2*(↑(n/2:ℕ):ℝ) := by
      rw [←ih _ hd,Finset.mul_sum]
      exact sum_congr rfl (fun i _ => by rw [digit,pow_succ]; ring)
    rw [step]
    by_cases p : n%2=1
    · simp [digit,p]
      exact_mod_cast (show 2*(n/2)+1=n by omega)
    simp [digit,p]
    exact_mod_cast (show 2*(n/2)=n by omega)

def total_wt_stmt : Prop :=
  ∀ d : ℕ, (∑ i ∈ range d, (2:ℝ)^i) = (2:ℝ)^d-1

theorem total_wt : total_wt_stmt := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

abbrev Lit (d : ℕ) := Fin d × Bool

def topWord (d : ℕ) := 2^d-1
def delay (d : ℕ) := 64*(d+64)

def width_stmt : Prop := ∀ {d : ℕ}, 3 ≤ d → 2 ≤ topWord d

theorem width : width_stmt := by
  intro d h
  have e : 2^3 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) h
  unfold topWord
  omega

def bits {d : ℕ} (hd : 3 ≤ d) : Code (Lit d) where
  m := delay d
  scale := by unfold delay; omega
  M := topWord d
  bit n u := digit n u.1 = u.2
  r := topWord d / ((topWord d:ℝ)+eps)
  positive := by
    have h : (0:ℝ) < topWord d := by exact_mod_cast (show 0 < topWord d by have := width hd; omega)
    unfold eps
    positivity
  loss := by
    unfold eps
    exact (div_lt_one (by positivity)).mpr (by linarith)
  close := by
    intro n h
    have e : (n:ℝ) ≤ topWord d := by exact_mod_cast h
    unfold eps
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [e]

def rootInput {d : ℕ} (p : Code (Lit d)) (v : Lit d → ℝ) :=
  p.r / p.M * ∑ i : Fin d, (2:ℝ)^i.val * v (i,true)

def wt_top_stmt : Prop :=
  ∀ d : ℕ, (∑ i : Fin d, (2:ℝ)^i.val) = topWord d

theorem wt_top : wt_top_stmt := by
  intro d
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i),total_wt d]
  unfold topWord
  rw [Nat.cast_sub (show 0 < (2:ℕ)^d by positivity)]
  push_cast
  rfl

def root_eval_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) (A : Reg (Lit d)) n t, n ≤ topWord d →
    Relative (bits hd) A n t →
    rootInput (bits hd) (fun u => (A.C u).out t) =
      (bits hd).r*A.x t + (bits hd).η*n

theorem root_eval : root_eval_stmt := by
  intro d hd A n t h q
  have cap : n < 2^d := by
    unfold topWord at h
    have : 0 < (2:ℕ)^d := by positivity
    omega
  have split : ∀ i : Fin d, (2:ℝ)^i.val * (A.C (i,true)).out t =
      2^i.val * A.x t + (2^i.val*(if digit n i then 1 else 0))*eps := by
    intro i
    by_cases b : digit n i = true
    · rw [(q (i,true)).1 b,if_pos b]
      ring
    rw [(q (i,true)).2 b,if_neg b]
    ring
  unfold rootInput
  rw [Finset.sum_congr rfl (fun i _ => split i),sum_add_distrib,←sum_mul,←sum_mul,
    wt_top d,Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i*(if digit n i then 1 else 0)),
    binary_sum n d cap]
  have hM : (0:ℝ) < topWord d := by exact_mod_cast (show 0 < topWord d by have := width hd; omega)
  simp only [bits, Code.η]
  have g : 0 < eps := by norm_num [eps]
  field_simp
  ring

/-- A comb of d comparisons. Unused positions duplicate the carry leaf. -/
def clause {d : ℕ} (u : Lit d) (k : ℕ) : Finset (Lit d) :=
  if h : k < u.1.val then {u,(⟨k,h.trans u.1.isLt⟩,false)}
  else insert (u.1,!u.2) ((Iio u.1).image fun j => (j,true))

def clause_size_stmt : Prop :=
  ∀ {d : ℕ} (_hd : 3 ≤ d) (u : Lit d) k, 0 < #(clause u k) ∧ #(clause u k) ≤ d

theorem clause_size : clause_size_stmt := by
  intro d hd u k
  unfold clause
  split
  · refine ⟨card_pos.mpr (insert_nonempty ..),?_⟩
    apply (card_insert_le ..).trans
    rw [card_singleton]
    omega
  refine ⟨card_pos.mpr (insert_nonempty ..),?_⟩
  apply (card_insert_le ..).trans
  have f := card_image_le (s := Iio u.1) (f := fun j => (j,true))
  rw [Fin.card_Iio] at f
  omega

def clause_iff_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) (u : Lit d) (n : ℕ),
    (bits hd).bit (n+1) u ↔ ∃ k ≤ d, ∀ v ∈ clause u k, (bits hd).bit n v

theorem clause_iff : clause_iff_stmt := by
  intro d hd u n
  change digit (n+1) u.1 = u.2 ↔ ∃ k ≤ d, ∀ v ∈ clause u k, digit n v.1 = v.2
  constructor
  · intro g
    by_cases c : Carry n u.1
    · rw [(next_digit n _).1 c] at g
      refine ⟨d,le_rfl,?_⟩
      rw [clause,dif_neg (Nat.not_lt.mpr u.1.isLt.le)]
      intro v hv
      rcases mem_insert.mp hv with rfl|z
      · simp [←g]
      obtain ⟨j,e,rfl⟩ := mem_image.mp z
      exact c j (show j < u.1 from mem_Iio.mp e)
    rw [(next_digit n _).2 c] at g
    unfold Carry at c
    push Not at c
    obtain ⟨j,h,e⟩ := c
    refine ⟨j,(h.trans u.1.isLt).le,?_⟩
    rw [clause,dif_pos h]
    intro v hv
    rcases mem_insert.mp hv with rfl|z
    · exact g
    rw [mem_singleton.mp z]
    exact Bool.eq_false_iff.mpr e
  rintro ⟨k,_,e⟩
  rw [clause] at e
  split at e
  · rename_i h
    have f : digit n k = false := e _ (mem_insert_of_mem (mem_singleton_self _))
    have g : ¬Carry n u.1 := fun c => by have := c k h; rw [f] at this; contradiction
    rw [(next_digit n _).2 g]
    exact e u (mem_insert_self ..)
  have c : Carry n u.1 := fun j h =>
    e (⟨j,h.trans u.1.isLt⟩,true)
      (mem_insert_of_mem (mem_image.mpr ⟨_,mem_Iio.mpr h,rfl⟩))
  have g : digit n u.1 = (!u.2) := e _ (mem_insert_self ..)
  rw [(next_digit n _).1 c,g,Bool.not_not]

def tile {d : ℕ} (p : Code (Lit d)) (v : Lit d → ℝ) (u : Lit d) (k : ℕ) :=
  p.r / #(clause u k) * ∑ j ∈ clause u k, v j -
    (1/8 + p.r*eps*(1-1/(2*d)))

def tile_range_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) (v : Lit d → ℝ) (y : ℝ) (u : Lit d) (k : ℕ),
    ((∀ i, v i ≤ y+eps) → tile (bits hd) v u k ≤ (bits hd).r*y-1/8+eps) ∧
    ((∀ i, y ≤ v i) → (bits hd).r*y-1/8-eps ≤ tile (bits hd) v u k)

theorem tile_range : tile_range_stmt := by
  intro d hd v y u k
  let p := bits hd
  have h := p.positive
  have t : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have f : 0 ≤ p.r*eps*(1-1/(2*d)) := by
    apply mul_nonneg (mul_nonneg h.le (by norm_num [eps]))
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have g : p.r*eps*(1-1/(2*d)) ≤ eps := by
    apply (mul_le_of_le_one_right (show 0 ≤ p.r*eps by unfold eps; positivity)
      (sub_le_self _ (by positivity))).trans
    exact mul_le_of_le_one_left (by norm_num [eps]) p.loss.le
  have a : 0 < (#(clause u k):ℝ) := by exact_mod_cast (clause_size hd u k).1
  change ((∀ i, v i ≤ y+eps) → tile p v u k ≤ p.r*y-1/8+eps) ∧
    ((∀ i,y ≤ v i) → p.r*y-1/8-eps ≤ tile p v u k)
  have mul : ∀ z : ℝ, p.r / #(clause u k) * (∑ _ ∈ clause u k, z) = p.r*z := by
    intro z
    rw [sum_const,nsmul_eq_mul]
    field_simp
  unfold tile
  constructor
  · intro hi
    have b := mul_le_mul_of_nonneg_left
      (sum_le_sum (s := clause u k) (fun i _ => hi i))
      (show 0 ≤ p.r / #(clause u k) by positivity)
    rw [mul] at b
    linarith only [b,f,mul_le_of_le_one_left (show 0 ≤ eps by norm_num [eps]) p.loss.le]
  intro lo
  have b := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := clause u k) (fun i _ => lo i))
    (show 0 ≤ p.r / #(clause u k) by positivity)
  rw [mul] at b
  linarith only [b,g]

open Classical in
def codedInput {d : ℕ} (p : Code (Lit d)) (n : ℕ) (v : Lit d) : ℝ :=
  if p.bit n v then n+eps else n

def read_input_stmt : Prop :=
  ∀ {d : ℕ} {p : Code (Lit d)} {A : Reg (Lit d)} {n t}, Read p A n t →
    (fun u => (A.C u).out t) = codedInput p n

theorem read_input : read_input_stmt := by
  intro d p A n t h
  funext u
  unfold codedInput
  split
  · rename_i k
    rw [(h.2 u).1 k,h.1]
  rename_i k
  rw [(h.2 u).2 k,h.1]

def tile_test_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) n u k, Codes ((bits hd).q n)
    (tile (bits hd) (codedInput (bits hd) n) u k)
    (∀ v ∈ clause u k, (bits hd).bit n v)

theorem tile_test : tile_test_stmt := by
  intro d hd n u k
  let p := bits hd
  let s := clause u k
  have h : 0 < (#s:ℝ) := by exact_mod_cast (clause_size hd u k).1
  have g : (#s:ℝ) ≤ d := by exact_mod_cast (clause_size hd u k).2
  have t : 0 < (d:ℝ) := h.trans_le g
  have hp := p.positive
  have ep : 0 < eps := by norm_num [eps]
  have a : 0 < p.r*eps*(1/(2*d)) := by positivity
  have b : p.r*eps*(1/(2*d)) < p.r / #s * eps := by
    rw [mul_one_div,div_mul_eq_mul_div]
    exact div_lt_div_of_pos_left (by positivity) h (by linarith)
  have e : p.r / #s * (∑ _ ∈ s, ((n:ℝ)+eps)) = p.r*((n:ℝ)+eps) := by
    rw [sum_const,nsmul_eq_mul]
    field_simp
  change Codes (p.q n) (tile p (codedInput p n) u k) (∀ v ∈ s, p.bit n v)
  unfold Code.q tile
  change Codes _ (p.r / #s * (∑ j ∈ s, codedInput p n j) - _) _
  constructor
  · intro j
    have eq : ∀ v ∈ s, codedInput p n v = n+eps :=
      fun v hv => if_pos (j v hv)
    rw [sum_congr rfl eq,e]
    linarith only [a]
  intro j
  push Not at j
  obtain ⟨v,hs,off⟩ := j
  have bad : codedInput p n v = n := if_neg off
  have upper : (∑ i ∈ s, codedInput p n i) + eps ≤ ∑ _ ∈ s, ((n:ℝ)+eps) := by
    rw [←sum_erase_add _ _ hs,bad,add_assoc,←sum_erase_add s (fun _ => (n:ℝ)+eps) hs]
    apply add_le_add_right
    apply sum_le_sum
    intro i _
    unfold codedInput
    split
    · exact le_rfl
    exact le_add_of_nonneg_right ep.le
  have f := mul_le_mul_of_nonneg_left upper (show 0 ≤ p.r / #s by positivity)
  rw [e,mul_add] at f
  linarith only [b,f]

def maximum_test_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (u : Lit d),
    ∃ k ≤ d, (∀ j ≤ d,
      tile (bits hd) (codedInput (bits hd) n) u j ≤
      tile (bits hd) (codedInput (bits hd) n) u k) ∧
      Codes ((bits hd).q n) (tile (bits hd) (codedInput (bits hd) n) u k)
        ((bits hd).bit (n+1) u)

theorem maximum_test : maximum_test_stmt := by
  intro d hd n u
  obtain ⟨k,h,e⟩ := exists_max_image (range (d+1))
    (tile (bits hd) (codedInput (bits hd) n) u) (nonempty_range_iff.mpr (by omega))
  have f : k ≤ d := Nat.le_of_lt_succ (mem_range.mp h)
  refine ⟨k,f,fun j a => e j (mem_range.mpr (by omega)),?_,?_⟩
  · intro yes
    obtain ⟨j,a,c⟩ := (clause_iff hd u n).mp yes
    exact ((tile_test hd n u j).1 c).trans_le (e j (mem_range.mpr (by omega)))
  intro no
  exact (tile_test hd n u k).2 (fun g => no ((clause_iff hd u n).mpr ⟨k,f,g⟩))

def marked_prev_stmt : Prop :=
  ∀ (w : Line) t i, i < w.n → w.hit t i → w.val t i ≤ w.val (t+1) (i+1)

theorem marked_prev : marked_prev_stmt := by
  intro w t i h e
  rcases le_or_gt (w.val t i) (w.offer t i) with a|b
  · exact a.trans (w.improve t i h e)
  rw [w.forward (t+1) i h (w.better t i h e b)]
  exact w.monotone i h.le (by omega : t ≤ t+1)

def comb_eval_stmt : Prop :=
  ∀ (w : Line) m a b (f : ℕ → ℝ) (k : ℕ), k ≤ w.n →
    (∀ j ≤ w.n, f j ≤ f k) → w.Ordered m →
    During a b (fun t => w.src t = f w.n ∧ ∀ i < w.n, w.offer t i = f i) →
    During (a+(m+4*w.n)) b (fun t => w.out t = f k)

theorem comb_eval : comb_eval_stmt := by
  intro w m a b f k hk high ordered vals t lo ht
  obtain ⟨σ,h,z⟩ := ordered a
  have e := vals t (by omega) ht
  apply le_antisymm
  · rcases end_cases w t with r|⟨i,u,r⟩
    · rw [r,e.1]
      exact high _ le_rfl
    rw [r,e.2 i u]
    exact high _ u.le
  have aux : ∀ i < w.n, (k ≤ i ∨ k = w.n) → ∀ s, σ i < s → f k ≤ w.val s (i+1) := by
    intro i hi
    induction i with
    | zero =>
      intro q s v
      obtain ⟨g,l,o⟩ := z 0 hi
      apply le_trans _ (w.monotone 1 hi (show σ 0+1 ≤ s from v))
      rcases q with y|y
      · rw [show k=0 by omega,←(vals _ g (by omega)).2 0 hi]
        exact w.improve _ _ hi o
      rw [y,←(vals _ g (by omega)).1]
      exact marked_prev w _ _ hi o
    | succ i ih =>
      intro q s v
      obtain ⟨g,l,o⟩ := z (i+1) hi
      apply le_trans _ (w.monotone _ hi (show σ (i+1)+1 ≤ s from v))
      by_cases y : k = i+1
      · rw [y,←(vals _ g (by omega)).2 _ hi]
        exact w.improve _ _ hi o
      exact le_trans (ih (by omega) (by omega) _ (h (Nat.lt_succ_self i)))
        (marked_prev w _ _ hi o)
  have pos := w.pos
  have j : w.n-1 < w.n := by omega
  have r := aux _ j (by omega) t ((z _ j).2.1.trans_le lo)
  rw [Nat.sub_add_cancel pos] at r
  exact r

structure Comb {d : ℕ} (hd : 3 ≤ d) (Y : Reg (Lit d)) (u : Lit d) (w : Line) :
    Prop where
  length : w.n = d
  ordered : w.Ordered (delay d)
  first : ∀ t, w.src t = tile (bits hd) (fun j => (Y.C j).out t) u d
  option : ∀ t i, i < w.n → w.offer t i = tile (bits hd) (fun j => (Y.C j).out t) u i

def tree_cases_stmt : Prop :=
  ∀ {d : ℕ} {hd : 3 ≤ d} {Y : Reg (Lit d)} {u : Lit d} {w : Line},
    Comb hd Y u w → ∀ t, ∃ k, w.out t = tile (bits hd) (fun j => (Y.C j).out t) u k

theorem tree_cases : tree_cases_stmt := by
  intro d hd Y u w g t
  rcases end_cases w t with e|⟨i,h,e⟩
  · exact ⟨d,e.trans (g.first t)⟩
  exact ⟨i,e.trans (g.option t i h)⟩

def tree_ready_stmt : Prop :=
  ∀ {d : ℕ} {hd : 3 ≤ d} {Y : Reg (Lit d)} {u : Lit d} {w : Line},
    Comb hd Y u w → ∀ n a b, During a b (Read (bits hd) Y n) →
    ∃ x, Codes ((bits hd).q n) x ((bits hd).bit (n+1) u) ∧
      During (a+5*delay d) b (fun t => w.out t = x)

theorem tree_ready : tree_ready_stmt := by
  intro d hd Y u w h n a b f
  obtain ⟨k,e,q,r⟩ := maximum_test hd n u
  refine ⟨_,r,?_⟩
  have c := comb_eval w (delay d) a b (tile (bits hd) (codedInput (bits hd) n) u)
    k (e.trans_eq h.length.symm) (fun j z => q j (z.trans_eq h.length)) h.ordered
  have g : During (a+(delay d+4*w.n)) b
      (fun t => w.out t = tile (bits hd) (codedInput (bits hd) n) u k) := by
    apply c
    intro t g1 g2
    have y := read_input (f t g1 g2)
    constructor
    · rw [h.first,y,h.length]
    exact fun i z => by rw [h.option t i z,y]
  intro t ht v
  exact g t (by rw [h.length]; unfold delay at ht ⊢; omega) v

/-! ### Affine decisions and discounted policy evaluation

W is a positive vector. Dividing all state values by W changes a row
weight p(i,j) to p(i,j) W(j)/W(i). The missing mass after discounting
can be assigned to one absorbing state. -/

structure Scale (S : Type) where
  W : S → ℝ
  pos : ∀ i, 0 < W i
  γ : ℝ
  low : 0 < γ
  high : γ < 1

def Fits {S : Type} [Fintype S] (g : Scale S) (i : S) (f : (S → ℝ) → ℝ) : Prop :=
  ∃ w : S → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j * g.W j) ≤ g.γ*g.W i ∧
    ∀ x, f x = f 0 + ∑ j, w j * x j

structure Compatible {S : Type} (g : Scale S) (H : S → ℕ) (r : ℝ) : Prop where
  short : ∀ i j, H j < H i → g.W j ≤ g.γ*g.W i
  loss : ∀ i j, r*g.W j ≤ g.γ*g.W i

def fit_sum_stmt : Prop :=
  ∀ {S α : Type} [Fintype S] (g : Scale S) (i : S)
    (s : Finset α) (t : α → S) (p : α → ℝ) (f : (S → ℝ) → ℝ),
    (∀ j ∈ s, 0 ≤ p j) → (∑ j ∈ s, p j * g.W (t j)) ≤ g.γ*g.W i →
    (∀ x, f x = f 0 + ∑ j ∈ s, p j * x (t j)) → Fits g i f

theorem fit_sum : fit_sum_stmt := by
  classical
  intro S α inst g i s t p f pos bd val
  let w := fun k => ∑ j ∈ s, if t j = k then p j else (0:ℝ)
  have flat : ∀ x : S → ℝ, (∑ k, w k * x k) = ∑ j ∈ s, p j*x (t j) := by
    intro x
    unfold w
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [ite_mul]
  refine ⟨w,?_,by rwa [flat],fun x => (val x).trans (by rw [flat])⟩
  intro k
  apply sum_nonneg
  intro j h
  split
  · exact pos j h
  exact le_rfl

def fit_point_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (g : Scale S) (i t : S) (p : ℝ) (f : (S → ℝ) → ℝ),
    0 ≤ p → p*g.W t ≤ g.γ*g.W i → (∀ x, f x = f 0 + p*x t) → Fits g i f

theorem fit_point : fit_point_stmt := by
  intro S inst g i t p f pos bd val
  apply fit_sum g i {()} (fun _ => t) (fun _ => p) f
  · exact fun _ _ => pos
  · simpa using bd
  intro x
  simpa using val x

def fit_mono_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {g : Scale S} {i : S} {f : (S → ℝ) → ℝ},
    Fits g i f → Monotone f

theorem fit_mono : fit_mono_stmt := by
  rintro S inst g i f ⟨w,h,_,v⟩ x y e
  rw [v x,v y]
  exact add_le_add_left (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (e j) (h j)) _

def choose_scale_stmt : Prop :=
  ∀ {S : Type} (H : S → ℕ) (J : ℕ) (r : ℝ), 0 < r → r < 1 → (∀ i, H i ≤ J) →
    ∃ g : Scale S, Compatible g H r ∧ g.γ = 1-(1-r)/(4*(J+1:ℝ))

theorem choose_scale : choose_scale_stmt := by
  intro S H J r pos loss cap
  let δ := (1-r)/(4*(J+1:ℝ))
  have e : 0 < δ := div_pos (by linarith) (by positivity)
  have k : δ*(4*(J+1:ℝ)) = 1-r := div_mul_cancel₀ _ (by positivity)
  have a : 0 ≤ δ*J := by positivity
  have b : 0 < 1-δ := by linarith
  let g : Scale S := ⟨fun i => 1+2*δ*H i,fun _ => by positivity,1-δ,b,by linarith⟩
  have small : ∀ i, 2*δ*H i ≤ (1-r)/2 := by
    intro i
    have f : (H i:ℝ) ≤ J := by exact_mod_cast cap i
    linarith only [k,e,mul_le_mul_of_nonneg_left f e.le]
  refine ⟨g,⟨?_,?_⟩,rfl⟩
  · intro i j lt
    change 1+2*δ*H j ≤ (1-δ)*(1+2*δ*H i)
    have f : (H j:ℝ)+1 ≤ H i := by exact_mod_cast lt
    have bd : 1+2*δ*H i ≤ 2 := by linarith only [small i,pos]
    linarith only [mul_le_mul_of_nonneg_left f e.le,mul_le_mul_of_nonneg_left bd e.le]
  intro i j
  change r*(1+2*δ*H j) ≤ (1-δ)*(1+2*δ*H i)
  have m : 0 ≤ 2*δ*H j := by positivity
  have n : 0 ≤ (1-δ)*(2*δ*H i) := by positivity
  linarith only [k,n,a,small j,mul_le_of_le_one_left m loss.le,e]

def fit_short_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {g : Scale S} {H r}, Compatible g H r →
    ∀ (i t : S) (f : (S → ℝ) → ℝ), H t < H i →
      (∀ x, f x = f 0 + x t) → Fits g i f

theorem fit_short : fit_short_stmt := by
  intro S inst g H r e i t f h q
  exact fit_point g i t 1 f (by norm_num) (by simpa using e.short i t h)
    (fun x => by simpa using q x)

def fit_loss_stmt : Prop :=
  ∀ {S α : Type} [Fintype S] {g : Scale S} {H r}, Compatible g H r →
    ∀ (i : S) (s : Finset α) (t : α → S) (p : α → ℝ) (f : (S → ℝ) → ℝ), 0 < r →
    (∀ j ∈ s, 0 ≤ p j) → (∑ j ∈ s, p j) = r →
    (∀ x, f x = f 0 + ∑ j ∈ s, p j * x (t j)) → Fits g i f

theorem fit_loss : fit_loss_stmt := by
  intro S α inst g H r e i s t p f pos a b h
  refine fit_sum g i s t p f a ?_ h
  apply le_of_mul_le_mul_left _ pos
  rw [Finset.mul_sum]
  have bd : ∀ j ∈ s, r*(p j*g.W (t j)) ≤ p j*(g.γ*g.W i) := by
    intro j hj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (e.loss i _) (a j hj)
  have c := sum_le_sum bd
  rwa [←sum_mul,b] at c

structure Network (S : Type) [Fintype S] where
  g : Scale S
  row : S → Bool → (S → ℝ) → ℝ
  legal : ∀ i a, Fits g i (row i a)

/-- Weighted maximum principle. An offset cancels between the two arguments. -/
def comparison_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (D : Network S) (π : S → Bool) (x y : S → ℝ),
    (∀ i, x i - y i ≤ D.row i (π i) x - D.row i (π i) y) → x ≤ y

theorem comparison : comparison_stmt := by
  intro S inst D π x y h k
  by_contra! bad
  let u := fun i => (x i-y i) / D.g.W i
  obtain ⟨i,_,maxi⟩ := exists_max_image univ u ⟨k,mem_univ _⟩
  have p : 0 < u i :=
    (div_pos (sub_pos.mpr bad) (D.g.pos k)).trans_le (maxi k (mem_univ _))
  have sat : x i - y i = u i*D.g.W i := (div_mul_cancel₀ _ (D.g.pos i).ne').symm
  obtain ⟨w,n,l,e⟩ := D.legal i (π i)
  have le := h i
  rw [e x,e y,add_sub_add_left_eq_sub,←sum_sub_distrib] at le
  have small : ∀ j ∈ (univ : Finset S), w j*x j-w j*y j ≤ u i*(w j*D.g.W j) := by
    intro j hj
    rw [←mul_sub,mul_left_comm (u i)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (D.g.pos j)).mp (maxi j hj)) (n j)
  have a := le.trans (sum_le_sum small)
  rw [←Finset.mul_sum,sat] at a
  exact (not_lt_of_ge a) (mul_lt_mul_of_pos_left
    (l.trans_lt (mul_lt_of_lt_one_left (D.g.pos i) D.g.high)) p)

def Evaluates {S : Type} [Fintype S] (D : Network S) (π : S → Bool) (x : S → ℝ) :=
  ∀ i, x i = D.row i (π i) x

def evaluation_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (D : Network S) (π : S → Bool), ∃! x, Evaluates D π x

theorem evaluation : evaluation_stmt := by
  intro S inst D π
  choose w _n _l e using fun i => D.legal i (π i)
  let L : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x i => x i - ∑ j, w i j*x j
      map_add' := fun x y => by
        funext i
        simp only [Pi.add_apply,mul_add,sum_add_distrib]
        ring
      map_smul' := fun a x => by
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,Finset.mul_sum]
        congr 1
        exact sum_congr rfl (fun j _ => by ring) }
  have unique : ∀ x y, L x = L y → x ≤ y := by
    intro x y he
    apply comparison D π
    intro i
    have a : x i - ∑ j, w i j*x j = y i - ∑ j, w i j*y j := congrFun he i
    rw [e i x,e i y]
    linarith only [a]
  have inj : Function.Injective L := fun x y h => le_antisymm (unique x y h) (unique y x h.symm)
  have onto := LinearMap.surjective_of_injective inj
  obtain ⟨x,k⟩ := onto (fun i => D.row i (π i) 0)
  refine ⟨x,?_,?_⟩
  · intro i
    rw [e i x,←congrFun k i]
    change x i = x i - (∑ j, w i j*x j) + ∑ j, w i j*x j
    ring
  intro y ey
  apply inj
  rw [k]
  funext i
  change y i - ∑ j, w i j*y j = D.row i (π i) 0
  linarith only [ey i,e i y]

def Network.value {S : Type} [Fintype S] (D : Network S) (π : S → Bool) :=
  Classical.choose (evaluation D π).exists

def bellman_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (D : Network S) (π : S → Bool), Evaluates D π (D.value π)

theorem bellman : bellman_stmt := by
  intro S inst D π
  exact Classical.choose_spec (evaluation D π).exists

/-- True means forward. Only strict improvements are taken. -/
def pivot (a hit : Bool) (v : Bool → ℝ) :=
  if hit = true ∧ v a < v (!a) then !a else a

def pivot_spec_stmt : Prop :=
  ∀ (a h : Bool) (v : Bool → ℝ),
    v a ≤ v (pivot a h v) ∧ (h ≠ true → pivot a h v = a) ∧
    (h = true → ∀ b, v b ≤ v (pivot a h v))

theorem pivot_spec : pivot_spec_stmt := by
  intro a h v
  unfold pivot
  split
  · rename_i e
    refine ⟨e.2.le,fun f => (f e.1).elim,?_⟩
    intro _ b
    by_cases z : b = a
    · rw [z]
      exact e.2.le
    rw [show b = (!a) by cases a <;> cases b <;> simp_all]
  rename_i e
  refine ⟨le_rfl,fun _ => rfl,?_⟩
  intro g b
  by_cases z : b = a
  · rw [z]
  rw [show b = (!a) by cases a <;> cases b <;> simp_all]
  exact not_lt.mp (fun f => e ⟨g,f⟩)

def step {S : Type} [Fintype S] (D : Network S) (π mask : S → Bool) : S → Bool :=
  fun i => pivot (π i) (mask i) (fun a => D.row i a (D.value π))

def gain_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (D : Network S) (π mask : S → Bool),
    D.value π ≤ D.value (step D π mask)

theorem gain : gain_stmt := by
  intro S inst D π mask
  apply comparison D (step D π mask)
  intro i
  have s : D.row i (π i) (D.value π) ≤ D.row i (step D π mask i) (D.value π) :=
    (pivot_spec (π i) (mask i) (fun a => D.row i a (D.value π))).1
  linarith only [s,bellman D π i,bellman D (step D π mask) i]

def play {S : Type} [Fintype S] (D : Network S) (start : S → Bool)
    (marks : ℕ → S → Bool) : ℕ → S → Bool
  | 0 => start
  | t+1 => step D (play D start marks t) (marks t)

open Classical in
def changes {S : Type} (π : ℕ → S → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => changes π t + if π t = π (t+1) then 0 else 1

def changes_mono_stmt : Prop :=
  ∀ {S : Type} (π : ℕ → S → Bool), Monotone (changes π)

theorem changes_mono : changes_mono_stmt := by
  intro S π
  apply monotone_nat_of_le_succ
  intro n
  simp only [changes]
  exact Nat.le_add_right ..

structure TraceData (S : Type) [Fintype S] where
  D : Network S
  start : S → Bool
  marks : ℕ → S → Bool

def TraceData.pol {S : Type} [Fintype S] (R : TraceData S) := play R.D R.start R.marks
def TraceData.atTime {S : Type} [Fintype S] (R : TraceData S) (t : ℕ) := R.D.value (R.pol t)
def TraceData.test {S : Type} [Fintype S] (R : TraceData S) (t : ℕ) (i : S) (b : Bool) :=
  R.D.row i b (R.atTime t)

def run_rule_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (R : TraceData S) t i,
    R.pol (t+1) i = pivot (R.pol t i) (R.marks t i) (R.test t i)

theorem run_rule : run_rule_stmt := by
  intro S inst R t i
  rfl

def run_mono_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (R : TraceData S), Monotone R.atTime

theorem run_mono : run_mono_stmt := by
  intro S inst R
  exact monotone_nat_of_le_succ (fun n => gain R.D (R.pol n) (R.marks n))

def marked_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (R : TraceData S) t i, R.marks t i = true →
    ∀ b, R.test t i b ≤ R.test t i (R.pol (t+1) i) ∧ R.test t i b ≤ R.atTime (t+1) i

theorem marked : marked_stmt := by
  intro S inst R t i e b
  have h : R.test t i b ≤ R.test t i (R.pol (t+1) i) := by
    rw [run_rule R t i]
    exact (pivot_spec _ _ _).2.2 e b
  refine ⟨h,h.trans ?_⟩
  apply le_trans _ (bellman R.D (R.pol (t+1)) i).ge
  exact fit_mono (R.D.legal i _) (run_mono R (Nat.le_succ t))

/-- The state map need only implement the forward wire at positive indices. -/
structure Chain {S : Type} [Fintype S] (D : Network S) where
  n : ℕ
  pos : 0 < n
  atPos : ℕ → S
  wire : ∀ j, j+1 < n → ∀ x, D.row (atPos (j+1)) true x = x (atPos j)

def entries {S : Type} [Fintype S] (R : TraceData S) (c : Chain R.D) (t : ℕ) : ℕ → ℝ
  | 0 => R.test t (c.atPos 0) true
  | i+1 => R.atTime t (c.atPos i)

def prev_entry_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (R : TraceData S) (c : Chain R.D) t j, j < c.n →
    R.test t (c.atPos j) true = entries R c t j

theorem prev_entry : prev_entry_stmt := by
  intro S inst R c t j h
  cases j with
  | zero => rfl
  | succ j => exact c.wire _ h _

def column {S : Type} [Fintype S] (R : TraceData S) (c : Chain R.D) : Line where
  n := c.n
  pos := c.pos
  val := entries R c
  offer t i := R.test t (c.atPos i) false
  go t i := R.pol t (c.atPos i) = true
  hit t i := R.marks t (c.atPos i) = true
  forward t i h a := by
    have g : R.atTime t (c.atPos i) = R.test t (c.atPos i) (R.pol t (c.atPos i)) :=
      bellman R.D (R.pol t) _
    rw [a,prev_entry R c t i h] at g
    exact g
  taking t i _ a := by
    have g : R.atTime t (c.atPos i) = R.test t (c.atPos i) (R.pol t (c.atPos i)) :=
      bellman R.D (R.pol t) _
    rw [Bool.eq_false_iff.mpr a] at g
    exact g
  persistent t i _ f := by
    rw [run_rule R t _,(pivot_spec _ _ _).2.1 f]
  better t i h f e := by
    have g := (marked R t _ f true).1
    by_contra z
    rw [Bool.eq_false_iff.mpr z,prev_entry R c t i h] at g
    exact e.not_ge g
  worse t i h f e a := by
    have g := (marked R t _ f false).1
    rw [a,prev_entry R c t i h] at g
    exact e.not_ge g
  improve t i _ f := (marked R t _ f false).2
  monotone i _ := by
    intro a b h
    cases i with
    | zero => exact fit_mono (R.D.legal (c.atPos 0) true) (run_mono R h)
    | succ i => exact run_mono R h _

def paid_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (R : TraceData S) (c : Chain R.D),
    payment (column R c) (changes R.pol)

theorem paid : paid_stmt := by
  intro S inst R c t i _ a b
  have g : R.pol t ≠ R.pol (t+1) := by
    intro h
    apply a
    exact (congrFun h (c.atPos i)).trans b
  simp [changes,g]

/-! ### The state space and the two rows at each state

Lists are padded to a common length. In the comparison tree the input
is the carry leaf, and the local offer at index k is clause k. -/

inductive Kind (d : ℕ)
  | K | Z | D | Q | R
  | V (u : Lit d) | C (u : Lit d) | tree (u : Lit d)
  deriving DecidableEq, Fintype

def span (d : ℕ) := 7000 * delay d
abbrev Site (d : ℕ) := Bool × Kind d × Fin (span d)

def loc {d : ℕ} (b : Bool) (w : Kind d) (i : ℕ) : Site d :=
  (b,w,⟨i % span d, Nat.mod_lt _ (by unfold span delay; omega)⟩)

def len {d : ℕ} : Kind d → ℕ
  | .K => 650 * delay d
  | .Z => 2 * delay d
  | .D => 140 * delay d
  | .Q => 32 * delay d
  | .R => 1
  | .V _ => 5 * delay d
  | .C _ => span d
  | .tree _ => d

def band {d : ℕ} : Kind d → ℕ
  | .tree _ => 0
  | .D | .Q | .V _ => 1
  | .R => 2
  | .K => 3
  | .Z => 4
  | .C _ => 5

def level {d : ℕ} (i : Site d) := band i.2.1 * span d + i.2.2.val

def lastAt {d : ℕ} (b : Bool) (w : Kind d) := loc b w (len w-1)
def tip {d : ℕ} (b : Bool) (w : Kind d) (x : Site d → ℝ) := x (lastAt b w)

def lists_fit_stmt : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ w : Kind d, 0 < len w ∧ len w ≤ span d

theorem lists_fit : lists_fit_stmt := by
  intro d h w
  cases w <;> simp only [len,span,delay] <;> omega

def earlier_stmt : Prop :=
  ∀ {d : ℕ} (i : Site d) b (w : Kind d),
    band w < band i.2.1 → level (lastAt b w) < level i

theorem earlier : earlier_stmt := by
  intro d i b w h
  have s := Nat.mul_le_mul_right (span d) h
  rw [Nat.succ_mul] at s
  have k := (lastAt b w).2.2.isLt
  change band w*span d + (lastAt b w).2.2.val < band i.2.1*span d + i.2.2.val
  omega

def previous_stmt : Prop :=
  ∀ {d : ℕ} (i : Site d), i.2.2.val ≠ 0 →
    level (loc i.1 i.2.1 (i.2.2.val-1)) < level i

theorem previous : previous_stmt := by
  intro d i h
  unfold level loc
  dsimp
  rw [Nat.mod_eq_of_lt (show i.2.2.val-1 < span d by omega)]
  omega

def encodeKind {d : ℕ} : Kind d → Fin 5 ⊕ (Fin 3 × Lit d)
  | .K => .inl 0
  | .Z => .inl 1
  | .D => .inl 2
  | .Q => .inl 3
  | .R => .inl 4
  | .C u => .inr (0,u)
  | .V u => .inr (1,u)
  | .tree u => .inr (2,u)

def kinds_stmt : Prop := ∀ d : ℕ, Fintype.card (Kind d) ≤ 5+6*d

theorem kinds : kinds_stmt := by
  intro d
  have f : Function.Injective (@encodeKind d) := by
    intro x y h
    cases x <;> cases y <;> simp [encodeKind] at h ⊢ <;> assumption
  have g := Fintype.card_le_of_injective _ f
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Lit,Fintype.card_bool] at g
  omega

def nodes_stmt : Prop :=
  ∀ d : ℕ, Fintype.card (Option (Site d)) ≤ 2*(5+6*d)*span d+1

theorem nodes : nodes_stmt := by
  intro d
  simp only [Site,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rw [Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (kinds d))) _

def raiseBy (n : ℕ) (a : ℝ) (j : ℕ) := a + ((j:ℝ)+1)/(128*n)
def trail (n : ℕ) (a rate : ℝ) (j : ℕ) := a - rate * (1-((j:ℝ)+1)/n)

def input {d : ℕ} (p : Code (Lit d)) (b : Bool) (w : Kind d) (x : Site d → ℝ) :=
  match w with
  | .K => rootInput p (fun u => tip b (.C u) x)
  | .Z => tip b .K x
  | .D => p.r * tip (!b) .K x - 1/16
  | .Q => p.r * tip (!b) .K x - 1/8
  | .R => tip b .D x
  | .C _ => tip b .K x + eps
  | .V u => tip b (.tree u) x
  | .tree u => tile p (fun v => tip (!b) (.C v) x) u d

def optionAt {d : ℕ} (p : Code (Lit d)) (b : Bool) (w : Kind d) (j : ℕ)
    (x : Site d → ℝ) :=
  match w with
  | .K => trail (len w) (tip b .R x) (p.η/4) j
  | .Z => trail (len w) (tip b .Q x) (1/64) j
  | .D => raiseBy (len w) (p.r*tip b .K x-1/32) j
  | .Q | .V _ => raiseBy (len w) (p.r*tip b .K x-7/64) j
  | .R => p.r*tip (!b) .K x-1/4
  | .C u => tip b (.V u) x + (((j:ℝ)+1)/len w)*(tip b .Z x - tip b (.V u) x)
  | .tree u => tile p (fun v => tip (!b) (.C v) x) u j

def rows {d : ℕ} (p : Code (Lit d)) (i : Site d) (a : Bool) (x : Site d → ℝ) :=
  let b := i.1
  let w := i.2.1
  let j := i.2.2.val
  if j < len w then
    if a then
      if j = 0 then input p b w x else x (loc b w (j-1))
    else optionAt p b w j x
  else p.r*x i

def fit_mix_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {g : Scale S} {H r}, Compatible g H r →
    ∀ (i z v : S) (a : ℝ), H z < H i → H v < H i → 0 ≤ a → a ≤ 1 →
      Fits g i (fun x => x v + a*(x z - x v))

theorem fit_mix : fit_mix_stmt := by
  intro S inst g H r e i z v a l h p q
  apply fit_sum g i univ (fun b : Bool => if b then z else v)
    (fun b => if b then a else 1-a)
  · intro j _
    split
    · exact p
    exact sub_nonneg.mpr q
  · simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
    linarith only [mul_le_mul_of_nonneg_left (e.short i z l) p,
      mul_le_mul_of_nonneg_left (e.short i v h) (sub_nonneg.mpr q)]
  intro x
  simp
  ring

def fit_tree_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) {g : Scale (Site d)}, Compatible g level (bits hd).r →
    ∀ i b u k, Fits g i (fun x => tile (bits hd) (fun v => tip b (.C v) x) u k)

theorem fit_tree : fit_tree_stmt := by
  intro d hd g e i b u k
  have l := (bits hd).positive
  have f : 0 < (#(clause u k):ℝ) := by exact_mod_cast (clause_size hd u k).1
  apply fit_loss e i (clause u k) (fun v => lastAt b (.C v))
    (fun _ => (bits hd).r / #(clause u k)) _ l (fun _ _ => by positivity)
  · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ f.ne']
  intro x
  simp only [tile,tip,Pi.zero_apply,sum_const_zero,mul_zero,←Finset.mul_sum]
  ring

def fit_weights_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) {g : Scale (Site d)}, Compatible g level (bits hd).r →
    ∀ i b, Fits g i (fun x => rootInput (bits hd) (fun v => tip b (.C v) x))

theorem fit_weights : fit_weights_stmt := by
  intro d hd g e i b
  have l := (bits hd).positive
  have f : 0 < ((bits hd).M:ℝ) := by
    change 0 < (topWord d:ℝ)
    exact_mod_cast (show 0 < topWord d by have := width hd; omega)
  apply fit_loss e i univ (fun j : Fin d => lastAt b (.C (j,true)))
    (fun j => (bits hd).r / (bits hd).M * 2^j.val) _ l (fun _ _ => by positivity)
  · rw [←Finset.mul_sum,wt_top d]
    exact div_mul_cancel₀ _ f.ne'
  intro x
  simp only [rootInput,tip,Pi.zero_apply,mul_zero,sum_const_zero,zero_add,
    Finset.mul_sum,mul_assoc]

def fit_input_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) {g : Scale (Site d)}, Compatible g level (bits hd).r →
    ∀ (i : Site d), Fits g i (input (bits hd) i.1 i.2.1)

theorem fit_input : fit_input_stmt := by
  rintro d hd g e ⟨b,w,j⟩
  have h := (bits hd).positive.le
  cases w with
  | K => exact fit_weights hd e _ _
  | tree u => exact fit_tree hd e _ _ _ _
  | Z =>
    apply fit_short e _ (lastAt b .K) _ (earlier _ _ _ (by simp [band]))
    simp [input,tip]
  | D | Q =>
    apply fit_point g _ (lastAt (!b) .K) _ _ h (e.loss _ _)
    intro x
    simp [input,tip]
    ring
  | R =>
    apply fit_short e _ (lastAt b .D) _ (earlier _ _ _ (by simp [band]))
    simp [input,tip]
  | C u =>
    apply fit_short e _ (lastAt b .K) _ (earlier _ _ _ (by simp [band]))
    intro x
    simp [input,tip]
    ring
  | V u =>
    apply fit_short e _ (lastAt b (.tree u)) _ (earlier _ _ _ (by simp [band]))
    simp [input,tip]

def fit_option_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) {g : Scale (Site d)}, Compatible g level (bits hd).r →
    ∀ (i : Site d), i.2.2.val < len i.2.1 →
      Fits g i (optionAt (bits hd) i.1 i.2.1 i.2.2.val)

theorem fit_option : fit_option_stmt := by
  rintro d hd g e ⟨b,w,j⟩ _hj
  have h := (bits hd).positive.le
  cases w with
  | K =>
    apply fit_short e _ (lastAt b .R) _ (earlier _ _ _ (by simp [band]))
    intro x
    simp [optionAt,tip,trail]
    ring
  | Z =>
    apply fit_short e _ (lastAt b .Q) _ (earlier _ _ _ (by simp [band]))
    intro x
    simp [optionAt,tip,trail]
    ring
  | D | Q | V _ =>
    apply fit_point g _ (lastAt b .K) _ _ h (e.loss _ _)
    intro x
    simp [optionAt,tip,raiseBy]
    ring
  | R =>
    apply fit_point g _ (lastAt (!b) .K) _ _ h (e.loss _ _)
    intro x
    simp [optionAt,tip]
    ring
  | C u =>
    apply fit_mix e _ (lastAt b .Z) (lastAt b (.V u)) (((j.val:ℝ)+1)/span d)
      (earlier _ _ _ (by simp [band])) (earlier _ _ _ (by simp [band]))
    · positivity
    have p : 0 < (span d:ℝ) := by exact_mod_cast (show 0 < span d by omega)
    rw [div_le_one p]
    exact_mod_cast j.isLt
  | tree u => exact fit_tree hd e _ _ _ _

def fit_rows_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d) {g : Scale (Site d)}, Compatible g level (bits hd).r →
    ∀ i a, Fits g i (rows (bits hd) i a)

theorem fit_rows : fit_rows_stmt := by
  intro d hd g e i a
  unfold rows
  by_cases h : i.2.2.val < len i.2.1
  · cases a
    · simpa only [if_pos h,Bool.false_eq_true,if_false] using fit_option hd e i h
    by_cases j : i.2.2.val = 0
    · simpa only [if_pos h,if_true,if_pos j] using fit_input hd e i
    apply fit_short e _ _ _ (previous i j)
    simp [h,j]
  apply fit_point _ _ i _ _ (bits hd).positive.le (e.loss i i)
  simp [h]

def system_exists_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d), ∃ D : Network (Site d), D.row = rows (bits hd) ∧
    D.g.γ = 1-(1-(bits hd).r)/(4*((6*span d:ℕ)+1:ℝ))

theorem system_exists : system_exists_stmt := by
  intro d hd
  have cap : ∀ i : Site d, level i ≤ 6*span d := by
    rintro ⟨b,w,j⟩
    have a : band w ≤ 5 := by cases w <;> simp [band]
    have z := Nat.mul_le_mul_right (span d) a
    change band w*span d + j.val ≤ _
    omega
  obtain ⟨g,h,e⟩ := choose_scale level _ _ (bits hd).positive (bits hd).loss cap
  exact ⟨⟨g,rows (bits hd),fit_rows hd h⟩,rfl,e⟩

def launchPolicy {d : ℕ} (i : Site d) : Bool :=
  match i.2.1 with
  | .K | .Z => true
  | .C u => decide (digit (if i.1 then 1 else 0) u.1 = u.2)
  | _ => false

structure Trial (d : ℕ) where
  hd : 3 ≤ d
  T : TraceData (Site d)
  eqn : T.D.row = rows (bits hd)
  initial : T.start = launchPolicy

def Trial.chain {d : ℕ} (E : Trial d) (b : Bool) (w : Kind d) : Chain E.T.D where
  n := len w
  pos := (lists_fit E.hd w).1
  atPos := loc b w
  wire := by
    intro j h x
    have f := h.trans_le (lists_fit E.hd w).2
    rw [E.eqn]
    simp [rows,loc,Nat.mod_eq_of_lt f,h]

def arm {d : ℕ} (E : Trial d) (b : Bool) (w : Kind d) := column E.T (E.chain b w)

def reg {d : ℕ} (E : Trial d) (b : Bool) : Reg (Lit d) where
  K := arm E b .K
  Z := arm E b .Z
  R := arm E b .R
  Q := arm E b .Q
  D := arm E b .D
  C u := arm E b (.C u)
  V u := arm E b (.V u)

def arm_in_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d) b w t,
    (arm E b w).src t = input (bits E.hd) b w (E.T.atTime t)

theorem arm_in : arm_in_stmt := by
  intro d E b w t
  change E.T.D.row (loc b w 0) true (E.T.atTime t) = _
  rw [E.eqn]
  simp [rows,loc,(lists_fit E.hd w).1]

def arm_local_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d) b w t j, j < len w →
    (arm E b w).offer t j = optionAt (bits E.hd) b w j (E.T.atTime t)

theorem arm_local : arm_local_stmt := by
  intro d E b w t j h
  change E.T.D.row (loc b w j) false (E.T.atTime t) = _
  rw [E.eqn]
  simp [rows,loc,Nat.mod_eq_of_lt (h.trans_le (lists_fit E.hd w).2),h]

def arm_out_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d) b w t,
    (arm E b w).out t = tip b w (E.T.atTime t)

theorem arm_out : arm_out_stmt := by
  intro d E b w t
  change entries E.T (E.chain b w) t (len w) = E.T.atTime t (loc b w (len w-1))
  have h := (lists_fit E.hd w).1
  cases a : len w with
  | zero => omega
  | succ j => rfl

def arm_start_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d) b w j,
    (arm E b w).go 0 j ↔ launchPolicy (loc b w j) = true

theorem arm_start : arm_start_stmt := by
  intro d E b w j
  change E.T.start (loc b w j) = true ↔ _
  rw [E.initial]

/-- Schedule requirements expressed only in terms of the marks. -/
def InOrder {S : Type} (marks : ℕ → S → Bool) (path : ℕ → S) (a m n : ℕ) :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ i < n, a ≤ σ i ∧ σ i < a+(m+4*n) ∧ marks (σ i) (path i) = true

structure Schedule {d : ℕ} (marks : ℕ → Site d → Bool) : Prop where
  live : ∀ a k, ∃ t, a ≤ t ∧ t < a+delay d ∧ marks t k = true
  paths : ∀ b w a, InOrder marks (loc b w) a (delay d) (len w)

def arm_fair_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d), Schedule E.T.marks → ∀ b w, (arm E b w).Fair (delay d)

theorem arm_fair : arm_fair_stmt := by
  intro d E h b w a i _
  exact h.live a (loc b w i)

def arm_ordered_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d), Schedule E.T.marks → ∀ b w, (arm E b w).Ordered (delay d)

theorem arm_ordered : arm_ordered_stmt := by
  intro d E h b w
  exact h.paths b w

def comb_wired_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d), Schedule E.T.marks →
    ∀ b u, Comb E.hd (reg E (!b)) u (arm E b (.tree u))

theorem comb_wired : comb_wired_stmt := by
  intro d E h b u
  refine ⟨rfl,arm_ordered E h _ _,?_,?_⟩
  · intro t
    rw [arm_in E]
    simp only [reg,arm_out E,input]
  intro t i g
  rw [arm_local E b (.tree u) t i g]
  simp only [reg,arm_out E,optionAt]

def arm_rising_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d) b w, Schedule E.T.marks →
    (∀ (x : Site d → ℝ) i j, i < j → j < len w →
      optionAt (bits E.hd) b w i x < optionAt (bits E.hd) b w j x) →
    Timed (delay d) (len w) (arm E b w)

theorem arm_rising : arm_rising_stmt := by
  intro d E b w h p
  refine ⟨rfl,arm_fair E h b w,arm_ordered E h b w,?_⟩
  intro t i j e f
  rw [arm_local E b w t i (e.trans f),arm_local E b w t j f]
  exact p _ _ _ e f

def ramps_stmt : Prop :=
  ∀ (n : ℕ) (a rate : ℝ), 0 < n → 0 < rate →
    (∀ i j, i < j → raiseBy n a i < raiseBy n a j) ∧
    (∀ i j, i < j → trail n a rate i < trail n a rate j) ∧
    (∀ j < n, a ≤ raiseBy n a j ∧ raiseBy n a j ≤ a+1/128) ∧
    (∀ j < n, a-rate ≤ trail n a rate j ∧ trail n a rate j ≤ a) ∧
    trail n a rate (n-1) = a

theorem ramps : ramps_stmt := by
  intro n a rate h f
  have g : 0 < (n:ℝ) := by exact_mod_cast h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j ij
    exact add_lt_add_left
      (div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ ij)
        (show 0 < (128:ℝ)*n by positivity)) _
  · intro i j ij
    unfold trail
    have e : ((i:ℝ)+1)/n < ((j:ℝ)+1)/n :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ ij) g
    linarith only [mul_lt_mul_of_pos_left e f]
  · intro j hj
    unfold raiseBy
    refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_left ?_ _⟩
    rw [div_le_iff₀ (by positivity)]
    have e : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    linarith only [e]
  · intro j hj
    unfold trail
    have e : ((j:ℝ)+1)/n ≤ 1 := (div_le_one g).mpr (by exact_mod_cast hj)
    exact ⟨sub_le_sub_left
      (mul_le_of_le_one_right f.le (sub_le_self _ (by positivity))) _,
      sub_le_self _ (mul_nonneg f.le (sub_nonneg.mpr e))⟩
  unfold trail
  rw [←Nat.cast_succ,show (n-1).succ = n by omega,div_self g.ne']
  ring

def feeds_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d) b u t, ((reg E b).V u).src t = (arm E b (.tree u)).out t

theorem feeds : feeds_stmt := by
  intro d E b u t
  simp only [reg,arm_in E,input,arm_out E]

def wired_range_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d), Schedule E.T.marks →
    ∀ b u n t, Read (bits E.hd) (reg E (!b)) n t →
      (bits E.hd).q n-eps ≤ ((reg E b).V u).src t ∧
      ((reg E b).V u).src t ≤ (bits E.hd).q n+eps

theorem wired_range : wired_range_stmt := by
  intro d E h b u n t f
  obtain ⟨k,e⟩ := tree_cases (comb_wired E h b u) t
  rw [feeds E b u t,e,read_input f]
  have a := tile_range E.hd (codedInput (bits E.hd) n) n u k
  have p : 0 < eps := by norm_num [eps]
  exact ⟨a.2 (fun i => by unfold codedInput; split <;> linarith),
    a.1 (fun i => by unfold codedInput; split <;> linarith)⟩

def wired_tree_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d), Schedule E.T.marks →
    ∀ b u n a z, During a z (Read (bits E.hd) (reg E (!b)) n) →
    ∃ x, Codes ((bits E.hd).q n) x ((bits E.hd).bit (n+1) u) ∧
      During (a+5*delay d) z (fun t => ((reg E b).V u).src t = x)

theorem wired_tree : wired_tree_stmt := by
  intro d E h b u n a z g
  simp only [feeds E]
  exact tree_ready (comb_wired E h b u) n a z g

def wired_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d), Schedule E.T.marks →
    ∀ b, Wiring (bits E.hd) (reg E b) (reg E (!b))

theorem wired : wired_stmt := by
  intro d E h b
  have l : ∀ w : Kind d, 0 < len w := fun w => (lists_fit E.hd w).1
  have er : 0 < (bits E.hd).η/4 := div_pos (eta_pos _) (by norm_num)
  have ur : (0:ℝ) < 1/64 := by norm_num
  have k := fun a => ramps (len (Kind.K (d := d))) a _ (l .K) er
  have z := fun a => ramps (len (Kind.Z (d := d))) a _ (l .Z) ur
  have v := fun (w : Kind d) a => ramps (len w) a _ (l w) ur
  refine ⟨arm_rising E b .K h ?_,arm_rising E b .Z h ?_,
    arm_rising E b .D h ?_,arm_rising E b .Q h ?_,fun u => arm_rising E b (.V u) h ?_,
    fun _ => rfl,fun u => arm_fair E h b (.C u),rfl,arm_fair E h b .R,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun u n t _ => wired_range E h b u n t,
    fun u n a c _ => wired_tree E h b u n a c⟩
  · exact fun x i j f _ => (k (tip b .R x)).2.1 i j f
  · exact fun x i j f _ => (z (tip b .Q x)).2.1 i j f
  · exact fun x i j f _ => (v .D ((bits E.hd).r*tip b .K x-1/32)).1 i j f
  · exact fun x i j f _ => (v .Q ((bits E.hd).r*tip b .K x-7/64)).1 i j f
  · exact fun x i j f _ => (v (.V u) ((bits E.hd).r*tip b .K x-7/64)).1 i j f
  · intro t
    simp only [Reg.x,reg,arm_local E b .R t 0 (l .R),arm_out E,optionAt]
  · intro t
    simp only [reg,arm_in E,arm_out E,input]
  · intro t
    simp only [Reg.x,reg,arm_in E,arm_out E,input]
  · intro t
    simp only [Reg.x,reg,arm_in E,arm_out E,input]
  · intro t i e
    simp only [Reg.x,reg,arm_local E b .D t i e,arm_out E,optionAt]
    have a := (v .D ((bits E.hd).r*tip b .K (E.T.atTime t)-1/32)).2.2.1 i e
    exact ⟨a.1,by linarith only [a.2]⟩
  · intro t i e
    simp only [Reg.x,reg,arm_local E b .Q t i e,arm_out E,optionAt]
    have a := (v .Q ((bits E.hd).r*tip b .K (E.T.atTime t)-7/64)).2.2.1 i e
    exact ⟨a.1,by linarith only [a.2]⟩
  · intro u t i e
    simp only [Reg.x,reg,arm_local E b (.V u) t i e,arm_out E,optionAt]
    have a := (v (.V u) ((bits E.hd).r*tip b .K (E.T.atTime t)-7/64)).2.2.1 i e
    exact ⟨a.1,by linarith only [a.2]⟩
  · intro t
    simp only [Reg.x,reg,arm_in E,input,arm_out E]
  · intro t i e
    simp only [reg,arm_local E b .Z t i e,arm_out E,optionAt]
    exact (z _).2.2.2.1 i e
  · intro t
    have j := Nat.sub_lt (l .Z) (by decide : 0 < 1)
    change (arm E b .Z).offer t (len (.Z : Kind d)-1) = (arm E b .Q).out t
    rw [arm_local E b .Z t _ j,arm_out E]
    exact (z _).2.2.2.2
  · intro t i e
    simp only [reg,arm_local E b .K t i e,arm_out E,optionAt]
    exact (k _).2.2.2.1 i e
  · intro t
    have j := Nat.sub_lt (l .K) (by decide : 0 < 1)
    change (arm E b .K).offer t (len (.K : Kind d)-1) = (arm E b .R).out t
    rw [arm_local E b .K t _ j,arm_out E]
    exact (k _).2.2.2.2
  · intro u t
    simp only [Reg.x,reg,arm_in E,input,arm_out E]
  · intro u t i e
    simp only [reg,arm_local E b (.C u) t i e,arm_out E]
    rfl
  · intro n t hn g
    rw [←root_eval E.hd (reg E b) n t hn g]
    simp only [reg,arm_in E,input,arm_out E]
  intro u t y ys
  obtain ⟨j,e⟩ := tree_cases (comb_wired E h b u) t
  rw [feeds E b u t,e]
  exact (tile_range E.hd _ _ _ _).1 ys

def initial_word_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d) (b : Bool) j,
    ShowWord (bits E.hd) (reg E b) (if b then 1 else 0) 0 j

theorem initial_word : initial_word_stmt := by
  intro d E b j
  refine ⟨?_,?_,?_⟩
  · exact fun i _ => (arm_start E b .K i).mpr rfl
  · exact fun i _ => (arm_start E b .Z i).mpr rfl
  intro u
  have e : ∀ i, (arm E b (.C u)).go 0 i ↔ (bits E.hd).bit (if b then 1 else 0) u := by
    intro i
    rw [arm_start E b (.C u) i]
    simp [bits,launchPolicy,loc]
  exact ⟨fun on i _ => (e i).mpr on,fun off i _ _ a => off ((e i).mp a)⟩

def start_trial_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d), Schedule E.T.marks →
    Start (bits E.hd) (reg E false) (reg E true) 1 0

theorem start_trial : start_trial_stmt := by
  intro d E h
  refine ⟨le_rfl,width E.hd,wired E h false,wired E h true,initial_word E false _,
    ?_,initial_word E true _⟩
  exact ⟨fun i _ _ g => Bool.false_ne_true ((arm_start E false .D i).mp g),
    fun i _ _ g => Bool.false_ne_true ((arm_start E false .Q i).mp g),
    fun u i _ _ g => Bool.false_ne_true ((arm_start E false (.V u) i).mp g)⟩

def horizon (d : ℕ) := 3200*delay d*2^d
def lowerCount (d : ℕ) := (2^d-2)*(140*delay d)

def on_schedule_stmt : Prop :=
  ∀ {d : ℕ} (E : Trial d), Schedule E.T.marks →
    lowerCount d ≤ changes E.T.pol (horizon d)

theorem on_schedule : on_schedule_stmt := by
  intro d E h
  exact counter d rfl (start_trial E h) (changes E.T.pol) (changes_mono E.T.pol)
    (paid E.T (E.chain false .D)) (paid E.T (E.chain true .D))

/-! ### One discount and stochastic rows

The extra state has zero reward and is absorbing. Both its actions agree.
The proof uses W = 1 + 2δ·level for the inverse scale. -/

def Stochastic {S : Type} [Fintype S] (γ : ℝ) (f : (S → ℝ) → ℝ) :=
  ∃ (r : ℝ) (p : S → ℝ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    ∀ x, f x = r + γ * ∑ i, p i*x i

def Ordinary {S : Type} [Fintype S] (D : Network S) :=
  ∀ i a, Stochastic D.g.γ (D.row i a)

def extendBy {S α : Type} (x : S → α) (a : α) : Option S → α
  | .none => a
  | .some s => x s

def scaled {S : Type} (g : Scale S) (x : S → ℝ) :=
  extendBy (fun i => x i/g.W i) 0

def stochastic_row_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {g : Scale S} {i : S} {f : (S → ℝ) → ℝ},
    Fits g i f → ∃ y : (Option S → ℝ) → ℝ, Stochastic g.γ y ∧
      ∀ x, y (scaled g x) = f x/g.W i

theorem stochastic_row : stochastic_row_stmt := by
  rintro S inst g i f ⟨w,h,l,e⟩
  have a := g.pos i
  have b := g.low
  let q := fun j => w j * g.W j / (g.γ*g.W i)
  let p := extendBy q (1-∑ j, q j)
  have d : (∑ j, q j) ≤ 1 := by
    unfold q
    rw [←sum_div,div_le_one (by positivity)]
    exact l
  refine ⟨fun y => f 0/g.W i + g.γ*∑ j, p j * y j,
    ⟨f 0/g.W i,p,?_,?_,fun _ => rfl⟩,?_⟩
  · rintro (_|j)
    · exact sub_nonneg.mpr d
    exact div_nonneg (mul_nonneg (h j) (g.pos j).le) (by positivity)
  · rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  intro x
  dsimp only
  rw [e x,add_div,Fintype.sum_option]
  simp only [p,extendBy,scaled,mul_zero,zero_add,Finset.mul_sum,sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  have t := g.pos j
  unfold q
  field_simp

def flat {S : Type} (g : Scale S) (α : Type) : Scale α :=
  ⟨fun _ => 1,fun _ => zero_lt_one,g.γ,g.low,g.high⟩

def flat_fit_stmt : Prop :=
  ∀ {S α : Type} [Fintype α] (g : Scale S) (i : α) (f : (α → ℝ) → ℝ),
    Stochastic g.γ f → Fits (flat g α) i f

theorem flat_fit : flat_fit_stmt := by
  rintro S α inst g i f ⟨r,p,n,l,e⟩
  refine ⟨fun j => g.γ*p j,fun j => mul_nonneg g.low.le (n j),?_,?_⟩
  · simp [flat,←Finset.mul_sum,l]
  intro x
  rw [e x,e 0]
  simp [Finset.mul_sum,mul_assoc]

structure Represents {S : Type} [Fintype S] (D : Network S) (A : Network (Option S)) :
    Prop where
  ordinary : Ordinary A
  discount : A.g.γ = D.g.γ
  terminal : ∀ a x, A.row none a x = D.g.γ*x none
  scale : ∀ i a x, A.row (some i) a (scaled D.g x) = D.row i a x / D.g.W i

def compile_discounted_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (D : Network S), ∃ A, Represents D A

theorem compile_discounted : compile_discounted_stmt := by
  intro S inst D
  choose f good sim using fun i a => stochastic_row (D.legal i a)
  let dead : (Option S → ℝ) → ℝ := fun x => D.g.γ*x none
  let row := extendBy f (fun _ => dead)
  have e : ∀ i a, Stochastic D.g.γ (row i a) := by
    rintro (_|i) a
    · refine ⟨0,extendBy (fun _ => 0) 1,?_,?_,?_⟩
      · rintro (_|j)
        · exact zero_le_one
        exact le_rfl
      · simp [Fintype.sum_option,extendBy]
      intro x
      simp [row,extendBy,dead,Fintype.sum_option]
    exact good i a
  exact ⟨⟨flat D.g _,row,fun i a => flat_fit D.g _ _ (e i a)⟩,e,rfl,fun _ _ => rfl,sim⟩

def scaled_value_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {D : Network S} {A : Network (Option S)}, Represents D A →
    ∀ π : Option S → Bool, A.value π = scaled D.g (D.value (fun i => π (some i)))

theorem scaled_value : scaled_value_stmt := by
  intro S inst D A h π
  apply (evaluation A π).unique (bellman A π)
  rintro (_|i)
  · rw [h.terminal]
    simp [scaled,extendBy]
  rw [h.scale]
  exact congrArg (fun r => r / D.g.W i) (bellman D (fun j => π (some j)) i)

def step_sim_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {D : Network S} {A : Network (Option S)}, Represents D A →
    ∀ π mask (i : S), step A π mask (some i) =
      step D (fun j => π (some j)) (fun j => mask (some j)) i

theorem step_sim : step_sim_stmt := by
  intro S inst D A h π mask i
  simp only [step,pivot,scaled_value h π,h.scale,div_lt_div_iff_of_pos_right (D.g.pos i)]

def play_sim_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {D : Network S} {A : Network (Option S)}, Represents D A →
    ∀ start marks t,
      (fun i => play A start marks t (some i)) =
        play D (fun i => start (some i)) (fun s i => marks s (some i)) t

theorem play_sim : play_sim_stmt := by
  intro S inst D A h start marks t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [play,step_sim h,ih,play]

def subset_count_stmt : Prop :=
  ∀ {S U : Type} (π : ℕ → U → Bool) (ρ : ℕ → S → Bool) (f : S → U),
    (∀ t, (fun i => π t (f i)) = ρ t) → ∀ t, changes ρ t ≤ changes π t

theorem subset_count : subset_count_stmt := by
  intro S U π ρ f h t
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [changes]
    apply Nat.add_le_add ih
    by_cases e : π t = π (t+1)
    · have g : ρ t = ρ (t+1) := by rw [←h,←h (t+1),e]
      simp [g,e]
    simp [e]
    split <;> omega

def scheduled_mdp_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d), ∃ A : Network (Option (Site d)), Ordinary A ∧
    A.g.γ = 1-(1-(bits hd).r)/(4*((6*span d:ℕ)+1:ℝ)) ∧
    ∀ marks : ℕ → Option (Site d) → Bool, Schedule (d := d) (fun t i => marks t (some i)) →
      lowerCount d ≤ changes (play A (extendBy launchPolicy false) marks) (horizon d)

theorem scheduled_mdp : scheduled_mdp_stmt := by
  intro d hd
  obtain ⟨D,rowsAt,disc⟩ := system_exists hd
  obtain ⟨A,h⟩ := compile_discounted D
  refine ⟨A,h.ordinary,h.discount.trans disc,?_⟩
  intro marks g
  let E : Trial d := ⟨hd,⟨D,launchPolicy,fun t i => marks t (some i)⟩,rowsAt,rfl⟩
  exact (on_schedule E g).trans (subset_count _ E.T.pol some
    (play_sim h (extendBy launchPolicy false) marks) _)

/-! ### Uniform choice from the distinct nontrivial improvements

Each reachable next policy identifies the subset of coordinates changed.
A full mask also records unused bits on the other coordinates. We count
its fibres, then prove an exact deletion identity for the no-change ticks. -/

def outcomes {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π : S → Bool) :=
  univ.image (step D π)

def moves {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π : S → Bool) :=
  (outcomes D π).erase π

def toggle {S : Type} (a m : S → Bool) (i : S) := if a i then !(m i) else m i

def toggle_twice_stmt : Prop :=
  ∀ {S : Type} (a m : S → Bool), toggle a (toggle a m) = m

theorem toggle_twice : toggle_twice_stmt := by
  intro S a m
  funext i
  unfold toggle
  split <;> simp_all

def toggle_match_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (D : Network S) (π a m : S → Bool),
    step D π (toggle a m) = π ↔ step D π m = step D π a

theorem toggle_match : toggle_match_stmt := by
  intro S inst D π a m
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro i
  by_cases h : D.row i (π i) (D.value π) < D.row i (!π i) (D.value π)
  · cases e : a i <;> cases f : m i <;> simp [step,pivot,toggle,e,f,h]
  simp [step,pivot,h]

def idle_available_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π : S → Bool), π ∈ outcomes D π

theorem idle_available : idle_available_stmt := by
  intro S inst dec D π
  exact mem_image.mpr ⟨fun _ => false,mem_univ _,by funext i; simp [step,pivot]⟩

def masksTo {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π ρ : S → Bool) :=
  univ.filter (fun m => step D π m = ρ)

def equal_fibres_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π ρ : S → Bool), ρ ∈ outcomes D π →
    #(masksTo D π ρ) = #(masksTo D π π)

theorem equal_fibres : equal_fibres_stmt := by
  intro S inst dec D π ρ h
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  apply card_bij' (fun m _ => toggle a m) (fun m _ => toggle a m)
  · intro m e
    exact mem_filter.mpr ⟨mem_univ _, (toggle_match D π a m).mpr (mem_filter.mp e).2⟩
  · intro m e
    refine mem_filter.mpr ⟨mem_univ _,(toggle_match D π a (toggle a m)).mp ?_⟩
    rw [toggle_twice a m]
    exact (mem_filter.mp e).2
  · exact fun m _ => toggle_twice a m
  exact fun m _ => toggle_twice a m

/-- Probability of at least k policy changes, averaging only over the distinct
strict updates. A zero numerator with empty denominator gives zero. -/
def chance {S : Type} [Fintype S] [DecidableEq S] (D : Network S) : ℕ → (S → Bool) → ℝ
  | 0, _ => 1
  | k+1, π => (∑ ρ ∈ moves D π, chance D k ρ) / #(moves D π)

def chance_range_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) k π,
    0 ≤ chance D k π ∧ chance D k π ≤ 1

theorem chance_range : chance_range_stmt := by
  intro S inst dec D k
  induction k with
  | zero => intro π; simp [chance]
  | succ k ih =>
    intro π
    rw [chance]
    refine ⟨div_nonneg (sum_nonneg (fun j _ => (ih j).1)) (by positivity),?_⟩
    by_cases e : moves D π = ∅
    · simp [e]
    have f : 0 < (#(moves D π):ℝ) :=
      by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    rw [div_le_one f]
    simpa using (sum_le_sum (s := moves D π) (fun j _ => (ih j).2))

def centred_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) k π,
    ∑ ρ ∈ outcomes D π,
      (chance D (k-(if π = ρ then 0 else 1)) ρ - chance D k π) = 0

theorem centred : centred_stmt := by
  intro S inst dec D k π
  cases k with
  | zero => simp [chance]
  | succ k =>
    rw [←sum_erase_add _ _ (idle_available D π)]
    have g : (∑ ρ ∈ moves D π,
      (chance D (k+1-(if π = ρ then 0 else 1)) ρ - chance D (k+1) π)) =
        ∑ ρ ∈ moves D π, (chance D k ρ - chance D (k+1) π) := by
      apply sum_congr rfl
      intro ρ h
      rw [if_neg (mem_erase.mp h).1.symm,Nat.add_sub_cancel]
    erw [g,if_pos rfl,Nat.sub_zero,sub_self,add_zero,sum_sub_distrib,sum_const,nsmul_eq_mul]
    by_cases e : moves D π = ∅
    · simp [e]
    have f : (0:ℝ) < #(moves D π) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    rw [chance.eq_2 D π k,mul_div_cancel₀ _ f.ne',sub_self]

def step_average_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) k π,
    ∑ m, chance D (k-(if π = step D π m then 0 else 1)) (step D π m) =
      Fintype.card (S → Bool) * chance D k π

theorem step_average : step_average_stmt := by
  intro S inst dec D k π
  let f := fun ρ => chance D (k-(if π = ρ then 0 else 1)) ρ - chance D k π
  have h : ∀ m ∈ (univ : Finset (S → Bool)), step D π m ∈ outcomes D π :=
    fun m hm => mem_image.mpr ⟨m,hm,rfl⟩
  have e : (∑ m, f (step D π m)) = 0 := by
    rw [←sum_fiberwise_of_maps_to' h f]
    have a : (∑ ρ ∈ outcomes D π, ∑ _ ∈ masksTo D π ρ, f ρ) =
        ∑ ρ ∈ outcomes D π, (#(masksTo D π π):ℝ)*f ρ := by
      apply sum_congr rfl
      intro ρ b
      rw [sum_const,nsmul_eq_mul,equal_fibres D π ρ b]
    erw [a,←Finset.mul_sum]
    exact mul_eq_zero_of_right _ (centred D k π)
  unfold f at e
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at e
  exact sub_eq_zero.mp e

def legal_moves_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) π ρ,
    ρ ∈ moves D π ↔ ρ ≠ π ∧ ∀ i, ρ i ≠ π i →
      D.value π i < D.row i (ρ i) (D.value π)

theorem legal_moves : legal_moves_stmt := by
  intro S inst dec D π ρ
  rw [moves,mem_erase]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro e
    obtain ⟨m,_,rfl⟩ := mem_image.mp e
    intro i hi
    have h := bellman D π i
    unfold step pivot at hi ⊢
    split at hi
    · rename_i a
      rw [if_pos a]
      exact h.trans_lt a.2
    contradiction
  intro e
  refine mem_image.mpr ⟨fun i => decide (ρ i ≠ π i),mem_univ _,?_⟩
  funext i
  by_cases h : ρ i = π i
  · simp [step,pivot,h]
  have b : (!π i) = ρ i := by cases g : π i <;> cases f : ρ i <;> simp_all
  have a : D.row i (π i) (D.value π) < D.row i (ρ i) (D.value π) :=
    (bellman D π i).symm.trans_lt (e i h)
  simp [step,pivot,h,b,a]

abbrev Tape (S : Type) (T : ℕ) := Fin T → S → Bool

def toss {S : Type} {T : ℕ} (ω : Tape S T) (t : ℕ) :=
  if h : t < T then ω ⟨t,h⟩ else fun _ => true

def Predictable {S α : Type} {T : ℕ} (t : ℕ) (f : Tape S T → α) :=
  ∀ ω ν, (∀ j < t, toss ω j = toss ν j) → f ω = f ν

def refresh {S : Type} {T : ℕ} (t : Fin T) (x : Tape S T × (S → Bool)) :=
  (Function.update x.1 t x.2,x.1 t)

def twice_stmt : Prop :=
  ∀ {S : Type} {T : ℕ} (t : Fin T) (x : Tape S T × (S → Bool)), refresh t (refresh t x) = x

theorem twice : twice_stmt := by
  intro S T t x
  simp [refresh,Function.update_idem]

/-- Conditional summation by exchanging a fresh mask with the one at tick t. -/
def fresh_mask_stmt : Prop :=
  ∀ {S α : Type} [Fintype S] [DecidableEq S] {t T : ℕ}, t < T →
    ∀ (X : Tape S T → α) (f : α → (S → Bool) → ℝ), Predictable t X →
      Fintype.card (S → Bool) * (∑ ω, f (X ω) (toss ω t)) =
        ∑ ω, ∑ m, f (X ω) m

theorem fresh_mask : fresh_mask_stmt := by
  intro S α inst dec t T h X f p
  let k : Fin T := ⟨t,h⟩
  have e : (∑ x : Tape S T × (S → Bool), f (X x.1) (toss x.1 t)) =
      ∑ x : Tape S T × (S → Bool), f (X x.1) x.2 := by
    apply sum_bij' (fun x _ => refresh k x) (fun x _ => refresh k x)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun x _ => twice k x) (fun x _ => twice k x)
    intro x _
    have same : X x.1 = X (refresh k x).1 := by
      apply p
      intro j hj
      have a := hj.trans h
      have l : (⟨j,a⟩ : Fin T) ≠ k := fun g => hj.ne (congrArg Fin.val g)
      simp only [toss,dif_pos a,refresh,Function.update_of_ne l]
    rw [same]
    simp [refresh,toss,k,h]
  simpa only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,Finset.mul_sum] using e

def samplePlay {S : Type} [Fintype S] (D : Network S) (π : S → Bool)
    {T : ℕ} (ω : Tape S T) := play D π (toss ω)

def past_run_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (D : Network S) (π : S → Bool) (T k t : ℕ),
    Predictable t (fun ω : Tape S T =>
      (samplePlay D π ω t,k - changes (samplePlay D π ω) t))

theorem past_run : past_run_stmt := by
  intro S inst D π T k t ω ν same
  have eq : ∀ j ≤ t, samplePlay D π ω j = samplePlay D π ν j ∧
      changes (samplePlay D π ω) j = changes (samplePlay D π ν) j := by
    intro j h
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have c : samplePlay D π ω (j+1) = samplePlay D π ν (j+1) := by
        change step D (samplePlay D π ω j) (toss ω j) = _
        rw [a,same j h]
        rfl
      refine ⟨c,?_⟩
      by_cases q : samplePlay D π ν j = samplePlay D π ν (j+1) <;> simp [changes,b,c,a,q]
  obtain ⟨g,f⟩ := eq t le_rfl
  simp only [g,f]

def score {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π : S → Bool)
    (k t : ℕ) {T : ℕ} (ω : Tape S T) :=
  chance D (k-changes (samplePlay D π ω) t) (samplePlay D π ω t)

def stopped_average_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π : S → Bool) k T t,
    t ≤ T → (∑ ω : Tape S T, score D π k t ω) = Fintype.card (Tape S T)*chance D k π

theorem stopped_average : stopped_average_stmt := by
  intro S inst dec D π k T t ht
  induction t with
  | zero => simp [score,samplePlay,changes,play]
  | succ t ih =>
    let X := fun ω : Tape S T => (samplePlay D π ω t,k-changes (samplePlay D π ω) t)
    let f := fun (a : (S → Bool) × ℕ) (m : S → Bool) =>
      chance D (a.2-(if a.1 = step D a.1 m then 0 else 1)) (step D a.1 m)
    have e : ∀ ω : Tape S T, score D π k (t+1) ω = f (X ω) (toss ω t) := by
      intro ω
      have z : samplePlay D π ω (t+1) = step D (samplePlay D π ω t) (toss ω t) := rfl
      by_cases b : samplePlay D π ω t = step D (samplePlay D π ω t) (toss ω t)
      · simp only [score,changes,Nat.sub_add_eq,z,f,X,if_pos b]
      simp only [score,changes,Nat.sub_add_eq,z,f,X,if_neg b]
    have row : ∀ ω : Tape S T, (∑ m, f (X ω) m) =
        Fintype.card (S → Bool)*score D π k t ω :=
      fun ω => step_average D (X ω).2 (X ω).1
    have p : (0:ℝ) < Fintype.card (S → Bool) := by exact_mod_cast Fintype.card_pos
    apply mul_left_cancel₀ p.ne'
    rw [sum_congr rfl (fun ω _ => e ω),
      fresh_mask (show t < T from ht) X f (past_run D π T k t),
      sum_congr rfl (fun ω _ => row ω),←Finset.mul_sum,ih (by omega)]

/-! ### Ordered marks under independent fair masks -/

def progress {S : Type} (marks : ℕ → S → Bool) (path : ℕ → S) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => let c := progress marks path a j
    c + if marks (a+j) (path c) then 1 else 0

def witnesses_stmt : Prop :=
  ∀ {S : Type} (marks : ℕ → S → Bool) (path : ℕ → S) (a j : ℕ),
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k < progress marks path a j, a ≤ σ k ∧ σ k < a+j ∧ marks (σ k) (path k) = true

theorem witnesses : witnesses_stmt := by
  intro S marks path a j
  induction j with
  | zero => exact ⟨id,strictMono_id,fun k h => (Nat.not_lt_zero k h).elim⟩
  | succ j ih =>
    obtain ⟨σ,h,f⟩ := ih
    let c := progress marks path a j
    let ν := fun k => if k < c then σ k else a+j+(k-c)
    have g : StrictMono ν := by
      intro i k hik
      unfold ν
      by_cases l : k < c
      · rw [if_pos l,if_pos (hik.trans l)]
        exact h hik
      rw [if_neg l]
      split
      · rename_i m
        exact (f i m).2.1.trans_le (Nat.le_add_right ..)
      omega
    refine ⟨ν,g,?_⟩
    intro k hk
    change k < c+(if marks (a+j) (path c) then 1 else 0) at hk
    unfold ν
    split
    · rename_i hk'
      obtain ⟨r,l,e⟩ := f k hk'
      exact ⟨r,by omega,e⟩
    split at hk
    · rename_i p
      rw [show k = c by omega,Nat.sub_self,add_zero]
      exact ⟨by omega,by omega,p⟩
    omega

def progress_before_stmt : Prop :=
  ∀ {S : Type} (T : ℕ) (path : ℕ → S) (a j : ℕ),
    Predictable (a+j) (fun ω : Tape S T => progress (toss ω) path a j)

theorem progress_before : progress_before_stmt := by
  intro S T path a j ω ν h
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : progress (toss ω) path a j = progress (toss ν) path a j :=
      ih (fun k g => h k (by omega))
    simp only [progress,e,h (a+j) (by omega)]

def potential (n : ℕ) := (1/2:ℝ)^n

def one_toss_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (i : S) (c : ℕ),
    ∑ m : S → Bool, potential (c+if m i then 1 else 0) =
      Fintype.card (S → Bool)*((3/4)*potential c)

theorem one_toss : one_toss_stmt := by
  intro S inst dec i c
  let flip := toggle (fun j => decide (j = i))
  let f := fun m : S → Bool => potential (c+if m i then 1 else 0)
  have a : (∑ m, f (flip m)) = ∑ m, f m := by
    apply sum_bij' (fun m _ => flip m) (fun m _ => flip m)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun m _ => toggle_twice _ m) (fun m _ => toggle_twice _ m)
    exact fun _ _ => rfl
  have b : ∀ m, f m + f (flip m) = 2*((3/4)*potential c) := by
    intro m
    cases h : m i <;> simp [flip,toggle,f,h,potential,pow_succ] <;> ring
  have e := sum_congr (s₁ := univ) rfl (fun m _ => b m)
  rw [sum_add_distrib,a,sum_const,card_univ,nsmul_eq_mul] at e
  change (∑ m, f m) = _
  linarith only [e]

def fresh_progress_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (T : ℕ) (path : ℕ → S) (a j : ℕ),
    (∑ ω : Tape S T, potential (progress (toss ω) path a (j+1))) ≤
      3/4 * ∑ ω : Tape S T, potential (progress (toss ω) path a j)

theorem fresh_progress : fresh_progress_stmt := by
  intro S inst dec T path a j
  let X := fun ω : Tape S T => progress (toss ω) path a j
  let f := fun (c : ℕ) (m : S → Bool) => potential (c+if m (path c) then 1 else 0)
  by_cases h : a+j < T
  · have p : (0:ℝ) < Fintype.card (S → Bool) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ p
    change Fintype.card (S → Bool)*(∑ ω, f (X ω) (toss ω (a+j))) ≤ _
    have e : ∀ ω, (∑ m, f (X ω) m) =
        Fintype.card (S → Bool)*((3/4)*potential (X ω)) :=
      fun ω => one_toss (path (X ω)) (X ω)
    rw [fresh_mask h X f (progress_before T path a j),sum_congr rfl (fun ω _ => e ω),
      ←Finset.mul_sum,←Finset.mul_sum]
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro ω _
  change f (X ω) (toss ω (a+j)) ≤ 3/4*potential (X ω)
  simp only [f,toss,dif_neg h,if_true,potential,pow_succ]
  linarith only [show 0 < (1/2:ℝ)^(X ω) by positivity]

def decay_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (T : ℕ) (path : ℕ → S) (a j : ℕ),
    (∑ ω : Tape S T, potential (progress (toss ω) path a j)) ≤
      Fintype.card (Tape S T)*(3/4:ℝ)^j

theorem decay : decay_stmt := by
  intro S inst dec T path a j
  induction j with
  | zero => simp [progress,potential]
  | succ j ih =>
    apply le_trans (fresh_progress T path a j)
    apply le_trans (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 3/4))
    rw [pow_succ]
    exact le_of_eq (by ring)

def charge {S : Type} {T : ℕ} (a m n : ℕ) (path : ℕ → S) (ω : Tape S T) :=
  2^n * potential (progress (toss ω) path a (m+4*n))

def charge_bound_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (T a m n : ℕ) (path : ℕ → S),
    (∑ ω : Tape S T, charge a m n path ω) ≤ Fintype.card (Tape S T)*(3/4:ℝ)^m

theorem charge_bound : charge_bound_stmt := by
  intro S inst dec T a m n path
  unfold charge
  rw [←Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (decay T path a (m+4*n)) (by positivity))
  have h := pow_le_one₀ (show (0:ℝ) ≤ 2*(3/4)^4 by norm_num)
    (show (2:ℝ)*(3/4)^4 ≤ 1 by norm_num) (n := n)
  rw [mul_pow,←pow_mul] at h
  rw [pow_add]
  have p := mul_le_of_le_one_right
    (show (0:ℝ) ≤ Fintype.card (Tape S T)*(3/4:ℝ)^m by positivity) h
  linarith only [p]

def enough_stmt : Prop :=
  ∀ {S : Type} {T : ℕ} (ω : Tape S T) a m n path, charge a m n path ω < 1 →
    InOrder (toss ω) path a m n

theorem enough : enough_stmt := by
  intro S T ω a m n path h
  have e : n ≤ progress (toss ω) path a (m+4*n) := by
    by_contra! g
    have c : (2:ℝ)^progress (toss ω) path a (m+4*n) ≤ 2^n :=
      pow_le_pow_right₀ (by norm_num) g.le
    unfold charge potential at h
    rw [one_div,inv_pow,←div_eq_mul_inv,div_lt_one (by positivity)] at h
    exact (not_lt_of_ge c) h
  obtain ⟨σ,p,f⟩ := witnesses (toss ω) path a (m+4*n)
  exact ⟨σ,p,fun j b => f j (b.trans_le e)⟩

def single_hit_stmt : Prop :=
  ∀ {S : Type} {T : ℕ} (ω : Tape S T) a m i,
    potential (progress (toss ω) (fun _ => i) a m) < 1 →
    ∃ t, a ≤ t ∧ t < a+m ∧ toss ω t i = true

theorem single_hit : single_hit_stmt := by
  intro S T ω a m i h
  have p : 0 < progress (toss ω) (fun _ => i) a m := by
    by_contra! g
    simp [potential,Nat.eq_zero_of_le_zero g] at h
  obtain ⟨σ,_,f⟩ := witnesses (toss ω) (fun _ => i) a m
  exact ⟨σ 0,f 0 p⟩

abbrev Query (d : ℕ) := Site d ⊕ (Bool × Kind d)
abbrev Draw (d : ℕ) := Tape (Option (Site d)) (horizon d)

def bill {d : ℕ} (a : ℕ) (q : Query d) (ω : Draw d) :=
  match q with
  | .inl i => potential (progress (toss ω) (fun _ => some i) a (delay d))
  | .inr (b,w) => charge a (delay d) (len w) (fun j => some (loc b w j)) ω

def budget {d : ℕ} (ω : Draw d) :=
  ∑ a ∈ range (horizon d), ∑ q : Query d, bill a q ω

def bill_nonneg_stmt : Prop :=
  ∀ {d : ℕ} (a : ℕ) (q : Query d) (ω : Draw d), 0 ≤ bill a q ω

theorem bill_nonneg : bill_nonneg_stmt := by
  rintro d a (i|⟨b,w⟩) ω <;> simp only [bill,charge,potential] <;> positivity

def bill_bound_stmt : Prop :=
  ∀ {d : ℕ} (a : ℕ) (q : Query d),
    ∑ ω : Draw d, bill a q ω ≤ Fintype.card (Draw d)*(3/4:ℝ)^delay d

theorem bill_bound : bill_bound_stmt := by
  rintro d a (i|⟨b,w⟩)
  · exact decay (horizon d) (fun _ => some i) a (delay d)
  exact charge_bound (horizon d) a (delay d) (len w) (fun j => some (loc b w j))

def budget_bound_stmt : Prop :=
  ∀ d : ℕ, ∑ ω : Draw d, budget ω ≤
    (horizon d:ℝ)*Fintype.card (Query d) * (Fintype.card (Draw d)*(3/4:ℝ)^delay d)

theorem budget_bound : budget_bound_stmt := by
  intro d
  unfold budget
  rw [sum_comm,mul_assoc]
  have h : ∀ a ∈ range (horizon d), (∑ ω : Draw d, ∑ q : Query d, bill a q ω) ≤
      Fintype.card (Query d) * (Fintype.card (Draw d)*(3/4:ℝ)^delay d) := by
    intro a _
    rw [sum_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun q _ => bill_bound (d := d) a q)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum h

def budget_nonneg_stmt : Prop := ∀ {d : ℕ} (ω : Draw d), 0 ≤ budget ω

theorem budget_nonneg : budget_nonneg_stmt := by
  intro d ω
  exact sum_nonneg fun a _ => sum_nonneg fun q _ => bill_nonneg a q ω

def budget_schedule_stmt : Prop :=
  ∀ {d : ℕ} (ω : Draw d), budget ω < 1 →
    Schedule (d := d) (fun t i => toss ω t (some i))

theorem budget_schedule : budget_schedule_stmt := by
  intro d ω h
  have all : ∀ a < horizon d, ∀ q, bill a q ω < 1 := by
    intro a e q
    apply lt_of_le_of_lt _ h
    apply (single_le_sum (f := fun r => bill a r ω)
      (fun r _ => bill_nonneg a r ω) (mem_univ q)).trans
    exact single_le_sum (fun k _ => sum_nonneg (fun r _ => bill_nonneg k r ω)) (mem_range.mpr e)
  constructor
  · intro a k
    by_cases e : a < horizon d
    · exact single_hit ω a (delay d) (some k) (all a e (.inl k))
    exact ⟨a,le_rfl,by unfold delay; omega,by simp [toss,e]⟩
  intro b w a
  by_cases e : a < horizon d
  · exact enough ω a (delay d) (len w) (fun j => some (loc b w j)) (all a e (.inr (b,w)))
  refine ⟨fun j => a+j,fun _ _ hj => Nat.add_lt_add_left hj _,?_⟩
  intro j hj
  have k : ¬a+j < horizon d := by omega
  dsimp only
  exact ⟨by omega,by omega,by simp [toss,k]⟩

def small_factors_stmt : Prop :=
  ∀ d : ℕ, delay d ≤ 2^(d+12) ∧ span d+1 ≤ 2^(d+25) ∧ 5+6*d ≤ 2^(d+3)

theorem small_factors : small_factors_stmt := by
  intro d
  have h := Nat.lt_two_pow_self (n := d)
  unfold span delay
  rw [pow_add,pow_add (2:ℕ) d 25,pow_add (2:ℕ) d 3]
  norm_num
  omega

def query_size_stmt : Prop :=
  ∀ d : ℕ, horizon d * Fintype.card (Query d) * 2^d ≤ 2^(16*(d+64))

theorem query_size : query_size_stmt := by
  intro d
  obtain ⟨a,b,c⟩ := small_factors d
  have t : horizon d ≤ 2^(12+(d+12)+d) := by
    rw [pow_add,pow_add (2:ℕ) 12]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) a)
  have s : Fintype.card (Query d) ≤ 2^(1+(d+3)+(d+25)) := by
    simp only [Query,Site,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    rw [←Nat.mul_assoc,←Nat.mul_succ,pow_add,pow_add (2:ℕ) 1,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 ((kinds d).trans c)) b
  apply (Nat.mul_le_mul_right (2^d) (Nat.mul_le_mul t s)).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def schedule_error_stmt : Prop :=
  ∀ d : ℕ, (horizon d:ℝ)*Fintype.card (Query d)*(3/4:ℝ)^delay d ≤ 1/2^d

theorem schedule_error : schedule_error_stmt := by
  intro d
  have a : (horizon d:ℝ)*Fintype.card (Query d)*2^d ≤ 2^(16*(d+64)) :=
    by exact_mod_cast query_size d
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  apply (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ (3/4)^delay d)).trans
  rw [show delay d = 4*(16*(d+64)) by unfold delay; omega,pow_mul (3/4:ℝ),
    ←mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Finite-dimensional high probability bound, with an explicit discount. -/
def random_subsets_stmt : Prop :=
  ∀ {d : ℕ} (hd : 3 ≤ d), ∃ A : Network (Option (Site d)), Ordinary A ∧
    A.g.γ = 1-(1-(bits hd).r)/(4*((6*span d:ℕ)+1:ℝ)) ∧
    1-1/(2:ℝ)^d ≤ chance A (lowerCount d) (extendBy launchPolicy false)

theorem random_subsets : random_subsets_stmt := by
  intro d hd
  obtain ⟨A,g,e,f⟩ := scheduled_mdp hd
  refine ⟨A,g,e,?_⟩
  let π : Option (Site d) → Bool := extendBy launchPolicy false
  have per : ∀ ω : Draw d, 1 ≤ score A π (lowerCount d) (horizon d) ω + budget ω := by
    intro ω
    by_cases h : budget ω < 1
    · have l : lowerCount d ≤ changes (samplePlay A π ω) (horizon d) :=
        f (toss ω) (budget_schedule ω h)
      rw [score,Nat.sub_eq_zero_of_le l,chance]
      exact le_add_of_nonneg_right (budget_nonneg ω)
    exact le_add_of_nonneg_of_le (chance_range A _ _).1 (le_of_not_gt h)
  have s := sum_le_sum (s := univ) (fun ω _ => per ω)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib,
    stopped_average A π _ (horizon d) _ le_rfl] at s
  have p : (0:ℝ) < Fintype.card (Draw d) := by exact_mod_cast Fintype.card_pos
  have h := mul_le_mul_of_nonneg_left (schedule_error d) p.le
  apply le_of_mul_le_mul_left _ p
  change _ ≤ Fintype.card (Draw d) * chance A (lowerCount d) π
  linarith only [s,h,budget_bound d]

/-! ### Expected number of updates

The recursion for expected work is well-founded. At every nonempty
improvement the number of policies with strictly greater value drops. -/

def strict_gain_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) π ρ,
    ρ ∈ moves D π → D.value π < D.value ρ

theorem strict_gain : strict_gain_stmt := by
  intro S inst dec D π ρ e
  obtain ⟨ne,hi⟩ := (legal_moves D π ρ).mp e
  have h : D.value π ≤ D.value ρ := by
    obtain ⟨m,_,a⟩ := mem_image.mp (mem_erase.mp e).2
    rw [←a]
    exact gain D π m
  refine lt_of_le_not_ge h ?_
  intro bad
  apply ne
  funext i
  by_contra b
  have p := hi i b
  have g := fit_mono (D.legal i (ρ i)) h
  exact (not_lt_of_ge (bad i)) (p.trans_le (g.trans_eq (bellman D ρ i).symm))

open Classical in
def above {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π : S → Bool) :=
  univ.filter (fun ρ => D.value π < D.value ρ)

def rank_drop_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) π ρ, ρ ∈ moves D π →
    #(above D ρ) < #(above D π)

theorem rank_drop : rank_drop_stmt := by
  classical
  intro S inst dec D π ρ h
  have g := strict_gain D π ρ h
  apply card_lt_card
  constructor
  · intro τ f
    exact mem_filter.mpr ⟨mem_univ _,g.trans (mem_filter.mp f).2⟩
  intro bad
  have x := bad (show ρ ∈ above D π from mem_filter.mpr ⟨mem_univ _,g⟩)
  exact (lt_irrefl _) (mem_filter.mp x).2

def expected {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (π : S → Bool) : ℝ :=
  (∑ ρ ∈ (moves D π).attach, (1+expected D ρ.val)) / #(moves D π)
termination_by #(above D π)
decreasing_by exact rank_drop D π _ (Subtype.property _)

def expectation_eq_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) π,
    expected D π = (∑ ρ ∈ moves D π, (1+expected D ρ)) / #(moves D π)

theorem expectation_eq : expectation_eq_stmt := by
  intro S inst dec D π
  rw [expected,Finset.sum_attach (moves D π) (fun ρ => 1+expected D ρ)]

def expected_nonnegative_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) π, 0 ≤ expected D π

theorem expected_nonnegative : expected_nonnegative_stmt := by
  intro S inst dec D π
  suffices ∀ n : ℕ, ∀ σ, #(above D σ) ≤ n → 0 ≤ expected D σ from this _ π le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro σ g
    rw [expectation_eq D σ]
    exact div_nonneg (sum_nonneg (fun ρ e => add_nonneg zero_le_one
      (ih _ ((rank_drop D σ ρ e).trans_le g) ρ le_rfl))) (by positivity)

def expected_tail_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (D : Network S) (k : ℕ) π,
    k * chance D k π ≤ expected D π

theorem expected_tail : expected_tail_stmt := by
  intro S inst dec D k
  induction k with
  | zero => intro π; simpa using expected_nonnegative D π
  | succ k ih =>
    intro π
    rw [expectation_eq D π,chance,←mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro ρ _
    rw [Nat.cast_succ]
    linarith only [ih ρ,(chance_range D k ρ).2]

def family_bound_stmt : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∃ A : Network (Option (Site d)), Ordinary A ∧
    (2:ℝ)^d ≤ expected A (extendBy launchPolicy false)

theorem family_bound : family_bound_stmt := by
  intro d hd
  obtain ⟨A,o,_,h⟩ := random_subsets hd
  have g : 2^3 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
  have p : 2 ≤ (2:ℝ)^d := by exact_mod_cast (show 2 ≤ (2:ℕ)^d by omega)
  have b : 1/(2:ℝ)^d ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) p
  have c : 1/2 ≤ chance A (lowerCount d) (extendBy launchPolicy false) := by linarith only [h,b]
  have a : 1 ≤ delay d := by unfold delay; omega
  have f : 2*2^d ≤ lowerCount d := by
    apply le_trans _ (Nat.mul_le_mul_left (2^d-2) (show 4 ≤ 140*delay d by omega))
    omega
  have l : (2:ℝ)*2^d ≤ lowerCount d := by exact_mod_cast f
  refine ⟨A,o,le_trans ?_ (expected_tail A (lowerCount d) _)⟩
  linarith only [l,mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ lowerCount d by positivity)]

def quadratic_stmt : Prop :=
  ∀ d : ℕ, 3 ≤ d → Fintype.card (Option (Site d)) ≤ 400000000 * d^2

theorem quadratic : quadratic_stmt := by
  intro d hd
  apply (nodes d).trans
  have a : 2*(5+6*d) ≤ 16*d := by omega
  have b : span d ≤ 11000000*d := by unfold span delay; omega
  have e := Nat.mul_le_mul a b
  have p : 1 ≤ d*d := Nat.mul_pos (by omega) (by omega)
  nlinarith only [e,p]

/-- No power of the state count, with any constant, bounds the mean.
The two actions are Boolean, every transition row is stochastic, and
the recursion in expected averages distinct strict improvements. -/
def no_polynomial_stmt : Prop :=
  ∀ (C : ℝ) (k : ℕ), 0 ≤ C →
    ∃ (S : Type) (_inst : Fintype S) (_dec : DecidableEq S) (D : Network S) (π : S → Bool),
      Ordinary D ∧ C*(Fintype.card S:ℝ)^k < expected D π

theorem no_polynomial : no_polynomial_stmt := by
  intro C k h
  have t := tendsto_pow_const_div_const_pow_of_one_lt (2*k)
    (by norm_num : 1 < (2:ℝ))
  have s : Tendsto (fun d : ℕ => (C*400000000^k)*((d:ℝ)^(2*k)/2^d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using t.const_mul (C*400000000^k)
  obtain ⟨d,hd,a⟩ := ((eventually_ge_atTop (3:ℕ)).and (s.eventually (gt_mem_nhds zero_lt_one))).exists
  have b : C*400000000^k*((d:ℝ)^(2*k)/2^d) < 1 := a
  rw [←mul_div_assoc,div_lt_one (by positivity),pow_mul] at b
  obtain ⟨A,o,p⟩ := family_bound hd
  refine ⟨Option (Site d),inferInstance,inferInstance,A,extendBy launchPolicy false,o,?_⟩
  have u : (Fintype.card (Option (Site d)):ℝ) ≤ 400000000*(d:ℝ)^2 :=
    by exact_mod_cast quadratic d hd
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u k) h)
  rw [mul_pow,←mul_assoc]
  exact b.trans_le p

end

end RandomPI

-- Public statement comparisons and dependency reports.
example : RandomPI.advance_stmt := RandomPI.advance
#print axioms RandomPI.advance
example : RandomPI.head_eq_stmt := RandomPI.head_eq
#print axioms RandomPI.head_eq
example : RandomPI.thru_eq_stmt := RandomPI.thru_eq
#print axioms RandomPI.thru_eq
example : RandomPI.last_local_stmt := RandomPI.last_local
#print axioms RandomPI.last_local
example : RandomPI.end_cases_stmt := RandomPI.end_cases
#print axioms RandomPI.end_cases
example : RandomPI.tail_block_stmt := RandomPI.tail_block
#print axioms RandomPI.tail_block
example : RandomPI.hold_local_stmt := RandomPI.hold_local
#print axioms RandomPI.hold_local
example : RandomPI.hold_forward_stmt := RandomPI.hold_forward
#print axioms RandomPI.hold_forward
example : RandomPI.shield_step_stmt := RandomPI.shield_step
#print axioms RandomPI.shield_step
example : RandomPI.shield_stmt := RandomPI.shield
#print axioms RandomPI.shield
example : RandomPI.pay_length_stmt := RandomPI.pay_length
#print axioms RandomPI.pay_length
example : RandomPI.thru_step_stmt := RandomPI.thru_step
#print axioms RandomPI.thru_step
example : RandomPI.reset_at_stmt := RandomPI.reset_at
#print axioms RandomPI.reset_at
example : RandomPI.ordered_fill_stmt := RandomPI.ordered_fill
#print axioms RandomPI.ordered_fill
example : RandomPI.armed_chain_stmt := RandomPI.armed_chain
#print axioms RandomPI.armed_chain
example : RandomPI.armed_hold_stmt := RandomPI.armed_hold
#print axioms RandomPI.armed_hold
example : RandomPI.force_fwd_stmt := RandomPI.force_fwd
#print axioms RandomPI.force_fwd
example : RandomPI.force_back_stmt := RandomPI.force_back
#print axioms RandomPI.force_back
example : RandomPI.train_stmt := RandomPI.train
#print axioms RandomPI.train
example : RandomPI.launch_step_stmt := RandomPI.launch_step
#print axioms RandomPI.launch_step
example : RandomPI.launch_stmt := RandomPI.launch
#print axioms RandomPI.launch
example : RandomPI.final_local_stmt := RandomPI.final_local
#print axioms RandomPI.final_local
example : RandomPI.eta_pos_stmt := RandomPI.eta_pos
#print axioms RandomPI.eta_pos
example : RandomPI.blend_last_stmt := RandomPI.blend_last
#print axioms RandomPI.blend_last
example : RandomPI.blend_rise_stmt := RandomPI.blend_rise
#print axioms RandomPI.blend_rise
example : RandomPI.blend_fall_stmt := RandomPI.blend_fall
#print axioms RandomPI.blend_fall
example : RandomPI.blend_bound_stmt := RandomPI.blend_bound
#print axioms RandomPI.blend_bound
example : RandomPI.blend_low_stmt := RandomPI.blend_low
#print axioms RandomPI.blend_low
example : RandomPI.blend_start_stmt := RandomPI.blend_start
#print axioms RandomPI.blend_start
example : RandomPI.digit_slope_stmt := RandomPI.digit_slope
#print axioms RandomPI.digit_slope
example : RandomPI.digit_desc_stmt := RandomPI.digit_desc
#print axioms RandomPI.digit_desc
example : RandomPI.digit_pass_stmt := RandomPI.digit_pass
#print axioms RandomPI.digit_pass
example : RandomPI.pattern_write_stmt := RandomPI.pattern_write
#print axioms RandomPI.pattern_write
example : RandomPI.read_display_stmt := RandomPI.read_display
#print axioms RandomPI.read_display
example : RandomPI.loosen_stmt := RandomPI.loosen
#print axioms RandomPI.loosen
example : RandomPI.advance_pattern_stmt := RandomPI.advance_pattern
#print axioms RandomPI.advance_pattern
example : RandomPI.end_limit_stmt := RandomPI.end_limit
#print axioms RandomPI.end_limit
example : RandomPI.damp_stmt := RandomPI.damp
#print axioms RandomPI.damp
example : RandomPI.head_limit_stmt := RandomPI.head_limit
#print axioms RandomPI.head_limit
example : RandomPI.held_low_stmt := RandomPI.held_low
#print axioms RandomPI.held_low
example : RandomPI.quiet_side_stmt := RandomPI.quiet_side
#print axioms RandomPI.quiet_side
example : RandomPI.held_step_stmt := RandomPI.held_step
#print axioms RandomPI.held_step
example : RandomPI.cleared_hold_stmt := RandomPI.cleared_hold
#print axioms RandomPI.cleared_hold
example : RandomPI.open_nonneg_stmt := RandomPI.open_nonneg
#print axioms RandomPI.open_nonneg
example : RandomPI.open_pattern_stmt := RandomPI.open_pattern
#print axioms RandomPI.open_pattern
example : RandomPI.early_delta_stmt := RandomPI.early_delta
#print axioms RandomPI.early_delta
example : RandomPI.bridge_eval_stmt := RandomPI.bridge_eval
#print axioms RandomPI.bridge_eval
example : RandomPI.k_cut_stmt := RandomPI.k_cut
#print axioms RandomPI.k_cut
example : RandomPI.d_below_stmt := RandomPI.d_below
#print axioms RandomPI.d_below
example : RandomPI.root_ceiling_stmt := RandomPI.root_ceiling
#print axioms RandomPI.root_ceiling
example : RandomPI.window_limit_stmt := RandomPI.window_limit
#print axioms RandomPI.window_limit
example : RandomPI.window_quiet_stmt := RandomPI.window_quiet
#print axioms RandomPI.window_quiet
example : RandomPI.holder_stmt := RandomPI.holder
#print axioms RandomPI.holder
example : RandomPI.holder_ready_stmt := RandomPI.holder_ready
#print axioms RandomPI.holder_ready
example : RandomPI.early_bound_stmt := RandomPI.early_bound
#print axioms RandomPI.early_bound
example : RandomPI.initial_bridge_stmt := RandomPI.initial_bridge
#print axioms RandomPI.initial_bridge
example : RandomPI.previous_loss_stmt := RandomPI.previous_loss
#print axioms RandomPI.previous_loss
example : RandomPI.reset_cycle_stmt := RandomPI.reset_cycle
#print axioms RandomPI.reset_cycle
example : RandomPI.cycle_delay_stmt := RandomPI.cycle_delay
#print axioms RandomPI.cycle_delay
example : RandomPI.first_return_stmt := RandomPI.first_return
#print axioms RandomPI.first_return
example : RandomPI.writer_limits_stmt := RandomPI.writer_limits
#print axioms RandomPI.writer_limits
example : RandomPI.high_pulse_stmt := RandomPI.high_pulse
#print axioms RandomPI.high_pulse
example : RandomPI.pulse_d_stmt := RandomPI.pulse_d
#print axioms RandomPI.pulse_d
example : RandomPI.pulse_q_stmt := RandomPI.pulse_q
#print axioms RandomPI.pulse_q
example : RandomPI.pulse_v_stmt := RandomPI.pulse_v
#print axioms RandomPI.pulse_v
example : RandomPI.q_bound_stmt := RandomPI.q_bound
#print axioms RandomPI.q_bound
example : RandomPI.bridge_range_stmt := RandomPI.bridge_range
#print axioms RandomPI.bridge_range
example : RandomPI.bridge_late_stmt := RandomPI.bridge_late
#print axioms RandomPI.bridge_late
example : RandomPI.release_time_stmt := RandomPI.release_time
#print axioms RandomPI.release_time
example : RandomPI.bridge_paid_stmt := RandomPI.bridge_paid
#print axioms RandomPI.bridge_paid
example : RandomPI.early_z_stmt := RandomPI.early_z
#print axioms RandomPI.early_z
example : RandomPI.test_z_stmt := RandomPI.test_z
#print axioms RandomPI.test_z
example : RandomPI.training_z_stmt := RandomPI.training_z
#print axioms RandomPI.training_z
example : RandomPI.after_z_stmt := RandomPI.after_z
#print axioms RandomPI.after_z
example : RandomPI.late_z_stmt := RandomPI.late_z
#print axioms RandomPI.late_z
example : RandomPI.local_profile_stmt := RandomPI.local_profile
#print axioms RandomPI.local_profile
example : RandomPI.initially_low_stmt := RandomPI.initially_low
#print axioms RandomPI.initially_low
example : RandomPI.start_train_stmt := RandomPI.start_train
#print axioms RandomPI.start_train
example : RandomPI.test_one_stmt := RandomPI.test_one
#print axioms RandomPI.test_one
example : RandomPI.test_zero_stmt := RandomPI.test_zero
#print axioms RandomPI.test_zero
example : RandomPI.light_one_stmt := RandomPI.light_one
#print axioms RandomPI.light_one
example : RandomPI.light_zero_stmt := RandomPI.light_zero
#print axioms RandomPI.light_zero
example : RandomPI.written_stmt := RandomPI.written
#print axioms RandomPI.written
example : RandomPI.cycle_high_stmt := RandomPI.cycle_high
#print axioms RandomPI.cycle_high
example : RandomPI.cycle_closed_stmt := RandomPI.cycle_closed
#print axioms RandomPI.cycle_closed
example : RandomPI.increment_stmt := RandomPI.increment
#print axioms RandomPI.increment
example : RandomPI.many_updates_stmt := RandomPI.many_updates
#print axioms RandomPI.many_updates
example : RandomPI.counter_stmt := RandomPI.counter
#print axioms RandomPI.counter
example : RandomPI.carry_step_stmt := RandomPI.carry_step
#print axioms RandomPI.carry_step
example : RandomPI.next_digit_stmt := RandomPI.next_digit
#print axioms RandomPI.next_digit
example : RandomPI.binary_sum_stmt := RandomPI.binary_sum
#print axioms RandomPI.binary_sum
example : RandomPI.total_wt_stmt := RandomPI.total_wt
#print axioms RandomPI.total_wt
example : RandomPI.width_stmt := RandomPI.width
#print axioms RandomPI.width
example : RandomPI.wt_top_stmt := RandomPI.wt_top
#print axioms RandomPI.wt_top
example : RandomPI.root_eval_stmt := RandomPI.root_eval
#print axioms RandomPI.root_eval
example : RandomPI.clause_size_stmt := RandomPI.clause_size
#print axioms RandomPI.clause_size
example : RandomPI.clause_iff_stmt := RandomPI.clause_iff
#print axioms RandomPI.clause_iff
example : RandomPI.tile_range_stmt := RandomPI.tile_range
#print axioms RandomPI.tile_range
example : RandomPI.read_input_stmt := RandomPI.read_input
#print axioms RandomPI.read_input
example : RandomPI.tile_test_stmt := RandomPI.tile_test
#print axioms RandomPI.tile_test
example : RandomPI.maximum_test_stmt := RandomPI.maximum_test
#print axioms RandomPI.maximum_test
example : RandomPI.marked_prev_stmt := RandomPI.marked_prev
#print axioms RandomPI.marked_prev
example : RandomPI.comb_eval_stmt := RandomPI.comb_eval
#print axioms RandomPI.comb_eval
example : RandomPI.tree_cases_stmt := RandomPI.tree_cases
#print axioms RandomPI.tree_cases
example : RandomPI.tree_ready_stmt := RandomPI.tree_ready
#print axioms RandomPI.tree_ready
example : RandomPI.fit_sum_stmt := RandomPI.fit_sum
#print axioms RandomPI.fit_sum
example : RandomPI.fit_point_stmt := RandomPI.fit_point
#print axioms RandomPI.fit_point
example : RandomPI.fit_mono_stmt := RandomPI.fit_mono
#print axioms RandomPI.fit_mono
example : RandomPI.choose_scale_stmt := RandomPI.choose_scale
#print axioms RandomPI.choose_scale
example : RandomPI.fit_short_stmt := RandomPI.fit_short
#print axioms RandomPI.fit_short
example : RandomPI.fit_loss_stmt := RandomPI.fit_loss
#print axioms RandomPI.fit_loss
example : RandomPI.comparison_stmt := RandomPI.comparison
#print axioms RandomPI.comparison
example : RandomPI.evaluation_stmt := RandomPI.evaluation
#print axioms RandomPI.evaluation
example : RandomPI.bellman_stmt := RandomPI.bellman
#print axioms RandomPI.bellman
example : RandomPI.pivot_spec_stmt := RandomPI.pivot_spec
#print axioms RandomPI.pivot_spec
example : RandomPI.gain_stmt := RandomPI.gain
#print axioms RandomPI.gain
example : RandomPI.changes_mono_stmt := RandomPI.changes_mono
#print axioms RandomPI.changes_mono
example : RandomPI.run_rule_stmt := RandomPI.run_rule
#print axioms RandomPI.run_rule
example : RandomPI.run_mono_stmt := RandomPI.run_mono
#print axioms RandomPI.run_mono
example : RandomPI.marked_stmt := RandomPI.marked
#print axioms RandomPI.marked
example : RandomPI.prev_entry_stmt := RandomPI.prev_entry
#print axioms RandomPI.prev_entry
example : RandomPI.paid_stmt := RandomPI.paid
#print axioms RandomPI.paid
example : RandomPI.lists_fit_stmt := RandomPI.lists_fit
#print axioms RandomPI.lists_fit
example : RandomPI.earlier_stmt := RandomPI.earlier
#print axioms RandomPI.earlier
example : RandomPI.previous_stmt := RandomPI.previous
#print axioms RandomPI.previous
example : RandomPI.kinds_stmt := RandomPI.kinds
#print axioms RandomPI.kinds
example : RandomPI.nodes_stmt := RandomPI.nodes
#print axioms RandomPI.nodes
example : RandomPI.fit_mix_stmt := RandomPI.fit_mix
#print axioms RandomPI.fit_mix
example : RandomPI.fit_tree_stmt := RandomPI.fit_tree
#print axioms RandomPI.fit_tree
example : RandomPI.fit_weights_stmt := RandomPI.fit_weights
#print axioms RandomPI.fit_weights
example : RandomPI.fit_input_stmt := RandomPI.fit_input
#print axioms RandomPI.fit_input
example : RandomPI.fit_option_stmt := RandomPI.fit_option
#print axioms RandomPI.fit_option
example : RandomPI.fit_rows_stmt := RandomPI.fit_rows
#print axioms RandomPI.fit_rows
example : RandomPI.system_exists_stmt := RandomPI.system_exists
#print axioms RandomPI.system_exists
example : RandomPI.arm_in_stmt := RandomPI.arm_in
#print axioms RandomPI.arm_in
example : RandomPI.arm_local_stmt := RandomPI.arm_local
#print axioms RandomPI.arm_local
example : RandomPI.arm_out_stmt := RandomPI.arm_out
#print axioms RandomPI.arm_out
example : RandomPI.arm_start_stmt := RandomPI.arm_start
#print axioms RandomPI.arm_start
example : RandomPI.arm_fair_stmt := RandomPI.arm_fair
#print axioms RandomPI.arm_fair
example : RandomPI.arm_ordered_stmt := RandomPI.arm_ordered
#print axioms RandomPI.arm_ordered
example : RandomPI.comb_wired_stmt := RandomPI.comb_wired
#print axioms RandomPI.comb_wired
example : RandomPI.arm_rising_stmt := RandomPI.arm_rising
#print axioms RandomPI.arm_rising
example : RandomPI.ramps_stmt := RandomPI.ramps
#print axioms RandomPI.ramps
example : RandomPI.feeds_stmt := RandomPI.feeds
#print axioms RandomPI.feeds
example : RandomPI.wired_range_stmt := RandomPI.wired_range
#print axioms RandomPI.wired_range
example : RandomPI.wired_tree_stmt := RandomPI.wired_tree
#print axioms RandomPI.wired_tree
example : RandomPI.wired_stmt := RandomPI.wired
#print axioms RandomPI.wired
example : RandomPI.initial_word_stmt := RandomPI.initial_word
#print axioms RandomPI.initial_word
example : RandomPI.start_trial_stmt := RandomPI.start_trial
#print axioms RandomPI.start_trial
example : RandomPI.on_schedule_stmt := RandomPI.on_schedule
#print axioms RandomPI.on_schedule
example : RandomPI.stochastic_row_stmt := RandomPI.stochastic_row
#print axioms RandomPI.stochastic_row
example : RandomPI.flat_fit_stmt := RandomPI.flat_fit
#print axioms RandomPI.flat_fit
example : RandomPI.compile_discounted_stmt := RandomPI.compile_discounted
#print axioms RandomPI.compile_discounted
example : RandomPI.scaled_value_stmt := RandomPI.scaled_value
#print axioms RandomPI.scaled_value
example : RandomPI.step_sim_stmt := RandomPI.step_sim
#print axioms RandomPI.step_sim
example : RandomPI.play_sim_stmt := RandomPI.play_sim
#print axioms RandomPI.play_sim
example : RandomPI.subset_count_stmt := RandomPI.subset_count
#print axioms RandomPI.subset_count
example : RandomPI.scheduled_mdp_stmt := RandomPI.scheduled_mdp
#print axioms RandomPI.scheduled_mdp
example : RandomPI.toggle_twice_stmt := RandomPI.toggle_twice
#print axioms RandomPI.toggle_twice
example : RandomPI.toggle_match_stmt := RandomPI.toggle_match
#print axioms RandomPI.toggle_match
example : RandomPI.idle_available_stmt := RandomPI.idle_available
#print axioms RandomPI.idle_available
example : RandomPI.equal_fibres_stmt := RandomPI.equal_fibres
#print axioms RandomPI.equal_fibres
example : RandomPI.chance_range_stmt := RandomPI.chance_range
#print axioms RandomPI.chance_range
example : RandomPI.centred_stmt := RandomPI.centred
#print axioms RandomPI.centred
example : RandomPI.step_average_stmt := RandomPI.step_average
#print axioms RandomPI.step_average
example : RandomPI.legal_moves_stmt := RandomPI.legal_moves
#print axioms RandomPI.legal_moves
example : RandomPI.twice_stmt := RandomPI.twice
#print axioms RandomPI.twice
example : RandomPI.fresh_mask_stmt := RandomPI.fresh_mask
#print axioms RandomPI.fresh_mask
example : RandomPI.past_run_stmt := RandomPI.past_run
#print axioms RandomPI.past_run
example : RandomPI.stopped_average_stmt := RandomPI.stopped_average
#print axioms RandomPI.stopped_average
example : RandomPI.witnesses_stmt := RandomPI.witnesses
#print axioms RandomPI.witnesses
example : RandomPI.progress_before_stmt := RandomPI.progress_before
#print axioms RandomPI.progress_before
example : RandomPI.one_toss_stmt := RandomPI.one_toss
#print axioms RandomPI.one_toss
example : RandomPI.fresh_progress_stmt := RandomPI.fresh_progress
#print axioms RandomPI.fresh_progress
example : RandomPI.decay_stmt := RandomPI.decay
#print axioms RandomPI.decay
example : RandomPI.charge_bound_stmt := RandomPI.charge_bound
#print axioms RandomPI.charge_bound
example : RandomPI.enough_stmt := RandomPI.enough
#print axioms RandomPI.enough
example : RandomPI.single_hit_stmt := RandomPI.single_hit
#print axioms RandomPI.single_hit
example : RandomPI.bill_nonneg_stmt := RandomPI.bill_nonneg
#print axioms RandomPI.bill_nonneg
example : RandomPI.bill_bound_stmt := RandomPI.bill_bound
#print axioms RandomPI.bill_bound
example : RandomPI.budget_bound_stmt := RandomPI.budget_bound
#print axioms RandomPI.budget_bound
example : RandomPI.budget_nonneg_stmt := RandomPI.budget_nonneg
#print axioms RandomPI.budget_nonneg
example : RandomPI.budget_schedule_stmt := RandomPI.budget_schedule
#print axioms RandomPI.budget_schedule
example : RandomPI.small_factors_stmt := RandomPI.small_factors
#print axioms RandomPI.small_factors
example : RandomPI.query_size_stmt := RandomPI.query_size
#print axioms RandomPI.query_size
example : RandomPI.schedule_error_stmt := RandomPI.schedule_error
#print axioms RandomPI.schedule_error
example : RandomPI.random_subsets_stmt := RandomPI.random_subsets
#print axioms RandomPI.random_subsets
example : RandomPI.strict_gain_stmt := RandomPI.strict_gain
#print axioms RandomPI.strict_gain
example : RandomPI.rank_drop_stmt := RandomPI.rank_drop
#print axioms RandomPI.rank_drop
example : RandomPI.expectation_eq_stmt := RandomPI.expectation_eq
#print axioms RandomPI.expectation_eq
example : RandomPI.expected_nonnegative_stmt := RandomPI.expected_nonnegative
#print axioms RandomPI.expected_nonnegative
example : RandomPI.expected_tail_stmt := RandomPI.expected_tail
#print axioms RandomPI.expected_tail
example : RandomPI.family_bound_stmt := RandomPI.family_bound
#print axioms RandomPI.family_bound
example : RandomPI.quadratic_stmt := RandomPI.quadratic
#print axioms RandomPI.quadratic
example : RandomPI.no_polynomial_stmt := RandomPI.no_polynomial
#print axioms RandomPI.no_polynomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace FrontierRL.Ballot
noncomputable section

abbrev I := Fin 6
abbrev Table := I → I → Bool
abbrev Weight := (I → ℝ) × (I → I → ℝ)

inductive Block
  | anchor
  | guard (i k : I)
  | entry (i k : I)
  deriving DecidableEq

def idx : Block → ℕ
  | .anchor => 0
  | .guard i k => 1 + 6 * i.val + k.val
  | .entry i k => 37 + 6 * i.val + k.val

theorem idx_inj {b c : Block} (h : idx b = idx c) : b = c := by
  cases b <;> cases c <;> simp only [idx, Block.guard.injEq, Block.entry.injEq, Fin.ext_iff] at *
  all_goals omega

abbrev Alt := Block × Bool

def total (w : Weight) : ℝ := ∑ i, w.1 i

def form (w : Weight) : Block → ℝ
  | .anchor => total w
  | .guard i k => w.2 i k - w.1 i
  | .entry i k => w.2 i k

def score (w : Weight) (a : Alt) : ℝ :=
  16 * (idx a.1 : ℝ) * total w + if a.2 then form w a.1 else 0

theorem score_linear (w y : Weight) (r : ℝ) (a : Alt) :
    score (w + r • y) a = score w a + r * score y a := by
  have ht : total (w + r • y) = total w + r * total y := by
    simp [total, Finset.sum_add_distrib, Finset.mul_sum]
  have hf : form (w + r • y) a.1 = form w a.1 + r * form y a.1 := by
    cases a.1 <;> simp [form, ht]
    ring
  unfold score
  rw [ht, hf]
  split <;> ring

-- Orient each pair once, with the smaller block first across blocks.
inductive Cmp
  | inner (b : Block)
  | across (a b : Alt) (lt : idx a.1 < idx b.1)

def gap (w : Weight) : Cmp → ℝ
  | .inner b => form w b
  | .across a b _ => score w b - score w a

theorem all_pairs (a b : Alt) (h : a ≠ b) :
    ∃ c : Cmp, ∀ w, gap w c = score w b - score w a ∨ gap w c = score w a - score w b := by
  rcases lt_trichotomy (idx a.1) (idx b.1) with hlt | he | hgt
  · exact ⟨.across a b hlt, fun _ => Or.inl rfl⟩
  · obtain ⟨x, f⟩ := a
    obtain ⟨y, g⟩ := b
    have hh : x = y := idx_inj he
    subst y
    refine ⟨.inner x, fun w => ?_⟩
    cases f <;> cases g <;> simp_all [gap, score]
  · exact ⟨.across b a hgt, fun _ => Or.inr rfl⟩

def Regular (w : Weight) := ∀ c, gap w c ≠ 0
abbrev Vote := {w : Weight // Regular w}

theorem strict_scores (v : Vote) (a b : Alt) (h : a ≠ b) :
    score v.val a ≠ score v.val b := by
  obtain ⟨c, hc⟩ := all_pairs a b h
  have hf := v.property c
  intro eq
  rcases hc v.val with h1 | h1 <;> apply hf <;> rw [h1, eq, sub_self]

def bit (i k : I) : Cmp := .inner (.entry i k)

def Fixed : Cmp → Prop
  | .inner (.entry _ _) => False
  | _ => True

def sign (v : Vote) (c : Cmp) : ℤ := if 0 < gap v.val c then 1 else -1
def Standard (v : Vote) : Prop := ∀ c, Fixed c → sign v c = 1

theorem sign_positive (v : Vote) (c : Cmp) :
    sign v c = 1 ↔ 0 < gap v.val c := by
  simp [sign]

theorem sign_cases (v : Vote) (c : Cmp) : sign v c = 1 ∨ sign v c = -1 := by
  unfold sign
  split <;> simp

theorem complete_row (v : Vote) (h : Standard v) : ∃ i, ∀ k, sign v (bit i k) = 1 := by
  have ht : 0 < total v.val :=
    (sign_positive v (.inner .anchor)).mp (h _ (by trivial))
  obtain ⟨i, hi⟩ : ∃ i, 0 < v.val.1 i := by
    by_contra! hn
    exact ht.not_ge (Finset.sum_nonpos (fun i _ => hn i))
  refine ⟨i, fun k => (sign_positive v _).mpr ?_⟩
  have hx : 0 < v.val.2 i k - v.val.1 i :=
    (sign_positive v (.inner (.guard i k))).mp (h _ (by trivial))
  exact hi.trans (sub_pos.mp hx)

def model (m : Table) (p : I) : Weight :=
  (fun i => (if i = p then 13 else 0) - 2, fun i k => if m i k then 12 else -1)

theorem unit_total (m : Table) (p : I) : total (model m p) = 1 := by
  norm_num [total, model, Finset.sum_sub_distrib]

def Full (m : Table) (p : I) : Prop := ∀ k, m p k = true

theorem guard_positive (m : Table) (p : I) (h : Full m p) (i k : I) :
    0 < form (model m p) (.guard i k) := by
  by_cases he : i = p
  · subst i
    norm_num [form, model, h k]
  · cases hv : m i k <;> norm_num [form, model, he, hv]

theorem block_bounds (m : Table) (p : I) (hm : Full m p) (a : Alt) :
    16 * (idx a.1 : ℝ) - 1 ≤ score (model m p) a ∧
    score (model m p) a ≤ 16 * (idx a.1 : ℝ) + 14 := by
  simp only [score, unit_total, mul_one]
  have h : -1 ≤ form (model m p) a.1 ∧ form (model m p) a.1 ≤ 14 := by
    cases a.1 with
    | anchor => norm_num [form, unit_total]
    | guard i k =>
      by_cases he : i = p
      · subst i
        norm_num [form, model, hm k]
      · cases hv : m i k <;> norm_num [form, model, he, hv]
    | entry i k => cases hv : m i k <;> norm_num [form, model, hv]
  split <;> constructor <;> linarith

theorem across_positive (m : Table) (p : I) (hm : Full m p) (a b : Alt) (h : idx a.1 < idx b.1) :
    0 < gap (model m p) (.across a b h) := by
  have h' : (idx a.1 : ℝ) + 1 ≤ idx b.1 := by exact_mod_cast h
  simp only [gap]
  linarith [(block_bounds m p hm a).2, (block_bounds m p hm b).1]

theorem fixed_positive (m : Table) (p : I) (h : Full m p) (c : Cmp) (hc : Fixed c) :
    0 < gap (model m p) c := by
  cases c with
  | inner b =>
    cases b with
    | anchor => simp [gap, form, unit_total]
    | guard i k => exact guard_positive m p h i k
    | entry i k => exact False.elim hc
  | across a b lt => exact across_positive m p h a b lt

theorem fixed_character (c : Cmp) : Fixed c = (¬ ∃ i k, c = bit i k) := by
  apply propext
  constructor
  · intro h
    rintro ⟨i,k,rfl⟩
    exact h
  · intro hn
    cases c with
    | inner b =>
      cases b with
      | entry i k => exact False.elim (hn ⟨i,k,rfl⟩)
      | _ => trivial
    | across => trivial

theorem classified (c : Cmp) : Fixed c ∨ ∃ i k, c = bit i k := by
  rw [fixed_character]
  exact or_iff_not_imp_left.mpr (fun hn => not_not.mp hn)

def ballot (m : Table) (p : I) (h : Full m p) : Vote :=
  ⟨model m p, by
    intro c
    rcases classified c with hc | ⟨i, k, rfl⟩
    · exact (fixed_positive m p h c hc).ne'
    · cases hv : m i k <;> norm_num [gap, bit, form, model, hv]⟩

theorem standard_ballot (m : Table) (p : I) (h : Full m p) :
    Standard (ballot m p h) := by
  exact fun c hc => (sign_positive _ _).mpr (fixed_positive m p h c hc)

theorem ballot_bit (m : Table) (p : I) (h : Full m p) (i k : I) :
    sign (ballot m p h) (bit i k) = if m i k then 1 else -1 := by
  cases hv : m i k <;> norm_num [sign, ballot, bit, gap, form, model, hv]

def pureRow (i : I) : Vote :=
  ballot (fun r _ => decide (r = i)) i (fun _ => by simp)

theorem pure_standard (i : I) : Standard (pureRow i) := by
  exact standard_ballot _ _ _

theorem pure_bit (i r k : I) :
    sign (pureRow i) (bit r k) = if r = i then 1 else -1 := by
  simp [pureRow, ballot_bit]

theorem distinguish (i j : I) (e : sign (pureRow i) = sign (pureRow j)) : i = j := by
  have hh := congrFun e (bit i 0)
  by_contra hn
  simp [pure_bit, hn] at hh

theorem gap_neg (w : Weight) (c : Cmp) : gap (-w) c = -gap w c := by
  have ht : total (-w) = -total w := by simp [total]
  have hf (b : Block) : form (-w) b = -form w b := by
    cases b <;> simp [form, ht]
    ring
  have hs (a : Alt) : score (-w) a = -score w a := by
    unfold score
    rw [ht, hf]
    split <;> ring
  cases c with
  | inner b => exact hf b
  | across a b _ => simp only [gap, hs]; ring

def opposite (v : Vote) : Vote :=
  ⟨-v.val, by intro c; rw [gap_neg]; exact neg_ne_zero.mpr (v.property c)⟩

theorem flip_sign (v : Vote) (c : Cmp) : sign (opposite v) c = -sign v c := by
  have h := v.property c
  simp only [sign, opposite, gap_neg]
  split <;> split <;> norm_num
  · linarith
  · exact h (by linarith)

abbrev Profile := List Vote

def tally : Profile → Cmp → ℤ
  | [], _ => 0
  | v :: vs, c => sign v c + tally vs c

theorem tally_join (P Q : Profile) (c : Cmp) :
    tally (P ++ Q) c = tally P c + tally Q c := by
  induction P with
  | nil => simp [tally]
  | cons a P ih => simp [tally, ih, add_assoc]

theorem tally_bound (P : Profile) (c : Cmp) :
    -(P.length : ℤ) ≤ tally P c ∧ tally P c ≤ (P.length : ℤ) := by
  induction P with
  | nil => simp [tally]
  | cons a P ih =>
    simp only [List.length_cons, tally]
    rcases sign_cases a c with h | h <;> omega

def copies (P : Profile) : ℕ → Profile
  | 0 => []
  | n+1 => P ++ copies P n

theorem copies_size (P : Profile) (n : ℕ) : (copies P n).length = n * P.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem copies_tally (P : Profile) (n : ℕ) (c : Cmp) :
    tally (copies P n) c = (n : ℤ) * tally P c := by
  induction n with
  | zero => simp [copies, tally]
  | succ n ih =>
    rw [copies, tally_join, ih, Nat.cast_succ]
    ring

theorem copies_mem (P : Profile) (n : ℕ) (v : Vote) (h : v ∈ copies P n) : v ∈ P := by
  induction n with
  | zero => simp [copies] at h
  | succ n ih =>
    rw [copies, List.mem_append] at h
    exact h.elim id ih

def other (i : I) : I := if i = 0 then 1 else 0

theorem other_diff (i : I) : other i ≠ i := by
  by_cases h : i = 0
  · subst i
    decide
  · simp [other, h, Ne.symm h]

def positiveVote : Vote := ballot (fun _ _ => true) 0 (fun _ => rfl)
def exceptVote (i : I) : Vote :=
  ballot (fun r _ => decide (r ≠ i)) (other i) (fun _ => by simp [other_diff])

def boost (i : I) (n : ℕ) : Profile := copies [positiveVote, opposite (exceptVote i)] n

theorem boost_size (i : I) (n : ℕ) : (boost i n).length = n * 2 := by
  rw [boost, copies_size]
  rfl

theorem boost_fixed (i : I) (n : ℕ) (c : Cmp) (h : Fixed c) :
    tally (boost i n) c = 0 := by
  have ha : Standard positiveVote := standard_ballot _ _ _
  have hb : Standard (exceptVote i) := standard_ballot _ _ _
  simp [boost, copies_tally, tally, flip_sign, ha c h, hb c h]

theorem boost_bit (i : I) (n : ℕ) (r k : I) :
    tally (boost i n) (bit r k) = if r = i then 2 * (n : ℤ) else 0 := by
  by_cases he : r = i
  · subst r
    simp [boost, copies_tally, tally, flip_sign, positiveVote, exceptVote, ballot_bit,
      mul_comm]
  · simp [boost, copies_tally, tally, flip_sign, positiveVote, exceptVote, ballot_bit, he]

def Fits (P : Profile) : Prop := 0 < P.length ∧ P.length ≤ 273
def UniformSlice (P : Profile) : Prop := ∀ v ∈ P, Standard v

theorem tally_fixed (P : Profile) (h : UniformSlice P) (c : Cmp) (hc : Fixed c) :
    tally P c = (P.length : ℤ) := by
  induction P with
  | nil => simp [tally]
  | cons v P ih =>
    have hv := h v (by simp) c hc
    have hP : UniformSlice P := fun w hw => h w (by simp [hw])
    simp [tally, hv, ih hP, add_comm]

structure Rules (f : Profile → Vote) : Prop where
  pareto : ∀ P, Fits P → ∀ c z, (∀ v ∈ P, sign v c = z) → sign (f P) c = z
  majority : ∀ P, Fits P → ∀ v : Vote, (∀ c, 0 < sign v c * tally P c) → sign (f P) = sign v
  pool : ∀ P Q, Fits P → Fits Q → Fits (P ++ Q) → sign (f P) = sign (f Q) →
    sign (f (P ++ Q)) = sign (f P)

theorem unanimous_slice {f : Profile → Vote} (h : Rules f) (P : Profile) (hp : Fits P)
    (hs : UniformSlice P) : Standard (f P) := by
  intro c hc
  exact h.pareto P hp c 1 (fun v hv => hs v hv c hc)

theorem forces_row {f : Profile → Vote} (h : Rules f) (P : Profile) (hp : Fits P)
    (i : I) (hc : ∀ c, Fixed c → 0 < tally P c)
    (ha : ∀ k, 0 < tally P (bit i k))
    (hb : ∀ r, r ≠ i → ∀ k, tally P (bit r k) < 0) :
    sign (f P) = sign (pureRow i) := by
  apply h.majority P hp
  intro c
  rcases classified c with hf | ⟨r, k, rfl⟩
  · rw [pure_standard i c hf, one_mul]
    exact hc c hf
  · rw [pure_bit]
    by_cases he : r = i
    · subst r
      simpa using ha k
    · simpa [he] using hb r he k

theorem only_one {f : Profile → Vote} (h : Rules f) (P : Profile)
    (lo : 0 < P.length) (hi : P.length ≤ 78) (hs : UniformSlice P)
    (hn : ∀ i k, tally P (bit i k) ≤ -2) :
    ∃ i, sign (f P) = sign (pureRow i) := by
  have hp : Fits P := ⟨lo, by omega⟩
  have hs' := unanimous_slice h P hp hs
  obtain ⟨i, hi'⟩ := complete_row (f P) hs'
  let A := f P :: boost i P.length
  have sz : A.length = P.length * 2 + 1 := by simp [A, boost_size]
  have ha : Fits A := by unfold Fits; omega
  have ht : Fits (P ++ A) := by unfold Fits; rw [List.length_append]; omega
  have he : sign (f A) = sign (f P) := by
    apply h.majority A ha
    intro c
    simp only [A, tally]
    rcases classified c with hc | ⟨r, k, rfl⟩
    · simp [boost_fixed i _ c hc, hs' c hc]
    · rw [boost_bit]
      by_cases hri : r = i
      · subst r
        rw [if_pos (rfl : i = i), hi' k, one_mul]
        omega
      · rcases sign_cases (f P) (bit r k) with e | e <;> norm_num [hri, e]
  refine ⟨i, ?_⟩
  rw [← h.pool P A hp ha ht he.symm]
  apply forces_row h (P ++ A) ht i
  · intro c hc
    rw [tally_join, tally_fixed P hs c hc]
    simp only [A, tally, boost_fixed i _ c hc, hs' c hc]
    omega
  · intro k
    rw [tally_join]
    simp only [A, tally, hi' k, boost_bit]
    rw [if_true]
    have hl := tally_bound P (bit i k)
    omega
  · intro r hr k
    rw [tally_join]
    simp only [A, tally, boost_bit, if_neg hr, add_zero]
    have hneg := hn r k
    rcases sign_cases (f P) (bit r k) with e | e <;> omega

-- A sweep concatenates its lists in row order.
def sweep (g : I → Profile) : Profile :=
  g 0 ++ (g 1 ++ (g 2 ++ (g 3 ++ (g 4 ++ g 5))))

theorem sweep_size (g : I → Profile) : (sweep g).length = ∑ i, (g i).length := by
  simp [sweep, I, Fin.sum_univ_succ]

theorem sweep_tally (g : I → Profile) (c : Cmp) :
    tally (sweep g) c = ∑ i, tally (g i) c := by
  simp [sweep, I, Fin.sum_univ_succ, tally_join]

theorem sweep_mem (g : I → Profile) (v : Vote) (h : v ∈ sweep g) : ∃ i, v ∈ g i := by
  simp only [sweep, List.mem_append] at h
  rcases h with e | e | e | e | e | e
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩
  · exact ⟨2,e⟩
  · exact ⟨3,e⟩
  · exact ⟨4,e⟩
  · exact ⟨5,e⟩

def first : Profile := sweep fun r => copies [pureRow r] 13

theorem first_size : first.length = 78 := by
  norm_num [first, sweep_size, copies_size, I]

theorem first_slice : UniformSlice first := by
  intro v hv
  obtain ⟨r,hr⟩ := sweep_mem _ _ hv
  have hx := copies_mem _ _ _ hr
  rw [List.mem_singleton] at hx
  rw [hx]
  exact pure_standard r

theorem first_margin (i k : I) : tally first (bit i k) = -52 := by
  have hd (r : I) : tally (copies [pureRow r] 13) (bit i k) =
      (if r = i then (26 : ℤ) else 0) - 13 := by
    by_cases he : r = i
    · subst r
      norm_num [copies_tally, tally, pure_bit]
    · norm_num [copies_tally, tally, pure_bit, he, Ne.symm he]
  rw [first, sweep_tally]
  simp_rw [hd]
  norm_num [Finset.sum_sub_distrib, I]

def extra (r i k : I) : Vote :=
  ballot (fun a b => decide (a = r ∨ (a = i ∧ b ≠ k))) r (fun _ => by simp)

def group (i k r : I) : Profile :=
  if r = i then [] else copies [pureRow r] 5 ++ copies [extra r i k] 4

def second (i k : I) : Profile := sweep (group i k)

theorem second_size (i k : I) : (second i k).length = 45 := by
  have hd (r : I) : ((group i k r).length : ℤ) = 9 - if r = i then 9 else 0 := by
    by_cases he : r = i <;> norm_num [group, he, copies_size]
  suffices hh : ((second i k).length : ℤ) = 45 by omega
  rw [second, sweep_size, Nat.cast_sum]
  simp_rw [hd]
  norm_num [Finset.sum_sub_distrib, I]

theorem second_voter (i k : I) (v : Vote) (hv : v ∈ second i k) :
    Standard v ∧ sign v (bit i k) = -1 := by
  obtain ⟨r, hr⟩ := sweep_mem (group i k) v hv
  unfold group at hr
  split at hr
  · simp at hr
  next h =>
    rw [List.mem_append] at hr
    rcases hr with h1 | h2
    · have hx := copies_mem _ _ _ h1
      rw [List.mem_singleton] at hx
      rw [hx]
      exact ⟨pure_standard _, by simp [pure_bit, Ne.symm h]⟩
    · have hx := copies_mem _ _ _ h2
      rw [List.mem_singleton] at hx
      rw [hx]
      exact ⟨standard_ballot _ _ _, by simp [extra, ballot_bit, Ne.symm h]⟩

theorem second_margin_self (i k b : I) :
    tally (second i k) (bit i b) = if b = k then -45 else -5 := by
  let d : ℤ := if b = k then -9 else -1
  have hd (r : I) : tally (group i k r) (bit i b) = d - if r = i then d else 0 := by
    by_cases he : r = i
    · simp [group, he, tally]
    · by_cases hb : b = k <;>
        norm_num [group, he, tally_join, copies_tally, tally, pure_bit, extra,
          ballot_bit, Ne.symm he, hb, d]
  rw [second, sweep_tally]
  simp_rw [hd]
  by_cases hb : b = k <;> norm_num [Finset.sum_sub_distrib, I, d, hb]

theorem second_margin_other (i k a b : I) (h : a ≠ i) :
    tally (second i k) (bit a b) = -27 := by
  have hd (r : I) : tally (group i k r) (bit a b) =
      (if r = a then (18 : ℤ) else 0) - 9 + (if r = i then 9 else 0) := by
    by_cases he : r = i
    · subst r
      norm_num [group, tally, Ne.symm h]
    · by_cases hr : r = a
      · subst r
        norm_num [group, h, tally_join, copies_tally, tally, pure_bit, extra, ballot_bit]
      · norm_num [group, he, h, hr, Ne.symm hr, tally_join, copies_tally, tally, pure_bit,
          extra, ballot_bit]
  rw [second, sweep_tally]
  simp_rw [hd]
  norm_num [Finset.sum_sub_distrib, Finset.sum_add_distrib, I]

theorem second_outcome {f : Profile → Vote} (h : Rules f) (i k : I) :
    ∃ j, j ≠ i ∧ sign (f (second i k)) = sign (pureRow j) := by
  have hs := second_size i k
  have hu : UniformSlice (second i k) := fun v hv => (second_voter i k v hv).1
  have ht (a b : I) : tally (second i k) (bit a b) ≤ -2 := by
    by_cases he : a = i
    · subst a
      rw [second_margin_self]
      split <;> norm_num
    · rw [second_margin_other i k a b he]
      norm_num
  obtain ⟨j,hj⟩ := only_one h _ (by omega) (by omega) hu ht
  refine ⟨j, ?_, hj⟩
  intro he
  subst j
  have hv := h.pareto (second i k) (by unfold Fits; omega) (bit i k) (-1)
    (fun v hmem => (second_voter i k v hmem).2)
  simp [hj, pure_bit] at hv

theorem collision {f : Profile → Vote} (h : Rules f) (i : I) :
    ∃ j k l, j ≠ i ∧ k ≠ l ∧
      sign (f (second i k ++ second i l)) = sign (pureRow j) := by
  have hx : ∀ k, ∃ j, j ≠ i ∧ sign (f (second i k)) = sign (pureRow j) :=
    second_outcome h i
  let g (k : I) := Classical.choose (hx k)
  have good (k : I) : g k ≠ i ∧ sign (f (second i k)) = sign (pureRow (g k)) :=
    Classical.choose_spec (hx k)
  have hs : ∃ k l, g k = g l ∧ k ≠ l := by
    by_contra! hm
    have hin : Function.Injective g := fun k l he => hm k l he
    obtain ⟨k,hk⟩ := Finite.surjective_of_injective hin i
    exact (good k).1 hk
  obtain ⟨k,l,he,hkl⟩ := hs
  refine ⟨g k,k,l,(good k).1,hkl,?_⟩
  have h1 : Fits (second i k) := by norm_num [Fits, second_size]
  have h2 : Fits (second i l) := by norm_num [Fits, second_size]
  have h3 : Fits (second i k ++ second i l) := by norm_num [Fits, second_size]
  have hv : sign (f (second i k)) = sign (f (second i l)) := by
    rw [(good k).2, (good l).2, he]
  exact (h.pool _ _ h1 h2 h3 hv).trans (good k).2

def middle (i j : I) : Profile := pureRow i :: (boost i 25 ++ boost j 27)

theorem middle_size (i j : I) : (middle i j).length = 105 := by
  norm_num [middle, boost_size]

theorem middle_fixed (i j : I) (c : Cmp) (hf : Fixed c) :
    tally (middle i j) c = 1 := by
  simp [middle, tally, tally_join, boost_fixed _ _ _ hf, pure_standard i c hf]

theorem middle_bits (i j : I) (hne : j ≠ i) (a b : I) :
    tally (middle i j) (bit a b) = if a = i then 51 else if a = j then 53 else -1 := by
  by_cases he : a = i
  · subst a
    norm_num [middle, tally, tally_join, boost_bit, pure_bit, Ne.symm hne]
  · by_cases hg : a = j <;>
      norm_num [middle, tally, tally_join, boost_bit, pure_bit, he, hg, hne]

theorem left_majority {f : Profile → Vote} (h : Rules f) (i j : I) (hne : j ≠ i) :
    sign (f (first ++ middle i j)) = sign (pureRow j) := by
  apply forces_row h _ (by norm_num [Fits, first_size, middle_size]) j
  · intro c hc
    rw [tally_join, tally_fixed first first_slice c hc, first_size, middle_fixed _ _ _ hc]
    norm_num
  · intro k
    rw [tally_join, first_margin, middle_bits i j hne]
    norm_num [hne]
  · intro r hr k
    rw [tally_join, first_margin, middle_bits i j hne]
    by_cases he : r = i <;> norm_num [hr, he]

theorem right_majority {f : Profile → Vote} (h : Rules f) (i j k l : I)
    (hne : j ≠ i) (hkl : k ≠ l) :
    sign (f (middle i j ++ (second i k ++ second i l))) = sign (pureRow i) := by
  apply forces_row h _ (by norm_num [Fits, middle_size, second_size]) i
  · intro c hc
    have su (b : I) : UniformSlice (second i b) := fun v hv => (second_voter i b v hv).1
    rw [tally_join, tally_join, middle_fixed _ _ _ hc, tally_fixed _ (su k) c hc,
      tally_fixed _ (su l) c hc, second_size, second_size]
    norm_num
  · intro b
    rw [tally_join, tally_join, middle_bits i j hne, if_pos rfl, second_margin_self,
      second_margin_self]
    by_cases he : b = k
    · subst b
      norm_num [hkl]
    · rw [if_neg he]
      split <;> norm_num
  · intro a ha b
    rw [tally_join, tally_join, middle_bits i j hne, if_neg ha, second_margin_other _ _ _ _ ha,
      second_margin_other _ _ _ _ ha]
    split <;> norm_num

-- The two applications of pooling use literally the same ordered list.
theorem incompatibility (f : Profile → Vote) : ¬ Rules f := by
  intro h
  have hp : Fits first := by norm_num [Fits, first_size]
  obtain ⟨i,hi⟩ := only_one h first hp.1 (le_of_eq first_size) first_slice
    (by intro i k; rw [first_margin]; norm_num)
  obtain ⟨j,k,l,hji,hkl,hq⟩ := collision h i
  let C := middle i j
  let Q := second i k ++ second i l
  have hpc : Fits (first ++ C) := by norm_num [Fits, first_size, C, middle_size]
  have hq' : Fits Q := by norm_num [Fits, Q, second_size]
  have hcq : Fits (C ++ Q) := by norm_num [Fits, C, Q, middle_size, second_size]
  have ht : Fits (first ++ (C ++ Q)) := by
    norm_num [Fits, C, Q, first_size, middle_size, second_size]
  have hl : sign (f (first ++ C)) = sign (pureRow j) := left_majority h i j hji
  have hr : sign (f (C ++ Q)) = sign (pureRow i) := right_majority h i j k l hji hkl
  have h1 := (h.pool _ _ hp hcq ht (hi.trans hr.symm)).trans hi
  have h2 := (h.pool _ _ hpc hq' (by rw [List.append_assoc]; exact ht)
    (hl.trans hq.symm)).trans hl
  rw [List.append_assoc] at h2
  exact hji (distinguish j i (h2.symm.trans h1))

-- A different result holds for a strict first-place majority.
-- A and B carry fixed priority orders over candidates and feasible rankings.
def Leads {A : Type} [LinearOrder A] (w : A → ℕ) (a : A) : Prop :=
  (∀ b, w b ≤ w a) ∧ (∀ b, w b = w a → b ≤ a)

theorem leader_exists {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (p : A → ℕ) :
    ∃ a, Leads p a := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  let t := Finset.univ.filter (fun b => p b = p a)
  have ht : t.Nonempty := ⟨a, by simp [t]⟩
  refine ⟨t.max' ht, ?_⟩
  have he : p (t.max' ht) = p a := (Finset.mem_filter.mp (t.max'_mem ht)).2
  constructor
  · intro b
    rw [he]
    exact ha b (Finset.mem_univ _)
  · intro b hb
    exact t.le_max' b (by simp [t, hb, he])

def mode {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (p : A → ℕ) : A :=
  Classical.choose (leader_exists p)

theorem mode_leads {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (p : A → ℕ) :
    Leads p (mode p) := by
  exact Classical.choose_spec (leader_exists p)

theorem mode_pools {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (p q : A → ℕ)
    (e : mode p = mode q) : mode (p + q) = mode p := by
  have hp := mode_leads p
  have hq := mode_leads q
  rw [← e] at hq
  have h := mode_leads (p + q)
  have t := h.1 (mode p)
  have x := hp.1 (mode (p + q))
  have y := hq.1 (mode (p + q))
  simp only [Pi.add_apply] at t
  apply le_antisymm
  · exact hp.2 _ (by omega)
  · apply h.2
    simp only [Pi.add_apply]
    omega

def topCount {A B : Type} [LinearOrder A] [Fintype B] (top : B → A) (p : B → ℕ) (a : A) :=
  ∑ b, if top b = a then p b else 0

def restricted {A B : Type} [LinearOrder A] (top : B → A) (p : B → ℕ) (a : A) (b : B) : ℕ :=
  if top b = a then p b else 0

def select {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (top : B → A) (p : B → ℕ) : B :=
  mode (restricted top p (mode (topCount top p)))

theorem chosen_count {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (top : B → A) (p : B → ℕ) (hn : ∃ b, 0 < p b) :
    0 < p (select top p) ∧ top (select top p) = mode (topCount top p) := by
  obtain ⟨b,hb⟩ := hn
  let a := mode (topCount top p)
  have ht : 0 < topCount top p a := by
    apply lt_of_lt_of_le _ ((mode_leads (topCount top p)).1 (top b))
    have hle : (if top b = top b then p b else 0) ≤ topCount top p (top b) :=
      Finset.single_le_sum (f := fun r => if top r = top b then p r else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    simpa using lt_of_lt_of_le hb (by simpa using hle : p b ≤ topCount top p (top b))
  have hh : ∃ r, 0 < restricted top p a r := by
    by_contra! he
    have hz : topCount top p a = 0 :=
      Finset.sum_eq_zero (fun r _ => Nat.eq_zero_of_le_zero (he r))
    omega
  obtain ⟨r,hr⟩ := hh
  have hs : 0 < restricted top p a (select top p) :=
    lt_of_lt_of_le hr ((mode_leads (restricted top p a)).1 r)
  rw [restricted] at hs
  split at hs
  next e => exact ⟨hs,e⟩
  next => omega

theorem chosen_pareto {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (top : B → A) (p : B → ℕ) (hn : ∃ b, 0 < p b)
    (preference : B → Prop) (all : ∀ b, 0 < p b → preference b) :
    preference (select top p) := by
  exact all _ (chosen_count top p hn).1

theorem chosen_majority {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (top : B → A) (p : B → ℕ) (hn : ∃ b, 0 < p b)
    (a : A) (hmaj : (∑ b, p b) < 2 * topCount top p a) : top (select top p) = a := by
  rw [(chosen_count top p hn).2]
  let w := mode (topCount top p)
  by_contra h
  have hne : w ≠ a := h
  have hl : topCount top p a ≤ topCount top p w := (mode_leads _).1 _
  have hi : topCount top p a + topCount top p w ≤ ∑ b, p b := by
    unfold topCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    by_cases e : top b = w
    · simp [e,hne]
    · simp only [if_neg e, add_zero]
      split <;> omega
  omega

theorem chosen_pools {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (top : B → A) (p q : B → ℕ) (hp : ∃ b, 0 < p b)
    (hq : ∃ b, 0 < q b) (e : select top p = select top q) :
    select top (p + q) = select top p := by
  have hh : mode (topCount top p) = mode (topCount top q) := by
    rw [← (chosen_count top p hp).2, ← (chosen_count top q hq).2, e]
  have ha : topCount top (p + q) = topCount top p + topCount top q := by
    funext a
    simp only [topCount, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp
  have hr (a : A) : restricted top (p + q) a = restricted top p a + restricted top q a := by
    funext b
    simp only [restricted, Pi.add_apply]
    split <;> simp
  unfold select at e ⊢
  rw [← hh] at e
  rw [ha, mode_pools _ _ hh, hr]
  exact mode_pools _ _ e

end

-- Target comparisons and dependency checks.
example : ∀ {b c : Block} (_h : idx b = idx c), b = c := FrontierRL.Ballot.idx_inj
#print axioms FrontierRL.Ballot.idx_inj
example : ∀ (w y : Weight) (r : ℝ) (a : Alt), score (w + r • y) a = score w a + r * score y a := FrontierRL.Ballot.score_linear
#print axioms FrontierRL.Ballot.score_linear
example : ∀ (a b : Alt) (_h : a ≠ b), ∃ c : Cmp, ∀ w, gap w c = score w b - score w a ∨ gap w c = score w a - score w b := FrontierRL.Ballot.all_pairs
#print axioms FrontierRL.Ballot.all_pairs
example : ∀ (v : Vote) (a b : Alt) (_h : a ≠ b), score v.val a ≠ score v.val b := FrontierRL.Ballot.strict_scores
#print axioms FrontierRL.Ballot.strict_scores
example : ∀ (v : Vote) (c : Cmp), sign v c = 1 ↔ 0 < gap v.val c := FrontierRL.Ballot.sign_positive
#print axioms FrontierRL.Ballot.sign_positive
example : ∀ (v : Vote) (c : Cmp), sign v c = 1 ∨ sign v c = -1 := FrontierRL.Ballot.sign_cases
#print axioms FrontierRL.Ballot.sign_cases
example : ∀ (v : Vote) (_h : Standard v), ∃ i, ∀ k, sign v (bit i k) = 1 := FrontierRL.Ballot.complete_row
#print axioms FrontierRL.Ballot.complete_row
example : ∀ (m : Table) (p : I), total (model m p) = 1 := FrontierRL.Ballot.unit_total
#print axioms FrontierRL.Ballot.unit_total
example : ∀ (m : Table) (p : I) (_h : Full m p) (i k : I), 0 < form (model m p) (.guard i k) := FrontierRL.Ballot.guard_positive
#print axioms FrontierRL.Ballot.guard_positive
example : ∀ (m : Table) (p : I) (_hm : Full m p) (a : Alt), 16 * (idx a.1 : ℝ) - 1 ≤ score (model m p) a ∧ score (model m p) a ≤ 16 * (idx a.1 : ℝ) + 14 := FrontierRL.Ballot.block_bounds
#print axioms FrontierRL.Ballot.block_bounds
example : ∀ (m : Table) (p : I) (_hm : Full m p) (a b : Alt) (h : idx a.1 < idx b.1), 0 < gap (model m p) (.across a b h) := FrontierRL.Ballot.across_positive
#print axioms FrontierRL.Ballot.across_positive
example : ∀ (m : Table) (p : I) (_h : Full m p) (c : Cmp) (_hc : Fixed c), 0 < gap (model m p) c := FrontierRL.Ballot.fixed_positive
#print axioms FrontierRL.Ballot.fixed_positive
example : ∀ (c : Cmp), Fixed c = (¬ ∃ i k, c = bit i k) := FrontierRL.Ballot.fixed_character
#print axioms FrontierRL.Ballot.fixed_character
example : ∀ (c : Cmp), Fixed c ∨ ∃ i k, c = bit i k := FrontierRL.Ballot.classified
#print axioms FrontierRL.Ballot.classified
example : ∀ (m : Table) (p : I) (h : Full m p), Standard (ballot m p h) := FrontierRL.Ballot.standard_ballot
#print axioms FrontierRL.Ballot.standard_ballot
example : ∀ (m : Table) (p : I) (h : Full m p) (i k : I), sign (ballot m p h) (bit i k) = if m i k then 1 else -1 := FrontierRL.Ballot.ballot_bit
#print axioms FrontierRL.Ballot.ballot_bit
example : ∀ (i : I), Standard (pureRow i) := FrontierRL.Ballot.pure_standard
#print axioms FrontierRL.Ballot.pure_standard
example : ∀ (i r k : I), sign (pureRow i) (bit r k) = if r = i then 1 else -1 := FrontierRL.Ballot.pure_bit
#print axioms FrontierRL.Ballot.pure_bit
example : ∀ (i j : I) (_e : sign (pureRow i) = sign (pureRow j)), i = j := FrontierRL.Ballot.distinguish
#print axioms FrontierRL.Ballot.distinguish
example : ∀ (w : Weight) (c : Cmp), gap (-w) c = -gap w c := FrontierRL.Ballot.gap_neg
#print axioms FrontierRL.Ballot.gap_neg
example : ∀ (v : Vote) (c : Cmp), sign (opposite v) c = -sign v c := FrontierRL.Ballot.flip_sign
#print axioms FrontierRL.Ballot.flip_sign
example : ∀ (P Q : Profile) (c : Cmp), tally (P ++ Q) c = tally P c + tally Q c := FrontierRL.Ballot.tally_join
#print axioms FrontierRL.Ballot.tally_join
example : ∀ (P : Profile) (c : Cmp), -(P.length : ℤ) ≤ tally P c ∧ tally P c ≤ (P.length : ℤ) := FrontierRL.Ballot.tally_bound
#print axioms FrontierRL.Ballot.tally_bound
example : ∀ (P : Profile) (n : ℕ), (copies P n).length = n * P.length := FrontierRL.Ballot.copies_size
#print axioms FrontierRL.Ballot.copies_size
example : ∀ (P : Profile) (n : ℕ) (c : Cmp), tally (copies P n) c = (n : ℤ) * tally P c := FrontierRL.Ballot.copies_tally
#print axioms FrontierRL.Ballot.copies_tally
example : ∀ (P : Profile) (n : ℕ) (v : Vote) (_h : v ∈ copies P n), v ∈ P := FrontierRL.Ballot.copies_mem
#print axioms FrontierRL.Ballot.copies_mem
example : ∀ (i : I), other i ≠ i := FrontierRL.Ballot.other_diff
#print axioms FrontierRL.Ballot.other_diff
example : ∀ (i : I) (n : ℕ), (boost i n).length = n * 2 := FrontierRL.Ballot.boost_size
#print axioms FrontierRL.Ballot.boost_size
example : ∀ (i : I) (n : ℕ) (c : Cmp) (_h : Fixed c), tally (boost i n) c = 0 := FrontierRL.Ballot.boost_fixed
#print axioms FrontierRL.Ballot.boost_fixed
example : ∀ (i : I) (n : ℕ) (r k : I), tally (boost i n) (bit r k) = if r = i then 2 * (n : ℤ) else 0 := FrontierRL.Ballot.boost_bit
#print axioms FrontierRL.Ballot.boost_bit
example : ∀ (P : Profile) (_h : UniformSlice P) (c : Cmp) (_hc : Fixed c), tally P c = (P.length : ℤ) := FrontierRL.Ballot.tally_fixed
#print axioms FrontierRL.Ballot.tally_fixed
example : ∀ {f : Profile → Vote} (_h : Rules f) (P : Profile) (_hp : Fits P) (_hs : UniformSlice P), Standard (f P) := FrontierRL.Ballot.unanimous_slice
#print axioms FrontierRL.Ballot.unanimous_slice
example : ∀ {f : Profile → Vote} (_h : Rules f) (P : Profile) (_hp : Fits P) (i : I) (_hc : ∀ c, Fixed c → 0 < tally P c) (_ha : ∀ k, 0 < tally P (bit i k)) (_hb : ∀ r, r ≠ i → ∀ k, tally P (bit r k) < 0), sign (f P) = sign (pureRow i) := FrontierRL.Ballot.forces_row
#print axioms FrontierRL.Ballot.forces_row
example : ∀ {f : Profile → Vote} (_h : Rules f) (P : Profile) (_lo : 0 < P.length) (_hi : P.length ≤ 78) (_hs : UniformSlice P) (_hn : ∀ i k, tally P (bit i k) ≤ -2), ∃ i, sign (f P) = sign (pureRow i) := FrontierRL.Ballot.only_one
#print axioms FrontierRL.Ballot.only_one
example : ∀ (g : I → Profile), (sweep g).length = ∑ i, (g i).length := FrontierRL.Ballot.sweep_size
#print axioms FrontierRL.Ballot.sweep_size
example : ∀ (g : I → Profile) (c : Cmp), tally (sweep g) c = ∑ i, tally (g i) c := FrontierRL.Ballot.sweep_tally
#print axioms FrontierRL.Ballot.sweep_tally
example : ∀ (g : I → Profile) (v : Vote) (_h : v ∈ sweep g), ∃ i, v ∈ g i := FrontierRL.Ballot.sweep_mem
#print axioms FrontierRL.Ballot.sweep_mem
example : first.length = 78 := FrontierRL.Ballot.first_size
#print axioms FrontierRL.Ballot.first_size
example : UniformSlice first := FrontierRL.Ballot.first_slice
#print axioms FrontierRL.Ballot.first_slice
example : ∀ (i k : I), tally first (bit i k) = -52 := FrontierRL.Ballot.first_margin
#print axioms FrontierRL.Ballot.first_margin
example : ∀ (i k : I), (second i k).length = 45 := FrontierRL.Ballot.second_size
#print axioms FrontierRL.Ballot.second_size
example : ∀ (i k : I) (v : Vote) (_hv : v ∈ second i k), Standard v ∧ sign v (bit i k) = -1 := FrontierRL.Ballot.second_voter
#print axioms FrontierRL.Ballot.second_voter
example : ∀ (i k b : I), tally (second i k) (bit i b) = if b = k then -45 else -5 := FrontierRL.Ballot.second_margin_self
#print axioms FrontierRL.Ballot.second_margin_self
example : ∀ (i k a b : I) (_h : a ≠ i), tally (second i k) (bit a b) = -27 := FrontierRL.Ballot.second_margin_other
#print axioms FrontierRL.Ballot.second_margin_other
example : ∀ {f : Profile → Vote} (_h : Rules f) (i k : I), ∃ j, j ≠ i ∧ sign (f (second i k)) = sign (pureRow j) := FrontierRL.Ballot.second_outcome
#print axioms FrontierRL.Ballot.second_outcome
example : ∀ {f : Profile → Vote} (_h : Rules f) (i : I), ∃ j k l, j ≠ i ∧ k ≠ l ∧ sign (f (second i k ++ second i l)) = sign (pureRow j) := FrontierRL.Ballot.collision
#print axioms FrontierRL.Ballot.collision
example : ∀ (i j : I), (middle i j).length = 105 := FrontierRL.Ballot.middle_size
#print axioms FrontierRL.Ballot.middle_size
example : ∀ (i j : I) (c : Cmp) (_hf : Fixed c), tally (middle i j) c = 1 := FrontierRL.Ballot.middle_fixed
#print axioms FrontierRL.Ballot.middle_fixed
example : ∀ (i j : I) (_hne : j ≠ i) (a b : I), tally (middle i j) (bit a b) = if a = i then 51 else if a = j then 53 else -1 := FrontierRL.Ballot.middle_bits
#print axioms FrontierRL.Ballot.middle_bits
example : ∀ {f : Profile → Vote} (_h : Rules f) (i j : I) (_hne : j ≠ i), sign (f (first ++ middle i j)) = sign (pureRow j) := FrontierRL.Ballot.left_majority
#print axioms FrontierRL.Ballot.left_majority
example : ∀ {f : Profile → Vote} (_h : Rules f) (i j k l : I) (_hne : j ≠ i) (_hkl : k ≠ l), sign (f (middle i j ++ (second i k ++ second i l))) = sign (pureRow i) := FrontierRL.Ballot.right_majority
#print axioms FrontierRL.Ballot.right_majority
example : ∀ (f : Profile → Vote), ¬ Rules f := FrontierRL.Ballot.incompatibility
#print axioms FrontierRL.Ballot.incompatibility
example : ∀ {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (p : A → ℕ), ∃ a, Leads p a := FrontierRL.Ballot.leader_exists
#print axioms FrontierRL.Ballot.leader_exists
example : ∀ {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (p : A → ℕ), Leads p (mode p) := FrontierRL.Ballot.mode_leads
#print axioms FrontierRL.Ballot.mode_leads
example : ∀ {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (p q : A → ℕ) (_e : mode p = mode q), mode (p + q) = mode p := FrontierRL.Ballot.mode_pools
#print axioms FrontierRL.Ballot.mode_pools
example : ∀ {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (top : B → A) (p : B → ℕ) (_hn : ∃ b, 0 < p b), 0 < p (select top p) ∧ top (select top p) = mode (topCount top p) := FrontierRL.Ballot.chosen_count
#print axioms FrontierRL.Ballot.chosen_count
example : ∀ {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (top : B → A) (p : B → ℕ) (_hn : ∃ b, 0 < p b) (preference : B → Prop) (_all : ∀ b, 0 < p b → preference b), preference (select top p) := FrontierRL.Ballot.chosen_pareto
#print axioms FrontierRL.Ballot.chosen_pareto
example : ∀ {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (top : B → A) (p : B → ℕ) (_hn : ∃ b, 0 < p b) (a : A) (_hmaj : (∑ b, p b) < 2 * topCount top p a), top (select top p) = a := FrontierRL.Ballot.chosen_majority
#print axioms FrontierRL.Ballot.chosen_majority
example : ∀ {A B : Type} [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (top : B → A) (p q : B → ℕ) (_hp : ∃ b, 0 < p b) (_hq : ∃ b, 0 < q b) (_e : select top p = select top q), select top (p + q) = select top p := FrontierRL.Ballot.chosen_pools
#print axioms FrontierRL.Ballot.chosen_pools

end FrontierRL.Ballot

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-! Ordered state transformations for word POMDPs. The controller is a pair
of tables. The initial state is a separate argument shared by the class.
Matrix rows represent deterministic transitions with no assumption that
they commute, are invertible or have distinct rows. -/

open Finset
open scoped Classical

namespace WordControl
noncomputable section

abbrev Table (X Q : Type) := (X → Q → Q) × (Q → Bool)
abbrev Version (X Q : Type) := Finset (Table X Q)

def read {X Q : Type} (D : X → Q → Q) : List X → Q → Q
  | [], s => s
  | a::w, s => read D w (D a s)

def label {X Q : Type} (T : Table X Q) (s : Q) (w : List X) : Bool :=
  T.2 (read T.1 w s)

def read_append_stmt : Prop :=
  ∀ {X Q : Type} (D : X → Q → Q) (u v : List X) (s : Q),
    read D (u++v) s = read D v (read D u s)

lemma read_append : read_append_stmt := by
  intro X Q D u v s
  induction u generalizing s with
  | nil => rfl
  | cons x u ih => exact ih (D x s)

inductive Block (X : Type) where
  | empty
  | letter (x : X)
  | join (left right : Block X)

def word {X : Type} : Block X → List X
  | .empty => []
  | .letter a => [a]
  | .join u v => word u ++ word v

def scan {X Q : Type} (D : X → Q → Q) : Block X → Q → Q
  | .empty => id
  | .letter a => D a
  | .join u v => scan D v ∘ scan D u

def scan_exact_stmt : Prop :=
  ∀ {X Q : Type} (D : X → Q → Q) (b : Block X) (s : Q),
    scan D b s = read D (word b) s

lemma scan_exact : scan_exact_stmt := by
  intro X Q D b s
  induction b generalizing s with
  | empty => rfl
  | letter x => rfl
  | join u v hu hv =>
    rw [word, read_append, scan, Function.comp_apply, hu, hv]

def word_composition_stmt : Prop :=
  ∀ {X Q : Type} (D : X → Q → Q) (u v : List X),
  read D (u++v) = read D v ∘ read D u

theorem word_composition : word_composition_stmt := by
  intro X Q D u v
  exact funext (read_append D u v)

def scan_function_stmt : Prop :=
  ∀ {X Q : Type} (D : X → Q → Q) (b : Block X),
    scan D b = read D (word b)

theorem scan_function : scan_function_stmt := by
  intro X Q D b
  exact funext (scan_exact D b)

def hard {Q : Type} (f : Q → Q) : Matrix Q Q ℝ :=
  fun i j => if f i = j then 1 else 0

def hard_product_stmt : Prop :=
  ∀ {Q : Type} [Fintype Q] (f g : Q → Q),
    hard f * hard g = hard (g ∘ f)

theorem hard_product : hard_product_stmt := by
  intro Q _ f g
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
  · simp [hard]
  · intro k _ hk; simp [hard, Ne.symm hk]
  · intro h; exact False.elim (h (mem_univ _))

def matrixScan {X Q : Type} [Fintype Q] (D : X → Q → Q) : Block X → Matrix Q Q ℝ
  | .empty => hard id
  | .letter a => hard (D a)
  | .join u v => matrixScan D u * matrixScan D v

def exact_matrices_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (D : X → Q → Q) (b : Block X),
    matrixScan D b = hard (read D (word b))

theorem exact_matrices : exact_matrices_stmt := by
  intro X Q _ D b
  have he : matrixScan D b = hard (scan D b) := by
    induction b with
    | empty => rfl
    | letter => rfl
    | join u v hu hv => rw [matrixScan, hu, hv, hard_product]; rfl
  rw [he, scan_function D b]

def exact_belief_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (D : X → Q → Q) (b : Block X) (s i : Q),
    matrixScan D b s i = if read D (word b) s = i then 1 else 0

theorem exact_belief : exact_belief_stmt := by
  intro X Q _ D b s i
  rw [exact_matrices]
  rfl

def levels {X : Type} : Block X → ℕ
  | .empty => 0
  | .letter _ => 0
  | .join u v => max (levels u) (levels v) + 1

def balanced_stmt : Prop :=
  ∀ {X : Type} (k : ℕ) (w : List X), w.length ≤ 2^k →
    ∃ b : Block X, word b = w ∧ levels b ≤ k

theorem balanced : balanced_stmt := by
  intro X k
  induction k with
  | zero =>
    intro w hw
    cases w with
    | nil => exact ⟨.empty, rfl, le_rfl⟩
    | cons a w =>
      have he : w = [] := by simpa using hw
      subst w
      exact ⟨.letter a, rfl, le_rfl⟩
  | succ k ih =>
    intro w hw
    rw [pow_succ] at hw
    obtain ⟨l, hl, hl'⟩ := ih (w.take (2^k)) (by simp)
    obtain ⟨r, hr, hr'⟩ := ih (w.drop (2^k)) (by rw [List.length_drop]; omega)
    refine ⟨.join l r, ?_, ?_⟩
    · rw [word, hl, hr, List.take_append_drop]
    · exact Nat.succ_le_succ (max_le hl' hr')

def output {X Q : Type} [Fintype Q] (T : Table X Q) (s : Q) (b : Block X) : ℝ :=
  ∑ j, matrixScan T.1 b s j * (if T.2 j then 1 else 0)

def output_exact_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (T : Table X Q) (s : Q) (b : Block X),
    output T s b = if label T s (word b) then 1 else 0

theorem output_exact : output_exact_stmt := by
  intro X Q _ T s b
  unfold output
  rw [sum_eq_single (read T.1 (word b) s)]
  · rw [exact_belief]; simp [label]
  · intro j _ h; rw [exact_belief]; simp [Ne.symm h]
  · simp

def reward (bit action : Bool) : Bool := decide (bit = action)

def decode (action r : Bool) := if r then action else !action

def both_actions_stmt : Prop :=
  ∀ bit action : Bool, decode action (reward bit action) = bit

lemma both_actions : both_actions_stmt := by
  intro bit action
  cases bit <;> cases action <;> rfl

def reward_inverse_stmt : Prop :=
  ∀ action : Bool, (fun bit => decode action (reward bit action)) = id

theorem reward_inverse : reward_inverse_stmt := by
  intro action
  exact funext (fun bit => both_actions bit action)

def withBit {X Q : Type} (V : Version X Q) (s : Q) (w : List X) (b : Bool) :=
  V.filter (fun T => label T s w = b)

def observe {X Q : Type} (V : Version X Q) (s : Q) (w : List X)
    (action pay : Bool) : Version X Q :=
  withBit V s w (decode action pay)

def actual_update_stmt : Prop :=
  ∀ {X Q : Type} (T : Table X Q) (V : Version X Q) (s : Q) (w : List X) (a : Bool),
    T ∈ V →
    observe V s w a (reward (label T s w) a) = withBit V s w (label T s w) ∧
    T ∈ observe V s w a (reward (label T s w) a)

theorem actual_update : actual_update_stmt := by
  intro X Q T V s w a ht
  rw [observe, both_actions]
  exact ⟨rfl, mem_filter.mpr ⟨ht, rfl⟩⟩

def included_stmt : Prop :=
  ∀ {X Q : Type} (T : Table X Q) (V : Version X Q) (s : Q) (w : List X),
    T ∈ V → T ∈ withBit V s w (label T s w)

theorem included : included_stmt := by
  intro X Q T V s w ht
  exact mem_filter.mpr ⟨ht,rfl⟩

def proportion {X Q : Type} (V : Version X Q) (s : Q) (w : List X) : ℝ :=
  ((withBit V s w true).card : ℝ) / V.card

def prob_split_stmt : Prop :=
  ∀ {X Q : Type} (V : Version X Q) (s : Q) (w : List X), V.Nonempty →
  0 ≤ proportion V s w ∧ proportion V s w ≤ 1 ∧
  1-proportion V s w = ((withBit V s w false).card : ℝ)/V.card

theorem prob_split : prob_split_stmt := by
  intro X Q V s w hv
  have hc : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have hh : (withBit V s w true).card + (withBit V s w false).card = V.card := by
    simpa [withBit] using
      filter_card_add_filter_neg_card_eq_card (s := V) (fun T => label T s w = true)
  have hp : ((withBit V s w true).card : ℝ) + (withBit V s w false).card = V.card := by
    exact_mod_cast hh
  unfold proportion
  refine ⟨by positivity, (div_le_one hc).mpr ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) (withBit V s w false).card]
  · field_simp
    linarith

/-! Online play. A supply of words may adapt to all previous words, labels
and actions. The reveal flag specifies whether rejection is informative.
Under the original reward equation both actions are informative. -/

abbrev Past (X : Type) := List (List X × Bool × Bool)
abbrev Supply (X : Type) := Past X → List X

def mean (p n y : ℝ) := (1-p)*n+p*y

def miss (b : Bool) (p : ℝ) : ℝ := if b then 1-p else p

def episodes {X Q : Type} (T : Table X Q) (s : Q) (both : Bool)
    (coin : ℝ → ℝ) (supply : Supply X) : ℕ → Past X → Version X Q → ℝ
  | 0, _, _ => 0
  | k+1, h, V =>
    let w := supply h
    let b := label T s w
    let U := withBit V s w b
    let p := coin (proportion V s w)
    miss b p + mean p
      (episodes T s both coin supply k ((w,b,false)::h) (if both then U else V))
      (episodes T s both coin supply k ((w,b,true)::h) U)

def charge (both : Bool) (coin : ℝ → ℝ) (fee scale : ℝ) : Prop :=
  (∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ coin u ∧ coin u ≤ 1) ∧
  (∀ b u, 0 ≤ u → u ≤ 1 → 0 < (if b = true then u else 1-u) →
    miss b (coin u) ≤ fee + scale*(if both then 1 else coin u) *
      (-Real.log (if b then u else 1-u)))

def revealed_fraction_stmt : Prop :=
  ∀ {X Q : Type} (T : Table X Q) (V : Version X Q) (s : Q) (w : List X),
    T ∈ V →
    let b := label T s w
    let u := proportion V s w
    (if b then u else 1-u) = ((withBit V s w b).card : ℝ)/V.card

theorem revealed_fraction : revealed_fraction_stmt := by
  intro X Q T V s w ht
  dsimp only
  cases label T s w with
  | true => rfl
  | false => exact (prob_split V s w ⟨T,ht⟩).2.2

def charge_step_stmt : Prop :=
  ∀ {X Q : Type} (T : Table X Q) (V : Version X Q) (s : Q) (w : List X)
    (both : Bool) (coin : ℝ → ℝ) (f l : ℝ),
    T ∈ V → charge both coin f l →
    let b := label T s w
    let p := coin (proportion V s w)
    miss b p ≤ f + l*(if both then 1 else p)*
      (Real.log V.card - Real.log (withBit V s w b).card)

theorem charge_step : charge_step_stmt := by
  intro X Q T V s w both coin f l ht ha b p
  obtain ⟨hu, hu', _⟩ := prob_split V s w ⟨T,ht⟩
  have h1 : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr (show V.Nonempty from ⟨T,ht⟩)
  have h2 : 0 < ((withBit V s w b).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (withBit V s w b).Nonempty from ⟨T,included T V s w ht⟩)
  have he := revealed_fraction T V s w ht
  have hd : 0 < (if b then proportion V s w else 1-proportion V s w) := by
    rw [he]; exact div_pos h2 h1
  have hm := ha.2 b _ hu hu' hd
  rw [he, Real.log_div h2.ne' h1.ne', neg_sub] at hm
  exact hm

def mean_mono_stmt : Prop :=
  ∀ p x y a b : ℝ, 0 ≤ p → p ≤ 1 → x ≤ a → y ≤ b → mean p x y ≤ mean p a b

theorem mean_mono : mean_mono_stmt := by
  intro p x y a b hp hp' hx hy
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hy hp)

def total_charge_stmt : Prop :=
  ∀ {X Q : Type} (T : Table X Q) (s : Q) (both : Bool) (coin : ℝ → ℝ)
    (supply : Supply X) (f l : ℝ),
    0 ≤ l → charge both coin f l → ∀ (k : ℕ) h (V : Version X Q),
    T ∈ V → episodes T s both coin supply k h V ≤ k*f+l*Real.log V.card

theorem total_charge : total_charge_stmt := by
  intro X Q T s both coin supply f l hl ha k
  induction k with
  | zero =>
    intro h V ht
    have h1 : (1 : ℝ) ≤ V.card := by
      exact_mod_cast card_pos.mpr (show V.Nonempty from ⟨T,ht⟩)
    rw [episodes, Nat.cast_zero, zero_mul, zero_add]
    exact mul_nonneg hl (Real.log_nonneg h1)
  | succ k ih =>
    intro h V ht
    let w := supply h
    let b := label T s w
    let U := withBit V s w b
    have hm : T ∈ U := included T V s w ht
    have hn : T ∈ (if both then U else V) := by split <;> assumption
    obtain ⟨hu, hu', _⟩ := prob_split V s w ⟨T,ht⟩
    have hc := charge_step T V s w both coin f l ht ha
    obtain ⟨hp,hp'⟩ := ha.1 _ hu hu'
    rw [episodes, Nat.cast_succ]
    apply le_trans (add_le_add hc (mean_mono _ _ _ _ _ hp hp'
      (ih _ _ hn) (ih _ _ hm)))
    dsimp only [U,b,w,mean]
    cases both <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith

def reveal_charge_stmt : Prop := charge true id 0 1

theorem reveal_charge : reveal_charge_stmt := by
  constructor
  · intro u h k; exact ⟨h,k⟩
  intro b u _ _ h
  have hl := Real.log_le_sub_one_of_pos h
  cases b <;> simp [miss] at * <;> linarith

def tables (X Q : Type) [Fintype X] [Fintype Q] : Version X Q := univ

def entropy (X Q : Type) [Fintype X] [Fintype Q] : ℝ :=
  (Fintype.card X : ℝ) * Fintype.card Q * Real.log (Fintype.card Q) +
    Fintype.card Q * Real.log 2

def table_count_stmt : Prop :=
  ∀ (X Q : Type) [Fintype X] [Fintype Q],
    (tables X Q).card = (Fintype.card Q ^ Fintype.card Q)^Fintype.card X *
      2^Fintype.card Q

theorem table_count : table_count_stmt := by
  intro X Q _ _
  simp [tables, Table]

def table_entropy_stmt : Prop :=
  ∀ (X Q : Type) [Fintype X] [Fintype Q] (_ : Q),
    Real.log (tables X Q).card = entropy X Q

theorem table_entropy : table_entropy_stmt := by
  intro X Q _ _ s
  have hq : (0:ℝ) < Fintype.card Q := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨s⟩)
  rw [table_count, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  unfold entropy
  ring

def online_stmt : Prop :=
  ∀ {X Q : Type} [Fintype X] [Fintype Q] (T : Table X Q) (s : Q)
    (supply : Supply X) (k : ℕ),
    episodes T s true id supply k [] (tables X Q) ≤ entropy X Q

theorem online : online_stmt := by
  intro X Q _ _ T s supply k
  have ht : T ∈ tables X Q := mem_univ _
  have h := total_charge T s true id supply 0 1 zero_le_one reveal_charge k [] _ ht
  rw [table_entropy X Q s] at h
  simpa using h

def joint_stmt : Prop :=
  ∀ {X Q : Type} [Fintype X] [Fintype Q] (T : Table X Q) (s : Q),
    (∀ (d : ℕ) (w : List X), w.length ≤ 2^d →
      ∃ b : Block X, word b = w ∧ levels b ≤ d ∧
      (∀ i, matrixScan T.1 b s i = if read T.1 w s = i then 1 else 0) ∧
      output T s b = if label T s w then 1 else 0) ∧
    (∀ (supply : Supply X) (k : ℕ), episodes T s true id supply k [] (tables X Q) ≤
      (Fintype.card X : ℝ) * Fintype.card Q * Real.log (Fintype.card Q) +
        Fintype.card Q * Real.log 2)

theorem joint : joint_stmt := by
  intro X Q _ _ T s
  refine ⟨?_, online T s⟩
  intro d w hw
  obtain ⟨b, he, hb⟩ := balanced d w hw
  subst w
  exact ⟨b, rfl, hb, exact_belief T.1 b s, output_exact T s b⟩

def first_episode_stmt : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    miss false p + miss true p = 1 ∧ (1/2 ≤ miss false p ∨ 1/2 ≤ miss true p)

theorem first_episode : first_episode_stmt := by
  intro p _ _
  simp only [miss, Bool.false_eq_true, if_false, if_true]
  exact ⟨by ring, le_or_gt (1/2) p |>.imp id (fun h => by linarith)⟩

/-! One-sided observations. The exploratory draw is independent of two
draws with replacement from the finite version set. -/

def floorRate (l : ℝ) := 4/(l*Real.log l)
def pairRate (l u : ℝ) := floorRate l + (1-floorRate l)*u^2

def paired_probability_stmt : Prop :=
  ∀ {X Q : Type} (V : Version X Q) (s : Q) (w : List X) (l : ℝ), V.Nonempty →
    let pairs := V ×ˢ V
    let yes := pairs.filter (fun z => label z.1 s w = true ∧ label z.2 s w = true)
    pairRate l (proportion V s w) =
      floorRate l + (1-floorRate l) * ((yes.card : ℝ)/pairs.card)

theorem paired_probability : paired_probability_stmt := by
  intro X Q V s w l _ pairs yes
  have he : yes = (withBit V s w true) ×ˢ (withBit V s w true) := by
    ext p
    simp only [yes, pairs, withBit, mem_filter, mem_product]
    tauto
  rw [he, pairRate, card_product, show pairs = V ×ˢ V from rfl, card_product]
  simp only [proportion, div_mul_div_comm, Nat.cast_mul, pow_two]

def log_floor_stmt : Prop :=
  ∀ l : ℝ, 4 ≤ l → 2*Real.log 2 ≤ Real.log l ∧ 1 ≤ Real.log l

theorem log_floor : log_floor_stmt := by
  intro l hl
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
    (show (2:ℝ)^2 ≤ l by linarith)
  rw [Real.log_pow] at h
  norm_num at h
  have hb := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hb
  exact ⟨h,by linarith⟩

def floor_control_stmt : Prop :=
  ∀ l : ℝ, 4 ≤ l →
    0 < floorRate l ∧ floorRate l ≤ 1 ∧
    l*floorRate l*Real.log l = 4 ∧ 1 ≤ l^2*floorRate l

theorem floor_control : floor_control_stmt := by
  intro l hl
  have hp : 0 < l := by linarith
  have hg := (log_floor l hl).2
  have hg' : 0 < Real.log l := by linarith
  unfold floorRate
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith), ?_, ?_⟩
  · field_simp
  · field_simp
    linarith [Real.log_le_sub_one_of_pos hp]

def pair_control_stmt : Prop :=
  ∀ l u : ℝ, 4 ≤ l → 0 ≤ u → u ≤ 1 →
    0 ≤ pairRate l u ∧ pairRate l u ≤ 1 ∧
    floorRate l ≤ pairRate l u ∧ u^2 ≤ pairRate l u

theorem pair_control : pair_control_stmt := by
  intro l u hl hu hu'
  obtain ⟨hf,hf',_⟩ := floor_control l hl
  have hs : 0 ≤ 1-u^2 := by nlinarith
  unfold pairRate
  have h1 := mul_nonneg hf.le hs
  have h2 := mul_nonneg (sub_nonneg.mpr hf') hs
  have h3 := mul_nonneg (sub_nonneg.mpr hf') (sq_nonneg u)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def pair_negative_stmt : Prop :=
  ∀ l u : ℝ, 4 ≤ l → 0 ≤ u → u < 1 →
  pairRate l u ≤ floorRate l+l*pairRate l u*(-Real.log (1-u))

theorem pair_negative : pair_negative_stmt := by
  intro l u hl hu hu'
  have hp : 0 < l := by linarith
  obtain ⟨hf,_,_,he⟩ := floor_control l hl
  obtain ⟨hc,_,hf',_⟩ := pair_control l u hl hu hu'.le
  have hh : u ≤ -Real.log (1-u) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1-u by linarith)]
  have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le hc)
  by_cases h : 1 ≤ l*u
  · linarith [mul_le_mul_of_nonneg_left h hc]
  · have h1 : u ≤ l*floorRate l := by
      apply (mul_le_mul_iff_right₀ hp).mp
      linarith
    have h2 := mul_le_mul_of_nonneg_right (h1.trans
      (mul_le_mul_of_nonneg_left hf' hp.le)) hu
    have h3 : pairRate l u ≤ floorRate l + u^2 := by
      unfold pairRate
      linarith [mul_nonneg hf.le (sq_nonneg u)]
    linarith

def pair_positive_stmt : Prop :=
  ∀ l u : ℝ, 4 ≤ l → 0 < u → u ≤ 1 →
  1-pairRate l u ≤ l*pairRate l u*(-Real.log u)

theorem pair_positive : pair_positive_stmt := by
  intro l u hl hu hu'
  have hp : 0 < l := by linarith
  obtain ⟨hf,_,he,_⟩ := floor_control l hl
  obtain ⟨hc,_,hf',hs⟩ := pair_control l u hl hu.le hu'
  have hlog := neg_nonneg.mpr (Real.log_nonpos hu.le hu')
  by_cases h : 2 ≤ l*u^2
  · have hl' : 2 ≤ l*pairRate l u :=
      h.trans (mul_le_mul_of_nonneg_left hs hp.le)
    have h1 := Real.log_le_sub_one_of_pos (sq_pos_of_pos hu)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith [mul_le_mul_of_nonneg_right hl' hlog]
  · have h1 := Real.log_le_log (by positivity) (le_of_not_ge h)
    rw [Real.log_mul hp.ne' (by positivity), Real.log_pow] at h1
    norm_num at h1
    have h2 : Real.log l ≤ 4*(-Real.log u) := by linarith [(log_floor l hl).1]
    have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg hp.le hf.le)
    have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf' hp.le) hlog
    linarith

def paired_charge_stmt : Prop :=
  ∀ l : ℝ, 4 ≤ l → charge false (pairRate l) (floorRate l) l

theorem paired_charge : paired_charge_stmt := by
  intro l hl
  constructor
  · intro u hu hu'
    have h := pair_control l u hl hu hu'
    exact ⟨h.1,h.2.1⟩
  · intro b u hu hu' h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      exact pair_negative l u hl hu (sub_pos.mp h)
    | true =>
      simp only [if_true] at h
      exact (pair_positive l u hl h hu').trans (le_add_of_nonneg_left (floor_control l hl).1.le)

def active_charge_stmt : Prop :=
  ∀ {X Q : Type} [Fintype X] [Fintype Q] (T : Table X Q) (s : Q)
    (supply : Supply X) (k : ℕ) (l : ℝ), 4 ≤ l →
    episodes T s false (pairRate l) supply k [] (tables X Q) ≤
      k*floorRate l+l*entropy X Q

theorem active_charge : active_charge_stmt := by
  intro X Q _ _ T s supply k l hl
  rw [← table_entropy X Q s]
  exact total_charge T s false _ supply _ l (by linarith) (paired_charge l hl) k []
    (tables X Q) (mem_univ T)

def active_regret_stmt : Prop :=
  ∀ {X Q : Type} [Fintype X] [Fintype Q] (T : Table X Q) (s : Q)
    (supply : Supply X) (k : ℕ), 1 ≤ k →
    episodes T s false (pairRate (4*Real.sqrt k)) supply k [] (tables X Q) ≤
      (1+4*entropy X Q)*Real.sqrt k

theorem active_regret : active_regret_stmt := by
  intro X Q _ _ T s supply k hk
  let a := Real.sqrt (k : ℝ)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha : 1 ≤ a := by
    have hh := Real.sqrt_le_sqrt hk'
    simpa [a] using hh
  have ha' : 0 < a := by linarith
  have hl : 4 ≤ 4*a := by linarith
  have hg := (log_floor _ hl).2
  have hf : (k : ℝ)*floorRate (4*a) ≤ a := by
    unfold floorRate
    have hpos : 0 < Real.log (4*a) := by linarith
    have he : a^2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
    rw [← he, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg a)]
  apply (active_charge T s supply k _ hl).trans
  change _ ≤ (1+4*entropy X Q)*a
  linarith

/-! Finite coverage from an injective list of accesses. A single expansion
adds at least one state until all reachable states have been covered. -/

def ball {X Q R : Type} [Fintype R] (D : X → R → R) (a : Q → R) (k : ℕ) :=
  univ.filter (fun r => ∃ i w, List.length w ≤ k ∧ read D w (a i) = r)

def ball_mem_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype R] (D : X → R → R) (a : Q → R) (k : ℕ) (r : R),
  r ∈ ball D a k ↔ ∃ i w, List.length w ≤ k ∧ read D w (a i) = r

theorem ball_mem : ball_mem_stmt := by
  intro X Q R _ D a k r
  simp [ball]

def ball_mono_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype R] (D : X → R → R) (a : Q → R) (k : ℕ),
  ball D a k ⊆ ball D a (k+1)

theorem ball_mono : ball_mono_stmt := by
  intro X Q R _ D a k r hr
  obtain ⟨i,w,hw,he⟩ := (ball_mem D a k r).mp hr
  exact (ball_mem D a _ _).mpr ⟨i,w,hw.trans (Nat.le_succ _),he⟩

def advance_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype R] (D : X → R → R) (a : Q → R) (k : ℕ)
    (r : R) (x : X), r ∈ ball D a k → D x r ∈ ball D a (k+1)

theorem advance : advance_stmt := by
  intro X Q R _ D a k r x hr
  obtain ⟨i,w,hw,rfl⟩ := (ball_mem D a k r).mp hr
  apply (ball_mem D a _ _).mpr
  refine ⟨i,w++[x],by simp [hw],?_⟩
  rw [read_append]
  rfl

def stable_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype R] (D : X → R → R) (a : Q → R) (k : ℕ),
  ball D a (k+1) ⊆ ball D a k →
  ∀ (w : List X) (r : R), r ∈ ball D a k → read D w r ∈ ball D a k

theorem stable : stable_stmt := by
  intro X Q R _ D a k h w
  induction w with
  | nil => intro r hr; exact hr
  | cons x w ih =>
    intro r hr
    exact ih (D x r) (h (advance D a k r x hr))

def size_of_missing_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype Q] [Fintype R] (D : X → R → R) (a : Q → R),
  Function.Injective a → ∀ (k : ℕ) (i : Q) (w : List X),
  read D w (a i) ∉ ball D a k → Fintype.card Q + k ≤ (ball D a k).card

theorem size_of_missing : size_of_missing_stmt := by
  intro X Q R _ _ D a ha k
  induction k with
  | zero =>
    intro i w _
    have hs : univ.image a ⊆ ball D a 0 := by
      intro r hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact (ball_mem D a 0 _).mpr ⟨j,[],le_rfl,rfl⟩
    rw [Nat.add_zero, ← card_univ, ← card_image_of_injective _ ha]
    exact card_le_card hs
  | succ k ih =>
    intro i w h
    have hn := ball_mono D a k
    have hm := ih i w (fun hh => h (hn hh))
    have hl : (ball D a k).card < (ball D a (k+1)).card := by
      apply card_lt_card
      refine ⟨hn,?_⟩
      intro hu
      apply h
      apply hn
      exact stable D a k hu w (a i) ((ball_mem D a k _).mpr ⟨i,[],Nat.zero_le _,rfl⟩)
    omega

def finite_coverage_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype Q] [Fintype R] (D : X → R → R) (a : Q → R),
  Function.Injective a → ∀ k : ℕ, Fintype.card R ≤ Fintype.card Q + k →
  ∀ (i : Q) (w : List X), ∃ j v, List.length v ≤ k ∧ read D v (a j) = read D w (a i)

theorem finite_coverage : finite_coverage_stmt := by
  intro X Q R _ _ D a ha k hk i w
  apply (ball_mem D a k _).mp
  by_contra h
  have hm := size_of_missing D a ha k i w h
  have hl : (ball D a k).card < (univ : Finset R).card := by
    apply card_lt_card
    exact ⟨subset_univ _, fun hh => h (hh (mem_univ _))⟩
  rw [card_univ] at hl
  omega

def Separates {X Q : Type} (T : Table X Q) (W : Finset (List X)) : Prop :=
  ∀ i j : Q, (∀ e ∈ W, label T i e = label T j e) → i = j

def Aligned {X Q R : Type} (T : Table X Q) (U : Table X R)
    (W : Finset (List X)) (i : Q) (r : R) : Prop :=
  ∀ e ∈ W, label T i e = label U r e

def ordered_tests {X Q R : Type} (T : Table X Q) (U : Table X R)
    (W : Finset (List X)) (a : Q → R) (k : ℕ) : Prop :=
  ∀ i v, List.length v ≤ k+1 →
    Aligned T U W (read T.1 v i) (read U.1 v (a i))

def anchors_distinct_stmt : Prop :=
  ∀ {X Q R : Type} (T : Table X Q) (U : Table X R)
    (W : Finset (List X)) (a : Q → R) (k : ℕ), Separates T W →
  ordered_tests T U W a k → Function.Injective a

theorem anchors_distinct : anchors_distinct_stmt := by
  intro X Q R T U W a k hw ht i j he
  apply hw i j
  intro e h
  have hi : label T i e = label U (a i) e := ht i [] (Nat.zero_le _) e h
  have hj : label T j e = label U (a j) e := ht j [] (Nat.zero_le _) e h
  rw [hi, hj, he]

def all_rows_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype Q] [Fintype R] (T : Table X Q) (U : Table X R)
    (W : Finset (List X)) (a : Q → R) (k : ℕ), Separates T W →
  ordered_tests T U W a k → Fintype.card R ≤ Fintype.card Q + k →
  ∀ i w, Aligned T U W (read T.1 w i) (read U.1 w (a i))

theorem all_rows : all_rows_stmt := by
  intro X Q R _ _ T U W a k hw ht hk i w
  have hin := anchors_distinct T U W a k hw ht
  induction w using List.reverseRecOn with
  | nil => exact ht i [] (Nat.zero_le _)
  | append_singleton w x ih =>
    obtain ⟨j,v,hv,he⟩ := finite_coverage U.1 a hin k hk i w
    have hp := ht j v (hv.trans (Nat.le_succ _))
    rw [he] at hp
    have hi : read T.1 w i = read T.1 v j := by
      apply hw
      intro e h
      exact (ih e h).trans (hp e h).symm
    have hm := ht j (v++[x]) (by simp [hv])
    rw [read_append, read_append, he] at hm
    rw [read_append, read_append, hi]
    exact hm

def conformance_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype Q] [Fintype R] (T : Table X Q) (s : Q)
    (U : Table X R) (r : R) (A : Q → List X) (W : Finset (List X)) (k : ℕ),
  A s = [] → (∀ i, read T.1 (A i) s = i) → [] ∈ W → Separates T W →
  Fintype.card R ≤ Fintype.card Q + k →
  (∀ i v, List.length v ≤ k+1 → ∀ e ∈ W,
    label T s (A i ++ v ++ e) = label U r (A i ++ v ++ e)) →
  ∀ w : List X, label T s w = label U r w

theorem conformance : conformance_stmt := by
  intro X Q R _ _ T s U r A W k h0 ha he hw hk h w
  let a := fun i => read U.1 (A i) r
  have ht : ordered_tests T U W a k := by
    intro i v hv z hz
    have hp := h i v hv z hz
    unfold label at hp
    rw [read_append, read_append, read_append, read_append, ha] at hp
    exact hp
  have hs : a s = r := by dsimp [a]; rw [h0]; rfl
  have hp := all_rows T U W a k hw ht hk s w
  rw [hs] at hp
  exact hp [] he

/-! Construct a family of short distinguishing suffixes from the actual
automaton. A refinement adds one suffix and strictly increases the number
of distinct response rows. -/

def Minimal {X Q : Type} (T : Table X Q) : Prop :=
  ∀ i j, (∀ w, label T i w = label T j w) → i = j

def row {X Q : Type} (T : Table X Q) (W : Finset (List X)) (i : Q) (w : List X) :=
  if w ∈ W then label T i w else false

def rows {X Q : Type} [Fintype Q] (T : Table X Q) (W : Finset (List X)) :=
  univ.image (row T W)

def row_equal_stmt : Prop :=
  ∀ {X Q : Type} (T : Table X Q) (W : Finset (List X)) (i j : Q),
    row T W i = row T W j ↔ ∀ w ∈ W, label T i w = label T j w

theorem row_equal : row_equal_stmt := by
  intro X Q T W i j
  constructor
  · intro h w hw
    simpa [row, hw] using congrFun h w
  · intro h
    funext w
    by_cases hw : w ∈ W
    · simp [row, hw, h w hw]
    · simp [row, hw]

def refine_rows_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (T : Table X Q) (W : Finset (List X))
    (i j : Q) (e : List X), row T W i = row T W j → label T i e ≠ label T j e →
    (rows T W).card < (rows T (insert e W)).card

theorem refine_rows : refine_rows_stmt := by
  intro X Q _ T W i j e he hn
  let U := insert e W
  let cut := fun (f : List X → Bool) (v : List X) => if v ∈ W then f v else false
  have proj : ∀ s, cut (row T U s) = row T W s := by
    intro s
    funext w
    by_cases hw : w ∈ W
    · have hu : w ∈ U := mem_insert_of_mem hw
      simp [cut, row, hw, hu]
    · simp [cut, row, hw]
  have hsub : rows T W ⊆ (rows T U).image cut := by
    intro v hv
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ s),proj s⟩
  have hne : ((rows T U).image cut).card ≠ (rows T U).card := by
    intro h
    have hinj := card_image_iff.mp h
    have h1 : row T U i ∈ rows T U := mem_image_of_mem _ (mem_univ i)
    have h2 : row T U j ∈ rows T U := mem_image_of_mem _ (mem_univ j)
    have h3 : cut (row T U i) = cut (row T U j) := by rw [proj,proj,he]
    exact hn ((row_equal T U i j).mp (hinj h1 h2 h3) e (mem_insert_self _ _))
  exact lt_of_le_of_lt (card_le_card hsub) (lt_of_le_of_ne card_image_le hne)

def split_rows_stmt : Prop :=
  ∀ {X Q : Type} (T : Table X Q) (W : Finset (List X)), [] ∈ W →
    Minimal T → ¬ Separates T W →
    ∃ i j a v, v ∈ W ∧ row T W i = row T W j ∧ label T i (a::v) ≠ label T j (a::v)

theorem split_rows : split_rows_stmt := by
  intro X Q T W he hmin hfail
  by_contra! h
  have stableRow : ∀ (w : List X) (i j : Q), row T W i = row T W j →
      label T i w = label T j w := by
    intro w
    induction w with
    | nil =>
      intro i j hr
      exact (row_equal T W i j).mp hr [] he
    | cons a w ih =>
      intro i j hr
      apply ih (T.1 a i) (T.1 a j)
      apply (row_equal _ _ _ _).mpr
      intro v hv
      exact h i j a v hv hr
  apply hfail
  intro i j hpair
  exact hmin i j (fun w => stableRow w i j ((row_equal _ _ _ _).mpr hpair))

def Thin {X : Type} (W : Finset (List X)) : Prop :=
  ∀ j : ℕ, (W.filter (fun v => j ≤ v.length)).card ≤ W.card-j

def short_word_stmt : Prop :=
  ∀ {X : Type} (W : Finset (List X)) (w : List X),
    Thin W → w ∈ W → w.length < W.card

theorem short_word : short_word_stmt := by
  intro X W w ht hw
  have hp : 0 < (W.filter (fun v => w.length ≤ v.length)).card :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,le_rfl⟩⟩
  have h := ht w.length
  omega

def thin_insert_stmt : Prop :=
  ∀ {X : Type} (W : Finset (List X)) (e : List X),
    Thin W → e ∉ W → e.length ≤ W.card → Thin (insert e W)

theorem thin_insert : thin_insert_stmt := by
  intro X W e h hn hl j
  have hm := h j
  rw [card_insert_of_notMem hn, filter_insert]
  split_ifs with he
  · have hs := card_insert_le e (W.filter (fun v => j ≤ v.length))
    omega
  · omega

def second_row_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (T : Table X Q), Minimal T → 1 < Fintype.card Q →
  1 < (rows T {[]}).card

theorem second_row : second_row_stmt := by
  intro X Q _ T hmin hq
  have hn : ∃ i j, T.2 i ≠ T.2 j := by
    by_contra! h
    rw [← card_univ] at hq
    obtain ⟨i,_,j,_,hne⟩ := one_lt_card.mp hq
    exact hne (hmin i j (fun w => h _ _))
  obtain ⟨i,j,hne⟩ := hn
  apply one_lt_card.mpr
  refine ⟨row T {[]} i, mem_image_of_mem _ (mem_univ _), row T {[]} j,
    mem_image_of_mem _ (mem_univ _), ?_⟩
  intro he
  exact hne ((row_equal _ _ _ _).mp he [] (mem_singleton_self _))

def finish_suffixes_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (T : Table X Q), Minimal T →
  ∀ (fuel : ℕ) (W : Finset (List X)),
    [] ∈ W → Thin W → W.card < (rows T W).card →
    Fintype.card Q ≤ (rows T W).card + fuel →
    ∃ E : Finset (List X), [] ∈ E ∧ Thin E ∧ E.card < Fintype.card Q ∧ Separates T E

theorem finish_suffixes : finish_suffixes_stmt := by
  intro X Q _ T hmin
  have bound : ∀ U, (rows T U).card ≤ Fintype.card Q := by
    intro U
    rw [← card_univ]
    exact card_image_le
  intro fuel
  induction fuel with
  | zero =>
    intro W he ht hr hf
    refine ⟨W,he,ht,hr.trans_le (bound W),?_⟩
    by_contra hn
    obtain ⟨i,j,a,v,_,h1,h2⟩ := split_rows T W he hmin hn
    have ha := refine_rows T W i j (a::v) h1 h2
    have hb := bound (insert (a::v) W)
    omega
  | succ n ih =>
    intro W he ht hr hf
    by_cases hsep : Separates T W
    · exact ⟨W,he,ht,hr.trans_le (bound W),hsep⟩
    obtain ⟨i,j,a,v,hv,h1,h2⟩ := split_rows T W he hmin hsep
    have ha := refine_rows T W i j (a::v) h1 h2
    have hn : a::v ∉ W := fun h => h2 ((row_equal _ _ _ _).mp h1 _ h)
    have hl : (a::v).length ≤ W.card := short_word W v ht hv
    apply ih (insert (a::v) W) (mem_insert_of_mem he) (thin_insert W _ ht hn hl)
    · rw [card_insert_of_notMem hn]; omega
    · omega

def short_suffixes_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (T : Table X Q), Minimal T → 1 < Fintype.card Q →
    ∃ W : Finset (List X), [] ∈ W ∧ Thin W ∧ W.card < Fintype.card Q ∧ Separates T W

theorem short_suffixes : short_suffixes_stmt := by
  intro X Q _ T hm hq
  apply finish_suffixes T hm (Fintype.card Q) {[]} (mem_singleton_self _)
  · intro j
    cases j <;> simp
  · rw [card_singleton]; exact second_row T hm hq
  · omega

def Accessible {X Q : Type} (T : Table X Q) (s : Q) :=
  ∀ i, ∃ w, read T.1 w s = i

def Shortest {X Q : Type} (T : Table X Q) (s : Q) (A : Q → List X) :=
  (∀ i, read T.1 (A i) s = i) ∧
  (∀ i w, read T.1 w s = i → (A i).length ≤ w.length)

def pick_shortest_stmt : Prop :=
  ∀ {X Q : Type} (T : Table X Q) (s : Q), Accessible T s →
    ∃ A, Shortest T s A ∧ A s = []

theorem pick_shortest : pick_shortest_stmt := by
  intro X Q T s h
  have hp : ∀ i, ∃ n : ℕ, ∃ w, read T.1 w s = i ∧ w.length = n := by
    intro i
    obtain ⟨w,he⟩ := h i
    exact ⟨w.length,w,he,rfl⟩
  have hw := fun i => Nat.find_spec (hp i)
  choose A hA using hw
  have hs : ∀ i w, read T.1 w s = i → (A i).length ≤ w.length := by
    intro i w he
    rw [(hA i).2]
    exact Nat.find_min' (hp i) ⟨w,he,rfl⟩
  refine ⟨A,⟨fun i => (hA i).1,hs⟩,?_⟩
  simpa using hs s [] rfl

def few_long_accesses_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (T : Table X Q) (s : Q) (A : Q → List X),
    Shortest T s A → ∀ j : ℕ,
    (univ.filter (fun i => j ≤ (A i).length)).card ≤ Fintype.card Q-j

theorem few_long_accesses : few_long_accesses_stmt := by
  intro X Q _ T s A ha j
  cases j with
  | zero => simp
  | succ j =>
    let a := fun _ : Unit => s
    let L := univ.filter (fun i => j+1 ≤ (A i).length)
    have hd : Disjoint L (ball T.1 a j) := by
      apply disjoint_left.mpr
      intro i hi hb
      have hl := (mem_filter.mp hi).2
      obtain ⟨u,w,hw,he⟩ := (ball_mem _ _ _ _).mp hb
      have hm := ha.2 i w he
      omega
    by_cases hn : L.Nonempty
    · obtain ⟨i,hi⟩ := hn
      have hm : read T.1 (A i) (a ()) ∉ ball T.1 a j := by
        change read T.1 (A i) s ∉ _
        rw [ha.1 i]
        exact fun h => disjoint_left.mp hd hi h
      have hh := size_of_missing T.1 a (fun _ _ _ => Subsingleton.elim _ _) j () (A i) hm
      rw [Fintype.card_unit] at hh
      have he := card_le_univ (L ∪ ball T.1 a j)
      rw [card_union_of_disjoint hd] at he
      change L.card ≤ _
      omega
    · change L.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      exact Nat.zero_le _

def short_access_stmt : Prop :=
  ∀ {X Q : Type} [Fintype Q] (T : Table X Q) (s : Q) (A : Q → List X),
  Shortest T s A → ∀ i, (A i).length < Fintype.card Q

theorem short_access : short_access_stmt := by
  intro X Q _ T s A ha i
  have hh := few_long_accesses T s A ha (A i).length
  have hp : 0 < (univ.filter (fun j => (A i).length ≤ (A j).length)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  omega

def complete_length_test_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype Q] [Fintype R] (T : Table X Q) (s : Q) (U : Table X R)
    (r : R) (q : ℕ), Accessible T s → Minimal T →
    1 < Fintype.card Q → Fintype.card Q ≤ q → Fintype.card R ≤ q →
    (∀ w : List X, w.length ≤ q+Fintype.card Q-2 → label T s w = label U r w) →
    ∀ w : List X, label T s w = label U r w

theorem complete_length_test : complete_length_test_stmt := by
  intro X Q R _ _ T s U r q ha hm hq hq' hr h
  obtain ⟨A,hA,h0⟩ := pick_shortest T s ha
  obtain ⟨W,he,ht,hc,hw⟩ := short_suffixes T hm hq
  apply conformance T s U r A W (q-Fintype.card Q) h0 hA.1 he hw (by omega)
  intro i v hv e he'
  apply h
  have h1 := short_access T s A hA i
  have h2 := short_word W e ht he'
  rw [List.length_append, List.length_append]
  omega

/-! A pair of n+2 state machines whose first possible distinguishing
length is exactly 2(n+1). True increments a run, false resets it. -/

def update (n : ℕ) (second x : Bool) (i : Fin (n+2)) : Fin (n+2) :=
  if x then
    if h : i.val < n+1 then ⟨i.val+1, by omega⟩
    else if second then 1 else 0
  else 0

def witness (n : ℕ) (second : Bool) : Table Bool (Fin (n+2)) :=
  (update n second, fun i => decide (i.val = n+1))

def trailing (w : List Bool) : ℕ :=
  w.foldl (fun j x => if x then j+1 else 0) 0

def tail_letter_stmt : Prop :=
  ∀ (w : List Bool) (x : Bool), trailing (w++[x]) = if x then trailing w+1 else 0

theorem tail_letter : tail_letter_stmt := by
  intro w x
  unfold trailing
  rw [List.foldl_append]
  rfl

def run_length_stmt : Prop := ∀ w : List Bool, trailing w ≤ w.length

theorem run_length : run_length_stmt := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w x ih =>
    rw [tail_letter,List.length_append,List.length_singleton]
    split_ifs <;> omega

def run_formula (n : ℕ) (second : Bool) (j : ℕ) :=
  if j ≤ n+1 then j else if second then j-(n+1) else j-(n+2)

def run_step_stmt : Prop :=
  ∀ (n : ℕ) (second : Bool) (j : ℕ) (i : Fin (n+2)),
    j < 2*(n+1) → i.val = run_formula n second j →
    (update n second true i).val = run_formula n second (j+1)

theorem run_step : run_step_stmt := by
  intro n second j i hj hi
  have he : (1 : Fin (n+2)).val = 1 := Fin.val_one n
  cases second <;> simp only [run_formula,update,if_true, Bool.false_eq_true, if_false] at hi ⊢
  all_goals
    split_ifs at hi ⊢ <;> simp only [Fin.val_zero,he] <;> omega

def run_state_stmt : Prop :=
  ∀ (n : ℕ) (second : Bool) (w : List Bool), w.length ≤ 2*(n+1) →
    (read (update n second) w 0).val = run_formula n second (trailing w)

theorem run_state : run_state_stmt := by
  intro n second w
  induction w using List.reverseRecOn with
  | nil => simp [trailing,read,run_formula]
  | append_singleton w x ih =>
    intro h
    rw [List.length_append, List.length_singleton] at h
    rw [tail_letter, read_append]
    cases x with
    | false => simp [read,update,run_formula]
    | true =>
      have hn := run_length w
      exact run_step n second _ _ (by omega : trailing w < 2*(n+1)) (ih (by omega))

def before_threshold_stmt : Prop :=
  ∀ (n : ℕ) (w : List Bool), w.length < 2*(n+1) →
    label (witness n false) 0 w = label (witness n true) 0 w

theorem before_threshold : before_threshold_stmt := by
  intro n w hw
  have hh := run_length w
  simp only [label, witness, run_state n false w hw.le, run_state n true w hw.le]
  have he : run_formula n false (trailing w) = n+1 ↔ run_formula n true (trailing w) = n+1 := by
    unfold run_formula
    simp only [Bool.false_eq_true,if_false,if_true]
    split_ifs <;> omega
  exact decide_eq_decide.mpr he

def at_threshold_stmt : Prop :=
  ∀ n : ℕ, ∃ w : List Bool, w.length = 2*(n+1) ∧
    label (witness n false) 0 w ≠ label (witness n true) 0 w

theorem at_threshold : at_threshold_stmt := by
  intro n
  have run : ∀ k : ℕ, trailing (List.replicate k true) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', tail_letter, ih]
      rfl
  let w := List.replicate (2*(n+1)) true
  have hw : w.length = 2*(n+1) := List.length_replicate
  refine ⟨w,hw,?_⟩
  have ht : trailing w = 2*(n+1) := run _
  have he : ¬ 2*(n+1) ≤ n+1 := by omega
  simp only [label, witness, run_state n false w hw.le, run_state n true w hw.le,
    ht, run_formula, if_neg he, Bool.false_eq_true, if_false, if_true]
  simp
  omega

def any_size_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype Q] [Fintype R] (T : Table X Q) (s : Q) (U : Table X R)
    (r : R) (q : ℕ), Accessible T s → Minimal T →
    Fintype.card Q ≤ q → Fintype.card R ≤ q →
    (∀ w : List X, w.length ≤ 2*q-2 → label T s w = label U r w) →
    ∀ w : List X, label T s w = label U r w

theorem any_size : any_size_stmt := by
  intro X Q R _ _ T s U r q ha hm ht hu h w
  by_cases hq : 1 < Fintype.card Q
  · exact complete_length_test T s U r q ha hm hq ht hu (fun v hv => h v (by omega)) w
  · have hs : ∀ i : Q, i = s := by
      intro i
      by_contra hn
      apply hq
      rw [← card_univ]
      exact one_lt_card.mpr ⟨i,mem_univ _,s,mem_univ _,hn⟩
    let a := fun _ : Unit => r
    have hcount : Fintype.card R ≤ Fintype.card Unit + (q-1) := by
      rw [Fintype.card_unit]; omega
    obtain ⟨j,v,hv,he⟩ := finite_coverage U.1 a (fun _ _ _ => Subsingleton.elim _ _)
      (q-1) hcount () w
    change read U.1 v r = read U.1 w r at he
    have hp := h v (by omega)
    unfold label at hp ⊢
    rw [hs (read T.1 v s), he] at hp
    rw [hs (read T.1 w s)]
    exact hp

def perfect_after_test_stmt : Prop :=
  ∀ {X Q R : Type} [Fintype Q] [Fintype R] (T : Table X Q) (s : Q) (U : Table X R)
    (r : R) (q : ℕ), Accessible T s → Minimal T →
    Fintype.card Q ≤ q → Fintype.card R ≤ q →
    ∀ (act : List X → Bool), (∀ w : List X, w.length ≤ 2*q-2 →
      reward (label T s w) (act w) = reward (label U r w) (act w)) →
    ∀ b : Block X, output U r b = if label T s (word b) then 1 else 0

theorem perfect_after_test : perfect_after_test_stmt := by
  intro X Q R _ _ T s U r q ha hm ht hu act h b
  have hsame : ∀ w : List X, w.length ≤ 2*q-2 → label T s w = label U r w := by
    intro w hw
    have he := congrArg (decode (act w)) (h w hw)
    rwa [both_actions, both_actions] at he
  rw [output_exact, any_size T s U r q ha hm ht hu hsame]

end

end WordControl

-- Public statement comparisons and dependency reports.
example : WordControl.word_composition_stmt := WordControl.word_composition
#print axioms WordControl.word_composition
example : WordControl.scan_function_stmt := WordControl.scan_function
#print axioms WordControl.scan_function
example : WordControl.hard_product_stmt := WordControl.hard_product
#print axioms WordControl.hard_product
example : WordControl.exact_matrices_stmt := WordControl.exact_matrices
#print axioms WordControl.exact_matrices
example : WordControl.exact_belief_stmt := WordControl.exact_belief
#print axioms WordControl.exact_belief
example : WordControl.balanced_stmt := WordControl.balanced
#print axioms WordControl.balanced
example : WordControl.output_exact_stmt := WordControl.output_exact
#print axioms WordControl.output_exact
example : WordControl.reward_inverse_stmt := WordControl.reward_inverse
#print axioms WordControl.reward_inverse
example : WordControl.actual_update_stmt := WordControl.actual_update
#print axioms WordControl.actual_update
example : WordControl.included_stmt := WordControl.included
#print axioms WordControl.included
example : WordControl.prob_split_stmt := WordControl.prob_split
#print axioms WordControl.prob_split
example : WordControl.revealed_fraction_stmt := WordControl.revealed_fraction
#print axioms WordControl.revealed_fraction
example : WordControl.charge_step_stmt := WordControl.charge_step
#print axioms WordControl.charge_step
example : WordControl.mean_mono_stmt := WordControl.mean_mono
#print axioms WordControl.mean_mono
example : WordControl.total_charge_stmt := WordControl.total_charge
#print axioms WordControl.total_charge
example : WordControl.reveal_charge_stmt := WordControl.reveal_charge
#print axioms WordControl.reveal_charge
example : WordControl.table_count_stmt := WordControl.table_count
#print axioms WordControl.table_count
example : WordControl.table_entropy_stmt := WordControl.table_entropy
#print axioms WordControl.table_entropy
example : WordControl.online_stmt := WordControl.online
#print axioms WordControl.online
example : WordControl.joint_stmt := WordControl.joint
#print axioms WordControl.joint
example : WordControl.first_episode_stmt := WordControl.first_episode
#print axioms WordControl.first_episode
example : WordControl.paired_probability_stmt := WordControl.paired_probability
#print axioms WordControl.paired_probability
example : WordControl.log_floor_stmt := WordControl.log_floor
#print axioms WordControl.log_floor
example : WordControl.floor_control_stmt := WordControl.floor_control
#print axioms WordControl.floor_control
example : WordControl.pair_control_stmt := WordControl.pair_control
#print axioms WordControl.pair_control
example : WordControl.pair_negative_stmt := WordControl.pair_negative
#print axioms WordControl.pair_negative
example : WordControl.pair_positive_stmt := WordControl.pair_positive
#print axioms WordControl.pair_positive
example : WordControl.paired_charge_stmt := WordControl.paired_charge
#print axioms WordControl.paired_charge
example : WordControl.active_charge_stmt := WordControl.active_charge
#print axioms WordControl.active_charge
example : WordControl.active_regret_stmt := WordControl.active_regret
#print axioms WordControl.active_regret
example : WordControl.ball_mem_stmt := WordControl.ball_mem
#print axioms WordControl.ball_mem
example : WordControl.ball_mono_stmt := WordControl.ball_mono
#print axioms WordControl.ball_mono
example : WordControl.advance_stmt := WordControl.advance
#print axioms WordControl.advance
example : WordControl.stable_stmt := WordControl.stable
#print axioms WordControl.stable
example : WordControl.size_of_missing_stmt := WordControl.size_of_missing
#print axioms WordControl.size_of_missing
example : WordControl.finite_coverage_stmt := WordControl.finite_coverage
#print axioms WordControl.finite_coverage
example : WordControl.anchors_distinct_stmt := WordControl.anchors_distinct
#print axioms WordControl.anchors_distinct
example : WordControl.all_rows_stmt := WordControl.all_rows
#print axioms WordControl.all_rows
example : WordControl.conformance_stmt := WordControl.conformance
#print axioms WordControl.conformance
example : WordControl.row_equal_stmt := WordControl.row_equal
#print axioms WordControl.row_equal
example : WordControl.refine_rows_stmt := WordControl.refine_rows
#print axioms WordControl.refine_rows
example : WordControl.split_rows_stmt := WordControl.split_rows
#print axioms WordControl.split_rows
example : WordControl.short_word_stmt := WordControl.short_word
#print axioms WordControl.short_word
example : WordControl.thin_insert_stmt := WordControl.thin_insert
#print axioms WordControl.thin_insert
example : WordControl.second_row_stmt := WordControl.second_row
#print axioms WordControl.second_row
example : WordControl.finish_suffixes_stmt := WordControl.finish_suffixes
#print axioms WordControl.finish_suffixes
example : WordControl.short_suffixes_stmt := WordControl.short_suffixes
#print axioms WordControl.short_suffixes
example : WordControl.pick_shortest_stmt := WordControl.pick_shortest
#print axioms WordControl.pick_shortest
example : WordControl.few_long_accesses_stmt := WordControl.few_long_accesses
#print axioms WordControl.few_long_accesses
example : WordControl.short_access_stmt := WordControl.short_access
#print axioms WordControl.short_access
example : WordControl.complete_length_test_stmt := WordControl.complete_length_test
#print axioms WordControl.complete_length_test
example : WordControl.tail_letter_stmt := WordControl.tail_letter
#print axioms WordControl.tail_letter
example : WordControl.run_length_stmt := WordControl.run_length
#print axioms WordControl.run_length
example : WordControl.run_step_stmt := WordControl.run_step
#print axioms WordControl.run_step
example : WordControl.run_state_stmt := WordControl.run_state
#print axioms WordControl.run_state
example : WordControl.before_threshold_stmt := WordControl.before_threshold
#print axioms WordControl.before_threshold
example : WordControl.at_threshold_stmt := WordControl.at_threshold
#print axioms WordControl.at_threshold
example : WordControl.any_size_stmt := WordControl.any_size
#print axioms WordControl.any_size
example : WordControl.perfect_after_test_stmt := WordControl.perfect_after_test
#print axioms WordControl.perfect_after_test

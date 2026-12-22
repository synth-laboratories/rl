import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false

namespace FrontierRL.Halving431

noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

abbrev Signs (m : ℕ) := Fin m → Bool

def total {m : ℕ} (w : Signs m) : ℝ := ∑ i, sign (w i)

def fair (m : ℕ) (f : Signs m → ℝ) : ℝ :=
  (∑ w, f w) / (2:ℝ)^m

def upset (n m : ℕ) (w : Signs m) : Prop :=
  (n:ℝ) * total w < -4 * (m:ℝ)

noncomputable def upsetFlag (n m : ℕ) (w : Signs m) : ℝ :=
  if (n:ℝ) * total w < -4 * (m:ℝ) then 1 else 0

def rounds (k : ℕ) : ℕ := 12 * k

def size (k : ℕ) : ℕ := 2 ^ rounds k

def budget (k : ℕ) : ℕ := 81 * (size k)^2 * 2^k

-- Index stages from zero.
def draws (n T i : ℕ) : ℕ :=
  ⌊(T:ℝ) / (81*(n:ℝ)) * ((16:ℝ)/9)^i * ((i:ℝ)+1)⌋₊

def lastCount (k : ℕ) : ℕ :=
  draws (size k) (budget k) (rounds k - 1)

def gapScale (n : ℕ) : ℝ := 2 * (n:ℝ)^2

def threshold (k : ℕ) (q : ℝ) : ℝ :=
  gapScale (size k) * (Real.log (2*(size k:ℝ)))^q

end

end FrontierRL.Halving431

namespace FrontierRL.Halving431

noncomputable section

def key (v : ℕ → ℝ) (a : ℕ) : Lex (ℝ × ℕ) := toLex (-v a, a)

def before (v : ℕ → ℝ) (i j : ℕ) : Prop := key v i ≤ key v j

instance (v : ℕ → ℝ) : IsTrans ℕ (before v) :=
  ⟨fun _ _ _ h g => le_trans h g⟩

instance (v : ℕ → ℝ) : IsAntisymm ℕ (before v) where
  antisymm _ _ h g := congrArg (fun x => (ofLex x).2) (le_antisymm h g)

instance (v : ℕ → ℝ) : IsTotal ℕ (before v) :=
  ⟨fun _ _ => le_total _ _⟩

theorem before_iff (v : ℕ → ℝ) (i j : ℕ) :
    before v i j ↔ v j < v i ∨ (v i = v j ∧ i ≤ j) := by
  simp [before, key, Prod.Lex.toLex_le_toLex]

open scoped Classical in
def half (s : Finset ℕ) (v : ℕ → ℝ) : Finset ℕ :=
  ((s.sort (before v)).take (s.card / 2)).toFinset

theorem half_spec (s : Finset ℕ) (v : ℕ → ℝ) :
    half s v ⊆ s ∧ (half s v).card = s.card / 2 ∧
      ∀ a ∈ half s v, ∀ b ∈ s, b ∉ half s v → before v a b := by
  classical
  let l := s.sort (before v)
  let m := s.card / 2
  have hm : ∀ i, i ∈ l ↔ i ∈ s := fun _ => Finset.mem_sort _
  have hn : l.Nodup := Finset.sort_nodup _ _
  have hsplit : List.take m l ++ List.drop m l = l := List.take_append_drop _ _
  change (l.take m).toFinset ⊆ s ∧ (l.take m).toFinset.card = m ∧
    ∀ a ∈ (l.take m).toFinset, ∀ b ∈ s, b ∉ (l.take m).toFinset → before v a b
  refine ⟨fun i hi => (hm i).mp (List.take_subset _ _ (List.mem_toFinset.mp hi)), ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)), List.length_take]
    have heq : l.length = s.card := Finset.length_sort _
    rw [heq, Nat.min_eq_left (Nat.div_le_self _ _)]
  · intro a ha b hb hb'
    have hp : List.Pairwise (before v) l := Finset.sort_sorted _ _
    have hx : b ∈ l := (hm b).mpr hb
    rw [← hsplit, List.mem_append] at hx
    rw [← hsplit, List.pairwise_append] at hp
    exact hp.2.2 a (List.mem_toFinset.mp ha) b
      (hx.resolve_left (fun h => hb' (List.mem_toFinset.mpr h)))

end

end FrontierRL.Halving431
namespace FrontierRL.Halving431

theorem strict_defeat {s : Finset ℕ} {v : ℕ → ℝ} {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ half s v) (h : v b < v a) : a ∈ half s v := by
  by_contra hn
  have hba := ((half_spec s v).2.2 b hb a ha hn)
  rw [before_iff] at hba
  rcases hba with hba | ⟨hba, _⟩ <;> linarith

theorem keep_two {s : Finset ℕ} {v : ℕ → ℝ} {a b : ℕ}
    (ha : a ∈ s) (hs : 4 ≤ s.card)
    (h : ∀ i, i ≠ a → i ≠ b → v i < v a) : a ∈ half s v := by
  by_contra hn
  have he : half s v ⊆ {b} := by
    intro i hi
    by_contra hne
    have hia : i ≠ a := by rintro rfl; contradiction
    exact hn (strict_defeat ha hi (h i hia (mt Finset.mem_singleton.mpr hne)))
  have hc := Finset.card_le_card he
  rw [(half_spec s v).2.1, Finset.card_singleton] at hc
  omega

theorem finals {s : Finset ℕ} {v : ℕ → ℝ} (hs : s.card = 2) (hb : 1 ∈ s)
    (h : v 0 < v 1) : 0 ∉ half s v := by
  intro ha
  have he : ({0,1} : Finset ℕ) ⊆ half s v := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact strict_defeat hb ha h
  have hc := Finset.card_le_card he
  rw [(half_spec s v).2.1, hs] at hc
  norm_num at hc

noncomputable section

def outcome (n i : ℕ) (b : Bool) : ℝ :=
  if i = 0 then 1/2 + sign b / 4 else if i = 1 then 1/2 - 1/(n:ℝ) else 0

def batch {m : ℕ} (n : ℕ) (w : Signs m) (i : ℕ) : ℝ :=
  (∑ j, outcome n i (w j)) / (m:ℝ)

theorem first_score {m n : ℕ} (w : Signs m) (hm : 1 ≤ m) :
    batch n w 0 = 1/2 + total w / (4*(m:ℝ)) := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  simp [batch, outcome, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, total]
  field_simp

theorem second_score {m n : ℕ} (w : Signs m) (hm : 1 ≤ m) :
    batch n w 1 = 1/2 - 1/(n:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  simp [batch, outcome]
  field_simp

theorem zero_score {m n i : ℕ} (w : Signs m) (h : i ≠ 0) (g : i ≠ 1) :
    batch n w i = 0 := by simp [batch, outcome, h, g]

theorem first_pos {m n : ℕ} (w : Signs m) (hm : 1 ≤ m) : 0 < batch n w 0 := by
  have hm' : 0 < (m:ℝ) := by positivity
  apply div_pos _ hm'
  apply Finset.sum_pos
  · intro i _
    cases e : w i <;> norm_num [outcome, sign]
  · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩

theorem second_pos {m n : ℕ} (w : Signs m) (hm : 1 ≤ m) (hn : 4 ≤ n) :
    0 < batch n w 1 := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [second_score w hm]
  apply sub_pos.mpr
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem strict_upset {n m : ℕ} (w : Signs m) (hn : 4 ≤ n) (hm : 1 ≤ m)
    (h : upset n m w) : batch n w 0 < batch n w 1 := by
  rw [first_score w hm, second_score w hm]
  unfold upset at h
  have hn' : (0:ℝ) < n := by positivity
  have hm' : (0:ℝ) < m := by positivity
  field_simp
  linarith

end

end FrontierRL.Halving431
namespace FrontierRL.Halving431

noncomputable section

def armMean (n i : ℕ) : ℝ :=
  if i = 0 then 1/2 else if i = 1 then 1/2 - 1/(n:ℝ) else 0

def tolerance (n : ℕ) : ℝ := 1 / (2 * (n:ℝ))

def loss (n i : ℕ) : ℝ := armMean n 0 - armMean n i

def good (n : ℕ) (x : ℝ) : ℕ :=
  ((Finset.range n).filter fun i => loss n i ≤ x).card

def difficult (n : ℕ) (x M : ℝ) : Prop :=
  (∀ i < n, x < loss n i → ((i:ℝ)+1) / (loss n i)^2 ≤ M) ∧
    ∃ i < n, x < loss n i ∧ ((i:ℝ)+1) / (loss n i)^2 = M

end

end FrontierRL.Halving431
namespace FrontierRL.Halving431

theorem gap_formula (n : ℕ) :
    loss n 0 = 0 ∧ loss n 1 = 1 / (n:ℝ) ∧
      ∀ i : ℕ, 2 ≤ i → loss n i = 1/2 := by
  refine ⟨sub_self _, ?_, ?_⟩
  · simp [loss, armMean]
  · intro i hi
    simp [loss, armMean, show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem descending {n : ℕ} (hn : 4 ≤ n) : Antitone (armMean n) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 / (n:ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp : 0 < 1 / (n:ℝ) := by positivity
  intro i j hij
  unfold armMean
  split_ifs <;> first | omega | linarith

theorem accuracy {n : ℕ} (hn : 4 ≤ n) :
    tolerance n ∈ Set.Ioo (0:ℝ) 1 ∧
    ∀ i : ℕ, i ≠ 0 → tolerance n < loss n i := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : tolerance n < 1/(n:ℝ) := by
    unfold tolerance
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 : 1 / (n:ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨⟨by unfold tolerance; positivity, by linarith⟩, ?_⟩
  intro i hi
  by_cases e : i = 1
  · rw [e, (gap_formula n).2.1]
    exact h1
  · rw [(gap_formula n).2.2 i (by omega)]
    exact h1.trans h2

theorem count_good {n : ℕ} (hn : 4 ≤ n) :
    good n (tolerance n) = 1 ∧ good n (tolerance n / 2) = 1 := by
  obtain ⟨⟨ha, _⟩, h⟩ := accuracy hn
  have mem : ∀ x : ℝ, 0 ≤ x → x ≤ tolerance n → good n x = 1 := by
    intro x hx hx'
    have he : (Finset.range n).filter (fun i => loss n i ≤ x) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hi⟩
        by_contra hne
        exact (h i hne).not_ge (hi.trans hx')
      · rintro rfl
        rw [(gap_formula n).1]
        exact ⟨by omega,hx⟩
    rw [good, he, Finset.card_singleton]
  exact ⟨mem _ ha.le le_rfl, mem _ (by linarith) (by linarith)⟩

theorem exact_scale {n : ℕ} (hn : 4 ≤ n) :
    difficult n (tolerance n) (gapScale n) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have he : ((1:ℕ) + (1:ℝ)) / (loss n 1)^2 = gapScale n := by
    rw [(gap_formula n).2.1, gapScale]
    push_cast
    field_simp
    ring
  refine ⟨?_, 1, (by omega), (accuracy hn).2 1 (by decide), he⟩
  intro i hi h
  have hi0 : i ≠ 0 := by
    intro hi0
    rw [hi0, (gap_formula n).1] at h
    exact (accuracy hn).1.1.not_gt h
  by_cases hi1 : i = 1
  · rw [hi1, he]
  · have hir : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    rw [(gap_formula n).2.2 i (by omega), gapScale]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1/2)^2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n:ℝ) by positivity)]

end FrontierRL.Halving431
namespace FrontierRL.Halving431

noncomputable section

theorem draws_pos {n T : ℕ} (hn : 1 ≤ n) (ht : 81 * n ≤ T) (i : ℕ) :
    1 ≤ draws n T i := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have ht' : 81 * (n : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hratio : 1 ≤ (T : ℝ) / (81 * (n : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    simpa using ht'
  have hpow : 1 ≤ ((16 : ℝ)/9)^i := one_le_pow₀ (by norm_num)
  have hindex : 1 ≤ (i : ℝ) + 1 := by
    have hi : 0 ≤ (i : ℝ) := by positivity
    linarith
  unfold draws
  apply Nat.le_floor
  push_cast
  calc
    (1 : ℝ) = 1 * 1 * 1 := by norm_num
    _ ≤ ((T : ℝ) / (81 * (n : ℝ))) * ((16 : ℝ)/9)^i * ((i : ℝ) + 1) := by gcongr

private theorem stage_cost (d T i : ℕ) (hi : i ≤ d) :
    (2 : ℝ)^(d-i) * (draws (2^d) T i : ℝ) ≤
      (T : ℝ)/81 * ((8 : ℝ)/9)^i * ((i : ℝ) + 1) := by
  have hpow : (2 : ℝ)^(d-i) * 2^i = 2^d := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hpos : (0 : ℝ) < 2^d := by positivity
  have hf : (draws (2^d) T i : ℝ) ≤
      (T : ℝ) / (81 * ((2^d : ℕ) : ℝ)) * ((16 : ℝ)/9)^i * ((i : ℝ) + 1) := by
    unfold draws
    exact Nat.floor_le (by positivity)
  calc
    (2 : ℝ)^(d-i) * (draws (2^d) T i : ℝ) ≤
        (2 : ℝ)^(d-i) * ((T : ℝ) / (81 * ((2^d : ℕ) : ℝ)) *
          ((16 : ℝ)/9)^i * ((i : ℝ) + 1)) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (T : ℝ) / (81 * (2 : ℝ)^d) * ((2 : ℝ)^(d-i) * (2 : ℝ)^i) *
          ((8 : ℝ)/9)^i * ((i : ℝ) + 1) := by
        push_cast
        rw [show (16 : ℝ)/9 = 2 * (8/9) by norm_num, mul_pow]
        ring
    _ = (T : ℝ)/81 * ((8 : ℝ)/9)^i * ((i : ℝ) + 1) := by
        rw [hpow]
        field_simp

private theorem weighted_geom (d : ℕ) :
    (∑ i ∈ Finset.range d, ((8 : ℝ)/9)^i * ((i : ℝ) + 1)) =
      81 - (9*(d : ℝ)+81) * ((8 : ℝ)/9)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_succ]
    ring

theorem enough_budget (d T : ℕ) :
    (∑ i ∈ Finset.range d, 2^(d-i) * draws (2^d) T i) ≤ T := by
  have hweights : (∑ i ∈ Finset.range d, ((8 : ℝ)/9)^i * ((i : ℝ) + 1)) ≤ 81 := by
    rw [weighted_geom]
    exact sub_le_self _ (by positivity)
  have hcost : (∑ i ∈ Finset.range d, (2 : ℝ)^(d-i) * (draws (2^d) T i : ℝ)) ≤ (T : ℝ) := by
    calc
      (∑ i ∈ Finset.range d, (2 : ℝ)^(d-i) * (draws (2^d) T i : ℝ)) ≤
          ∑ i ∈ Finset.range d, (T : ℝ)/81 * ((8 : ℝ)/9)^i * ((i : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact stage_cost d T i (Nat.le_of_lt (Finset.mem_range.mp hi))
      _ = (T : ℝ)/81 * (∑ i ∈ Finset.range d, ((8 : ℝ)/9)^i * ((i : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ (T : ℝ)/81 * 81 := mul_le_mul_of_nonneg_left hweights (by positivity)
      _ = (T : ℝ) := by ring
  exact_mod_cast hcost

end

end FrontierRL.Halving431
namespace FrontierRL.Halving431

noncomputable section

-- A full reward table uses one independent fair sign per pull of arm zero.
-- Rewards of the other arms are deterministic.
abbrev Tape (n T : ℕ) := ∀ i : ℕ, Signs (draws n T i)

def survivors (n T : ℕ) (x : Tape n T) : ℕ → Finset ℕ
  | 0 => Finset.range n
  | i + 1 => half (survivors n T x i) (batch n (x i))

theorem survivors_card {d T : ℕ} (x : Tape (2^d) T) {i : ℕ} (hi : i ≤ d) :
    (survivors (2^d) T x i).card = 2^(d-i) := by
  induction i with
  | zero => simp [survivors]
  | succ i ih =>
    rw [survivors, (half_spec _ _).2.1, ih (by omega)]
    rw [show d-i = d-(i+1)+1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem top_two {d T : ℕ} (x : Tape (2^d) T)
    (hn : 4 ≤ 2^d) (ht : 81 * 2^d ≤ T)
    {i : ℕ} (hi : i < d) :
    0 ∈ survivors (2^d) T x i ∧ 1 ∈ survivors (2^d) T x i := by
  induction i with
  | zero =>
    simp only [survivors, Finset.mem_range]
    omega
  | succ i ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    have hm := draws_pos (by omega : 1 ≤ 2^d) ht i
    have hc : 4 ≤ (survivors (2^d) T x i).card := by
      rw [survivors_card x (by omega : i ≤ d)]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ d-i)
    rw [survivors]
    constructor
    · apply keep_two (b := 1) ha hc
      intro j hj0 hj1
      rw [zero_score _ hj0 hj1]
      exact first_pos _ hm
    · apply keep_two (b := 0) hb hc
      intro j hj1 hj0
      rw [zero_score _ hj0 hj1]
      exact second_pos _ hm hn

theorem eliminate {d T : ℕ} (x : Tape (2^d) T)
    (hn : 4 ≤ 2^d) (ht : 81 * 2^d ≤ T) (hd : 0 < d)
    (hu : upset (2^d) (draws (2^d) T (d-1)) (x (d-1))) :
    0 ∉ survivors (2^d) T x d := by
  have h := top_two x hn ht (by omega : d-1 < d)
  have he : (survivors (2^d) T x (d-1)).card = 2 := by
    rw [survivors_card x (Nat.sub_le d 1), show d-(d-1) = 1 by omega, pow_one]
  have hm := draws_pos (by omega : 1 ≤ 2^d) ht (d-1)
  rw [show survivors (2^d) T x d =
      half (survivors (2^d) T x (d-1)) (batch (2^d) (x (d-1))) from
      (congrArg (survivors (2^d) T x) (Nat.sub_add_cancel hd)).symm.trans (by rw [survivors])]
  exact finals he h.2 (strict_upset _ hn hm hu)

end

end FrontierRL.Halving431

namespace FrontierRL.Halving431

noncomputable section

private def tailHead (m : ℕ) : Signs (m+1) ≃ Signs m × Bool where
  toFun w := (fun i => w i.succ, w 0)
  invFun p := Fin.cons p.2 p.1
  left_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv p := by
    rcases p with ⟨w,b⟩
    simp

private theorem fair_sum_add (m : ℕ) (f g : Signs m → ℝ) :
    fair m (fun w => f w + g w) = fair m f + fair m g := by
  unfold fair
  rw [Finset.sum_add_distrib]
  ring

private theorem fair_sum_sub (m : ℕ) (f g : Signs m → ℝ) :
    fair m (fun w => f w - g w) = fair m f - fair m g := by
  unfold fair
  rw [Finset.sum_sub_distrib]
  ring

private theorem fair_sum_scale (m : ℕ) (a : ℝ) (f : Signs m → ℝ) :
    fair m (fun w => a * f w) = a * fair m f := by
  unfold fair
  rw [← Finset.mul_sum]
  ring

private theorem fair_sum_const (m : ℕ) (a : ℝ) : fair m (fun _ => a) = a := by
  unfold fair
  simp [nsmul_eq_mul, Nat.cast_pow]

private theorem fair_monotone (m : ℕ) (f g : Signs m → ℝ) (h : ∀ w, f w ≤ g w) :
    fair m f ≤ fair m g := by
  unfold fair
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => h w)) (by positivity)

-- Appending one independent fair sign averages the two translated tests.
private theorem fair_step (m : ℕ) (f : ℝ → ℝ) :
    fair (m+1) (fun w => f (total w)) =
      fair m (fun w => (1/2:ℝ) * (f (total w+1) + f (total w-1))) := by
  have hsum : (∑ w : Signs (m+1), f (total w)) =
      ∑ p : Signs m × Bool, f (total p.1 + sign p.2) := by
    apply Fintype.sum_equiv (tailHead m)
    intro w
    congr 1
    unfold total
    rw [Fin.sum_univ_succ]
    simp only [tailHead, Equiv.coe_fn_mk]
    ring
  unfold fair
  rw [hsum, Fintype.sum_prod_type, pow_succ, ← Finset.mul_sum]
  simp only [Fintype.sum_bool, sign, if_true, Bool.false_eq_true, if_false,
    sub_eq_add_neg]
  ring

private theorem fair_second (m : ℕ) : fair m (fun w => total w ^ 2) = (m:ℝ) := by
  induction m with
  | zero => simp [fair, total]
  | succ m ih =>
    calc
      fair (m+1) (fun w => total w ^ 2) =
          fair m (fun w => (1/2:ℝ) * ((total w+1)^2 + (total w-1)^2)) :=
        fair_step m (fun x => x^2)
      _ = fair m (fun w => total w ^ 2 + 1) := by
        apply congrArg (fair m)
        funext w
        ring
      _ = (m+1:ℕ) := by rw [fair_sum_add, fair_sum_const, ih]; norm_num

private theorem fair_fourth (m : ℕ) :
    fair m (fun w => total w ^ 4) = 3 * (m:ℝ)^2 - 2 * (m:ℝ) := by
  induction m with
  | zero => simp [fair, total]
  | succ m ih =>
    calc
      fair (m+1) (fun w => total w ^ 4) =
          fair m (fun w => (1/2:ℝ) * ((total w+1)^4 + (total w-1)^4)) :=
        fair_step m (fun x => x^4)
      _ = fair m (fun w => total w ^ 4 + 6 * total w ^ 2 + 1) := by
        apply congrArg (fair m)
        funext w
        ring
      _ = 3 * ((m+1:ℕ):ℝ)^2 - 2 * ((m+1:ℕ):ℝ) := by
        rw [fair_sum_add, fair_sum_add, fair_sum_const, fair_sum_scale, ih, fair_second]
        push_cast
        ring

private def reflect (m : ℕ) : Signs m ≃ Signs m where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

private theorem total_reflect (m : ℕ) (w : Signs m) : total (reflect m w) = -total w := by
  unfold total
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change sign (!(w i)) = -sign (w i)
  cases (w i) <;> norm_num [sign]

private theorem fair_reflection (m : ℕ) (f : Signs m → ℝ) :
    fair m (fun w => f (reflect m w)) = fair m f := by
  unfold fair
  rw [(reflect m).sum_comp f]

-- This polynomial is m² times the quadratic test for the normalized square.
private def lowerTest (m : ℕ) (w : Signs m) : ℝ :=
  ((m:ℝ)/2) * total w ^ 2 - (1/16:ℝ) * total w ^ 4 - (m:ℝ)^2/8

private theorem fair_lower_test (m : ℕ) :
    fair m (lowerTest m) = (3/16:ℝ)*(m:ℝ)^2 + (m:ℝ)/8 := by
  unfold lowerTest
  rw [fair_sum_sub, fair_sum_sub, fair_sum_scale, fair_sum_scale, fair_sum_const,
    fair_second, fair_fourth]
  ring

private theorem lower_test_le_flags {n m : ℕ} (hn : 256 * m ≤ n^2) (w : Signs m) :
    lowerTest m w ≤ (m:ℝ)^2 * (upsetFlag n m w + upsetFlag n m (reflect m w)) := by
  have hnR : 256 * (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hn
  have hupper : lowerTest m w ≤ (m:ℝ)^2 := by
    unfold lowerTest
    nlinarith [sq_nonneg (total w ^ 2 - 4*(m:ℝ)), sq_nonneg (m:ℝ)]
  unfold upsetFlag
  rw [total_reflect]
  by_cases hneg : (n:ℝ)*total w < -4*(m:ℝ)
  · rw [if_pos hneg]
    split <;> nlinarith [sq_nonneg (m:ℝ)]
  · rw [if_neg hneg]
    by_cases hpos : (n:ℝ)*(-total w) < -4*(m:ℝ)
    · rw [if_pos hpos]
      simpa using hupper
    · rw [if_neg hpos]
      have hnonneg : 0 ≤ 4*(m:ℝ)+(n:ℝ)*total w := by linarith [not_lt.mp hneg]
      have hnonpos : 0 ≤ 4*(m:ℝ)-(n:ℝ)*total w := by linarith [not_lt.mp hpos]
      have hsquare : (n:ℝ)^2 * total w ^ 2 ≤ 16*(m:ℝ)^2 := by
        nlinarith [mul_nonneg hnonneg hnonpos]
      have hlarge : 256*(m:ℝ)*total w ^ 2 ≤ (n:ℝ)^2*total w ^ 2 :=
        mul_le_mul_of_nonneg_right hnR (sq_nonneg _)
      have hsmall : (m:ℝ)*total w ^ 2 ≤ (m:ℝ)^2/4 := by
        nlinarith [hlarge.trans hsquare, sq_nonneg (m:ℝ)]
      unfold lowerTest
      nlinarith [sq_nonneg (total w ^ 2)]

theorem upset_lower {n m : ℕ} (hm : 1 ≤ m) (hn : 256 * m ≤ n^2) :
    (3:ℝ)/32 ≤ fair m (upsetFlag n m) := by
  have hmR : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m:ℝ) := by linarith
  have h := fair_monotone m (lowerTest m)
    (fun w => (m:ℝ)^2 * (upsetFlag n m w + upsetFlag n m (reflect m w)))
    (lower_test_le_flags hn)
  rw [fair_lower_test, fair_sum_scale, fair_sum_add, fair_reflection] at h
  have h' : (m:ℝ)^2 * (3/16:ℝ) ≤ (m:ℝ)^2 *
      (fair m (upsetFlag n m) + fair m (upsetFlag n m)) := by linarith
  have hh := (mul_le_mul_iff_right₀ (sq_pos_of_pos hmpos)).mp h'
  linarith

end

end FrontierRL.Halving431

namespace FrontierRL.Halving431

noncomputable section

abbrev Earlier (n T l : ℕ) := (i : Fin l) → Signs (draws n T i.val)

def splice {n T l : ℕ} (p : Earlier n T l) (w : Signs (draws n T l)) : Tape n T :=
  fun i =>
    if h : i < l then p ⟨i, h⟩
    else if h : l = i then h ▸ w else fun _ => false

theorem earlier_batch {n T l : ℕ} (p : Earlier n T l) (w : Signs (draws n T l))
    (i : Fin l) : splice p w i.val = p i := by
  simp [splice, i.isLt]

theorem last_batch {n T l : ℕ} (p : Earlier n T l) (w : Signs (draws n T l)) :
    splice p w l = w := by simp [splice]

def miss (n T d : ℕ) (x : Tape n T) : ℝ := by
  classical
  exact if ∀ i ∈ survivors n T x d, tolerance n < loss n i then 1 else 0

-- Uniform independent signs in each of the d batches. A lookup for a
-- discarded arm has no effect on ranking or membership.
def errorProbability (n T d : ℕ) : ℝ :=
  (∑ p : Earlier n T (d-1), fair (draws n T (d-1))
    (fun w => miss n T d (splice p w))) / (Fintype.card (Earlier n T (d-1)) : ℝ)

theorem indicator_bound {d T : ℕ} (hd : 0 < d) (hn : 4 ≤ 2^d) (ht : 81 * 2^d ≤ T)
    (p : Earlier (2^d) T (d-1)) (w : Signs (draws (2^d) T (d-1))) :
    upsetFlag (2^d) (draws (2^d) T (d-1)) w ≤ miss (2^d) T d (splice p w) := by
  classical
  by_cases h : upset (2^d) (draws (2^d) T (d-1)) w
  · have he := eliminate (splice p w) hn ht hd (by rw [last_batch]; exact h)
    have hf : ∀ i ∈ survivors (2^d) T (splice p w) d, tolerance (2^d) < loss (2^d) i := by
      intro i hi
      apply (accuracy hn).2
      intro hi0
      exact he (hi0 ▸ hi)
    unfold upset at h
    rw [upsetFlag, if_pos h, miss, if_pos hf]
  · unfold upset at h
    rw [upsetFlag, if_neg h, miss]
    split <;> norm_num

theorem failure_lower {d T : ℕ} (hd : 0 < d) (hn : 4 ≤ 2^d) (ht : 81 * 2^d ≤ T)
    (hsmall : 256 * draws (2^d) T (d-1) ≤ (2^d)^2) :
    (3:ℝ)/32 ≤ errorProbability (2^d) T d := by
  let n : ℕ := 2^d
  let m := draws n T (d-1)
  have hm : 1 ≤ m := draws_pos (by omega : 1 ≤ 2^d) ht _
  have lo : (3:ℝ)/32 ≤ fair m (upsetFlag n m) := upset_lower hm hsmall
  have fb : ∀ p : Earlier n T (d-1), (3:ℝ)/32 ≤ fair m
      (fun w => miss n T d (splice p w)) := by
    intro p
    refine lo.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact Finset.sum_le_sum (fun w _ => indicator_bound hd hn ht p w)
  haveI : Nonempty (Earlier n T (d-1)) := ⟨fun _ _ => false⟩
  have hp : (0:ℝ) < Fintype.card (Earlier n T (d-1)) :=
    by exact_mod_cast Fintype.card_pos
  rw [errorProbability, le_div_iff₀ hp]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ => fb p)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hsum
  exact hsum

end

end FrontierRL.Halving431
namespace FrontierRL.Halving431

open Filter Topology

noncomputable section

private theorem size_pos_real (k : ℕ) : 0 < (size k : ℝ) := by
  unfold size
  positivity

private theorem budget_ratio (k : ℕ) :
    (budget k : ℝ) / (81 * (size k : ℝ)) = (size k : ℝ) * (2 : ℝ)^k := by
  have hs := size_pos_real k
  unfold budget
  push_cast
  field_simp

private theorem power_bound (k : ℕ) :
    (2 : ℝ)^k * (2 : ℝ)^k * ((16 : ℝ)/9)^rounds k ≤ (size k : ℝ) := by
  calc
    (2 : ℝ)^k * (2 : ℝ)^k * ((16 : ℝ)/9)^rounds k
        = (2 * 2 * ((16 : ℝ)/9)^12)^k := by rw [rounds, pow_mul, mul_pow, mul_pow]
    _ ≤ ((2 : ℝ)^12)^k := pow_le_pow_left₀ (by positivity) (by norm_num) k
    _ = (size k : ℝ) := by norm_num [size, rounds, pow_mul]

private theorem floor_bound (k : ℕ) (hk : 0 < k) :
    (lastCount k : ℝ) ≤ (size k : ℝ) * (2 : ℝ)^k * ((16 : ℝ)/9)^rounds k *
      (rounds k : ℝ) := by
  have hstage : rounds k - 1 + 1 = rounds k := by unfold rounds; omega
  have hindex : (↑(rounds k - 1) : ℝ) + 1 = (rounds k : ℝ) := by exact_mod_cast hstage
  have hpow : ((16 : ℝ)/9)^(rounds k - 1) ≤ ((16 : ℝ)/9)^rounds k :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  unfold lastCount draws
  rw [budget_ratio, hindex]
  refine (Nat.floor_le (by positivity)).trans ?_
  gcongr

private theorem exponential_bound : ∀ k : ℕ, 16 ≤ k → 3072*k ≤ 2^k := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk
    by_cases h : 16 ≤ k
    · have hb := ih h
      rw [pow_succ]
      omega
    · have he : k = 15 := by omega
      subst k
      norm_num

theorem last_small : ∀ᶠ k : ℕ in Filter.atTop, 256 * lastCount k ≤ (size k)^2 := by
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with k hk
  have hp : 0 < k := by omega
  have hfloor := floor_bound k hp
  have hpow := power_bound k
  have hs := size_pos_real k
  have h2 : 0 < (2 : ℝ)^k := by positivity
  have hscaled : (lastCount k : ℝ) * (2 : ℝ)^k ≤ (size k : ℝ)^2 * (rounds k : ℝ) := by
    calc
      (lastCount k : ℝ) * (2 : ℝ)^k ≤
        ((size k : ℝ) * (2 : ℝ)^k * ((16 : ℝ)/9)^rounds k * (rounds k : ℝ)) * (2 : ℝ)^k :=
          mul_le_mul_of_nonneg_right hfloor h2.le
      _ = (size k : ℝ) * (rounds k : ℝ) *
          ((2 : ℝ)^k * (2 : ℝ)^k * ((16 : ℝ)/9)^rounds k) := by ring
      _ ≤ (size k : ℝ) * (rounds k : ℝ) * (size k : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (size k : ℝ)^2 * (rounds k : ℝ) := by ring
  have hclock : 256 * (rounds k : ℝ) ≤ (2 : ℝ)^k := by
    have hnat : 256 * rounds k ≤ 2^k := by
      unfold rounds
      simpa [← Nat.mul_assoc] using exponential_bound k hk
    exact_mod_cast hnat
  have hreal : 256 * (lastCount k : ℝ) ≤ (size k : ℝ)^2 := by
    refine le_of_mul_le_mul_right ?_ h2
    calc
      (256 * (lastCount k : ℝ)) * (2 : ℝ)^k =
          256 * ((lastCount k : ℝ) * (2 : ℝ)^k) := by ring
      _ ≤ 256 * ((size k : ℝ)^2 * (rounds k : ℝ)) := by gcongr
      _ = (size k : ℝ)^2 * (256 * (rounds k : ℝ)) := by ring
      _ ≤ (size k : ℝ)^2 * (2 : ℝ)^k := by gcongr
  exact_mod_cast hreal

private theorem log_size (k : ℕ) :
    Real.log (2 * (size k : ℝ)) = (12 * (k : ℝ) + 1) * Real.log 2 := by
  have h : 2 * (size k : ℝ) = (2 : ℝ)^(rounds k + 1) := by
    simp [size, pow_succ, mul_comm]
  rw [h, Real.log_pow, Nat.cast_add, Nat.cast_one]
  simp [rounds]

private theorem exp_size (k : ℕ) :
    Real.exp ((Real.log 2 / 12) * (12 * (k : ℝ) + 1)) =
      Real.exp (Real.log 2 / 12) * (2 : ℝ)^k := by
  rw [show (Real.log 2 / 12) * (12 * (k : ℝ) + 1) =
      Real.log 2 / 12 + Real.log 2 * (k : ℝ) by ring,
    Real.exp_add, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]

theorem cost_large (q : ℝ) :
    Filter.Tendsto (fun k : ℕ => (budget k : ℝ) / threshold k q) Filter.atTop Filter.atTop := by
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : 0 < Real.log 2 / 12 := by positivity
  have hc : 0 < (81 : ℝ) / (2 * Real.exp (Real.log 2 / 12) * (Real.log 2)^q) :=
    div_pos (by norm_num) (mul_pos (by positivity) (Real.rpow_pos_of_pos hb _))
  have hshift : Tendsto (fun k : ℕ => 12 * (k : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have hn : 0 ≤ (k : ℝ) := by positivity
    linarith
  have ht := (tendsto_exp_mul_div_rpow_atTop q (Real.log 2 / 12) hbase).comp hshift
  refine (ht.const_mul_atTop hc).congr' ?_
  filter_upwards with k
  change (81 : ℝ) / (2 * Real.exp (Real.log 2 / 12) * (Real.log 2)^q) *
    (Real.exp ((Real.log 2 / 12) * (12 * (k : ℝ) + 1)) / (12 * (k : ℝ) + 1)^q) =
      (budget k : ℝ) / threshold k q
  have hs := size_pos_real k
  have hx : 0 < 12 * (k : ℝ) + 1 := by positivity
  rw [exp_size, threshold, gapScale, log_size, Real.mul_rpow hx.le hb.le]
  unfold budget
  push_cast
  have he := Real.exp_pos (Real.log 2 / 12)
  have hq := Real.rpow_pos_of_pos hb q
  have hxq := Real.rpow_pos_of_pos hx q
  field_simp

end

end FrontierRL.Halving431
namespace FrontierRL.Halving431

open Filter

theorem valid_size {k : ℕ} (hk : 1 ≤ k) : 0 < rounds k ∧ 4 ≤ size k := by
  have hr : 2 ≤ rounds k := by unfold rounds; omega
  exact ⟨by omega, Nat.pow_le_pow_right (by decide : 0 < 2) hr⟩

theorem valid_budget (k : ℕ) : 81 * size k ≤ budget k := by
  have hn : 1 ≤ size k := Nat.one_le_pow _ _ (by decide : 0 < 2)
  have ht : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide : 0 < 2)
  rw [budget, sq, ← mul_assoc]
  exact le_trans (Nat.le_mul_of_pos_right _ hn) (Nat.le_mul_of_pos_right _ ht)

theorem threshold_pos {k : ℕ} (hk : 1 ≤ k) (q : ℝ) : 0 < threshold k q := by
  have hn : (4:ℝ) ≤ size k := by exact_mod_cast (valid_size hk).2
  have hm : 0 < Real.log (2 * (size k:ℝ)) := Real.log_pos (by linarith)
  unfold threshold gapScale
  positivity

theorem eventual_failure :
    ∀ᶠ k : ℕ in atTop,
      (3:ℝ)/32 ≤ errorProbability (size k) (budget k) (rounds k) := by
  filter_upwards [last_small, eventually_ge_atTop 1] with k hm hk
  obtain ⟨hd, hn⟩ := valid_size hk
  exact failure_lower hd hn (valid_budget k) hm

theorem eventual_refutation (c C q : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      C * threshold k q ≤ (budget k:ℝ) ∧
      Real.exp (-c * (budget k:ℝ) / threshold k q) <
        errorProbability (size k) (budget k) (rounds k) := by
  have h := (cost_large q).eventually
    (eventually_gt_atTop (max C (-Real.log ((3:ℝ)/32) / c)))
  filter_upwards [h, eventual_failure, eventually_ge_atTop 1] with k hcost hprob hk
  have hs := threshold_pos hk q
  obtain ⟨hC, hlog⟩ := max_lt_iff.mp hcost
  refine ⟨(lt_div_iff₀ hs).mp hC |>.le, lt_of_lt_of_le ?_ hprob⟩
  refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) (Real.exp_log (by norm_num : (0:ℝ) < 3/32))
  have hbig := (div_lt_iff₀ hc).mp hlog
  rw [neg_mul, neg_div, mul_div_assoc]
  linarith

theorem counterexample (c C q : ℝ) (hc : 0 < c) :
    ∃ d T : ℕ, 0 < d ∧ 4 ≤ 2^d ∧ 81 * 2^d ≤ T ∧
      C * (gapScale (2^d) * (Real.log (2*((2^d:ℕ):ℝ)))^q) ≤ (T:ℝ) ∧
      Real.exp (-c * (T:ℝ) /
        (gapScale (2^d) * (Real.log (2*((2^d:ℕ):ℝ)))^q)) <
        errorProbability (2^d) T d := by
  obtain ⟨k, hk, h⟩ := ((eventually_ge_atTop (1:ℕ)).and (eventual_refutation c C q hc)).exists
  obtain ⟨hd, hn⟩ := valid_size hk
  exact ⟨rounds k, budget k, hd, hn, valid_budget k, h⟩

end FrontierRL.Halving431

namespace FrontierRL.Halving431

noncomputable section

theorem reward_law {n : ℕ} (hn : 4 ≤ n) (i : ℕ) :
    (outcome n i false + outcome n i true) / 2 = armMean n i ∧
      ∀ b : Bool, outcome n i b ∈ Set.Icc (0:ℝ) 1 := by
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n:ℝ) := by linarith
  have hrecip : 1/(n:ℝ) ≤ 1/4 := by
    rw [div_le_div_iff₀ hnPos (by norm_num)]
    linarith
  have hrecip0 : 0 ≤ 1/(n:ℝ) := by positivity
  by_cases hi : i = 0
  · constructor
    · norm_num [outcome, armMean, hi, sign]
    · intro b
      cases b <;> norm_num [outcome, hi, sign, Set.mem_Icc]
  · by_cases hj : i = 1
    · constructor
      · simp only [outcome, armMean, hj, Nat.one_ne_zero, if_false, if_true]
        ring
      · intro b
        simp only [outcome, hj, Nat.one_ne_zero, if_false, if_true, Set.mem_Icc]
        constructor <;> linarith
    · constructor
      · simp [outcome, armMean, hi, hj]
      · intro b
        simp [outcome, hi, hj, Set.mem_Icc]

theorem sub_gaussian {n : ℕ} (hn : 4 ≤ n) (i : ℕ) (t : ℝ) :
    (Real.exp (t * (outcome n i false - armMean n i)) +
      Real.exp (t * (outcome n i true - armMean n i))) / 2 ≤ Real.exp (t^2/2) := by
  obtain ⟨hmean, hbounds⟩ := reward_law hn i
  let d := (outcome n i true - outcome n i false)/2
  have hfalse : outcome n i false - armMean n i = -d := by
    dsimp [d]
    linarith
  have htrue : outcome n i true - armMean n i = d := by
    dsimp [d]
    linarith
  have hdlo : -1/2 ≤ d := by
    dsimp [d]
    linarith [(hbounds false).2, (hbounds true).1]
  have hdhi : d ≤ 1/2 := by
    dsimp [d]
    linarith [(hbounds false).1, (hbounds true).2]
  have hdsq : d^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-d by linarith) (show 0 ≤ 1/2+d by linarith)]
  let x := t*d
  have hxsq : x^2 ≤ t^2/4 := by
    dsimp [x]
    nlinarith [mul_le_mul_of_nonneg_left hdsq (sq_nonneg t)]
  rw [hfalse, htrue, mul_neg]
  change (Real.exp (-x) + Real.exp x)/2 ≤ Real.exp (t^2/2)
  by_cases hx : |x| ≤ 1
  · have hpos := Real.abs_exp_sub_one_sub_id_le hx
    have hneg := Real.abs_exp_sub_one_sub_id_le (show |-x| ≤ 1 by simpa only [abs_neg] using hx)
    have hpos' := (le_abs_self _).trans hpos
    have hneg' := (le_abs_self _).trans hneg
    nlinarith [Real.add_one_le_exp (t^2/2)]
  · have hlarge : 1 < |x| := lt_of_not_ge hx
    have habs : |x| ≤ x^2 := calc
      |x| = 1 * |x| := by ring
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hlarge.le (abs_nonneg x)
      _ = x^2 := by rw [← pow_two, sq_abs]
    have hpos : x ≤ t^2/2 := by nlinarith [le_abs_self x, sq_nonneg t]
    have hneg : -x ≤ t^2/2 := by nlinarith [neg_le_abs x, sq_nonneg t]
    linarith [Real.exp_le_exp.mpr hpos, Real.exp_le_exp.mpr hneg]

end

end FrontierRL.Halving431
namespace FrontierRL.Halving431.Certificate

open Filter

def instanceLaw : Prop :=
  ∀ n : ℕ, 4 ≤ n → Antitone (armMean n) ∧
    ∀ i : ℕ, (outcome n i false + outcome n i true) / 2 = armMean n i ∧
      (∀ b : Bool, outcome n i b ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ t : ℝ, (Real.exp (t * (outcome n i false - armMean n i)) +
        Real.exp (t * (outcome n i true - armMean n i))) / 2 ≤ Real.exp (t^2/2)

theorem checkedLaw : instanceLaw := by
  intro n hn
  refine ⟨descending hn, fun i => ?_⟩
  exact ⟨(reward_law hn i).1, (reward_law hn i).2, sub_gaussian hn i⟩

def complexity : Prop :=
  ∀ n : ℕ, 4 ≤ n → tolerance n ∈ Set.Ioo (0:ℝ) 1 ∧
    good n (tolerance n) = 1 ∧ good n (tolerance n/2) = 1 ∧
    difficult n (tolerance n) (2 * (n:ℝ)^2)

theorem checkedComplexity : complexity := by
  intro n hn
  exact ⟨(accuracy hn).1, (count_good hn).1, (count_good hn).2, exact_scale hn⟩

def stageBudgets : Prop :=
  ∀ d T : ℕ, 81 * 2^d ≤ T →
    (∀ i : ℕ, 1 ≤ draws (2^d) T i) ∧
    (∑ i ∈ Finset.range d, 2^(d-i) * draws (2^d) T i) ≤ T

theorem checkedBudgets : stageBudgets := by
  intro d T ht
  exact ⟨draws_pos (Nat.one_le_pow _ _ (by decide : 0 < 2)) ht, enough_budget d T⟩

def ranks : Prop :=
  ∀ (s : Finset ℕ) (v : ℕ → ℝ), half s v ⊆ s ∧
    (half s v).card = s.card / 2 ∧ ∀ a ∈ half s v, ∀ b ∈ s,
    b ∉ half s v → v b < v a ∨ (v a = v b ∧ a ≤ b)

theorem checkedRanks : ranks := by
  intro s v
  obtain ⟨hs, hc, hr⟩ := half_spec s v
  exact ⟨hs, hc, fun a ha b hb h => (before_iff v a b).mp (hr a ha b hb h)⟩

def selection : Prop :=
  ∀ d T : ℕ, 4 ≤ 2^d → 81 * 2^d ≤ T → ∀ x : Tape (2^d) T,
    (∀ i ≤ d, (survivors (2^d) T x i).card = 2^(d-i)) ∧
    (∀ i < d, 0 ∈ survivors (2^d) T x i ∧ 1 ∈ survivors (2^d) T x i) ∧
    (survivors (2^d) T x d).card = 1

theorem checkedSelection : selection := by
  intro d T hn ht x
  refine ⟨fun _ hi => survivors_card x hi, fun _ hi => top_two x hn ht hi, ?_⟩
  rw [survivors_card x (le_refl d), Nat.sub_self, pow_zero]

def coinTail : Prop :=
  ∀ n m : ℕ, 1 ≤ m → 256 * m ≤ n^2 → (3:ℝ)/32 ≤ fair m (upsetFlag n m)

theorem checkedTail : coinTail := fun _ _ hm hn => upset_lower hm hn

def finalLoss : Prop :=
  ∀ d T : ℕ, 0 < d → 4 ≤ 2^d → 81 * 2^d ≤ T →
    256 * draws (2^d) T (d-1) ≤ (2^d)^2 →
    (3:ℝ)/32 ≤ errorProbability (2^d) T d

theorem checkedLoss : finalLoss := fun _ _ hd hn ht hm => failure_lower hd hn ht hm

def separation : Prop :=
  (∀ᶠ k : ℕ in atTop, 256 * lastCount k ≤ (size k)^2) ∧
  (∀ q : ℝ, Tendsto (fun k : ℕ => (budget k:ℝ) / threshold k q) atTop atTop) ∧
  (∀ᶠ k : ℕ in atTop, (3:ℝ)/32 ≤ errorProbability (size k) (budget k) (rounds k))

theorem checkedSeparation : separation := ⟨last_small, cost_large, eventual_failure⟩

-- The literal exponent uses H₂ = M / g(ε/2). The second size condition uses M.
def answer : Prop :=
  ∀ c C q : ℝ, 0 < c → 0 < C → 0 ≤ q →
    ∃ d T n : ℕ, ∃ ε M : ℝ,
      n = 2^d ∧ 2 ≤ n ∧ 81 * n ≤ T ∧
      ε = tolerance n ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      good n ε ≠ n ∧ difficult n ε M ∧
      C * (M * (Real.log (2 * (n:ℝ)))^q) ≤ (T:ℝ) ∧
      Real.exp (-c * (T:ℝ) / ((M / (good n (ε/2) : ℝ)) *
        (Real.log (2 * (n:ℝ)))^q)) < errorProbability n T d

theorem checkedAnswer : answer := by
  intro c C q hc _ _
  obtain ⟨d, T, _, hn, ht, hside, hprob⟩ := counterexample c C q hc
  have hg := count_good hn
  refine ⟨d, T, 2^d, tolerance (2^d), gapScale (2^d), rfl, by omega, ht, rfl,
    (accuracy hn).1, ?_, exact_scale hn, hside, ?_⟩
  · rw [hg.1]
    omega
  · rw [hg.2, Nat.cast_one, div_one]
    exact hprob

end FrontierRL.Halving431.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Halving431.Certificate.instanceLaw := FrontierRL.Halving431.Certificate.checkedLaw
#print axioms FrontierRL.Halving431.Certificate.checkedLaw
example : FrontierRL.Halving431.Certificate.complexity := FrontierRL.Halving431.Certificate.checkedComplexity
#print axioms FrontierRL.Halving431.Certificate.checkedComplexity
example : FrontierRL.Halving431.Certificate.stageBudgets := FrontierRL.Halving431.Certificate.checkedBudgets
#print axioms FrontierRL.Halving431.Certificate.checkedBudgets
example : FrontierRL.Halving431.Certificate.ranks := FrontierRL.Halving431.Certificate.checkedRanks
#print axioms FrontierRL.Halving431.Certificate.checkedRanks
example : FrontierRL.Halving431.Certificate.selection := FrontierRL.Halving431.Certificate.checkedSelection
#print axioms FrontierRL.Halving431.Certificate.checkedSelection
example : FrontierRL.Halving431.Certificate.coinTail := FrontierRL.Halving431.Certificate.checkedTail
#print axioms FrontierRL.Halving431.Certificate.checkedTail
example : FrontierRL.Halving431.Certificate.finalLoss := FrontierRL.Halving431.Certificate.checkedLoss
#print axioms FrontierRL.Halving431.Certificate.checkedLoss
example : FrontierRL.Halving431.Certificate.separation := FrontierRL.Halving431.Certificate.checkedSeparation
#print axioms FrontierRL.Halving431.Certificate.checkedSeparation
example : FrontierRL.Halving431.Certificate.answer := FrontierRL.Halving431.Certificate.checkedAnswer
#print axioms FrontierRL.Halving431.Certificate.checkedAnswer

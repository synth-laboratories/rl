import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

set_option autoImplicit false
namespace FrontierRL.NoisyVotes

open Real
noncomputable section

-- The distribution of the signed count with independent, active, mean-t votes.
def pos (t : ℝ) := (1+t)/2
def neg (t : ℝ) := (1-t)/2

def walk (t : ℝ) : ℕ → (ℤ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => pos t * walk t n (fun j => f (j+1)) +
      neg t * walk t n (fun j => f (j-1))

theorem pos_neg (t : ℝ) : pos t + neg t = 1 := by unfold pos neg; ring
theorem pos_sub (t : ℝ) : pos t - neg t = t := by unfold pos neg; ring

theorem walk_const (t : ℝ) (n : ℕ) (a : ℝ) : walk t n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih, ← add_mul, pos_neg, one_mul]

theorem walk_add (t : ℝ) (n : ℕ) (f g : ℤ → ℝ) :
    walk t n (fun x => f x + g x) = walk t n f + walk t n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [walk, ih]; ring

theorem walk_sub (t : ℝ) (n : ℕ) (f g : ℤ → ℝ) :
    walk t n (fun x => f x - g x) = walk t n f - walk t n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [walk, ih]; ring

theorem walk_scale (t : ℝ) (n : ℕ) (a : ℝ) (f : ℤ → ℝ) :
    walk t n (fun x => a * f x) = a * walk t n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [walk, ih]; ring

theorem walk_linear (t : ℝ) (n : ℕ) (a b : ℝ) (f g : ℤ → ℝ) :
    walk t n (fun x => a * f x + b * g x) = a * walk t n f + b * walk t n g := by
  rw [walk_add, walk_scale, walk_scale]

theorem walk_mono {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) (n : ℕ) {f g : ℤ → ℝ}
    (h : ∀ i, f i ≤ g i) : walk t n f ≤ walk t n g := by
  have hp : 0 ≤ pos t := by unfold pos; linarith
  have hq : 0 ≤ neg t := by unfold neg; linarith
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    rw [walk, walk]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun i => h (i+1)) hp)
      (mul_le_mul_of_nonneg_left (ih fun i => h (i-1)) hq)

theorem walk_nonneg {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) (n : ℕ) {f : ℤ → ℝ}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ walk t n f := by
  rw [← walk_const t n 0]
  exact walk_mono ht ht' n h

def vote (x : ℤ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
def atom (a x : ℤ) : ℝ := if x = a then 1 else 0
def majority (n : ℕ) (t : ℝ) := walk t n vote
def tie (n : ℕ) (t : ℝ) := walk t n (atom 0)

theorem walk_parameter {t u : ℝ} (ht : -1 ≤ t) (h : t ≤ u) (hu : u ≤ 1)
    (n : ℕ) (f : ℤ → ℝ) (hf : Monotone f) :
    walk t n f ≤ walk u n f := by
  have hp : 0 ≤ pos t := by unfold pos; linarith
  have hq : 0 ≤ neg t := by unfold neg; linarith
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [walk, walk]
    have aux := walk_mono (ht.trans h) hu n
      (f := fun j => f (j-1)) (g := fun j => f (j+1)) fun _ => hf (by omega)
    have hi := ih (fun j => f (j+1)) (fun i j hij => hf (by omega))
    have hj := ih (fun j => f (j-1)) (fun i j hij => hf (by omega))
    apply (add_le_add (mul_le_mul_of_nonneg_left hi hp)
      (mul_le_mul_of_nonneg_left hj hq)).trans
    unfold pos neg
    linarith [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr h)]

theorem majority_mono {t u : ℝ} (ht : -1 ≤ t) (h : t ≤ u) (hu : u ≤ 1)
    (n : ℕ) : majority n t ≤ majority n u := by
  apply walk_parameter ht h hu
  intro i j hij
  unfold vote
  split_ifs <;> first | omega | norm_num

theorem vote_flip (i : ℤ) : vote (-i) = -1 * vote i := by
  unfold vote
  split_ifs <;> first | omega | norm_num

theorem majority_le {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    majority n t ≤ 1 := by
  have h : ∀ i, vote i ≤ (fun _ => (1 : ℝ)) i := by
    intro i; unfold vote; split_ifs <;> norm_num
  exact (walk_mono ht ht' n h).trans_eq (walk_const _ _ _)

theorem walk_reflect (t : ℝ) (n : ℕ) (f : ℤ → ℝ) :
    walk t n (fun x => f (-x)) = walk (-t) n f := by
  induction n generalizing f with
  | zero => simp [walk]
  | succ n ih =>
    have hp : pos (-t) = neg t := by unfold pos neg; ring
    have hq : neg (-t) = pos t := by unfold pos neg; ring
    rw [walk, walk, hp, hq, ← ih, ← ih]
    simp only [neg_add, sub_eq_add_neg, neg_neg]
    rw [add_comm]

theorem majority_flip (n : ℕ) (t : ℝ) : majority n (-t) = -majority n t := by
  unfold majority
  rw [← walk_reflect]
  simp only [vote_flip]
  rw [walk_scale, neg_one_mul]

theorem majority_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    0 ≤ majority n t := by
  have h := majority_mono (by linarith : -1 ≤ -t) (by linarith : -t ≤ t) ht' n
  rw [majority_flip] at h
  linarith

theorem tie_nonneg {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) (n : ℕ) : 0 ≤ tie n t := by
  apply walk_nonneg ht ht'
  intro i
  unfold atom
  split <;> norm_num

theorem exchange (t : ℝ) (n : ℕ) (f : ℤ → ℝ) :
    walk t (n+1) (fun x => (x : ℝ) * f x) = (n+1 : ℝ) *
      (pos t * walk t n (fun x => f (x+1)) - neg t * walk t n (fun x => f (x-1))) := by
  induction n generalizing f with
  | zero => simp [walk, sub_eq_add_neg]
  | succ n ih =>
    have hu (i : ℤ) : ((i+1 : ℤ) : ℝ) * f (i+1) = i * f (i+1) + f (i+1) := by
      push_cast
      ring
    have hd (i : ℤ) : ((i-1 : ℤ) : ℝ) * f (i-1) = i * f (i-1) - f (i-1) := by
      push_cast
      ring
    rw [walk]
    simp only [hu, hd, walk_add, walk_sub]
    rw [ih (fun i => f (i+1)), ih (fun i => f (i-1))]
    simp only [walk, add_sub_cancel_right, sub_add_cancel, Nat.cast_succ]
    ring

theorem positive_atom (t : ℝ) (n : ℕ) :
    (n+2 : ℝ) * walk t (n+1) (atom 1) = 2 * (n+1 : ℝ) * pos t * tie n t := by
  have he := exchange t n (atom 1)
  have hi (x : ℤ) : (x : ℝ) * atom 1 x = atom 1 x := by
    by_cases hx : x = 1 <;> simp [hx, atom]
  have hz (x : ℤ) : atom 1 (x+1) = atom 0 x := by simp [atom]
  simp only [hi] at he
  simp only [walk, hz] at he
  rw [walk]
  simp only [hz, tie]
  linarith

theorem tie_flip (n : ℕ) (t : ℝ) : tie n (-t) = tie n t := by
  unfold tie
  rw [← walk_reflect]
  have h (x : ℤ) : atom 0 (-x) = atom 0 x := by simp [atom]
  simp only [h]

theorem negative_atom (t : ℝ) (n : ℕ) :
    (n+2 : ℝ) * walk t (n+1) (atom (-1)) = 2 * (n+1 : ℝ) * neg t * tie n t := by
  have he := positive_atom (-t) n
  rw [← walk_reflect, tie_flip, show pos (-t) = neg t by unfold pos neg; ring] at he
  have h (x : ℤ) : atom 1 (-x) = atom (-1) x := by simp [atom, neg_eq_iff_eq_neg]
  simp only [h] at he
  exact he

theorem atom_cancel (t : ℝ) (n : ℕ) :
    pos t * walk t n (atom (-1)) = neg t * walk t n (atom 1) := by
  cases n with
  | zero => simp [walk, atom]
  | succ n =>
    apply mul_left_cancel₀ (show (n+2 : ℝ) ≠ 0 by positivity)
    linarith [congrArg (fun r => r * neg t) (positive_atom t n),
      congrArg (fun r => r * pos t) (negative_atom t n)]

theorem tie_two (t : ℝ) (n : ℕ) :
    tie (n+2) t = ((n+1 : ℝ) / (n+2)) * (1-t^2) * tie n t := by
  have h1 (x : ℤ) : atom 0 (x+1) = atom (-1) x := by
    unfold atom; split_ifs <;> first | rfl | omega
  have h2 (x : ℤ) : atom 0 (x-1) = atom 1 x := by simp [atom, sub_eq_zero]
  unfold tie
  rw [walk]
  simp only [h1, h2]
  have he := negative_atom t n
  have hf := positive_atom t n
  have hx : (n+2 : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hx]
  unfold neg tie at he
  unfold pos tie at hf
  unfold pos neg
  linarith [congrArg (fun r => r * ((1+t)/2)) he,
    congrArg (fun r => r * ((1-t)/2)) hf]

theorem majority_next (t : ℝ) (n : ℕ) :
    majority (n+1) t = majority n t + t * tie n t := by
  have hp (i : ℤ) : vote (i+1) = vote i + atom 0 i + atom (-1) i := by
    unfold vote atom
    split_ifs <;> first | omega | norm_num
  have hq (i : ℤ) : vote (i-1) = vote i - atom 0 i - atom 1 i := by
    unfold vote atom
    split_ifs <;> first | omega | norm_num
  unfold majority tie
  rw [walk]
  simp only [hp, hq, walk_add, walk_sub]
  have hc := atom_cancel t n
  unfold pos neg at hc ⊢
  linarith

theorem tie_zero (t : ℝ) : tie 0 t = 1 := by simp [tie, walk, atom]
theorem tie_one (t : ℝ) : tie 1 t = 0 := by simp [tie, walk, atom]
theorem majority_zero (t : ℝ) : majority 0 t = 0 := by simp [majority, walk, vote]
theorem majority_one (t : ℝ) : majority 1 t = t := by
  rw [majority_next, majority_zero, tie_zero]; ring

-- Values of a binary test. We charge +1 for a correct sign and -1 for an error.
def edge (t : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => |a-b|
  | n+1, a, b => edge t n (a*pos t) (b*neg t) + edge t n (a*neg t) (b*pos t)

theorem edge_dominates (t : ℝ) (n : ℕ) (a b : ℝ) (f : ℤ → ℝ) (h : ∀ j, |f j| ≤ 1) :
    a * walk t n f - b * walk (-t) n f ≤ edge t n a b := by
  induction n generalizing a b f with
  | zero =>
    rw [walk, walk, edge, ← sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h 0)
  | succ n ih =>
    rw [walk, walk, edge]
    have hp := ih (a*pos t) (b*neg t) (fun j => f (j+1)) fun j => h _
    have hq := ih (a*neg t) (b*pos t) (fun j => f (j-1)) fun j => h _
    rw [show pos (-t) = neg t by unfold pos neg; ring,
      show neg (-t) = pos t by unfold pos neg; ring]
    linarith

theorem edge_exact {t : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (n : ℕ) (a b : ℝ) (j : ℤ) (hb : 0 ≤ b)
    (hab : a = b * (pos t / neg t)^j) :
    edge t n a b = a * walk t n (fun x => vote (j+x)) -
      b * walk (-t) n (fun x => vote (j+x)) := by
  have h1 : 0 < pos t := by unfold pos; linarith
  have h2 : 0 < neg t := by unfold neg; linarith
  have h3 : 1 ≤ pos t / neg t := (one_le_div h2).mpr (by unfold pos neg; linarith)
  induction n generalizing a b j with
  | zero =>
    rw [walk, walk, edge, add_zero, ← sub_mul]
    rcases lt_trichotomy j 0 with h | h | h
    · have he : a ≤ b := by
        rw [hab]
        exact mul_le_of_le_one_right hb (zpow_le_one_of_nonpos₀ h3 h.le)
      rw [abs_of_nonpos (sub_nonpos.mpr he)]
      simp [vote,h,not_lt.mpr h.le]
    · subst j
      simp only [zpow_zero, mul_one] at hab
      simp [hab]
    · have he : b ≤ a := by
        rw [hab]
        exact le_mul_of_one_le_right hb (one_le_zpow₀ h3 h.le)
      rw [abs_of_nonneg (sub_nonneg.mpr he)]
      simp [vote,h]
  | succ n ih =>
    have hh : pos t / neg t ≠ 0 := by positivity
    have u : a*pos t = b*neg t * (pos t/neg t)^(j+1) := by
      rw [hab, zpow_add₀ hh, zpow_one]
      field_simp
    have v : a*neg t = b*pos t * (pos t/neg t)^(j-1) := by
      rw [hab, zpow_sub₀ hh, zpow_one]
      field_simp
    have hi (x : ℤ) : j + (x+1) = j+1+x := by omega
    have hj (x : ℤ) : j + (x-1) = j-1+x := by omega
    rw [edge, ih _ _ _ (by positivity) u, ih _ _ _ (by positivity) v, walk, walk]
    simp only [hi, hj, show pos (-t) = neg t by unfold pos neg; ring,
      show neg (-t) = pos t by unfold pos neg; ring]
    ring

theorem edge_majority {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) (n : ℕ) :
    edge t n 1 1 = 2 * majority n t := by
  have h := edge_exact ht hu n 1 1 0 zero_le_one (by simp)
  simp only [zero_add, one_mul] at h
  change edge t n 1 1 = majority n t - majority n (-t) at h
  rw [h, majority_flip]
  ring

theorem edge_block {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edge (majority m t) 1 a b ≤ edge t m a b := by
  have hc : ∀ i, |vote i| ≤ 1 := by
    intro i; unfold vote; split_ifs <;> norm_num
  have hp := edge_dominates t m a b (fun _ => 1) (by intro; norm_num)
  have hq := edge_dominates t m a b (fun _ => -1) (by intro; norm_num)
  rw [walk_const, walk_const] at hp hq
  have hs := edge_dominates t m a b vote hc
  change a * majority m t - b * majority m (-t) ≤ _ at hs
  rw [majority_flip] at hs
  have hn := mul_nonneg (add_nonneg ha hb) (majority_nonneg ht hu m)
  rw [show edge (majority m t) 1 a b =
    |a * pos (majority m t) - b * neg (majority m t)| +
    |a * neg (majority m t) - b * pos (majority m t)| by rfl]
  unfold pos neg
  rcases le_total 0 (a * ((1+majority m t)/2) - b * ((1-majority m t)/2)) with h | h <;>
    rcases le_total 0 (a * ((1-majority m t)/2) - b * ((1+majority m t)/2)) with j | j
  · rw [abs_of_nonneg h, abs_of_nonneg j]; linarith
  · rw [abs_of_nonneg h, abs_of_nonpos j]; linarith
  · rw [abs_of_nonpos h, abs_of_nonneg j]; linarith
  · rw [abs_of_nonpos h, abs_of_nonpos j]; linarith

theorem edge_sum {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (m n : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let p := pos (majority m t)
    let q := neg (majority m t)
    edge t n (a*p) (b*q) + edge t n (a*q) (b*p) ≤ edge t (m+n) a b := by
  dsimp only
  have hp : 0 ≤ pos t := by unfold pos; linarith
  have hq : 0 ≤ neg t := by unfold neg; linarith
  induction n generalizing a b with
  | zero => exact edge_block ht hu m a b ha hb
  | succ n ih =>
    have hs := ih (a * pos t) (b * neg t) (by positivity) (by positivity)
    have hr := ih (a * neg t) (b * pos t) (by positivity) (by positivity)
    rw [edge, edge, ← Nat.add_assoc, edge]
    simp only [mul_right_comm a (pos (majority m t)), mul_right_comm a (neg (majority m t)),
      mul_right_comm b (pos (majority m t)), mul_right_comm b (neg (majority m t))]
    linarith

theorem edge_grouped {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (m n : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edge (majority m t) n a b ≤ edge t (m*n) a b := by
  have hp : 0 ≤ pos (majority m t) := by unfold pos; linarith [majority_nonneg ht hu m]
  have hq : 0 ≤ neg (majority m t) := by
    unfold neg; linarith [majority_le (by linarith) hu m]
  induction n generalizing a b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [edge, Nat.mul_succ, Nat.add_comm (m*n) m]
    apply le_trans _ (edge_sum ht hu _ _ _ _ ha hb)
    exact add_le_add (ih _ _ (by positivity) (by positivity))
      (ih _ _ (by positivity) (by positivity))

-- Affinity after reporting a block through any nonnegative channel.
theorem affinity_add {a b c e x y s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : s * x^2 ≤ a * b) (k : s * y^2 ≤ c * e) (hs : 0 ≤ s) :
    s * (x+y)^2 ≤ (a+c) * (b+e) := by
  have hprod : s * x^2 * (s * y^2) ≤ a * b * (c * e) :=
    mul_le_mul h k (by positivity) (by positivity)
  have hl : 2*s*x*y ≤ a*e + c*b := by
    by_contra! ht
    have hsq := pow_lt_pow_left₀ ht (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith [sq_nonneg (a*e-c*b)]
  linarith

theorem walk_affinity {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (m : ℕ)
    (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (1-t^2)^m * (walk 0 m f)^2 ≤ walk t m f * walk (-t) m f := by
  have hp : 0 ≤ pos t := by unfold pos; linarith
  have hq : 0 ≤ neg t := by unfold neg; linarith
  have hs : 0 ≤ 1 - t^2 := by nlinarith
  induction m generalizing f with
  | zero => simp [walk, pow_two]
  | succ m ih =>
    have h1 (g : ℤ → ℝ) (hg : ∀ j, 0 ≤ g j) :
        (1-t^2)^(m+1) * (walk 0 m g / 2)^2 ≤
        (pos t * walk t m g) * (neg t * walk (-t) m g) := by
      have ha := mul_le_mul_of_nonneg_right (ih g hg) hs
      rw [pow_succ]; unfold pos neg; linarith
    let f1 (j : ℤ) := f (j+1)
    let f2 (j : ℤ) := f (j-1)
    have hp1 := walk_nonneg (by linarith : -1 ≤ t) hu m (f := f1) (fun _ => hf _)
    have hp2 := walk_nonneg (by linarith : -1 ≤ t) hu m (f := f2) (fun _ => hf _)
    have hn1 := walk_nonneg (by linarith : -1 ≤ -t) (by linarith) m
      (f := f1) (fun _ => hf _)
    have hn2 := walk_nonneg (by linarith : -1 ≤ -t) (by linarith) m
      (f := f2) (fun _ => hf _)
    have h2 : (1-t^2)^(m+1) * (walk 0 m f2 / 2)^2 ≤
        (neg t * walk t m f2) * (pos t * walk (-t) m f2) := by
      linarith [h1 f2 (fun _ => hf _)]
    rw [walk, walk, walk, show pos (-t) = neg t by unfold pos neg; ring,
      show neg (-t) = pos t by unfold neg pos; ring]
    rw [show pos 0 * walk 0 m f1 = walk 0 m f1 / 2 by unfold pos; ring,
        show neg 0 * walk 0 m f2 = walk 0 m f2 / 2 by unfold neg; ring]
    exact affinity_add (mul_nonneg hp hp1) (mul_nonneg hq hn1) (mul_nonneg hq hp2)
      (mul_nonneg hp hn2) (h1 f1 (fun _ => hf _)) h2 (by positivity)

theorem block_affinity {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (m : ℕ) :
    (1-t^2)^m ≤ 1 - (majority m t)^2 := by
  have h : ∀ j, 0 ≤ 1 + vote j := by intro j; unfold vote; split_ifs <;> norm_num
  have he := walk_affinity ht hu m _ h
  simp only [walk_add, walk_const] at he
  change (1-t^2)^m * (1+majority m 0)^2 ≤
    (1+majority m t) * (1+majority m (-t)) at he
  have hz := majority_flip m 0
  rw [neg_zero] at hz
  rw [show majority m 0 = 0 by linarith, majority_flip] at he
  linarith

theorem pooled {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) (m n : ℕ) :
    majority n (majority m t) ≤ majority (m*n) t := by
  have hb : 0 < 1-t^2 := by nlinarith
  have hd : majority m t < 1 := by
    nlinarith [block_affinity ht hu.le m, pow_pos hb m]
  have h := edge_grouped ht hu.le m n 1 1 zero_le_one zero_le_one
  rw [edge_majority (majority_nonneg ht hu.le m) hd, edge_majority ht hu] at h
  linarith

theorem majority_increases {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    t ≤ majority m t := by
  induction m, hm using Nat.le_induction with
  | base => exact (majority_one t).ge
  | succ n _ ih =>
    rw [majority_next]
    exact ih.trans (le_add_of_nonneg_right
      (mul_nonneg ht (tie_nonneg (by linarith) hu n)))

theorem tie_decreases {u v : ℝ} (hu : 0 ≤ v) (h : v ≤ u) (ht : u ≤ 1) (n : ℕ) :
    tie n u ≤ tie n v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tie_zero]
  | one => simp [tie_one]
  | more n ihn _ =>
    rw [tie_two, tie_two]
    have h1 : 0 ≤ 1-u^2 := by nlinarith
    have h2 : 1-u^2 ≤ 1-v^2 := by nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) ihn
      (tie_nonneg (by linarith) ht n) (mul_nonneg (by positivity) (h1.trans h2))

theorem ratio_order {u v : ℝ} (hv : 0 ≤ v) (h : v ≤ u) (hu : u ≤ 1) (m : ℕ) :
    v * majority m u ≤ u * majority m v := by
  induction m with
  | zero => simp [majority_zero]
  | succ n ih =>
    rw [majority_next, majority_next]
    linarith [mul_le_mul_of_nonneg_left (tie_decreases hv h hu n)
      (mul_nonneg hv (hv.trans h))]

-- Independent disagreement with probability s. Conditional on the active count,
-- walk t k is the law of better-minus-worse votes.
def thin (s : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-s)*thin s n f + s*thin s n (fun k => f (k+1))

def wins (s t : ℝ) (n : ℕ) :=
  thin s n fun k => walk t k fun j => if 0 < j then 1 else 0

theorem thin_const (s : ℝ) (n : ℕ) (v : ℝ) : thin s n (fun _ => v) = v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [thin, ih]; ring

theorem thin_linear (s : ℝ) (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    thin s n (fun j => a * f j + b * g j) = a * thin s n f + b * thin s n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [thin, ih]; ring

theorem thin_add (s : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    thin s n (fun j => f j + g j) = thin s n f + thin s n g := by
  simpa using thin_linear s n 1 1 f g

theorem thin_scale (s : ℝ) (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    thin s n (fun j => a * f j) = a * thin s n f := by
  simpa using thin_linear s n a 0 f f

theorem thin_mono {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) {f g : ℕ → ℝ}
    (h : ∀ j, j ≤ n → f j ≤ g j) : thin s n f ≤ thin s n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [thin, thin]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun j hj =>
      h j (by omega)) (sub_nonneg.mpr hs')) (mul_le_mul_of_nonneg_left
      (ih fun j hj => h (j+1) (by omega)) hs)

theorem wins_mono {s t u : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : -1 ≤ t) (htu : t ≤ u) (hu : u ≤ 1) (n : ℕ) : wins s t n ≤ wins s u n := by
  apply thin_mono hs hs'
  intro k _
  apply walk_parameter ht htu hu
  intro i j hij
  dsimp only
  split_ifs <;> first | omega | norm_num

theorem wins_decomposition (s t : ℝ) (n : ℕ) :
    2 * wins s t n = 1 + thin s n (fun k => majority k t) -
      thin s n (fun k => tie k t) := by
  have hw (k : ℕ) :
      2 * walk t k (fun j => if 0 < j then 1 else 0) =
      1 + majority k t + (-1)*tie k t := by
    have h (j : ℤ) : 2 * (if 0 < j then (1:ℝ) else 0) =
        1 + vote j + (-1)*atom 0 j := by
      unfold vote atom
      split_ifs <;> first | omega | norm_num
    rw [← walk_scale]
    simp only [h, walk_add, walk_const, walk_scale]
    rfl
  unfold wins
  rw [← thin_scale]
  simp only [hw, thin_add, thin_const, thin_scale]
  ring

theorem thin_pow (s x : ℝ) (n : ℕ) : thin s n (fun k => x^k) = (1-s+s*x)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [thin, ih]
    simp only [pow_succ', thin_scale, ih]
    ring

theorem thin_mean (s : ℝ) (n : ℕ) : thin s n (fun k => k) = n * s := by
  induction n with
  | zero => simp [thin]
  | succ n ih =>
    rw [thin, ih]
    simp only [Nat.cast_succ, thin_add, thin_const, ih]
    ring

theorem majority_increment_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    (k : ℝ) * t * tie k t ≤ majority k t := by
  induction k using Nat.twoStepInduction with
  | zero => simp [majority_zero]
  | one => simpa [majority_one, tie_one] using ht
  | more k ih _ =>
    rw [majority_next, majority_next, tie_two, Nat.cast_add, Nat.cast_ofNat]
    have h0 := tie_nonneg (by linarith) hu k
    have h1 := tie_nonneg (by linarith) hu (k+1)
    have h2 : (k+2 : ℝ) * t *
        (((k+1 : ℝ)/(k+2))*(1-t^2)*tie k t) =
        (k+1 : ℝ)*t * ((1-t^2)*tie k t) := by
      field_simp
    rw [h2]
    linarith [mul_nonneg ht h1, show 0 ≤ (k+1:ℝ)*t*t^2*tie k t by positivity]

theorem majority_count_order {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    {k m : ℕ} (h : k ≤ m) :
    (k : ℝ)*majority m t ≤ m*majority k t := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    by_cases hm : m = 0
    · have hk : k = 0 := by omega
      simp [hk, majority_zero]
    have hm' : 0 < (m : ℝ) := by positivity
    rw [majority_next, Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hm'
    linarith [mul_le_mul_of_nonneg_left ih hm'.le,
      mul_le_mul_of_nonneg_left (majority_increment_bound ht hu m) (Nat.cast_nonneg (α := ℝ) k)]

theorem single_group {s t : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (ht : 0 ≤ t) (hv : t ≤ 1) {m : ℕ} (hm : 0 < m) :
    thin s 1 (fun j => majority j (majority m t)) ≤ thin s (m*1) (fun j => majority j t) := by
  simp only [thin, majority_zero, majority_one, mul_one, mul_zero, zero_add]
  have h := thin_mono hs hu m
    (f := fun k => (majority m t) * k) (g := fun k => (m:ℝ) * majority k t)
    (by intro k hk; dsimp only; rw [mul_comm (majority m t)]; exact majority_count_order ht hv hk)
  rw [thin_scale, thin_mean, thin_scale] at h
  exact le_of_mul_le_mul_left (by linarith) (show 0 < (m:ℝ) by positivity)

-- Positive half of the arcsine law, and its symmetrization.
open intervalIntegral

def arc (f : ℝ → ℝ) := (∫ x in (0 : ℝ)..π, f (sin x)) / π

theorem arc_const (c : ℝ) : arc (fun _ => c) = c := by
  simp only [arc]
  rw [integral_const, smul_eq_mul, sub_zero]
  exact mul_div_cancel_left₀ _ pi_pos.ne'

theorem arc_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, 0 ≤ x → x ≤ 1 → f x ≤ g x) : arc f ≤ arc g := by
  apply div_le_div_of_nonneg_right _ pi_pos.le
  apply integral_mono_on pi_pos.le ((show Continuous (fun x => f (sin x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => g (sin x)) by fun_prop).intervalIntegrable _ _)
  intro x hx
  exact h _ (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2) (sin_le_one _)

theorem arc_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    arc (fun x => f x + g x) = arc f + arc g := by
  simp only [arc]
  rw [integral_add ((show Continuous (fun x => f (sin x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => g (sin x)) by fun_prop).intervalIntegrable _ _), add_div]

theorem arc_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    arc (fun x => f x - g x) = arc f - arc g := by
  simp only [arc]
  rw [integral_sub ((show Continuous (fun x => f (sin x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => g (sin x)) by fun_prop).intervalIntegrable _ _), sub_div]

theorem arc_scale (c : ℝ) (f : ℝ → ℝ) :
    arc (fun x => c * f x) = c * arc f := by
  simp only [arc]
  rw [integral_const_mul, mul_div_assoc]

theorem arc_two (k : ℕ) :
    arc (fun x => x^(k+2)) = (k+1 : ℝ)/(k+2) * arc (fun x => x^k) := by
  simp only [arc]
  rw [integral_sin_pow]
  simp only [sin_zero, sin_pi, pow_succ, mul_zero, zero_mul, sub_zero, zero_div, zero_add,
    mul_div_assoc]

theorem arc_power (k : ℕ) : 0 ≤ arc (fun x => x^k) := by
  rw [← arc_const 0]
  exact arc_mono continuous_const (by fun_prop) (by intro x hx _; exact pow_nonneg hx k)

def sym (f : ℝ → ℝ) := (arc f + arc (fun x => f (-x))) / 2

theorem sym_const (c : ℝ) : sym (fun _ => c) = c := by
  unfold sym; rw [arc_const]; ring

theorem sym_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sym (fun x => f x + g x) = sym f + sym g := by
  unfold sym
  rw [arc_add hf hg, arc_add (f := fun t => f (-t)) (g := fun t => g (-t))
    (by fun_prop) (by fun_prop)]
  ring

theorem sym_scale (c : ℝ) (f : ℝ → ℝ) :
    sym (fun x => c * f x) = c * sym f := by
  unfold sym
  rw [arc_scale, arc_scale]
  ring

theorem sym_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sym (fun x => f x - g x) = sym f - sym g := by
  unfold sym
  rw [arc_sub hf hg, arc_sub (f := fun t => f (-t)) (g := fun t => g (-t))
    (by fun_prop) (by fun_prop)]
  ring

theorem sym_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, -1 ≤ x → x ≤ 1 → f x ≤ g x) : sym f ≤ sym g := by
  unfold sym
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · exact arc_mono hf hg (by intro x hx hx'; exact h x (by linarith) hx')
  · exact arc_mono (by fun_prop) (by fun_prop)
      (by intro x hx hx'; exact h (-x) (by linarith) (by linarith))

theorem thin_continuous (s : ℝ) (n : ℕ) (f : ℕ → ℝ → ℝ) (h : ∀ k, Continuous (f k)) :
    Continuous (fun x => thin s n (fun j => f j x)) := by
  induction n generalizing f with
  | zero => exact h 0
  | succ n ih =>
    simp only [thin]
    exact (continuous_const.mul (ih f h)).add
      (continuous_const.mul (ih (fun j => f (j+1)) (fun _ => h _)))

theorem sym_thin (s : ℝ) (n : ℕ) (f : ℕ → ℝ → ℝ) (h : ∀ k, Continuous (f k)) :
    thin s n (fun k => sym (f k)) = sym (fun x => thin s n (fun j => f j x)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [thin]
    rw [sym_add (f := fun x => (1-s)*thin s n (fun j => f j x))
      (g := fun x => s*thin s n (fun j => f (j+1) x))
      (continuous_const.mul (thin_continuous s n f h))
      (continuous_const.mul (thin_continuous s n (fun j => f (j+1)) (fun j => h _))),
      sym_scale, sym_scale, ih f h, ih (fun j => f (j+1)) (fun _ => h _)]

theorem sym_power (k : ℕ) (z : ℝ) :
    sym (fun x => (z*x)^k) = (z^k + (-z)^k)/2 * arc (fun x => x^k) := by
  have h (x : ℝ) : z * -x = (-z)*x := by ring
  unfold sym
  simp only [h, mul_pow, arc_scale]
  ring

theorem tie_formula {t z : ℝ} (hz : z^2 = 1-t^2) (k : ℕ) :
    tie k t = sym (fun x => (z*x)^k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [tie_zero, pow_zero, sym_const]
  | one => rw [tie_one, sym_power]; ring
  | more k ih _ =>
    rw [tie_two, ih, sym_power, sym_power, arc_two]
    rw [pow_add, pow_add, neg_sq, hz]
    ring

def geometric : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => geometric n x + x^n

theorem geom_continuous (n : ℕ) : Continuous (geometric n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add (continuous_id.pow n)

theorem geom_identity (n : ℕ) (x : ℝ) :
    1 - x^n = (1-x) * geometric n x := by
  induction n with
  | zero => simp [geometric]
  | succ n ih => rw [geometric, mul_add, ← ih, pow_succ]; ring

theorem majority_formula {t z : ℝ} (hz : z^2 = 1-t^2) (k : ℕ) :
    majority k t = t * sym (fun x => geometric k (z*x)) := by
  induction k with
  | zero => simp [majority_zero, geometric, sym_const]
  | succ k ih =>
    rw [majority_next, ih, tie_formula hz]
    simp only [geometric]
    rw [sym_add (f := fun x => geometric k (z*x))
      ((geom_continuous k).comp (by fun_prop)) (by fun_prop), mul_add]

def diff (s : ℝ) (m n : ℕ) (x : ℝ) :=
  thin s (m*n) (fun j => geometric j x) - thin s n (fun j => geometric (m*j) x)

theorem diff_continuous (s : ℝ) (m n : ℕ) : Continuous (diff s m n) :=
  (thin_continuous s (m*n) geometric geom_continuous).sub
    (thin_continuous s n (fun j => geometric (m*j)) (fun _ => geom_continuous _))

theorem thin_geom (s x : ℝ) (m n : ℕ) :
    (1-x)*thin s n (fun j => geometric (m*j) x) = 1 - (1-s+s*x^m)^n := by
  have gt (j : ℕ) : (1-x)*geometric (m*j) x = 1 + (-1) * (x^m)^j := by
    rw [← geom_identity, pow_mul]; ring
  rw [← thin_scale]
  simp only [gt, thin_add, thin_scale, thin_const, thin_pow]
  ring

theorem diff_identity (s x : ℝ) (m n : ℕ) :
    (1-x)*diff s m n x = (1-s+s*x^m)^n - (1-s+s*x)^(m*n) := by
  have hi := thin_geom s x 1 (m*n)
  simp only [one_mul, pow_one] at hi
  rw [diff, mul_sub, hi, thin_geom]; ring

theorem sum_sign_formula (s : ℝ) {t z : ℝ} (hz : z^2 = 1-t^2) (m n : ℕ) :
    thin s (m*n) (fun k => majority k t) - thin s n (fun k => majority (m*k) t) =
      t * sym (fun x => diff s m n (z*x)) := by
  let f (j : ℕ) (x : ℝ) := geometric j (z*x)
  have h (j : ℕ) : Continuous (f j) := (geom_continuous j).comp
    (show Continuous (fun x : ℝ => z*x) by fun_prop)
  have hm := thin_continuous s (m*n) f h
  have hn := thin_continuous s n (fun j => f (m*j)) (fun j => h _)
  simp only [majority_formula hz, thin_scale, diff]
  rw [sym_sub hm hn, ← sym_thin s (m*n) f h,
    ← sym_thin s n (fun j => f (m*j)) (fun _ => h _)]
  exact (mul_sub _ _ _).symm

-- A quadratic Jensen gap for powers. The estimates use no large-sample limit.
theorem power_gap {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (n : ℕ) :
    ((n:ℝ)+1)*x^n*(y-x) ≤ y^(n+1)-x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := mul_le_mul_of_nonneg_left ih hx
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h (n+1)) (sub_nonneg.mpr h)
    rw [Nat.cast_succ, pow_succ (n := n+1), pow_succ (n := n+1)]
    simp only [pow_succ x n] at hl hh ⊢
    linarith

theorem power_jensen {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (i : ℕ) :
    ((i:ℝ)+2)*(i+1)/2 * s * (1-s) * x^i * (1-x)^2 ≤
      (1-s+s*x^(i+2)) - (1-s+s*x)^(i+2) := by
  have hb : x ≤ 1-s+s*x := by nlinarith
  induction i with
  | zero => simp only [Nat.cast_zero, pow_zero]; apply le_of_eq; ring
  | succ i ih =>
    have h0 : 0 ≤ 1-s := sub_nonneg.mpr hs'
    have hi := mul_le_mul_of_nonneg_left ih hx
    have hh : 0 ≤ (1-s+s*x^(i+2)) - (1-s+s*x)^(i+2) := le_trans (by positivity) ih
    have hk := mul_le_mul_of_nonneg_right hb hh
    have hm := power_gap hx hx' (i+1)
    rw [one_pow, Nat.cast_succ] at hm
    have hn := mul_le_mul_of_nonneg_left hm (show 0 ≤ s*(1-s)*(1-x) from
      mul_nonneg (mul_nonneg hs h0) (sub_nonneg.mpr hx'))
    rw [Nat.cast_succ, show i+1+2=i+2+1 by omega, pow_succ (n := i+2),
      pow_succ (n := i+2), pow_succ (n := i)]
    rw [pow_succ (n := i)] at hn
    linarith

theorem diff_positive {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : 0 ≤ x) (hx' : x < 1) {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ((m*n:ℕ):ℝ)*(m-1:ℝ)/2*s*(1-s)*x^(m*n-2)*(1-x) ≤ diff s m n x := by
  obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨m-2, by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  let b := 1-s+s*x
  let c := 1-s+s*x^(i+2)
  have hs0 := sub_nonneg.mpr hs'
  have hx0 := sub_nonneg.mpr hx'.le
  have hb : x ≤ b := by unfold b; nlinarith
  have hB := power_jensen hs hs' hx hx'.le i
  have h : b^(i+2) ≤ c := sub_nonneg.mp (le_trans (by positivity) hB)
  have hh := power_gap (pow_nonneg (hx.trans hb) _) h j
  have hi : (j+1:ℝ) * (x^(i+2))^j ≤ (j+1:ℝ) * (b^(i+2))^j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hx _)
      (pow_le_pow_left₀ hx hb _) _) (by positivity)
  have hlow := mul_le_mul hi hB (by positivity)
    (mul_nonneg (by positivity) (pow_nonneg (pow_nonneg (hx.trans hb) _) _))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hx')
  rw [diff_identity, pow_mul b]
  apply le_trans _ (hlow.trans hh)
  push_cast
  rw [show (i+2)*(j+1)-2 = (i+2)*j+i by rw [Nat.mul_succ]; omega, pow_add, pow_mul]
  apply le_of_eq
  ring

-- A negative argument only costs us when 1-s < s*x.
theorem negative_core {s x : ℝ} (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hx' : x ≤ 1) {m n : ℕ} (hm : 1 ≤ m) (ho : Odd m)
    (h : 0 ≤ 1-s-s*x) : 0 ≤ diff s m n (-x) := by
  apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < 1 - -x)
  rw [diff_identity, ho.neg_pow, mul_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
    pow_mul]
  apply sub_nonneg.mpr
  apply pow_le_pow_left₀ (by positivity)
  have ht : 1-s-s*x ≤ 1 := by nlinarith
  exact (pow_le_of_le_one h ht (by omega : m ≠ 0)).trans
    (by linarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one hx hx' (by omega : m ≠ 0)) hs])

theorem neg_even {s x : ℝ} (hu : s ≤ 1) (hx' : x ≤ 1)
    {m n : ℕ} (he : Even n) (h : 1-s-s*x < 0) :
    -((2*s-1)^(m*n)*x^(m*n)) ≤ (1+x) * diff s m n (-x) := by
  rw [show 1+x = 1 - -x by ring, diff_identity, mul_neg s x, ← sub_eq_add_neg]
  have hq : -(1-s-s*x) ≤ (2*s-1)*x := by nlinarith
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ -(1-s-s*x)) hq (m*n)
  rw [(he.mul_left m).neg_pow, mul_pow] at hp
  linarith [he.pow_nonneg (1-s+s*(-x)^m)]

theorem neg_odd {s x : ℝ} {m n : ℕ}
    (ho : Odd m) (hn : Odd n) (h : 1-s-s*x < 0) {r : ℝ} (hr : 0 ≤ r)
    (hpow : s*x^m - (1-s) ≤ r) :
    -r^n ≤ (1+x) * diff s m n (-x) := by
  rw [show 1+x = 1 - -x by ring, diff_identity, ho.neg_pow,
    mul_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hb := (ho.mul hn).pow_neg h
  by_cases ha : 0 ≤ 1-s-s*x^m
  · linarith [pow_nonneg ha n, pow_nonneg hr n]
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ -(1-s-s*x^m))
    (by linarith : -(1-s-s*x^m) ≤ r) n
  rw [hn.neg_pow] at he
  linarith

def allowance (s : ℝ) (m : ℕ) := (m-1 : ℝ)/2*s*(1-s)

theorem allowance_bound {s : ℝ} (hs : 1/2 < s) (hu : s ≤ 4/5)
    {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (he : 5 ≤ k ∨ 5 ≤ m) :
    (2*s-1)^k ≤ allowance s m := by
  have h1 : 0 ≤ 2*s-1 := by linarith
  have h2 : 2*s-1 ≤ 3/5 := by linarith
  have h3 : (4 : ℝ)/25 ≤ s*(1-s) := by nlinarith
  have h4 : allowance s m = ((m:ℝ)-1)/2 * (s*(1-s)) := by unfold allowance; ring
  rw [h4]
  rcases he with h | h
  · apply le_trans (pow_le_pow_of_le_one h1 (by linarith) h)
    apply le_trans (pow_le_pow_left₀ h1 h2 _)
    have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith
  · apply le_trans (pow_le_pow_of_le_one h1 (by linarith) hk)
    apply le_trans (pow_le_pow_left₀ h1 h2 _)
    have hm' : 5 ≤ (m:ℝ) := by exact_mod_cast h
    nlinarith

theorem diff_negative {s x : ℝ} (hs : 0 ≤ s) (hu : s ≤ 4/5)
    (hx : 0 ≤ x) (hx' : x ≤ 1) {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 2 ≤ n)
    (hex : m ≠ 3 ∨ n ≠ 3) :
    -(allowance s m / 2 * x^(m*n-2)) ≤ diff s m n (-x) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hR : 0 ≤ allowance s m :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by norm_num)) hs) (by linarith)
  by_cases h : 0 ≤ 1-s-s*x
  · exact le_trans (neg_nonpos.mpr (by positivity))
      (negative_core hs hx hx' (by omega) ho h)
  have hl : 1/2 < s := by nlinarith
  have hu' : s ≤ 1 := by linarith
  have hL : 0 ≤ 2*s-1 := by linarith
  have hk : 6 ≤ m*n := Nat.mul_le_mul hm hn
  have hbase : -(allowance s m * x^(m*n)) ≤ (1+x)*diff s m n (-x) := by
    rcases Nat.even_or_odd n with he | he
    · have hcost := allowance_bound hl hu hm (by omega : 3 ≤ m*n) (Or.inl (by omega))
      apply le_trans _ (neg_even hu' hx' he (lt_of_not_ge h))
      exact neg_le_neg (mul_le_mul_of_nonneg_right hcost (by positivity))
    · have hcost : (2*s-1)^n ≤ allowance s m := by
        rw [Nat.odd_iff] at ho he
        exact allowance_bound hl hu hm (by omega) (by omega)
      have hpow : s*x^m-(1-s) ≤ (2*s-1)*x^m := by
        nlinarith [pow_le_one₀ hx hx' (n := m)]
      apply le_trans _ (neg_odd ho he (lt_of_not_ge h) (by positivity) hpow)
      rw [mul_pow, ← pow_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hcost (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 1+x by positivity)
  apply le_trans _ hbase
  have hpow : x^(m*n) = x^(m*n-2) * x^2 := by
    rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ m*n by omega)]
  rw [hpow]
  have hbound : x^2 ≤ (1+x)/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ allowance s m * x^(m*n-2) by positivity)]

theorem arc_scaled (z : ℝ) (k : ℕ) :
    arc (fun x => (z*x)^k) = z^k * arc (fun x => x^k) := by
  simp only [mul_pow, arc_scale]

theorem arc_compare {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (k : ℕ) :
    ((k:ℝ)+2) * arc (fun x => (z*x)^(k+2)) ≤
      ((k:ℝ)+1) * arc (fun x => (z*x)^k) := by
  rw [arc_scaled, arc_scaled, arc_two]
  have h : (k+2:ℝ) * (((k+1:ℝ)/(k+2))) = k+1 := by field_simp
  have e : z^(k+2) ≤ z^k := pow_le_pow_of_le_one hz hz' (by omega)
  calc
    _ = ((k:ℝ)+2)*(((k+1:ℝ)/(k+2))) * z^(k+2)*arc (fun x => x^k) := by ring
    _ ≤ _ := by
      rw [h, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (arc_power k))
        (by positivity)

theorem combined {s t : ℝ} (hs : 0 ≤ s) (hu : s ≤ 4/5)
    (ht : 0 ≤ t) (ht' : t < 1) {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 2 ≤ n)
    (hex : m ≠ 3 ∨ n ≠ 3) {k : ℕ} (hk : k + 2 = m*n) :
    allowance s m / 2 * (((k:ℝ)+1)*t^k - ((k:ℝ)+2)*t^(k+2)) ≤
    diff s m n t + diff s m n (-t) := by
  have hp := diff_positive hs (by linarith) ht ht' (by omega : 2 ≤ m) (by omega : 1 ≤ n)
  have hN := diff_negative hs hu ht ht'.le hm ho hn hex
  have hsub : m*n-2 = k := by omega
  have hmul : ((m*n:ℕ):ℝ) = k+2 := by exact_mod_cast hk.symm
  rw [hsub, hmul] at hp
  rw [hsub] at hN
  rw [pow_add]
  have hr : 0 ≤ allowance s m := by
    have h1 : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega))
    have h2 : 0 ≤ 1-s := by linarith
    unfold allowance; positivity
  have ht2 := mul_nonneg (show 0 ≤ allowance s m * (k + 2) * t^k by positivity)
    (sq_nonneg (1-t))
  unfold allowance at hN ht2 ⊢
  linarith

theorem sym_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 ≤ t → t < 1 → g t ≤ f t + f (-t))
    (hc : 0 ≤ arc (fun x => g (z*x))) : 0 ≤ sym (fun x => f (z*x)) := by
  let up (x : ℝ) := f (z*x)
  let down (x : ℝ) := f (z*(-x))
  have h1 : Continuous up := by unfold up; fun_prop
  have h2 : Continuous down := by unfold down; fun_prop
  have hl : 0 ≤ arc up + arc down := by
    rw [← arc_add h1 h2]
    apply hc.trans
    apply arc_mono (by fun_prop) (h1.add h2)
    intro x hx hx'
    have he : z*x < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hz hx') hz'
    simp only [up, down, mul_neg]
    exact h _ (by positivity) he
  exact div_nonneg hl (by norm_num)

theorem sym_ordinary {s z : ℝ} (hs : 0 ≤ s) (hu : s ≤ 4/5)
    (hz : 0 ≤ z) (hz' : z < 1) {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 2 ≤ n)
    (hex : m ≠ 3 ∨ n ≠ 3) : 0 ≤ sym (fun x => diff s m n (z*x)) := by
  let k := m * n - 2
  have hmn : 6 ≤ m * n := Nat.mul_le_mul hm hn
  have hk : k + 2 = m*n := Nat.sub_add_cancel (by omega)
  apply sym_bound hz hz' (diff_continuous s m n)
    (g := fun t => allowance s m / 2 * (((k:ℝ)+1)*t^k - ((k:ℝ)+2)*t^(k+2)))
    (by fun_prop) (fun _ ht ht' => combined hs hu ht ht' hm ho hn hex hk)
  have hr : 0 ≤ allowance s m := by
    have h1 : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega))
    have h2 : 0 ≤ 1-s := by linarith
    unfold allowance; positivity
  simp only [arc_scale]
  rw [arc_sub (by fun_prop) (by fun_prop), arc_scale, arc_scale]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (arc_compare hz hz'.le k))

-- The small exceptional pair (m,n)=(3,3) near the sharp disagreement cap.
theorem triple_square {s t : ℝ} (ha : 1/2 ≤ s) (hb : s ≤ 4/5)
    (ht : 0 ≤ t) (ht' : t < 1) :
    3*t^6 + 18/5*t^5*(1-t) ≤
      (1-s+s*t^3)^2 + (1-s+s*t^3)*(1-s+s*t)^3 + ((1-s+s*t)^3)^2 := by
  let x := 1-s+s*t^3
  let y := (1-s+s*t)^3
  have hs : 0 ≤ s := by linarith
  have hs' : s ≤ 1 := by linarith
  have hu : 0 ≤ 1-t := by linarith
  have hw : 0 ≤ 1-s := by linarith
  have hy : t^3 + 3/5*t^2*(1-t) ≤ y := by
    have h := power_gap ht (by nlinarith : t ≤ 1-s+s*t) 2
    norm_num at h
    unfold y
    linarith [mul_nonneg (show 0 ≤ 4/5-s by linarith)
      (show 0 ≤ t^2 * (1-t) by positivity)]
  have hxy : y ≤ x := by
    have hp := power_jensen hs hs' ht ht'.le 1
    norm_num at hp
    exact sub_nonneg.mp (le_trans (by positivity) hp)
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have hr : (t^3+3/5*t^2*(1-t))^2 ≤ y^2 := pow_le_pow_left₀ (by positivity) hy _
  change _ ≤ x^2 + x*y + y^2
  linarith [pow_le_pow_left₀ hy0 hxy 2, mul_le_mul_of_nonneg_right hxy hy0,
    sq_nonneg (3/5*t^2*(1-t))]

theorem triple_positive {s t : ℝ} (ha : 1/2 ≤ s) (hb : s ≤ 4/5)
    (ht : 0 ≤ t) (ht' : t < 1) :
    (4/25)*(9/2*(t^7-t^9)+27/10*(t^7-2*t^9+t^11)) ≤ diff s 3 3 t := by
  have hs : 0 ≤ s := by linarith
  have hw : 0 ≤ 1-s := by linarith
  have h0 : 0 < 1-t := by linarith
  have hlow : (12/25)*t*(1-t)^2 ≤ (1-s+s*t^3)-(1-s+s*t)^3 := by
    have h := power_jensen hs (by linarith) ht ht'.le 1
    norm_num at h
    have hsw : 4/25 ≤ s*(1-s) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hsw (show 0 ≤ t*(1-t)^2 by positivity)]
  have hf := mul_le_mul hlow (triple_square ha hb ht ht') (by positivity)
    (le_trans (by positivity) hlow)
  have hd : (4/25)*(9*t^7*(1-t)+54/5*t^6*(1-t)^2) ≤ diff s 3 3 t := by
    apply le_of_mul_le_mul_left _ h0
    rw [diff_identity]
    norm_num
    linarith
  apply le_trans _ hd
  have hc : t*(1+t)^2 ≤ 4 := by
    apply le_trans (mul_le_of_le_one_left (sq_nonneg _) ht'.le)
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ t^6*(1-t)^2 by positivity),
    show 0 ≤ t^7*(1-t)^2 by positivity]

theorem triple_negative {s t : ℝ} (ha : 1/2 ≤ s) (hb : s ≤ 4/5)
    (ht : 0 ≤ t) (ht' : t < 1) :
    -(27/250*t^11) ≤ diff s 3 3 (-t) := by
  have hs : 0 ≤ s := by linarith
  have ho : Odd 3 := by decide
  by_cases h : 0 ≤ 1-s-s*t
  · exact le_trans (neg_nonpos.mpr (by positivity))
      (negative_core hs ht ht'.le (by norm_num) ho h)
  have hb' : s*t^3 - (1-s) ≤ 3/5*t^4 := by
    have hi : 4*t^3-1 ≤ 3*t^4 := by
      linarith [show 0 ≤ (1-t)^2*(1+2*t+3*t^2) by positivity]
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ 1+t^3 by positivity)]
  have he := neg_odd ho ho (lt_of_not_ge h) (by positivity) hb'
  apply le_of_mul_le_mul_left _ (show 0 < 1+t by positivity)
  linarith [mul_le_mul_of_nonneg_right ht'.le (pow_nonneg ht 11)]

def cubicBound (t : ℝ) : ℝ := 144/125*t^7 - 198/125*t^9 + 81/250*t^11

theorem triple_bound {s t : ℝ} (ha : 1/2 ≤ s) (hb : s ≤ 4/5)
    (ht : 0 ≤ t) (ht' : t < 1) :
    cubicBound t ≤ diff s 3 3 t + diff s 3 3 (-t) := by
  unfold cubicBound
  linarith [triple_positive ha hb ht ht', triple_negative ha hb ht ht']

theorem arc_scaled_two (z : ℝ) (k : ℕ) :
    ((k:ℝ)+2) * arc (fun x => (z*x)^(k+2)) =
      ((k:ℝ)+1)*z^2 * arc (fun x => (z*x)^k) := by
  rw [arc_scaled, arc_scaled, arc_two, pow_add]
  field_simp

theorem arc_triple {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ arc (fun x => cubicBound (z*x)) := by
  have h7 := arc_scaled_two z 7
  have h9 := arc_scaled_two z 9
  norm_num at h7 h9
  have hp : 0 ≤ arc (fun x => (z*x)^7) := by
    rw [arc_scaled]
    exact mul_nonneg (by positivity) (arc_power _)
  have hx : 0 ≤ 144/125 - 198/125*(8/9)*z^2 + 81/250*(80/99)*z^4 := by
    linarith [show z^2 ≤ 1 by nlinarith, sq_nonneg (1-z^2)]
  unfold cubicBound
  rw [arc_add (by fun_prop) (by fun_prop), arc_sub (by fun_prop) (by fun_prop)]
  simp only [arc_scale]
  linarith [mul_nonneg hx hp, congrArg (fun x => z^2*x) h7]

theorem integrated_gap {s z : ℝ} (hs : 0 ≤ s) (hu : s ≤ 4/5)
    (hz : 0 ≤ z) (hz' : z < 1) {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 2 ≤ n) :
    0 ≤ sym (fun x => diff s m n (z*x)) := by
  by_cases he : m ≠ 3 ∨ n ≠ 3
  · exact sym_ordinary hs hu hz hz' hm ho hn he
  push Not at he
  obtain ⟨rfl,rfl⟩ := he
  rcases le_total (1/2) s with h | h
  · exact sym_bound hz hz' (diff_continuous s 3 3) (g := cubicBound)
      (by unfold cubicBound; fun_prop) (fun _ ht ht' => triple_bound h hu ht ht')
      (arc_triple hz hz'.le)
  apply sym_bound hz hz' (diff_continuous s 3 3) (g := fun _ => 0) continuous_const
  · intro t ht ht'
    have h1 := diff_positive hs (by linarith) ht ht' (by decide : 2 ≤ 3) (by decide : 1 ≤ 3)
    have h2 : 0 ≤ 1-s-s*t := by nlinarith
    have h3 := negative_core hs ht ht'.le (by decide) ho (n := 3) h2
    have hw : 0 ≤ 1-s := by linarith
    have ht0 : 0 < 1-t := by linarith
    exact add_nonneg (le_trans (by norm_num; positivity) h1) h3
  · exact (arc_const 0).ge

theorem spread_advantage {s t : ℝ} (hs : 0 ≤ s) (hu : s ≤ 4/5)
    (ht : 0 < t) (hv : t < 1) {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    thin s n (fun k => majority k (majority m t)) ≤
      thin s (m*n) (fun k => majority k t) := by
  have h1 : s ≤ 1 := by linarith
  by_cases h : n = 1
  · subst n
    exact single_group hs h1 ht.le hv.le (by omega)
  have he : (√(1-t^2))^2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
  have hz : √(1-t^2) < 1 := by nlinarith [Real.sqrt_nonneg (1-t^2)]
  have hx := integrated_gap hs hu (Real.sqrt_nonneg _) hz hm ho (show 2 ≤ n by omega)
  have hf := mul_nonneg ht.le hx
  rw [← sum_sign_formula _ he] at hf
  exact (thin_mono hs h1 n (fun k _ => pooled ht.le hv m k)).trans (sub_nonneg.mp hf)

-- The tie probability of the unbiased lazy walk.
def moment (r : ℝ) (k : ℕ) := sym (fun x => (1-r+r*x)^k)

theorem arc_moment (c w : ℝ) (k : ℕ) :
    (2*(k : ℝ)+3)*w * arc (fun x => (w+c*x)^(k+1)) +
      ((k : ℝ)+1)*(c^2-w^2) * arc (fun x => (w+c*x)^k) -
      ((k : ℝ)+2) * arc (fun x => (w+c*x)^(k+2)) =
        -2*c*w^(k+1)/π := by
  let f (x : ℝ) := (2*(k : ℝ)+3)*w*(w+c*x)^(k+1) +
    ((k : ℝ)+1)*(c^2-w^2)*(w+c*x)^k - ((k : ℝ)+2)*(w+c*x)^(k+2)
  let g (x : ℝ) := c*cos x*(w+c*sin x)^(k+1)
  have hd (x : ℝ) : HasDerivAt g (f (sin x)) x := by
    have hx := ((Real.hasDerivAt_cos x).const_mul c).mul
      ((((Real.hasDerivAt_sin x).const_mul c).const_add w).pow (k+1))
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hx
    have he : f (sin x) = c * -sin x * (w + c * sin x) ^ (k + 1) +
        c * cos x * (((k : ℝ) + 1) * (w + c * sin x) ^ k * (c * cos x)) := by
      unfold f
      rw [pow_add, pow_add (w+c*sin x) k 2]
      linear_combination -(c^2*((k : ℝ)+1)*(w+c*sin x)^k) * Real.cos_sq' x
    rw [he]
    exact hx
  have hi : arc f = -2*c*w^(k+1)/π := by
    rw [arc, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g)
      (f' := fun x => f (sin x)) (fun x _ => hd x)
      ((show Continuous (fun x => f (sin x)) by unfold f; fun_prop).intervalIntegrable _ _)]
    simp only [g, sin_pi, sin_zero, cos_pi, cos_zero, mul_zero, add_zero]
    ring
  unfold f at hi
  rw [arc_sub (f := fun x => (2*(k : ℝ)+3)*w*(w+c*x)^(k+1) +
      ((k : ℝ)+1)*(c^2-w^2)*(w+c*x)^k) (by fun_prop) (by fun_prop),
    arc_add (f := fun x => (2*(k : ℝ)+3)*w*(w+c*x)^(k+1)) (by fun_prop) (by fun_prop),
    arc_scale, arc_scale, arc_scale] at hi
  exact hi

theorem moment_rec (r : ℝ) (k : ℕ) :
    ((k : ℝ)+2)*moment r (k+2) =
      (2*(k : ℝ)+3)*(1-r)*moment r (k+1) + ((k : ℝ)+1)*(2*r-1)*moment r k := by
  have hx := arc_moment r (1-r) k
  have hy := arc_moment (-r) (1-r) k
  have he (x : ℝ) : r * -x = -r*x := by ring
  simp only [moment, sym, he]
  linear_combination -(1/2)*hx - (1/2)*hy

theorem moment_zero (r : ℝ) : moment r 0 = 1 := by
  simp only [moment, pow_zero, sym_const]

theorem moment_one (r : ℝ) : moment r 1 = 1-r := by
  simp only [moment, pow_one]
  rw [sym_add (f := fun _ => 1-r) continuous_const (by fun_prop), sym_const]
  have hm := sym_power 1 r
  simp only [pow_one] at hm
  rw [hm]
  ring

theorem moment_pos {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) (k : ℕ) : 0 < moment r k := by
  have he : moment r k = thin r k (fun j => tie j 0) := by
    simp only [tie_formula (t := 0) (z := 1) (by norm_num), one_mul]
    rw [sym_thin r k (fun j x => x^j) (by intro; fun_prop)]
    simp only [thin_pow, moment]
  have ht : thin r k (fun j => (0 : ℝ)^j) ≤ thin r k (fun j => tie j 0) := by
    apply thin_mono hr hl.le
    intro j _
    cases j with
    | zero => simp [tie_zero]
    | succ i => rw [zero_pow (by omega)]; exact tie_nonneg (by norm_num) (by norm_num) _
  rw [he]
  rw [thin_pow, mul_zero, add_zero] at ht
  exact lt_of_lt_of_le (pow_pos (by linarith : 0 < 1-r) _) ht

theorem moment_odd {r q : ℝ} (h : q ≤ r) {n : ℕ} (ho : Odd n) :
    moment r n ≤ moment q n := by
  apply sym_mono (by fun_prop) (by fun_prop)
  intro x _ hx
  exact ho.pow_le_pow.mpr (by nlinarith)

theorem moment_even {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (he : Even n) :
    moment r (n+1) ≤ moment r n := by
  apply sym_mono (by fun_prop) (by fun_prop)
  intro x _ hx
  rw [pow_succ]
  exact mul_le_of_le_one_right (he.pow_nonneg _) (by nlinarith)

theorem moment_small {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2) (n : ℕ) :
    moment r (n+1) ≤ moment r n := by
  apply sym_mono (by fun_prop) (by fun_prop)
  intro x h hx
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (by nlinarith) n) (by nlinarith)

-- Finite checks in the recurrence. All coefficients of the displayed
-- homogeneous polynomials in x and 1-x are nonnegative.

theorem moment_two (r : ℝ) : moment r 2 = 3*r^2/2-2*r+1 := by
  have h := moment_rec r 0
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
  rw [moment_one, moment_zero] at h
  linear_combination 1/2 * h

theorem moment_three (r : ℝ) : moment r 3 = -5*r^3/2+9*r^2/2-3*r+1 := by
  have h := moment_rec r 1
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
  rw [moment_two, moment_one] at h
  linear_combination 1/3 * h

theorem moment_four (r : ℝ) : moment r 4 = 35*r^4/8-10*r^3+9*r^2-4*r+1 := by
  have h := moment_rec r 2
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
  rw [moment_three, moment_two] at h
  linear_combination 1/4 * h

theorem moment_five (r : ℝ) : moment r 5 = -63*r^5/8+175*r^4/8-25*r^3+15*r^2-5*r+1 := by
  have h := moment_rec r 3
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
  rw [moment_four, moment_three] at h
  linear_combination 1/5 * h

theorem moment_six (r : ℝ) : moment r 6 = 231*r^6/16-189*r^5/4+525*r^4/8-50*r^3+45*r^2/2-6*r+1 := by
  have h := moment_rec r 4
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
  rw [moment_five, moment_four] at h
  linear_combination 1/6 * h

theorem moment_seven (r : ℝ) : moment r 7 = -429*r^7/16+1617*r^6/16-1323*r^5/8+1225*r^4/8-175*r^3/2+63*r^2/2-7*r+1 := by
  have h := moment_rec r 5
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
  rw [moment_six, moment_five] at h
  linear_combination 1/7 * h

theorem moment_eight (r : ℝ) : moment r 8 = 6435*r^8/128-429*r^7/2+1617*r^6/4-441*r^5+1225*r^4/4-140*r^3+42*r^2-8*r+1 := by
  have h := moment_rec r 6
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
  rw [moment_seven, moment_six] at h
  linear_combination 1/8 * h

theorem moment_1_3 {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) :
    moment r 3 ≤ moment r 1 := by
  let x := 5*r/4
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y x; linarith
  have h : moment r 1 - moment r 3 =
      8/25*x^2*y^1 + 8/5*x^1*y^2 := by
    rw [moment_one, moment_three]
    unfold y x
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem moment_3_5 {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) :
    moment r 5 ≤ moment r 3 := by
  let x := 5*r/4
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y x; linarith
  have h : moment r 3 - moment r 5 =
      64/3125*x^6 + 1064/3125*x^5*y^1 + 32/25*x^4*y^2 +
      16/25*x^3*y^3 + 32/25*x^2*y^4 + 8/5*x^1*y^5 := by
    rw [moment_three, moment_five]
    unfold y x
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem moment_3_6 {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) :
    moment r 6 ≤ moment r 3 := by
  let x := 5*r/4
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y x; linarith
  have h : moment r 3 - moment r 6 =
      284/15625*x^6 + 1884/3125*x^5*y^1 + 24/25*x^4*y^2 +
      56/25*x^3*y^3 + 12/25*x^2*y^4 + 12/5*x^1*y^5 := by
    rw [moment_three, moment_six]
    unfold y x
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem moment_5_7 {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) :
    moment r 7 ≤ moment r 5 := by
  let x := 5*r/4
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y x; linarith
  have h : moment r 5 - moment r 7 =
      1536/78125*x^8 + 20776/78125*x^7*y^1 + 15248/15625*x^6*y^2 +
      856/625*x^5*y^3 + 96/25*x^4*y^4 + 56/25*x^3*y^5 +
      16/25*x^2*y^6 + 8/5*x^1*y^7 := by
    rw [moment_five, moment_seven]
    unfold y x
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem moment_7_8 {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) :
    moment r 8 ≤ moment r 7 := by
  let x := 5*r/4
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y x; linarith
  have h : moment r 7 - moment r 8 =
      348/78125*x^10 + 12708/78125*x^9*y^1 + 20592/78125*x^8*y^2 +
      147952/78125*x^7*y^3 + 39144/15625*x^6*y^4 + 1848/625*x^5*y^5 +
      112/25*x^4*y^6 + 48/25*x^3*y^7 + 12/25*x^2*y^8 +
      4/5*x^1*y^9 := by
    rw [moment_seven, moment_eight]
    unfold y x
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem propagate {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) (k : ℕ)
    (h : moment r (k+1) ≤ moment r k) :
    moment r (k+2+1) ≤ moment r (k+2) := by
  by_cases hs : r ≤ 1/2
  · exact moment_small hr hs _
  let p := (k : ℝ)+2
  let d := 2*r-1
  have hd : 0 ≤ d := by unfold d; linarith
  have hp : 0 < p := by unfold p; positivity
  have ha : (p-r)*moment r (k+1) ≤ p*moment r (k+2) := by
    unfold p
    rw [moment_rec]
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ ((k : ℝ)+1)*(2*r-1) by
      exact mul_nonneg (by positivity) hd)
    linarith only [hh]
  have hb : p*(p*d) ≤ (p*d+r)*(p-r) := by
    have hx : 0 ≤ 2*p*(1-r)-r := by
      have h1 : 2 ≤ p := by unfold p; linarith [(Nat.cast_nonneg (α := ℝ) k)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1-r by linarith)]
    unfold d
    linarith only [mul_nonneg hr hx]
  have hc := mul_le_mul_of_nonneg_right hb (moment_pos hr (by linarith) (k+1)).le
  have he := mul_le_mul_of_nonneg_left ha (show 0 ≤ p*d+r by positivity)
  have hf : (p*d)*moment r (k+1) ≤ (p*d+r)*moment r (k+2) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [he, hc]
  have hg := moment_rec r (k+1)
  rw [Nat.cast_succ] at hg
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)+3 by positivity)
  unfold p d at hf
  linarith only [hg, hf]

theorem moment_tail {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) (k : ℕ)
    (hk : 7 ≤ k) : moment r (k+1) ≤ moment r k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j using Nat.twoStepInduction with
  | zero => exact moment_7_8 hr hu
  | one => exact moment_even hr (by decide : Even 8)
  | more i ih _ =>
    rw [← Nat.add_assoc 7 i 2]
    exact propagate hr hu _ ih

theorem moment_later {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) {k l : ℕ}
    (hk : 7 ≤ k) (hl : k ≤ l) : moment r l ≤ moment r k := by
  induction l, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih => exact (moment_tail hr hu _ (hk.trans h)).trans ih

theorem after_three {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 4/5) {k : ℕ}
    (hk : 3 ≤ k) (h4 : k ≠ 4) : moment r k ≤ moment r 3 := by
  by_cases he : k = 3
  · exact he ▸ le_rfl
  by_cases hf : k = 5
  · subst k; exact moment_3_5 hr hu
  by_cases hg : k = 6
  · subst k; exact moment_3_6 hr hu
  exact ((moment_later hr hu le_rfl (show 7 ≤ k by omega)).trans
    (moment_5_7 hr hu)).trans (moment_3_5 hr hu)

theorem moment_compare {r q : ℝ} (hq : 0 ≤ q) (h : q ≤ r) (hu : r ≤ 4/5)
    {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    moment r (m*n) ≤ moment q n := by
  have hr := hq.trans h
  have hb : 3*n ≤ m*n := Nat.mul_le_mul_right n hm
  by_cases he : n = 1
  · subst n
    rw [mul_one]
    obtain ⟨i, hi⟩ := ho
    exact ((after_three hr hu hm (by omega)).trans (moment_1_3 hr hu)).trans
      (moment_odd h (by decide : Odd 1))
  have hx : ∃ j, Odd j ∧ n ≤ j ∧ j ≤ n+1 ∧ moment q j ≤ moment q n := by
    rcases Nat.even_or_odd n with he' | ho'
    · refine ⟨n+1, ?_, by omega, le_rfl, moment_even hq he'⟩
      obtain ⟨i, hi⟩ := he'
      exact ⟨i, by omega⟩
    · exact ⟨n, ho', le_rfl, by omega, le_rfl⟩
  obtain ⟨j, hj, hj1, hj2, hj3⟩ := hx
  refine le_trans ?_ ((moment_odd h hj).trans hj3)
  obtain ⟨i, hi⟩ := hj
  by_cases hc : j = 3
  · rw [hc]; exact after_three hr hu (by omega) (by omega)
  by_cases hd : j = 5
  · rw [hd]
    exact (moment_later hr hu le_rfl (show 7 ≤ m*n by omega)).trans (moment_5_7 hr hu)
  exact moment_later hr hu (by omega) (by omega)

def active (s z : ℝ) := s*z/(1-s+s*z)

theorem normalize_ties {s t z : ℝ} (hz : z^2 = 1-t^2) (hp : 0 < 1-s+s*z) (n : ℕ) :
    thin s n (fun j => tie j t) = (1-s+s*z)^n * moment (active s z) n := by
  have he (x : ℝ) :
      1-s+s*(z*x) = (1-s+s*z)*(1-active s z+active s z*x) := by
    unfold active
    field_simp
    ring
  simp only [tie_formula hz]
  rw [sym_thin s n (fun j x => (z*x)^j) (by intro; fun_prop), moment, ← sym_scale]
  congr 1
  funext x
  rw [thin_pow, he, mul_pow]

theorem active_order {s z Z : ℝ} (hs : 0 < s) (hu : s < 1)
    (hz : 0 ≤ Z) (hle : Z ≤ z) (h1 : z ≤ 1) :
    0 ≤ active s Z ∧ active s Z ≤ active s z ∧ active s z ≤ s := by
  have hw : 0 < 1-s := by linarith
  have hi : 0 ≤ z := hz.trans hle
  have hp : 0 < 1-s+s*z := by positivity
  have hP : 0 < 1-s+s*Z := by positivity
  unfold active
  refine ⟨by positivity, (div_le_div_iff₀ hP hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · linarith only [mul_nonneg (mul_nonneg hs.le hw.le) (sub_nonneg.mpr hle)]
  · linarith only [mul_nonneg (mul_nonneg hs.le hw.le) (sub_nonneg.mpr h1)]

theorem scale_strict {s z Z : ℝ} (hs : 0 < s) (hu : s < 1)
    (hz : 0 < z) (h1 : z < 1) {m : ℕ} (hm : 3 ≤ m) (h : z^m ≤ Z) :
    (1-s+s*z)^m < 1-s+s*Z := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [Nat.add_comm] at hi
  rw [hi] at h ⊢
  have hw : 0 < 1-s := by linarith
  have hx : 0 < 1-z := by linarith
  have he := power_jensen hs.le hu.le hz.le h1.le i
  have hp : 0 < 1-s+s*z^(i+2) - (1-s+s*z)^(i+2) :=
    lt_of_lt_of_le (by positivity) he
  linarith only [hp, mul_le_mul_of_nonneg_left h hs.le]

theorem spread_ties {s t : ℝ} (hs : 0 < s) (hu : s ≤ 4/5)
    (ht : 0 < t) (hv : t < 1) {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    thin s (m*n) (fun k => tie k t) < thin s n (fun k => tie k (majority m t)) := by
  let z := √(1-t^2)
  let Z := √(1-(majority m t)^2)
  have hg := majority_increases ht.le hv.le m (by omega)
  have hm1 := majority_le (by linarith) hv.le m
  have he : z^2 = 1-t^2 := Real.sq_sqrt (by nlinarith)
  have hE : Z^2 = 1-(majority m t)^2 := Real.sq_sqrt (by nlinarith)
  have hz : 0 < z := Real.sqrt_pos.mpr (by nlinarith)
  have h1 : z < 1 := by nlinarith
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hle : Z ≤ z := by nlinarith
  have ha : z^m ≤ Z := by
    have h0 : (z^m)^2 ≤ Z^2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, he, hE]
      exact block_affinity ht.le hv.le _
    nlinarith
  have hw : 0 < 1-s := by linarith
  have hp : 0 < 1-s+s*z := by positivity
  have hP : 0 < 1-s+s*Z := by positivity
  obtain ⟨h0, hq, hr⟩ := active_order hs (by linarith) hZ hle h1.le
  have hc := moment_compare h0 hq (hr.trans hu) hm ho hn
  have hM := moment_pos (h0.trans hq) (by linarith) (m*n)
  have hmass := scale_strict hs (by linarith) hz h1 hm ha
  rw [normalize_ties he hp, normalize_ties hE hP, pow_mul]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ hmass (pow_nonneg hp.le m) (by omega : n ≠ 0)) hM)
    (mul_le_mul_of_nonneg_left hc (pow_nonneg hP.le _))

theorem noisy_spread {s t : ℝ} (hs : 0 < s) (hu : s ≤ 4/5)
    (ht : 0 < t) (hv : t < 1) {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    wins s (majority m t) n < wins s t (m*n) := by
  have hA := spread_advantage hs.le hu ht hv hm ho hn
  have hT := spread_ties hs hu ht hv hm ho hn
  linarith only [hA, hT, wins_decomposition s t (m*n), wins_decomposition s (majority m t) n]

theorem noiseless_walk (n : ℕ) (f : ℤ → ℝ) : walk 1 n f = f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih]
    norm_num [pos, neg]

theorem noiseless_wins (s : ℝ) (n : ℕ) : wins s 1 n = 1-(1-s)^n := by
  have he (k : ℕ) : walk 1 k (fun j => if 0 < j then 1 else 0) = 1 + (-1)*(0:ℝ)^k := by
    rw [noiseless_walk]
    cases k with
    | zero => norm_num
    | succ j => simp
  simp only [wins, he, thin_add, thin_scale, thin_const, thin_pow, mul_zero, add_zero]
  ring

theorem spread {s t : ℝ} (hs : 0 < s) (hu : s ≤ 4/5)
    (ht : 0 < t) (hv : t ≤ 1) {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    wins s (majority m t) n < wins s t (m*n) := by
  rcases hv.eq_or_lt with h | h
  · subst t
    have he : majority m 1 = 1 := le_antisymm (majority_le (by norm_num) le_rfl m)
      (majority_increases zero_le_one le_rfl m (by omega))
    have hg : 3*n ≤ m*n := Nat.mul_le_mul_right _ hm
    rw [he, noiseless_wins, noiseless_wins]
    exact sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ (by linarith : 0 < 1-s)
      (by linarith) (by omega : n < m*n)) _
  exact noisy_spread hs hu ht h hm ho hn

def bias (a b u v : ℝ) := (a*u-b*v)/(a+b)

theorem bias_pos {a b u v : ℝ} (hb : 0 ≤ b) (ha : b < a) (hv : 0 < v)
    (hu : v ≤ u) : 0 < bias a b u v := by
  apply div_pos _ (by linarith)
  exact sub_pos.mpr (lt_of_lt_of_le (mul_lt_mul_of_pos_right ha hv)
    (mul_le_mul_of_nonneg_left hu (by linarith)))

theorem bias_le {a b u v : ℝ} (hb : 0 ≤ b) (ha : b < a) (hv : 0 < v)
    (hu : v ≤ u) : bias a b u v ≤ u := by
  exact (div_le_iff₀ (by linarith : 0 < a+b)).mpr (by nlinarith)

theorem compare_bias {a b u v : ℝ} (hb : 0 ≤ b) (ha : b < a)
    (hv : 0 < v) (hu : v ≤ u) (h1 : u ≤ 1) (m : ℕ) :
    bias a b (majority m u) (majority m v) ≤ majority m (bias a b u v) := by
  let d := bias a b u v
  have hs : 0 < a+b := by linarith
  have hd : 0 < d := bias_pos hb ha hv hu
  have hdu : d ≤ u := bias_le hb ha hv hu
  have he : (a+b)*d = a*u-b*v := by
    unfold d bias
    field_simp
  have hr := mul_le_mul_of_nonneg_left (ratio_order hv.le hu h1 m) hb
  have hq := mul_le_mul_of_nonneg_left (ratio_order hd.le hdu h1 m) hs.le
  apply (div_le_iff₀ hs).mpr
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith)
  change u * _ ≤ u * (majority m d * (a+b))
  linarith only [hr, hq, congrArg (fun z : ℝ => z*majority m u) he]

theorem ordered_votes {u v : ℝ} (hv : 0 < v) (hu : v ≤ u) (h1 : u ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    0 < majority m v ∧ majority m v ≤ majority m u ∧ majority m u ≤ 1 :=
  ⟨hv.trans_le (majority_increases hv.le (hu.trans h1) _ hm),
    majority_mono (by linarith) hu h1 _, majority_le (by linarith) h1 _⟩

-- Every fixed positive number of groups. Ties are failures.
theorem exclusive_comparison {a b u v : ℝ} (hb : 0 ≤ b) (ha : b < a) (hs : a+b ≤ 4/5)
    (hv : 0 < v) (hu : v ≤ u) (h1 : u ≤ 1) {m n : ℕ}
    (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    wins (a+b) (bias a b (majority m u) (majority m v)) n <
      wins (a+b) (bias a b u v) (m*n) := by
  have hp : 0 < a+b := by linarith
  have hd := bias_pos hb ha hv hu
  have hd1 := (bias_le hb ha hv hu).trans h1
  obtain ⟨hV, hU, _⟩ := ordered_votes hv hu h1 (show 1 ≤ m by omega)
  have hD := bias_pos hb ha hV hU
  exact lt_of_le_of_lt (wins_mono hp.le (by linarith) (by linarith)
    (compare_bias hb ha hv hu h1 m) (majority_le (by linarith) hd1 _) n)
    (spread hp hs hd hd1 hm ho hn)

-- Proposition 2: one binary comparison returns +1, -1 or 0.
def gaps (a b qb qw : ℝ) : ℕ → (ℤ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f =>
      (1-(a+b))*gaps a b qb qw n f +
      (a*qb+b*(1-qw))*gaps a b qb qw n (fun i => f (i+1)) +
      (a*(1-qb)+b*qw)*gaps a b qb qw n (fun i => f (i-1))

def success (a b qb qw : ℝ) (n : ℕ) :=
  gaps a b qb qw n fun i => if 0 < i then 1 else 0

def labels (m : ℕ) (q : ℝ) :=
  walk (2*q-1) m fun i => if 0 < i then 1 else 0

theorem label_law (q : ℝ) : pos (2*q-1) = q ∧ neg (2*q-1) = 1-q := by
  unfold pos neg
  constructor <;> ring

theorem gap_law {a b : ℝ} (hs : 0 < a+b) (qb qw : ℝ) :
    (a+b)*pos (bias a b (2*qb-1) (2*qw-1)) = a*qb+b*(1-qw) ∧
    (a+b)*neg (bias a b (2*qb-1) (2*qw-1)) = a*(1-qb)+b*qw := by
  unfold pos neg bias
  constructor <;> field_simp <;> ring

theorem gap_distribution {a b : ℝ} (hs : 0 < a+b) (qb qw : ℝ)
    (n : ℕ) (f : ℤ → ℝ) :
    gaps a b qb qw n f =
      thin (a+b) n (fun k => walk (bias a b (2*qb-1) (2*qw-1)) k f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hp, hn⟩ := gap_law hs qb qw
    simp only [gaps, ih, thin, walk, thin_linear]
    rw [← hp, ← hn]
    ring

theorem success_eq {a b : ℝ} (hs : 0 < a+b) (qb qw : ℝ) (n : ℕ) :
    success a b qb qw n = wins (a+b) (bias a b (2*qb-1) (2*qw-1)) n :=
  gap_distribution hs qb qw n _

theorem no_odd_tie (t : ℝ) {m : ℕ} (ho : Odd m) : tie m t = 0 := by
  obtain ⟨j, rfl⟩ := ho
  induction j with
  | zero => exact tie_one _
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+2 by omega, tie_two, ih, mul_zero]

theorem majority_labels (q : ℝ) {m : ℕ} (ho : Odd m) :
    2*labels m q-1 = majority m (2*q-1) := by
  let t := 2*q-1
  have he (i : ℤ) : 2 * (if 0 < i then (1:ℝ) else 0) =
      1 + vote i - atom 0 i := by
    unfold vote atom
    split_ifs <;> first | omega | norm_num
  unfold labels
  rw [← walk_scale]
  simp only [he, walk_sub, walk_add, walk_const]
  change 1 + majority m t - tie m t - 1 = majority m t
  rw [no_odd_tie t ho]
  ring

theorem one_label_wins {a b qb qw : ℝ} (hb : 0 ≤ b) (ha : b < a) (hs : a+b ≤ 4/5)
    (hw : 1/2 < qw) (hq : qw ≤ qb) (h1 : qb ≤ 1) {m n : ℕ}
    (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    success a b (labels m qb) (labels m qw) n < success a b qb qw (m*n) := by
  have hp : 0 < a+b := by linarith
  rw [success_eq hp, success_eq hp, majority_labels qb ho, majority_labels qw ho]
  exact exclusive_comparison hb ha hs (by linarith) (by linarith) (by linarith) hm ho hn

theorem disagreement_cap {pw pb₀ pb₁ : ℝ} (hw : 1/2 ≤ pw) (hw1 : pw ≤ 1)
    (hb0 : pb₀ ≤ 1) (hb1 : 1/2 ≤ pb₁) :
    (1-pw)*pb₀ + pw*(1-pb₁) ≤ 3/4 := by
  have h0 := mul_le_mul_of_nonneg_left hb0 (sub_nonneg.mpr hw1)
  have h1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ pw by linarith)
  linarith

-- Dorner and Hardt (ICML 2024), Conjecture 1 with odd majority sizes.
theorem dorner_hardt {pw pb₀ pb₁ qb qw : ℝ}
    (hw : 1/2 ≤ pw) (hw1 : pw ≤ 1) (_hb0 : 1/2 ≤ pb₀) (hb0 : pb₀ ≤ 1)
    (hb1 : 1/2 ≤ pb₁) (hbU : pb₁ ≤ 1) (hbetter : pw < (1-pw)*pb₀+pw*pb₁)
    (hqw : 1/2 < qw) (hq : qw ≤ qb) (hqb : qb ≤ 1)
    {m n : ℕ} (hm : 1 < m) (ho : Odd m) (hn : 0 < n) :
    success ((1-pw)*pb₀) (pw*(1-pb₁)) (labels m qb) (labels m qw) n <
      success ((1-pw)*pb₀) (pw*(1-pb₁)) qb qw (m*n) := by
  have hs := disagreement_cap hw hw1 hb0 hb1
  exact one_label_wins (mul_nonneg (by linarith) (by linarith)) (by linarith)
    (by linarith) hqw hq hqb (by obtain ⟨i, hi⟩ := ho; omega) ho hn

-- A fixed sequence of odd majorities, with every level using disjoint blocks.
def cascade : List ℕ → ℝ → ℝ
  | [], q => q
  | m :: tail, q => labels m (cascade tail q)

def levels (ms : List ℕ) := ∀ m ∈ ms, 3 ≤ m ∧ Odd m

theorem cascade_order {qb qw : ℝ} (hw : 1/2 < qw) (hq : qw ≤ qb) (hu : qb ≤ 1)
    (ms : List ℕ) (hl : levels ms) :
    1/2 < cascade ms qw ∧ cascade ms qw ≤ cascade ms qb ∧ cascade ms qb ≤ 1 := by
  induction ms with
  | nil => exact ⟨hw, hq, hu⟩
  | cons m ms ih =>
    obtain ⟨hm, ho⟩ := hl m (by simp)
    obtain ⟨hh, h, h1⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    have hv := ordered_votes (u := 2*cascade ms qb-1) (v := 2*cascade ms qw-1)
      (by linarith) (by linarith) (by linarith) (show 1 ≤ m by omega)
    rw [← majority_labels (cascade ms qb) ho, ← majority_labels (cascade ms qw) ho] at hv
    simp only [cascade]
    exact ⟨by linarith, by linarith, by linarith⟩

theorem cascade_le {a b qb qw : ℝ} (hb : 0 ≤ b) (ha : b < a) (hs : a+b ≤ 4/5)
    (hw : 1/2 < qw) (hq : qw ≤ qb) (hu : qb ≤ 1) (ms : List ℕ) (hl : levels ms)
    {n : ℕ} (hn : 1 ≤ n) :
    success a b (cascade ms qb) (cascade ms qw) n ≤ success a b qb qw (ms.prod*n) := by
  induction ms generalizing n with
  | nil => simp [cascade]
  | cons m ms ih =>
    obtain ⟨hm, ho⟩ := hl m (by simp)
    have ht : levels ms := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    obtain ⟨hh, h, h1⟩ := cascade_order hw hq hu ms ht
    have he := one_label_wins hb ha hs hh h h1 hm ho hn
    have hp : 1 ≤ m*n := le_trans (by decide : 1 ≤ 3*1) (Nat.mul_le_mul hm hn)
    rw [List.prod_cons, Nat.mul_comm m ms.prod, Nat.mul_assoc]
    exact he.le.trans (ih ht hp)

theorem nested_majorities {a b qb qw : ℝ} (hb : 0 ≤ b) (ha : b < a) (hs : a+b ≤ 4/5)
    (hw : 1/2 < qw) (hq : qw ≤ qb) (hu : qb ≤ 1) (m : ℕ) (ms : List ℕ)
    (hl : levels (m :: ms)) {n : ℕ} (hn : 1 ≤ n) :
    success a b (cascade (m :: ms) qb) (cascade (m :: ms) qw) n <
      success a b qb qw ((m :: ms).prod*n) := by
  obtain ⟨hm, ho⟩ := hl m (by simp)
  have ht : levels ms := fun i hi => hl i (List.mem_cons_of_mem _ hi)
  obtain ⟨hh, h, h1⟩ := cascade_order hw hq hu ms ht
  have hp : 1 ≤ m*n := le_trans (by decide : 1 ≤ 3*1) (Nat.mul_le_mul hm hn)
  rw [List.prod_cons, Nat.mul_comm m ms.prod, Nat.mul_assoc]
  exact (one_label_wins hb ha hs hh h h1 hm ho hn).trans_le (cascade_le hb ha hs hw hq hu ms ht hp)

theorem uninformative_gap (a b : ℝ) :
    success a b (labels 3 (1/2)) (labels 3 (1/2)) 1 - success a b (1/2) (1/2) 3 =
      (a+b)*(1-(a+b))*(5*(a+b)-4)/4 := by
  norm_num [success, gaps, labels, walk, pos, neg]
  ring

theorem reverse_near_half {a b : ℝ} (hs : 4/5 < a+b) (hu : a+b < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 1/2 < q → q < 1/2+δ →
      success a b q q 3 < success a b (labels 3 q) (labels 3 q) 1 := by
  have h0 : success a b (1/2) (1/2) 3 <
      success a b (labels 3 (1/2)) (labels 3 (1/2)) 1 := by
    apply sub_pos.mp
    rw [uninformative_gap]
    have hx : 0 < a+b := by linarith
    have hy : 0 < 1-(a+b) := by linarith
    have hz : 0 < 5*(a+b)-4 := by linarith
    positivity
  have hf : Continuous (fun q => success a b q q 3) := by
    norm_num [success, gaps]
    fun_prop
  have hg : Continuous (fun q => success a b (labels 3 q) (labels 3 q) 1) := by
    norm_num [success, gaps, labels, walk, pos, neg]
    fun_prop
  obtain ⟨δ, hd, h⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.eventually_lt hg.continuousAt h0)
  refine ⟨δ, hd, fun q hq hq' => h ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

-- Even the homogeneous label model reverses just above the universal cap.
theorem sharpness {a b : ℝ} (hs : 4/5 < a+b) (hu : a+b < 1) :
    ∃ q : ℝ, 1/2 < q ∧ q < 1 ∧
      success a b q q 3 < success a b (labels 3 q) (labels 3 q) 1 := by
  obtain ⟨δ, hd, h⟩ := reverse_near_half hs hu
  let z := min δ (1/2)
  have hz : 0 < z := lt_min hd (by norm_num)
  have hz1 : z ≤ δ := min_le_left _ _
  have hz2 : z ≤ 1/2 := min_le_right _ _
  exact ⟨1/2+z/2, by linarith, by linarith, h _ (by linarith) (by linarith)⟩

theorem always_active (q : ℝ) :
    success 1 0 q q 3 = success 1 0 (labels 3 q) (labels 3 q) 1 := by
  norm_num [success, gaps, labels, walk, pos, neg]
  ring

end

-- Target comparisons and dependency checks.
example : ∀ (t : ℝ), pos t + neg t = 1 := FrontierRL.NoisyVotes.pos_neg
#print axioms FrontierRL.NoisyVotes.pos_neg
example : ∀ (t : ℝ), pos t - neg t = t := FrontierRL.NoisyVotes.pos_sub
#print axioms FrontierRL.NoisyVotes.pos_sub
example : ∀ (t : ℝ) (n : ℕ) (a : ℝ), walk t n (fun _ => a) = a := FrontierRL.NoisyVotes.walk_const
#print axioms FrontierRL.NoisyVotes.walk_const
example : ∀ (t : ℝ) (n : ℕ) (f g : ℤ → ℝ), walk t n (fun x => f x + g x) = walk t n f + walk t n g := FrontierRL.NoisyVotes.walk_add
#print axioms FrontierRL.NoisyVotes.walk_add
example : ∀ (t : ℝ) (n : ℕ) (f g : ℤ → ℝ), walk t n (fun x => f x - g x) = walk t n f - walk t n g := FrontierRL.NoisyVotes.walk_sub
#print axioms FrontierRL.NoisyVotes.walk_sub
example : ∀ (t : ℝ) (n : ℕ) (a : ℝ) (f : ℤ → ℝ), walk t n (fun x => a * f x) = a * walk t n f := FrontierRL.NoisyVotes.walk_scale
#print axioms FrontierRL.NoisyVotes.walk_scale
example : ∀ (t : ℝ) (n : ℕ) (a b : ℝ) (f g : ℤ → ℝ), walk t n (fun x => a * f x + b * g x) = a * walk t n f + b * walk t n g := FrontierRL.NoisyVotes.walk_linear
#print axioms FrontierRL.NoisyVotes.walk_linear
example : ∀ {t : ℝ} (_ht : -1 ≤ t) (_ht' : t ≤ 1) (n : ℕ) {f g : ℤ → ℝ} (_h : ∀ i, f i ≤ g i), walk t n f ≤ walk t n g := FrontierRL.NoisyVotes.walk_mono
#print axioms FrontierRL.NoisyVotes.walk_mono
example : ∀ {t : ℝ} (_ht : -1 ≤ t) (_ht' : t ≤ 1) (n : ℕ) {f : ℤ → ℝ} (_h : ∀ i, 0 ≤ f i), 0 ≤ walk t n f := FrontierRL.NoisyVotes.walk_nonneg
#print axioms FrontierRL.NoisyVotes.walk_nonneg
example : ∀ {t u : ℝ} (_ht : -1 ≤ t) (_h : t ≤ u) (_hu : u ≤ 1) (n : ℕ) (f : ℤ → ℝ) (_hf : Monotone f), walk t n f ≤ walk u n f := FrontierRL.NoisyVotes.walk_parameter
#print axioms FrontierRL.NoisyVotes.walk_parameter
example : ∀ {t u : ℝ} (_ht : -1 ≤ t) (_h : t ≤ u) (_hu : u ≤ 1) (n : ℕ), majority n t ≤ majority n u := FrontierRL.NoisyVotes.majority_mono
#print axioms FrontierRL.NoisyVotes.majority_mono
example : ∀ (i : ℤ), vote (-i) = -1 * vote i := FrontierRL.NoisyVotes.vote_flip
#print axioms FrontierRL.NoisyVotes.vote_flip
example : ∀ {t : ℝ} (_ht : -1 ≤ t) (_ht' : t ≤ 1) (n : ℕ), majority n t ≤ 1 := FrontierRL.NoisyVotes.majority_le
#print axioms FrontierRL.NoisyVotes.majority_le
example : ∀ (t : ℝ) (n : ℕ) (f : ℤ → ℝ), walk t n (fun x => f (-x)) = walk (-t) n f := FrontierRL.NoisyVotes.walk_reflect
#print axioms FrontierRL.NoisyVotes.walk_reflect
example : ∀ (n : ℕ) (t : ℝ), majority n (-t) = -majority n t := FrontierRL.NoisyVotes.majority_flip
#print axioms FrontierRL.NoisyVotes.majority_flip
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_ht' : t ≤ 1) (n : ℕ), 0 ≤ majority n t := FrontierRL.NoisyVotes.majority_nonneg
#print axioms FrontierRL.NoisyVotes.majority_nonneg
example : ∀ {t : ℝ} (_ht : -1 ≤ t) (_ht' : t ≤ 1) (n : ℕ), 0 ≤ tie n t := FrontierRL.NoisyVotes.tie_nonneg
#print axioms FrontierRL.NoisyVotes.tie_nonneg
example : ∀ (t : ℝ) (n : ℕ) (f : ℤ → ℝ), walk t (n+1) (fun x => (x : ℝ) * f x) = (n+1 : ℝ) * (pos t * walk t n (fun x => f (x+1)) - neg t * walk t n (fun x => f (x-1))) := FrontierRL.NoisyVotes.exchange
#print axioms FrontierRL.NoisyVotes.exchange
example : ∀ (t : ℝ) (n : ℕ), (n+2 : ℝ) * walk t (n+1) (atom 1) = 2 * (n+1 : ℝ) * pos t * tie n t := FrontierRL.NoisyVotes.positive_atom
#print axioms FrontierRL.NoisyVotes.positive_atom
example : ∀ (n : ℕ) (t : ℝ), tie n (-t) = tie n t := FrontierRL.NoisyVotes.tie_flip
#print axioms FrontierRL.NoisyVotes.tie_flip
example : ∀ (t : ℝ) (n : ℕ), (n+2 : ℝ) * walk t (n+1) (atom (-1)) = 2 * (n+1 : ℝ) * neg t * tie n t := FrontierRL.NoisyVotes.negative_atom
#print axioms FrontierRL.NoisyVotes.negative_atom
example : ∀ (t : ℝ) (n : ℕ), pos t * walk t n (atom (-1)) = neg t * walk t n (atom 1) := FrontierRL.NoisyVotes.atom_cancel
#print axioms FrontierRL.NoisyVotes.atom_cancel
example : ∀ (t : ℝ) (n : ℕ), tie (n+2) t = ((n+1 : ℝ) / (n+2)) * (1-t^2) * tie n t := FrontierRL.NoisyVotes.tie_two
#print axioms FrontierRL.NoisyVotes.tie_two
example : ∀ (t : ℝ) (n : ℕ), majority (n+1) t = majority n t + t * tie n t := FrontierRL.NoisyVotes.majority_next
#print axioms FrontierRL.NoisyVotes.majority_next
example : ∀ (t : ℝ), tie 0 t = 1 := FrontierRL.NoisyVotes.tie_zero
#print axioms FrontierRL.NoisyVotes.tie_zero
example : ∀ (t : ℝ), tie 1 t = 0 := FrontierRL.NoisyVotes.tie_one
#print axioms FrontierRL.NoisyVotes.tie_one
example : ∀ (t : ℝ), majority 0 t = 0 := FrontierRL.NoisyVotes.majority_zero
#print axioms FrontierRL.NoisyVotes.majority_zero
example : ∀ (t : ℝ), majority 1 t = t := FrontierRL.NoisyVotes.majority_one
#print axioms FrontierRL.NoisyVotes.majority_one
example : ∀ (t : ℝ) (n : ℕ) (a b : ℝ) (f : ℤ → ℝ) (_h : ∀ j, |f j| ≤ 1), a * walk t n f - b * walk (-t) n f ≤ edge t n a b := FrontierRL.NoisyVotes.edge_dominates
#print axioms FrontierRL.NoisyVotes.edge_dominates
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t < 1) (n : ℕ) (a b : ℝ) (j : ℤ) (_hb : 0 ≤ b) (_hab : a = b * (pos t / neg t)^j), edge t n a b = a * walk t n (fun x => vote (j+x)) - b * walk (-t) n (fun x => vote (j+x)) := FrontierRL.NoisyVotes.edge_exact
#print axioms FrontierRL.NoisyVotes.edge_exact
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t < 1) (n : ℕ), edge t n 1 1 = 2 * majority n t := FrontierRL.NoisyVotes.edge_majority
#print axioms FrontierRL.NoisyVotes.edge_majority
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t ≤ 1) (m : ℕ) (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b), edge (majority m t) 1 a b ≤ edge t m a b := FrontierRL.NoisyVotes.edge_block
#print axioms FrontierRL.NoisyVotes.edge_block
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t ≤ 1) (m n : ℕ) (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b), let p := pos (majority m t); let q := neg (majority m t); edge t n (a*p) (b*q) + edge t n (a*q) (b*p) ≤ edge t (m+n) a b := FrontierRL.NoisyVotes.edge_sum
#print axioms FrontierRL.NoisyVotes.edge_sum
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t ≤ 1) (m n : ℕ) (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b), edge (majority m t) n a b ≤ edge t (m*n) a b := FrontierRL.NoisyVotes.edge_grouped
#print axioms FrontierRL.NoisyVotes.edge_grouped
example : ∀ {a b c e x y s : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (_he : 0 ≤ e) (_h : s * x^2 ≤ a * b) (_k : s * y^2 ≤ c * e) (_hs : 0 ≤ s), s * (x+y)^2 ≤ (a+c) * (b+e) := FrontierRL.NoisyVotes.affinity_add
#print axioms FrontierRL.NoisyVotes.affinity_add
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t ≤ 1) (m : ℕ) (f : ℤ → ℝ) (_hf : ∀ j, 0 ≤ f j), (1-t^2)^m * (walk 0 m f)^2 ≤ walk t m f * walk (-t) m f := FrontierRL.NoisyVotes.walk_affinity
#print axioms FrontierRL.NoisyVotes.walk_affinity
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t ≤ 1) (m : ℕ), (1-t^2)^m ≤ 1 - (majority m t)^2 := FrontierRL.NoisyVotes.block_affinity
#print axioms FrontierRL.NoisyVotes.block_affinity
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t < 1) (m n : ℕ), majority n (majority m t) ≤ majority (m*n) t := FrontierRL.NoisyVotes.pooled
#print axioms FrontierRL.NoisyVotes.pooled
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t ≤ 1) (m : ℕ) (_hm : 1 ≤ m), t ≤ majority m t := FrontierRL.NoisyVotes.majority_increases
#print axioms FrontierRL.NoisyVotes.majority_increases
example : ∀ {u v : ℝ} (_hu : 0 ≤ v) (_h : v ≤ u) (_ht : u ≤ 1) (n : ℕ), tie n u ≤ tie n v := FrontierRL.NoisyVotes.tie_decreases
#print axioms FrontierRL.NoisyVotes.tie_decreases
example : ∀ {u v : ℝ} (_hv : 0 ≤ v) (_h : v ≤ u) (_hu : u ≤ 1) (m : ℕ), v * majority m u ≤ u * majority m v := FrontierRL.NoisyVotes.ratio_order
#print axioms FrontierRL.NoisyVotes.ratio_order
example : ∀ (s : ℝ) (n : ℕ) (v : ℝ), thin s n (fun _ => v) = v := FrontierRL.NoisyVotes.thin_const
#print axioms FrontierRL.NoisyVotes.thin_const
example : ∀ (s : ℝ) (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ), thin s n (fun j => a * f j + b * g j) = a * thin s n f + b * thin s n g := FrontierRL.NoisyVotes.thin_linear
#print axioms FrontierRL.NoisyVotes.thin_linear
example : ∀ (s : ℝ) (n : ℕ) (f g : ℕ → ℝ), thin s n (fun j => f j + g j) = thin s n f + thin s n g := FrontierRL.NoisyVotes.thin_add
#print axioms FrontierRL.NoisyVotes.thin_add
example : ∀ (s : ℝ) (n : ℕ) (a : ℝ) (f : ℕ → ℝ), thin s n (fun j => a * f j) = a * thin s n f := FrontierRL.NoisyVotes.thin_scale
#print axioms FrontierRL.NoisyVotes.thin_scale
example : ∀ {s : ℝ} (_hs : 0 ≤ s) (_hs' : s ≤ 1) (n : ℕ) {f g : ℕ → ℝ} (_h : ∀ j, j ≤ n → f j ≤ g j), thin s n f ≤ thin s n g := FrontierRL.NoisyVotes.thin_mono
#print axioms FrontierRL.NoisyVotes.thin_mono
example : ∀ {s t u : ℝ} (_hs : 0 ≤ s) (_hs' : s ≤ 1) (_ht : -1 ≤ t) (_htu : t ≤ u) (_hu : u ≤ 1) (n : ℕ), wins s t n ≤ wins s u n := FrontierRL.NoisyVotes.wins_mono
#print axioms FrontierRL.NoisyVotes.wins_mono
example : ∀ (s t : ℝ) (n : ℕ), 2 * wins s t n = 1 + thin s n (fun k => majority k t) - thin s n (fun k => tie k t) := FrontierRL.NoisyVotes.wins_decomposition
#print axioms FrontierRL.NoisyVotes.wins_decomposition
example : ∀ (s x : ℝ) (n : ℕ), thin s n (fun k => x^k) = (1-s+s*x)^n := FrontierRL.NoisyVotes.thin_pow
#print axioms FrontierRL.NoisyVotes.thin_pow
example : ∀ (s : ℝ) (n : ℕ), thin s n (fun k => k) = n * s := FrontierRL.NoisyVotes.thin_mean
#print axioms FrontierRL.NoisyVotes.thin_mean
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t ≤ 1) (k : ℕ), (k : ℝ) * t * tie k t ≤ majority k t := FrontierRL.NoisyVotes.majority_increment_bound
#print axioms FrontierRL.NoisyVotes.majority_increment_bound
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (_hu : t ≤ 1) {k m : ℕ} (_h : k ≤ m), (k : ℝ)*majority m t ≤ m*majority k t := FrontierRL.NoisyVotes.majority_count_order
#print axioms FrontierRL.NoisyVotes.majority_count_order
example : ∀ {s t : ℝ} (_hs : 0 ≤ s) (_hu : s ≤ 1) (_ht : 0 ≤ t) (_hv : t ≤ 1) {m : ℕ} (_hm : 0 < m), thin s 1 (fun j => majority j (majority m t)) ≤ thin s (m*1) (fun j => majority j t) := FrontierRL.NoisyVotes.single_group
#print axioms FrontierRL.NoisyVotes.single_group
example : ∀ (c : ℝ), arc (fun _ => c) = c := FrontierRL.NoisyVotes.arc_const
#print axioms FrontierRL.NoisyVotes.arc_const
example : ∀ {f g : ℝ → ℝ} (_hf : Continuous f) (_hg : Continuous g) (_h : ∀ x, 0 ≤ x → x ≤ 1 → f x ≤ g x), arc f ≤ arc g := FrontierRL.NoisyVotes.arc_mono
#print axioms FrontierRL.NoisyVotes.arc_mono
example : ∀ {f g : ℝ → ℝ} (_hf : Continuous f) (_hg : Continuous g), arc (fun x => f x + g x) = arc f + arc g := FrontierRL.NoisyVotes.arc_add
#print axioms FrontierRL.NoisyVotes.arc_add
example : ∀ {f g : ℝ → ℝ} (_hf : Continuous f) (_hg : Continuous g), arc (fun x => f x - g x) = arc f - arc g := FrontierRL.NoisyVotes.arc_sub
#print axioms FrontierRL.NoisyVotes.arc_sub
example : ∀ (c : ℝ) (f : ℝ → ℝ), arc (fun x => c * f x) = c * arc f := FrontierRL.NoisyVotes.arc_scale
#print axioms FrontierRL.NoisyVotes.arc_scale
example : ∀ (k : ℕ), arc (fun x => x^(k+2)) = (k+1 : ℝ)/(k+2) * arc (fun x => x^k) := FrontierRL.NoisyVotes.arc_two
#print axioms FrontierRL.NoisyVotes.arc_two
example : ∀ (k : ℕ), 0 ≤ arc (fun x => x^k) := FrontierRL.NoisyVotes.arc_power
#print axioms FrontierRL.NoisyVotes.arc_power
example : ∀ (c : ℝ), sym (fun _ => c) = c := FrontierRL.NoisyVotes.sym_const
#print axioms FrontierRL.NoisyVotes.sym_const
example : ∀ {f g : ℝ → ℝ} (_hf : Continuous f) (_hg : Continuous g), sym (fun x => f x + g x) = sym f + sym g := FrontierRL.NoisyVotes.sym_add
#print axioms FrontierRL.NoisyVotes.sym_add
example : ∀ (c : ℝ) (f : ℝ → ℝ), sym (fun x => c * f x) = c * sym f := FrontierRL.NoisyVotes.sym_scale
#print axioms FrontierRL.NoisyVotes.sym_scale
example : ∀ {f g : ℝ → ℝ} (_hf : Continuous f) (_hg : Continuous g), sym (fun x => f x - g x) = sym f - sym g := FrontierRL.NoisyVotes.sym_sub
#print axioms FrontierRL.NoisyVotes.sym_sub
example : ∀ {f g : ℝ → ℝ} (_hf : Continuous f) (_hg : Continuous g) (_h : ∀ x, -1 ≤ x → x ≤ 1 → f x ≤ g x), sym f ≤ sym g := FrontierRL.NoisyVotes.sym_mono
#print axioms FrontierRL.NoisyVotes.sym_mono
example : ∀ (s : ℝ) (n : ℕ) (f : ℕ → ℝ → ℝ) (_h : ∀ k, Continuous (f k)), Continuous (fun x => thin s n (fun j => f j x)) := FrontierRL.NoisyVotes.thin_continuous
#print axioms FrontierRL.NoisyVotes.thin_continuous
example : ∀ (s : ℝ) (n : ℕ) (f : ℕ → ℝ → ℝ) (_h : ∀ k, Continuous (f k)), thin s n (fun k => sym (f k)) = sym (fun x => thin s n (fun j => f j x)) := FrontierRL.NoisyVotes.sym_thin
#print axioms FrontierRL.NoisyVotes.sym_thin
example : ∀ (k : ℕ) (z : ℝ), sym (fun x => (z*x)^k) = (z^k + (-z)^k)/2 * arc (fun x => x^k) := FrontierRL.NoisyVotes.sym_power
#print axioms FrontierRL.NoisyVotes.sym_power
example : ∀ {t z : ℝ} (_hz : z^2 = 1-t^2) (k : ℕ), tie k t = sym (fun x => (z*x)^k) := FrontierRL.NoisyVotes.tie_formula
#print axioms FrontierRL.NoisyVotes.tie_formula
example : ∀ (n : ℕ), Continuous (geometric n) := FrontierRL.NoisyVotes.geom_continuous
#print axioms FrontierRL.NoisyVotes.geom_continuous
example : ∀ (n : ℕ) (x : ℝ), 1 - x^n = (1-x) * geometric n x := FrontierRL.NoisyVotes.geom_identity
#print axioms FrontierRL.NoisyVotes.geom_identity
example : ∀ {t z : ℝ} (_hz : z^2 = 1-t^2) (k : ℕ), majority k t = t * sym (fun x => geometric k (z*x)) := FrontierRL.NoisyVotes.majority_formula
#print axioms FrontierRL.NoisyVotes.majority_formula
example : ∀ (s : ℝ) (m n : ℕ), Continuous (diff s m n) := FrontierRL.NoisyVotes.diff_continuous
#print axioms FrontierRL.NoisyVotes.diff_continuous
example : ∀ (s x : ℝ) (m n : ℕ), (1-x)*thin s n (fun j => geometric (m*j) x) = 1 - (1-s+s*x^m)^n := FrontierRL.NoisyVotes.thin_geom
#print axioms FrontierRL.NoisyVotes.thin_geom
example : ∀ (s x : ℝ) (m n : ℕ), (1-x)*diff s m n x = (1-s+s*x^m)^n - (1-s+s*x)^(m*n) := FrontierRL.NoisyVotes.diff_identity
#print axioms FrontierRL.NoisyVotes.diff_identity
example : ∀ (s : ℝ) {t z : ℝ} (_hz : z^2 = 1-t^2) (m n : ℕ), thin s (m*n) (fun k => majority k t) - thin s n (fun k => majority (m*k) t) = t * sym (fun x => diff s m n (z*x)) := FrontierRL.NoisyVotes.sum_sign_formula
#print axioms FrontierRL.NoisyVotes.sum_sign_formula
example : ∀ {x y : ℝ} (_hx : 0 ≤ x) (_h : x ≤ y) (n : ℕ), ((n:ℝ)+1)*x^n*(y-x) ≤ y^(n+1)-x^(n+1) := FrontierRL.NoisyVotes.power_gap
#print axioms FrontierRL.NoisyVotes.power_gap
example : ∀ {s x : ℝ} (_hs : 0 ≤ s) (_hs' : s ≤ 1) (_hx : 0 ≤ x) (_hx' : x ≤ 1) (i : ℕ), ((i:ℝ)+2)*(i+1)/2 * s * (1-s) * x^i * (1-x)^2 ≤ (1-s+s*x^(i+2)) - (1-s+s*x)^(i+2) := FrontierRL.NoisyVotes.power_jensen
#print axioms FrontierRL.NoisyVotes.power_jensen
example : ∀ {s x : ℝ} (_hs : 0 ≤ s) (_hs' : s ≤ 1) (_hx : 0 ≤ x) (_hx' : x < 1) {m n : ℕ} (_hm : 2 ≤ m) (_hn : 1 ≤ n), ((m*n:ℕ):ℝ)*(m-1:ℝ)/2*s*(1-s)*x^(m*n-2)*(1-x) ≤ diff s m n x := FrontierRL.NoisyVotes.diff_positive
#print axioms FrontierRL.NoisyVotes.diff_positive
example : ∀ {s x : ℝ} (_hs : 0 ≤ s) (_hx : 0 ≤ x) (_hx' : x ≤ 1) {m n : ℕ} (_hm : 1 ≤ m) (_ho : Odd m) (_h : 0 ≤ 1-s-s*x), 0 ≤ diff s m n (-x) := FrontierRL.NoisyVotes.negative_core
#print axioms FrontierRL.NoisyVotes.negative_core
example : ∀ {s x : ℝ} (_hu : s ≤ 1) (_hx' : x ≤ 1) {m n : ℕ} (_he : Even n) (_h : 1-s-s*x < 0), -((2*s-1)^(m*n)*x^(m*n)) ≤ (1+x) * diff s m n (-x) := FrontierRL.NoisyVotes.neg_even
#print axioms FrontierRL.NoisyVotes.neg_even
example : ∀ {s x : ℝ} {m n : ℕ} (_ho : Odd m) (_hn : Odd n) (_h : 1-s-s*x < 0) {r : ℝ} (_hr : 0 ≤ r) (_hpow : s*x^m - (1-s) ≤ r), -r^n ≤ (1+x) * diff s m n (-x) := FrontierRL.NoisyVotes.neg_odd
#print axioms FrontierRL.NoisyVotes.neg_odd
example : ∀ {s : ℝ} (_hs : 1/2 < s) (_hu : s ≤ 4/5) {m k : ℕ} (_hm : 3 ≤ m) (_hk : 3 ≤ k) (_he : 5 ≤ k ∨ 5 ≤ m), (2*s-1)^k ≤ allowance s m := FrontierRL.NoisyVotes.allowance_bound
#print axioms FrontierRL.NoisyVotes.allowance_bound
example : ∀ {s x : ℝ} (_hs : 0 ≤ s) (_hu : s ≤ 4/5) (_hx : 0 ≤ x) (_hx' : x ≤ 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 2 ≤ n) (_hex : m ≠ 3 ∨ n ≠ 3), -(allowance s m / 2 * x^(m*n-2)) ≤ diff s m n (-x) := FrontierRL.NoisyVotes.diff_negative
#print axioms FrontierRL.NoisyVotes.diff_negative
example : ∀ (z : ℝ) (k : ℕ), arc (fun x => (z*x)^k) = z^k * arc (fun x => x^k) := FrontierRL.NoisyVotes.arc_scaled
#print axioms FrontierRL.NoisyVotes.arc_scaled
example : ∀ {z : ℝ} (_hz : 0 ≤ z) (_hz' : z ≤ 1) (k : ℕ), ((k:ℝ)+2) * arc (fun x => (z*x)^(k+2)) ≤ ((k:ℝ)+1) * arc (fun x => (z*x)^k) := FrontierRL.NoisyVotes.arc_compare
#print axioms FrontierRL.NoisyVotes.arc_compare
example : ∀ {s t : ℝ} (_hs : 0 ≤ s) (_hu : s ≤ 4/5) (_ht : 0 ≤ t) (_ht' : t < 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 2 ≤ n) (_hex : m ≠ 3 ∨ n ≠ 3) {k : ℕ} (_hk : k + 2 = m*n), allowance s m / 2 * (((k:ℝ)+1)*t^k - ((k:ℝ)+2)*t^(k+2)) ≤ diff s m n t + diff s m n (-t) := FrontierRL.NoisyVotes.combined
#print axioms FrontierRL.NoisyVotes.combined
example : ∀ {z : ℝ} (_hz : 0 ≤ z) (_hz' : z < 1) {f g : ℝ → ℝ} (_hf : Continuous f) (_hg : Continuous g) (_h : ∀ t, 0 ≤ t → t < 1 → g t ≤ f t + f (-t)) (_hc : 0 ≤ arc (fun x => g (z*x))), 0 ≤ sym (fun x => f (z*x)) := FrontierRL.NoisyVotes.sym_bound
#print axioms FrontierRL.NoisyVotes.sym_bound
example : ∀ {s z : ℝ} (_hs : 0 ≤ s) (_hu : s ≤ 4/5) (_hz : 0 ≤ z) (_hz' : z < 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 2 ≤ n) (_hex : m ≠ 3 ∨ n ≠ 3), 0 ≤ sym (fun x => diff s m n (z*x)) := FrontierRL.NoisyVotes.sym_ordinary
#print axioms FrontierRL.NoisyVotes.sym_ordinary
example : ∀ {s t : ℝ} (_ha : 1/2 ≤ s) (_hb : s ≤ 4/5) (_ht : 0 ≤ t) (_ht' : t < 1), 3*t^6 + 18/5*t^5*(1-t) ≤ (1-s+s*t^3)^2 + (1-s+s*t^3)*(1-s+s*t)^3 + ((1-s+s*t)^3)^2 := FrontierRL.NoisyVotes.triple_square
#print axioms FrontierRL.NoisyVotes.triple_square
example : ∀ {s t : ℝ} (_ha : 1/2 ≤ s) (_hb : s ≤ 4/5) (_ht : 0 ≤ t) (_ht' : t < 1), (4/25)*(9/2*(t^7-t^9)+27/10*(t^7-2*t^9+t^11)) ≤ diff s 3 3 t := FrontierRL.NoisyVotes.triple_positive
#print axioms FrontierRL.NoisyVotes.triple_positive
example : ∀ {s t : ℝ} (_ha : 1/2 ≤ s) (_hb : s ≤ 4/5) (_ht : 0 ≤ t) (_ht' : t < 1), -(27/250*t^11) ≤ diff s 3 3 (-t) := FrontierRL.NoisyVotes.triple_negative
#print axioms FrontierRL.NoisyVotes.triple_negative
example : ∀ {s t : ℝ} (_ha : 1/2 ≤ s) (_hb : s ≤ 4/5) (_ht : 0 ≤ t) (_ht' : t < 1), cubicBound t ≤ diff s 3 3 t + diff s 3 3 (-t) := FrontierRL.NoisyVotes.triple_bound
#print axioms FrontierRL.NoisyVotes.triple_bound
example : ∀ (z : ℝ) (k : ℕ), ((k:ℝ)+2) * arc (fun x => (z*x)^(k+2)) = ((k:ℝ)+1)*z^2 * arc (fun x => (z*x)^k) := FrontierRL.NoisyVotes.arc_scaled_two
#print axioms FrontierRL.NoisyVotes.arc_scaled_two
example : ∀ {z : ℝ} (_hz : 0 ≤ z) (_hz' : z ≤ 1), 0 ≤ arc (fun x => cubicBound (z*x)) := FrontierRL.NoisyVotes.arc_triple
#print axioms FrontierRL.NoisyVotes.arc_triple
example : ∀ {s z : ℝ} (_hs : 0 ≤ s) (_hu : s ≤ 4/5) (_hz : 0 ≤ z) (_hz' : z < 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 2 ≤ n), 0 ≤ sym (fun x => diff s m n (z*x)) := FrontierRL.NoisyVotes.integrated_gap
#print axioms FrontierRL.NoisyVotes.integrated_gap
example : ∀ {s t : ℝ} (_hs : 0 ≤ s) (_hu : s ≤ 4/5) (_ht : 0 < t) (_hv : t < 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 1 ≤ n), thin s n (fun k => majority k (majority m t)) ≤ thin s (m*n) (fun k => majority k t) := FrontierRL.NoisyVotes.spread_advantage
#print axioms FrontierRL.NoisyVotes.spread_advantage
example : ∀ (c w : ℝ) (k : ℕ), (2*(k : ℝ)+3)*w * arc (fun x => (w+c*x)^(k+1)) + ((k : ℝ)+1)*(c^2-w^2) * arc (fun x => (w+c*x)^k) - ((k : ℝ)+2) * arc (fun x => (w+c*x)^(k+2)) = -2*c*w^(k+1)/π := FrontierRL.NoisyVotes.arc_moment
#print axioms FrontierRL.NoisyVotes.arc_moment
example : ∀ (r : ℝ) (k : ℕ), ((k : ℝ)+2)*moment r (k+2) = (2*(k : ℝ)+3)*(1-r)*moment r (k+1) + ((k : ℝ)+1)*(2*r-1)*moment r k := FrontierRL.NoisyVotes.moment_rec
#print axioms FrontierRL.NoisyVotes.moment_rec
example : ∀ (r : ℝ), moment r 0 = 1 := FrontierRL.NoisyVotes.moment_zero
#print axioms FrontierRL.NoisyVotes.moment_zero
example : ∀ (r : ℝ), moment r 1 = 1-r := FrontierRL.NoisyVotes.moment_one
#print axioms FrontierRL.NoisyVotes.moment_one
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hl : r < 1) (k : ℕ), 0 < moment r k := FrontierRL.NoisyVotes.moment_pos
#print axioms FrontierRL.NoisyVotes.moment_pos
example : ∀ {r q : ℝ} (_h : q ≤ r) {n : ℕ} (_ho : Odd n), moment r n ≤ moment q n := FrontierRL.NoisyVotes.moment_odd
#print axioms FrontierRL.NoisyVotes.moment_odd
example : ∀ {r : ℝ} (_hr : 0 ≤ r) {n : ℕ} (_he : Even n), moment r (n+1) ≤ moment r n := FrontierRL.NoisyVotes.moment_even
#print axioms FrontierRL.NoisyVotes.moment_even
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hs : r ≤ 1/2) (n : ℕ), moment r (n+1) ≤ moment r n := FrontierRL.NoisyVotes.moment_small
#print axioms FrontierRL.NoisyVotes.moment_small
example : ∀ (r : ℝ), moment r 2 = 3*r^2/2-2*r+1 := FrontierRL.NoisyVotes.moment_two
#print axioms FrontierRL.NoisyVotes.moment_two
example : ∀ (r : ℝ), moment r 3 = -5*r^3/2+9*r^2/2-3*r+1 := FrontierRL.NoisyVotes.moment_three
#print axioms FrontierRL.NoisyVotes.moment_three
example : ∀ (r : ℝ), moment r 4 = 35*r^4/8-10*r^3+9*r^2-4*r+1 := FrontierRL.NoisyVotes.moment_four
#print axioms FrontierRL.NoisyVotes.moment_four
example : ∀ (r : ℝ), moment r 5 = -63*r^5/8+175*r^4/8-25*r^3+15*r^2-5*r+1 := FrontierRL.NoisyVotes.moment_five
#print axioms FrontierRL.NoisyVotes.moment_five
example : ∀ (r : ℝ), moment r 6 = 231*r^6/16-189*r^5/4+525*r^4/8-50*r^3+45*r^2/2-6*r+1 := FrontierRL.NoisyVotes.moment_six
#print axioms FrontierRL.NoisyVotes.moment_six
example : ∀ (r : ℝ), moment r 7 = -429*r^7/16+1617*r^6/16-1323*r^5/8+1225*r^4/8-175*r^3/2+63*r^2/2-7*r+1 := FrontierRL.NoisyVotes.moment_seven
#print axioms FrontierRL.NoisyVotes.moment_seven
example : ∀ (r : ℝ), moment r 8 = 6435*r^8/128-429*r^7/2+1617*r^6/4-441*r^5+1225*r^4/4-140*r^3+42*r^2-8*r+1 := FrontierRL.NoisyVotes.moment_eight
#print axioms FrontierRL.NoisyVotes.moment_eight
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5), moment r 3 ≤ moment r 1 := FrontierRL.NoisyVotes.moment_1_3
#print axioms FrontierRL.NoisyVotes.moment_1_3
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5), moment r 5 ≤ moment r 3 := FrontierRL.NoisyVotes.moment_3_5
#print axioms FrontierRL.NoisyVotes.moment_3_5
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5), moment r 6 ≤ moment r 3 := FrontierRL.NoisyVotes.moment_3_6
#print axioms FrontierRL.NoisyVotes.moment_3_6
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5), moment r 7 ≤ moment r 5 := FrontierRL.NoisyVotes.moment_5_7
#print axioms FrontierRL.NoisyVotes.moment_5_7
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5), moment r 8 ≤ moment r 7 := FrontierRL.NoisyVotes.moment_7_8
#print axioms FrontierRL.NoisyVotes.moment_7_8
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5) (k : ℕ) (_h : moment r (k+1) ≤ moment r k), moment r (k+2+1) ≤ moment r (k+2) := FrontierRL.NoisyVotes.propagate
#print axioms FrontierRL.NoisyVotes.propagate
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5) (k : ℕ) (_hk : 7 ≤ k), moment r (k+1) ≤ moment r k := FrontierRL.NoisyVotes.moment_tail
#print axioms FrontierRL.NoisyVotes.moment_tail
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5) {k l : ℕ} (_hk : 7 ≤ k) (_hl : k ≤ l), moment r l ≤ moment r k := FrontierRL.NoisyVotes.moment_later
#print axioms FrontierRL.NoisyVotes.moment_later
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (_hu : r ≤ 4/5) {k : ℕ} (_hk : 3 ≤ k) (_h4 : k ≠ 4), moment r k ≤ moment r 3 := FrontierRL.NoisyVotes.after_three
#print axioms FrontierRL.NoisyVotes.after_three
example : ∀ {r q : ℝ} (_hq : 0 ≤ q) (_h : q ≤ r) (_hu : r ≤ 4/5) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 1 ≤ n), moment r (m*n) ≤ moment q n := FrontierRL.NoisyVotes.moment_compare
#print axioms FrontierRL.NoisyVotes.moment_compare
example : ∀ {s t z : ℝ} (_hz : z^2 = 1-t^2) (_hp : 0 < 1-s+s*z) (n : ℕ), thin s n (fun j => tie j t) = (1-s+s*z)^n * moment (active s z) n := FrontierRL.NoisyVotes.normalize_ties
#print axioms FrontierRL.NoisyVotes.normalize_ties
example : ∀ {s z Z : ℝ} (_hs : 0 < s) (_hu : s < 1) (_hz : 0 ≤ Z) (_hle : Z ≤ z) (_h1 : z ≤ 1), 0 ≤ active s Z ∧ active s Z ≤ active s z ∧ active s z ≤ s := FrontierRL.NoisyVotes.active_order
#print axioms FrontierRL.NoisyVotes.active_order
example : ∀ {s z Z : ℝ} (_hs : 0 < s) (_hu : s < 1) (_hz : 0 < z) (_h1 : z < 1) {m : ℕ} (_hm : 3 ≤ m) (_h : z^m ≤ Z), (1-s+s*z)^m < 1-s+s*Z := FrontierRL.NoisyVotes.scale_strict
#print axioms FrontierRL.NoisyVotes.scale_strict
example : ∀ {s t : ℝ} (_hs : 0 < s) (_hu : s ≤ 4/5) (_ht : 0 < t) (_hv : t < 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 1 ≤ n), thin s (m*n) (fun k => tie k t) < thin s n (fun k => tie k (majority m t)) := FrontierRL.NoisyVotes.spread_ties
#print axioms FrontierRL.NoisyVotes.spread_ties
example : ∀ {s t : ℝ} (_hs : 0 < s) (_hu : s ≤ 4/5) (_ht : 0 < t) (_hv : t < 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 1 ≤ n), wins s (majority m t) n < wins s t (m*n) := FrontierRL.NoisyVotes.noisy_spread
#print axioms FrontierRL.NoisyVotes.noisy_spread
example : ∀ (n : ℕ) (f : ℤ → ℝ), walk 1 n f = f n := FrontierRL.NoisyVotes.noiseless_walk
#print axioms FrontierRL.NoisyVotes.noiseless_walk
example : ∀ (s : ℝ) (n : ℕ), wins s 1 n = 1-(1-s)^n := FrontierRL.NoisyVotes.noiseless_wins
#print axioms FrontierRL.NoisyVotes.noiseless_wins
example : ∀ {s t : ℝ} (_hs : 0 < s) (_hu : s ≤ 4/5) (_ht : 0 < t) (_hv : t ≤ 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 1 ≤ n), wins s (majority m t) n < wins s t (m*n) := FrontierRL.NoisyVotes.spread
#print axioms FrontierRL.NoisyVotes.spread
example : ∀ {a b u v : ℝ} (_hb : 0 ≤ b) (_ha : b < a) (_hv : 0 < v) (_hu : v ≤ u), 0 < bias a b u v := FrontierRL.NoisyVotes.bias_pos
#print axioms FrontierRL.NoisyVotes.bias_pos
example : ∀ {a b u v : ℝ} (_hb : 0 ≤ b) (_ha : b < a) (_hv : 0 < v) (_hu : v ≤ u), bias a b u v ≤ u := FrontierRL.NoisyVotes.bias_le
#print axioms FrontierRL.NoisyVotes.bias_le
example : ∀ {a b u v : ℝ} (_hb : 0 ≤ b) (_ha : b < a) (_hv : 0 < v) (_hu : v ≤ u) (_h1 : u ≤ 1) (m : ℕ), bias a b (majority m u) (majority m v) ≤ majority m (bias a b u v) := FrontierRL.NoisyVotes.compare_bias
#print axioms FrontierRL.NoisyVotes.compare_bias
example : ∀ {u v : ℝ} (_hv : 0 < v) (_hu : v ≤ u) (_h1 : u ≤ 1) {m : ℕ} (_hm : 1 ≤ m), 0 < majority m v ∧ majority m v ≤ majority m u ∧ majority m u ≤ 1 := FrontierRL.NoisyVotes.ordered_votes
#print axioms FrontierRL.NoisyVotes.ordered_votes
example : ∀ {a b u v : ℝ} (_hb : 0 ≤ b) (_ha : b < a) (_hs : a+b ≤ 4/5) (_hv : 0 < v) (_hu : v ≤ u) (_h1 : u ≤ 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 1 ≤ n), wins (a+b) (bias a b (majority m u) (majority m v)) n < wins (a+b) (bias a b u v) (m*n) := FrontierRL.NoisyVotes.exclusive_comparison
#print axioms FrontierRL.NoisyVotes.exclusive_comparison
example : ∀ (q : ℝ), pos (2*q-1) = q ∧ neg (2*q-1) = 1-q := FrontierRL.NoisyVotes.label_law
#print axioms FrontierRL.NoisyVotes.label_law
example : ∀ {a b : ℝ} (_hs : 0 < a+b) (qb qw : ℝ), (a+b)*pos (bias a b (2*qb-1) (2*qw-1)) = a*qb+b*(1-qw) ∧ (a+b)*neg (bias a b (2*qb-1) (2*qw-1)) = a*(1-qb)+b*qw := FrontierRL.NoisyVotes.gap_law
#print axioms FrontierRL.NoisyVotes.gap_law
example : ∀ {a b : ℝ} (_hs : 0 < a+b) (qb qw : ℝ) (n : ℕ) (f : ℤ → ℝ), gaps a b qb qw n f = thin (a+b) n (fun k => walk (bias a b (2*qb-1) (2*qw-1)) k f) := FrontierRL.NoisyVotes.gap_distribution
#print axioms FrontierRL.NoisyVotes.gap_distribution
example : ∀ {a b : ℝ} (_hs : 0 < a+b) (qb qw : ℝ) (n : ℕ), success a b qb qw n = wins (a+b) (bias a b (2*qb-1) (2*qw-1)) n := FrontierRL.NoisyVotes.success_eq
#print axioms FrontierRL.NoisyVotes.success_eq
example : ∀ (t : ℝ) {m : ℕ} (_ho : Odd m), tie m t = 0 := FrontierRL.NoisyVotes.no_odd_tie
#print axioms FrontierRL.NoisyVotes.no_odd_tie
example : ∀ (q : ℝ) {m : ℕ} (_ho : Odd m), 2*labels m q-1 = majority m (2*q-1) := FrontierRL.NoisyVotes.majority_labels
#print axioms FrontierRL.NoisyVotes.majority_labels
example : ∀ {a b qb qw : ℝ} (_hb : 0 ≤ b) (_ha : b < a) (_hs : a+b ≤ 4/5) (_hw : 1/2 < qw) (_hq : qw ≤ qb) (_h1 : qb ≤ 1) {m n : ℕ} (_hm : 3 ≤ m) (_ho : Odd m) (_hn : 1 ≤ n), success a b (labels m qb) (labels m qw) n < success a b qb qw (m*n) := FrontierRL.NoisyVotes.one_label_wins
#print axioms FrontierRL.NoisyVotes.one_label_wins
example : ∀ {pw pb₀ pb₁ : ℝ} (_hw : 1/2 ≤ pw) (_hw1 : pw ≤ 1) (_hb0 : pb₀ ≤ 1) (_hb1 : 1/2 ≤ pb₁), (1-pw)*pb₀ + pw*(1-pb₁) ≤ 3/4 := FrontierRL.NoisyVotes.disagreement_cap
#print axioms FrontierRL.NoisyVotes.disagreement_cap
example : ∀ {pw pb₀ pb₁ qb qw : ℝ} (_hw : 1/2 ≤ pw) (_hw1 : pw ≤ 1) (__hb0 : 1/2 ≤ pb₀) (_hb0 : pb₀ ≤ 1) (_hb1 : 1/2 ≤ pb₁) (_hbU : pb₁ ≤ 1) (_hbetter : pw < (1-pw)*pb₀+pw*pb₁) (_hqw : 1/2 < qw) (_hq : qw ≤ qb) (_hqb : qb ≤ 1) {m n : ℕ} (_hm : 1 < m) (_ho : Odd m) (_hn : 0 < n), success ((1-pw)*pb₀) (pw*(1-pb₁)) (labels m qb) (labels m qw) n < success ((1-pw)*pb₀) (pw*(1-pb₁)) qb qw (m*n) := FrontierRL.NoisyVotes.dorner_hardt
#print axioms FrontierRL.NoisyVotes.dorner_hardt
example : ∀ {qb qw : ℝ} (_hw : 1/2 < qw) (_hq : qw ≤ qb) (_hu : qb ≤ 1) (ms : List ℕ) (_hl : levels ms), 1/2 < cascade ms qw ∧ cascade ms qw ≤ cascade ms qb ∧ cascade ms qb ≤ 1 := FrontierRL.NoisyVotes.cascade_order
#print axioms FrontierRL.NoisyVotes.cascade_order
example : ∀ {a b qb qw : ℝ} (_hb : 0 ≤ b) (_ha : b < a) (_hs : a+b ≤ 4/5) (_hw : 1/2 < qw) (_hq : qw ≤ qb) (_hu : qb ≤ 1) (ms : List ℕ) (_hl : levels ms) {n : ℕ} (_hn : 1 ≤ n), success a b (cascade ms qb) (cascade ms qw) n ≤ success a b qb qw (ms.prod*n) := FrontierRL.NoisyVotes.cascade_le
#print axioms FrontierRL.NoisyVotes.cascade_le
example : ∀ {a b qb qw : ℝ} (_hb : 0 ≤ b) (_ha : b < a) (_hs : a+b ≤ 4/5) (_hw : 1/2 < qw) (_hq : qw ≤ qb) (_hu : qb ≤ 1) (m : ℕ) (ms : List ℕ) (_hl : levels (m :: ms)) {n : ℕ} (_hn : 1 ≤ n), success a b (cascade (m :: ms) qb) (cascade (m :: ms) qw) n < success a b qb qw ((m :: ms).prod*n) := FrontierRL.NoisyVotes.nested_majorities
#print axioms FrontierRL.NoisyVotes.nested_majorities
example : ∀ (a b : ℝ), success a b (labels 3 (1/2)) (labels 3 (1/2)) 1 - success a b (1/2) (1/2) 3 = (a+b)*(1-(a+b))*(5*(a+b)-4)/4 := FrontierRL.NoisyVotes.uninformative_gap
#print axioms FrontierRL.NoisyVotes.uninformative_gap
example : ∀ {a b : ℝ} (_hs : 4/5 < a+b) (_hu : a+b < 1), ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 1/2 < q → q < 1/2+δ → success a b q q 3 < success a b (labels 3 q) (labels 3 q) 1 := FrontierRL.NoisyVotes.reverse_near_half
#print axioms FrontierRL.NoisyVotes.reverse_near_half
example : ∀ {a b : ℝ} (_hs : 4/5 < a+b) (_hu : a+b < 1), ∃ q : ℝ, 1/2 < q ∧ q < 1 ∧ success a b q q 3 < success a b (labels 3 q) (labels 3 q) 1 := FrontierRL.NoisyVotes.sharpness
#print axioms FrontierRL.NoisyVotes.sharpness
example : ∀ (q : ℝ), success 1 0 q q 3 = success 1 0 (labels 3 q) (labels 3 q) 1 := FrontierRL.NoisyVotes.always_active
#print axioms FrontierRL.NoisyVotes.always_active

end FrontierRL.NoisyVotes

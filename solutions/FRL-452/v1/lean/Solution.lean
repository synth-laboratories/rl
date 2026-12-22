import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace FrontierRL.Keyboard452

open Finset
noncomputable section

abbrev Key (I : Type) := I × Bool
abbrev Table (S I A : Type) := Key I → S → A → I → ℝ
abbrev Library (I : Type) := Finset (Key I)

variable {S I A : Type}

def ternary (B : Library I) (w : Key I → ℤ) : Prop :=
  ∀ i, |w i| ≤ 1 ∧ (i ∉ B → w i = 0)

def collapse (w : Key I → ℤ) (j : I) : ℤ := w (j, true) - w (j, false)

def copies [DecidableEq I] (B : Library I) (j : I) : ℕ :=
  (if (j,true) ∈ B then 1 else 0) + (if (j,false) ∈ B then 1 else 0)

def available [DecidableEq I] (B : Library I) (x : I → ℤ) : Prop :=
  ∀ j, (x j).natAbs ≤ copies B j

def score [Fintype I] (Q : Table S I A) (x : I → ℤ) (i : Key I) (s : S) (a : A) : ℝ :=
  ∑ j, (x j : ℝ) * Q i s a j

def terminal [Fintype I] (Q : Table S I A) (B : Library I) (x : I → ℤ) (s : S) : Prop :=
  ∀ i ∈ B, ∀ a, score Q x i s a ≤ 0

def covers [Fintype I] (Q : Table S I A) (B : Library I) : Prop :=
  B.Nonempty ∧ ∀ s, ∃ w, ternary B w ∧ terminal Q B (collapse w) s ∧
    ∃ t, ¬ terminal Q B (collapse w) t

def proper [Fintype I] (Q : Table S I A) : Prop :=
  ∀ x : I → ℤ, x ≠ 0 → ∀ i, ∃ t a, 0 < score Q x i t a

def combination [Fintype I] (f : S → I → ℝ) (x : I → ℤ) (s : S) : ℝ :=
  ∑ j, (x j : ℝ) * f s j

def signed (f : S → I → ℝ) (i : Key I) (s : S) : ℝ :=
  if i.2 then f s i.1 else -f s i.1

def orthogonal [Fintype S] [Fintype I] [DecidableEq I] (p : S → ℝ)
    (f : S → I → ℝ) : Prop :=
  Fintype.card S = Fintype.card I + 1 ∧
  (∀ s, 0 < p s) ∧ (∑ s, p s) = 1 ∧
  (∀ j, ∑ s, p s * f s j = 0) ∧
  ∀ j k, (∑ s, p s * f s j * f s k) = if j = k then 1 else 0

end

end FrontierRL.Keyboard452
namespace FrontierRL.Keyboard452

open Finset
noncomputable section
variable {S I A : Type}

structure Model (S A : Type) [Fintype S] where
  P : S → A → S → ℝ
  pos : ∀ s a t, 0 ≤ P s a t
  prob : ∀ s a, ∑ t, P s a t = 1
  γ : ℝ
  disc : 0 < γ
  small : γ < 1

variable [Fintype S]

def step (M : Model S A) (g V : S → ℝ) (s : S) (a : A) : ℝ :=
  ∑ t, M.P s a t * (g t - g s + M.γ * V t)

def evaluates (M : Model S A) (g : S → ℝ) (u : S → Option A) (V : S → ℝ) : Prop :=
  ∀ s, V s = match u s with
    | none => 0
    | some a => step M g V s a

def optimal [LinearOrder A] (M : Model S A) (g : S → ℝ) (u : S → Option A) : Prop :=
  ∃ V, evaluates M g u V ∧ (∀ s, 0 ≤ V s) ∧ (∀ s a, step M g V s a ≤ V s) ∧
    (∀ s, V s = 0 → u s = none) ∧
    ∀ s a, u s = some a → ∀ b, step M g V s b = V s → a ≤ b

def realizes [LinearOrder A] (M : Model S A) (f : S → I → ℝ) (Q : Table S I A) : Prop :=
  ∃ u : Key I → S → Option A, (∀ i, optimal M (signed f i) (u i)) ∧
    ∀ i j, ∃ V, evaluates M (fun s => f s j) (u i) V ∧
      ∀ s a, Q i s a j = step M (fun t => f t j) V s a

def refresh [DecidableEq S] (p : S → ℝ) (r : ℝ) (s t : S) : ℝ :=
  (if s = t then 1 - r else 0) + r * p t

def dynamics [DecidableEq S] (p : S → ℝ) (r : ℝ) (active : S → Prop)
    [DecidablePred active] (s a t : S) : ℝ :=
  if active s then (if a = t then 1 else 0) else refresh p r s t

end

end FrontierRL.Keyboard452
namespace FrontierRL.Keyboard452

open Finset
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq S]

def built (M : Model S S) (p : S → ℝ) (r : ℝ) (active : S → Prop)
    [DecidablePred active] (g : ℝ) : Prop :=
  M.γ = g ∧ M.P = dynamics p r active

def regular (M : Model S S) (p : S → ℝ) (r : ℝ) : Prop :=
  (∀ s t, 0 < refresh p r s t) ∧
  (∀ s, (∑ t, refresh p r s t) = 1) ∧
  (∀ s t, p s * refresh p r s t = p t * refresh p r t s) ∧
  (∀ t, (∑ s, p s * refresh p r s t) = p t) ∧
  (∀ s t, (∑ a, refresh p r s a * M.P s a t) = refresh p r s t)

end

end FrontierRL.Keyboard452
namespace FrontierRL.Keyboard452

open Finset
noncomputable section

variable {S I A : Type} [Fintype S] [Fintype I]

private theorem step_combination (M : Model S A) (f : S → I → ℝ)
    (x : I → ℤ) (W : I → S → ℝ) (s : S) (a : A) :
    step M (combination f x) (fun t => ∑ j, (x j : ℝ) * W j t) s a =
      ∑ j, (x j : ℝ) * step M (fun t => f t j) (W j) s a := by
  unfold step combination
  calc
    _ = ∑ t, ∑ j, M.P s a t * ((x j : ℝ) *
        (f t j - f s j + M.γ * W j t)) := by
      apply sum_congr rfl
      intro t _
      rw [mul_sum]
      rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ j, ∑ t, M.P s a t * ((x j : ℝ) *
        (f t j - f s j + M.γ * W j t)) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      ring

theorem score_eval [LinearOrder A] (M : Model S A) (f : S → I → ℝ)
    (Q : Table S I A) (hQ : realizes M f Q) (x : I → ℤ) (i : Key I) :
    ∃ u V, optimal M (signed f i) u ∧ evaluates M (combination f x) u V ∧
      ∀ s a, score Q x i s a = step M (combination f x) V s a := by
  classical
  obtain ⟨u, hu, hq⟩ := hQ
  choose W hw hwa using hq i
  let V : S → ℝ := fun t => ∑ j, (x j : ℝ) * W j t
  refine ⟨u i, V, hu i, ?_, ?_⟩
  · intro s
    cases h : u i s with
    | none =>
      change (∑ j, (x j : ℝ) * W j s) = 0
      have hz : ∀ j, W j s = 0 := by
        intro j
        simpa only [h] using hw j s
      simp [hz]
    | some a =>
      change (∑ j, (x j : ℝ) * W j s) = step M (combination f x) V s a
      rw [step_combination]
      apply sum_congr rfl
      intro j _
      rw [show W j s = step M (fun t => f t j) (W j) s a by
        simpa only [h] using hw j s]
  · intro s a
    unfold score
    rw [step_combination]
    apply sum_congr rfl
    intro j _
    rw [hwa j s a]

private theorem shifted_step (M : Model S A) (g V : S → ℝ) (s : S) (a : A) :
    g s + step M g V s a =
      ∑ t, M.P s a t * ((1 - M.γ) * g t + M.γ * (g t + V t)) := by
  unfold step
  calc
    _ = (∑ t, M.P s a t * g s) +
        ∑ t, M.P s a t * (g t - g s + M.γ * V t) := by
      rw [← sum_mul, M.prob, one_mul]
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      ring

private theorem shifted_step_le (M : Model S A) (g V : S → ℝ) (s : S) (a : A)
    (m w : ℝ) (hm : ∀ t, g t ≤ m) (hw : ∀ t, g t + V t ≤ w) :
    g s + step M g V s a ≤ (1 - M.γ) * m + M.γ * w := by
  rw [shifted_step]
  calc
    _ ≤ ∑ t, M.P s a t * ((1 - M.γ) * m + M.γ * w) := by
      apply sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (M.pos s a t)
      exact add_le_add (mul_le_mul_of_nonneg_left (hm t) (sub_nonneg.mpr M.small.le))
        (mul_le_mul_of_nonneg_left (hw t) M.disc.le)
    _ = _ := by rw [← sum_mul, M.prob, one_mul]

private theorem shifted_step_ge (M : Model S A) (g V : S → ℝ) (s : S) (a : A)
    (m w : ℝ) (hm : ∀ t, m ≤ g t) (hw : ∀ t, w ≤ g t + V t) :
    (1 - M.γ) * m + M.γ * w ≤ g s + step M g V s a := by
  rw [shifted_step]
  calc
    _ = ∑ t, M.P s a t * ((1 - M.γ) * m + M.γ * w) := by
      rw [← sum_mul, M.prob, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (M.pos s a t)
      exact add_le_add (mul_le_mul_of_nonneg_left (hm t) (sub_nonneg.mpr M.small.le))
        (mul_le_mul_of_nonneg_left (hw t) M.disc.le)

private theorem eval_upper [Nonempty S] (M : Model S A) (g : S → ℝ) (u : S → Option A)
    (V : S → ℝ) (hV : evaluates M g u V) (m : ℝ) (hm : ∀ t, g t ≤ m) :
    (∀ t, g t + V t ≤ m) ∧ ∀ t a, g t + step M g V t a ≤ m := by
  classical
  obtain ⟨t, _, ht⟩ := exists_max_image (univ : Finset S) (fun t => g t + V t) univ_nonempty
  have ht' : ∀ z, g z + V z ≤ g t + V t := fun z => ht z (mem_univ z)
  have hw : g t + V t ≤ m := by
    cases h : u t with
    | none =>
      have hz : V t = 0 := by simpa only [h] using hV t
      rw [hz, add_zero]
      exact hm t
    | some a =>
      have hq : V t = step M g V t a := by simpa only [h] using hV t
      have hb := shifted_step_le M g V t a m (g t + V t) hm ht'
      rw [← hq] at hb
      by_contra! hbad
      have hpos := mul_pos (sub_pos.mpr M.small) (sub_pos.mpr hbad)
      nlinarith
  have hbound : ∀ z, g z + V z ≤ m := fun z => (ht' z).trans hw
  refine ⟨hbound, fun z a => ?_⟩
  have hq := shifted_step_le M g V z a m m hm hbound
  linarith

private theorem eval_lower [Nonempty S] (M : Model S A) (g : S → ℝ) (u : S → Option A)
    (V : S → ℝ) (hV : evaluates M g u V) (m : ℝ) (hm : ∀ t, m ≤ g t) :
    (∀ t, m ≤ g t + V t) ∧ ∀ t a, m ≤ g t + step M g V t a := by
  classical
  obtain ⟨t, _, ht⟩ := exists_min_image (univ : Finset S) (fun t => g t + V t) univ_nonempty
  have ht' : ∀ z, g t + V t ≤ g z + V z := fun z => ht z (mem_univ z)
  have hw : m ≤ g t + V t := by
    cases h : u t with
    | none =>
      have hz : V t = 0 := by simpa only [h] using hV t
      rw [hz, add_zero]
      exact hm t
    | some a =>
      have hq : V t = step M g V t a := by simpa only [h] using hV t
      have hb := shifted_step_ge M g V t a m (g t + V t) hm ht'
      rw [← hq] at hb
      by_contra! hbad
      have hpos := mul_pos (sub_pos.mpr M.small) (sub_pos.mpr hbad)
      nlinarith
  have hbound : ∀ z, m ≤ g z + V z := fun z => hw.trans (ht' z)
  refine ⟨hbound, fun z a => ?_⟩
  have hq := shifted_step_ge M g V z a m m hm hbound
  linarith

theorem evaluates_le (M : Model S A) (g : S → ℝ) (u : S → Option A) (V : S → ℝ)
    (hV : evaluates M g u V) (s : S) (hs : ∀ t, g t ≤ g s) :
    (∀ t, g t + V t ≤ g s) ∧ ∀ t a, g t + step M g V t a ≤ g s := by
  letI : Nonempty S := ⟨s⟩
  exact eval_upper M g u V hV (g s) hs

theorem evaluates_ge (M : Model S A) (g : S → ℝ) (u : S → Option A) (V : S → ℝ)
    (hV : evaluates M g u V) (s : S) (hs : ∀ t, g s ≤ g t) :
    (∀ t, g s ≤ g t + V t) ∧ ∀ t a, g s ≤ g t + step M g V t a := by
  letI : Nonempty S := ⟨s⟩
  exact eval_lower M g u V hV (g s) hs

theorem proper_table [LinearOrder S] (M : Model S S)
    (p : S → ℝ) (r : ℝ) (hR : regular M p r) (f : S → I → ℝ)
    (hF : ∀ x : I → ℤ, x ≠ 0 → ∃ s t, combination f x s ≠ combination f x t)
    (Q : Table S I S) (hQ : realizes M f Q) : proper Q := by
  classical
  intro x hx i
  obtain ⟨b, c, hbc⟩ := hF x hx
  letI : Nonempty S := ⟨b⟩
  let g := combination f x
  obtain ⟨u, V, _, hV, hscore⟩ := score_eval M f Q hQ x i
  obtain ⟨s, _, hs⟩ := exists_min_image (univ : Finset S) g univ_nonempty
  have hm : ∀ t, g s ≤ g t := fun t => hs t (mem_univ t)
  have hneq : ¬ ∀ t, g t ≤ g s := by
    intro h
    apply hbc
    change g b = g c
    exact (le_antisymm (h b) (hm b)).trans (le_antisymm (hm c) (h c))
  push_neg at hneq
  obtain ⟨t, ht⟩ := hneq
  have hpos : ∃ a, 0 < M.P s a t := by
    by_contra! hz
    have hn : (∑ a, refresh p r s a * M.P s a t) ≤ 0 := by
      apply sum_nonpos
      intro a _
      exact mul_nonpos_of_nonneg_of_nonpos (hR.1 s a).le (hz a)
    rw [hR.2.2.2.2 s t] at hn
    exact (not_le_of_gt (hR.1 s t)) hn
  obtain ⟨a, ha⟩ := hpos
  have hbound := (evaluates_ge M g u V hV s hm).1
  have hsum : (∑ z, M.P s a z * g s) <
      ∑ z, M.P s a z * ((1 - M.γ) * g z + M.γ * (g z + V z)) := by
    apply sum_lt_sum
    · intro z _
      apply mul_le_mul_of_nonneg_left _ (M.pos s a z)
      have hh := add_le_add (mul_le_mul_of_nonneg_left (hm z) (sub_nonneg.mpr M.small.le))
        (mul_le_mul_of_nonneg_left (hbound z) M.disc.le)
      linarith
    · refine ⟨t, mem_univ t, ?_⟩
      apply mul_lt_mul_of_pos_left _ ha
      have hh := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left ht (sub_pos.mpr M.small))
        (mul_le_mul_of_nonneg_left (hbound t) M.disc.le)
      linarith
  rw [← sum_mul, M.prob, one_mul, ← shifted_step] at hsum
  refine ⟨s, a, ?_⟩
  rw [hscore]
  change 0 < step M g V s a
  linarith

theorem terminal_max [LinearOrder A] (M : Model S A) (f : S → I → ℝ)
    (Q : Table S I A) (hQ : realizes M f Q) (x : I → ℤ) (B : Library I)
    (s : S) (hs : ∀ t, combination f x t ≤ combination f x s) :
    terminal Q B x s := by
  intro i _ a
  obtain ⟨u, V, _, hV, hscore⟩ := score_eval M f Q hQ x i
  rw [hscore]
  have h := (evaluates_le M (combination f x) u V hV s hs).2 s a
  linarith

theorem passive_bound [DecidableEq S] (M : Model S S) (p : S → ℝ) (r g : ℝ)
    (hp : ∀ s, 0 < p s) (hn : (∑ s, p s) = 1) (hr : 0 < r) (hr1 : r < 1)
    (active : S → Prop) [DecidablePred active] (hM : built M p r active g)
    (f : S → ℝ) (u : S → Option S) (V : S → ℝ) (hV : evaluates M f u V)
    (s : S) (hs : ¬active s) (l : ℝ) (hL : ∀ t, f s - f t ≤ l) :
    -r*l/(1-g) ≤ V s := by
  classical
  letI : Nonempty S := ⟨s⟩
  have hg : 0 < 1 - g := by rw [← hM.1]; exact sub_pos.mpr M.small
  have hl : 0 ≤ l := by simpa using hL s
  have hneg : -r*l/(1-g) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [mul_nonneg hr.le hl]) hg.le
  by_cases hv : 0 ≤ V s
  · exact hneg.trans hv
  · have hv' : V s < 0 := lt_of_not_ge hv
    cases h : u s with
    | none =>
      have hz : V s = 0 := by simpa only [h] using hV s
      exact (hv (hz ▸ le_rfl)).elim
    | some a =>
      have hq : V s = step M f V s a := by simpa only [h] using hV s
      have hf : ∀ t, f s - l ≤ f t := fun t => by linarith [hL t]
      have hb := (eval_lower M f u V hV (f s - l) hf).1
      let z : S → ℝ := fun t => f t - f s + M.γ * V t
      have hz : ∀ t, -l ≤ z t := by
        intro t
        have hh := add_le_add (mul_le_mul_of_nonneg_left (hf t) (sub_nonneg.mpr M.small.le))
          (mul_le_mul_of_nonneg_left (hb t) M.disc.le)
        dsimp [z]
        linarith
      have hsum : -l ≤ ∑ t, p t * z t := by
        calc
          _ = ∑ t, p t * (-l) := by rw [← sum_mul, hn, one_mul]
          _ ≤ _ := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hz t) (hp t).le
      have hsplit : V s = (1 - r) * (M.γ * V s) + r * ∑ t, p t * z t := by
        calc
          V s = step M f V s a := hq
          _ = _ := by
            change (∑ t, M.P s a t * z t) = _
            simp only [hM.2, dynamics, hs, if_false, refresh]
            simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, zero_mul,
              sum_ite_eq, mem_univ, if_true]
            simp [z]
      have hpart := mul_le_mul_of_nonneg_left hsum hr.le
      have hweight : 0 ≤ 1-r ∧ 1-r ≤ 1 :=
        ⟨sub_nonneg.mpr hr1.le, sub_le_self 1 hr.le⟩
      have hself : M.γ * V s ≤ (1-r) * (M.γ * V s) := by
        calc
          _ = 1 * (M.γ * V s) := by rw [one_mul]
          _ ≤ _ := mul_le_mul_of_nonpos_right hweight.2
            (mul_nonpos_of_nonneg_of_nonpos M.disc.le hv'.le)
      rw [div_le_iff₀ hg, ← hM.1]
      linarith

end

end FrontierRL.Keyboard452
namespace FrontierRL.Keyboard452

open Finset
noncomputable section

variable {S I : Type} [Fintype S] [LinearOrder S] [Fintype I]
  {M : Model S S} {p : S → ℝ} {r g : ℝ} {active : S → Prop}
  [DecidablePred active] {f : S → I → ℝ} {Q : Table S I S}

theorem active_jump (hM : built M p r active g)
    (b V : S → ℝ) (s a : S) (hs : active s) :
    step M b V s a = b a - b s + g * V a := by
  simp [step, hM.2, hM.1, dynamics, hs]

theorem optimal_destination (hM : built M p r active g)
    (b : S → ℝ) (u : S → Option S) (hu : optimal M b u)
    (m : S) (hm : ∀ t, t ≠ m → b t < b m) :
    u m = none ∧ ∀ s, active s → s ≠ m → u s = some m := by
  obtain ⟨V, hV, hn, hmax, stop, _⟩ := hu
  have upper := (evaluates_le M b u V hV m (by
    intro t
    by_cases h : t = m
    · rw [h]
    · exact (hm t h).le)).1
  have top : V m = 0 := by linarith [upper m, hn m]
  refine ⟨stop m top, ?_⟩
  intro s hs hsm
  have h := hmax s m
  rw [active_jump hM b V s m hs, top, mul_zero, add_zero] at h
  have he := hV s
  cases hu' : u s with
  | none =>
    rw [hu'] at he
    change V s = 0 at he
    linarith [hm s hsm]
  | some a =>
    rw [hu'] at he
    change V s = step M b V s a at he
    rw [active_jump hM b V s a hs] at he
    by_cases ha : a = m
    · rw [ha]
    have hg : 0 < g := hM.1 ▸ M.disc
    have h1 : g < 1 := hM.1 ▸ M.small
    have hl := mul_le_mul_of_nonneg_left (show V a ≤ b m - b a by linarith [upper a]) hg.le
    linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr (hm a ha))]

theorem score_to_peak (hM : built M p r active g)
    (hQ : realizes M f Q) (x : I → ℤ) (i : Key I)
    (m : S) (hm : ∀ t, t ≠ m → signed f i t < signed f i m)
    (s : S) (hs : active s) :
    score Q x i s m = combination f x m - combination f x s ∧
    ∀ t, active t → t ≠ m →
      score Q x i s t =
        (1-g) * (combination f x t - combination f x s) +
          g * (combination f x m - combination f x s) := by
  obtain ⟨u, V, hu, hv, he⟩ := score_eval M f Q hQ x i
  obtain ⟨stop, go⟩ := optimal_destination hM _ _ hu m hm
  have v0 : V m = 0 := by rw [hv m, stop]
  constructor
  · rw [he, active_jump hM _ _ _ _ hs, v0, mul_zero, add_zero]
  intro t ht htm
  have vt : V t = step M (combination f x) V t m := by rw [hv t, go t ht htm]
  rw [he, active_jump hM _ _ _ _ hs, vt, active_jump hM _ _ t m ht, v0]
  ring

def protectedRate (f : S → I → ℝ) (r g : ℝ) : Prop :=
  ∀ (x : I → ℤ), (∀ j, (x j).natAbs ≤ 2) → ∀ s t u : S,
    combination f x s < combination f x t →
      g * r * (combination f x t - combination f x u) <
        (1-g) * (combination f x t - combination f x s)

theorem positive_passive_jump (hM : built M p r active g)
    (hp : ∀ s, 0 < p s) (hn : (∑ s, p s) = 1) (hr : 0 < r) (hr1 : r < 1)
    (hQ : realizes M f Q) (rate : protectedRate f r g)
    (x : I → ℤ) (hx : ∀ j, (x j).natAbs ≤ 2)
    (s t : S) (hs : active s) (ht : ¬active t)
    (hst : combination f x s < combination f x t) (i : Key I) :
    0 < score Q x i s t := by
  obtain ⟨u, V, _, hv, he⟩ := score_eval M f Q hQ x i
  obtain ⟨m, _, hmin⟩ := exists_min_image univ (combination f x) ⟨s, mem_univ s⟩
  have bound := passive_bound M p r g hp hn hr hr1 active hM (combination f x) u V hv t ht
    (combination f x t - combination f x m) (fun b => sub_le_sub_left (hmin b (mem_univ _)) _)
  have hg : 0 < g := hM.1 ▸ M.disc
  have h1 : 0 < 1 - g := sub_pos.mpr (hM.1 ▸ M.small)
  have lo := mul_le_mul_of_nonneg_left ((div_le_iff₀ h1).mp bound) hg.le
  rw [he, active_jump hM _ _ _ _ hs]
  apply pos_of_mul_pos_right _ h1.le
  linarith [rate x hx s t m hst]

omit [Fintype I] in
theorem bounded_by_two [DecidableEq I] (B : Library I) (x : I → ℤ) (hx : available B x) :
    ∀ j, (x j).natAbs ≤ 2 := by
  intro j
  apply (hx j).trans
  unfold copies
  split_ifs <;> decide

end
end FrontierRL.Keyboard452
namespace FrontierRL.Keyboard452

open Finset
noncomputable section
variable {S I : Type} [Fintype S] [DecidableEq S]

omit [Fintype S] in
private theorem refresh_pos (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (s t : S) :
    0 < refresh p r s t := by
  unfold refresh
  split <;> linarith [mul_pos hr (hp t)]

private theorem refresh_row (p : S → ℝ) (hn : (∑ s, p s) = 1)
    (r : ℝ) (s : S) : (∑ t, refresh p r s t) = 1 := by
  simp only [refresh, sum_add_distrib, ← mul_sum, hn, mul_one]
  simp

omit [Fintype S] in
private theorem refresh_balance (p : S → ℝ) (r : ℝ) (s t : S) :
    p s * refresh p r s t = p t * refresh p r t s := by
  by_cases h : s = t
  · subst t
    rfl
  · simp [refresh, h, Ne.symm h]
    ring

theorem build_model (p : S → ℝ) (hp : ∀ s, 0 < p s)
    (hn : (∑ s, p s) = 1) (r g : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hg : 0 < g) (hg1 : g < 1) (active : S → Prop) [DecidablePred active] :
    ∃ M : Model S S, built M p r active g ∧ regular M p r := by
  let M : Model S S :=
    { P := dynamics p r active
      pos := by
        intro s a t
        unfold dynamics
        split
        · split <;> norm_num
        · exact (refresh_pos p hp r hr hr1 s t).le
      prob := by
        intro s a
        by_cases h : active s
        · simp [dynamics, h]
        · simpa [dynamics, h] using refresh_row p hn r s
      γ := g
      disc := hg
      small := hg1 }
  refine ⟨M, ⟨rfl, rfl⟩, refresh_pos p hp r hr hr1,
    refresh_row p hn r, refresh_balance p r, ?_, ?_⟩
  · intro t
    calc
      (∑ s, p s * refresh p r s t) =
          ∑ s, p t * refresh p r t s := by
            apply sum_congr rfl
            intro s _
            exact refresh_balance p r s t
      _ = p t := by rw [← mul_sum, refresh_row p hn r t, mul_one]
  · intro s t
    change (∑ a, refresh p r s a * dynamics p r active s a t) = _
    by_cases h : active s
    · simp [dynamics, h, mul_ite]
    · simp only [dynamics, h, if_false, ← sum_mul]
      rw [refresh_row p hn r s, one_mul]

def spectralMix (p : S → ℝ) (a b : ℝ) (s t : S) : ℝ :=
  (if s = t then a else 0) + b * p t

theorem spectralMix_apply (p : S → ℝ) (a b : ℝ) (v : S → ℝ) (s : S) :
    (∑ t, spectralMix p a b s t * v t) =
      a * v s + b * (∑ t, p t * v t) := by
  simp only [spectralMix, add_mul, sum_add_distrib, ite_mul, zero_mul]
  rw [mul_sum]
  congr 1
  · simp
  · apply sum_congr rfl
    intro t _
    ring

private theorem spectralMix_column (p : S → ℝ) (hn : (∑ s, p s) = 1)
    (a b : ℝ) (u : S) :
    (∑ t, p t * spectralMix p a b t u) = (a + b) * p u := by
  simp only [spectralMix, mul_add, sum_add_distrib, mul_ite, mul_zero]
  rw [← sum_mul, hn, one_mul]
  simp
  ring

theorem spectralMix_mul (p : S → ℝ) (hn : (∑ s, p s) = 1)
    (a b c d : ℝ) (s u : S) :
    (∑ t, spectralMix p a b s t * spectralMix p c d t u) =
      spectralMix p (a * c) (a*d + b*c + b*d) s u := by
  rw [spectralMix_apply, spectralMix_column p hn]
  unfold spectralMix
  split <;> ring

-- The matrix I - γP for the refresh transition.
def refreshResolvent (p : S → ℝ) (r g : ℝ) (s t : S) : ℝ :=
  (if s = t then 1 else 0) - g * refresh p r s t

-- Explicit successor-representation matrix for the refresh transition.
def refreshSuccessor (p : S → ℝ) (r g : ℝ) (s t : S) : ℝ :=
  spectralMix p (1 / (1 - g*(1-r))) (g*r / ((1 - g*(1-r))*(1-g))) s t

omit [Fintype S] in
private theorem refreshResolvent_eq (p : S → ℝ) (r g : ℝ) (s t : S) :
    refreshResolvent p r g s t = spectralMix p (1-g*(1-r)) (-g*r) s t := by
  unfold refreshResolvent refresh spectralMix
  split <;> ring

private theorem coeff_pos (r g : ℝ) (hr : 0 < r) (hg : 0 < g) (hg1 : g < 1) :
    0 < 1-g*(1-r) := by
  nlinarith [mul_pos hg hr]

theorem successor_inverse (p : S → ℝ) (hn : (∑ s, p s) = 1)
    (r g : ℝ) (hr : 0 < r) (hg : 0 < g) (hg1 : g < 1) (s u : S) :
    (∑ t, refreshResolvent p r g s t * refreshSuccessor p r g t u) =
        (if s = u then 1 else 0) ∧
    (∑ t, refreshSuccessor p r g s t * refreshResolvent p r g t u) =
        (if s = u then 1 else 0) := by
  have hD : 1-g*(1-r) ≠ 0 := ne_of_gt (coeff_pos r g hr hg hg1)
  have hE : 1-g ≠ 0 := by linarith
  simp only [refreshResolvent_eq, refreshSuccessor]
  rw [spectralMix_mul p hn, spectralMix_mul p hn]
  have ha : (1-g*(1-r)) * (1 / (1-g*(1-r))) = 1 := by field_simp
  have hb : (1-g*(1-r)) * (g*r / ((1-g*(1-r))*(1-g))) +
      (-g*r)*(1 / (1-g*(1-r))) + (-g*r)*(g*r / ((1-g*(1-r))*(1-g))) = 0 := by
    field_simp
    ring
  have hc : (1 / (1-g*(1-r))) * (1-g*(1-r)) = 1 := by rw [mul_comm, ha]
  have hd : (1 / (1-g*(1-r)))*(-g*r) +
      (g*r / ((1-g*(1-r))*(1-g)))*(1-g*(1-r)) +
      (g*r / ((1-g*(1-r))*(1-g)))*(-g*r) = 0 := by
    convert hb using 1
    ring
  rw [ha, hb, hc, hd]
  simp [spectralMix]

theorem refresh_column [Fintype I] [DecidableEq I] (p : S → ℝ)
    (f : S → I → ℝ) (ho : orthogonal p f) (r : ℝ) (j : I) (s : S) :
    (∑ t, refresh p r s t * f t j) = (1-r) * f s j := by
  change (∑ t, spectralMix p (1-r) r s t * f t j) = _
  rw [spectralMix_apply, ho.2.2.2.1 j, mul_zero, add_zero]

theorem successor_column [Fintype I] [DecidableEq I] (p : S → ℝ)
    (f : S → I → ℝ) (ho : orthogonal p f) (r g : ℝ) (j : I) (s : S) :
    (∑ t, refreshSuccessor p r g s t * f t j) =
      (1 / (1-g*(1-r))) * f s j := by
  unfold refreshSuccessor
  rw [spectralMix_apply, ho.2.2.2.1 j, mul_zero, add_zero]

theorem successor_constant (p : S → ℝ) (hn : (∑ s, p s) = 1)
    (r g : ℝ) (hr : 0 < r) (hg : 0 < g) (hg1 : g < 1) (s : S) :
    (∑ t, refreshSuccessor p r g s t) = 1 / (1-g) := by
  have hD : 1-g*(1-r) ≠ 0 := ne_of_gt (coeff_pos r g hr hg hg1)
  have hE : 1-g ≠ 0 := by linarith
  have h := spectralMix_apply p (1 / (1-g*(1-r))) (g*r / ((1-g*(1-r))*(1-g)))
    (fun _ => 1) s
  simp only [mul_one, hn] at h
  unfold refreshSuccessor
  rw [h]
  field_simp
  ring

theorem successor_distinct (r g : ℝ) (hr : 0 < r) (hg : 0 < g) (hg1 : g < 1) :
    1 / (1-g*(1-r)) < 1 / (1-g) := by
  apply one_div_lt_one_div_of_lt (by linarith)
  nlinarith [mul_pos hg hr]

omit [DecidableEq S] in
theorem eigenvectors_nonzero [Fintype I] [DecidableEq I]
    (p : S → ℝ) (f : S → I → ℝ) (ho : orthogonal p f) :
    (fun _ : S => (1 : ℝ)) ≠ 0 ∧ ∀ j : I, (fun s => f s j) ≠ 0 := by
  constructor
  · intro hz
    have htotal : (∑ s, p s * (fun _ : S => (1 : ℝ)) s) = 1 := by
      simpa only [mul_one] using ho.2.2.1
    rw [hz] at htotal
    simp at htotal
  · intro j hz
    have hzero (s : S) : f s j = 0 := congrFun hz s
    have hnorm := ho.2.2.2.2 j j
    simp [hzero] at hnorm

omit [DecidableEq S] in
private theorem combination_inner [Fintype I] [DecidableEq I] (p : S → ℝ)
    (f : S → I → ℝ) (ho : orthogonal p f) (x : I → ℤ) (j : I) :
    (∑ s, p s * combination f x s * f s j) = (x j : ℝ) := by
  calc
    (∑ s, p s * combination f x s * f s j) =
        ∑ s, ∑ k, (x k : ℝ) * (p s * f s k * f s j) := by
          apply sum_congr rfl
          intro s _
          simp only [combination, mul_sum, sum_mul]
          apply sum_congr rfl
          intro k _
          ring
    _ = ∑ k, ∑ s, (x k : ℝ) * (p s * f s k * f s j) := sum_comm
    _ = ∑ k, (x k : ℝ) * (if k = j then 1 else 0) := by
      apply sum_congr rfl
      intro k _
      rw [← mul_sum, ho.2.2.2.2 k j]
    _ = (x j : ℝ) := by simp [mul_ite]

omit [DecidableEq S] in
theorem combination_not_constant [Fintype I] [DecidableEq I]
    (p : S → ℝ) (f : S → I → ℝ) (ho : orthogonal p f)
    (x : I → ℤ) (hx : x ≠ 0) :
    ¬ ∃ c : ℝ, ∀ s, combination f x s = c := by
  rintro ⟨c, hconst⟩
  apply hx
  funext j
  have hc : (x j : ℝ) = 0 := by
    rw [← combination_inner p f ho x j]
    simp only [hconst]
    calc
      (∑ s, p s * c * f s j) = ∑ s, c * (p s * f s j) := by
        apply sum_congr rfl
        intro s _
        ring
      _ = 0 := by rw [← mul_sum, ho.2.2.2.1 j, mul_zero]
  exact_mod_cast hc

omit [DecidableEq S] in
theorem combination_unequal [Nonempty S] [Fintype I] [DecidableEq I]
    (p : S → ℝ) (f : S → I → ℝ) (ho : orthogonal p f)
    (x : I → ℤ) (hx : x ≠ 0) :
    ∃ s t, combination f x s ≠ combination f x t := by
  classical
  by_contra! h
  obtain ⟨s⟩ := ‹Nonempty S›
  exact combination_not_constant p f ho x hx ⟨combination f x s, fun t => h t s⟩

end
end FrontierRL.Keyboard452

namespace FrontierRL.Keyboard452

open Finset Function
open scoped NNReal
noncomputable section

variable {S A : Type} [Fintype S]

private theorem step_le_add_distance (M : Model S A) (g V W : S → ℝ)
    (s : S) (a : A) : step M g V s a ≤ step M g W s a + M.γ * dist V W := by
  unfold step
  calc
    _ ≤ ∑ t, M.P s a t * (g t - g s + M.γ * W t + M.γ * dist V W) := by
      apply Finset.sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (M.pos s a t)
      have hdist := dist_le_pi_dist V W t
      rw [Real.dist_eq] at hdist
      have h : V t - W t ≤ dist V W := (le_abs_self _).trans hdist
      have h' := mul_le_mul_of_nonneg_left h M.disc.le
      linarith only [h', mul_sub M.γ (V t) (W t)]
    _ = (∑ t, M.P s a t * (g t - g s + M.γ * W t)) +
        ∑ t, M.P s a t * (M.γ * dist V W) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [← Finset.sum_mul, M.prob, one_mul]

private def optionStep (M : Model S A) (g V : S → ℝ) (s : S) (a : Option A) : ℝ :=
  match a with
  | none => 0
  | some b => step M g V s b

private theorem optionStep_le_add_distance (M : Model S A) (g V W : S → ℝ)
    (s : S) (a : Option A) :
    optionStep M g V s a ≤ optionStep M g W s a + M.γ * dist V W := by
  cases a with
  | none =>
    have h := mul_nonneg M.disc.le (dist_nonneg (x := V) (y := W))
    simpa [optionStep] using h
  | some b => exact step_le_add_distance M g V W s b

private def policyOperator (M : Model S A) (g : S → ℝ) (u : S → Option A)
    (V : S → ℝ) : S → ℝ := fun s => optionStep M g V s (u s)

private def discount (M : Model S A) : ℝ≥0 := ⟨M.γ, M.disc.le⟩

private theorem policy_contraction (M : Model S A) (g : S → ℝ) (u : S → Option A) :
    ContractingWith (discount M) (policyOperator M g u) := by
  constructor
  · exact M.small
  · apply LipschitzWith.of_dist_le_mul
    intro V W
    change dist (policyOperator M g u V) (policyOperator M g u W) ≤ M.γ * dist V W
    apply (dist_pi_le_iff (mul_nonneg M.disc.le dist_nonneg)).2
    intro s
    rw [Real.dist_eq, abs_le]
    have h := optionStep_le_add_distance M g V W s (u s)
    have h' := optionStep_le_add_distance M g W V s (u s)
    rw [dist_comm W V] at h'
    change -(M.γ * dist V W) ≤ optionStep M g V s (u s) - optionStep M g W s (u s) ∧
      optionStep M g V s (u s) - optionStep M g W s (u s) ≤ M.γ * dist V W
    constructor <;> linarith only [h, h']

-- Every fixed stopping policy has a unique value for any potential.
theorem evaluates_exists_unique (M : Model S A) (g : S → ℝ) (u : S → Option A) :
    ∃! V : S → ℝ, evaluates M g u V := by
  let F := policyOperator M g u
  let hf := policy_contraction M g u
  let V := ContractingWith.fixedPoint F hf
  have hV : F V = V := hf.fixedPoint_isFixedPt
  have hv (W : S → ℝ) : evaluates M g u W ↔ F W = W := by
    constructor
    · intro h
      funext s
      exact (h s).symm
    · intro h s
      exact (congrFun h s).symm
  refine ⟨V, (hv V).2 hV, ?_⟩
  intro W hW
  exact hf.fixedPoint_unique' ((hv W).1 hW) hV

variable [Fintype A]

private def bellman (M : Model S A) (g V : S → ℝ) (s : S) : ℝ :=
  (Finset.univ : Finset (Option A)).sup' Finset.univ_nonempty (optionStep M g V s)

private theorem optionStep_le_bellman (M : Model S A) (g V : S → ℝ)
    (s : S) (a : Option A) : optionStep M g V s a ≤ bellman M g V s := by
  exact Finset.le_sup' (optionStep M g V s) (Finset.mem_univ a)

private theorem bellman_attained (M : Model S A) (g V : S → ℝ) (s : S) :
    ∃ a : Option A, optionStep M g V s a = bellman M g V s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Option A)).Nonempty) (optionStep M g V s)
  exact ⟨a, ha.symm⟩

private theorem bellman_le_add_distance (M : Model S A) (g V W : S → ℝ) (s : S) :
    bellman M g V s ≤ bellman M g W s + M.γ * dist V W := by
  unfold bellman
  apply Finset.sup'_le
  intro a _
  exact (optionStep_le_add_distance M g V W s a).trans
    (add_le_add_right (optionStep_le_bellman M g W s a) _)

private theorem bellman_contraction (M : Model S A) (g : S → ℝ) :
    ContractingWith (discount M) (bellman M g) := by
  constructor
  · exact M.small
  · apply LipschitzWith.of_dist_le_mul
    intro V W
    change dist (bellman M g V) (bellman M g W) ≤ M.γ * dist V W
    apply (dist_pi_le_iff (mul_nonneg M.disc.le dist_nonneg)).2
    intro s
    rw [Real.dist_eq, abs_le]
    have h := bellman_le_add_distance M g V W s
    have h' := bellman_le_add_distance M g W V s
    rw [dist_comm W V] at h'
    constructor <;> linarith only [h, h']

variable [LinearOrder A]

-- The discounted Bellman operator admits a policy that stops whenever its value
-- is zero and resolves positive-value primitive ties by the least action.
theorem exists_optimal (M : Model S A) (g : S → ℝ) :
    ∃ u : S → Option A, optimal M g u := by
  classical
  let F := bellman M g
  let hf := bellman_contraction M g
  let V := ContractingWith.fixedPoint F hf
  have hfix : F V = V := hf.fixedPoint_isFixedPt
  have hV (s : S) : F V s = V s := congrFun hfix s
  have hge (s : S) (a : Option A) : optionStep M g V s a ≤ V s := by
    rw [← hV s]
    exact optionStep_le_bellman M g V s a
  have hsChoice (s : S) : ∃ o : Option A,
      V s = optionStep M g V s o ∧ (V s = 0 → o = none) ∧
      (∀ a, o = some a → ∀ b, step M g V s b = V s → a ≤ b) := by
    by_cases hzero : V s = 0
    · refine ⟨none, hzero, fun _ => rfl, ?_⟩
      intro a h
      cases h
    · obtain ⟨o, ho⟩ := bellman_attained M g V s
      change optionStep M g V s o = F V s at ho
      rw [hV s] at ho
      cases o with
      | none => exact (hzero ho.symm).elim
      | some a =>
          let maximizers := (Finset.univ : Finset A).filter (fun b => step M g V s b = V s)
          have hmem : a ∈ maximizers := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ho⟩
          have hn : maximizers.Nonempty := ⟨a, hmem⟩
          let b := maximizers.min' hn
          have hb : b ∈ maximizers := maximizers.min'_mem hn
          have hbeq : step M g V s b = V s := (Finset.mem_filter.mp hb).2
          refine ⟨some b, hbeq.symm, fun h => (hzero h).elim, ?_⟩
          intro c hc d hd
          have hbc : b = c := Option.some.inj hc
          rw [← hbc]
          exact maximizers.min'_le d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩)
  let u (s : S) := Classical.choose (hsChoice s)
  have hu (s : S) := Classical.choose_spec (hsChoice s)
  refine ⟨u, V, (fun s => (hu s).1), (fun s => hge s none),
    (fun s a => hge s (some a)), (fun s => (hu s).2.1), ?_⟩
  exact fun s => (hu s).2.2

end

noncomputable section

-- An action-value table exists for every finite discounted model and every
-- family of real state potentials.
theorem exists_table {S I A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    [LinearOrder A]
    (M : Model S A) (f : S → I → ℝ) : ∃ Q : Table S I A, realizes M f Q := by
  classical
  let u (i : Key I) := Classical.choose (exists_optimal M (signed f i))
  have hu (i : Key I) : optimal M (signed f i) (u i) :=
    Classical.choose_spec (exists_optimal M (signed f i))
  have hex (i : Key I) (j : I) : ∃ V, evaluates M (fun s => f s j) (u i) V :=
    (evaluates_exists_unique M (fun s => f s j) (u i)).exists
  let V (i : Key I) (j : I) := Classical.choose (hex i j)
  have hv (i : Key I) (j : I) := Classical.choose_spec (hex i j)
  let Q : Table S I A := fun i s a j => step M (fun t => f t j) (V i j) s a
  refine ⟨Q, u, hu, ?_⟩
  exact fun i j => ⟨V i j, hv i j, fun _ _ => rfl⟩

end

end FrontierRL.Keyboard452

namespace FrontierRL.Keyboard452

open Finset
noncomputable section

-- The finitely many positive improvements admit a common positive refresh rate.
theorem exists_rate {I S : Type} [Fintype I] [Fintype S]
    (f : S → I → ℝ) (g : ℝ) (hg : 0 < g) (hg1 : g < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (x : I → ℤ),
      (∀ j, (x j).natAbs ≤ 2) → ∀ s t u : S,
      combination f x s < combination f x t →
      g * r * (combination f x t - combination f x u) <
        (1-g) * (combination f x t - combination f x s) := by
  classical
  let X := Fintype.piFinset (fun _ : I => Finset.Icc (-2 : ℤ) 2)
  let cases := X.product (Finset.univ : Finset (S × S × S))
  let tolerance (q : (I → ℤ) × S × S × S) : ℝ :=
    if combination f q.1 q.2.1 < combination f q.1 q.2.2.1 then
      (1-g) * (combination f q.1 q.2.2.1 - combination f q.1 q.2.1) /
        (g * (|combination f q.1 q.2.2.1 - combination f q.1 q.2.2.2| + 1))
    else 1/2
  have htolerance (q : (I → ℤ) × S × S × S) : 0 < tolerance q := by
    unfold tolerance
    split_ifs with h
    · apply div_pos
      · exact mul_pos (sub_pos.mpr hg1) (sub_pos.mpr h)
      · exact mul_pos hg (by positivity)
    · norm_num
  let tolerances := insert (1/2 : ℝ) (cases.image tolerance)
  have hne : tolerances.Nonempty := insert_nonempty _ _
  let r := tolerances.min' hne
  have hrmem : r ∈ tolerances := tolerances.min'_mem hne
  have hr : 0 < r := by
    change r ∈ insert (1/2 : ℝ) (cases.image tolerance) at hrmem
    rcases mem_insert.mp hrmem with h | h
    · rw [h]
      norm_num
    · obtain ⟨q, _, heq⟩ := mem_image.mp h
      rw [← heq]
      exact htolerance q
  have hrhalf : r ≤ 1/2 := tolerances.min'_le _ (mem_insert_self _ _)
  refine ⟨r, hr, by linarith, ?_⟩
  intro x hx s t u hst
  have hxmem : x ∈ X := by
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [Finset.mem_Icc]
    have hj := hx j
    omega
  have hcase : (x,s,t,u) ∈ cases := mem_product.mpr ⟨hxmem, mem_univ _⟩
  have hrtol : r ≤ tolerance (x,s,t,u) := tolerances.min'_le _
    (mem_insert_of_mem (mem_image_of_mem tolerance hcase))
  dsimp [tolerance] at hrtol
  rw [if_pos hst] at hrtol
  have hden : 0 < g * (|combination f x t - combination f x u| + 1) :=
    mul_pos hg (by positivity)
  have hmul := (le_div_iff₀ hden).mp hrtol
  have hdiff : combination f x t - combination f x u <
      |combination f x t - combination f x u| + 1 := by
    linarith only [le_abs_self (combination f x t - combination f x u)]
  calc
    _ < g * r * (|combination f x t - combination f x u| + 1) :=
      mul_lt_mul_of_pos_left hdiff (mul_pos hg hr)
    _ = r * (g * (|combination f x t - combination f x u| + 1)) := by ring
    _ ≤ _ := hmul

end

end FrontierRL.Keyboard452
namespace FrontierRL.Keyboard452

open Finset

noncomputable section

variable {S I A : Type}

theorem can_collapse [DecidableEq I] (B : Library I) (x : I → ℤ) :
    available B x ↔ ∃ w : Key I → ℤ, ternary B w ∧ collapse w = x := by
  constructor
  · intro hx
    let p : I → ℤ := fun j =>
      if (j, true) ∈ B then
        if x j < 0 then -1 else if 0 < x j then 1 else 0
      else 0
    let w : Key I → ℤ := fun i =>
      if i.2 then p i.1 else p i.1 - x i.1
    refine ⟨w, ?_, ?_⟩
    · rintro ⟨j, b⟩
      have hj := hx j
      unfold copies at hj
      cases b
      · by_cases ht : (j, true) ∈ B <;> by_cases hf : (j, false) ∈ B
        all_goals
          simp only [ht, hf, if_true, if_false, Nat.zero_add, Nat.add_zero] at hj
          simp [w, p, ht, hf, abs_le]
          omega
      · by_cases ht : (j, true) ∈ B
        · simp [w, p, ht, abs_le]
          split_ifs <;> omega
        · simp [w, p, ht]
    · funext j
      simp [collapse, w]
  · rintro ⟨w, hw, hcollapse⟩ j
    have htrue := hw (j, true)
    have hfalse := hw (j, false)
    rw [abs_le] at htrue hfalse
    rw [← hcollapse]
    unfold collapse copies
    by_cases ht : (j, true) ∈ B <;> by_cases hf : (j, false) ∈ B
    all_goals
      simp [ht, hf] at htrue hfalse ⊢
      omega

theorem covers_iff [Fintype I] [DecidableEq I] (Q : Table S I A)
    (B : Library I) (hQ : proper Q) :
    covers Q B ↔ B.Nonempty ∧ ∀ s, ∃ x : I → ℤ,
      x ≠ 0 ∧ available B x ∧ terminal Q B x s := by
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun s => ?_⟩
    obtain ⟨w, hw, hs, t, ht⟩ := h s
    refine ⟨collapse w, ?_, (can_collapse B _).2 ⟨w, hw, rfl⟩, hs⟩
    intro hz
    apply ht
    rw [hz]
    intro i hi a
    simp [score]
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun s => ?_⟩
    obtain ⟨x, hx, hav, hs⟩ := h s
    obtain ⟨w, hw, hcollapse⟩ := (can_collapse B x).1 hav
    obtain ⟨i, hi⟩ := hB
    obtain ⟨t, a, ha⟩ := hQ x hx i
    refine ⟨w, hw, ?_, t, ?_⟩
    · simpa only [hcollapse] using hs
    · rw [hcollapse]
      intro ht
      exact (not_lt_of_ge (ht i hi a)) ha

def permitted [Fintype I] [DecidableEq I] (Q : Table S I A)
    (x : S → I → ℤ) : Library I := by
  classical
  exact univ.filter fun i => ∀ s a, score Q (x s) i s a ≤ 0

private theorem mem_permitted [Fintype I] [DecidableEq I]
    (Q : Table S I A) (x : S → I → ℤ) (i : Key I) :
    i ∈ permitted Q x ↔ ∀ s a, score Q (x s) i s a ≤ 0 := by
  classical
  simp [permitted]

private theorem copies_mono [DecidableEq I] {B L : Library I}
    (h : B ⊆ L) (j : I) : copies B j ≤ copies L j := by
  unfold copies
  have h₁ : (if (j, true) ∈ B then 1 else 0) ≤
      (if (j, true) ∈ L then 1 else 0) := by
    by_cases hB : (j, true) ∈ B
    · simp [hB, h hB]
    · simp [hB]
  have h₂ : (if (j, false) ∈ B then 1 else 0) ≤
      (if (j, false) ∈ L then 1 else 0) := by
    by_cases hB : (j, false) ∈ B
    · simp [hB, h hB]
    · simp [hB]
  exact add_le_add h₁ h₂

private theorem card_copies [Fintype I] [DecidableEq I] (B : Library I) :
    B.card = ∑ j, copies B j := by
  classical
  have hfilter : univ.filter (fun i : Key I => i ∈ B) = B := by
    ext i
    simp
  have hcard : ∑ i : Key I, (if i ∈ B then 1 else 0 : ℕ) = B.card := by
    rw [← card_filter, hfilter]
  rw [← hcard, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j hj
  rw [Fintype.sum_bool]
  simp only [copies, add_comm]

private def trim [DecidableEq I] (L : Library I) (m : I → ℕ) : Library I :=
  L.filter fun i =>
    if i.2 then 0 < m i.1 else (if (i.1, true) ∈ L then 1 else 0) < m i.1

private theorem trim_subset [DecidableEq I] (L : Library I) (m : I → ℕ) :
    trim L m ⊆ L := filter_subset _ _

private theorem copies_trim [DecidableEq I] (L : Library I) (m : I → ℕ)
    (hm : ∀ j, m j ≤ copies L j) (j : I) :
    copies (trim L m) j = m j := by
  have h := hm j
  unfold copies at h ⊢
  unfold trim
  simp only [mem_filter]
  by_cases ht : (j, true) ∈ L <;> by_cases hf : (j, false) ∈ L
  all_goals
    simp [ht, hf] at h ⊢
    first | omega | split_ifs <;> omega

theorem cover_card_iff [Fintype I] [DecidableEq I] [Nonempty S]
    (Q : Table S I A) (hQ : proper Q) (k : ℕ) :
    (∃ B : Library I, covers Q B ∧ B.card ≤ k) ↔
      ∃ (x : S → I → ℤ) (m : I → ℕ),
        (∀ s, x s ≠ 0) ∧
        (∀ s j, (x s j).natAbs ≤ m j) ∧
        (∀ j, m j ≤ copies (permitted Q x) j) ∧
        ∑ j, m j ≤ k := by
  classical
  constructor
  · rintro ⟨B, hB, hcard⟩
    obtain ⟨_, hs⟩ := (covers_iff Q B hQ).1 hB
    choose x hx hav ht using hs
    have hsub : B ⊆ permitted Q x := by
      intro i hi
      apply (mem_permitted Q x i).2
      exact fun s a => ht s i hi a
    refine ⟨x, copies B, hx, hav, copies_mono hsub, ?_⟩
    rwa [← card_copies]
  · rintro ⟨x, m, hx, hm, hsign, hcard⟩
    let L := permitted Q x
    let B := trim L m
    have hcopies (j : I) : copies B j = m j := copies_trim L m hsign j
    have hav (s : S) : available B (x s) := by
      intro j
      rw [hcopies]
      exact hm s j
    have hB : B.Nonempty := by
      by_contra h
      have hempty : B = ∅ := not_nonempty_iff_eq_empty.mp h
      let s : S := Classical.choice inferInstance
      apply hx s
      funext j
      have hz := hav s j
      rw [hempty] at hz
      simpa [copies] using hz
    refine ⟨B, (covers_iff Q B hQ).2 ?_, ?_⟩
    · refine ⟨hB, fun s => ⟨x s, hx s, hav s, ?_⟩⟩
      intro i hi a
      have hi' := trim_subset L m hi
      exact (mem_permitted Q x i).1 hi' s a
    · rw [card_copies]
      simpa only [hcopies] using hcard

end

end FrontierRL.Keyboard452
namespace FrontierRL.Keyboard452
noncomputable section
open Finset

variable {S I : Type} [Fintype S] [LinearOrder S] [Fintype I] [DecidableEq I]

structure standard (p : S → ℝ) (f : S → I → ℝ) (active : S → Prop)
    [DecidablePred active] (r g : ℝ) (M : Model S S) (Q : Table S I S) : Prop where
  basis : orthogonal p f
  rate_pos : 0 < r
  rate_small : r < 1
  mk_model : built M p r active g
  law : regular M p r
  table : realizes M f Q
  useful : proper Q
  safe : protectedRate f r g

theorem standard_exists [Nonempty S] (p : S → ℝ) (f : S → I → ℝ)
    (ho : orthogonal p f) (active : S → Prop) [DecidablePred active]
    (g : ℝ) (hg : 0 < g) (hg1 : g < 1) :
    ∃ r M Q, standard p f active r g M Q := by
  obtain ⟨r, hr, hr1, safe⟩ := exists_rate f g hg hg1
  obtain ⟨M, hm, hreg⟩ := build_model p ho.2.1 ho.2.2.1 r g hr hr1 hg hg1 active
  obtain ⟨Q, hq⟩ := exists_table M f
  have hp := proper_table M p r hreg f (combination_unequal p f ho) Q hq
  exact ⟨r, M, Q, ho, hr, hr1, hm, hreg, hq, hp, safe⟩

theorem standard.improve {p : S → ℝ} {f : S → I → ℝ} {active : S → Prop}
    [DecidablePred active] {r g : ℝ} {M : Model S S} {Q : Table S I S}
    (hw : standard p f active r g M Q)
    (x : I → ℤ) (B : Library I) (hx : available B x)
    (s t : S) (hs : active s) (ht : ¬active t)
    (hst : combination f x s < combination f x t) (i : Key I) :
    0 < score Q x i s t :=
  positive_passive_jump hw.mk_model hw.basis.2.1 hw.basis.2.2.1 hw.rate_pos
    hw.rate_small hw.table hw.safe x (bounded_by_two B x hx) s t hs ht hst i

omit [DecidableEq I] [Fintype S] [LinearOrder S] in
theorem signed_limit {A : Type} (Q : Table S I A)
    (h : ∃ B, covers Q B) :
    ∃ B, covers Q B ∧ B.card ≤ 2 * Fintype.card I := by
  obtain ⟨B, hb⟩ := h
  refine ⟨B, hb, ?_⟩
  simpa [Key, Fintype.card_prod, mul_comm] using B.card_le_univ

end
end FrontierRL.Keyboard452
namespace FrontierRL.Keyboard452

open Finset
noncomputable section

theorem proper_irreducible {S I A : Type} [Fintype S] [Fintype I] [LinearOrder A]
    (M : Model S A)
    (hcut : ∀ C : Set S, C.Nonempty → (∃ s : S, s ∉ C) →
      ∃ s ∈ C, ∃ a t, t ∉ C ∧ 0 < M.P s a t)
    (f : S → I → ℝ)
    (hF : ∀ x : I → ℤ, x ≠ 0 → ∃ s t, combination f x s ≠ combination f x t)
    (Q : Table S I A) (hQ : realizes M f Q) : proper Q := by
  classical
  intro x hx i
  obtain ⟨b, c, hbc⟩ := hF x hx
  letI : Nonempty S := ⟨b⟩
  let g := combination f x
  obtain ⟨u, V, _, hV, hscore⟩ := score_eval M f Q hQ x i
  obtain ⟨m, _, hm⟩ := exists_min_image (univ : Finset S) g univ_nonempty
  let C : Set S := {t | g t = g m}
  have hnonempty : C.Nonempty := ⟨m, rfl⟩
  have hcomplement : ∃ t, t ∉ C := by
    by_cases hb : b ∈ C
    · refine ⟨c, fun hc => ?_⟩
      apply hbc
      exact (show g b = g m from hb).trans (show g c = g m from hc).symm
    · exact ⟨b, hb⟩
  obtain ⟨s, hs, a, t, ht, ha⟩ := hcut C hnonempty hcomplement
  have hsm : g s = g m := hs
  have hmin : ∀ z, g s ≤ g z := by
    intro z
    rw [hsm]
    exact hm z (mem_univ z)
  have hstrict : g s < g t := by
    apply lt_of_le_of_ne (hmin t)
    intro heq
    exact ht (show g t = g m from heq.symm.trans hsm)
  have hbound := (evaluates_ge M g u V hV s hmin).1
  have hsum : (∑ z, M.P s a z * g s) <
      ∑ z, M.P s a z * ((1 - M.γ) * g z + M.γ * (g z + V z)) := by
    apply sum_lt_sum
    · intro z _
      apply mul_le_mul_of_nonneg_left _ (M.pos s a z)
      have h := add_le_add
        (mul_le_mul_of_nonneg_left (hmin z) (sub_nonneg.mpr M.small.le))
        (mul_le_mul_of_nonneg_left (hbound z) M.disc.le)
      linarith
    · refine ⟨t, mem_univ t, ?_⟩
      apply mul_lt_mul_of_pos_left _ ha
      have h := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hstrict (sub_pos.mpr M.small))
        (mul_le_mul_of_nonneg_left (hbound t) M.disc.le)
      linarith
  rw [← sum_mul, M.prob, one_mul, ← shifted_step] at hsum
  refine ⟨s, a, ?_⟩
  rw [hscore]
  change 0 < step M g V s a
  linarith

end

end FrontierRL.Keyboard452

namespace FrontierRL.Keyboard452.Blocks

open Finset

noncomputable section

abbrev I := Σ k : Fin 9, Fin (4 ^ k.val)
abbrev S := Option I

def a (i : I) : ℝ := (2 : ℝ) ^ i.1.val

def p (s : S) : ℝ := match s with
  | none => 16 / 25
  | some i => 1 / (25 * (a i) ^ 2)

private def spike (i j : I) : ℝ := if i = j then 5 * a i else 0

def f (s : S) (j : I) : ℝ := match s with
  | none => -1 / (4 * a j)
  | some i => 1 / a j - spike i j

theorem card_I : Fintype.card I = 87381 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range]
  norm_num [Finset.sum_range_succ]

theorem a_pos (i : I) : 0 < a i := by unfold a; positivity

private theorem a_ne (i : I) : a i ≠ 0 := (a_pos i).ne'

private theorem four_pow (k : ℕ) : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
  rw [pow_two, ← mul_pow]
  norm_num

theorem sum_inv_sq : (∑ i : I, 1 / (a i)^2) = 9 := by
  rw [Fintype.sum_sigma]
  have hj (k : Fin 9) : (∑ i : Fin (4^k.val), 1 / (a ⟨k,i⟩)^2) = 1 := by
    simp only [a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [four_pow]
    field_simp
  simp_rw [hj]
  simp

private theorem mass_sum : (∑ i : I, p (some i)) = 9 / 25 := by
  calc
    (∑ i : I, p (some i)) = ∑ i : I, (1/25 : ℝ) * (1/(a i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold p
      ring
    _ = (1/25 : ℝ) * (∑ i : I, 1/(a i)^2) := by rw [Finset.mul_sum]
    _ = 9 / 25 := by rw [sum_inv_sq]; norm_num

private theorem spike_sum (j : I) : (∑ i : I, p (some i) * spike i j) = 1 / (5 * a j) := by
  rw [Fintype.sum_eq_single j]
  · simp [spike,p]
    field_simp [a_ne j]
    ring
  · intro i hi
    simp [spike,hi]

private theorem spike_prod_sum (j k : I) :
    (∑ i : I, p (some i) * spike i j * spike i k) = if j = k then 1 else 0 := by
  classical
  by_cases hjk : j = k
  · subst k
    rw [if_pos rfl, Fintype.sum_eq_single j]
    · simp [spike,p]
      field_simp [a_ne j]
      ring
    · intro i hi
      simp [spike,hi]
  · rw [if_neg hjk]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j
    · subst i
      simp [spike,hjk]
    · simp [spike,hi]

private theorem centered (j : I) : (∑ s : S, p s * f s j) = 0 := by
  rw [Fintype.sum_option]
  have h (i : I) : p (some i) * f (some i) j =
      p (some i) * (1 / a j) - p (some i) * spike i j := by simp only [f,mul_sub]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass_sum, spike_sum]
  simp only [p,f]
  field_simp [a_ne j]
  ring

private theorem covariance (j k : I) :
    (∑ s : S, p s * f s j * f s k) = if j = k then 1 else 0 := by
  classical
  rw [Fintype.sum_option]
  have h (i : I) : p (some i) * f (some i) j * f (some i) k =
      p (some i) * (1 / a j) * (1 / a k) -
      p (some i) * spike i j * (1 / a k) -
      p (some i) * spike i k * (1 / a j) +
      p (some i) * spike i j * spike i k := by
    simp only [f]
    ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [mass_sum,spike_sum,spike_sum,spike_prod_sum]
  simp only [p,f]
  field_simp [a_ne j,a_ne k]
  ring

theorem basis_orthogonal : orthogonal p f := by
  refine ⟨by simp, ?_, ?_, centered, covariance⟩
  · intro s
    cases s with
    | none => norm_num [p]
    | some i => unfold p; have := a_pos i; positivity
  · rw [Fintype.sum_option, mass_sum]
    norm_num [p]

end

end FrontierRL.Keyboard452.Blocks
namespace FrontierRL.Keyboard452.Blocks

open Finset

noncomputable section

private theorem geometric (n : ℕ) : (∑ h ∈ range n, (2 : ℝ)^h) = (2 : ℝ)^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

private theorem sum_cut (k : ℕ) (hk : k < 9) :
    (∑ i : I, if i.1.val ≤ k then 1 / a i else 0) = (2 : ℝ)^(k+1) - 1 := by
  rw [Fintype.sum_sigma]
  have h (l : Fin 9) : (∑ i : Fin (4^l.val), if l.val ≤ k then 1 / a ⟨l,i⟩ else 0) =
      if l.val ≤ k then (2 : ℝ)^l.val else 0 := by
    simp only [a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    split_ifs with hl
    · rw [four_pow]
      field_simp
    · simp
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => if l ≤ k then (2 : ℝ)^l else 0) 9,
    ← Finset.sum_filter]
  have heq : (range 9).filter (fun l => l ≤ k) = range (k+1) := by
    ext l
    simp only [mem_filter,mem_range]
    omega
  rw [heq]
  exact geometric _

private def weighted (x : I → ℤ) : ℝ := ∑ j : I, (x j : ℝ) / a j

private theorem combination_none (x : I → ℤ) :
    combination f x none = -weighted x / 4 := by
  unfold combination weighted
  calc
    (∑ j : I, (x j : ℝ) * f none j) = ∑ j : I, (-1/4 : ℝ) * ((x j : ℝ) / a j) := by
      apply sum_congr rfl
      intro j _
      simp only [f]
      ring
    _ = -(∑ j : I, (x j : ℝ) / a j) / 4 := by rw [← Finset.mul_sum]; ring

private theorem combination_some (x : I → ℤ) (i : I) :
    combination f x (some i) = weighted x - 5 * a i * (x i : ℝ) := by
  unfold combination weighted
  simp only [f,mul_sub,Finset.sum_sub_distrib]
  have hs : (∑ j : I, (x j : ℝ) * spike i j) = 5 * a i * (x i : ℝ) := by
    rw [Fintype.sum_eq_single i]
    · simp [spike]
      ring
    · intro j hj
      simp [spike,hj.symm]
  rw [hs]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

private theorem weighted_nonpos (x : I → ℤ)
    (h : ∀ i : I, weighted x ≤ 4 * a i * (x i : ℝ)) : weighted x ≤ 0 := by
  have hsum : (∑ i : I, weighted x * (1/(a i)^2)) ≤
      ∑ i : I, (4 * a i * (x i : ℝ)) * (1/(a i)^2) := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (h i) (by positivity)
  have hs (i : I) : (4 * a i * (x i : ℝ)) * (1/(a i)^2) =
      4 * ((x i : ℝ) / a i) := by
    have ha := (a_pos i).ne'
    field_simp [ha]
  simp_rw [hs] at hsum
  rw [← Finset.mul_sum, sum_inv_sq, ← Finset.mul_sum] at hsum
  change weighted x * 9 ≤ 4 * weighted x at hsum
  linarith

private theorem has_negative (x : I → ℤ) (hx : x ≠ 0) (h : weighted x ≤ 0) :
    ∃ i : I, x i < 0 := by
  by_contra! hnn
  obtain ⟨i,hi⟩ : ∃ i : I, x i ≠ 0 := by
    by_contra! hzero
    exact hx (funext hzero)
  have hip : (0:ℤ) < x i := lt_of_le_of_ne (hnn i) hi.symm
  have hp : 0 < (x i : ℝ) / a i := div_pos (by exact_mod_cast hip) (a_pos i)
  have hsingle : (x i : ℝ) / a i ≤ weighted x := by
    unfold weighted
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    exact div_nonneg (by exact_mod_cast hnn j) (a_pos j).le
  linarith

private theorem coeff_lower (x : I → ℤ) (hx : ∀ j, (x j).natAbs ≤ 2) (j : I) : -2 ≤ x j := by
  have h := hx j
  obtain he | he := Int.natAbs_eq (x j) <;> omega

-- No nonzero admissible signed combination attains its global maximum at `none`.
theorem obstruction (x : I → ℤ) (hx : x ≠ 0) (hb : ∀ j, (x j).natAbs ≤ 2) :
    ∃ i : I, combination f x none < combination f x (some i) := by
  classical
  by_contra! hmax
  have hinequality (i : I) : weighted x ≤ 4 * a i * (x i : ℝ) := by
    have h := hmax i
    rw [combination_none,combination_some] at h
    linarith
  have hneg := has_negative x hx (weighted_nonpos x hinequality)
  let s : Finset I := univ.filter (fun j => x j < 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hiMax⟩ := Finset.exists_max_image s (fun j => j.1.val) hs
  have hiNeg : x i < 0 := (Finset.mem_filter.mp hi).2
  have hiSmall : (x i : ℝ) ≤ -1 := by exact_mod_cast (show x i ≤ -1 by omega)
  have hiBound : weighted x ≤ -(4 * a i) := by
    have hmul := mul_le_mul_of_nonneg_left hiSmall (show 0 ≤ 4 * a i by have := a_pos i; positivity)
    linarith [hinequality i]
  have hlo : -weighted x ≤ 4 * a i - 2 := by
    calc
      -weighted x = ∑ j : I, -(x j : ℝ) / a j := by
        unfold weighted
        rw [← Finset.sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ j : I, if j.1.val ≤ i.1.val then 2 / a j else 0 := by
        apply sum_le_sum
        intro j _
        by_cases hj : j.1.val ≤ i.1.val
        · rw [if_pos hj]
          have h : -(x j : ℝ) ≤ 2 := by exact_mod_cast (show -x j ≤ 2 by linarith [coeff_lower x hb j])
          exact div_le_div_of_nonneg_right h (a_pos j).le
        · rw [if_neg hj]
          have hxj : 0 ≤ x j := by
            by_contra! h
            exact hj (hiMax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
          have h : -(x j : ℝ) ≤ 0 := by exact_mod_cast (show -x j ≤ 0 by omega)
          exact div_nonpos_of_nonpos_of_nonneg h (a_pos j).le
      _ = 2 * (∑ j : I, if j.1.val ≤ i.1.val then 1 / a j else 0) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = 2 * ((2 : ℝ)^(i.1.val+1)-1) := by rw [sum_cut _ i.1.isLt]
      _ = 4 * a i - 2 := by rw [pow_succ]; unfold a; ring
  linarith

end

end FrontierRL.Keyboard452.Blocks
namespace FrontierRL.Keyboard452.Blocks

open Finset
noncomputable section

def order : LinearOrder S :=
  LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective

def single (s : S) : Prop := s = none
instance : DecidablePred single := fun s => inferInstanceAs (Decidable (s = none))

theorem no_coverage (g : ℝ) (hg : 0 < g) (hg1 : g < 1) :
    letI : LinearOrder S := order
    Fintype.card S = 87382 ∧
    ∃ r M Q, standard p f single r g M Q ∧ ∀ B, ¬ covers Q B := by
  letI : LinearOrder S := order
  have card : Fintype.card S = 87382 := by rw [Fintype.card_option, card_I]
  obtain ⟨r, M, Q, h⟩ := standard_exists p f basis_orthogonal single g hg hg1
  refine ⟨card, r, M, Q, h, ?_⟩
  intro B hB
  obtain ⟨⟨i, hi⟩, htest⟩ := (covers_iff Q B h.useful).mp hB
  obtain ⟨x, hx, hav, hterm⟩ := htest none
  obtain ⟨j, hj⟩ := obstruction x hx (bounded_by_two B x hav)
  have hpos := h.improve x B hav none (some j) rfl (by simp [single]) hj i
  exact (not_le_of_gt hpos) (hterm i hi (some j))

end
end FrontierRL.Keyboard452.Blocks
namespace FrontierRL.Keyboard452.Spikes

open Finset

noncomputable section
variable {I : Type} [Fintype I]

def q (I : Type) [Fintype I] (t : ℝ) : ℝ := (1 - t ^ 2) / Fintype.card I
def c (I : Type) [Fintype I] (t : ℝ) : ℝ := (1 - t) / (t * Fintype.card I)
def a (I : Type) [Fintype I] (t : ℝ) : ℝ := (1 - t) / Fintype.card I

def mass (t : ℝ) : Option I → ℝ
  | none => t ^ 2
  | some _ => q I t

variable [DecidableEq I]

def raw (t : ℝ) : Option I → I → ℝ
  | none, _ => -c I t
  | some i, j => if i = j then 1 else 0

def feature (t : ℝ) (s : Option I) (j : I) : ℝ :=
  (raw t s j - a I t) / Real.sqrt (q I t)

def peak (i : Key I) : Option I :=
  if i.2 then some i.1 else none

def h (t : ℝ) (x : I → ℤ) : Option I → ℝ
  | none => -c I t * ∑ j, (x j : ℝ)
  | some i => x i

end

end FrontierRL.Keyboard452.Spikes
namespace FrontierRL.Keyboard452.Spikes

open Finset

noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]

private theorem card_real_pos : 0 < (Fintype.card I : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := I)

private theorem q_pos (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : 0 < q I t := by
  unfold q
  apply div_pos _ (card_real_pos (I := I))
  nlinarith

private theorem c_pos (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : 0 < c I t := by
  unfold c
  exact div_pos (sub_pos.mpr ht1) (mul_pos ht (card_real_pos (I := I)))

private theorem q_mul_card (t : ℝ) : q I t * Fintype.card I = 1 - t ^ 2 := by
  unfold q
  field_simp [ne_of_gt (card_real_pos (I := I))]

private theorem raw_mean_scalar (t : ℝ) :
    q I t - t ^ 2 * c I t = a I t := by
  by_cases ht : t = 0
  · subst t
    simp [q, c, a]
  · unfold q c a
    field_simp [ne_of_gt (card_real_pos (I := I)), ht]
    ring

private theorem raw_prod_scalar (t : ℝ) (ht : 0 < t) :
    t ^ 2 * (c I t)^2 = (a I t)^2 := by
  unfold c a
  field_simp [ne_of_gt (card_real_pos (I := I)), ne_of_gt ht]

private theorem c_mul_card (t : ℝ) (ht : 0 < t) :
    c I t * Fintype.card I = (1 - t) / t := by
  unfold c
  field_simp [ne_of_gt (card_real_pos (I := I)), ne_of_gt ht]

private theorem mass_sum (t : ℝ) : ∑ s : Option I, mass t s = 1 := by
  rw [Fintype.sum_option]
  simp only [mass, sum_const, card_univ, nsmul_eq_mul]
  nlinarith [q_mul_card (I := I) t]

variable [DecidableEq I]

private theorem raw_mean (t : ℝ) (j : I) :
    ∑ s : Option I, mass t s * raw t s j = a I t := by
  rw [Fintype.sum_option]
  simp only [mass, raw, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  nlinarith [raw_mean_scalar (I := I) t]

omit [Nonempty I] in
private theorem raw_prod (t : ℝ) (j k : I) :
    ∑ s : Option I, mass t s * raw t s j * raw t s k =
      t ^ 2 * (c I t)^2 + (if j = k then q I t else 0) := by
  rw [Fintype.sum_option]
  by_cases hjk : j = k
  · subst k
    simp only [mass, raw, if_true, mul_neg, neg_mul, neg_neg]
    have hs : (∑ i : I, q I t * (if i = j then 1 else 0) *
        (if i = j then 1 else 0)) = ∑ i : I, if i = j then q I t else 0 := by
      apply sum_congr rfl
      intro i hi
      split <;> simp_all
    rw [hs]
    simp [pow_two, mul_assoc]
  · simp only [mass, raw, hjk, if_false]
    have hs : (∑ i : I, q I t * (if i = j then 1 else 0) *
        (if i = k then 1 else 0)) = 0 := by
      apply sum_eq_zero
      intro i hi
      by_cases hij : i = j
      · subst i
        simp [hjk]
      · simp [hij]
    rw [hs]
    ring

private theorem sum_div_aux {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem spike_basis (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    orthogonal (I := I) (mass t) (feature t) := by
  have hq := q_pos (I := I) t ht ht1
  have hs := Real.sq_sqrt (le_of_lt hq)
  refine ⟨by simp, ?_, mass_sum t, ?_, ?_⟩
  · intro s
    cases s with
    | none => simp only [mass]; positivity
    | some i => exact hq
  · intro j
    simp only [feature, ← mul_div_assoc, ← sum_div_aux, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [raw_mean t, mass_sum]
    ring
  · intro j k
    calc
      (∑ s : Option I, mass t s * feature t s j * feature t s k) =
          (∑ s : Option I, mass t s * (raw t s j - a I t) * (raw t s k - a I t)) /
            (Real.sqrt (q I t))^2 := by
        rw [sum_div_aux]
        apply sum_congr rfl
        intro s hs
        unfold feature
        ring
      _ = (if j = k then 1 else 0) := by
        rw [hs]
        have hp : (∑ s : Option I, mass t s * (raw t s j - a I t) * (raw t s k - a I t)) =
            (∑ s : Option I, mass t s * raw t s j * raw t s k) -
              (∑ s : Option I, mass t s * raw t s j) * a I t -
              (∑ s : Option I, mass t s * raw t s k) * a I t +
              (∑ s : Option I, mass t s) * (a I t)^2 := by
          simp only [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
          apply sum_congr rfl
          intro s hs
          ring
        rw [hp, raw_prod, raw_mean t, raw_mean t, mass_sum, raw_prod_scalar (I := I) t ht]
        split <;> field_simp [ne_of_gt hq] <;> ring

omit [Nonempty I] in
private theorem raw_combination (t : ℝ) (x : I → ℤ) (s : Option I) :
    (∑ j, (x j : ℝ) * raw t s j) = h t x s := by
  cases s with
  | none =>
      simp only [raw, h, ← sum_mul]
      ring
  | some i =>
      simp only [raw, h, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]

omit [Nonempty I] in
theorem spike_difference (t : ℝ) (x : I → ℤ) (s u : Option I) :
    combination (feature t) x s - combination (feature t) x u =
      (h t x s - h t x u) / Real.sqrt (q I t) := by
  unfold combination feature
  simp only [← mul_div_assoc, ← sum_div_aux, ← sub_div]
  congr 1
  simp only [mul_sub, sum_sub_distrib]
  rw [raw_combination, raw_combination]
  ring

theorem spike_peak (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (i : Key I) (s : Option I) (hs : s ≠ peak i) :
    signed (feature t) i s < signed (feature t) i (peak i) := by
  have hq := Real.sqrt_pos.2 (q_pos (I := I) t ht ht1)
  have hc := c_pos (I := I) t ht ht1
  rcases i with ⟨j, sign⟩
  cases sign
  · simp only [peak, signed, Bool.false_eq_true, if_false] at hs ⊢
    apply neg_lt_neg
    unfold feature
    apply (div_lt_div_iff_of_pos_right hq).2
    cases s with
    | none => contradiction
    | some k =>
        simp only [raw]
        split <;> linarith
  · simp only [peak, signed, if_true] at hs ⊢
    unfold feature
    apply (div_lt_div_iff_of_pos_right hq).2
    cases s with
    | none => simp [raw]; linarith
    | some k =>
        have hkj : k ≠ j := by simpa using hs
        simp [raw, hkj]

theorem spike_witness (t g : ℝ) (hg : 0 < g) (hgt : g < t) (ht1 : t < 1)
    (x : I → ℤ) (hx : x ≠ 0) (j : I) (hj : x j = 0) :
    combination (feature t) x (some j) < combination (feature t) x none ∨
    ∃ i, x i ≠ 0 ∧
      combination (feature t) x (some j) < combination (feature t) x (some i) ∧
      0 < (1-g) * (combination (feature t) x (some i) - combination (feature t) x (some j)) +
        g * (combination (feature t) x none - combination (feature t) x (some j)) := by
  have ht : 0 < t := hg.trans hgt
  have hq := Real.sqrt_pos.2 (q_pos (I := I) t ht ht1)
  have hc := c_pos (I := I) t ht ht1
  classical
  by_cases hsum : (∑ k, (x k : ℝ)) < 0
  · left
    apply sub_pos.mp
    rw [spike_difference]
    apply div_pos _ hq
    simp only [h, hj, Int.cast_zero, sub_zero]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc) hsum
  · right
    have hn : 0 ≤ ∑ k, (x k : ℝ) := le_of_not_gt hsum
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image univ x univ_nonempty
    have hp : 0 < x i := by
      by_contra! hnonpos
      have hall : ∀ k, (x k : ℝ) ≤ 0 := fun k => by exact_mod_cast (hmax k (mem_univ k)).trans hnonpos
      have hex : ∃ k, x k ≠ 0 := by
        by_contra! he
        exact hx (funext he)
      obtain ⟨k, hk⟩ := hex
      have hk' : (x k : ℝ) < 0 := lt_of_le_of_ne (hall k) (by exact_mod_cast hk)
      have hlt : (∑ k, (x k : ℝ)) < ∑ _ : I, (0 : ℝ) :=
        sum_lt_sum (fun a ha => hall a) ⟨k, mem_univ k, hk'⟩
      simpa using (not_lt_of_ge hn (by simpa using hlt))
    refine ⟨i, ne_of_gt hp, ?_, ?_⟩
    · apply sub_pos.mp
      rw [spike_difference]
      apply div_pos _ hq
      simpa [h, hj] using hp
    · rw [spike_difference, spike_difference]
      simp only [h, hj, Int.cast_zero, sub_zero]
      have hbound : (∑ k, (x k : ℝ)) ≤ (Fintype.card I : ℝ) * x i := by
        calc
          _ ≤ ∑ _ : I, (x i : ℝ) := sum_le_sum (fun k hk => by exact_mod_cast hmax k hk)
          _ = _ := by simp [nsmul_eq_mul]
      have hbound' : c I t * (∑ k, (x k : ℝ)) ≤ (1 - t) / t * (x i : ℝ) := by
        calc
          _ ≤ c I t * ((Fintype.card I : ℝ) * (x i : ℝ)) := mul_le_mul_of_nonneg_left hbound hc.le
          _ = _ := by rw [← mul_assoc, c_mul_card t ht]
      have hxi : 0 < (x i : ℝ) := by exact_mod_cast hp
      have hpos : 0 < (1-g) * (x i : ℝ) - g * ((1 - t) / t * (x i : ℝ)) := by
        have hfactor : 0 < 1 - g - g * ((1 - t) / t) := by
          have heq : 1 - g - g * ((1-t)/t) = (t-g)/t := by
            field_simp [ne_of_gt ht]
            ring
          rw [heq]
          exact div_pos (sub_pos.mpr hgt) ht
        convert mul_pos hfactor hxi using 1; ring
      have hpos' : 0 < (1-g) * (x i : ℝ) + g * (-c I t * ∑ k, (x k : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hbound' hg.le]
      convert div_pos hpos' hq using 1; ring

theorem spike_hub (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (s : Option I) :
    combination (feature t) (fun _ => -1) s ≤ combination (feature (I := I) t) (fun _ => -1) none := by
  have hq := (Real.sqrt_pos.2 (q_pos (I := I) t ht ht1)).le
  have hc := (c_pos (I := I) t ht ht1).le
  cases s with
  | none => rfl
  | some i =>
      apply sub_nonneg.mp
      rw [spike_difference]
      apply div_nonneg _ hq
      simp only [h, Int.cast_neg, Int.cast_one, sum_const, card_univ, nsmul_eq_mul]
      have hcard := (card_real_pos (I := I)).le
      nlinarith [mul_nonneg hc hcard]

end
end FrontierRL.Keyboard452.Spikes
namespace FrontierRL.Keyboard452.Spikes

open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def exposed : Option I → Prop
  | none => False
  | some _ => True

instance : DecidablePred (@exposed I) := by
  intro s
  cases s <;> simp only [exposed] <;> infer_instance

def positiveKeys (I : Type) [Fintype I] [DecidableEq I] : Library I :=
  univ.image (fun j => (j, true))

omit [Nonempty I] in
theorem positive_size : (positiveKeys I).card = Fintype.card I := by
  rw [positiveKeys, card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).1), card_univ]

omit [Nonempty I] in
theorem positive_copies (j : I) : copies (positiveKeys I) j = 1 := by
  simp [copies, positiveKeys]

omit [Fintype I] [Nonempty I] in
theorem selected {B : Library I} {x : I → ℤ} (hx : available B x)
    (i : I) (hi : x i ≠ 0) : (i, true) ∈ B ∨ (i, false) ∈ B := by
  by_contra! hn
  have h := hx i
  simp [copies, hn.1, hn.2] at h
  exact hi h

omit [Nonempty I] in
theorem many_keys (B : Library I)
    (hb : ∀ j, (j, true) ∈ B ∨ (j, false) ∈ B) :
    Fintype.card I ≤ B.card := by
  have all : univ ⊆ B.image Prod.fst := by
    intro j _
    rcases hb j with h | h
    · exact mem_image.mpr ⟨(j, true), h, rfl⟩
    · exact mem_image.mpr ⟨(j, false), h, rfl⟩
  rw [← card_univ]
  exact (card_le_card all).trans card_image_le

variable [LinearOrder (Option I)] {t r g : ℝ}
  {M : Model (Option I) (Option I)} {Q : Table (Option I) I (Option I)}

theorem lower (hg : 0 < g) (hgt : g < t) (ht1 : t < 1)
    (hw : standard (mass t) (feature t) exposed r g M Q)
    (B : Library I) (hb : covers Q B) : Fintype.card I ≤ B.card := by
  have ht : 0 < t := hg.trans hgt
  obtain ⟨⟨k, hk⟩, htest⟩ := (covers_iff Q B hw.useful).mp hb
  apply many_keys B
  intro j
  obtain ⟨x, hx, hav, hterm⟩ := htest (some j)
  by_cases hj : x j ≠ 0
  · exact selected hav j hj
  have hzero : x j = 0 := not_not.mp hj
  exfalso
  rcases spike_witness t g hg hgt ht1 x hx j hzero with h | ⟨i, hi, h₁, h₂⟩
  · have hp := hw.improve x B hav (some j) none (by trivial) (by simp [exposed]) h k
    exact (not_le_of_gt hp) (hterm k hk none)
  rcases selected hav i hi with h | h
  · have eq := (score_to_peak hw.mk_model hw.table x (i, true) _
      (spike_peak t ht ht1 (i, true)) (some j) (by trivial)).1
    have he : peak (i, true) = some i := rfl
    rw [he] at eq
    exact (not_le_of_gt (eq.symm ▸ sub_pos.mpr h₁ : 0 < score Q x (i, true) (some j) (some i)))
      (hterm _ h _)
  · have eq := (score_to_peak hw.mk_model hw.table x (i, false) _
      (spike_peak t ht ht1 (i, false)) (some j) (by trivial)).2
      (some i) (by trivial) (by simp [peak])
    have he : peak (i, false) = none := rfl
    rw [he] at eq
    rw [← eq] at h₂
    exact (not_le_of_gt h₂) (hterm _ h _)

theorem upper (ht : 0 < t) (ht1 : t < 1)
    (hw : standard (mass t) (feature t) exposed r g M Q) :
    covers Q (positiveKeys I) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  apply (covers_iff Q _ hw.useful).mpr
  refine ⟨⟨(j, true), mem_image.mpr ⟨j, mem_univ j, rfl⟩⟩, ?_⟩
  intro s
  cases s with
  | none =>
    refine ⟨fun _ => -1, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h j
      norm_num at this
    · intro i
      rw [positive_copies]
      exact (show (-1 : ℤ).natAbs ≤ 1 by decide)
    · exact terminal_max M _ Q hw.table _ _ none (spike_hub t ht ht1)
  | some i =>
    let x : I → ℤ := fun k => if i = k then 1 else 0
    refine ⟨x, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h i
      simp [x] at this
    · intro k
      rw [positive_copies]
      simp only [x]
      split_ifs <;> decide
    · apply terminal_max M _ Q hw.table
      intro s
      by_cases h : s = some i
      · rw [h]
      have hh := (spike_peak t ht ht1 (i, true) s h).le
      simpa [combination, x, signed, peak] using hh

end
end FrontierRL.Keyboard452.Spikes
namespace FrontierRL.Keyboard452.Spikes
open Finset
noncomputable section

def ranking (I : Type) [Fintype I] : LinearOrder (Option I) :=
  LinearOrder.lift' (Fintype.equivFin (Option I)) (Fintype.equivFin (Option I)).injective

theorem exact_size (d : ℕ) (hd : 0 < d) (g : ℝ) (hg : 0 < g) (hg1 : g < 1) :
    letI : LinearOrder (Option (Fin d)) := ranking (Fin d)
    Fintype.card (Option (Fin d)) = d + 1 ∧
    ∃ t r M Q, g < t ∧ t < 1 ∧
      standard (mass (I := Fin d) t) (feature t) exposed r g M Q ∧
      (∃ B, covers Q B ∧ B.card = d) ∧ ∀ B, covers Q B → d ≤ B.card := by
  letI : LinearOrder (Option (Fin d)) := ranking (Fin d)
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let t := (1 + g) / 2
  have hgt : g < t := by dsimp [t]; linarith
  have ht : 0 < t := hg.trans hgt
  have h1 : t < 1 := by dsimp [t]; linarith
  obtain ⟨r, M, Q, h⟩ := standard_exists (mass (I := Fin d) t) (feature t)
    (spike_basis t ht h1) exposed g hg hg1
  refine ⟨by simp, t, r, M, Q, hgt, h1, h, ⟨positiveKeys _, upper ht h1 h, ?_⟩, ?_⟩
  · rw [positive_size, Fintype.card_fin]
  intro B hb
  simpa using lower hg hgt h1 h B hb

end
end FrontierRL.Keyboard452.Spikes
namespace FrontierRL.Keyboard452.Certificate

open Finset

def evaluation : Prop :=
  ∀ {S A : Type} [Fintype S] (M : Model S A) (g : S → ℝ) (u : S → Option A),
    ∃! V : S → ℝ, evaluates M g u V

theorem checkedEvaluation : evaluation := fun M => evaluates_exists_unique M

def selection : Prop :=
  ∀ {S I A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    [LinearOrder A] (M : Model S A) (f : S → I → ℝ),
    ∃ Q : Table S I A, realizes M f Q

theorem checkedSelection : selection := fun M => exists_table M

def compression : Prop :=
  ∀ {I : Type} [DecidableEq I] (B : Library I) (x : I → ℤ),
    available B x ↔ ∃ w : Key I → ℤ, ternary B w ∧ collapse w = x

theorem checkedCompression : compression := fun B => can_collapse B

def forcedReturn : Prop :=
  ∀ {S I A : Type} [Fintype S] [Fintype I] [LinearOrder A] (M : Model S A)
    (f : S → I → ℝ) (Q : Table S I A), realizes M f Q →
    ∀ (x : I → ℤ) (i : Key I),
    ∃ u V, optimal M (signed f i) u ∧ evaluates M (combination f x) u V ∧
      ∀ s a, score Q x i s a = step M (combination f x) V s a

theorem checkedReturn : forcedReturn := fun M => score_eval M

def stopping : Prop :=
  ∀ {S I A : Type} [Fintype S] [Fintype I] [LinearOrder A] (M : Model S A)
    (f : S → I → ℝ) (Q : Table S I A), realizes M f Q →
    ∀ (x : I → ℤ) (B : Library I) (s : S),
    (∀ t, combination f x t ≤ combination f x s) → terminal Q B x s

theorem checkedStopping : stopping := fun M => terminal_max M

def nontrivial : Prop :=
  ∀ {S I A : Type} [Fintype S] [Nonempty S] [Fintype I] [DecidableEq I] [LinearOrder A]
    (M : Model S A) (p : S → ℝ) (f : S → I → ℝ) (Q : Table S I A),
    (∀ C : Set S, C.Nonempty → (∃ s : S, s ∉ C) →
      ∃ s ∈ C, ∃ a t, t ∉ C ∧ 0 < M.P s a t) →
    orthogonal p f → realizes M f Q → proper Q

theorem checkedNontrivial : nontrivial := fun M p f Q hc ho =>
  proper_irreducible M hc f (combination_unequal p f ho) Q

def exactProgram : Prop :=
  ∀ {S I A : Type} [Fintype S] [Nonempty S] [Fintype I] [DecidableEq I]
    [LinearOrder A] (M : Model S A) (p : S → ℝ) (f : S → I → ℝ) (Q : Table S I A),
    (∀ C : Set S, C.Nonempty → (∃ s : S, s ∉ C) →
      ∃ s ∈ C, ∃ a t, t ∉ C ∧ 0 < M.P s a t) →
    orthogonal p f → realizes M f Q → ∀ k : ℕ,
    (∃ B : Library I, covers Q B ∧ B.card ≤ k) ↔
      ∃ (x : S → I → ℤ) (m : I → ℕ),
        (∀ s, x s ≠ 0) ∧
        (∀ s j, (x s j).natAbs ≤ m j) ∧
        (∀ j, m j ≤ copies (permitted Q x) j) ∧
        ∑ j, m j ≤ k

theorem checkedProgram : exactProgram := fun M p f Q hc ho hq =>
  cover_card_iff Q (checkedNontrivial M p f Q hc ho hq)

def inverse : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] (p : S → ℝ), (∑ s, p s) = 1 →
    ∀ r g : ℝ, 0 < r → 0 < g → g < 1 → ∀ s u : S,
    (∑ t, refreshResolvent p r g s t * refreshSuccessor p r g t u) =
      (if s = u then 1 else 0) ∧
    (∑ t, refreshSuccessor p r g s t * refreshResolvent p r g t u) =
      (if s = u then 1 else 0)

theorem checkedInverse : inverse := fun p => successor_inverse p

def spectrum : Prop :=
  ∀ {S I : Type} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    (p : S → ℝ) (f : S → I → ℝ), orthogonal p f →
    ∀ r g : ℝ, 0 < r → 0 < g → g < 1 →
    ((fun _ : S => (1 : ℝ)) ≠ 0 ∧ ∀ j : I, (fun s => f s j) ≠ 0) ∧
    (∀ j s, (∑ t, refreshSuccessor p r g s t * f t j) =
      (1 / (1-g*(1-r))) * f s j) ∧
    (∀ s, (∑ t, refreshSuccessor p r g s t) = 1 / (1-g)) ∧ 1 / (1-g*(1-r)) < 1 / (1-g)

theorem checkedSpectrum : spectrum := fun p f ho r g hr hg h1 =>
  ⟨eigenvectors_nonzero p f ho, successor_column p f ho r g,
    successor_constant p ho.2.2.1 r g hr hg h1, successor_distinct r g hr hg h1⟩

def obstruction : Prop :=
  ∀ g : ℝ, 0 < g → g < 1 →
    letI : LinearOrder Blocks.S := Blocks.order
    Fintype.card Blocks.S = 87382 ∧
    ∃ r M Q, standard Blocks.p Blocks.f Blocks.single r g M Q ∧ ∀ B, ¬ covers Q B

theorem checkedObstruction : obstruction := Blocks.no_coverage

def linearFamily : Prop :=
  ∀ d : ℕ, 0 < d → ∀ g : ℝ, 0 < g → g < 1 →
    letI : LinearOrder (Option (Fin d)) := Spikes.ranking (Fin d)
    Fintype.card (Option (Fin d)) = d + 1 ∧
    ∃ t r M Q, g < t ∧ t < 1 ∧
      standard (Spikes.mass (I := Fin d) t) (Spikes.feature t) Spikes.exposed r g M Q ∧
      (∃ B, covers Q B ∧ B.card = d) ∧ ∀ B, covers Q B → d ≤ B.card

theorem checkedFamily : linearFamily := Spikes.exact_size

def upperLimit : Prop :=
  ∀ {S I A : Type} [Fintype I] (Q : Table S I A),
    (∃ B, covers Q B) → ∃ B, covers Q B ∧ B.card ≤ 2 * Fintype.card I

theorem checkedUpper : upperLimit := fun Q => signed_limit Q

end FrontierRL.Keyboard452.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Keyboard452.Certificate.evaluation := FrontierRL.Keyboard452.Certificate.checkedEvaluation
#print axioms FrontierRL.Keyboard452.Certificate.checkedEvaluation
example : FrontierRL.Keyboard452.Certificate.selection := FrontierRL.Keyboard452.Certificate.checkedSelection
#print axioms FrontierRL.Keyboard452.Certificate.checkedSelection
example : FrontierRL.Keyboard452.Certificate.compression := FrontierRL.Keyboard452.Certificate.checkedCompression
#print axioms FrontierRL.Keyboard452.Certificate.checkedCompression
example : FrontierRL.Keyboard452.Certificate.forcedReturn := FrontierRL.Keyboard452.Certificate.checkedReturn
#print axioms FrontierRL.Keyboard452.Certificate.checkedReturn
example : FrontierRL.Keyboard452.Certificate.stopping := FrontierRL.Keyboard452.Certificate.checkedStopping
#print axioms FrontierRL.Keyboard452.Certificate.checkedStopping
example : FrontierRL.Keyboard452.Certificate.nontrivial := FrontierRL.Keyboard452.Certificate.checkedNontrivial
#print axioms FrontierRL.Keyboard452.Certificate.checkedNontrivial
example : FrontierRL.Keyboard452.Certificate.exactProgram := FrontierRL.Keyboard452.Certificate.checkedProgram
#print axioms FrontierRL.Keyboard452.Certificate.checkedProgram
example : FrontierRL.Keyboard452.Certificate.inverse := FrontierRL.Keyboard452.Certificate.checkedInverse
#print axioms FrontierRL.Keyboard452.Certificate.checkedInverse
example : FrontierRL.Keyboard452.Certificate.spectrum := FrontierRL.Keyboard452.Certificate.checkedSpectrum
#print axioms FrontierRL.Keyboard452.Certificate.checkedSpectrum
example : FrontierRL.Keyboard452.Certificate.obstruction := FrontierRL.Keyboard452.Certificate.checkedObstruction
#print axioms FrontierRL.Keyboard452.Certificate.checkedObstruction
example : FrontierRL.Keyboard452.Certificate.linearFamily := FrontierRL.Keyboard452.Certificate.checkedFamily
#print axioms FrontierRL.Keyboard452.Certificate.checkedFamily
example : FrontierRL.Keyboard452.Certificate.upperLimit := FrontierRL.Keyboard452.Certificate.checkedUpper
#print axioms FrontierRL.Keyboard452.Certificate.checkedUpper

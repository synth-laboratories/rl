import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Bellman backups and local transfer. Projected control at finite horizon,
the two-branch obstruction, pooled targets and width-dependent updates. -/

open Finset
open scoped Classical

namespace ProjectedControl
noncomputable section

abbrev Score (S A : Type) := S → A → ℝ
abbrev Rule (S A : Type) := S → A
abbrev Field (S A : Type) := ℕ → Score S A

def Law {S : Type} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def mean {S : Type} [Fintype S] (p f : S → ℝ) : ℝ :=
  ∑ i, p i * f i

def atRule {S A : Type} (p : Rule S A) (q : Score S A) : S → ℝ :=
  fun i => q i (p i)

def fill {S A : Type} (c : ℝ) : Score S A := fun _ _ => c

structure Layer (S A : Type) [Fintype S] where
  move : S → A → S → ℝ
  normed : ∀ i a, Law (move i a)
  project : Score S A →ₗ[ℝ] Score S A
  idem : ∀ q, project (project q) = project q
  const : ∀ c, project (fill c) = fill c
  pick : Score S A → Rule S A
  top : ∀ (q : Score S A) i a, q i a ≤ q i (pick q i)
  ties : ∀ (q : Score S A) c (t : ℝ), 0 < t → pick (fill c + t • q) = pick q

structure Model (S A : Type) [Fintype S] where
  start : S → ℝ
  normed : Law start
  layer : ℕ → Layer S A

def pushLaw {S A : Type} [Fintype S] (l : Layer S A)
    (d : S → ℝ) (p : Rule S A) (j : S) : ℝ :=
  ∑ i, d i * l.move i (p i) j

def look {S A : Type} [Fintype S] (l : Layer S A) (v : S → ℝ) : Score S A :=
  fun i a => mean (l.move i a) v

def occ {S A : Type} [Fintype S] (m : Model S A)
    (p : ℕ → Rule S A) : ℕ → S → ℝ
  | 0 => m.start
  | n+1 => pushLaw (m.layer n) (occ m p n) (p n)

def policy {S A : Type} [Fintype S] (m : Model S A)
    (x : Field S A) : ℕ → Rule S A :=
  fun h => (m.layer h).pick (x h)

def traceValue {S A : Type} [Fintype S] (m : Model S A)
    (x : Field S A) (h : ℕ) : S → ℝ :=
  atRule (policy m x h) (x h)

def pay {S A : Type} [Fintype S] (m : Model S A) (H : ℕ)
    (p : ℕ → Rule S A) (r : Field S A) : ℝ :=
  ∑ h ∈ range H, mean (occ m p h) (atRule (p h) (r h))

def flow_identity_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (l : Layer S A) (d v : S → ℝ) (p : Rule S A),
    mean (pushLaw l d p) v = mean d (atRule p (look l v))

theorem flow_identity : flow_identity_stmt := by
  intro S A fs l d v p
  simp only [mean, pushLaw, atRule, look, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def law_at_time_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (p : ℕ → Rule S A)
    (h : ℕ), Law (occ m p h)

theorem law_at_time : law_at_time_stmt := by
  intro S A fs m p h
  induction h with
  | zero => exact m.normed
  | succ h ih =>
    constructor
    · intro j
      exact sum_nonneg fun i _ => mul_nonneg (ih.1 i) (((m.layer h).normed i (p h i)).1 j)
    · simp only [occ, pushLaw]
      rw [sum_comm]
      simpa only [← mul_sum, fun i => ((m.layer h).normed i (p h i)).2, mul_one] using ih.2

def ImagePlan {S A : Type} [Fintype S] (m : Model S A) (H : ℕ) (x : Field S A) : Prop :=
  x H = 0 ∧ ∀ h < H, (m.layer h).project (x h) = x h

def Calibrated {S A : Type} [Fintype S] (m : Model S A) (H : ℕ) : Prop :=
  ∀ x, ImagePlan m H x → ∀ h < H, ∀ z : Score S A,
    mean (occ m (policy m x) h) (atRule (policy m x h) ((m.layer h).project z)) =
    mean (occ m (policy m x) h) (atRule (policy m x h) z)

def backed {S A : Type} [Fintype S] (m : Model S A)
    (r : Field S A) (v : ℕ → S → ℝ) (h : ℕ) : Score S A :=
  r h + look (m.layer h) (v (h+1))

def Executes {S A : Type} [Fintype S] (m : Model S A) (H : ℕ) (r q : Field S A) : Prop :=
  q H = 0 ∧ ∀ h < H, (m.layer h).project (backed m r (traceValue m q) h) = q h

def forecast {S A : Type} [Fintype S] (m : Model S A) (q : Field S A) : ℝ :=
  mean m.start (traceValue m q 0)

def Safe {S A : Type} [Fintype S] (m : Model S A) (H : ℕ) : Prop :=
  ∀ r q, Executes m H r q → (∀ h < H, ∀ i a, r h i a ∈ Set.Icc (0:ℝ) 1) →
    ∀ c ∈ Set.Icc (0:ℝ) H, c < forecast m q → c ≤ pay m H (policy m q) r

lemma mean_zero {S : Type} [Fintype S] (d : S → ℝ) : mean d 0 = 0 := by
  simp [mean]

lemma mean_sub {S : Type} [Fintype S] (d x y : S → ℝ) :
    mean d (x-y) = mean d x - mean d y := by
  simp [mean, mul_sub, sum_sub_distrib]

lemma mean_add {S : Type} [Fintype S] (d x y : S → ℝ) :
    mean d (x+y) = mean d x + mean d y := by
  simp [mean, mul_add, sum_add_distrib]

lemma mean_smul {S : Type} [Fintype S] (d x : S → ℝ) (t : ℝ) :
    mean d (t • x) = t * mean d x := by
  simp only [mean, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma mean_le {S : Type} [Fintype S] (d x y : S → ℝ) (hd : Law d)
    (h : ∀ i, x i ≤ y i) : mean d x ≤ mean d y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hd.1 i)

def flow_telescope_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H : ℕ)
    (p : ℕ → Rule S A) (r : Field S A) (v : ℕ → S → ℝ), v H = 0 →
    pay m H p r - mean m.start (v 0) =
      ∑ h ∈ range H, (mean (occ m p h) (atRule (p h) (backed m r v h)) -
        mean (occ m p h) (v h))

theorem flow_telescope : flow_telescope_stmt := by
  intro S A fs m H p r v hz
  have step (h : ℕ) : mean (occ m p h) (atRule (p h) (backed m r v h)) -
      mean (occ m p h) (v h) =
      mean (occ m p h) (atRule (p h) (r h)) +
        (mean (occ m p (h+1)) (v (h+1)) - mean (occ m p h) (v h)) := by
    rw [occ, flow_identity, ← add_sub_assoc, ← mean_add]
    rfl
  simp_rw [step]
  rw [sum_add_distrib, sum_range_sub (fun j => mean (occ m p j) (v j)), hz, mean_zero]
  simp [pay, occ, sub_eq_add_neg]

lemma terminal_zero {S A : Type} [Fintype S] (m : Model S A)
    (x : Field S A) {H : ℕ} (hx : x H = 0) : traceValue m x H = 0 := by
  funext i
  simp [traceValue, atRule, hx]

lemma in_image {S A : Type} [Fintype S] {m : Model S A} {H : ℕ}
    {r x : Field S A} (e : Executes m H r x) : ImagePlan m H x := by
  refine ⟨e.1, fun h hh => ?_⟩
  have key := (m.layer h).idem (backed m r (traceValue m x) h)
  rw [e.2 h hh] at key
  exact key

def CalibratedOutput {S A : Type} [Fintype S] (m : Model S A) (H : ℕ) : Prop :=
  ∀ r x, Executes m H r x →
    pay m H (policy m x) r = forecast m x ∧
    ∀ y, ImagePlan m H y → pay m H (policy m y) r ≤ forecast m x

def greedy_optimal_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H : ℕ),
    Calibrated m H → CalibratedOutput m H

theorem greedy_optimal : greedy_optimal_stmt := by
  intro S A fs m H hc r x he
  have term := terminal_zero m x he.1
  constructor
  · apply sub_eq_zero.mp
    unfold forecast
    rw [flow_telescope _ _ _ _ _ term]
    apply sum_eq_zero
    intro h hh
    have hk := mem_range.mp hh
    rw [← hc x (in_image he) h hk, he.2 h hk]
    exact sub_self _
  · intro y hy
    apply sub_nonpos.mp
    unfold forecast
    rw [flow_telescope _ _ _ _ _ term]
    apply sum_nonpos
    intro h hh
    have hk := mem_range.mp hh
    rw [← hc y hy h hk, he.2 h hk]
    exact sub_nonpos.mpr (mean_le _ _ _ (law_at_time _ _ _) fun i =>
      (m.layer h).top (x h) i (policy m y h i))

def honest_choice_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H : ℕ),
    CalibratedOutput m H → Safe m H

theorem honest_choice : honest_choice_stmt := by
  intro S A fs m H hc r x he _ c _ hc'
  exact hc'.le.trans (hc r x he).1.ge

def shiftedScores {S A : Type} (x : Field S A) (H : ℕ) (t : ℝ) : Field S A :=
  fun h => fill (((H : ℝ)-h)/2) + t • x h

def hiddenReward {S A : Type} [Fintype S] (m : Model S A)
    (x z : Field S A) (t b : ℝ) : Field S A :=
  fun h => fill (1/2) + t • (x h - look (m.layer h) (traceValue m x (h+1))) - b • z h

def policy_shift_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (x : Field S A)
    (H : ℕ) (t : ℝ), 0 < t → policy m (shiftedScores x H t) = policy m x

theorem policy_shift : policy_shift_stmt := by
  intro S A fs m x H t ht
  exact funext fun h => (m.layer h).ties _ _ t ht

lemma mean_affine {S : Type} [Fintype S] {d : S → ℝ}
    (hd : Law d) (v : S → ℝ) (c t : ℝ) :
    mean d (fun i => c+t*v i) = c+t*mean d v := by
  change mean d ((fun _ => c) + t • v) = _
  rw [mean_add, mean_smul]
  simp only [mean, ← sum_mul, hd.2, one_mul]

def constructed_target_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (x z : Field S A)
    (H : ℕ) (t b : ℝ), 0 < t → ∀ h,
    backed m (hiddenReward m x z t b) (traceValue m (shiftedScores x H t)) h =
      shiftedScores x H t h - b • z h

theorem constructed_target : constructed_target_stmt := by
  intro S A fs m x z H t b ht h
  have tv : traceValue m (shiftedScores x H t) (h+1) =
      fun i => (((H:ℝ)-(↑(h+1:ℕ):ℝ))/2)+t*traceValue m x (h+1) i := by
    unfold traceValue
    rw [policy_shift _ _ _ _ ht]
    rfl
  funext i a
  unfold backed
  rw [tv]
  simp only [Pi.add_apply, hiddenReward, look, fill, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, shiftedScores, mean_affine ((m.layer h).normed i a)]
  push_cast
  ring

def constructed_fit_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (x z : Field S A)
    (H : ℕ) (t b : ℝ), 0 < t → ImagePlan m H x →
    (∀ h < H, (m.layer h).project (z h) = 0) →
    Executes m H (hiddenReward m x z t b) (shiftedScores x H t)

theorem constructed_fit : constructed_fit_stmt := by
  intro S A fs m x z H t b ht hx hz
  constructor
  · funext i a
    simp [shiftedScores, fill, hx.1]
  · intro h hh
    rw [constructed_target _ _ _ _ _ _ ht]
    simp [shiftedScores, (m.layer h).const, hx.2 h hh, hz h hh]

def constructed_loss_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (x z : Field S A)
    (H : ℕ) (t b : ℝ), 0 < t → x H = 0 →
    forecast m (shiftedScores x H t) -
      pay m H (policy m (shiftedScores x H t)) (hiddenReward m x z t b) =
      b * pay m H (policy m x) z

theorem constructed_loss : constructed_loss_stmt := by
  intro S A fs m x z H t b ht hx
  let q := shiftedScores x H t
  have term : q H = 0 := by
    funext i a
    simp [q, shiftedScores, fill, hx]
  have step := flow_telescope m H (policy m q) (hiddenReward m x z t b)
    (traceValue m q) (terminal_zero m q term)
  rw [show policy m x = policy m q from (policy_shift m x H t ht).symm]
  change forecast m q - pay m H (policy m q) _ = _
  unfold forecast
  rw [← neg_sub, step]
  unfold pay
  rw [← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro h _
  dsimp only [q]
  rw [constructed_target _ _ _ _ _ _ ht]
  have er (p : Rule S A) (r f : Score S A) : atRule p (r-b • f) =
      atRule p r - b • atRule p f := rfl
  rw [er, mean_sub, mean_smul]
  unfold traceValue
  ring

def scale_box_stmt : Prop :=
  ∀ {I : Type} [Finite I] (v : I → ℝ) (u : ℝ), 0 < u →
    ∃ t : ℝ, 0 < t ∧ ∀ i, |t*v i| ≤ u

theorem scale_box : scale_box_stmt := by
  intro I fi v u hu
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => |v i|)).bddAbove
  have hp : 0 < |B|+1 := by positivity
  refine ⟨u/(|B|+1), div_pos hu hp, fun i => ?_⟩
  rw [abs_mul, abs_of_pos (div_pos hu hp)]
  have hi : |v i| ≤ B := hB ⟨i,rfl⟩
  exact (mul_le_mul_of_nonneg_left
    (hi.trans ((le_abs_self _).trans (by linarith : |B| ≤ |B|+1)))
    (div_pos hu hp).le).trans_eq (div_mul_cancel₀ _ hp.ne')

def scaled_forecast_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (x : Field S A) (H : ℕ)
    (t : ℝ), 0 < t → forecast m (shiftedScores x H t) =
      (H:ℝ)/2+t*forecast m x

theorem scaled_forecast : scaled_forecast_stmt := by
  intro S A fs m x H t ht
  have h : traceValue m (shiftedScores x H t) 0 =
      fun i => (H:ℝ)/2+t*traceValue m x 0 i := by
    unfold traceValue
    rw [policy_shift _ _ _ _ ht]
    funext i
    simp only [atRule, shiftedScores, fill, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_zero, sub_zero]
  unfold forecast
  rw [h, mean_affine m.normed]

def bounded_witness_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (x z : Field S A)
    (H : ℕ) (b : ℝ), 0 < H → ImagePlan m H x → 0 ≤ b → b < 1/2 →
    (∀ h < H, (m.layer h).project (z h) = 0) →
    (∀ h < H, ∀ i a, |z h i a| ≤ 1) →
    ∃ r q, Executes m H r q ∧ (∀ h < H, ∀ i a, r h i a ∈ Set.Icc (0:ℝ) 1) ∧
      forecast m q ∈ Set.Icc (0:ℝ) H ∧
      forecast m q - pay m H (policy m q) r = b * pay m H (policy m x) z

theorem bounded_witness : bounded_witness_stmt := by
  intro S A fs fa m x z H b hp hx hb hb' hz hu
  let v : Option (Fin H × S × A) → ℝ
    | none => forecast m x
    | some (h,i,a) => x h i a - look (m.layer h) (traceValue m x (h+1)) i a
  obtain ⟨t,ht,ht'⟩ := scale_box v (1/2-b) (by linarith)
  refine ⟨hiddenReward m x z t b,shiftedScores x H t,constructed_fit m x z H t b ht hx hz,
    ?_, ?_, constructed_loss _ _ _ _ _ _ ht hx.1⟩
  · intro h hh i a
    have ht0 := abs_le.mp (ht' (some (⟨h,hh⟩,i,a)))
    dsimp only [v] at ht0
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp (hu h hh i a)).1 hb
    have hr := mul_le_mul_of_nonneg_left (abs_le.mp (hu h hh i a)).2 hb
    simp only [Set.mem_Icc, hiddenReward, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, fill]
    constructor <;> linarith
  · have hr := abs_le.mp (ht' none)
    change -(1/2-b) ≤ t*forecast m x ∧ _ at hr
    have hH : (1:ℝ) ≤ H := by exact_mod_cast hp
    rw [scaled_forecast _ _ _ _ ht]
    dsimp [v] at hr
    constructor <;> linarith

def shortfall_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (x z : Field S A)
    (H : ℕ) (b u : ℝ), 0 < H → ImagePlan m H x → 0 ≤ b → b < 1/2 →
    (∀ h < H, (m.layer h).project (z h) = 0) →
    (∀ h < H, ∀ i a, |z h i a| ≤ 1) →
    0 ≤ u → u < b * pay m H (policy m x) z →
    ∃ r q c, Executes m H r q ∧ (∀ h < H, ∀ i a, r h i a ∈ Set.Icc (0:ℝ) 1) ∧
      c ∈ Set.Icc (0:ℝ) H ∧ c < forecast m q ∧
      u < c - pay m H (policy m q) r

theorem shortfall : shortfall_stmt := by
  intro S A fs fa m x z H b u hH hx hb hb' hz h1 hu hg
  obtain ⟨r,q,he,hr,hq,hw⟩ := bounded_witness m x z H b hH hx hb hb' hz h1
  have hn : 0 ≤ pay m H (policy m q) r := by
    unfold pay mean atRule
    exact sum_nonneg fun h hh => sum_nonneg fun i _ =>
      mul_nonneg ((law_at_time _ _ _).1 i) (hr h (mem_range.mp hh) i _).1
  obtain ⟨c,hc,hc'⟩ := exists_between
    (show pay m H (policy m q) r + u < forecast m q by linarith)
  exact ⟨r,q,c,he,hr,⟨by linarith,hc'.le.trans hq.2⟩,hc',by linarith⟩

lemma invisible {S A : Type} [Fintype S] [Fintype A] (m : Model S A)
    (H : ℕ) (hs : Safe m H) (x : Field S A) (hx : ImagePlan m H x)
    (h : ℕ) (hh : h < H) (f : Score S A) (hf : (m.layer h).project f = 0) :
    mean (occ m (policy m x) h) (atRule (policy m x h) f) ≤ 0 := by
  by_contra! hg
  obtain ⟨t,ht,htu⟩ := scale_box (fun w : S × A => f w.1 w.2) 1 (by norm_num)
  let z : Field S A := fun k => if k=h then t • f else 0
  have hz : ∀ k < H, (m.layer k).project (z k) = 0 := by
    intro k _
    by_cases he : k=h
    · subst k
      simp [z,hf]
    · simp [z,he]
  have hu : ∀ k < H, ∀ i a, |z k i a| ≤ 1 := by
    intro k _ i a
    by_cases he : k=h
    · simpa [z,he] using htu (i,a)
    · simp [z,he]
  have hp : 0 < pay m H (policy m x) z := by
    unfold pay
    rw [sum_eq_single_of_mem h (mem_range.mpr hh)]
    · have ez : atRule (policy m x h) (z h) = t • atRule (policy m x h) f := by
        funext i
        simp [z,atRule]
      rw [ez, mean_smul]
      exact mul_pos ht hg
    · intro k _ hk
      simp [z,hk,atRule,mean]
  obtain ⟨r,q,c,he,hr,hc,hc',loss⟩ := shortfall m x z H (1/4) 0
    (Nat.zero_le h |>.trans_lt hh) hx (by norm_num) (by norm_num) hz hu
    (le_refl _) (by linarith)
  exact (not_lt_of_ge (hs r q he hr c hc hc')) (sub_pos.mp loss)

def outside_iff_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (H : ℕ),
    Safe m H ↔ Calibrated m H

theorem outside_iff : outside_iff_stmt := by
  intro S A fs fa m H
  constructor
  · intro hs x hx h hh f
    let l := m.layer h
    have upper := invisible m H hs x hx h hh (l.project f-f)
      (by change l.project _ = _; rw [map_sub, l.idem, sub_self])
    have lower := invisible m H hs x hx h hh (f-l.project f)
      (by change l.project _ = _; rw [map_sub, l.idem, sub_self])
    have diag (y z : Score S A) : atRule (policy m x h) (y-z) =
        atRule (policy m x h) y - atRule (policy m x h) z := rfl
    rw [diag, mean_sub] at upper lower
    exact le_antisymm (sub_nonpos.mp upper) (sub_nonpos.mp lower)
  · exact fun hc => honest_choice m H (greedy_optimal m H hc)

def replaceAt {S A : Type} (x : Field S A) (h : ℕ) (y : Score S A) : Field S A :=
  fun k => if k = h then y else x k

lemma keep_prefix {S A : Type} [Fintype S] (m : Model S A) (x : Field S A)
    (h : ℕ) (y : Score S A) {k : ℕ} (hk : k ≤ h) :
    occ m (policy m (replaceAt x h y)) k = occ m (policy m x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : policy m (replaceAt x h y) k = policy m x k := by
      simp [policy, replaceAt, Nat.ne_of_lt hk]
    rw [occ, occ, ih (Nat.le_of_succ_le hk), he]

lemma replace_image {S A : Type} [Fintype S] {m : Model S A}
    {x : Field S A} {H h : ℕ} (hx : ImagePlan m H x) (hh : h < H)
    {y : Score S A} (hy : (m.layer h).project y = y) :
    ImagePlan m H (replaceAt x h y) := by
  refine ⟨by simp [replaceAt,hh.ne',hx.1],?_⟩
  intro k hk
  by_cases he : k=h
  · subst k
    simpa [replaceAt] using hy
  · simpa [replaceAt,he] using hx.2 k hk

lemma at_pick {S A : Type} [Fintype S] (m : Model S A) (x : Field S A)
    (h : ℕ) (y : Score S A) :
    policy m (replaceAt x h y) h = (m.layer h).pick y := by
  simp [policy,replaceAt]

def Tested {S A : Type} [Fintype S] (m : Model S A) (H h : ℕ) (u v : S → ℝ) : Prop :=
  ∀ x, ImagePlan m H x →
    mean (occ m (policy m x) h) u = mean (occ m (policy m x) h) v

def lift_test_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H h : ℕ) (x : Field S A)
    (y z : Score S A) (u v : S → ℝ), h < H → Calibrated m H →
    ImagePlan m H x → (m.layer h).project y = y → Tested m H (h+1) u v →
    let d := occ m (policy m x) h
    let g := (m.layer h).pick y
    mean d (atRule g ((m.layer h).project (z + look (m.layer h) u))) =
    mean d (atRule g (z + look (m.layer h) v))

theorem lift_test : lift_test_stmt := by
  intro S A fs m H h x y z u v hh hc hx hy ht
  have hw := replace_image hx hh hy
  have eq := ht _ hw
  have hd := keep_prefix m x h y (le_refl h)
  have hit := at_pick m x h y
  rw [occ, hd, hit, flow_identity, flow_identity] at eq
  have proj := hc _ hw h hh (z + look (m.layer h) u)
  rw [hd, hit] at proj
  dsimp only
  rw [proj]
  have diag (p : Rule S A) (a b : Score S A) :
      atRule p (a+b) = atRule p a + atRule p b := rfl
  rw [diag, diag, mean_add, mean_add, eq]

def Follows {S A : Type} [Fintype S] (m : Model S A) (H : ℕ)
    (p : ℕ → Rule S A) (r : Field S A) (v : ℕ → S → ℝ) : Prop :=
  v H = 0 ∧ ∀ h < H, v h = atRule (p h) (backed m r v h)

def suffix_identity_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H : ℕ)
    (r q : Field S A) (v : ℕ → S → ℝ), Calibrated m H → Executes m H r q →
    Follows m H (policy m q) r v →
    ∀ h ≤ H, Tested m H h (traceValue m q h) (v h)

theorem suffix_identity : suffix_identity_stmt := by
  intro S A fs m H r q v hc he hv h hh
  induction hh using Nat.decreasingInduction with
  | self =>
    rw [terminal_zero m q he.1,hv.1]
    exact fun _ _ => rfl
  | of_succ h hh ih =>
    intro x hx
    have heq := lift_test m H h x (q h) (r h) _ _ hh hc hx
      ((in_image he).2 h hh) ih
    dsimp only at heq
    have eh := he.2 h hh
    unfold backed at eh
    rw [eh] at heq
    rw [hv.2 h hh]
    exact heq

lemma positive_support {S : Type} [Fintype S] (d f g : S → ℝ)
    (hd : Law d) (hf : ∀ i, f i ≤ g i) (he : mean d g ≤ mean d f)
    (i : S) (hi : 0 < d i) : g i ≤ f i := by
  have h : mean d (g-f) = 0 := by
    rw [mean_sub, le_antisymm he (mean_le _ _ _ hd hf), sub_self]
  have hk := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun j => d j*(g-f) j)
    (fun j _ => mul_nonneg (hd.1 j) (sub_nonneg.mpr (hf j)))).mp h i (mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hi.ne')).le

def trueFit {S A : Type} [Fintype S] (m : Model S A)
    (r : Field S A) (v : ℕ → S → ℝ) (h : ℕ) : Score S A :=
  (m.layer h).project (backed m r v h)

def preserves_order_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H h : ℕ)
    (x r q : Field S A) (v : ℕ → S → ℝ), h < H → Calibrated m H →
    Executes m H r q → Follows m H (policy m q) r v → ImagePlan m H x →
    ∀ (y : Score S A), (m.layer h).project y = y →
    let d := occ m (policy m x) h
    let g := (m.layer h).pick y
    mean d (atRule g (trueFit m r v h)) = mean d (atRule g (q h))

theorem preserves_order : preserves_order_stmt := by
  intro S A fs m H h x r q v hh hc he hv hx y hy
  have hs := suffix_identity m H r q v hc he hv (h+1) hh
  have h1 := lift_test m H h x y (r h) _ _ hh hc hx hy hs
  have h2 := hc _ (replace_image hx hh hy) h hh (backed m r v h)
  rw [keep_prefix m x h y (le_refl h), at_pick] at h2
  have h3 := he.2 h hh
  unfold backed at h3
  dsimp only at h1
  rw [h3] at h1
  exact h2.trans h1.symm

def projected_greedy_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H h : ℕ)
    (x r q : Field S A) (v : ℕ → S → ℝ), h < H → Calibrated m H →
    Executes m H r q → Follows m H (policy m q) r v → ImagePlan m H x →
    ∀ i, 0 < occ m (policy m x) h i → ∀ a,
    trueFit m r v h i a ≤ trueFit m r v h i (policy m q h i)

theorem projected_greedy : projected_greedy_stmt := by
  intro S A fs m H h x r q v hh hc he hv hx i hi a
  have ht := preserves_order m H h x r q v hh hc he hv hx
  let f := trueFit m r v h
  let l := m.layer h
  have hy := ht f (l.idem _)
  have hg := ht (q h) ((in_image he).2 h hh)
  apply (l.top f i a).trans
  apply positive_support _ (atRule (l.pick (q h)) f) (atRule (l.pick f) f)
      (law_at_time m (policy m x) h) (fun j => l.top f j _) _ i hi
  exact hy.le.trans ((mean_le _ _ _ (law_at_time m _ _) fun j =>
    l.top (q h) j _).trans hg.ge)

def pair_penalty_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (f q : A → ℝ) (g a : A) (t : ℝ), 0 ≤ t →
    f a ≤ f g → t*(q a - q g) ≤ (∑ j, (q j - f j)^2) + t^2/2

theorem pair_penalty : pair_penalty_stmt := by
  intro A fa f q g a t ht h
  by_cases he : a=g
  · rw [he, sub_self, mul_zero]
    positivity
  have bound := sum_le_sum_of_subset_of_nonneg (subset_univ ({a,g} : Finset A))
    (f:=fun j => (q j-f j)^2) (fun i _ _ => sq_nonneg _)
  rw [sum_pair he] at bound
  nlinarith [mul_nonneg ht (sub_nonneg.mpr h),
    sq_nonneg (q a-f a-t/2),sq_nonneg (q g-f g+t/2)]

def mix {S A : Type} [Fintype A] (p r : Score S A) (i : S) : ℝ :=
  mean (p i) (r i)

def cmpReturn {S A : Type} [Fintype S] [Fintype A] (H : ℕ)
    (d : ℕ → S → ℝ) (p r : Field S A) : ℝ :=
  ∑ h ∈ range H, mean (d h) (mix (p h) (r h))

def Occupancy {S A : Type} [Fintype S] [Fintype A] (m : Model S A)
    (H : ℕ) (d : ℕ → S → ℝ) (p : Field S A) : Prop :=
  d 0 = m.start ∧ (∀ h < H, Law (d h)) ∧ (∀ h < H, ∀ i, Law (p h i)) ∧
  ∀ h < H, ∀ u, mean (d h) (mix (p h) (look (m.layer h) u)) = mean (d (h+1)) u

def mixed_telescope_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (H : ℕ)
    (d : ℕ → S → ℝ) (p r : Field S A) (v : ℕ → S → ℝ),
    Occupancy m H d p → v H = 0 →
    cmpReturn H d p r - mean m.start (v 0) =
      ∑ h ∈ range H, mean (d h) (mix (p h) (backed m r v h) - v h)

theorem mixed_telescope : mixed_telescope_stmt := by
  intro S A fs fa m H d p r v hd ht
  have step (h : ℕ) (hh : h ∈ range H) :
      mean (d h) (mix (p h) (backed m r v h) - v h) =
      mean (d h) (mix (p h) (r h)) +
      (mean (d (h+1)) (v (h+1)) - mean (d h) (v h)) := by
    have key : mix (p h) (backed m r v h) =
        mix (p h) (r h) + mix (p h) (look (m.layer h) (v (h+1))) :=
      funext fun i => mean_add (p h i) _ _
    rw [key, mean_sub, mean_add, hd.2.2.2 h (mem_range.mp hh), add_sub_assoc]
  rw [sum_congr rfl step, sum_add_distrib, sum_range_sub (fun j => mean (d j) (v j)),
    ht, mean_zero, hd.1]
  simp [cmpReturn,sub_eq_add_neg]

lemma mean_const {S : Type} [Fintype S] {d : S → ℝ} (hd : Law d) (k : ℝ) :
    mean d (fun _ => k) = k := by
  rw [mean, ← sum_mul, hd.2, one_mul]

def mix_penalty_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (p f q : A → ℝ) (g : A) (t : ℝ), Law p → 0 ≤ t →
    (∀ a, f a ≤ f g) → t*(mean p q - q g) ≤ (∑ j, (q j - f j)^2) + t^2/2

theorem mix_penalty : mix_penalty_stmt := by
  intro A fa p f q g t hp ht h
  have key := mean_le p (t • (q - fun _ => q g)) _ hp
    (fun a => pair_penalty f q g a t ht (h a))
  rw [mean_smul,mean_sub,mean_const hp,mean_const hp] at key
  exact key

def errors {S A : Type} [Fintype S] [Fintype A] (m : Model S A)
    (r : Field S A) (v : ℕ → S → ℝ) (h : ℕ) (i : S) : ℝ :=
  ∑ a, (backed m r v h i a - trueFit m r v h i a)^2

def Recoverable {S A : Type} [Fintype S] (m : Model S A)
    (H : ℕ) (d : ℕ → S → ℝ) : Prop :=
  ∀ h < H, ∀ i, 0 < d h i → ∃ x, ImagePlan m H x ∧ 0 < occ m (policy m x) h i

def weighted_regret_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (H : ℕ)
    (d : ℕ → S → ℝ) (p r q : Field S A) (v : ℕ → S → ℝ) (t : ℝ), 0 ≤ t →
    Occupancy m H d p → Recoverable m H d → Calibrated m H →
    Executes m H r q → Follows m H (policy m q) r v →
    t*(cmpReturn H d p r - pay m H (policy m q) r) ≤
      (∑ h ∈ range H, mean (d h) (errors m r v h)) + H*(t^2/2)

theorem weighted_regret : weighted_regret_stmt := by
  intro S A fs fa m H d p r q v t ht hd hr hc he hv
  have hval : pay m H (policy m q) r = mean m.start (v 0) := by
    apply sub_eq_zero.mp
    rw [flow_telescope _ _ _ _ _ hv.1]
    apply sum_eq_zero
    intro h hh
    exact sub_eq_zero.mpr (congrArg (mean _) (hv.2 h (mem_range.mp hh)).symm)
  rw [hval,mixed_telescope _ _ _ _ _ _ hd hv.1, mul_sum]
  have step (h : ℕ) (hh : h ∈ range H) :
      t * mean (d h) (mix (p h) (backed m r v h) - v h) ≤
        mean (d h) (errors m r v h) + t^2/2 := by
    have hk := mem_range.mp hh
    have prob := hd.2.1 h hk
    have ub : mean (d h) (errors m r v h + fun _ => t^2/2) =
        mean (d h) (errors m r v h) + t^2/2 := by rw [mean_add,mean_const prob]
    rw [← ub, ← mean_smul]
    apply sum_le_sum
    intro i _
    rcases (prob.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    obtain ⟨x,hx,hpos⟩ := hr h hk i hi
    refine mul_le_mul_of_nonneg_left ?_ hi.le
    rw [hv.2 h hk]
    exact mix_penalty (p h i) _ _ (policy m q h i) t (hd.2.2.1 h hk i) ht
      (projected_greedy m H h x r q v hk hc he hv hx i hpos)
  refine (sum_le_sum step).trans_eq ?_
  simp [sum_add_distrib]

def local_transfer_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (H : ℕ)
    (d : ℕ → S → ℝ) (p r q : Field S A) (v : ℕ → S → ℝ) (e : ℝ), 0 < H →
    Occupancy m H d p → Recoverable m H d → Calibrated m H →
    Executes m H r q → Follows m H (policy m q) r v → 0 ≤ e →
    (∑ h ∈ range H, mean (d h) (errors m r v h)) ≤ H * (Fintype.card A : ℝ) * e →
    cmpReturn H d p r - pay m H (policy m q) r ≤ H * √(2*(Fintype.card A : ℝ)*e)

theorem local_transfer : local_transfer_stmt := by
  intro S A fs fa m H d p r q v e hH hd hr hc he hv hen hu
  let gap := cmpReturn H d p r - pay m H (policy m q) r
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr hH
  by_cases hn : gap ≤ 0
  · exact hn.trans (by positivity)
  have hpos := lt_of_not_ge hn
  have key := weighted_regret m H d p r q v (gap/H) (div_pos hpos hp).le hd hr hc he hv
  change gap/H * gap ≤ _ at key
  let a := (Fintype.card A : ℝ)
  have hu' : gap/H * gap ≤ H*a*e + H*((gap/H)^2/2) :=
    key.trans (add_le_add_right hu _)
  field_simp at hu'
  have root : (√(2*a*e))^2 = 2*a*e := Real.sq_sqrt (by unfold a; positivity)
  change gap ≤ H * √(2*a*e)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, root]
  nlinarith

/- A weighted threshold test forces a full partition space. -/
def sameRow {S : Type} (F : Submodule ℝ (S → ℝ)) (i j : S) : Prop :=
  ∀ f ∈ F, f i = f j

def masked {S : Type} (w : S → ℝ) (C : S → Prop) : S → ℝ :=
  fun i => if C i then w i else 0

def Cuts {S : Type} (F : Submodule ℝ (S → ℝ)) (w : S → ℝ) : Prop :=
  ∀ f ∈ F, ∀ t, masked w (fun j => t < f j) ∈ F

def cut_intersection_stmt : Prop :=
  ∀ {S : Type} (F : Submodule ℝ (S → ℝ)) (w : S → ℝ)
    (C D : S → Prop), (∀ i, 0 < w i) → w ∈ F → Cuts F w →
    masked w C ∈ F → masked w D ∈ F → masked w (fun i => C i ∧ D i) ∈ F

theorem cut_intersection : cut_intersection_stmt := by
  intro S F w C D hp hw hc hC hD
  have key := hc _ (F.sub_mem (F.add_mem hC hD) hw) 0
  convert key using 1
  funext i
  have hi := hp i
  by_cases ha : C i <;> by_cases hb : D i <;>
    simp [masked,ha,hb,hi,not_lt_of_ge hi.le]

lemma separate_cut {S : Type} (F : Submodule ℝ (S → ℝ)) (w : S → ℝ)
    (hw : w ∈ F) (hc : Cuts F w) (i j : S) (h : ¬ sameRow F i j) :
    ∃ C : S → Prop, C i ∧ ¬ C j ∧ masked w C ∈ F := by
  unfold sameRow at h
  push Not at h
  obtain ⟨f,hf,ne⟩ := h
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · refine ⟨fun k => ¬ f i < f k,lt_irrefl _,not_not.mpr hlt,?_⟩
    have same : masked w (fun k => ¬ f i < f k) = w - masked w (fun k => f i < f k) := by
      funext k
      by_cases hk : f i < f k <;> simp [masked,hk]
    rw [same]
    exact F.sub_mem hw (hc _ hf _)
  · exact ⟨fun k => f j < f k,hgt,lt_irrefl _,hc _ hf _⟩

def cell_mask_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (F : Submodule ℝ (S → ℝ)) (w : S → ℝ),
    (∀ i, 0 < w i) → w ∈ F → Cuts F w → ∀ i, masked w (sameRow F i) ∈ F

theorem cell_mask : cell_mask_stmt := by
  intro S fs F w hp hw hc i
  have restricted (U : Finset S) : ∃ C : S → Prop, C i ∧ masked w C ∈ F ∧
      ∀ j ∈ U, C j → sameRow F i j := by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => True,trivial,?_,by simp⟩
      simpa [show masked w (fun _ => True) = w by ext; simp [masked]] using hw
    | @insert j U _ ih =>
      obtain ⟨C,hi,hC,hU⟩ := ih
      by_cases hj : sameRow F i j
      · refine ⟨C,hi,hC,fun k hk hck => ?_⟩
        rcases mem_insert.mp hk with rfl | hk
        · exact hj
        · exact hU k hk hck
      obtain ⟨D,di,dj,hD⟩ := separate_cut F w hw hc i j hj
      refine ⟨fun k => C k ∧ D k,⟨hi,di⟩,cut_intersection F w C D hp hw hc hC hD,
        fun k hk hck => ?_⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact (dj hck.2).elim
      · exact hU k hk hck.1
  obtain ⟨C,hi,hC,hU⟩ := restricted univ
  have eq : C = sameRow F i := by
    funext j
    apply propext
    refine ⟨hU j (mem_univ j),fun h => ?_⟩
    by_contra hne
    have h0 := h _ hC
    simp [masked,hi,hne] at h0
    exact (hp i).ne' h0
  rw [← eq]
  exact hC

def full_partition_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (F : Submodule ℝ (S → ℝ)) (w : S → ℝ),
    (∀ i, 0 < w i) → w ∈ F → Cuts F w →
    ∀ f, f ∈ F ↔ ∀ i j, sameRow F i j → f i = f j

theorem full_partition : full_partition_stmt := by
  intro S fs F w hp hw hc f
  refine ⟨fun hf i j h => h f hf,fun hf => ?_⟩
  have approx (U : Finset S) : ∃ g ∈ F, ∀ i ∈ U, g i = f i := by
    induction U using Finset.induction_on with
    | empty => exact ⟨0,F.zero_mem,by simp⟩
    | @insert i U _ ih =>
      obtain ⟨g,hg,he⟩ := ih
      let u := (f i - g i)/w i
      let k := g + u • masked w (sameRow F i)
      have hi : k i = f i := by
        have self : sameRow F i i := fun _ _ => rfl
        simp [k,u,masked,self,div_mul_cancel₀ _ (hp i).ne']
      have hk := F.add_mem hg (F.smul_mem u (cell_mask F w hp hw hc i))
      refine ⟨k,hk,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact hi
      by_cases eq : sameRow F i j
      · exact (eq k hk).symm.trans (hi.trans (hf i j eq))
      · simp [k,masked,eq,he j hj]
  obtain ⟨g,hg,he⟩ := approx univ
  rwa [← show g = f from funext (fun i => he i (mem_univ _))]

def common_cells_stmt : Prop :=
  ∀ {S : Type} (F G : Submodule ℝ (S → ℝ)) (w : S → ℝ),
    (∀ i, 0 < w i) → (∀ f ∈ G, ∀ t, masked w (fun k => t < f k) ∈ F) →
    ∀ i j, sameRow F i j → sameRow G i j

theorem common_cells : common_cells_stmt := by
  intro S F G w hp hc i j he f hf
  by_contra h
  rcases lt_or_gt_of_ne h with h' | h'
  · have eq := he _ (hc _ hf (f i))
    simp [masked,h'] at eq
    linarith [hp j]
  · have eq := he _ (hc _ hf (f j))
    simp [masked,h'] at eq
    linarith [hp i]

def conditional_weights_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (d μ : S → ℝ) (C : Finset S),
    (∀ i, 0 < μ i) → 0 < ∑ i ∈ C, d i → 0 < ∑ i ∈ C, μ i →
    ((∀ i ∈ C, ∀ j ∈ C, d i / μ i = d j / μ j) ↔
     (∀ i ∈ C, d i / (∑ j ∈ C, d j) = μ i / (∑ j ∈ C, μ j)))

theorem conditional_weights : conditional_weights_stmt := by
  intro S fs d μ C hp hd hm
  constructor
  · intro h i hi
    rw [div_eq_div_iff hd.ne' hm.ne',mul_sum,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [mul_comm (μ i)]
    exact (div_eq_div_iff (hp i).ne' (hp j).ne').mp (h i hi j hj)
  · intro h i hi j hj
    have eq (k : S) (hk : k ∈ C) : d k / μ k = (∑ u ∈ C, d u)/(∑ u ∈ C, μ u) := by
      rw [div_eq_div_iff (hp k).ne' hm.ne',mul_comm _ (μ k)]
      exact (div_eq_div_iff hd.ne' hm.ne').mp (h k hk)
    rw [eq i hi,eq j hj]

def normal_test_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (F : Submodule ℝ (S → ℝ)) (μ d : S → ℝ)
    (P : (S → ℝ) → (S → ℝ)), (∀ i, 0 < μ i) → (∀ x, P x ∈ F) →
    (∀ x y, y ∈ F → mean μ (fun i => y i * (x i - P x i)) = 0) →
    ((∀ x, mean d (P x) = mean d x) ↔ (fun i => d i / μ i) ∈ F)

theorem normal_test : normal_test_stmt := by
  intro S fs F μ d P hp him hn
  let w := fun i => d i / μ i
  have eq (x : S → ℝ) :
      mean μ (fun i => w i * (x i-P x i)) = mean d x - mean d (P x) := by
    rw [← mean_sub]
    apply sum_congr rfl
    intro i _
    simp only [w,Pi.sub_apply,← mul_assoc,mul_div_cancel₀ _ (hp i).ne']
  constructor
  · intro h
    have z : mean μ (fun i => (w i-P w i)^2) = 0 := by
      have v : (fun i => (w i-P w i)^2) = (fun i => w i * (w i-P w i)) -
          (fun i => P w i * (w i-P w i)) := by
        funext i
        simp only [Pi.sub_apply]
        ring
      rw [v,mean_sub,eq,hn _ _ (him w),h,sub_self,sub_zero]
    have e : w = P w := by
      funext i
      have he := (sum_eq_zero_iff_of_nonneg
        (s:=univ) (f:=fun j => μ j * (w j-P w j)^2)
        (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))).mp z i (mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hp i).ne'))
    change w ∈ F
    rw [e]
    exact him w
  · intro hw x
    exact (sub_eq_zero.mp ((eq x).symm.trans (hn x w hw))).symm

def projection_defect_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (P : (S → ℝ) → (S → ℝ)) (d v z : S → ℝ),
    P z = 0 → (∀ x, mean v (P x) = mean v x) → (∀ i, |z i| ≤ 1) →
    mean d z ≤ ∑ i, |d i-v i|

theorem projection_defect : projection_defect_stmt := by
  intro S fs P d v z hp hv hz
  have he : mean v z = 0 := by rw [← hv z,hp,mean_zero]
  rw [← sub_zero (mean d z),← he,mean,mean,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz i)

/- A three-coordinate, time-blocked counterexample. -/
def badRisk (w : ℝ) : ℝ := (1-w)^2 / 5 + 4/5 * (w/4)^2

def right_regression_stmt : Prop :=
  (∀ w : ℝ, badRisk w = badRisk (4/5) + (w-4/5)^2/4) ∧
  (1/5:ℝ) + 4/5/4 = 2/5 ∧ (2/5:ℝ)*(4/5) = 8/25

theorem right_regression : right_regression_stmt := by
  refine ⟨fun w => ?_, by norm_num, by norm_num⟩
  unfold badRisk
  ring

def uniform_obstruction_stmt : Prop :=
  (∀ w : ℝ, 1/5 ≤ max |1-w| |w/4|) ∧ max |1-(4/5:ℝ)| |(4/5:ℝ)/4| = 1/5

theorem uniform_obstruction : uniform_obstruction_stmt := by
  refine ⟨fun w => ?_,by norm_num⟩
  rcases le_total w (4/5) with h | h
  · exact le_max_of_le_left ((show (1:ℝ)/5 ≤ 1-w by linarith).trans (le_abs_self _))
  · exact le_max_of_le_right ((show (1:ℝ)/5 ≤ w/4 by linarith).trans (le_abs_self _))

def wrong_discounted_choice_stmt : Prop :=
  ∀ γ : ℝ, 19/20 ≤ γ → γ ≤ 1 → γ*(1/5) < 1/4 ∧ 1/4 < γ*(8/25)

theorem wrong_discounted_choice : wrong_discounted_choice_stmt := by
  intro γ hl hu
  constructor <;> linarith

def ball_fit_stmt : Prop :=
  ∀ a b u v R : ℝ, 0 ≤ a → 0 ≤ b → |u| ≤ R → |v| ≤ R →
    ∃ w : ℝ, |w| ≤ 4*R ∧
      ∀ y, a*(u-w)^2 + b*(v-w/4)^2 ≤ a*(u-y)^2 + b*(v-y/4)^2

theorem ball_fit : ball_fit_stmt := by
  intro a b u v R ha hb hu hv
  have hp := (abs_nonneg _).trans hu
  rcases (show 0 ≤ 16*a+b by positivity).eq_or_lt with h|h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    exact ⟨0,by simp; linarith, by simp [h1,h2]⟩
  let w := (16*a*u + 4*b*v)/(16*a+b)
  have eq : (16*a+b)*w = 16*a*u+4*b*v := mul_div_cancel₀ _ h.ne'
  refine ⟨w,?_,fun y => ?_⟩
  · rw [abs_le]
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    obtain ⟨hl',hr'⟩ := abs_le.mp hv
    constructor <;> apply le_of_mul_le_mul_left _ h <;> rw [eq] <;> nlinarith
  · have id : a*(u-y)^2 + b*(v-y/4)^2 - (a*(u-w)^2 + b*(v-w/4)^2) =
        (16*a+b)*(y-w)^2/16 := by
      linear_combination (y-w)/8 * eq
    exact sub_nonneg.mp (id.symm ▸ (by positivity : 0 ≤ (16*a+b)*(y-w)^2/16))

def ridgeRight (n a : ℝ) := n*a/(1+n*((1+15*a)/16))
def freqFit (n a H u : ℝ) :=
  a * min H (ridgeRight n a+u) + (1-a) * min H ((ridgeRight n a+u)/4)
def indexR (n a H u z : ℝ) := min H (n/(n+1)*freqFit n a H u + z)

def ridge_window_stmt : Prop :=
  ∀ n a : ℝ, 0 ≤ n → 0 ≤ a → a ≤ 1 →
    0 ≤ ridgeRight n a ∧ ridgeRight n a ≤ 1 ∧
      (1000 ≤ n → 19/100 ≤ a → 78/100 ≤ ridgeRight n a)

theorem ridge_window : ridge_window_stmt := by
  intro n a hn ha hu
  have h : 0 < 1+n*((1+15*a)/16) := by positivity
  unfold ridgeRight
  refine ⟨by positivity, (div_le_iff₀ h).mpr (by nlinarith),fun hi hj =>
    (le_div_iff₀ h).mpr ?_⟩
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hj)]

def fitted_floor_stmt : Prop :=
  ∀ n a H u : ℝ, 0 ≤ n → 0 ≤ a → a ≤ 1 → 1 ≤ H → 0 ≤ u →
    ((1+3*a)/4) * ridgeRight n a ≤ freqFit n a H u

theorem fitted_floor : fitted_floor_stmt := by
  intro n a H u hn ha hu hH hb
  obtain ⟨_,hor,_⟩ := ridge_window n a hn ha hu
  have high := mul_le_mul_of_nonneg_left (le_min (hor.trans hH)
    (le_add_of_nonneg_right hb)) ha
  have low := mul_le_mul_of_nonneg_left
    (show ridgeRight n a/4 ≤ min H ((ridgeRight n a+u)/4) by
      apply le_min <;> linarith) (sub_nonneg.mpr hu)
  unfold freqFit
  linarith

def uncovered_right_stmt : Prop :=
  ∀ n a H u z : ℝ, 0 ≤ n → 0 ≤ a → a ≤ 1 → 1 ≤ H → 0 ≤ u →
    29/100 ≤ z → 29/100 ≤ indexR n a H u z

theorem uncovered_right : uncovered_right_stmt := by
  intro n a H u z hn ha hu hH hb hz
  have h := (ridge_window n a hn ha hu).1
  have hf := (show 0 ≤ (1+3*a)/4 * ridgeRight n a by positivity).trans
    (fitted_floor n a H u hn ha hu hH hb)
  exact le_min (by linarith) (hz.trans (le_add_of_nonneg_left (by positivity)))

def persistent_right_stmt : Prop :=
  ∀ n a H u z : ℝ, 1000 ≤ n → 19/100 ≤ a → a ≤ 1 → 1 ≤ H → 0 ≤ u →
    0 ≤ z → 30/100 < indexR n a H u z

theorem persistent_right : persistent_right_stmt := by
  intro n a H u z hn ha hu hH hb hz
  have hn' : 0 ≤ n := by linarith
  have ha' : 0 ≤ a := by linarith
  have hr := (ridge_window n a hn' ha' hu).2.2 hn ha
  have hf : (157/400)*(78/100) ≤ freqFit n a H u :=
    (mul_le_mul (by linarith) hr (by norm_num) (by positivity)).trans
      (fitted_floor n a H u hn' ha' hu hH hb)
  have ht : (1000:ℝ)/1001 ≤ n/(n+1) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  apply lt_min (by linarith)
  linarith [mul_le_mul ht hf (by norm_num) (by positivity)]

def bonus_floor_stmt : Prop :=
  ∀ β n b : ℝ, 0 ≤ n → n ≤ b → (29/100)*√(1+b) ≤ β →
    29/100 ≤ β/√(1+n)

theorem bonus_floor : bonus_floor_stmt := by
  intro β n b hn h hβ
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : 1+n ≤ 1+b))
      (by norm_num)).trans hβ)

def leftScores (m H z : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => min H (m/(m+1)*leftScores m H z k + z)

def indexL (m H z : ℝ) (k : ℕ) :=
  min H (m/(m+1)*(1/4+leftScores m H z k) + z)

def left_chain_stmt : Prop :=
  ∀ (m H z : ℝ) (k : ℕ), 0 ≤ m → 0 ≤ z →
    indexL m H z k ≤ 1/4 + (k+1:ℝ)*z

theorem left_chain : left_chain_stmt := by
  intro m H z k hm hz
  have hr : m/(m+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : leftScores m H z k ≤ (k:ℝ)*z := by
    induction k with
    | zero => simp [leftScores]
    | succ k ih =>
      rw [leftScores]
      apply (min_le_right _ _).trans
      push_cast
      linarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ m/(m+1)),
        mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (k:ℝ)*z)]
  apply (min_le_right _ _).trans
  linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ m/(m+1)),
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1/4+(k:ℝ)*z)]

def covered_left_stmt : Prop :=
  ∀ (m H β : ℝ) (k : ℕ), 0 ≤ m → 0 ≤ β → (k:ℝ)+1 ≤ H →
    (40*H*β)^2 ≤ m → indexL m H (β/√(1+m)) k ≤ 275/1000

theorem covered_left : covered_left_stmt := by
  intro m H β k hm hb hk hc
  apply (left_chain _ _ _ k hm (by positivity)).trans
  have h : 40*H*β ≤ √(1+m) :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; linarith) (by positivity)
  rw [← mul_div_assoc]
  have ht : ((k:ℝ)+1)*β/√(1+m) ≤ 1/40 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

def Rucb (n a H β u : ℝ) := indexR n a H u (β/√(1+n))
def Lucb (m H β : ℝ) (k : ℕ) := indexL m H (β/√(1+m)) k

def right_separation_stmt : Prop :=
  ∀ (m n a H β u b : ℝ) (k : ℕ), 0 ≤ m → 0 ≤ n →
    0 ≤ a → a ≤ 1 → 0 ≤ u → 1000 ≤ b → (b ≤ n → 19/100 ≤ a) →
    (k:ℝ)+1 ≤ H → 0 ≤ β → 29/100*√(1+b) ≤ β →
    (40*H*β)^2 ≤ m → Lucb m H β k < Rucb n a H β u

theorem right_separation : right_separation_stmt := by
  intro m n a H β u b k hm hn ha hu hpu hb hfreq hk hp hs hc
  have hH : 1 ≤ H := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hl := covered_left m H β k hm hp hk hc
  unfold Lucb Rucb
  rcases le_total n b with h|h
  · linarith [uncovered_right n a H u _ hn ha hu hH hpu (bonus_floor _ _ _ hn h hs)]
  · linarith [persistent_right n a H u (β/√(1+n)) (hb.trans h)
      (hfreq h) hu hH hpu (by positivity)]

def OnlineRun (m n : ℕ → ℕ) (a u : ℕ → ℝ) (k K : ℕ) (H β b : ℝ) : Prop :=
  m 0 = 0 ∧ (∀ i ≤ K, m i+n i=i) ∧ ∀ i < K,
    0 ≤ a i ∧ a i ≤ 1 ∧ 0 ≤ u i ∧ (b ≤ n i → 19/100 ≤ a i) ∧
    (m (i+1) = m i ∨
     (m (i+1) = m i + 1 ∧ Rucb (n i) (a i) H β (u i) ≤ Lucb (m i) H β k))

def online_count_stmt : Prop :=
  ∀ (m n : ℕ → ℕ) (a u : ℕ → ℝ) (k K cap : ℕ) (H β b : ℝ),
    OnlineRun m n a u k K H β b → 1000 ≤ b → (k:ℝ)+1 ≤ H →
    0 ≤ β → 29/100*√(1+b) ≤ β → (40*H*β)^2 ≤ cap →
    m K ≤ cap ∧ ((K:ℝ)-cap)/20 ≤ (n K:ℝ)*(1/4-1/5)

theorem online_count : online_count_stmt := by
  intro m n a u k K cap H β b run hb hk hp hs hc
  have bound (j : ℕ) (hj : j ≤ K) : m j ≤ cap := by
    induction j with
    | zero => rw [run.1]; exact Nat.zero_le _
    | succ j ih =>
      have prev := ih (Nat.le_of_succ_le hj)
      obtain ⟨ha,ha',hu,hf,hd⟩ := run.2.2 j hj
      rcases hd with he | ⟨he,hr⟩
      · rw [he]; exact prev
      · have hm : m j < cap := by
          by_contra! h
          have hm' : (cap:ℝ) ≤ m j := by exact_mod_cast h
          exact (not_lt_of_ge hr) (right_separation _ _ _ _ _ _ _ k
            (by positivity) (by positivity) ha ha' hu hb hf hk hp hs (hc.trans hm'))
        rw [he]
        exact hm
  have ht : (m K:ℝ)+n K=K := by exact_mod_cast run.2.1 K le_rfl
  have hm : (m K:ℝ) ≤ cap := by exact_mod_cast bound K le_rfl
  exact ⟨bound K le_rfl,by linarith⟩

def refit_failure_stmt : Prop :=
  ∀ (m n a H : ℝ) (k : ℕ), 0 ≤ m → 1000 ≤ n →
    19/100 ≤ a → a ≤ 1 → 1 ≤ H → indexL m H 0 k < indexR n a H 0 0

theorem refit_failure : refit_failure_stmt := by
  intro m n a H k hm hn ha hu hH
  have hl := left_chain m H 0 k hm le_rfl
  linarith [persistent_right n a H 0 0 hn ha hu hH le_rfl le_rfl]

def forward_q_stmt : Prop :=
  ∀ w j : ℝ, 1 ≤ j → 0 ≤ w → w ≤ 1 →
    let hi := w + (1-w)/j
    let lo := w - w/(16*j)
    0 ≤ hi ∧ hi ≤ 1 ∧ 0 ≤ lo ∧ lo ≤ 1 ∧
    hi/5 + 4*lo/5 - 4/5 = (1-1/(4*j))*(w-4/5)

theorem forward_q : forward_q_stmt := by
  intro w j hj hl hu
  have hp : 0 < j := by linarith
  dsimp only
  refine ⟨by exact add_nonneg hl (div_nonneg (sub_nonneg.mpr hu) hp.le),?_,?_,?_,?_⟩
  · rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith
  · rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith
  · exact (sub_le_self _ (by positivity)).trans hu
  · field_simp
    ring

def completion_action_stmt : Prop :=
  ∀ l r g : ℝ, 1/2 ≤ r → l ≤ 3/8 → max l r-g < 1/8 → g=l ∨ g=r → g=r

theorem completion_action : completion_action_stmt := by
  intro l r g hr hl hg h
  rcases h with he|he
  · linarith [le_max_right l r]
  · exact he

def tree_pay_stmt : Prop :=
  ∀ {W : Type} [Fintype W] (L : ℕ)
    (p base cost : W → ℝ) (alt seen : (Fin L → Bool) → W → ℝ) (δ : ℝ),
    Law p → (∀ w, (∑ i, seen i w) ≤ cost w) →
    (∀ i w, 0 ≤ seen i w ∧ (alt i w = base w ∨ seen i w = 1)) →
    (∀ i w, alt i w ≤ 1) → (∀ w, 0 ≤ base w) →
    (∀ i, 1-δ ≤ mean p (alt i)) →
    (2:ℝ)^L*(1-δ-mean p base) ≤ mean p cost

theorem tree_pay : tree_pay_stmt := by
  intro W fw L p base cost alt seen δ hp hc hd ha hb hu
  have hit (i : Fin L → Bool) : 1-δ-mean p base ≤ mean p (seen i) := by
    have h : mean p (alt i) ≤ mean p (seen i + base) := by
      refine mean_le _ _ _ hp ?_
      intro w
      rw [Pi.add_apply]
      rcases hd i w with ⟨hn,he|he⟩
      · linarith
      · linarith [ha i w,hb w]
    rw [mean_add] at h
    linarith [hu i]
  have key := sum_le_sum (s:=univ) (fun i _ => hit i)
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at key
  refine key.trans ?_
  unfold mean
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hc w) (hp.1 w)

def tree_barrier_stmt : Prop :=
  ∀ (L : ℕ) (δ b T : ℝ), b ≤ δ → (2:ℝ)^L*(1-δ-b) ≤ T →
    (1-2*δ)*2^L ≤ T ∧ 1-δ-T/2^L ≤ b

theorem tree_barrier : tree_barrier_stmt := by
  intro L δ b T hb h
  constructor
  · rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h
  · rw [sub_le_comm,le_div_iff₀ (by positivity),mul_comm]
    exact h

def policy_update_stmt : Prop :=
  ∀ l r s z η e : ℝ, 0 < e → 1/20 ≤ l-r → |s-l| ≤ 1/100 → |z-r| ≤ 1/100 →
    0 ≤ η → (100/3) * Real.log (4/e) ≤ η →
    1/(1 + Real.exp (η*(s-z))) ≤ e/4

theorem policy_update : policy_update_stmt := by
  intro l r s z η e hp hg hs hz hη ht
  have hd : 3/100 ≤ s-z := by linarith [(abs_le.mp hs).1,(abs_le.mp hz).2]
  have hlog : Real.log (4/e) ≤ η*(s-z) := by nlinarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity),div_le_iff₀ hp] at he
  rw [div_le_iff₀ (by positivity)]
  nlinarith

def radius_counterexample_stmt : Prop :=
  ∀ u v : ℝ, u^2+v^2 ≤ 1 → (1-u)^2 ≤ 0 → (1-v)^2 = 1

theorem radius_counterexample : radius_counterexample_stmt := by
  intro u v hb hu
  have e := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _)))
  have h : v = 0 := by nlinarith [sq_nonneg v]
  rw [h]
  norm_num

/- Dual propagation in empirical Bellman equations. -/
def propagate {I : Type} [Fintype I] (P : Score I I) (w : I → ℝ) (j : I) : ℝ :=
  ∑ i, P i j * w i

def backward_dual_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Score I I) (w y : I → ℝ),
    mean w (fun i => mean (P i) y) = mean (propagate P w) y

theorem backward_dual : backward_dual_stmt := by
  intro I fi P w y
  simp only [mean,propagate,sum_mul,mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

def pooled {I : Type} [Fintype I] (P : Score I I) (y : I → ℝ) : I → ℝ :=
  fun i => mean (P i) y

def stochastic {I : Type} [Fintype I] (P : Score I I) : Prop :=
  ∀ i, Law (P i)

def nonexpanding {I : Type} [Fintype I] (P : Score I I) : Prop :=
  ∀ w, ∑ i, (propagate P w i)^2 ≤ ∑ i, (w i)^2

def second_mean_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p x : I → ℝ), Law p → (mean p x)^2 ≤ mean p (fun i => x i^2)

theorem second_mean : second_mean_stmt := by
  intro I fi p x hp
  have h : 0 ≤ mean p (fun i => (x i-mean p x)^2) :=
    sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)
  have e : (fun i => (x i-mean p x)^2) =
      (fun i => x i^2) - (2*mean p x) • x + (fun _ => (mean p x)^2) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e,mean_add,mean_sub,mean_smul,mean_const hp] at h
  linarith

def pooling_norm_iff_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : Score I I), stochastic P →
    (nonexpanding P ↔ ∀ j, (∑ i, P i j) = 1)

theorem pooling_norm_iff : pooling_norm_iff_stmt := by
  intro I fi P hp
  constructor
  · intro h
    have key := h (fun _ => 1)
    simp only [propagate,mul_one,one_pow] at key
    let c := fun j => ∑ i, P i j
    have total : (∑ j, c j) = ∑ _ : I, (1:ℝ) := by
      unfold c
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (hp i).2
    have zero : ∑ j, (c j - 1)^2 = 0 := by
      apply le_antisymm _ (sum_nonneg fun _ _ => sq_nonneg _)
      simp_rw [sub_sq,one_pow,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,total]
      change ∑ j, c j ^ 2 ≤ ∑ _ : I, (1:ℝ) at key
      linarith
    intro j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero j (mem_univ _)))
  · intro h w
    have step (j : I) : (propagate P w j)^2 ≤ ∑ i, P i j * w i ^ 2 :=
      second_mean (fun i => P i j) w ⟨fun i => (hp i).1 j,h j⟩
    apply (sum_le_sum (s:=univ) (fun j _ => step j)).trans_eq
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,(hp i).2,one_mul]

def support_iff_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] (P : Score I I) (s : I → S), stochastic P →
    ((∀ f : S → ℝ, pooled P (f ∘ s) = f ∘ s) ↔
      ∀ i j, s i ≠ s j → P i j = 0)

theorem support_iff : support_iff_stmt := by
  intro I S fi P s hp
  constructor
  · intro h i j hij
    let f := fun k => if k = s j then (1:ℝ) else 0
    have he : mean (P i) (f ∘ s) = 0 := by
      change pooled P _ i = _
      rw [h]
      simp [f,hij]
    have hpos (k : I) (_ : k ∈ univ) : 0 ≤ P i k * (f ∘ s) k :=
      mul_nonneg ((hp i).1 k) (by simp [f]; split <;> norm_num)
    simpa [f] using (sum_eq_zero_iff_of_nonneg hpos).mp he j (mem_univ _)
  · intro h f
    funext i
    change mean (P i) (f ∘ s) = f (s i)
    calc
      _ = mean (P i) (fun _ => f (s i)) := by
        apply sum_congr rfl
        intro j _
        by_cases he : s i = s j
        · simp [he]
        · simp [h i j he]
      _ = _ := mean_const (hp i) _

def defect {I : Type} [Fintype I] (w : ℕ → I → ℝ) (k : ℕ) (v : I → ℝ) :=
  mean (w (k+1)) v - mean (w k) v

def moment_iff_stmt : Prop :=
  ∀ {I S : Type} [Fintype I] [Fintype S] (w : ℕ → I → ℝ) (s : ℕ → I → S)
    (γ : ℝ) (n : ℕ), 0 < γ →
    ((∀ f : ℕ → S → ℝ, ∑ k ∈ range n, γ^(k+1) * defect w k (f k ∘ s k) = 0) ↔
     (∀ k < n, ∀ j, defect w k (fun i => if s k i=j then 1 else 0) = 0))

theorem moment_iff : moment_iff_stmt := by
  intro I S fi fs w s γ n hp
  constructor
  · intro h k hk j
    have key := h (fun l t => if l=k ∧ t=j then 1 else 0)
    rw [sum_eq_single_of_mem k (mem_range.mpr hk)] at key
    · simpa [Function.comp_def] using
        (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hp.ne')
    · intro l _ hl
      simp [hl,defect,mean]
  · intro h f
    apply sum_eq_zero
    intro k hk
    have em (x : I → ℝ) :
        mean x (f k ∘ s k) = ∑ j, f k j * mean x (fun i => if s k i = j then 1 else 0) := by
      simp only [mean,mul_sum]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i =>
        f k j * (x i * (if s k i = j then 1 else 0)))]
      exact sum_congr rfl fun i _ => by simp [mul_ite,mul_comm]
    unfold defect
    rw [em,em,← sum_sub_distrib]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro j _
    rw [← mul_sub]
    exact mul_eq_zero_of_right _ (h k (mem_range.mp hk) j)

def pooling_identity_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : ℕ → Score I I) (w r y v : ℕ → I → ℝ)
    (γ : ℝ) (n : ℕ), y n = 0 → v n = 0 →
    (∀ k < n, y k = r k + γ • pooled (P k) (y (k+1))) →
    (∀ k < n, w (k+1) = propagate (P k) (w k)) →
    mean (w 0) (y 0 - v 0) =
      (∑ k ∈ range n, γ^k * mean (w k) (r k + γ • v (k+1) - v k)) +
      ∑ k ∈ range n, γ^(k+1)*defect w k (v (k+1))

theorem pooling_identity : pooling_identity_stmt := by
  intro I fi P w r y v γ n hy hv he hw
  let f := fun k : ℕ => γ^k * mean (w k) (y k-v k)
  have step (k : ℕ) (hk : k ∈ range n) :
      γ^k * mean (w k) (r k + γ • v (k+1) - v k) + γ^(k+1)*defect w k (v (k+1)) =
        f k - f (k+1) := by
    have h := mem_range.mp hk
    have hl : mean (w k) (pooled (P k) (y (k+1))) =
        mean (w (k+1)) (y (k+1)) := by
      rw [hw k h]
      exact backward_dual _ _ _
    unfold f defect
    rw [he k h]
    simp only [mean_sub,mean_add,mean_smul,pow_succ,hl]
    ring
  rw [← sum_add_distrib,sum_congr rfl step,sum_range_sub' f n]
  simp [f,hy,hv,mean_zero]

def same_run_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : ℕ → Score I I) (w : I → ℝ) (r y : ℕ → I → ℝ)
    (n : ℕ), y n = 0 → (∀ k < n, y k = r k + pooled (P k) (y (k+1))) →
    (∀ k < n, propagate (P k) w = w) →
    mean w (y 0) = ∑ k ∈ range n, mean w (r k)

theorem same_run : same_run_stmt := by
  intro I fi P w r y n hy hh hw
  have key := pooling_identity P (fun _ => w) r y (fun _ => 0) 1 n hy rfl
    (fun k hk => by simpa using hh k hk) (fun k hk => (hw k hk).symm)
  simpa [defect] using key

def fits_coincide_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (x y u v : I → ℝ), mean u x = mean u y → mean v x = mean v y →
    (∑ i, (u i-x i)^2) - (∑ i, (v i-x i)^2) =
    (∑ i, (u i-y i)^2) - (∑ i, (v i-y i)^2)

theorem fits_coincide : fits_coincide_stmt := by
  intro I fi x y u v hu hv
  unfold mean at hu hv
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  rw [hu,hv]
  ring

def changed_fits_stmt : Prop :=
  ∀ γ : ℝ, 0 < γ →
    let P := fun _ _ : Fin 2 => (1:ℝ)/2
    let y := fun i : Fin 2 => if i = 0 then (0:ℝ) else 1
    γ * pooled P y 0 ≠ γ * y 0 ∧ γ * pooled P y 1 ≠ γ * y 1

theorem changed_fits : changed_fits_stmt := by
  intro γ hp
  simp [pooled,mean,Fin.sum_univ_two]
  constructor <;> linarith

/- Rank-one and batch identities adapted from FRL-777. Here we use them for
the two different matrices, empirical and predictable, of the cover. -/
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def outer {d : ℕ} (u v : Vec d) : Mat d := Matrix.vecMulVec u v

lemma one_row :
  ∀ {d : ℕ} (i : Fin d) (v : Vec d), Matrix.det ((1 : Mat d).updateRow i v) = v i := by
  intro d i v
  have h : (∑ j, v j • (1 : Mat d) j) = v := by
    ext k
    simp [sum_apply, Matrix.one_apply]
  simpa only [h, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Mat d) i v

lemma changed_row :
  ∀ {d : ℕ} (i : Fin d) (u v : Vec d),
    Matrix.det ((1 + outer u v).updateRow i v) = v i := by
  intro d i u v
  refine Eq.trans ?_ (one_row i v)
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j=i then 0 else u j)
    i (by simp) ?_
  intro j k
  by_cases hj : j=i <;> simp +contextual [Matrix.updateRow_apply, hj, outer, Matrix.vecMulVec_apply]

lemma rank_increment :
  ∀ {d : ℕ} (u v : Vec d), Matrix.det (1 + outer u v) = 1 + u ⬝ᵥ v := by
  intro d u v
  let a (s : Finset (Fin d)) := fun j => if j ∈ s then u j else 0
  have h (s : Finset (Fin d)) :
      Matrix.det (1 + outer (a s) v) = 1 + ∑ j ∈ s, u j * v j := by
    induction s using Finset.induction_on with
    | empty =>
      have he : outer (a ∅) v = 0 := by ext; simp [a,outer, Matrix.vecMulVec_apply]
      rw [he, add_zero, Matrix.det_one, sum_empty, add_zero]
    | @insert i s hi ih =>
      let M := 1 + outer (a s) v
      have he : 1 + outer (a (insert i s)) v = M.updateRow i (M i + u i • v) := by
        ext j k
        by_cases hj : j = i
        · simp [Matrix.updateRow_apply, M, a, hj, hi, outer, Matrix.vecMulVec_apply]
        simp [Matrix.updateRow_apply, M, a, hj, outer, Matrix.vecMulVec_apply]
      rw [he, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
        sum_insert hi]
      unfold M
      rw [changed_row, ih]
      ring
  have ha : a univ = u := by ext; simp [a]
  simpa only [ha,dotProduct] using h univ

def bump {d : ℕ} (M : Mat d) (u : Vec d) := M + outer u u
def bil {d : ℕ} (M : Mat d) (u v : Vec d) := u ⬝ᵥ M.mulVec v
def quad {d : ℕ} (M : Mat d) (u : Vec d) : ℝ := bil M u u
def lev {d : ℕ} (M : Mat d) (u : Vec d) : ℝ := quad M⁻¹ u
def regular {d : ℕ} (M : Mat d) : Prop :=
  0 < M.det ∧ (∀ u v, bil M u v = bil M v u) ∧ (∀ u, u ⬝ᵥ u ≤ quad M u)

lemma solve_step :
  ∀ {d : ℕ} {M : Mat d}, 0 < M.det → ∀ u, M.mulVec (M⁻¹.mulVec u) = u := by
  intro d M h u
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.ne'),
    Matrix.one_mulVec]

lemma determinant_step :
  ∀ {d : ℕ} {M : Mat d}, 0 < M.det → ∀ u, (bump M u).det = M.det * (1 + lev M u) := by
  intro d M hp u
  have hz : bump M u = M * (1 + outer (M⁻¹.mulVec u) u) := by
    rw [mul_add, mul_one]
    unfold bump outer
    rw [Matrix.mul_vecMulVec, solve_step hp]
  rw [hz, Matrix.det_mul, rank_increment, dotProduct_comm]
  rfl

lemma norm2_nonneg {d : ℕ} (x : Vec d) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma quadratic_pos {d : ℕ} {M : Mat d} (h : regular M) (x : Vec d) :
    0 ≤ quad M x := (norm2_nonneg x).trans (h.2.2 x)

lemma inverse_energy :
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ u, quad M (M⁻¹.mulVec u) = lev M u ∧ 0 ≤ lev M u := by
  intro d M h u
  have he : quad M (M⁻¹.mulVec u) = lev M u := by
    unfold quad bil
    rw [solve_step h.1, dotProduct_comm]
    rfl
  exact ⟨he, (quadratic_pos h _).trans_eq he⟩

lemma bump_energy :
  ∀ {d : ℕ} (M : Mat d) (u v w : Vec d),
    bil (bump M u) v w = bil M v w + (v ⬝ᵥ u)*(w ⬝ᵥ u) := by
  intro d M u v w
  unfold bil bump outer
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.vecMulVec_mulVec]
  congr 1
  rw [dotProduct_comm w, dotProduct_smul]
  rfl

lemma identity_regular :
  ∀ d, regular (1 : Mat d) := by
  intro d
  refine ⟨by rw [Matrix.det_one]; norm_num, fun u v => ?_,fun u => ?_⟩
  · simp only [bil, Matrix.one_mulVec, dotProduct_comm u v]
  simp only [quad, bil, Matrix.one_mulVec, le_refl]

lemma regular_update :
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ u, regular (bump M u) := by
  intro d M h u
  refine ⟨?_,fun v w => ?_,fun v => ?_⟩
  · rw [determinant_step h.1]
    exact mul_pos h.1 (by linarith [(inverse_energy h u).2])
  · rw [bump_energy, bump_energy, h.2.1 v w, mul_comm (v ⬝ᵥ u)]
  exact (h.2.2 v).trans ((le_add_of_nonneg_right (mul_self_nonneg _)).trans_eq
    (bump_energy M u v v).symm)

lemma quad_expand :
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ (u v : Vec d) (t : ℝ),
    quad M (u - t • v) = quad M u - 2*t*bil M u v + t^2*quad M v := by
  intro d M h u v t
  have e := h.2.1 v u
  unfold quad bil at *
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, dotProduct_sub, dotProduct_smul, e]
  simp only [smul_eq_mul]
  ring

lemma leverage_variational :
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ (u v : Vec d) (t : ℝ),
    2*t*(v ⬝ᵥ u) ≤ lev M u + t^2*quad M v := by
  intro d M h u v t
  have g := quadratic_pos h (M⁻¹.mulVec u - t • v)
  rw [quad_expand h, (inverse_energy h u).1, h.2.1] at g
  have he : bil M v (M⁻¹.mulVec u) = v ⬝ᵥ u := by
    unfold bil
    rw [solve_step h.1]
  rw [he] at g
  linarith

lemma ellipsoid_test :
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ (u v : Vec d), (v ⬝ᵥ u)^2 ≤ quad M v * lev M u := by
  intro d M h u v
  rcases (quadratic_pos h v).eq_or_lt with he|hp
  · have hz : v = 0 := by
      ext i
      have hi := single_le_sum (f := fun j => v j*v j) (fun j _ => mul_self_nonneg _)
        (mem_univ i)
      have hv : v i*v i ≤ 0 := (hi.trans (h.2.2 v)).trans_eq he.symm
      simp only [Pi.zero_apply]
      nlinarith
    rw [← he, hz, zero_dotProduct, zero_mul, zero_pow (by decide : 2 ≠ 0)]
  have g := leverage_variational h u v ((v ⬝ᵥ u)/quad M v)
  field_simp at g
  linarith

def batch {d : ℕ} {S : Type} (M : Mat d) (X : S → Vec d) (s : Finset S) : Mat d :=
  M + ∑ i ∈ s, outer (X i) (X i)

def frozen {d : ℕ} {S : Type} (M : Mat d) (X : S → Vec d) (s : Finset S) : ℝ :=
  ∑ i ∈ s, lev M (X i)

lemma batch_insert {d : ℕ} {S : Type} (M : Mat d) (X : S → Vec d) {s : Finset S}
    {i : S} (hi : i ∉ s) :
    batch M X (insert i s) = bump (batch M X s) (X i) := by
  unfold batch bump
  rw [sum_insert hi, add_comm (outer _ _), add_assoc]

lemma batch_identity :
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    regular (batch M X s) ∧ 0 ≤ frozen M X s ∧
    ∀ v, quad (batch M X s) v = quad M v + ∑ i ∈ s, (v ⬝ᵥ X i)^2 := by
  intro d S M X s h
  induction s using Finset.induction_on with
  | empty => simp [batch, frozen, h]
  | @insert i s hi ih =>
    rw [batch_insert M X hi]
    refine ⟨regular_update ih.1 _, sum_nonneg fun j _ => (inverse_energy h (X j)).2, ?_⟩
    intro v
    change bil _ v v = _
    rw [bump_energy, ← sq, sum_insert hi]
    change quad (batch M X s) v + _ = _
    rw [ih.2.2]
    ring

lemma frozen_comparison :
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    ∀ v, quad (batch M X s) v ≤ (1+frozen M X s)*quad M v := by
  intro d S M X s h v
  rw [(batch_identity X s h).2.2, mul_comm, mul_add, mul_one]
  unfold frozen
  rw [mul_sum]
  exact add_le_add_left (sum_le_sum fun i _ => ellipsoid_test h _ _) _

lemma stale_leverage :
  ∀ {d : ℕ} {M N : Mat d} {c : ℝ}, regular M → regular N → 0 < c →
    (∀ v, quad N v ≤ c*quad M v) → ∀ u, lev M u ≤ c*lev N u := by
  intro d M N c h g hc hq u
  let v := M⁻¹.mulVec u
  have h₀ : v ⬝ᵥ u = lev M u := dotProduct_comm _ _
  have hx : quad N v ≤ c*lev M u := (hq v).trans_eq (by rw [(inverse_energy h u).1])
  have he := leverage_variational g u v (1/c)
  rw [h₀] at he
  field_simp at he
  apply le_of_mul_le_mul_left _ hc
  linarith

lemma frozen_determinant :
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    M.det * (1+frozen M X s) ≤ (batch M X s).det := by
  intro d S M X s h
  induction s using Finset.induction_on with
  | empty => simp [batch, frozen]
  | @insert i s hi ih =>
    obtain ⟨hr,hz,_⟩ := batch_identity X s h
    have hle := stale_leverage h hr (show 0 < 1+frozen M X s by linarith)
      (frozen_comparison X s h) (X i)
    have hs : frozen M X (insert i s) = lev M (X i) + frozen M X s := sum_insert hi
    rw [batch_insert M X hi, determinant_step hr.1,hs]
    have hn := (inverse_energy hr (X i)).2
    linarith only [mul_le_mul_of_nonneg_left hle h.1.le,
      mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+lev (batch M X s) (X i) by positivity)]
lemma capped_log :
  ∀ {v : ℝ}, 0 ≤ v → min 1 v ≤ 2*Real.log (1+v) := by
  intro v hv
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+v)⁻¹ by positivity)
  rw [Real.log_inv, le_sub_iff_add_le, ← one_div, le_div_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1+v by positivity)
  linarith only [h, min_le_right (1:ℝ) v,
    mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) v) hv]

lemma batch_charge :
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    min 1 (frozen M X s) ≤ 2*(Real.log (batch M X s).det - Real.log M.det) := by
  intro d S M X s h
  have hp := (batch_identity X s h).2.1
  have he := Real.log_le_log (mul_pos h.1 (show 0 < 1+frozen M X s by positivity))
    (frozen_determinant X s h)
  rw [Real.log_mul h.1.ne' (by positivity)] at he
  linarith [capped_log hp]

def info {d : ℕ} {S : Type} (X : ℕ → S → Vec d) (s : ℕ → Finset S) : ℕ → Mat d
  | 0 => 1
  | k+1 => batch (info X s k) (X k) (s k)

lemma running_form :
  ∀ {d : ℕ} {S : Type} (X : ℕ → S → Vec d) (s : ℕ → Finset S) (n : ℕ),
    regular (info X s n) ∧ ∀ v, quad (info X s n) v =
    v ⬝ᵥ v + ∑ k ∈ range n, ∑ i ∈ s k, (v ⬝ᵥ X k i)^2 := by
  intro d S X s n
  induction n with
  | zero =>
    exact ⟨identity_regular _, fun v => by simp [info, quad, bil]⟩
  | succ n ih =>
    rw [info]
    obtain ⟨hr,_,he⟩ := batch_identity (X n) (s n) ih.1
    exact ⟨hr,fun v => by rw [he, ih.2, sum_range_succ, add_assoc]⟩

def inverse_antitone_stmt : Prop :=
  ∀ {d : ℕ} {M N : Mat d}, regular M → regular N →
    (∀ v, quad M v ≤ quad N v) → ∀ u, lev N u ≤ lev M u

theorem inverse_antitone : inverse_antitone_stmt := by
  intro d M N hm hn h u
  simpa using stale_leverage hn hm (show (0:ℝ) < 1 by norm_num)
    (by simpa using h) u

def posterior_charge_stmt : Prop :=
  ∀ {d : ℕ} {M : Mat d}, regular M → ∀ u,
    lev (bump M u) u ≤ Real.log (bump M u).det - Real.log M.det

theorem posterior_charge : posterior_charge_stmt := by
  intro d M hm u
  let A := bump M u
  let x := A⁻¹.mulVec u
  let a := lev M u
  let b := lev A u
  have ha : 0 ≤ a := (inverse_energy hm u).2
  have hb : 0 ≤ b := (inverse_energy (regular_update hm u) u).2
  have key : b*(1+a) ≤ a := by
    have hx : x ⬝ᵥ u = b := dotProduct_comm _ _
    have hq : b = quad M x + b*b := by
      have he : quad A x = b := (inverse_energy (regular_update hm u) u).1
      exact he.symm.trans ((bump_energy M u x x).trans (by rw [hx]; rfl))
    have h := ellipsoid_test hm u x
    rw [hx, show quad M x = b-b*b by linarith] at h
    rcases hb.eq_or_lt with hz|hp
    · rw [← hz,zero_mul]
      exact ha
    apply le_of_mul_le_mul_left _ hp
    change b^2 ≤ (b-b*b)*a at h
    linarith
  have pos : 0 < 1+a := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+a)⁻¹ by positivity)
  rw [Real.log_inv,le_sub_iff_add_le,← one_div,le_div_iff₀ pos] at h
  rw [determinant_step hm.1,Real.log_mul hm.1.ne' pos.ne']
  change b ≤ Real.log M.det + Real.log (1+a) - Real.log M.det
  apply le_of_mul_le_mul_right _ pos
  linarith

lemma batch_mono {d : ℕ} {S : Type} {M : Mat d} (hr : regular M)
    (X : S → Vec d) (s : Finset S) (v : Vec d) : quad M v ≤ quad (batch M X s) v := by
  rw [(batch_identity X s hr).2.2]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

def batch_sandwich_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    frozen (batch M X s) X s ≤ Real.log (batch M X s).det - Real.log M.det ∧
    Real.log (batch M X s).det - Real.log M.det ≤ frozen M X s

theorem batch_sandwich : batch_sandwich_stmt := by
  intro d S M X s hm
  induction s using Finset.induction_on with
  | empty => simp [frozen,batch]
  | @insert i s hi ih =>
    let A := batch M X s
    have ha : regular A := (batch_identity X s hm).1
    have hb := regular_update ha (X i)
    have hl : ∀ v, quad A v ≤ quad (bump A (X i)) v := by
      intro v
      exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans_eq
        (bump_energy _ _ v v).symm
    rw [batch_insert _ _ hi]
    constructor
    · have hx : frozen (bump A (X i)) X s ≤ frozen A X s :=
        sum_le_sum fun j _ => inverse_antitone ha hb hl (X j)
      unfold frozen at *
      rw [sum_insert hi]
      have he := posterior_charge ha (X i)
      unfold A at *
      linarith
    · have hx := inverse_antitone hm ha (batch_mono hm X s) (X i)
      have hz := (inverse_energy ha (X i)).2
      have hl' := Real.log_le_sub_one_of_pos (show 0 < 1+lev A (X i) by positivity)
      have hs : frozen M X (insert i s) = lev M (X i) + frozen M X s := sum_insert hi
      change Real.log (bump A (X i)).det - _ ≤ _
      rw [hs,determinant_step ha.1,Real.log_mul ha.1.ne' (by positivity)]
      unfold A at *
      linarith

def adaptive_trace_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} (Y : ℕ → S → Vec d) (s : ℕ → Finset S) (n : ℕ),
    (∑ i ∈ range n, frozen (info Y s (i+1)) (Y i) (s i)) ≤ Real.log (info Y s n).det

theorem adaptive_trace : adaptive_trace_stmt := by
  intro d S Y s n
  have step (i : ℕ) : frozen (info Y s (i+1)) (Y i) (s i) ≤
      Real.log (info Y s (i+1)).det - Real.log (info Y s i).det :=
    (batch_sandwich (Y i) (s i) (running_form Y s i).1).1
  apply (sum_le_sum (s:=range n) (fun i _ => step i)).trans_eq
  rw [sum_range_sub (fun i => Real.log (info Y s i).det),info,Matrix.det_one,
    Real.log_one,sub_zero]

def covariance_trace_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} [Fintype S] (M : Mat d) (p : S → ℝ)
    (y : S → Vec d), Law p →
    frozen M (fun j => √(p j) • y j) univ = mean p (fun j => lev M (y j))

theorem covariance_trace : covariance_trace_stmt := by
  intro d S fs M p y hp
  apply sum_congr rfl
  intro j _
  dsimp only [lev,quad,bil]
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc, ← sq,Real.sq_sqrt (hp.1 j)]

def empirical {d : ℕ} (x : ℕ → Vec d) (n : ℕ) := batch 1 x (range n)

def charge {d : ℕ} (x : ℕ → Vec d) (M : ℕ → Mat d) (n : ℕ) :=
  ∑ i ∈ range n, lev (M (i+1)) (x i)

lemma log_batch_mono {d : ℕ} {S : Type} {M : Mat d}
    (hm : regular M) (y : S → Vec d) (s : Finset S) :
    Real.log M.det ≤ Real.log (batch M y s).det := by
  have h := (batch_identity y s hm).1
  exact sub_nonneg.mp ((show 0 ≤ frozen (batch M y s) y s from
    sum_nonneg fun _ _ => (inverse_energy h _).2).trans (batch_sandwich y s hm).1)

lemma information_increases {d : ℕ} {S : Type}
    (Y : ℕ → S → Vec d) (s : ℕ → Finset S) {i n : ℕ} (hi : i ≤ n) (v : Vec d) :
    quad (info Y s i) v ≤ quad (info Y s n) v := by
  rw [(running_form Y s i).2,(running_form Y s n).2]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (range_mono hi)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)) _

def sample_comparison_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} (Y : ℕ → S → Vec d) (s : ℕ → Finset S)
    (x : ℕ → Vec d) (n : ℕ),
    let M := info Y s
    Real.log (empirical x n).det ≤ Real.log (M n).det + charge x M n ∧
    ∀ v, quad (empirical x n) v ≤ (1+charge x M n)*quad (M n) v

theorem sample_comparison : sample_comparison_stmt := by
  intro d S Y s x n
  let M := info Y s
  have hr (k : ℕ) : regular (M k) := (running_form Y s k).1
  have hs : frozen (M n) x (range n) ≤ charge x M n :=
    sum_le_sum fun i hi => inverse_antitone (hr (i+1)) (hr n)
      (information_increases Y s (mem_range.mp hi)) (x i)
  have h1 := identity_regular d
  constructor
  · have chain (k : ℕ) : Real.log (empirical x n).det ≤
        Real.log (batch (M k) x (range n)).det := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have eq : batch (M (k+1)) x (range n) =
            batch (batch (M k) x (range n)) (Y k) (s k) := by
          unfold M
          rw [info]
          unfold batch
          abel
        rw [eq]
        exact ih.trans (log_batch_mono (batch_identity x (range n) (hr k)).1 _ _)
    change _ ≤ Real.log (M n).det + charge x M n
    linarith [(batch_sandwich x (range n) (hr n)).2,chain n]
  intro v
  calc
    _ ≤ quad (batch (M n) x (range n)) v := by
      unfold empirical
      rw [(batch_identity _ _ h1).2.2,(batch_identity _ _ (hr n)).2.2]
      apply add_le_add_right
      simpa [quad,bil] using (hr n).2.2 v
    _ ≤ _ := (frozen_comparison x (range n) (hr n) v).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left hs _) (quadratic_pos (hr n) v))

def before_doubling_stmt : Prop :=
  ∀ {d : ℕ} {S : Type} {M : Mat d} (X : S → Vec d) (s : Finset S), regular M →
    (batch M X s).det ≤ 2*M.det → ∀ u, lev M u ≤ 2*lev (batch M X s) u

theorem before_doubling : before_doubling_stmt := by
  intro d S M X s hm h u
  have key : 1+frozen M X s ≤ 2 := by
    apply le_of_mul_le_mul_left _ hm.1
    rw [mul_comm _ (2:ℝ)]
    exact (frozen_determinant X s hm).trans h
  exact stale_leverage hm (batch_identity X s hm).1 (by norm_num : (0:ℝ)<2)
    (fun v => (frozen_comparison X s hm v).trans
      (mul_le_mul_of_nonneg_right key (quadratic_pos hm v))) u

def empirical_budget_stmt : Prop :=
  ∀ {d : ℕ} (x : ℕ → Vec d) (n : ℕ), (∀ i < n, x i ⬝ᵥ x i ≤ 1) →
    (∑ i ∈ range n, lev (empirical x i) (x i)) ≤ 2*Real.log (empirical x n).det

theorem empirical_budget : empirical_budget_stmt := by
  intro d x n hx
  have h1 := identity_regular d
  have h (i : ℕ) (hi : i ∈ range n) : lev (empirical x i) (x i) ≤
      2*(Real.log (empirical x (i+1)).det - Real.log (empirical x i).det) := by
    let M := empirical x i
    have hm : regular M := (batch_identity x (range i) h1).1
    have hu : lev M (x i) ≤ 1 := by
      have key := inverse_antitone h1 hm (batch_mono h1 x (range i)) (x i)
      have a : lev 1 (x i) = x i ⬝ᵥ x i := by simp [lev,quad,bil]
      exact key.trans (a.le.trans (hx i (mem_range.mp hi)))
    have he : empirical x (i+1) = bump M (x i) := by
      unfold M empirical batch bump
      rw [sum_range_succ, add_assoc]
    have hp := (inverse_energy hm (x i)).2
    rw [he,determinant_step hm.1,Real.log_mul hm.1.ne' (by positivity)]
    have hl := capped_log hp
    rw [min_eq_right hu] at hl
    change lev M (x i) ≤ 2*(_ - Real.log M.det)
    linarith
  apply (sum_le_sum h).trans_eq
  rw [← mul_sum,sum_range_sub (fun j => Real.log (empirical x j).det)]
  simp [empirical,batch]

lemma mean_sum {S I : Type} [Fintype S] (p : S → ℝ) (U : Finset I) (x : I → S → ℝ) :
    mean p (fun j => ∑ i ∈ U, x i j) = ∑ i ∈ U, mean p (x i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

def adaptive_expectation_stmt : Prop :=
  ∀ {W S : Type} [Fintype W] {d : ℕ} (p : W → ℝ)
    (Y : W → ℕ → S → Vec d) (s : W → ℕ → Finset S)
    (x : W → ℕ → Vec d) (n : ℕ) (J : ℝ), Law p →
    (∀ w, Real.log (info (Y w) (s w) n).det ≤ J) →
    (∀ w, ∀ i < n, x w i ⬝ᵥ x w i ≤ 1) →
    (∀ i < n, mean p (fun w => lev (info (Y w) (s w) (i+1)) (x w i)) =
      mean p (fun w => frozen (info (Y w) (s w) (i+1)) (Y w i) (s w i))) →
    mean p (fun w => charge (x w) (info (Y w) (s w)) n) ≤ J ∧
    mean p (fun w => ∑ i ∈ range n, lev (empirical (x w) i) (x w i)) ≤ 4*J

theorem adaptive_expectation : adaptive_expectation_stmt := by
  intro W S fw d p Y s x n J hp hj hx he
  let c := fun w => charge (x w) (info (Y w) (s w)) n
  let a := fun i w => lev (info (Y w) (s w) (i+1)) (x w i)
  let b := fun i w => frozen (info (Y w) (s w) (i+1)) (Y w i) (s w i)
  have h : mean p c ≤ J := by
    calc
      _ = mean p (fun w => ∑ i ∈ range n, b i w) := by
        change mean p (fun w => ∑ i ∈ range n, a i w) = _
        rw [mean_sum p _ a,mean_sum p _ b]
        exact sum_congr rfl fun i h => he i (mem_range.mp h)
      _ ≤ mean p (fun _ => J) := mean_le _ _ _ hp fun w =>
        (adaptive_trace (Y w) (s w) n).trans (hj w)
      _ = _ := mean_const hp J
  refine ⟨h,?_⟩
  have step (w : W) : (∑ i ∈ range n, lev (empirical (x w) i) (x w i)) ≤
      2*J+2*c w := by
    have t := (sample_comparison (Y w) (s w) (x w) n).1
    unfold c
    linarith [empirical_budget (x w) n (hx w),hj w]
  have key := mean_le _ _ _ hp step
  rw [mean_affine hp] at key
  linarith

def constant_tail_stmt : Prop :=
  ∀ {W : Type} [Fintype W] (p c : W → ℝ) (J : ℝ), Law p → 0 < J →
    (∀ w, 0 ≤ c w) → mean p c ≤ J →
    (∑ w ∈ univ.filter (fun w => 32*J < c w), p w) ≤ 1/32

theorem constant_tail : constant_tail_stmt := by
  intro W fw p c J hp hj h0 h
  let s := univ.filter (fun w => 32*J < c w)
  have key : (∑ w ∈ s, p w) * (32*J) ≤ mean p c := by
    rw [sum_mul]
    exact (sum_le_sum (s:=s) fun w hw =>
      mul_le_mul_of_nonneg_left (mem_filter.mp hw).2.le (hp.1 w)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
        mul_nonneg (hp.1 w) (h0 w))
  apply le_of_mul_le_mul_right _ (show 0 < 32*J by positivity)
  unfold s at key
  linarith

/- Moment estimates for the constrained critic. -/
def orthogonal_variance_stmt : Prop :=
  ∀ {W I : Type} [Fintype W] [Fintype I] (p : W → ℝ) (ξ : I → W → ℝ),
    (∀ i j, i ≠ j → mean p (fun w => ξ i w * ξ j w) = 0) →
    mean p (fun w => (∑ i, ξ i w)^2) = ∑ i, mean p (fun w => (ξ i w)^2)

theorem orthogonal_variance : orthogonal_variance_stmt := by
  intro W I fw fi p ξ h
  let f := fun i j w => ξ i w * ξ j w
  have e (w : W) : (∑ i, ξ i w)^2 = ∑ i, ∑ j, f i j w := by
    simp only [sq,f,sum_mul,mul_sum]
    rw [sum_comm]
  simp_rw [e]
  rw [mean_sum p univ (fun i w => ∑ j, f i j w)]
  apply sum_congr rfl
  intro i _
  rw [mean_sum p univ (f i),sum_eq_single_of_mem i (mem_univ _)]
  · simp [sq,f]
  · exact fun j _ hj => h i j (Ne.symm hj)

def innovation_bound_stmt : Prop :=
  ∀ {W I : Type} [Fintype W] [Fintype I] (p : W → ℝ) (a ξ : I → W → ℝ)
    (R : ℝ), Law p → (∀ i w, |ξ i w| ≤ R) →
    (∀ i j, i ≠ j → mean p (fun w => a i w*ξ i w*(a j w*ξ j w)) = 0) →
    mean p (fun w => (∑ i, a i w*ξ i w)^2) ≤
      R^2 * mean p (fun w => ∑ i, (a i w)^2)

theorem innovation_bound : innovation_bound_stmt := by
  intro W I fw fi p a ξ R hp hv ho
  rw [orthogonal_variance p (fun i w => a i w*ξ i w) ho,
    mean_sum p univ (fun i w => (a i w)^2),mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mean_smul]
  apply mean_le _ _ _ hp
  intro w
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [mul_comm (R^2)]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hv i w).trans (le_abs_self _)))
    (sq_nonneg _)

def bounded_propagation_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (P : ℕ → Score I I) (w : ℕ → I → ℝ)
    (n : ℕ), (∀ k < n, stochastic (P k)) →
    (∀ k < n, ∀ j, ∑ i, P k i j = 1) →
    (∀ k < n, w (k+1) = propagate (P k) (w k)) →
    ∑ i, (w n i)^2 ≤ ∑ i, (w 0 i)^2

theorem bounded_propagation : bounded_propagation_stmt := by
  intro I fi P w n hp hc hw
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := pooling_norm_iff (P n) (hp n (Nat.lt_succ_self _))
    rw [hw n (Nat.lt_succ_self _)]
    apply (h.mpr (hc n (Nat.lt_succ_self _)) (w n)).trans
    exact ih (fun k hk => hp k (Nat.lt_succ_of_lt hk))
      (fun k hk => hc k (Nat.lt_succ_of_lt hk))
      (fun k hk => hw k (Nat.lt_succ_of_lt hk))

def variational_regression_stmt : Prop :=
  ∀ {d : ℕ} (M E : Mat d) (y z θ u : Vec d),
    (u-θ) ⬝ᵥ (E.mulVec u - z) ≤ 0 → 0 ≤ (u-θ) ⬝ᵥ (M.mulVec θ - y) →
    quad M (u-θ) ≤ (u-θ) ⬝ᵥ ((z-y)-(E-M).mulVec u)

theorem variational_regression : variational_regression_stmt := by
  intro d M E y z θ u he hm
  unfold quad bil
  rw [Matrix.mulVec_sub,Matrix.sub_mulVec]
  simp only [dotProduct_sub] at *
  linarith

def prediction_energy_stmt : Prop :=
  ∀ {d : ℕ} {M G : Mat d}, regular M → regular G →
    ∀ (c : ℝ), 0 < c → (∀ v, quad M v ≤ c*quad G v) →
    ∀ x v, (v ⬝ᵥ x)^2 ≤ quad G v * (c*lev M x)

theorem prediction_energy : prediction_energy_stmt := by
  intro d M G hm hg c hc hb x v
  exact (ellipsoid_test hg x v).trans
    (mul_le_mul_of_nonneg_left (stale_leverage hg hm hc hb x) (quadratic_pos hg v))

def regression_bound_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p u a b : I → ℝ) (W m N : ℝ),
    Law p → 0 < m → m ≤ N →
    (∀ i, u i^2 ≤ u i*(a i+W*b i) + 4*W^2/N) →
    m*mean p (fun i => u i^2) ≤ 2*(m*mean p (fun i => a i^2)) +
      2*W^2*(m*mean p (fun i => b i^2)) + 8*W^2

theorem regression_bound : regression_bound_stmt := by
  intro I fi p u a b W m N hp hm hn h
  have step (i : I) : u i^2 ≤ 2*a i^2 + 2*W^2*b i^2 + 8*W^2/N := by
    have hz : 8*W^2/N = 2*(4*W^2/N) := by ring
    nlinarith [h i,sq_nonneg (u i-2*a i),sq_nonneg (u i-2*W*b i)]
  have key : mean p (fun i => u i^2) ≤
      mean p ((2:ℝ) • (fun i => a i^2) + (2*W^2) • (fun i => b i^2) +
        (fun _ => 8*W^2/N)) := mean_le _ _ _ hp (by simpa using step)
  rw [mean_add,mean_add,mean_const hp,mean_smul,mean_smul] at key
  have hN := hm.trans_le hn
  have hk := mul_le_mul_of_nonneg_left key hm.le
  have hl := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 8*W^2/N)
  rw [mul_div_cancel₀ _ hN.ne'] at hl
  linarith

def critic_constant_stmt : Prop :=
  ∀ R W D J a b c : ℝ, 0 ≤ R → 0 ≤ W → 0 ≤ D → 1 ≤ J →
    a ≤ 3*((D+1)*R^2+1)*J → b ≤ J → c ≤ 2*a+2*W^2*b+8*W^2 →
    c ≤ (20*(R+W+1)*√((D+1)*J))^2

theorem critic_constant : critic_constant_stmt := by
  intro R W D J a b c hr hw hd hj ha hb hc
  have hp : 0 < J := by linarith
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have eq : 1 ≤ (D+1)*J := by nlinarith
  have ub : J ≤ (D+1)*J := by nlinarith
  have hw' := mul_le_mul_of_nonneg_left hb (sq_nonneg W)
  have simple : c ≤ (6*R^2+6+10*W^2)*((D+1)*J) := by
    linarith [mul_le_mul_of_nonneg_left eq (sq_nonneg W),
      mul_le_mul_of_nonneg_left ub (sq_nonneg W)]
  exact simple.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

def width_prediction_stmt : Prop :=
  ∀ {I : Type} [Fintype I] {d : ℕ} (p : I → ℝ) {M G : Mat d}
    (v : I → Vec d) (x : Vec d) (m c D s : ℝ),
    Law p → regular M → regular G → 0 < c → 0 < m →
    (∀ y, quad M y ≤ c*quad G y) → lev M x ≤ s^2 →
    m * mean p (fun i => quad G (v i)) ≤ D^2 →
    mean p (fun i => (v i ⬝ᵥ x)^2) ≤ D^2*c*s^2/m

theorem width_prediction : width_prediction_stmt := by
  intro I fi d p M G v x m c D s hp hm hg hc hpos hb hs he
  have h : mean p (fun i => (v i ⬝ᵥ x)^2) ≤
      mean p ((c*s^2) • fun i => quad G (v i)) := by
    apply mean_le _ _ _ hp
    intro i
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_comm (c*s^2)]
    exact (prediction_energy hm hg c hc hb x _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hc.le) (quadratic_pos hg _))
  rw [mean_smul] at h
  apply h.trans
  rw [le_div_iff₀ hpos]
  linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ c*s^2)]

/- Random levels indexed from zero. Level j compares batches of sizes
2^(j+1) and 2^j. -/
def mass (l j : ℕ) : ℝ := 1/((2:ℝ)^(j+1)*(1-1/2^l))

lemma large_power {l : ℕ} (hl : 0 < l) : 2 ≤ (2:ℝ)^l := by
  exact le_self_pow₀ (by norm_num) hl.ne'

lemma half_mass {l : ℕ} (hl : 0 < l) : (1:ℝ)/2 ≤ 1-1/2^l := by
  have h : 1/(2:ℝ)^l ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [large_power hl]
  linarith

def level_normalization_stmt : Prop :=
  ∀ l : ℕ, 0 < l → (∑ j ∈ range l, mass l j) = 1 ∧
    ∀ j, 0 < mass l j ∧ 1 ≤ (2:ℝ)^(j+1)*mass l j ∧ (2:ℝ)^(j+1)*mass l j ≤ 2

theorem level_normalization : level_normalization_stmt := by
  intro l hl
  have h := half_mass hl
  have hp : 0 < (1:ℝ)-1/2^l := by linarith
  constructor
  · let g := fun j : ℕ => (1/(2:ℝ)^j)/(1-1/2^l)
    have step (j : ℕ) : mass l j = g j - g (j+1) := by
      unfold mass g
      rw [pow_succ]
      field_simp
      ring
    simp_rw [step]
    rw [sum_range_sub' g]
    unfold g
    rw [← sub_div,pow_zero,div_one,div_self hp.ne']
  intro j
  have he : (2:ℝ)^(j+1)*mass l j = 1/(1-1/2^l) := by
    unfold mass
    field_simp
  rw [he]
  exact ⟨by unfold mass; positivity, (le_div_iff₀ hp).mpr (by
    linarith [show (0:ℝ) ≤ 1/2^l by positivity]),(div_le_iff₀ hp).mpr (by linarith)⟩

def batch_cost_stmt : Prop :=
  ∀ l : ℕ, 0 < l →
    (∑ j ∈ range l, mass l j * (1+(2:ℝ)^(j+1)+2^j)) ≤ 1+3*(l:ℝ)

theorem batch_cost : batch_cost_stmt := by
  intro l h
  have he := level_normalization l h
  have step (j : ℕ) : mass l j * (1+(2:ℝ)^(j+1)+2^j) ≤ mass l j + 3 := by
    have key := (he.2 j).2.2
    rw [pow_succ] at key ⊢
    linarith
  refine (sum_le_sum (s:=range l) fun j _ => step j).trans_eq ?_
  simp [sum_add_distrib,he.1,mul_comm]

def increment {I : Type} (l j : ℕ) (b : I → ℝ) (x : ℕ → I → ℝ) (i : I) :=
  b i + (x (j+1) i-x j i)/mass l j

def mixture_mean_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (l : ℕ) (p b : I → ℝ) (x : ℕ → I → ℝ),
    0 < l → mean p b = mean p (x 0) →
    (∑ j ∈ range l, mass l j * mean p (increment l j b x)) = mean p (x l)

theorem mixture_mean : mixture_mean_stmt := by
  intro I fi l p b x hl hb
  have hm := level_normalization l hl
  have step (j : ℕ) : mass l j * mean p (increment l j b x) =
      mass l j * mean p b + (mean p (x (j+1))-mean p (x j)) := by
    have e : increment l j b x = b + (mass l j)⁻¹ • (x (j+1)-x j) := by
      funext i
      simp [increment,div_eq_mul_inv,mul_comm]
    rw [e,mean_add,mean_smul,mean_sub,mul_add,← mul_assoc,
      mul_inv_cancel₀ (hm.2 j).1.ne',one_mul]
  simp_rw [step]
  rw [sum_add_distrib,← sum_mul,hm.1,one_mul,sum_range_sub (fun i => mean p (x i)),hb]
  ring

def loss2 {I : Type} [Fintype I] (p x : I → ℝ) (a : ℝ) :=
  mean p (fun i => (x i-a)^2)

def pair_variance_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p x y : I → ℝ) (a : ℝ), Law p →
    mean p (fun i => (x i-y i)^2) ≤ 2*(loss2 p x a + loss2 p y a)

theorem pair_variance : pair_variance_stmt := by
  intro I fi p x y a hp
  unfold loss2
  rw [← mean_add,← mean_smul]
  apply mean_le _ _ _ hp
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  nlinarith [sq_nonneg (x i+y i-2*a)]

def mixture_variance_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (l : ℕ) (p b : I → ℝ) (x : ℕ → I → ℝ)
    (t W K : ℝ), 0 < l → Law p → 0 ≤ K → mean p (fun i => b i^2) ≤ W^2 →
    (∀ j ≤ l, (2:ℝ)^j*loss2 p (x j) t ≤ K) →
    (∑ j ∈ range l, mass l j * mean p (fun i => (increment l j b x i)^2)) ≤
      2*W^2+12*l*K

theorem mixture_variance : mixture_variance_stmt := by
  intro I fi l p b x t W K hl hp hk hb h
  have hm := level_normalization l hl
  have step (j : ℕ) (hj : j ∈ range l) :
      mass l j * mean p (fun i => (increment l j b x i)^2) ≤
      mass l j * (2*W^2) + 12*K := by
    let a := mass l j
    have ha : 0 < a := (hm.2 j).1
    let d := fun i => (x (j+1) i - x j i)^2
    have e : (2:ℝ)^(j+1)*mean p d ≤ 6*K := by
      apply (mul_le_mul_of_nonneg_left (pair_variance p (x (j+1)) (x j) t hp)
        (show 0 ≤ (2:ℝ)^(j+1) by positivity)).trans
      have hu := h (j+1) (mem_range.mp hj)
      rw [pow_succ] at hu ⊢
      linarith [h j (mem_range.mp hj).le]
    have hv : mean p d ≤ 6*K*a := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(j+1) by positivity)
      have he : 1 ≤ (2:ℝ)^(j+1)*a := (hm.2 j).2.1
      linarith [mul_le_mul_of_nonneg_left he hk]
    have h2 : mean p (fun i => (increment l j b x i)^2) ≤
        mean p ((2:ℝ) • (fun i => b i^2) + (2/a^2) • d) := by
      apply mean_le _ _ _ hp
      intro i
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,increment,d]
      change (b i + (x (j+1) i - x j i)/a)^2 ≤ _
      field_simp
      nlinarith [sq_nonneg (a*b i-(x (j+1) i-x j i))]
    rw [mean_add,mean_smul,mean_smul] at h2
    refine (mul_le_mul_of_nonneg_left h2 ha.le).trans ?_
    change a * _ ≤ a * _ + _
    field_simp
    nlinarith
  refine (sum_le_sum step).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,hm.1,one_mul,sum_const,card_range,nsmul_eq_mul]
  ring

def terminal_bias_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p x : I → ℝ) (t B s N : ℝ),
    Law p → 0 < N → 0 ≤ B → 0 ≤ s → N*loss2 p x t ≤ B^2*N*s^2 →
    |mean p x-t| ≤ B*s

theorem terminal_bias : terminal_bias_stmt := by
  intro I fi p x t B s N hp hn hb hs h
  have hd := second_mean p (x - fun _ => t) hp
  rw [mean_sub,mean_const hp] at hd
  apply abs_le_of_sq_le_sq _ (by positivity)
  refine hd.trans ?_
  change loss2 p x t ≤ _
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ hn
  linarith

def trim (a x : ℝ) := max (-a) (min a x)

def trim_bounds_stmt : Prop :=
  ∀ a x : ℝ, 0 < a → |trim a x| ≤ a ∧ (trim a x)^2 ≤ x^2 ∧
    a * |trim a x - x| ≤ x^2

theorem trim_bounds : trim_bounds_stmt := by
  intro a x ha
  unfold trim
  rcases le_total x (-a) with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h),abs_neg,abs_of_pos ha,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨le_rfl,by nlinarith,by nlinarith [sq_nonneg (a+x)]⟩
  rcases le_total x a with hx|hx
  · rw [min_eq_right hx,max_eq_right h,sub_self,abs_zero,mul_zero]
    exact ⟨abs_le.mpr ⟨h,hx⟩,le_rfl,sq_nonneg _⟩
  rw [min_eq_left hx,max_eq_right (by linarith),abs_of_pos ha,
    abs_of_nonpos (sub_nonpos.mpr hx)]
  exact ⟨le_rfl,by nlinarith,by nlinarith⟩

def clipped_bias_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p x : I → ℝ) (t Q N s : ℝ),
    Law p → 0 < Q → 0 < N → 0 < s → |mean p x-t| ≤ Q*s →
    mean p (fun i => x i^2) ≤ Q^2*N*s^2 →
    let y := fun i => trim (Q*N*s) (x i)
    |mean p y-t| ≤ 2*Q*s ∧ mean p (fun i => y i^2) ≤ Q^2*N*s^2

theorem clipped_bias : clipped_bias_stmt := by
  intro I fi p x t Q N s hp hq hn hs h hx
  let a := Q*N*s
  let y := fun i => trim a (x i)
  have ha : 0 < a := by unfold a; positivity
  have h1 (i : I) := trim_bounds a (x i) ha
  refine ⟨?_,(mean_le _ _ _ hp (fun i => (h1 i).2.1)).trans hx⟩
  have h2 : a*|mean p (y-x)| ≤ mean p (fun i => x i^2) := by
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ha.le).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (hp.1 i),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1 i).2.2 (hp.1 i)
  rw [mean_sub] at h2
  have h3 : |mean p y-mean p x| ≤ Q*s := by
    apply le_of_mul_le_mul_left _ ha
    exact h2.trans (hx.trans_eq (by unfold a; ring))
  change |mean p y-t| ≤ 2*Q*s
  linarith [abs_sub_le (mean p y) (mean p x) t]

def stepSize (Q N s : ℝ) := 1/(4*Q*N*s)

def score_control_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p z : I → ℝ) (b Q N s : ℝ),
    Law p → 0 < Q → 0 < N → 0 < s → 1 ≤ N*s^2 → s ≤ 1 →
    0 ≤ b → b ≤ Q → (∀ i, |z i| ≤ Q*N*s) →
    mean p (fun i => z i^2) ≤ Q^2*N*s^2 →
    (∀ i, |stepSize Q N s * (z i+b/2)| ≤ 1) ∧
      stepSize Q N s * mean p (fun i => (z i+b/2)^2) ≤ Q*s

theorem score_control : score_control_stmt := by
  intro I fi p z b Q N s hp hq hn hs hf hu hb hb' hz he
  have h : 1 ≤ N*s := hf.trans (by nlinarith [mul_nonneg hn.le (show 0 ≤ s-s^2 by nlinarith)])
  have h1 : Q ≤ Q*N*s := by nlinarith
  have hh : 0 < stepSize Q N s := by unfold stepSize; positivity
  constructor
  · intro i
    rw [abs_mul,abs_of_pos hh,stepSize,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    linarith [abs_add_le (z i) (b/2),abs_of_nonneg (by positivity : 0 ≤ b/2),hz i]
  have hw : mean p (fun i => (z i+b/2)^2) ≤
      mean p ((2:ℝ) • (fun i => z i^2) + fun _ => b^2/2) := by
    apply mean_le _ _ _ hp
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [sq_nonneg (z i-b/2)]
  rw [mean_add,mean_smul,mean_const hp] at hw
  rw [stepSize,one_div,inv_mul_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hf (sq_nonneg Q)]

/- The weighted entropy actor and a scalar multiplier. -/
def entropy (q x : ℝ) := x*Real.log (x/q)-x+q

def penalty {A : Type} [Fintype A] (q : ℝ) (η p : A → ℝ) :=
  ∑ i, entropy q (p i)/η i

def response {A : Type} (q : ℝ) (η y : A → ℝ) (a : ℝ) (i : A) :=
  q*Real.exp (η i*(y i-a))

def dual {A : Type} [Fintype A] (q : ℝ) (η y : A → ℝ) (a : ℝ) :=
  a + ∑ i, (response q η y a i - q)/η i

def normalization_exists_stmt : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] (q : ℝ) (η y : A → ℝ),
    0 < q → (Fintype.card A : ℝ)*q ≤ 1 → (∀ i, 0 < η i) →
    ∃ a, Law (response q η y a)

theorem normalization_exists : normalization_exists_stmt := by
  intro A fa na q η y hq hq' hη
  let j := Classical.choice na
  obtain ⟨b,hb⟩ := (Set.finite_range y).bddAbove
  let a := min b (y j-Real.log (1/q)/η j)
  let f := fun t => ∑ i, response q η y t i
  have ha : 1 ≤ f a := by
    have ht : Real.log (1/q) ≤ η j*(y j-a) := by
      rw [mul_comm,← div_le_iff₀ (hη j)]
      have := min_le_right b (y j-Real.log (1/q)/η j)
      unfold a
      linarith
    have he := Real.exp_le_exp.mpr ht
    rw [Real.exp_log (by positivity),div_le_iff₀ hq,mul_comm] at he
    exact he.trans (single_le_sum (s:=univ) (f:=response q η y a)
      (fun i _ => by unfold response; positivity) (mem_univ j))
  have hb' : f b ≤ 1 := by
    refine le_trans (b:=∑ _ : A, q) ?_ (by simpa using hq')
    apply sum_le_sum
    intro i _
    exact mul_le_of_le_one_right hq.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (hη i).le (sub_nonpos.mpr (hb ⟨i,rfl⟩))))
  have cont : Continuous f := by
    unfold f response
    exact continuous_finset_sum _ fun _ _ => by fun_prop
  obtain ⟨t,_,he⟩ := intermediate_value_Icc' (show a ≤ b from min_le_left _ _)
    cont.continuousOn (show (1:ℝ) ∈ Set.Icc (f b) (f a) from ⟨hb',ha⟩)
  exact ⟨t,fun i => by unfold response; positivity,he⟩

def entropy_nonneg_stmt : Prop :=
  ∀ q x : ℝ, 0 < q → 0 ≤ x → 0 ≤ entropy q x

theorem entropy_nonneg : entropy_nonneg_stmt := by
  intro q x hq hx
  rcases hx.eq_or_lt with h|h
  · simp [entropy,← h,hq.le]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq h)
  rw [Real.log_div hq.ne' h.ne',le_sub_iff_add_le,le_div_iff₀ h] at h1
  unfold entropy
  rw [Real.log_div h.ne' hq.ne']
  linarith

def conjugate_bound_stmt : Prop :=
  ∀ x q r η : ℝ, 0 ≤ x → 0 < q → 0 < η →
    x*r - entropy q x/η ≤ (q*Real.exp (η*r)-q)/η

theorem conjugate_bound : conjugate_bound_stmt := by
  intro x q r η hx hq hη
  have hp := Real.exp_pos (η*r)
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    unfold entropy
    simp only [zero_mul,sub_zero,zero_add,zero_sub,← neg_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hη.le
  have he := entropy_nonneg (q*Real.exp (η*r)) x (by positivity) h.le
  unfold entropy at *
  rw [Real.log_div h.ne' (by positivity),Real.log_mul hq.ne' hp.ne',Real.log_exp] at he
  rw [Real.log_div h.ne' hq.ne']
  field_simp
  rw [mul_comm η r] at he
  linarith

def dual_upper_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (q : ℝ) (η y p : A → ℝ) (a : ℝ),
    0 < q → (∀ i, 0 < η i) → Law p →
    mean p y - penalty q η p ≤ dual q η y a

theorem dual_upper : dual_upper_stmt := by
  intro A fa q η y p a hq hη hp
  have h := sum_le_sum (s:=univ) fun i _ =>
    conjugate_bound (p i) q (y i-a) (η i) (hp.1 i) hq (hη i)
  simp only [sum_sub_distrib,mul_sub,← sum_mul,hp.2,one_mul] at h
  unfold mean penalty dual response
  simp only [mul_sub]
  linarith

def dual_exact_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (q : ℝ) (η y : A → ℝ) (a : ℝ),
    0 < q → (∀ i, 0 < η i) → Law (response q η y a) →
    mean (response q η y a) y - penalty q η (response q η y a) = dual q η y a

theorem dual_exact : dual_exact_stmt := by
  intro A fa q η y a hq hη hp
  let p := response q η y a
  have step (i : A) : p i * y i - entropy q (p i)/η i =
      p i*a+(p i-q)/η i := by
    have he : p i/q = Real.exp (η i*(y i-a)) := by
      unfold p response
      field_simp
    unfold entropy
    rw [he,Real.log_exp]
    have h := hη i
    field_simp
    ring
  unfold mean penalty dual
  rw [← sum_sub_distrib,sum_congr rfl (fun i _ => step i),sum_add_distrib,← sum_mul]
  unfold p
  rw [hp.2,one_mul]

def entropy_actor_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (q : ℝ) (η y p : A → ℝ) (a : ℝ),
    0 < q → (∀ i, 0 < η i) → Law p → Law (response q η y a) →
    mean p y - penalty q η p ≤
      mean (response q η y a) y - penalty q η (response q η y a)

theorem entropy_actor : entropy_actor_stmt := by
  intro A fa q η y p a hq hη hp he
  rw [dual_exact q η y a hq hη he]
  exact dual_upper q η y p a hq hη hp

def dual_advance_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (q : ℝ) (η y g : A → ℝ) (a : ℝ),
    0 < q → (∀ i, 0 < η i) → (∀ i, |η i*g i| ≤ 1) →
    dual q η (y+g) a - dual q η y a ≤
      mean (response q η y a) g + mean (response q η y a) (fun i => η i*g i^2)

theorem dual_advance : dual_advance_stmt := by
  intro A fa q η y g a hq hη hg
  unfold dual mean
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hp : 0 < response q η y a i := by unfold response; positivity
  have h : response q η (y+g) a i = response q η y a i * Real.exp (η i*g i) := by
    simp only [response,Pi.add_apply, mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [h, ← sub_div,div_le_iff₀ (hη i)]
  have step := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hg i))).2
  linarith [mul_le_mul_of_nonneg_left step hp.le]

def weighted_ftrl_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (q : ℝ) (η p : A → ℝ) (y g : ℕ → A → ℝ)
    (a : ℕ → ℝ) (n : ℕ),
    0 < q → (∀ i, 0 < η i) → Law p → y 0 = 0 →
    (∀ k ≤ n, Law (response q η (y k) (a k))) →
    (∀ k < n, y (k+1) = y k + g k) → (∀ k < n, ∀ i, |η i * g k i| ≤ 1) →
    let π := fun k => response q η (y k) (a k)
    (∑ k ∈ range n, (mean p (g k) - mean (π k) (g k))) ≤ penalty q η p +
      ∑ k ∈ range n, mean (π k) (fun i => η i*(g k i)^2)

theorem weighted_ftrl : weighted_ftrl_stmt := by
  intro A fa q η p y g a n hq hη hp h0 hr hy hg
  let π := fun k => response q η (y k) (a k)
  let F := fun k => dual q η (y k) (a k)
  have upper (k : ℕ) (hk : k ≤ n) (b : ℝ) : F k ≤ dual q η (y k) b := by
    unfold F
    rw [← dual_exact q η _ _ hq hη (hr k hk)]
    exact dual_upper _ _ _ _ _ hq hη (hr k hk)
  have start : F 0 ≤ 0 := by
    refine (upper 0 (Nat.zero_le _) 0).trans_eq ?_
    simp [dual,h0,response]
  have step (k : ℕ) (hk : k ∈ range n) :
      F (k+1)-F k ≤ mean (π k) (g k) + mean (π k) (fun i => η i*g k i^2) := by
    have he := mem_range.mp hk
    refine (sub_le_sub (upper (k+1) he (a k)) (le_refl (F k))).trans ?_
    rw [hy k he]
    exact dual_advance q η (y k) (g k) (a k) hq hη (hg k he)
  have total := sum_le_sum step
  rw [sum_range_sub F n,sum_add_distrib] at total
  have inc (k : ℕ) (hk : k ∈ range n) :
      mean p (g k) = mean p (y (k+1)) - mean p (y k) := by
    rw [hy k (mem_range.mp hk),mean_add]
    ring
  have final : mean p (y n) - penalty q η p ≤ F n :=
    dual_upper _ _ _ _ _ hq hη hp
  change (∑ k ∈ range n, (mean p (g k) - mean (π k) (g k))) ≤
    penalty q η p + ∑ k ∈ range n, mean (π k) (fun i => η i*(g k i)^2)
  rw [sum_sub_distrib,sum_congr rfl inc,sum_range_sub (fun k => mean p (y k)),h0,mean_zero]
  linarith

def initial_penalty_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (q Q N : ℝ) (p s : A → ℝ),
    0 < q → 0 < Q → 0 < N → Law p → (∀ i, 0 < s i) →
    q * (∑ i, s i) ≤ mean p s →
    penalty q (fun i => stepSize Q N (s i)) p ≤
      4*Q*N*(1+Real.log (1/q))*mean p s

theorem initial_penalty : initial_penalty_stmt := by
  intro A fa q Q N p s hq hQ hN hp hs h
  have coord (i : A) : entropy q (p i) ≤ p i*Real.log (1/q) + q := by
    rcases (hp.1 i).eq_or_lt with he | he
    · simp [entropy,← he]
    have hu : p i ≤ 1 := (single_le_sum (s:=univ) (fun j _ => hp.1 j)
      (mem_univ i)).trans_eq hp.2
    have hl := Real.log_le_log (div_pos he hq) (div_le_div_of_nonneg_right hu hq.le)
    unfold entropy
    nlinarith
  have step (i : A) :
      entropy q (p i) / stepSize Q N (s i) ≤
        (4*Q*N*Real.log (1/q))*(p i*s i) + (4*Q*N*q)*s i := by
    rw [stepSize,one_div,div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (coord i) (mul_pos (mul_pos
      (by positivity : 0 < 4*Q) hN) (hs i)).le]
  refine (sum_le_sum (s:=univ) fun i _ => step i).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold mean at *
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*Q*N)]

def subreference_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (p s : A → ℝ) (q a : ℝ), Law p → 0 ≤ q →
    (Fintype.card A : ℝ)*q ≤ a → (∀ i, a ≤ s i) → (∀ i, s i ≤ 1) →
    q*(∑ i, s i) ≤ mean p s

theorem subreference : subreference_stmt := by
  intro A fa p s q a hp hq hc hl hu
  have h : (∑ i, s i) ≤ Fintype.card A := by
    simpa using sum_le_sum (s:=univ) (fun i _ => hu i)
  have lo : a ≤ mean p s := (mean_const hp a).symm.le.trans (mean_le _ _ _ hp hl)
  linarith [mul_le_mul_of_nonneg_left h hq]

def random_contrast_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (p q u : A → ℝ) (t : ℝ), Law p → Law q →
    t*(mean p u-mean q u) ≤ (∑ i, u i^2) + t^2/2

theorem random_contrast : random_contrast_stmt := by
  intro A fa p q u t hp hq
  have step (g : A) : t * (mean p u-u g) ≤ (∑ i, u i^2)+t^2/2 := by
    rcases le_total 0 t with h|h
    · simpa using mix_penalty p (fun _ => 0) u g t hp h (fun _ => le_rfl)
    · have key := mix_penalty p (fun _ => 0) ((-1:ℝ) • u) g (-t) hp
        (neg_nonneg.mpr h) (fun _ => le_rfl)
      rw [mean_smul] at key
      simp at key
      linarith
  have avg := mean_le q (t • ((fun _ => mean p u)-u)) (fun _ => (∑ i, u i^2)+t^2/2)
    hq step
  rw [mean_smul,mean_sub,mean_const hq,mean_const hq] at avg
  exact avg

def killed_contrast_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (d d₀ : S → ℝ) (p q u : Score S A)
    (B : ℝ), Law d → (∀ i, 0 ≤ d₀ i) → (∀ i, d₀ i ≤ d i) →
    (∀ i, Law (p i)) → (∀ i, Law (q i)) → 0 ≤ B →
    mean d (fun i => ∑ a, (u i a)^2) ≤ B^2/2 →
    mean d₀ (mix p u - mix q u) ≤ B

theorem killed_contrast : killed_contrast_stmt := by
  intro S A fs fa d d₀ p q u B hd h0 hh hp hq hb hr
  let g := mix p u - mix q u
  by_contra! h
  change B < mean d₀ g at h
  let t := mean d₀ g
  have ht : 0 < t := hb.trans_lt h
  have key : mean d₀ (t • g) ≤
      mean d ((fun i => ∑ a, (u i a)^2) + fun _ => t^2/2) := by
    apply sum_le_sum
    intro i _
    apply (mul_le_mul_of_nonneg_left (random_contrast (p i) (q i) (u i) t (hp i) (hq i))
      (h0 i)).trans
    exact mul_le_mul_of_nonneg_right (hh i) (by positivity)
  rw [mean_smul,mean_add,mean_const hd] at key
  change t*t ≤ _ at key
  change B < t at h
  nlinarith

def stopped_flow_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (d ν start U R V P : S → ℝ)
    (c γ : ℝ), (∀ i, 0 ≤ ν i) → (∀ i, 0 < ν i → V i ≤ U i) →
    mean d U + mean ν U = c*mean start U + γ*mean d P →
    mean d R + mean ν V - c*mean start U ≤ mean d (R+γ • P-U)

theorem stopped_flow : stopped_flow_stmt := by
  intro S fs d ν start U R V P c γ hn h hu
  have he : mean ν V ≤ mean ν U := by
    apply sum_le_sum
    intro i _
    rcases (hn i).eq_or_lt with hi|hi
    · simp [← hi]
    · exact mul_le_mul_of_nonneg_left (h i hi) hi.le
  rw [mean_sub,mean_add,mean_smul]
  linarith

def shaped_credit_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (p q s u g : A → ℝ) (C Q : ℝ), Law p → Law q →
    (∀ i, 0 ≤ s i) → 0 ≤ Q → 8*Q ≤ C →
    (∀ i, |g i - u i - C*s i/2| ≤ 2*Q*s i) →
    mean p u - mean q u - C*mean q s + (C/4)*mean p s + Q*mean q s ≤
      mean p g - mean q g

theorem shaped_credit : shaped_credit_stmt := by
  intro A fa p q s u g C Q hp hq hs hQ hc h
  have hl : mean p (u + (C/4) • s) ≤ mean p g := by
    apply mean_le _ _ _ hp
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [(abs_le.mp (h i)).1,hs i]
  have hu : mean q g ≤ mean q (u + (C-Q) • s) := by
    apply mean_le _ _ _ hq
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [(abs_le.mp (h i)).2,hs i]
  rw [mean_add,mean_smul] at hl hu
  linarith

def intervalCost {W : Type} (x : ℕ → W → ℝ) (σ : W → ℕ) (w : W) :=
  ∑ i ∈ range (σ w), x i w

def predictable_sum_stmt : Prop :=
  ∀ {W I : Type} [Fintype W] [Fintype I] (p : W → ℝ) (x : ℕ → W → ℝ)
    (σ : W → ℕ) (n : ℕ) (past : ℕ → W → I) (keep : ℕ → I → Prop),
    (∀ w, σ w ≤ n) → (∀ t < n, ∀ w, t < σ w ↔ keep t (past t w)) →
    (∀ t < n, ∀ i, keep t i →
      (∑ w ∈ univ.filter (fun w => past t w=i), p w*x t w) ≤ 0) →
    mean p (intervalCost x σ) ≤ 0

theorem predictable_sum : predictable_sum_stmt := by
  intro W I fw fi p x σ n past keep ht hk hx
  let f := fun t w => if t < σ w then x t w else 0
  have eq : intervalCost x σ = fun w => ∑ t ∈ range n, f t w := by
    funext w
    have he : (range n).filter (fun t => t < σ w) = range (σ w) := by
      ext t
      simp only [mem_filter,mem_range]
      exact and_iff_right_of_imp (fun h => h.trans_le (ht w))
    rw [show (∑ t ∈ range n, f t w) = ∑ t ∈ range n, if t < σ w then x t w else 0
        from rfl,← sum_filter,he]
    rfl
  rw [eq,mean_sum p (range n) f]
  apply sum_nonpos
  intro t h
  let z := fun i w => if past t w=i then p w*f t w else 0
  have regroup : mean p (f t) = ∑ i, ∑ w, z i w := by
    rw [sum_comm]
    simp [z,mean]
  rw [regroup]
  apply sum_nonpos
  intro i _
  unfold z
  rw [← sum_filter]
  by_cases hi : keep t i
  · apply le_trans _ (hx t (mem_range.mp h) i hi)
    apply le_of_eq
    apply sum_congr rfl
    intro w hw
    simp [f,(hk t (mem_range.mp h) w).mpr (by rw [(mem_filter.mp hw).2]; exact hi)]
  · apply le_of_eq
    apply sum_eq_zero
    intro w hw
    have hnot : ¬ t < σ w := by
      rw [hk t (mem_range.mp h) w,(mem_filter.mp hw).2]
      exact hi
    simp [f,hnot]

def stopped_comparison_stmt : Prop :=
  ∀ {W I : Type} [Fintype W] [Fintype I] (p : W → ℝ)
    (gap reg varCost : ℕ → W → ℝ) (σ : W → ℕ) (n : ℕ)
    (past : ℕ → W → I) (keep : ℕ → I → Prop) (C M B : ℝ),
    Law p → (∀ w, σ w ≤ n) → (∀ t < n, ∀ w, t < σ w ↔ keep t (past t w)) →
    (∀ t < n, ∀ i, keep t i →
      (∑ w ∈ univ.filter (fun w => past t w=i),
        p w*(gap t w + (C/4)*M - reg t w + varCost t w)) ≤ 0) →
    (∀ w, intervalCost reg σ w ≤ B + intervalCost varCost σ w) →
    mean p (intervalCost (fun t w => gap t w + (C/4)*M) σ) ≤ B

theorem stopped_comparison : stopped_comparison_stmt := by
  intro W I fw fi p gap reg varCost σ n past keep C M B hp hn ht hk hr
  let x := fun t w => gap t w + (C/4)*M - reg t w + varCost t w
  have h := predictable_sum p x σ n past keep hn ht hk
  have high : mean p (intervalCost x σ + fun _ => B) ≤ B := by
    rw [mean_add,mean_const hp]
    linarith
  apply le_trans _ high
  apply mean_le _ _ _ hp
  intro w
  have he := hr w
  simp only [Pi.add_apply,intervalCost,x,sum_add_distrib,sum_sub_distrib] at he ⊢
  linarith

def overshoot_stmt : Prop :=
  ∀ (x : ℕ → ℝ) (k : ℕ) (b H : ℝ), 0 ≤ b → 0 ≤ H →
    (∀ i < k, x i ≤ H) → (∀ j < k, (∑ i ∈ range j, max (x i) 0) < b) →
    (∑ i ∈ range k, x i) ≤ b+H

theorem overshoot : overshoot_stmt := by
  intro x k b H hb hh hu he
  cases k with
  | zero => simpa using add_nonneg hb hh
  | succ k =>
    rw [sum_range_succ]
    have h := (sum_le_sum (s:=range k) fun i _ => le_max_left (x i) (0:ℝ)).trans
      (he k (Nat.lt_succ_self _)).le
    exact add_le_add h (hu k (Nat.lt_succ_self _))

def stopped_length_stmt : Prop :=
  ∀ {W : Type} [Fintype W] (p : W → ℝ) (w : ℕ → W → ℝ) (σ : W → ℕ)
    (v e C M B H b : ℝ), Law p → 0 ≤ b → 0 ≤ H →
    (∀ u, ∀ i < σ u, w i u - v ≤ H) →
    (∀ u, ∀ k < σ u, (∑ i ∈ range k, max (w i u-v) 0) < b) →
    mean p (intervalCost (fun i u => v+e-w i u+C/4*M) σ) ≤ B →
    (e+C/4*M)*mean p (fun u => (σ u:ℝ)) ≤ b+H+B

theorem stopped_length : stopped_length_stmt := by
  intro W fw p w σ v e C M B H b hp hb hH hu he h
  let cost := intervalCost (fun i u => v+e-w i u+C/4*M) σ
  have hw : mean p ((e+C/4*M) • fun u => (σ u:ℝ)) ≤
      mean p (cost + fun _ => b+H) := by
    apply mean_le _ _ _ hp
    intro u
    have key := overshoot (fun i => w i u - v) (σ u) b H hb hH (hu u) (he u)
    simp only [Pi.smul_apply, Pi.add_apply,smul_eq_mul,cost,intervalCost,sum_add_distrib,
      sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at key ⊢
    linarith
  rw [mean_smul,mean_add,mean_const hp] at hw
  unfold cost at hw
  linarith

def expected_fraction_stmt : Prop :=
  ∀ H N Q L M k : ℝ, 1 ≤ H → 1 ≤ N → 0 < Q → 0 < L → 0 ≤ M →
    (16*(H+3)/√N+(128*Q*L)/4*M)*k ≤ √N+H+1+4*Q*N*L*M →
    k ≤ N/8

theorem expected_fraction : expected_fraction_stmt := by
  intro H N Q L M k hh hn hq hl hm h
  have hp : 0 < N := by linarith
  have hs : 1 ≤ √N := by simpa using Real.sqrt_le_sqrt hn
  have eq : N/√N = √N := by
    rw [div_eq_iff (by positivity),← sq,Real.sq_sqrt hp.le]
  have he : 16*(H+3)/√N * N = 16*(H+3)*√N := by
    rw [div_mul_eq_mul_div, mul_div_assoc,eq]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*(H+3)/√N+(128*Q*L)/4*M)
  apply h.trans
  rw [← mul_div_assoc,add_mul _ _ N,he]
  nlinarith

def stopped_failure_stmt : Prop :=
  ∀ {W : Type} [Fintype W] (p : W → ℝ) (σ : W → ℕ)
    (bad : Finset W) (N : ℕ), Law p → 0 < N →
    (∀ w ∈ bad, σ w=N) → mean p (fun w => (σ w:ℝ)) ≤ (N:ℝ)/8 →
    (∑ w ∈ bad, p w) ≤ 1/8

theorem stopped_failure : stopped_failure_stmt := by
  intro W fw p σ bad N hp hn ht h
  have he : (∑ w ∈ bad, p w)*(N:ℝ) ≤ mean p (fun w => (σ w:ℝ)) := by
    rw [sum_mul]
    have eq : (∑ w ∈ bad, p w*(N:ℝ)) = ∑ w ∈ bad, p w*(σ w:ℝ) :=
      sum_congr rfl fun w hw => by rw [ht w hw]
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ =>
      mul_nonneg (hp.1 w) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
  linarith

def event_break_stmt : Prop :=
  ∀ {W : Type} [Fintype W] (p : W → ℝ) (σ : W → ℕ)
    (N : ℕ) (v b : ℝ) (xs : ℕ → W → ℝ) (test budget : W → Prop),
    Law p → 0 < N → (∀ w, σ w ≤ N) →
    (∀ w, σ w < N → ¬ test w ∨ ¬ budget w ∨
      b ≤ ∑ i ∈ range (σ w), max (xs i w-v) 0) →
    mean p (fun w => (σ w:ℝ)) ≤ (N:ℝ)/8 →
    (∑ w ∈ univ.filter (fun w => test w ∧ budget w ∧
      (∑ i ∈ range N, max (xs i w-v) 0) < b), p w) ≤ 1/8

theorem event_break : event_break_stmt := by
  intro W fw p σ N v b xs test budget hp hn ht he h
  apply stopped_failure p σ _ N hp hn _ h
  intro w hw
  obtain ⟨good,ok,hsmall⟩ := (mem_filter.mp hw).2
  apply (ht w).eq_or_lt.resolve_right
  intro hlt
  have low := ((he w hlt).resolve_left (not_not.mpr good)).resolve_left (not_not.mpr ok)
  exact (not_le.mpr hsmall) (low.trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (ht w)) fun _ _ _ => le_max_right _ _))

def levelWidth (a : ℝ) (j : ℕ) := (2:ℝ)^j*a

def inBand (z a : ℝ) (j : ℕ) :=
  levelWidth a j ≤ z ∧ z < 2*levelWidth a j

def level_cover_stmt : Prop :=
  ∀ z a : ℝ, 0 < a → ∀ k : ℕ, a ≤ z → z < levelWidth a k →
    ∃ j ∈ range k, inBand z a j

theorem level_cover : level_cover_stmt := by
  intro z a _ k hl hu
  induction k with
  | zero => exact ((not_lt_of_ge hl) (by simpa [levelWidth] using hu)).elim
  | succ k ih =>
    by_cases h : z < levelWidth a k
    · obtain ⟨j,hj,hb⟩ := ih h
      exact ⟨j,range_mono (Nat.le_succ k) hj,hb⟩
    · refine ⟨k,mem_range.mpr (Nat.lt_succ_self _),le_of_not_gt h,?_⟩
      unfold levelWidth at hu ⊢
      rw [pow_succ] at hu
      linarith

def group {I : Type} [Fintype I] (z : I → ℝ) (a : ℝ) (j : ℕ) :=
  univ.filter (fun i => inBand (z i) a j)

def mass_split_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (z : I → ℝ) (a : ℝ) (l : ℕ),
    0 < a → (∀ i, z i < levelWidth a l) →
    (∑ i, z i) ≤ Fintype.card I*a +
      ∑ j ∈ range l, (group z a j).card * (2*levelWidth a j)

theorem mass_split : mass_split_stmt := by
  intro I fi z a l ha h
  let f := fun i j => if inBand (z i) a j then 2*levelWidth a j else 0
  have positive (i : I) (j : ℕ) (_ : j ∈ range l) : 0 ≤ f i j := by
    unfold f levelWidth
    split <;> positivity
  have step (i : I) : z i ≤ a + ∑ j ∈ range l, f i j := by
    rcases le_total (z i) a with hl|hl
    · exact hl.trans (le_add_of_nonneg_right (sum_nonneg (positive i)))
    obtain ⟨j,hj,hg⟩ := level_cover (z i) a ha l hl (h i)
    have hz := single_le_sum (positive i) hj
    have hx : f i j = 2*levelWidth a j := if_pos hg
    exact (hg.2.le.trans (hx.ge.trans hz)).trans (le_add_of_nonneg_left ha.le)
  refine (sum_le_sum (s:=univ) fun i _ => step i).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold f group
  rw [← sum_filter,sum_const,nsmul_eq_mul]

def dyadic_winners_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (z : I → ℝ) (l : ℕ) (N : ℝ),
    0 < N → (Fintype.card I : ℝ) = N → 0 < l →
    (∀ i, z i < levelWidth (1/(2*√N)) l) → √N ≤ ∑ i, z i →
    ∃ j ∈ range l, 1/(4*l*levelWidth (1/(2*√N)) j*√N) ≤
      (group z (1/(2*√N)) j).card / N

theorem dyadic_winners : dyadic_winners_stmt := by
  intro I fi z l N hn hc hl h hs
  let a := 1/(2*√N)
  have ha : 0 < a := by unfold a; positivity
  have hb := hs.trans (mass_split z a l ha h)
  rw [hc, show N*a = √N/2 by
    unfold a
    field_simp
    nlinarith [Real.sq_sqrt hn.le]] at hb
  by_contra! hno
  have hlt (j : ℕ) (hj : j ∈ range l) :
      (group z a j).card * (2*levelWidth a j) < √N/(2*(l:ℝ)) := by
    have hk : 0 < levelWidth a j := by unfold levelWidth; positivity
    have key : (group z a j).card / N < 1/(4*l*levelWidth a j*√N) := hno j hj
    rw [div_lt_div_iff₀ hn (by positivity)] at key
    rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg N)
    linarith [Real.sq_sqrt hn.le]
  have key := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hl.ne') hlt
  rw [sum_const,card_range,nsmul_eq_mul,
    show (l:ℝ)*(√N/(2*(l:ℝ))) = √N/2 by field_simp] at key
  linarith

def miss_bound_stmt : Prop :=
  ∀ (p d : ℝ) (n : ℕ), 0 < d → 1/d ≤ p → p ≤ 1 →
    d*Real.log 16 ≤ n → (1-p)^n ≤ 1/16

theorem miss_bound : miss_bound_stmt := by
  intro p d n hd hl hu hn
  have hs : Real.log 16 ≤ (n:ℝ)*p := by
    have he := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)
    rw [← mul_div_assoc,mul_one] at he
    exact ((le_div_iff₀ hd).mpr (by linarith)).trans he
  have h : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr hu) h n).trans
  rw [← Real.exp_nat_mul]
  apply (Real.exp_le_exp.mpr (by linarith : (n:ℝ)*(-p) ≤ -Real.log 16)).trans
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

def lower_confidence_stmt : Prop :=
  ∀ {I : Type} (w y s : I → ℝ) (v : ℝ) (i j : I),
    (∀ k, |w k-y k| ≤ s k/8) → v+s i ≤ w i →
    y i-s i/8 ≤ y j-s j/8 → v ≤ w j

theorem lower_confidence : lower_confidence_stmt := by
  intro I w y s v i j h he hj
  linarith [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1,abs_nonneg (w i-y i),h i]

def validation_count_stmt : Prop :=
  ∀ (N H m E : ℝ), 0 < N → 0 ≤ H → 0 < E → 0 < m →
    (H+1)^2 / (2*(1/(2*√N))^2) * Real.log (2*m/(1/(64*E))) =
      2*N*(H+1)^2*Real.log (128*m*E)

theorem validation_count : validation_count_stmt := by
  intro N H m E hn _ he _
  have eq : 2*m/(1/(64*E)) = 128*m*E := by field_simp; ring
  rw [eq]
  congr 1
  field_simp
  all_goals rw [Real.sq_sqrt hn.le]

def scale_sums_stmt : Prop :=
  ∀ (l : ℕ) (a : ℝ), 0 < a →
    (∑ j ∈ range l, 1/levelWidth a j) ≤ 2/a ∧
    (∑ j ∈ range l, 1/(levelWidth a j)^2) ≤ 2/a^2 ∧
    (∑ j ∈ range l, levelWidth a j) ≤ levelWidth a l

theorem scale_sums : scale_sums_stmt := by
  intro l a ha
  let f := levelWidth a
  have hp (i : ℕ) : 0 < f i := by unfold f levelWidth; positivity
  have h2 (i : ℕ) : f (i+1) = 2*f i := by unfold f levelWidth; rw [pow_succ]; ring
  have e : f 0 = a := by simp [f,levelWidth]
  have s1 (i : ℕ) : 1/f i = 2/f i - 2/f (i+1) := by rw [h2]; ring
  have s2 (i : ℕ) : 1/(f i)^2 ≤ 2/(f i)^2 - 2/(f (i+1))^2 := by
    have h := hp i
    rw [h2]
    field_simp
    norm_num
  have s3 (i : ℕ) : f i = f (i+1) - f i := by rw [h2]; ring
  refine ⟨?_,?_,?_⟩
  · rw [sum_congr rfl (fun i _ => s1 i),sum_range_sub' (fun i => 2/f i),e]
    exact sub_le_self _ (div_nonneg (by norm_num) (hp _).le)
  · apply (sum_le_sum (s:=range l) fun i _ => s2 i).trans
    rw [sum_range_sub' (fun i => 2/(f i)^2),e]
    exact sub_le_self _ (by positivity)
  · rw [sum_congr rfl (fun i _ => s3 i),sum_range_sub f,e]
    exact sub_le_self _ ha.le

def validation_budget_stmt : Prop :=
  ∀ (l : ℕ) (a K R : ℝ) (count cost : ℕ → ℝ),
    0 < a → 0 ≤ K → 0 ≤ R →
    (∀ j < l, count j ≤ K * levelWidth a j + 1) →
    (∀ j < l, 0 ≤ cost j) → (∀ j < l, cost j ≤ R/(levelWidth a j)^2+1) →
    (∑ j ∈ range l, count j * cost j) ≤
      K*R*(2/a) + R*(2/a^2) + K*levelWidth a l + l

theorem validation_budget : validation_budget_stmt := by
  intro l a K R count cost ha hk hr hc he h
  have step (j : ℕ) (hj : j ∈ range l) :
      count j * cost j ≤ K*R*(1/levelWidth a j) + R*(1/(levelWidth a j)^2) +
        K*levelWidth a j + 1 := by
    have hp : 0 < levelWidth a j := by unfold levelWidth; positivity
    have hh := mem_range.mp hj
    apply (mul_le_mul (hc j hh) (h j hh) (he j hh) (by positivity)).trans_eq
    field_simp
    ring
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,mul_one]
  obtain ⟨h1,h2,h3⟩ := scale_sums l a ha
  gcongr

def cap_tail_stmt : Prop :=
  ∀ (γ H F : ℝ) (k : ℕ), 0 ≤ γ → 0 < H → 0 < F →
    γ = 1-1/H → H*Real.log (32*F) ≤ k → F*γ^k ≤ 1/32

theorem cap_tail : cap_tail_stmt := by
  intro γ H F k hg hh hf he hk
  have hm : γ ≤ Real.exp (-(1/H)) := by linarith [Real.add_one_le_exp (-(1/H))]
  have hb := pow_le_pow_left₀ hg hm k
  rw [← Real.exp_nat_mul] at hb
  have ht : (k:ℝ)*(-(1/H)) ≤ -Real.log (32*F) := by
    field_simp
    linarith
  have hl := hb.trans (Real.exp_le_exp.mpr ht)
  rw [Real.exp_neg,Real.exp_log (by positivity)] at hl
  apply (mul_le_mul_of_nonneg_left hl hf.le).trans_eq
  field_simp

def attempt_union_stmt : Prop :=
  ∀ a b c d : ℝ, a ≤ 1/8 → b ≤ 1/32 → c ≤ 1/16 → d ≤ 1/16 →
    a+b+c+d ≤ 1/2

theorem attempt_union : attempt_union_stmt := by
  intro a b c d ha hb hc hd
  linarith

def repeat_conditionally_stmt : Prop :=
  ∀ (p : ℕ → ℝ) (E : ℝ) (m : ℕ), 0 < E → p 0 ≤ 1 →
    (∀ j < m, p (j+1) ≤ p j/2) → 64*E ≤ (2:ℝ)^m →
    p m ≤ 1/(64*E)

theorem repeat_conditionally : repeat_conditionally_stmt := by
  intro p E m he hp h h2
  have key (i : ℕ) (hi : i ≤ m) : p i ≤ 1/(2:ℝ)^i := by
    induction i with
    | zero => simpa using hp
    | succ i ih =>
      apply (h i hi).trans
      apply (div_le_div_of_nonneg_right (ih (Nat.le_of_succ_le hi)) (by norm_num : (0:ℝ)≤2)).trans_eq
      rw [pow_succ]
      ring
  exact (key m le_rfl).trans (one_div_le_one_div_of_le (by positivity) h2)

/- Selection at the three different comparisons. -/
def one_estimate_stmt : Prop :=
  ∀ {I : Type} (v y : I → ℝ) (a : ℝ) (j : I), (∀ i, |v i-y i| ≤ a) →
    (∀ i, y i ≤ y j) → ∀ i, v i ≤ v j+2*a

theorem one_estimate : one_estimate_stmt := by
  intro I v y a j h hy i
  linarith [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1,hy i]

def one_bonus_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p s a b : S → ℝ) (N C : ℝ),
    Law p → 0 < N → 0 ≤ C → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ C*s i) →
    (∀ i, (s i)^2 ≤ 1/N + 2*a i) →
    (mean p b)^2 ≤ C^2*(1/N+2*mean p a)

theorem one_bonus : one_bonus_stmt := by
  intro S fs p s a b N C hp _ hc hb h h2
  have k : mean p (fun i => b i^2) ≤
      mean p ((C^2) • ((fun _ => 1/N) + (2:ℝ) • a)) := by
    apply mean_le _ _ _ hp
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply (pow_le_pow_left₀ (hb i) (h i) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (h2 i) (sq_nonneg _)
  rw [mean_smul,mean_add,mean_smul,mean_const hp] at k
  exact (second_mean p b hp).trans k

def cheap_policy_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (b m : I → ℝ) (N J C : ℝ),
    0 < N → (Fintype.card I : ℝ) = N → 0 ≤ J → 0 ≤ C →
    (∀ i, b i^2 ≤ C^2*(1/N+2*m i)) → (∑ i, m i) ≤ 128*J →
    ∃ i, b i ≤ C * √(1+256*J)/√N

theorem cheap_policy : cheap_policy_stmt := by
  intro I fi b m N J C hn hc hj hc' h hs
  by_contra! hno
  have he : (C * √(1+256*J)/√N)^2 = C^2*(1+256*J)/N := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hn.le]
  have step (i : I) (_ : i ∈ univ) : C^2*(1+256*J)/N < C^2*(1/N+2*m i) :=
    he.ge.trans_lt ((pow_lt_pow_left₀ (hno i) (by positivity) (by decide : 2 ≠ 0)).trans_le (h i))
  have hi : 0 < Fintype.card I := Nat.cast_pos.mp (by rw [hc]; exact hn : (0:ℝ)<Fintype.card I)
  have key := sum_lt_sum_of_nonempty (Fintype.card_pos_iff.mp hi |>.elim
    fun i => ⟨i,mem_univ _⟩ : (univ : Finset I).Nonempty) step
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,hc,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne'] at key
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg C)]

def hybrid_rate_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (b m v y : I → ℝ) (N J C H B cmp out : ℝ)
    (j : I), 0 < N → (Fintype.card I : ℝ) = N → 0 ≤ J → 0 ≤ C → 0 < H →
    (∀ i, b i^2 ≤ C^2*(1/N+2*m i)) → (∑ i, m i) ≤ 128*J →
    (∀ i, cmp/H - v i ≤ B+16*(H+3)/√N+1/√N+b i) →
    (∀ i, |v i-y i| ≤ 1/(2*√N)) → (∀ i, y i ≤ y j) →
    v j ≤ out/H+1/√N →
    cmp-out ≤ H*B+H/√N*(16*(H+3)+3+C*√(1+256*J))

theorem hybrid_rate : hybrid_rate_stmt := by
  intro I fi b m v y N J C H B cmp out j hn hI hj hc hh h1 h2 h3 h4 hy hlast
  obtain ⟨i,hi⟩ := cheap_policy b m N J C hn hI hj hc h1 h2
  have he := one_estimate v y _ j h4 hy i
  have hz : (cmp-out)/H ≤ B+(16*(H+3)+3+C*√(1+256*J))/√N := by
    rw [sub_div]
    rw [div_eq_mul_inv] at hi
    have hm := h3 i
    simp only [div_eq_mul_inv,mul_inv_rev] at hm he hlast ⊢
    linarith
  rw [div_le_iff₀ hh] at hz
  exact hz.trans_eq (by ring)

/- Accuracy lower bound from a two-action transition experiment. -/
def divergenceBern (p q : ℝ) :=
  p*Real.log (p/q)+(1-p)*Real.log ((1-p)/(1-q))

def binary_upper_stmt : Prop :=
  ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
    divergenceBern p q ≤ (p-q)^2/(q*(1-q))

theorem binary_upper : binary_upper_stmt := by
  intro p q hp hu hq hv
  have pp := sub_pos.mpr hu
  have pq := sub_pos.mpr hv
  unfold divergenceBern
  have he := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le
  have he' := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos pp pq)) pp.le
  apply (add_le_add he he').trans_eq
  field_simp
  ring

def paired_binary_stmt : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/4 →
    divergenceBern (1/2+a) (1/2-a) ≤ 32*a^2

theorem paired_binary : paired_binary_stmt := by
  intro a ha h
  refine (binary_upper _ _ (by linarith) (by linarith) (by linarith) (by linarith)).trans ?_
  have he : 1/8 ≤ (1/2-a)*(1-(1/2-a)) := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg a)]

def recommendation_test_stmt : Prop :=
  ∀ (e r s : ℝ), 0 < e →
    1/2-((1-r)*(1/2)+r*(1/2-4*e)) ≤ e →
    (1/2+4*e)-((1-s)*(1/2)+s*(1/2+4*e)) ≤ e →
    r ≤ 1/4 ∧ 3/4 ≤ s

theorem recommendation_test : recommendation_test_stmt := by
  intro e r s he h h'
  constructor <;> apply le_of_mul_le_mul_left _ he <;> linarith

def accuracy_lower_stmt : Prop :=
  ∀ (e T p q D : ℝ), 0 < e → e ≤ 1/16 → 0 ≤ T →
    3/4 ≤ p → q ≤ 1/4 → 2*(p-q)^2 ≤ D →
    D ≤ T*divergenceBern (1/2+4*e) (1/2-4*e) →
    1/(1024*e^2) ≤ T

theorem accuracy_lower : accuracy_lower_stmt := by
  intro e T p q D he hu ht hp hq h h'
  have hb := mul_le_mul_of_nonneg_left
    (paired_binary (4*e) (by positivity) (by linarith)) ht
  have hl : 1/4 ≤ (p-q)^2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

def action_variance_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (j : A) (a q : ℝ),
    let n := (Fintype.card A : ℝ)
    (∑ k, ((if k=j then a else 0)-q*a)^2) / n =
      a^2*((n-1)/n^2+(q-1/n)^2)

theorem action_variance : action_variance_stmt := by
  intro A fa j a q
  have hn : 0 < (Fintype.card A:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  have step (k : A) : ((if k=j then a else 0)-q*a)^2 =
      (if k=j then a^2-2*q*a^2 else 0) + q^2*a^2 := by
    split <;> ring
  dsimp only
  simp_rw [step]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  simp only [sum_ite_eq',mem_univ,if_true]
  field_simp
  ring

def transfer_obstruction_stmt : Prop :=
  ∀ n q γ a : ℝ, 2 ≤ n → 1/2 ≤ γ → γ ≤ 1 → 0 < a →
    |q-1/n| ≤ 1/(4*n) →
    γ*a^2*((n-1)/n^2+(q-1/n)^2) ≤ 2*a^2/n ∧ 3*γ*a/8 ≤ γ*a*(1-q)

theorem transfer_obstruction : transfer_obstruction_stmt := by
  intro n q γ a hn hl hu ha h
  have hp : 0 < n := by linarith
  have hg : 0 < γ := by linarith
  have hv := sq_le_sq.mpr (h.trans (le_abs_self _))
  constructor
  · have hd : (n-1)/n^2 + (1/(4*n))^2 ≤ 2/n := by field_simp; linarith
    apply (mul_le_mul_of_nonneg_left ((add_le_add_left hv _).trans hd)
      (show 0 ≤ γ*a^2 by positivity)).trans
    field_simp
    linarith
  · have hq := (abs_le.mp h).2
    field_simp at hq
    have hc : q ≤ 5/8 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ γ*a)]

/- Backward existence, including horizon zero, without a fixed point
assumption for the returned value fields. -/
def backward_existence_stmt : Prop :=
  ∀ {E : Type} [Zero E] (F : ℕ → E → E) (H : ℕ),
    ∃ x : ℕ → E, x H = 0 ∧ ∀ h < H, x h = F h (x (h+1))

theorem backward_existence : backward_existence_stmt := by
  intro E ze F H
  have claim (k : ℕ) (hk : k ≤ H) :
      ∃ x : ℕ → E, x H = 0 ∧ ∀ h, k ≤ h → h < H → x h = F h (x (h+1)) := by
    induction hk using Nat.decreasingInduction with
    | self => exact ⟨0,rfl,by intro h h1 h2; omega⟩
    | of_succ k h ih =>
      obtain ⟨x,hx,he⟩ := ih
      let y := fun j => if j=k then F k (x (k+1)) else x j
      refine ⟨y,by simp [y,h.ne',hx],?_⟩
      intro j hj hH
      rcases hj.eq_or_lt with h0|hle
      · subst j
        simp [y]
      · simpa [y,hle.ne',(show j+1≠k by omega)] using he j hle hH
  obtain ⟨x,hx,he⟩ := claim 0 (Nat.zero_le _)
  exact ⟨x,hx,fun h => he h (Nat.zero_le h)⟩

def execution_exists_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H : ℕ) (r : Field S A),
    ∃ q v, Executes m H r q ∧ Follows m H (policy m q) r v

theorem execution_exists : execution_exists_stmt := by
  intro S A fs m H r
  let F := fun (h : ℕ) (x : Score S A) =>
    (m.layer h).project (r h + look (m.layer h) (atRule ((m.layer (h+1)).pick x) x))
  obtain ⟨q,hq,hq'⟩ := backward_existence F H
  let G := fun (h : ℕ) (u : S → ℝ) =>
    atRule (policy m q h) (r h + look (m.layer h) u)
  obtain ⟨v,hv,hv'⟩ := backward_existence G H
  exact ⟨q,v,⟨hq,fun h he => (hq' h he).symm⟩,hv,hv'⟩

def backward_unique_stmt : Prop :=
  ∀ {E : Type} [Zero E] (F : ℕ → E → E) (H : ℕ) (x y : ℕ → E),
    x H = 0 → y H = 0 → (∀ h < H, x h = F h (x (h+1))) →
    (∀ h < H, y h = F h (y (h+1))) →
      (fun i : Fin (H+1) => x i) = (fun i : Fin (H+1) => y i)

theorem backward_unique : backward_unique_stmt := by
  intro E ze F H x y hx hy h1 h2
  have point (j : ℕ) (hj : j ≤ H) : x j = y j := by
    induction hj using Nat.decreasingInduction with
    | self => exact hx.trans hy.symm
    | of_succ h hh ih => rw [h1 h hh,h2 h hh,ih]
  exact funext (fun i => point i (Nat.le_of_lt_succ i.isLt))

def strict_test_weak_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H : ℕ), Safe m H →
    ∀ r q, Executes m H r q → (∀ h < H, ∀ i a, r h i a ∈ Set.Icc (0:ℝ) 1) →
    ∀ c ∈ Set.Icc (0:ℝ) H, c ≤ forecast m q → c ≤ pay m H (policy m q) r

theorem strict_test_weak : strict_test_weak_stmt := by
  intro S A fs m H hs r q he hr c hc hf
  by_contra! h
  obtain ⟨x,hl,hu⟩ := exists_between h
  have h0 : 0 ≤ pay m H (policy m q) r := sum_nonneg fun t ht =>
    sum_nonneg fun i _ => mul_nonneg ((law_at_time _ _ _).1 i) (hr t (mem_range.mp ht) i _).1
  exact (not_le.mpr hl) (hs r q he hr x ⟨h0.trans hl.le,hu.le.trans hc.2⟩ (hu.trans_le hf))

def randomized_entry_stmt : Prop :=
  ∀ p c g v H : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ H →
    p*v+(1-p)*c-max g c ≤ p*(v-g) ∧ p*H ≤ √(p*H*(H+1))

theorem randomized_entry : randomized_entry_stmt := by
  intro p c g v H hp hu hh
  constructor
  · linarith [mul_le_mul_of_nonneg_left (le_max_left g c) hp,
      mul_le_mul_of_nonneg_left (le_max_right g c) (sub_nonneg.mpr hu)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def half_defect_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (x z : Field S A)
    (H : ℕ) (u : ℝ), 0 < H → ImagePlan m H x →
    (∀ h < H, (m.layer h).project (z h) = 0) →
    (∀ h < H, ∀ i a, |z h i a| ≤ 1) →
    0 ≤ u → u < pay m H (policy m x) z/2 →
    ∃ r q c, Executes m H r q ∧ (∀ h < H, ∀ i a, r h i a ∈ Set.Icc (0:ℝ) 1) ∧
      c ∈ Set.Icc (0:ℝ) H ∧ c < forecast m q ∧ u < c - pay m H (policy m q) r

theorem half_defect : half_defect_stmt := by
  intro S A fs fa m x z H u hp hx hz hu h0 h
  let D := pay m H (policy m x) z
  have hd : 0 < D := by unfold D; linarith
  obtain ⟨b,hb,hb'⟩ := exists_between
    (show u/D < (1:ℝ)/2 from (div_lt_iff₀ hd).mpr (by unfold D; linarith))
  exact shortfall m x z H b u hp hx (le_trans (div_nonneg h0 hd.le) hb.le)
    hb' hz hu h0 ((div_lt_iff₀ hd).mp hb)

def perturbation_fit_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H : ℕ) (q r : Field S A),
    ImagePlan m H q →
    let e := fun h => q h - (m.layer h).project (backed m r (traceValue m q) h)
    Executes m H (r+e) q

theorem perturbation_fit : perturbation_fit_stmt := by
  intro S A fs m H q r h
  refine ⟨h.1,fun k hk => ?_⟩
  simp only [backed,Pi.add_apply,map_add,map_sub,(m.layer k).idem,h.2 k hk]
  abel

lemma average_radius {S : Type} [Fintype S] {d : S → ℝ} (hd : Law d)
    (x y : S → ℝ) (a : ℝ) (h : ∀ j, |x j-y j| ≤ a) :
    |mean d x - mean d y| ≤ a := by
  rw [← mean_sub, abs_le]
  exact ⟨(mean_const hd (-a)).symm.le.trans
    (mean_le _ _ _ hd (fun i => (abs_le.mp (h i)).1)),
    (mean_le _ _ _ hd (fun i => (abs_le.mp (h i)).2)).trans_eq (mean_const hd a)⟩

def suffix_radius_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H : ℕ) (p : ℕ → Rule S A)
    (r r' : Field S A) (v v' : ℕ → S → ℝ) (b : ℕ → ℝ),
    Follows m H p r v → Follows m H p r' v' → b H = 0 →
    (∀ h < H, ∀ i a, |r h i a - r' h i a| ≤ b h - b (h+1)) →
    ∀ h < H, ∀ i a, |backed m r v h i a - backed m r' v' h i a| ≤ b h

theorem suffix_radius : suffix_radius_stmt := by
  intro S A fs m H p r z v u b hv hu hb hr
  have step (k : ℕ) (hk : k < H) (h : ∀ j, |v (k+1) j-u (k+1) j| ≤ b (k+1))
      (i : S) (a : A) :
      |backed m r v k i a - backed m z u k i a| ≤ b k := by
    have he := average_radius ((m.layer k).normed i a) _ _ _ h
    simp only [backed,look,Pi.add_apply]
    rw [abs_le]
    have hm := abs_le.mp (hr k hk i a)
    obtain ⟨_,_⟩ := abs_le.mp he
    constructor <;> linarith
  have value (k : ℕ) (hk : k ≤ H) : ∀ j, |v k j - u k j| ≤ b k := by
    induction hk using Nat.decreasingInduction with
    | self => simp [hv.1,hu.1,hb]
    | of_succ k hk ih =>
      intro i
      rw [hv.2 k hk,hu.2 k hk]
      exact step k hk ih i (p k i)
  exact fun k hk => step k hk (value (k+1) hk)

def stability_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (m : Model S A) (H h : ℕ)
    (x r z q : Field S A) (v u : ℕ → S → ℝ) (b : ℕ → ℝ) (K : ℝ),
    h < H → Calibrated m H → ImagePlan m H x → Executes m H z q →
    Follows m H (policy m q) r v → Follows m H (policy m q) z u → b H = 0 →
    (∀ k < H, ∀ i a, |r k i a - z k i a| ≤ b k - b (k+1)) →
    (∀ y : Score S A, (∀ i a, |y i a| ≤ b h) → ∀ i a, |(m.layer h).project y i a| ≤ K*b h) →
    ∀ i, 0 < occ m (policy m x) h i → ∀ a,
    trueFit m r v h i a ≤ trueFit m r v h i (policy m q h i)+2*K*b h

theorem stability : stability_stmt := by
  intro S A fs m H h x r z q v u b K hh hc hx he hv hu hb hr hp i hi a
  have key := projected_greedy m H h x z q u hh hc he hu hx i hi a
  have h0 := hp (backed m r v h-backed m z u h)
    (suffix_radius m H _ r z v u b hv hu hb hr h hh) i
  simp only [map_sub,Pi.sub_apply] at h0
  unfold trueFit at *
  linarith [(abs_le.mp (h0 a)).2,(abs_le.mp (h0 (policy m q h i))).1]

/- Both outcomes of the projection test occur with the same dynamics.
The rejected model reads the true-action reward into both coordinates,
then a tied score selects false. -/
def copyTrue : Score Unit Bool →ₗ[ℝ] Score Unit Bool where
  toFun x := fill (x () true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tinyLayer (P : Score Unit Bool →ₗ[ℝ] Score Unit Bool)
    (hi : ∀ x, P (P x) = P x) (hc : ∀ c, P (fill c) = fill c) : Layer Unit Bool where
  move _ _ _ := 1
  normed _ _ := by simp [Law]
  project := P
  idem := hi
  const := hc
  pick x i := if x i false < x i true then true else false
  top := by
    intro q i a
    split <;> cases a <;> linarith
  ties := by
    intro q c t ht
    funext i
    simp only [fill,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ ht]

def oneState (l : Layer Unit Bool) : Model Unit Bool where
  start _ := 1
  normed := by simp [Law]
  layer _ := l

def badModel := oneState (tinyLayer copyTrue (fun _ => rfl) (fun _ => rfl))

def goodModel :=
  oneState (tinyLayer LinearMap.id (fun _ => rfl) (fun _ => rfl))

def full_safe_stmt : Prop :=
  ∀ H, Safe goodModel H

theorem full_safe : full_safe_stmt := by
  intro H
  apply (outside_iff goodModel H).mpr
  intro x _ h _ z
  rfl

def bad_payoff : Field Unit Bool := fun _ _ a => if a then 1 else 0
def bad_scores : Field Unit Bool := fun h => if h = 0 then fill 1 else 0

def false_entry_stmt : Prop :=
  Executes badModel 1 bad_payoff bad_scores ∧ forecast badModel bad_scores = 1 ∧
    pay badModel 1 (policy badModel bad_scores) bad_payoff = 0 ∧ ¬ Calibrated badModel 1

theorem false_entry : false_entry_stmt := by
  have he : Executes badModel 1 bad_payoff bad_scores := by
    refine ⟨by simp [bad_scores],fun h hh => ?_⟩
    have hk : h=0 := by omega
    subst h
    funext i a
    simp [badModel,oneState,tinyLayer,copyTrue,backed,bad_payoff,bad_scores,
      fill,look,traceValue,atRule,mean]
  have hf : forecast badModel bad_scores = 1 := by
    simp [forecast,badModel,oneState,traceValue,atRule,bad_scores,mean,fill]
  have hp : pay badModel 1 (policy badModel bad_scores) bad_payoff = 0 := by
    simp [pay,policy,badModel,oneState,tinyLayer,bad_payoff,bad_scores,mean,atRule,fill]
  refine ⟨he,hf,hp,fun h => ?_⟩
  have key := (greedy_optimal _ _ h _ _ he).1
  linarith

/- Combining the moment calculations. The input scale B can include
the uncertainty of the frozen design. -/
def multilevel_prediction_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (l : ℕ) (p b : I → ℝ) (x : ℕ → I → ℝ)
    (t W B s Q : ℝ), 0 < l → Law p → 0 ≤ B → B ≤ Q → 0 ≤ s →
    1 ≤ (2:ℝ)^l*s^2 → 2*W^2+12*l*B^2 ≤ Q^2 →
    mean p b = mean p (x 0) → mean p (fun i => b i^2) ≤ W^2 →
    (∀ j ≤ l, (2:ℝ)^j*loss2 p (x j) t ≤ B^2*2^l*s^2) →
    |(∑ j ∈ range l, mass l j * mean p (increment l j b x))-t| ≤ Q*s ∧
    (∑ j ∈ range l, mass l j * mean p (fun i => (increment l j b x i)^2))
      ≤ Q^2*2^l*s^2

theorem multilevel_prediction : multilevel_prediction_stmt := by
  intro I fi l p b x t W B s Q hl hp hb hq hs hf hv hx hw he
  constructor
  · rw [mixture_mean l p b x hl hx]
    exact (terminal_bias p (x l) t B s (2^l) hp (by positivity) hb hs (he l le_rfl)).trans
      (mul_le_mul_of_nonneg_right hq hs)
  · apply (mixture_variance l p b x t W (B^2*2^l*s^2) hl hp (by positivity) hw he).trans
    linarith [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (2:ℝ)^l*s^2),
      mul_le_mul_of_nonneg_left hf (sq_nonneg W)]

def width_constant_stmt : Prop :=
  ∀ (B W H : ℝ) (l : ℕ), 0 ≤ B → 0 ≤ W → 0 ≤ H →
    let Q := 10*(B+H+W+1)*√((l:ℝ)+1)
    B ≤ Q ∧ H ≤ Q ∧ 2*W^2+12*l*B^2 ≤ Q^2

theorem width_constant : width_constant_stmt := by
  intro B W H l hb hw hh
  have h1 : 1 ≤ √((l:ℝ)+1) := by
    simp
  dsimp only
  refine ⟨by nlinarith,by nlinarith,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h : 2*W^2 + 12*B^2 ≤ (10*(B+H+W+1))^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg l),
    mul_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l) (sq_nonneg W)]

def solver_gap_stmt : Prop :=
  ∀ H N B c w u v y z : ℝ, 0 < N →
    v = c-B-16*(H+3)/√N → v ≤ w → |w-y| ≤ 1/(2*√N) →
    y ≤ z → |u-z| ≤ 1/(2*√N) → c-u ≤ B+16*(H+3)/√N+1/√N

theorem solver_gap : solver_gap_stmt := by
  intro H N B c w u v y z _ hv hl hw hed hu
  have h : 1/√N = 2*(1/(2*√N)) := by ring
  linarith [(abs_le.mp hw).2,(abs_le.mp hu).1]

def projected_equivalence_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (m : Model S A) (H : ℕ),
    (Safe m H ↔ CalibratedOutput m H) ∧ (CalibratedOutput m H ↔ Calibrated m H)

theorem projected_equivalence : projected_equivalence_stmt := by
  intro S A fs fa m H
  have key := (outside_iff m H).mp
  exact ⟨⟨fun h => greedy_optimal m H (key h), honest_choice m H⟩,
    ⟨fun h => key (honest_choice m H h), greedy_optimal m H⟩⟩

end

end ProjectedControl

-- Public statement comparisons and dependency reports.
example : ProjectedControl.flow_identity_stmt := ProjectedControl.flow_identity
#print axioms ProjectedControl.flow_identity
example : ProjectedControl.law_at_time_stmt := ProjectedControl.law_at_time
#print axioms ProjectedControl.law_at_time
example : ProjectedControl.flow_telescope_stmt := ProjectedControl.flow_telescope
#print axioms ProjectedControl.flow_telescope
example : ProjectedControl.greedy_optimal_stmt := ProjectedControl.greedy_optimal
#print axioms ProjectedControl.greedy_optimal
example : ProjectedControl.honest_choice_stmt := ProjectedControl.honest_choice
#print axioms ProjectedControl.honest_choice
example : ProjectedControl.policy_shift_stmt := ProjectedControl.policy_shift
#print axioms ProjectedControl.policy_shift
example : ProjectedControl.constructed_target_stmt := ProjectedControl.constructed_target
#print axioms ProjectedControl.constructed_target
example : ProjectedControl.constructed_fit_stmt := ProjectedControl.constructed_fit
#print axioms ProjectedControl.constructed_fit
example : ProjectedControl.constructed_loss_stmt := ProjectedControl.constructed_loss
#print axioms ProjectedControl.constructed_loss
example : ProjectedControl.scale_box_stmt := ProjectedControl.scale_box
#print axioms ProjectedControl.scale_box
example : ProjectedControl.scaled_forecast_stmt := ProjectedControl.scaled_forecast
#print axioms ProjectedControl.scaled_forecast
example : ProjectedControl.bounded_witness_stmt := ProjectedControl.bounded_witness
#print axioms ProjectedControl.bounded_witness
example : ProjectedControl.shortfall_stmt := ProjectedControl.shortfall
#print axioms ProjectedControl.shortfall
example : ProjectedControl.outside_iff_stmt := ProjectedControl.outside_iff
#print axioms ProjectedControl.outside_iff
example : ProjectedControl.lift_test_stmt := ProjectedControl.lift_test
#print axioms ProjectedControl.lift_test
example : ProjectedControl.suffix_identity_stmt := ProjectedControl.suffix_identity
#print axioms ProjectedControl.suffix_identity
example : ProjectedControl.preserves_order_stmt := ProjectedControl.preserves_order
#print axioms ProjectedControl.preserves_order
example : ProjectedControl.projected_greedy_stmt := ProjectedControl.projected_greedy
#print axioms ProjectedControl.projected_greedy
example : ProjectedControl.pair_penalty_stmt := ProjectedControl.pair_penalty
#print axioms ProjectedControl.pair_penalty
example : ProjectedControl.mixed_telescope_stmt := ProjectedControl.mixed_telescope
#print axioms ProjectedControl.mixed_telescope
example : ProjectedControl.mix_penalty_stmt := ProjectedControl.mix_penalty
#print axioms ProjectedControl.mix_penalty
example : ProjectedControl.weighted_regret_stmt := ProjectedControl.weighted_regret
#print axioms ProjectedControl.weighted_regret
example : ProjectedControl.local_transfer_stmt := ProjectedControl.local_transfer
#print axioms ProjectedControl.local_transfer
example : ProjectedControl.cut_intersection_stmt := ProjectedControl.cut_intersection
#print axioms ProjectedControl.cut_intersection
example : ProjectedControl.cell_mask_stmt := ProjectedControl.cell_mask
#print axioms ProjectedControl.cell_mask
example : ProjectedControl.full_partition_stmt := ProjectedControl.full_partition
#print axioms ProjectedControl.full_partition
example : ProjectedControl.common_cells_stmt := ProjectedControl.common_cells
#print axioms ProjectedControl.common_cells
example : ProjectedControl.conditional_weights_stmt := ProjectedControl.conditional_weights
#print axioms ProjectedControl.conditional_weights
example : ProjectedControl.normal_test_stmt := ProjectedControl.normal_test
#print axioms ProjectedControl.normal_test
example : ProjectedControl.projection_defect_stmt := ProjectedControl.projection_defect
#print axioms ProjectedControl.projection_defect
example : ProjectedControl.right_regression_stmt := ProjectedControl.right_regression
#print axioms ProjectedControl.right_regression
example : ProjectedControl.uniform_obstruction_stmt := ProjectedControl.uniform_obstruction
#print axioms ProjectedControl.uniform_obstruction
example : ProjectedControl.wrong_discounted_choice_stmt := ProjectedControl.wrong_discounted_choice
#print axioms ProjectedControl.wrong_discounted_choice
example : ProjectedControl.ball_fit_stmt := ProjectedControl.ball_fit
#print axioms ProjectedControl.ball_fit
example : ProjectedControl.ridge_window_stmt := ProjectedControl.ridge_window
#print axioms ProjectedControl.ridge_window
example : ProjectedControl.fitted_floor_stmt := ProjectedControl.fitted_floor
#print axioms ProjectedControl.fitted_floor
example : ProjectedControl.uncovered_right_stmt := ProjectedControl.uncovered_right
#print axioms ProjectedControl.uncovered_right
example : ProjectedControl.persistent_right_stmt := ProjectedControl.persistent_right
#print axioms ProjectedControl.persistent_right
example : ProjectedControl.bonus_floor_stmt := ProjectedControl.bonus_floor
#print axioms ProjectedControl.bonus_floor
example : ProjectedControl.left_chain_stmt := ProjectedControl.left_chain
#print axioms ProjectedControl.left_chain
example : ProjectedControl.covered_left_stmt := ProjectedControl.covered_left
#print axioms ProjectedControl.covered_left
example : ProjectedControl.right_separation_stmt := ProjectedControl.right_separation
#print axioms ProjectedControl.right_separation
example : ProjectedControl.online_count_stmt := ProjectedControl.online_count
#print axioms ProjectedControl.online_count
example : ProjectedControl.refit_failure_stmt := ProjectedControl.refit_failure
#print axioms ProjectedControl.refit_failure
example : ProjectedControl.forward_q_stmt := ProjectedControl.forward_q
#print axioms ProjectedControl.forward_q
example : ProjectedControl.completion_action_stmt := ProjectedControl.completion_action
#print axioms ProjectedControl.completion_action
example : ProjectedControl.tree_pay_stmt := ProjectedControl.tree_pay
#print axioms ProjectedControl.tree_pay
example : ProjectedControl.tree_barrier_stmt := ProjectedControl.tree_barrier
#print axioms ProjectedControl.tree_barrier
example : ProjectedControl.policy_update_stmt := ProjectedControl.policy_update
#print axioms ProjectedControl.policy_update
example : ProjectedControl.radius_counterexample_stmt := ProjectedControl.radius_counterexample
#print axioms ProjectedControl.radius_counterexample
example : ProjectedControl.backward_dual_stmt := ProjectedControl.backward_dual
#print axioms ProjectedControl.backward_dual
example : ProjectedControl.second_mean_stmt := ProjectedControl.second_mean
#print axioms ProjectedControl.second_mean
example : ProjectedControl.pooling_norm_iff_stmt := ProjectedControl.pooling_norm_iff
#print axioms ProjectedControl.pooling_norm_iff
example : ProjectedControl.support_iff_stmt := ProjectedControl.support_iff
#print axioms ProjectedControl.support_iff
example : ProjectedControl.moment_iff_stmt := ProjectedControl.moment_iff
#print axioms ProjectedControl.moment_iff
example : ProjectedControl.pooling_identity_stmt := ProjectedControl.pooling_identity
#print axioms ProjectedControl.pooling_identity
example : ProjectedControl.same_run_stmt := ProjectedControl.same_run
#print axioms ProjectedControl.same_run
example : ProjectedControl.fits_coincide_stmt := ProjectedControl.fits_coincide
#print axioms ProjectedControl.fits_coincide
example : ProjectedControl.changed_fits_stmt := ProjectedControl.changed_fits
#print axioms ProjectedControl.changed_fits
example : ProjectedControl.inverse_antitone_stmt := ProjectedControl.inverse_antitone
#print axioms ProjectedControl.inverse_antitone
example : ProjectedControl.posterior_charge_stmt := ProjectedControl.posterior_charge
#print axioms ProjectedControl.posterior_charge
example : ProjectedControl.batch_sandwich_stmt := ProjectedControl.batch_sandwich
#print axioms ProjectedControl.batch_sandwich
example : ProjectedControl.adaptive_trace_stmt := ProjectedControl.adaptive_trace
#print axioms ProjectedControl.adaptive_trace
example : ProjectedControl.covariance_trace_stmt := ProjectedControl.covariance_trace
#print axioms ProjectedControl.covariance_trace
example : ProjectedControl.sample_comparison_stmt := ProjectedControl.sample_comparison
#print axioms ProjectedControl.sample_comparison
example : ProjectedControl.before_doubling_stmt := ProjectedControl.before_doubling
#print axioms ProjectedControl.before_doubling
example : ProjectedControl.empirical_budget_stmt := ProjectedControl.empirical_budget
#print axioms ProjectedControl.empirical_budget
example : ProjectedControl.adaptive_expectation_stmt := ProjectedControl.adaptive_expectation
#print axioms ProjectedControl.adaptive_expectation
example : ProjectedControl.constant_tail_stmt := ProjectedControl.constant_tail
#print axioms ProjectedControl.constant_tail
example : ProjectedControl.orthogonal_variance_stmt := ProjectedControl.orthogonal_variance
#print axioms ProjectedControl.orthogonal_variance
example : ProjectedControl.innovation_bound_stmt := ProjectedControl.innovation_bound
#print axioms ProjectedControl.innovation_bound
example : ProjectedControl.bounded_propagation_stmt := ProjectedControl.bounded_propagation
#print axioms ProjectedControl.bounded_propagation
example : ProjectedControl.variational_regression_stmt := ProjectedControl.variational_regression
#print axioms ProjectedControl.variational_regression
example : ProjectedControl.prediction_energy_stmt := ProjectedControl.prediction_energy
#print axioms ProjectedControl.prediction_energy
example : ProjectedControl.regression_bound_stmt := ProjectedControl.regression_bound
#print axioms ProjectedControl.regression_bound
example : ProjectedControl.critic_constant_stmt := ProjectedControl.critic_constant
#print axioms ProjectedControl.critic_constant
example : ProjectedControl.width_prediction_stmt := ProjectedControl.width_prediction
#print axioms ProjectedControl.width_prediction
example : ProjectedControl.level_normalization_stmt := ProjectedControl.level_normalization
#print axioms ProjectedControl.level_normalization
example : ProjectedControl.batch_cost_stmt := ProjectedControl.batch_cost
#print axioms ProjectedControl.batch_cost
example : ProjectedControl.mixture_mean_stmt := ProjectedControl.mixture_mean
#print axioms ProjectedControl.mixture_mean
example : ProjectedControl.pair_variance_stmt := ProjectedControl.pair_variance
#print axioms ProjectedControl.pair_variance
example : ProjectedControl.mixture_variance_stmt := ProjectedControl.mixture_variance
#print axioms ProjectedControl.mixture_variance
example : ProjectedControl.terminal_bias_stmt := ProjectedControl.terminal_bias
#print axioms ProjectedControl.terminal_bias
example : ProjectedControl.trim_bounds_stmt := ProjectedControl.trim_bounds
#print axioms ProjectedControl.trim_bounds
example : ProjectedControl.clipped_bias_stmt := ProjectedControl.clipped_bias
#print axioms ProjectedControl.clipped_bias
example : ProjectedControl.score_control_stmt := ProjectedControl.score_control
#print axioms ProjectedControl.score_control
example : ProjectedControl.normalization_exists_stmt := ProjectedControl.normalization_exists
#print axioms ProjectedControl.normalization_exists
example : ProjectedControl.entropy_nonneg_stmt := ProjectedControl.entropy_nonneg
#print axioms ProjectedControl.entropy_nonneg
example : ProjectedControl.conjugate_bound_stmt := ProjectedControl.conjugate_bound
#print axioms ProjectedControl.conjugate_bound
example : ProjectedControl.dual_upper_stmt := ProjectedControl.dual_upper
#print axioms ProjectedControl.dual_upper
example : ProjectedControl.dual_exact_stmt := ProjectedControl.dual_exact
#print axioms ProjectedControl.dual_exact
example : ProjectedControl.entropy_actor_stmt := ProjectedControl.entropy_actor
#print axioms ProjectedControl.entropy_actor
example : ProjectedControl.dual_advance_stmt := ProjectedControl.dual_advance
#print axioms ProjectedControl.dual_advance
example : ProjectedControl.weighted_ftrl_stmt := ProjectedControl.weighted_ftrl
#print axioms ProjectedControl.weighted_ftrl
example : ProjectedControl.initial_penalty_stmt := ProjectedControl.initial_penalty
#print axioms ProjectedControl.initial_penalty
example : ProjectedControl.subreference_stmt := ProjectedControl.subreference
#print axioms ProjectedControl.subreference
example : ProjectedControl.random_contrast_stmt := ProjectedControl.random_contrast
#print axioms ProjectedControl.random_contrast
example : ProjectedControl.killed_contrast_stmt := ProjectedControl.killed_contrast
#print axioms ProjectedControl.killed_contrast
example : ProjectedControl.stopped_flow_stmt := ProjectedControl.stopped_flow
#print axioms ProjectedControl.stopped_flow
example : ProjectedControl.shaped_credit_stmt := ProjectedControl.shaped_credit
#print axioms ProjectedControl.shaped_credit
example : ProjectedControl.predictable_sum_stmt := ProjectedControl.predictable_sum
#print axioms ProjectedControl.predictable_sum
example : ProjectedControl.stopped_comparison_stmt := ProjectedControl.stopped_comparison
#print axioms ProjectedControl.stopped_comparison
example : ProjectedControl.overshoot_stmt := ProjectedControl.overshoot
#print axioms ProjectedControl.overshoot
example : ProjectedControl.stopped_length_stmt := ProjectedControl.stopped_length
#print axioms ProjectedControl.stopped_length
example : ProjectedControl.expected_fraction_stmt := ProjectedControl.expected_fraction
#print axioms ProjectedControl.expected_fraction
example : ProjectedControl.stopped_failure_stmt := ProjectedControl.stopped_failure
#print axioms ProjectedControl.stopped_failure
example : ProjectedControl.event_break_stmt := ProjectedControl.event_break
#print axioms ProjectedControl.event_break
example : ProjectedControl.level_cover_stmt := ProjectedControl.level_cover
#print axioms ProjectedControl.level_cover
example : ProjectedControl.mass_split_stmt := ProjectedControl.mass_split
#print axioms ProjectedControl.mass_split
example : ProjectedControl.dyadic_winners_stmt := ProjectedControl.dyadic_winners
#print axioms ProjectedControl.dyadic_winners
example : ProjectedControl.miss_bound_stmt := ProjectedControl.miss_bound
#print axioms ProjectedControl.miss_bound
example : ProjectedControl.lower_confidence_stmt := ProjectedControl.lower_confidence
#print axioms ProjectedControl.lower_confidence
example : ProjectedControl.validation_count_stmt := ProjectedControl.validation_count
#print axioms ProjectedControl.validation_count
example : ProjectedControl.scale_sums_stmt := ProjectedControl.scale_sums
#print axioms ProjectedControl.scale_sums
example : ProjectedControl.validation_budget_stmt := ProjectedControl.validation_budget
#print axioms ProjectedControl.validation_budget
example : ProjectedControl.cap_tail_stmt := ProjectedControl.cap_tail
#print axioms ProjectedControl.cap_tail
example : ProjectedControl.attempt_union_stmt := ProjectedControl.attempt_union
#print axioms ProjectedControl.attempt_union
example : ProjectedControl.repeat_conditionally_stmt := ProjectedControl.repeat_conditionally
#print axioms ProjectedControl.repeat_conditionally
example : ProjectedControl.one_estimate_stmt := ProjectedControl.one_estimate
#print axioms ProjectedControl.one_estimate
example : ProjectedControl.one_bonus_stmt := ProjectedControl.one_bonus
#print axioms ProjectedControl.one_bonus
example : ProjectedControl.cheap_policy_stmt := ProjectedControl.cheap_policy
#print axioms ProjectedControl.cheap_policy
example : ProjectedControl.hybrid_rate_stmt := ProjectedControl.hybrid_rate
#print axioms ProjectedControl.hybrid_rate
example : ProjectedControl.binary_upper_stmt := ProjectedControl.binary_upper
#print axioms ProjectedControl.binary_upper
example : ProjectedControl.paired_binary_stmt := ProjectedControl.paired_binary
#print axioms ProjectedControl.paired_binary
example : ProjectedControl.recommendation_test_stmt := ProjectedControl.recommendation_test
#print axioms ProjectedControl.recommendation_test
example : ProjectedControl.accuracy_lower_stmt := ProjectedControl.accuracy_lower
#print axioms ProjectedControl.accuracy_lower
example : ProjectedControl.action_variance_stmt := ProjectedControl.action_variance
#print axioms ProjectedControl.action_variance
example : ProjectedControl.transfer_obstruction_stmt := ProjectedControl.transfer_obstruction
#print axioms ProjectedControl.transfer_obstruction
example : ProjectedControl.backward_existence_stmt := ProjectedControl.backward_existence
#print axioms ProjectedControl.backward_existence
example : ProjectedControl.execution_exists_stmt := ProjectedControl.execution_exists
#print axioms ProjectedControl.execution_exists
example : ProjectedControl.backward_unique_stmt := ProjectedControl.backward_unique
#print axioms ProjectedControl.backward_unique
example : ProjectedControl.strict_test_weak_stmt := ProjectedControl.strict_test_weak
#print axioms ProjectedControl.strict_test_weak
example : ProjectedControl.randomized_entry_stmt := ProjectedControl.randomized_entry
#print axioms ProjectedControl.randomized_entry
example : ProjectedControl.half_defect_stmt := ProjectedControl.half_defect
#print axioms ProjectedControl.half_defect
example : ProjectedControl.perturbation_fit_stmt := ProjectedControl.perturbation_fit
#print axioms ProjectedControl.perturbation_fit
example : ProjectedControl.suffix_radius_stmt := ProjectedControl.suffix_radius
#print axioms ProjectedControl.suffix_radius
example : ProjectedControl.stability_stmt := ProjectedControl.stability
#print axioms ProjectedControl.stability
example : ProjectedControl.full_safe_stmt := ProjectedControl.full_safe
#print axioms ProjectedControl.full_safe
example : ProjectedControl.false_entry_stmt := ProjectedControl.false_entry
#print axioms ProjectedControl.false_entry
example : ProjectedControl.multilevel_prediction_stmt := ProjectedControl.multilevel_prediction
#print axioms ProjectedControl.multilevel_prediction
example : ProjectedControl.width_constant_stmt := ProjectedControl.width_constant
#print axioms ProjectedControl.width_constant
example : ProjectedControl.solver_gap_stmt := ProjectedControl.solver_gap
#print axioms ProjectedControl.solver_gap
example : ProjectedControl.projected_equivalence_stmt := ProjectedControl.projected_equivalence
#print axioms ProjectedControl.projected_equivalence

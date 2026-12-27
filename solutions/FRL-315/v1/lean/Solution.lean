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
# Uniform Gaussian best-arm exponents

Three-arm allocation games, the capped sampling rule and its pathwise
comparisons, and finite ingredients of the general rank analysis.
-/

open Finset Filter Topology

namespace UniformRate
noncomputable section

abbrev Label := Fin 3
abbrev Table := Label → ℝ

def Order3 (i j k : Label) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

def capital : ℝ := 32/7
def target : ℝ := 999999999 / 1000000000

def gapCost (a b c : ℝ) : ℝ := ((a-b)^2)⁻¹ + ((a-c)^2)⁻¹

def debit (v x w z : Table) (i : Label) (a : ℝ) : ℝ :=
  v i * (x i - a)^2 + (w i - v i) * (z i - a)^2

/-- Every Gaussian alternative beating a different label has sufficient cost. -/
def Covers (β : ℝ) (v x w z : Table) (o : Label) : Prop :=
  ∀ i j k : Label, Order3 i j k → ∀ a b c : ℝ, b < a → c < a → o ≠ i →
    β ≤ (debit v x w z i a + debit v x w z j b + debit v x w z k c) *
      gapCost a b c

/-- One allocation after seeing the first response, before seeing the second. -/
def Legal (v w : Table) : Prop :=
  (∀ i, v i ≤ w i) ∧ ∑ i, w i = capital

def Second (β : ℝ) (v x w : Table) : Prop :=
  Legal v w ∧ ∀ z : Table, ∃ o : Label, Covers β v x w z o

def Game (β : ℝ) : Prop :=
  ∃ v : Table, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) ≤ capital ∧
    ∀ x : Table, ∃ w : Table, Second β v x w

def order_sum_stmt : Prop :=
  ∀ i j k : Label, Order3 i j k → ∀ w : Table, (∑ l, w l) = w i + w j + w k

theorem order_sum : order_sum_stmt := by
  intro i j k h w
  unfold Order3 at h
  rw [Fin.sum_univ_three]
  have ha : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at h <;> norm_num [ha] <;> ring

def repeat_debit_stmt : Prop :=
  ∀ (v x w : Table) (i : Label) (a : ℝ), debit v x w x i a = w i * (x i - a)^2

theorem repeat_debit : repeat_debit_stmt := by
  intro v x w i a
  unfold debit
  ring

def test (i j : Label) : Table :=
  fun l => if l = i then -(1/100) else if l = j then 0 else -(1/10^22)

def test_values_stmt : Prop :=
  ∀ i j k : Label, Order3 i j k →
    test i j i = -(1/100) ∧ test i j j = 0 ∧ test i j k = -(1/10^22)

theorem test_values : test_values_stmt := by
  rintro i j k ⟨hij,hik,hjk⟩
  simp [test, Ne.symm hij, Ne.symm hik, Ne.symm hjk]

def forced_label_stmt : Prop :=
  ∀ (i j k o : Label) (v w : Table), Order3 i j k →
    Covers target v (test i j) w (test i j) o → o = j

theorem forced_label : forced_label_stmt := by
  intro i j k o v w h hc
  obtain ⟨hi,hj,hk⟩ := test_values i j k h
  by_contra hne
  have a := hc j i k ⟨h.1.symm, h.2.2, h.2.1⟩ 0 (-(1/100)) (-(1/10^22))
    (by norm_num) (by norm_num) hne
  simp only [repeat_debit v (test i j) w,hi,hj,hk] at a
  norm_num [target] at a

def pilot_line_stmt : Prop :=
  ∀ (i j k : Label) (v w : Table), Order3 i j k → Second target v (test i j) w →
    ∀ a b c : ℝ, b < a → c < a →
    target ≤ (w i * (-(1/100) - a)^2 + w j * (0 - b)^2 +
      w k * (-(1/10^22) - c)^2) * gapCost a b c

theorem pilot_line : pilot_line_stmt := by
  intro i j k v w h hs a b c hab hac
  obtain ⟨o,ho⟩ := hs.2 (test i j)
  rw [forced_label i j k o v w h ho] at ho
  obtain ⟨hi,hj,hk⟩ := test_values i j k h
  have e := ho i j k h a b c hab hac h.1.symm
  simpa only [repeat_debit v (test i j) w,hi,hj,hk] using e

def pair_line_stmt : Prop :=
  ∀ (i j k : Label) (v w : Table), Order3 i j k → Second target v (test i j) w →
    ∀ a b : ℝ, b < a → -(1/100) < a →
    target ≤ (w k * (-(1/10^22) - a)^2 + w j * (0 - b)^2) * gapCost a b (-(1/100))

theorem pair_line : pair_line_stmt := by
  intro i j k v w h hs a b hab hac
  obtain ⟨o,ho⟩ := hs.2 (test i j)
  rw [forced_label i j k o v w h ho] at ho
  obtain ⟨hi,hj,hk⟩ := test_values i j k h
  have e := ho k j i ⟨h.2.2.symm,h.2.1.symm,h.1.symm⟩ a b (-(1/100)) hab hac h.2.2
  simpa only [repeat_debit v (test i j) w,hi,hj,hk,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using e

/-- Four rational alternatives impose one nearly rigid count vector.
The three contrasts of the top pair have the same small gap. -/
def rigid_stmt : Prop :=
  ∀ (i j k : Label) (v w : Table), Order3 i j k → (∀ u, 0 ≤ v u) →
    Second target v (test i j) w →
    w i ≤ 572/1000 ∧ 1999/1000 ≤ w j ∧ w j ≤ 2001/1000 ∧
    1999/1000 ≤ w k ∧ w k ≤ 2001/1000

theorem rigid : rigid_stmt := by
  intro i j k v w h hv hs
  have wi := (hv i).trans (hs.1.1 i)
  have wj := (hv j).trans (hs.1.1 j)
  have wk := (hv k).trans (hs.1.1 k)
  have sumw := hs.1.2
  rw [order_sum i j k h w] at sumw
  have large := pilot_line i j k v w h hs (7*10^9) (-(10^9)) (-(10^9))
    (by norm_num) (by norm_num)
  have mid := pair_line i j k v w h hs (5000/10^14) (-(5000/10^14))
    (by norm_num) (by norm_num)
  have up := pair_line i j k v w h hs (5001/10^14) (-(4999/10^14))
    (by norm_num) (by norm_num)
  have down := pair_line i j k v w h hs (4999/10^14) (-(5001/10^14))
    (by norm_num) (by norm_num)
  norm_num [capital, gapCost, target] at sumw large mid up down
  have il : 4/7 - 1/10^8 ≤ w i := by linarith only [wi,wj,wk,sumw,large]
  have iu : w i ≤ 4/7 + 1/10^8 := by linarith only [wi,wj,wk,sumw,mid]
  have sd : -(1/1000) ≤ w j - w k := by linarith only [wj,wk,sumw,il,down]
  have su : w j - w k ≤ 1/1000 := by linarith only [wj,wk,sumw,il,up]
  constructor
  · linarith only [iu]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [sd,su,il,iu,sumw]

def small_pilot_stmt : Prop :=
  ∀ (v : Table), (∀ u, 0 ≤ v u) → (∀ x : Table, ∃ w : Table, Second target v x w) →
    ∀ i j k : Label, Order3 i j k → v i ≤ 572/1000

theorem small_pilot : small_pilot_stmt := by
  intro v hv h i j k hij
  obtain ⟨w,hw⟩ := h (test i j)
  exact (hw.1.1 i).trans (rigid i j k v w hij hv hw).1

def adjust (v w x m : ℝ) : ℝ := (w*m-v*x)/(w-v)

def debit_identity_stmt : Prop :=
  ∀ v w x m y : ℝ, v < w →
    v*(x-y)^2 + (w-v)*(adjust v w x m-y)^2 =
    w*(m-y)^2 + v*w/(w-v)*(m-x)^2

theorem debit_identity : debit_identity_stmt := by
  intro v w x m y h
  have hne := (sub_pos.mpr h).ne'
  unfold adjust
  field_simp
  ring

def charge_cap_stmt : Prop :=
  ∀ v w : ℝ, 0 ≤ v → v ≤ 572/1000 → 1999/1000 ≤ w → w ≤ 2001/1000 →
    v*w/(w-v) ≤ 81/100

theorem charge_cap : charge_cap_stmt := by
  intro v w hv hv' hw hw'
  rw [div_le_iff₀ (by linarith : 0 < w - v)]
  have h := mul_le_mul hv' hw' (by linarith) (by norm_num)
  linarith

def charge_bound_stmt : Prop :=
  ∀ v w x m y : ℝ, 0 ≤ v → v ≤ 572/1000 → 1999/1000 ≤ w → w ≤ 2001/1000 →
    v*(x-y)^2 + (w-v)*(adjust v w x m-y)^2 ≤
      2001/1000*(m-y)^2 + 81/100*(m-x)^2

theorem charge_bound : charge_bound_stmt := by
  intro v w x m y hv hv' hw hw'
  rw [debit_identity v w x m y (by linarith)]
  exact add_le_add (mul_le_mul_of_nonneg_right hw' (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (charge_cap v w hv hv' hw hw') (sq_nonneg _))

def finalTape (v w : Table) : Table :=
  fun l => if l = 0 then -(1/100)
    else if l = 1 then adjust (v l) (w l) 0 (1/2)
    else adjust (v l) (w l) (-(1/10^22)) (-1)

def upper (a b c : ℝ) : ℝ :=
  572/1000 * (-(1/100)-a)^2 +
  (2001/1000 * (1/2-b)^2 + 81/100 * (1/2-0)^2) +
  (2001/1000 * (-1-c)^2 + 81/100 * (-1 - (-(1/10^22)))^2)

def quiet_charge_stmt : Prop :=
  ∀ (v w : Table) (a : ℝ), w 0 ≤ 572/1000 →
    debit v (test 0 1) w (finalTape v w) 0 a ≤ 572/1000 * (-(1/100)-a)^2

theorem quiet_charge : quiet_charge_stmt := by
  intro v w a hw
  calc
    _ = w 0 * (-(1/100)-a)^2 := by
      simp [debit, test, finalTape]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (sq_nonneg _)

def full_charge_stmt : Prop :=
  ∀ v w : Table, (∀ u, 0 ≤ v u) → v 1 ≤ 572/1000 → v 2 ≤ 572/1000 →
   Second target v (test 0 1) w → ∀ a b c : ℝ,
    debit v (test 0 1) w (finalTape v w) 0 a +
    debit v (test 0 1) w (finalTape v w) 1 b +
    debit v (test 0 1) w (finalTape v w) 2 c ≤ upper a b c

theorem full_charge : full_charge_stmt := by
  intro v w hv hv1 hv2 hw a b c
  obtain ⟨h0,h1,h1',h2,h2'⟩ := rigid 0 1 2 v w (by unfold Order3; decide) hv hw
  unfold upper
  refine add_le_add (add_le_add (quiet_charge v w a h0) ?_) ?_
  · change v 1 * ((0:ℝ) - b)^2 + (w 1 - v 1) * (adjust (v 1) (w 1) 0 (1/2) - b)^2 ≤ _
    exact charge_bound (v 1) (w 1) 0 (1/2) b (hv 1) hv1 h1 h1'
  · change v 2 * (-(1/10^22) - c)^2 +
      (w 2 - v 2) * (adjust (v 2) (w 2) (-(1/10^22)) (-1) - c)^2 ≤ _
    exact charge_bound (v 2) (w 2) (-(1/10^22)) (-1) c (hv 2) hv2 h2 h2'

def incompatibility_stmt : Prop :=
  ∀ v w : Table, (∀ u, 0 ≤ v u) → v 1 ≤ 572/1000 → v 2 ≤ 572/1000 →
   Second target v (test 0 1) w → ∀ o : Label, ¬ Covers target v (test 0 1) w (finalTape v w) o

theorem incompatibility : incompatibility_stmt := by
  intro v w hv hv1 hv2 hw o ho
  have bound := full_charge v w hv hv1 hv2 hw
  by_cases h : o = 0
  · subst o
    have one := ho 1 0 2 (by unfold Order3; decide) 1 (-1) (-(6/5))
      (by norm_num) (by norm_num) (by decide)
    have p := bound (-1) 1 (-(6/5))
    norm_num [gapCost,upper,target] at one p
    linarith only [one,p]
  · have zero := ho 0 1 2 (by unfold Order3; decide) 12 (-(7/5)) (-(5/2))
      (by norm_num) (by norm_num) h
    have p := bound 12 (-(7/5)) (-(5/2))
    norm_num [gapCost,upper,target] at zero p
    linarith only [zero,p]

/-- A quantitative obstruction in the unrestricted two-response game.
The numerical separation here uses a finite pilot contrast. -/
def two_batches_stmt : Prop :=
  ∀ β : ℝ, 999999999/1000000000 ≤ β → ¬ Game β

theorem two_batches : two_batches_stmt := by
  rintro β hβ ⟨v,hv,_,h⟩
  have a : ∀ x : Table, ∃ w : Table, Second target v x w := by
    intro x
    obtain ⟨w,hwa,hwb⟩ := h x
    refine ⟨w,hwa,?_⟩
    intro z
    obtain ⟨o,ho⟩ := hwb z
    refine ⟨o,?_⟩
    intro i j k hij u b c hb hc hn
    exact hβ.trans (ho i j k hij u b c hb hc hn)
  have one := small_pilot v hv a 1 2 0 (by unfold Order3; decide)
  have two := small_pilot v hv a 2 0 1 (by unfold Order3; decide)
  obtain ⟨w,hw⟩ := a (test 0 1)
  obtain ⟨o,ho⟩ := hw.2 (finalTape v w)
  exact incompatibility v w hv one two hw o ho

/-! ### The rule on a complete array of potential prefix scores -/

abbrev Tape := Label → ℕ → ℝ
abbrev Loads := Label → ℕ

def lowerChoice (w : Table) : Label :=
  Classical.choose (Finset.exists_min_image Finset.univ w Finset.univ_nonempty)

def lower_spec_stmt : Prop :=
  ∀ (w : Table) (i : Label), w (lowerChoice w) ≤ w i

theorem lower_spec : lower_spec_stmt := by
  intro w i
  exact (Classical.choose_spec (Finset.exists_min_image Finset.univ w
    Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def value (w : Tape) (c : Loads) : Table := fun i => w i (c i)
def move (w : Tape) (c : Loads) : Loads :=
  fun i => if lowerChoice (value w c) = i then c i else c i + 1

def run (w : Tape) : ℕ → Loads
  | 0 => fun _ => 0
  | r+1 => move w (run w r)

def idle (w : Tape) (r : ℕ) : Label := lowerChoice (value w (run w r))
def level (w : Tape) (r : ℕ) : ℝ := w (idle w r) (run w r (idle w r))

def advance_stmt : Prop :=
  ∀ (w : Tape) (r : ℕ) (i : Label),
    run w (r+1) i = if idle w r = i then run w r i else run w r i + 1

theorem advance : advance_stmt := by
  intro w r i
  rfl

def count_bounds_stmt : Prop :=
  ∀ (w : Tape) (r : ℕ) (i : Label),
    run w r i ≤ run w (r+1) i ∧ run w (r+1) i ≤ run w r i + 1

theorem count_bounds : count_bounds_stmt := by
  intro w r i
  rw [advance w r i]
  split <;> omega

def count_mono_stmt : Prop :=
  ∀ (w : Tape) (i : Label) (r s : ℕ), r ≤ s →
    run w r i ≤ run w s i ∧ run w s i + r ≤ run w r i + s

theorem count_mono : count_mono_stmt := by
  intro w i r s hrs
  induction s, hrs using Nat.le_induction with
  | base => omega
  | succ s hrs ih =>
    have h := count_bounds w s i
    omega

def count_le_stmt : Prop :=
  ∀ (w : Tape) (i : Label) (r : ℕ), run w r i ≤ r

theorem count_le : count_le_stmt := by
  intro w i r
  simpa [run] using (count_mono w i 0 r (Nat.zero_le _)).2

def pair_floor_stmt : Prop :=
  ∀ (w : Tape) (i j : Label), i ≠ j → ∀ r : ℕ, r ≤ run w r i + run w r j

theorem pair_floor : pair_floor_stmt := by
  intro w i j hij r
  induction r with
  | zero => omega
  | succ r ih =>
    rw [advance w r i,advance w r j]
    split_ifs with hi hj hj
    · exact (hij (hi.symm.trans hj)).elim
    all_goals omega

def count_total_stmt : Prop :=
  ∀ (w : Tape) (r : ℕ), ∑ i, run w r i = 2*r

theorem count_total : count_total_stmt := by
  intro w r
  induction r with
  | zero => simp [run]
  | succ r ih =>
    have re : ∀ i, run w (r+1) i + (if idle w r = i then 1 else 0) = run w r i + 1 := by
      intro i
      rw [advance w r i]
      split <;> omega
    have z := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => re i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,ih] at z
    have s : ∑ i : Label, (1:ℕ) = 3 := by simp [Label]
    have u : ∑ i : Label, (if idle w r = i then 1 else 0 : ℕ) = 1 := by simp
    rw [u,s] at z
    omega

def level_le_stmt : Prop :=
  ∀ (w : Tape) (r : ℕ) (i : Label), level w r ≤ w i (run w r i)

theorem level_le : level_le_stmt := by
  intro w r i
  exact lower_spec (value w (run w r)) i

def falling_stmt : Prop :=
  ∀ w : Tape, Antitone (level w)

theorem falling : falling_stmt := by
  intro w
  apply antitone_nat_of_succ_le
  intro r
  have h := level_le w (r+1) (idle w r)
  rw [advance w r (idle w r), if_pos rfl] at h
  exact h

def at_prefix_stmt : Prop :=
  ∀ (w : Tape) (i : Label) (r m : ℕ), m ≤ run w r i → level w r ≤ w i m

theorem at_prefix : at_prefix_stmt := by
  intro w i r
  induction r with
  | zero =>
    intro m hm
    have h : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    exact level_le w 0 i
  | succ r ih =>
    intro m hm
    by_cases e : m = run w (r+1) i
    · rw [e]
      exact level_le w (r+1) i
    have h := count_bounds w r i
    exact (falling w (Nat.le_succ r)).trans (ih m (by omega))

def used (n : ℕ) (w : Tape) (i : Label) : ℕ := min n (run w (n+1) i)
def choice (n : ℕ) (w : Tape) : Label :=
  lowerChoice (fun i => -w i (used n w i))

def recommendation_stmt : Prop :=
  ∀ (n : ℕ) (w : Tape) (i : Label),
    w i (used n w i) ≤ w (choice n w) (used n w (choice n w))

theorem recommendation : recommendation_stmt := by
  intro n w i
  exact neg_le_neg_iff.mp (lower_spec (fun j => -w j (used n w j)) i)

def omission_stmt : Prop :=
  ∀ (w : Tape) (i : Label) (r : ℕ), run w r i < r →
    ∃ p < r, idle w p = i ∧ p + run w r i + 1 = r + run w p i

theorem omission : omission_stmt := by
  intro w i r
  induction r with
  | zero =>
    intro h
    omega
  | succ r ih =>
    intro h
    by_cases e : idle w r = i
    · refine ⟨r,by omega,e,?_⟩
      rw [advance w r i,if_pos e]
      omega
    rw [advance w r i,if_neg e] at h
    obtain ⟨p,hp,he,ha⟩ := ih (by omega)
    refine ⟨p,by omega,he,?_⟩
    rw [advance w r i,if_neg e]
    omega

def prefix_comparison_stmt : Prop :=
  ∀ (w : Tape) (n : ℕ) (i : Label), run w (n+1) i ≤ n →
    ∃ u ≤ used n w i, ∀ j, j ≠ i → n - used n w i ≤ used n w j ∧
      ∀ v ≤ n - used n w i, w i u ≤ w j v

theorem prefix_comparison : prefix_comparison_stmt := by
  intro w n i hi
  obtain ⟨p,hp,he,ha⟩ := omission w i (n+1) (by omega)
  have k := count_mono w i p (n+1) hp.le
  have m : used n w i = run w (n+1) i := min_eq_right hi
  refine ⟨run w p i, by omega, ?_⟩
  intro j hji
  have a := pair_floor w j i hji p
  have b := count_mono w j p (n+1) hp.le
  constructor
  · unfold used
    omega
  intro v hv
  have z := at_prefix w j p v (by omega)
  unfold level at z
  rwa [he] at z

def cap_stmt : Prop :=
  ∀ (w : Tape) (n : ℕ) (i : Label), used n w i ≤ n ∧
    (run w (n+1) i ≤ n ∨ used n w i = n)

theorem cap : cap_stmt := by
  intro w n i
  unfold used
  omega

/-- One disjunction gives the direct tail, the two-sided crossing, and
the simultaneous prefix comparisons in the manuscript. -/
def error_split_stmt : Prop :=
  ∀ (w : Tape) (n : ℕ) (i j k : Label), Order3 i j k → choice n w = j →
    (used n w i = n ∧ used n w j = n ∧ w i n ≤ w j n) ∨
    (used n w i = n ∧ w i n ≤ w j (used n w j) ∧
      ∃ u ≤ used n w j, w j u ≤ w k 0) ∨
    (w i (used n w i) ≤ w j (used n w j) ∧
      n - used n w i ≤ used n w j ∧ n - used n w i ≤ used n w k ∧
      ∃ u ≤ used n w i, ∀ v ≤ n - used n w i, w i u ≤ w j v ∧ w i u ≤ w k v)

theorem error_split : error_split_stmt := by
  intro w n i j k h o
  have win := recommendation n w i
  rw [o] at win
  rcases (cap w n i).2 with hi|hi
  · obtain ⟨u,hu,b⟩ := prefix_comparison w n i hi
    obtain ⟨sj,tj⟩ := b j h.1.symm
    obtain ⟨sk,tk⟩ := b k h.2.1.symm
    exact Or.inr (Or.inr ⟨win,sj,sk,u,hu,fun v hv => ⟨tj v hv,tk v hv⟩⟩)
  rw [hi] at win
  rcases (cap w n j).2 with hj|hj
  · obtain ⟨u,hu,b⟩ := prefix_comparison w n j hj
    exact Or.inr (Or.inl ⟨hi,win,u,hu,(b k h.2.2.symm).2 0 (Nat.zero_le _)⟩)
  rw [hj] at win
  exact Or.inl ⟨hi,hj,win⟩

/-! ### Time, scores and energy on real batches -/

def unitTime (n : ℕ) : ℝ := (10/7) / (n : ℝ)
def tm (n r : ℕ) : ℝ := 4/7 + (r : ℝ) * unitTime n
def acc (n : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => (4/7) * f 0
  | r+1 => acc n f r + unitTime n * f (r+1)

def avg (n : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ := acc n f r / tm n r
def score (n : ℕ) (x : Tape) : Tape := fun i => avg n (x i)
def energy (n : ℕ) (f : ℕ → ℝ) (μ : ℝ) : ℕ → ℝ :=
  acc n (fun r => (f r - μ)^2)

def step_pos_stmt : Prop := ∀ n : ℕ, 0 ≤ unitTime n

theorem step_pos : step_pos_stmt := by
  intro n
  unfold unitTime
  positivity

def tm_mono_stmt : Prop := ∀ n : ℕ, Monotone (tm n)

theorem tm_mono : tm_mono_stmt := by
  intro n i j h
  unfold tm
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (step_pos n))

def tm_pos_stmt : Prop := ∀ n r : ℕ, 0 < tm n r

theorem tm_pos : tm_pos_stmt := by
  intro n r
  exact lt_of_lt_of_le (by norm_num [tm] : 0 < tm n 0) (tm_mono n (Nat.zero_le r))

def endpoint_stmt : Prop := ∀ n : ℕ, 0 < n → tm n n = 2

theorem endpoint : endpoint_stmt := by
  intro n hn
  have h : (n:ℝ) ≠ 0 := by positivity
  unfold tm unitTime
  field_simp
  ring

def budget_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ w : Tape, (∑ i, tm n (run w (n+1) i)) = capital + 2*unitTime n

theorem budget : budget_stmt := by
  intro n hn w
  have sum : (∑ i, (run w (n+1) i:ℝ)) = 2*((n:ℝ)+1) := by
    exact_mod_cast (count_total w (n+1))
  have init : (∑ _ : Label, (4/7:ℝ)) = 12/7 := by norm_num [Label]
  unfold tm
  rw [Finset.sum_add_distrib,init,←Finset.sum_mul,sum]
  have ep := endpoint n hn
  unfold tm at ep
  unfold capital
  linarith

def grid_integer_stmt : Prop :=
  ∀ m : ℕ, 0 < m →
    (7*(m:ℝ)/2)*(4/7) = 2*m ∧
    (7*(m:ℝ)/2)*unitTime (5*m) = 1 ∧
    (7*(m:ℝ)/2)*(capital + 2*unitTime (5*m)) = 16*m+2

theorem grid_integer : grid_integer_stmt := by
  intro m hm
  have h : (m:ℝ) ≠ 0 := by positivity
  unfold capital unitTime
  push_cast
  refine ⟨by ring,?_,?_⟩ <;> field_simp <;> ring

def interval_loss_stmt : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℝ) (μ z : ℝ) (i j : ℕ), i ≤ j →
    2*z*(acc n f j - acc n f i - μ*(tm n j - tm n i)) -
      z^2*(tm n j - tm n i) ≤ energy n f μ j - energy n f μ i

theorem interval_loss : interval_loss_stmt := by
  intro n f μ z i j hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have dur : tm n (j+1) = tm n j + unitTime n := by
      unfold tm
      push_cast
      ring
    have cost : energy n f μ (j+1) = energy n f μ j + unitTime n * (f (j+1)-μ)^2 := rfl
    rw [acc, dur, cost]
    linarith only [ih, mul_nonneg (step_pos n) (sq_nonneg (f (j+1)-μ-z))]

def loss_mono_stmt : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℝ) (μ : ℝ), Monotone (energy n f μ)

theorem loss_mono : loss_mono_stmt := by
  intro n f μ i j h
  have p := interval_loss n f μ 0 i j h
  linarith

def prefix_loss_stmt : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℝ) (μ z : ℝ) (j : ℕ),
    2*z*(acc n f j-μ*tm n j) - z^2*tm n j ≤ energy n f μ j

theorem prefix_loss : prefix_loss_stmt := by
  intro n f μ z j
  have p := interval_loss n f μ z 0 j (Nat.zero_le _)
  have z0 : tm n 0 = 4/7 := by simp [tm]
  have c0 : energy n f μ 0 = (4/7)*(f 0-μ)^2 := rfl
  have a0 : acc n f 0 = (4/7)*f 0 := rfl
  rw [z0,c0,a0] at p
  linarith only [p,sq_nonneg (f 0-μ-z)]

def paired_support_stmt : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℝ) (μ y z : ℝ) (i j k : ℕ), i ≤ j → j ≤ k →
    2*y*(avg n f i - μ) + 2*z*(avg n f j - μ) -
      (y^2/tm n i + (z^2+2*y*z)/tm n j) ≤ energy n f μ k

theorem paired_support : paired_support_stmt := by
  intro n f μ y z i j k hij hjk
  have a := prefix_loss n f μ (y / tm n i + z / tm n j) i
  have b := interval_loss n f μ (z / tm n j) i j hij
  apply le_trans _ (loss_mono n f μ hjk)
  have e : 2*y*(avg n f i - μ) + 2*z*(avg n f j - μ) -
      (y^2/tm n i + (z^2+2*y*z)/tm n j) =
      2*(y/tm n i + z/tm n j)*(acc n f i-μ*tm n i) -
        (y/tm n i + z/tm n j)^2*tm n i +
        (2*(z/tm n j)*(acc n f j-acc n f i-μ*(tm n j-tm n i)) -
          (z/tm n j)^2*(tm n j-tm n i)) := by
    unfold avg
    have ti := (tm_pos n i).ne'
    have tj := (tm_pos n j).ne'
    field_simp
    ring
  rw [e]
  linarith only [a,b]

def single_support_stmt : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℝ) (μ z : ℝ) (j k : ℕ), j ≤ k →
    2*z*(avg n f j - μ) - z^2/tm n j ≤ energy n f μ k

theorem single_support : single_support_stmt := by
  intro n f μ z j k hjk
  simpa using (paired_support n f μ z 0 j j k le_rfl hjk)

def variance_stmt : Prop :=
  ∀ x y : ℝ, 4/7 ≤ x → 4/7 ≤ y → x+y = 18/7 →
    7/4 + 3/x + 2/y ≤ 8

theorem variance : variance_stmt := by
  intro x y hx hy hs
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have factor : 0 ≤ (7*x-4)*(54-25*x) := by
    apply mul_nonneg <;> linarith
  field_simp
  have m : (x+y)*x = (18/7)*x := congrArg (fun t => t*x) hs
  linarith only [factor,m,hs]

def time_variance_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i j k : ℕ, i ≤ j → j ≤ n → n - j ≤ k →
    1/tm n i + 3/tm n j + 1/tm n k + 1/tm n (n-j) ≤ 8

theorem time_variance : time_variance_stmt := by
  intro n hn i j k _ hj hk
  have z : tm n 0 = 4/7 := by simp [tm]
  have a : ∀ l, 4/7 ≤ tm n l := fun l => z ▸ tm_mono n (Nat.zero_le l)
  have b : 1/tm n i ≤ 7/4 := by
    rw [div_le_iff₀ (tm_pos n i)]
    linarith [a i]
  have c : 1/tm n k ≤ 1/tm n (n-j) :=
    one_div_le_one_div_of_le (tm_pos n _) (tm_mono n hk)
  have d : tm n j + tm n (n-j) = 18/7 := by
    have ep := endpoint n hn
    unfold tm at ep ⊢
    rw [Nat.cast_sub hj]
    linarith only [ep]
  have v := variance (tm n j) (tm n (n-j)) (a _) (a _) d
  simp only [div_eq_mul_inv] at b c v ⊢
  linarith only [b,c,v]

def direct_loss_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (f g : ℕ → ℝ) (a b : ℝ), b < a →
    avg n f n ≤ avg n g n →
    (a-b)^2 ≤ energy n f a n + energy n g b n

theorem direct_loss : direct_loss_stmt := by
  intro n hn f g a b hab h
  have u := single_support n f a (-(a-b)) n n le_rfl
  have v := single_support n g b (a-b) n n le_rfl
  rw [endpoint n hn] at u v
  linarith only [u,v,mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr h)]

def crossing_loss_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (f g h : ℕ → ℝ) (a b c : ℝ) (i j k : ℕ), b < a → c < a →
    i ≤ j → avg n f n ≤ avg n g j → avg n g i ≤ avg n h 0 →
    (a-b+(a-c))^2/8 ≤ energy n f a n + energy n g b j + energy n h c k

theorem crossing_loss : crossing_loss_stmt := by
  intro n hn f g h a b c i j k hab hac hij ha hb
  let z := (a-b+(a-c))/8
  have p : 0 < z := by unfold z; linarith
  have x := single_support n f a (-2*z) n n le_rfl
  have y := paired_support n g b (-z) (2*z) i j j hij le_rfl
  have w := single_support n h c z 0 k (Nat.zero_le _)
  rw [endpoint n hn] at x
  have zero : (2*z)^2+2*(-z)*(2*z) = 0 := by ring
  rw [zero,zero_div, add_zero] at y
  have t : tm n 0 = 4/7 := by simp [tm]
  have vi : 1/tm n i ≤ 7/4 := by
    rw [div_le_iff₀ (tm_pos n i)]
    linarith [tm_mono n (Nat.zero_le i)]
  rw [t] at w
  have a1 := mul_nonneg p.le (sub_nonneg.mpr ha)
  have a2 := mul_nonneg p.le (sub_nonneg.mpr hb)
  have u := mul_le_mul_of_nonneg_right vi (sq_nonneg z)
  have z8 : a-b+(a-c)=8*z := by unfold z; ring
  rw [z8]
  have m := congrArg (fun r : ℝ => r*z) z8
  simp only [div_eq_mul_inv] at x y w u
  dsimp only at m
  linarith only [x,y,w,a1,a2,u,m,sq_nonneg z]

def omitted_loss_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (f g h : ℕ → ℝ) (a b c : ℝ) (l i j k : ℕ),
    b < a → c < a → l ≤ i → i ≤ n → n - i ≤ j → n - i ≤ k →
    avg n f i ≤ avg n g j → avg n f l ≤ avg n h (n-i) →
    (a-b+(a-c))^2/8 ≤ energy n f a i + energy n g b j + energy n h c k

theorem omitted_loss : omitted_loss_stmt := by
  intro n hn f g h a b c l i j k hab hac hli hi hj hk ha hb
  let z := (a-b+(a-c))/8
  have p : 0 < z := by unfold z; linarith
  have x := paired_support n f a (-z) (-z) l i i hli le_rfl
  have y := single_support n g b z j j le_rfl
  have w := single_support n h c z (n-i) k hk
  have a1 := mul_nonneg p.le (sub_nonneg.mpr ha)
  have a2 := mul_nonneg p.le (sub_nonneg.mpr hb)
  have u := mul_le_mul_of_nonneg_right (time_variance n hn l i j hli hi hj) (sq_nonneg z)
  have z8 : a-b+(a-c)=8*z := by unfold z; ring
  rw [z8]
  have m := congrArg (fun r : ℝ => r*z) z8
  simp only [div_eq_mul_inv] at x y w u
  dsimp only at m
  linarith only [x,y,w,a1,a2,u,m]

def gap_aggregate_stmt : Prop :=
  ∀ a b c E : ℝ, b < a → c < a → (a-b+(a-c))^2/8 ≤ E → 1 ≤ E * gapCost a b c

theorem gap_aggregate : gap_aggregate_stmt := by
  intro a b c E h1 h2 h
  have pos1 := sub_pos.mpr h1
  have pos2 := sub_pos.mpr h2
  unfold gapCost
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
  generalize (a-b) = x at pos1 ⊢
  generalize (a-c) = y at pos2 ⊢
  field_simp
  linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x^2+4*x*y+y^2 by positivity)]

def gap_direct_stmt : Prop :=
  ∀ a b c E : ℝ, b < a → c < a → (a-b)^2 ≤ E → 1 ≤ E * gapCost a b c

theorem gap_direct : gap_direct_stmt := by
  intro a b c E h1 h2 h
  have pos1 := sub_pos.mpr h1
  have pos2 := sub_pos.mpr h2
  unfold gapCost
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [mul_add,mul_inv_cancel₀ (by positivity : (a-b)^2 ≠ 0)]
  exact le_add_of_nonneg_right (by positivity)

def energy_nonnegative_stmt : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℝ) (μ : ℝ) (i : ℕ), 0 ≤ energy n f μ i

theorem energy_nonnegative : energy_nonnegative_stmt := by
  intro n f μ i
  have h := prefix_loss n f μ 0 i
  simpa using h

def spent (n : ℕ) (x : Tape) (μ : Table) : ℝ :=
  ∑ i, energy n (x i) (μ i) (used n (score n x) i)

/-- Every error pays unit normalized energy on just the observed prefixes.
Scores in the last round may stop at the cap. -/
def capped_pairs_stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (x : Tape) (μ : Table) (i j k : Label), Order3 i j k →
    μ j < μ i → μ k < μ i → choice n (score n x) = j →
      1 ≤ spent n x μ * gapCost (μ i) (μ j) (μ k)

theorem capped_pairs : capped_pairs_stmt := by
  intro n hn x μ i j k hij hab hac ho
  unfold spent
  rw [order_sum i j k hij (fun a => energy n (x a) (μ a) (used n (score n x) a))]
  rcases error_split (score n x) n i j k hij ho with direct|cross|held
  · obtain ⟨hi,hj,h⟩ := direct
    rw [hi,hj]
    apply gap_direct (μ i) (μ j) (μ k) _ hab hac
    exact (direct_loss n hn (x i) (x j) (μ i) (μ j) hab h).trans
      (le_add_of_nonneg_right (energy_nonnegative n _ _ _))
  · obtain ⟨hi,h,l,hl,g⟩ := cross
    rw [hi]
    apply gap_aggregate (μ i) (μ j) (μ k) _ hab hac
    exact crossing_loss n hn (x i) (x j) (x k) (μ i) (μ j) (μ k) l _ _ hab hac hl h g
  · obtain ⟨h,hj,hk,l,hl,g⟩ := held
    apply gap_aggregate (μ i) (μ j) (μ k) _ hab hac
    exact omitted_loss n hn (x i) (x j) (x k) (μ i) (μ j) (μ k) l _ _ _ hab hac hl
      (cap (score n x) n i).1 hj hk h (g _ le_rfl).2

/-! ### Integer precision and the support contacts -/

def pairPrice (x y : ℝ) : ℝ := x*y/(x+y)
def commonPrice (x y z : ℝ) : ℝ := (x+y+49*z)/32

def pair_bound_stmt : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → pairPrice x y ≤ (x+y)/4

theorem pair_bound : pair_bound_stmt := by
  intro x y hx hy
  by_cases p : x+y = 0
  · rw [pairPrice,p]
    norm_num
  rw [pairPrice,div_le_iff₀ (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm p))]
  linarith [sq_nonneg (x-y)]

def pair_balance_stmt : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x+y)/4 ≤ pairPrice x y → x=y

theorem pair_balance : pair_balance_stmt := by
  intro x y hx hy h
  by_cases p : x+y = 0
  · linarith
  rw [pairPrice,le_div_iff₀ (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm p))] at h
  nlinarith [sq_nonneg (x-y)]

def support_stmt : Prop :=
  ∀ x y z b : ℝ, 0 ≤ x → 0 ≤ y → b ≤ pairPrice x y → b ≤ commonPrice x y z →
    b ≤ 7*(x+y+z)/32

theorem support : support_stmt := by
  intro x y z b hx hy h1 h2
  unfold commonPrice at h2
  linarith only [h1.trans (pair_bound x y hx hy),h2]

def supported_equality_stmt : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 7*(x+y+z)/32 ≤ pairPrice x y →
    7*(x+y+z)/32 ≤ commonPrice x y z →
    x = y ∧ 16*x = 7*(x+y+z) ∧ 8*z = x+y+z

theorem supported_equality : supported_equality_stmt := by
  intro x y z hx hy h1 h2
  unfold commonPrice at h2
  have a := pair_bound x y hx hy
  have b : x = y := pair_balance x y hx hy (by linarith)
  exact ⟨b,by linarith,by linarith⟩

def indivisible_stmt : Prop :=
  ∀ x y z : ℕ, ¬16 ∣ x+y+z →
    min (pairPrice x y) (commonPrice x y z) < 7*((x:ℝ)+y+z)/32

theorem indivisible : indivisible_stmt := by
  intro x y z h
  by_contra! hh
  obtain ⟨a,b⟩ := le_min_iff.mp hh
  obtain ⟨_,d,_⟩ := supported_equality x y z (by positivity) (by positivity) a b
  have e : 16*x = 7*(x+y+z) := by exact_mod_cast d
  omega

def contact_cost_stmt : Prop :=
  ∀ x y z : ℝ, ∀ t : ℝ, t^2 = 2 →
    z*(7*t/8)^2 + x*(7*t/8-t)^2 + y*(7*t/8-t)^2 = commonPrice x y z

theorem contact_cost : contact_cost_stmt := by
  intro x y z t h
  unfold commonPrice
  linear_combination (x/64+y/64+49*z/64)*h

def arithmetic_rate_stmt : Prop :=
  ∀ m H : ℝ, 0 < m → 0 < H →
    ((7*m/2) / (2*H)) = 7*((16*m+2)-2)/(64*H) ∧
    1/(2*capital) = (7:ℝ)/64

theorem arithmetic_rate : arithmetic_rate_stmt := by
  intro m H _ _
  unfold capital
  exact ⟨by ring,by norm_num⟩

/-! ### Rank groups and the pointwise powers

A split is witnessed by the leading m labels and the labels in the
chosen child. Scores here are the fresh means in units with gap sum one.
The same formal argument allows arbitrary tie orders.
-/

def invGap (x : ℝ) : ℝ := (x^2)⁻¹
def weight {ι : Type*} (s : Finset ι) (d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, invGap (d i)
def squares {ι : Type*} (s : Finset ι) (d y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (y i + d i)^2

def weight_sub_stmt : Prop :=
  ∀ {ι : Type*} (s t : Finset ι) (d : ι → ℝ), t ⊆ s → weight t d ≤ weight s d

theorem weight_sub : weight_sub_stmt := by
  intro ι s t d h
  exact Finset.sum_le_sum_of_subset_of_nonneg h (by intros; unfold invGap; positivity)

def squares_sub_stmt : Prop :=
  ∀ {ι : Type*} (s t : Finset ι) (d y : ι → ℝ), t ⊆ s → squares t d y ≤ squares s d y

theorem squares_sub : squares_sub_stmt := by
  intro ι s t d y h
  exact Finset.sum_le_sum_of_subset_of_nonneg h (by intros; exact sq_nonneg _)

def one_square_stmt : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (d y : ι → ℝ) (i : ι), i ∈ s →
    (y i + d i)^2 ≤ squares s d y

theorem one_square : one_square_stmt := by
  intro ι s d y i h
  exact Finset.single_le_sum (f := fun j => (y j + d j)^2) (fun j _ => sq_nonneg _) h

def high_mark_stmt : Prop :=
  ∀ m d y : ℝ, 0 < m → 0 < d → -(Real.sqrt m)/4 ≤ y →
    1 ≤ m/4 * invGap d + (16/m)*(y+d)^2

theorem high_mark : high_mark_stmt := by
  intro m d y hm hd hy
  have root := Real.sq_sqrt hm.le
  unfold invGap
  by_cases low : d ≤ Real.sqrt m / 2
  · have a : 1 ≤ m / 4 * (d^2)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < d^2)]
      nlinarith [mul_nonneg (sub_nonneg.mpr low) (show 0 ≤ Real.sqrt m/2+d by positivity)]
    exact a.trans (le_add_of_nonneg_right (by positivity))
  have b : 1 ≤ (16/m)*(y+d)^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    have c : Real.sqrt m/4 ≤ y+d := by linarith
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt m/4) ((show 0 ≤ Real.sqrt m/4 by positivity).trans c) |>.mpr c]
  exact b.trans (le_add_of_nonneg_left (by positivity))

def high_group_stmt : Prop :=
  ∀ {ι : Type*} (s h : Finset ι) (d y : ι → ℝ) (o : ι) (m : ℝ),
    h ⊆ s → (h.card:ℝ) = m → 2 ≤ m → (∀ i ∈ s, i ≠ o → 0 < d i) →
    weight s d ≤ 1 → (∀ i ∈ h, -Real.sqrt m/4 ≤ y i) →
    m^2 ≤ 64*squares s d y

theorem high_group : high_group_stmt := by
  classical
  intro ι s h d y o m hh hm hm2 hd hw hy
  let t := h.erase o
  have sub : t ⊆ s := (Finset.erase_subset _ _).trans hh
  have cnt : m - 1 ≤ (t.card:ℝ) := by
    have hsz : h.card ≤ t.card + 1 := by
      by_cases ho : o ∈ h
      · unfold t
        rw [Finset.card_erase_add_one ho]
      · simp [t, Finset.erase_eq_of_notMem ho]
    rw [← hm]
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hsz)
  have z : ∑ _ ∈ t, (1:ℝ) ≤ ∑ i ∈ t, (m/4 * invGap (d i) + (16/m)*(y i + d i)^2) := by
    apply Finset.sum_le_sum
    intro i hi
    have p := Finset.mem_erase.mp hi
    exact high_mark m (d i) (y i) (by linarith) (hd i (sub hi) p.1) (hy i p.2)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at z
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at z
  have hpos : 0 < m := by linarith
  have w := mul_le_mul_of_nonneg_left ((weight_sub s t d sub).trans hw)
    (show 0 ≤ m/4 by positivity)
  have u := mul_le_mul_of_nonneg_left (squares_sub s t d y sub)
    (show 0 ≤ 16/m by positivity)
  change (t.card:ℝ) ≤ m/4 * weight t d + (16/m)*squares t d y at z
  have g : m/4 ≤ 16/m * squares s d y := by linarith only [cnt,z,w,u,hm2]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at g
  linarith

def score_close_stmt : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (d y : ι → ℝ) (o : ι) (m : ℝ),
    o ∈ s → d o = 0 → squares s d y ≤ m/256 →
    ∀ i ∈ s, y o ≤ y i → d i ≤ Real.sqrt m/8

theorem score_close : score_close_stmt := by
  intro ι s d y o m ho do0 he i hi h
  have a := (one_square s d y i hi).trans he
  have b := (one_square s d y o ho).trans he
  rw [do0,add_zero] at b
  have hm : 0 ≤ m := by nlinarith [sq_nonneg (y o)]
  have r := Real.sq_sqrt hm
  have sp := Real.sqrt_nonneg m
  have e1 : y i + d i ≤ Real.sqrt m/16 := by
    exact le_of_sq_le_sq (by linarith) (by positivity)
  have e2 : -(Real.sqrt m/16) ≤ y o := by
    rw [neg_le]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  linarith

def cut_charge_stmt : Prop :=
  ∀ {ι : Type*} (s h t : Finset ι) (d y : ι → ℝ) (o : ι) (m r : ℝ),
    h ⊆ s → t ⊆ s → (h.card:ℝ) = m → 2 ≤ m → (t.card:ℝ) ≤ m →
    (∀ i ∈ s, i ≠ o → 0 < d i) → weight s d ≤ 1 →
    (∀ i ∈ h, r ≤ y i) → (∀ i ∈ t, y i ≤ r) →
    (∀ i ∈ t, d i ≤ Real.sqrt m/8) → m*t.card ≤ 64*squares s d y

theorem cut_charge : cut_charge_stmt := by
  intro ι s h t d y o m r hh ht hcard hm hsz hd hw hi low close
  by_cases p : -Real.sqrt m/4 ≤ r
  · have c := high_group s h d y o m hh hcard hm hd hw
      (fun i h => p.trans (hi i h))
    nlinarith
  have hsum : (∑ _ ∈ t, m/64) ≤ ∑ i ∈ t, (y i+d i)^2 := by
    apply Finset.sum_le_sum
    intro i hu
    have a : Real.sqrt m/8 ≤ -(y i + d i) := by linarith [low i hu,close i hu]
    have b := sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt m/8)
      ((show 0 ≤ Real.sqrt m/8 by positivity).trans a) |>.mpr a
    linarith [Real.sq_sqrt (show 0 ≤ m by linarith)]
  have u := hsum.trans (squares_sub s t d y ht)
  simp only [Finset.sum_const, nsmul_eq_mul] at u
  linarith

/-- A high rank in a low-scoring child, followed by another high numerical
rank of the winner, forces a product-sized expenditure in the first split. -/
def nested_charge_stmt : Prop :=
  ∀ {ι : Type*} (s h c t : Finset ι) (d y z : ι → ℝ) (o : ι) (m r : ℝ),
    h ⊆ s → c ⊆ s → t ⊆ c → o ∈ c → d o = 0 →
    (h.card:ℝ) = m → 2 ≤ m → (c.card:ℝ) ≤ m →
    (∀ i ∈ s, i ≠ o → 0 < d i) → weight s d ≤ 1 →
    (∀ i ∈ h, r ≤ y i) → (∀ i ∈ c, y i ≤ r) →
    (∀ i ∈ t, z o ≤ z i) → squares c d z ≤ m/256 →
    m*t.card ≤ 64*squares s d y

theorem nested_charge : nested_charge_stmt := by
  intro ι s h c t d y z o m r hh hc ht ho d0 hcard hm hsz hd hw high low top fresh
  have tle : (t.card:ℝ) ≤ c.card := by exact_mod_cast Finset.card_le_card ht
  apply cut_charge s h t d y o m r hh (ht.trans hc) hcard hm (tle.trans hsz)
    hd hw high (fun i hi => low i (ht hi))
  exact fun i hi => score_close c d z o m ho d0 fresh i (ht hi) (top i hi)

def final_charge_stmt : Prop :=
  ∀ {ι : Type*} (s h : Finset ι) (d y : ι → ℝ) (o : ι) (m r : ℝ),
    h ⊆ s → o ∈ s → d o = 0 → (h.card:ℝ) = m → 2 ≤ m →
    (∀ i ∈ s, i ≠ o → 0 < d i) → weight s d ≤ 1 →
    (∀ i ∈ h, r ≤ y i) → y o ≤ r → m ≤ 64*squares s d y

theorem final_charge : final_charge_stmt := by
  intro ι s h d y o m r hh ho d0 hcard hm hd hw high low
  have p := cut_charge s h {o} d y o m r hh (Finset.singleton_subset_iff.mpr ho)
    hcard hm (by simp; linarith) hd hw high (by simpa using low)
    (by simp [d0]; positivity)
  simpa using p

/-! The log constraints in reverse order. The residual after subtracting
the Fibonacci solution is increasing. This removes logarithmic losses
even though there may be many distinct rank paths. -/

def powerIndex : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j+2 => powerIndex (j+1) + powerIndex j + 1

def recurrence_values_stmt : Prop :=
  powerIndex 2 = 2 ∧ powerIndex 3 = 4 ∧ powerIndex 4 = 7 ∧
    powerIndex 5 = 12 ∧ powerIndex 6 = 20

theorem recurrence_values : recurrence_values_stmt := by
  norm_num [recurrence_values_stmt,powerIndex]

def power_step_stmt : Prop :=
  ∀ j : ℕ, 0 ≤ powerIndex j ∧ powerIndex j + 1 ≤ powerIndex (j+1)

theorem power_step : power_step_stmt := by
  intro j
  induction j with
  | zero => norm_num [powerIndex]
  | succ j ih =>
    have eqn : powerIndex (j+1+1) = powerIndex (j+1) + powerIndex j + 1 := rfl
    exact ⟨by linarith [ih.1,ih.2],by linarith [ih.1]⟩

def power_mono_stmt : Prop := Monotone powerIndex

theorem power_mono : power_mono_stmt := by
  apply monotone_nat_of_le_succ
  intro j
  linarith [(power_step j).2]

def SuperPath (b : ℕ) (x : ℕ → ℝ) (c : ℝ) : Prop :=
  x 0 = 0 ∧ c ≤ x 1 ∧ ∀ j, j+2 ≤ b → x (j+1) + x j + c ≤ x (j+2)

def offset (x : ℕ → ℝ) (c : ℝ) (j : ℕ) : ℝ := x j - powerIndex j*c

def increasing_offset_stmt : Prop :=
  ∀ (b : ℕ) (x : ℕ → ℝ) (c : ℝ), SuperPath b x c →
    ∀ j : ℕ, j+1 ≤ b → 0 ≤ offset x c j ∧ offset x c j ≤ offset x c (j+1)

theorem increasing_offset : increasing_offset_stmt := by
  rintro b x c ⟨init,first,step⟩ j
  induction j with
  | zero =>
    intro _
    simpa [offset,powerIndex,init] using first
  | succ j ih =>
    intro hj
    obtain ⟨a,d⟩ := ih (by omega)
    refine ⟨a.trans d,?_⟩
    unfold offset at a ⊢
    rw [show powerIndex (j+2) = powerIndex (j+1) + powerIndex j + 1 from rfl]
    linarith only [a,step j hj]

def bound_offset_stmt : Prop :=
  ∀ (b : ℕ) (x : ℕ → ℝ) (c : ℝ), SuperPath b x c →
    ∀ i j, i ≤ j → j ≤ b → 0 ≤ offset x c i ∧ offset x c i ≤ offset x c j

theorem bound_offset : bound_offset_stmt := by
  intro b x c h i j hij hj
  have at_i : 0 ≤ offset x c i := by
    cases i with
    | zero => simp [offset,powerIndex,h.1]
    | succ i =>
      obtain ⟨p,q⟩ := increasing_offset b x c h i (by omega)
      exact p.trans q
  refine ⟨at_i,?_⟩
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (increasing_offset b x c h j hj).2

def bounded_path_stmt : Prop :=
  ∀ (b : ℕ) (x : ℕ → ℝ) (c : ℝ), 1 ≤ b → SuperPath b x c → x b = 0 →
    c ≤ 0 ∧ ∀ i ≤ b, |x i| ≤ -powerIndex b*c

theorem bounded_path : bounded_path_stmt := by
  intro b x c hb h end0
  have v := (bound_offset b x c h b b le_rfl le_rfl).1
  unfold offset at v
  rw [end0] at v
  have p : 0 < powerIndex b :=
    lt_of_lt_of_le (by norm_num [powerIndex] : 0 < powerIndex 1) (power_mono hb)
  have hc : c ≤ 0 := le_of_not_gt (fun pos => by linarith [mul_pos p pos])
  refine ⟨hc,?_⟩
  intro i hi
  obtain ⟨l,u⟩ := bound_offset b x c h i b hi le_rfl
  unfold offset at l u
  rw [end0] at u
  have ll := mul_le_mul_of_nonpos_right (power_mono hi) hc
  have uu := mul_nonpos_of_nonneg_of_nonpos (power_step i).1 hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def drift (m : ℕ → ℝ) (ρ : ℝ) (j : ℕ) : ℝ :=
  Real.log (m j) + powerIndex j*Real.log ρ

def no_drift_stmt : Prop :=
  ∀ (b : ℕ) (x : ℕ → ℝ) (A δ Z : ℝ), 1 ≤ b → 0 < A → 0 ≤ Z →
    powerIndex b * δ ≤ 1 →
    (∃ i ≤ b, |x i| = Z) → x b = 0 → ¬ SuperPath b x (A-δ*Z)

theorem no_drift : no_drift_stmt := by
  rintro b x A δ Z hb hA hZ hd ⟨i,hi,eqn⟩ hx h
  have d := (bounded_path b x (A-δ*Z) hb h hx).2 i hi
  have u := mul_le_mul_of_nonneg_right hd hZ
  have p : 0 < powerIndex b :=
    lt_of_lt_of_le (by norm_num [powerIndex] : 0 < powerIndex 1) (power_mono hb)
  linarith only [d,eqn,u,mul_pos p hA]

def product_step_stmt : Prop :=
  ∀ (m : ℕ → ℝ) (ρ f p c : ℝ) (j : ℕ), 0 < ρ → 0 < f → 0 < p →
    0 < m j → 0 < m (j+1) → 0 < m (j+2) →
    p*m j*m (j+1) ≤ f*ρ*m (j+2) → c ≤ Real.log p - Real.log f →
    drift m ρ (j+1) + drift m ρ j + c ≤ drift m ρ (j+2)

theorem product_step : product_step_stmt := by
  intro m ρ f p c j hr hf hp h0 h1 h2 hineq hc
  have q := Real.log_le_log (by positivity) hineq
  rw [Real.log_mul (by positivity) h1.ne',Real.log_mul hp.ne' h0.ne',
      Real.log_mul (by positivity) h2.ne',Real.log_mul hf.ne' hr.ne'] at q
  unfold drift
  rw [show powerIndex (j+2) = powerIndex (j+1) + powerIndex j + 1 from rfl]
  linarith only [q,hc]

/-- The terminal group containing the winner must be eligible.
The indexing here runs from the terminal group back to the root. -/
def terminal_path_stmt : Prop :=
  ∀ (b : ℕ) (m p : ℕ → ℝ) (ρ f A δ : ℝ), 1 ≤ b → 0 < ρ → 0 < f →
    0 < A → 0 ≤ δ → powerIndex b * δ ≤ 1 →
    m 0 = 1 → drift m ρ b = 0 →
    (∀ j ≤ b, 0 < m j) → (∀ j ≤ b, 0 < p j) →
    (∀ j ≤ b, ∃ i ≤ b, A-δ*|drift m ρ i| ≤ Real.log (p j) - Real.log f) →
    (∀ j, j+2 ≤ b → p (j+2)*m j*m (j+1) ≤ f*ρ*m (j+2)) →
    f*ρ*m 1 < p 1

theorem terminal_path : terminal_path_stmt := by
  intro b m p ρ f A δ hb hr hf ha hδ hd m0 root hm hp hweights hsplit
  by_contra! bad
  obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image (Finset.range (b+1))
    (fun k => |drift m ρ k|) (by simp)
  have hib : i ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have low : ∀ j ≤ b, A-δ*|drift m ρ i| ≤ Real.log (p j) - Real.log f := by
    intro j hj
    obtain ⟨k,hk,h⟩ := hweights j hj
    have a := maxi k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left a hδ) A) h
  apply no_drift b (drift m ρ) A δ |drift m ρ i| hb ha (abs_nonneg _) hd
    ⟨i,hib,rfl⟩ root
  refine ⟨by simp [drift,powerIndex,m0],?_,?_⟩
  · have h := Real.log_le_log (hp 1 hb) bad
    rw [Real.log_mul (by positivity) (hm 1 hb).ne',Real.log_mul hf.ne' hr.ne'] at h
    have a := low 1 hb
    simp only [drift,powerIndex,one_mul] at a ⊢
    linarith only [h,a]
  · intro j hj
    exact product_step m ρ f (p (j+2)) _ j hr hf (hp _ hj) (hm _ (by omega))
      (hm _ (by omega)) (hm _ hj) (hsplit j hj) (low _ hj)

/-- Reverse path of the group containing the winner. Each leading set
has the rank of the split. At the terminal group take the singleton
consisting of the winner as the leading set for the next comparison. -/
structure RankPath (ι : Type*) (b : ℕ) where
  winner : ι
  gap : ι → ℝ
  gain : ℕ → ι → ℝ
  pool : ℕ → Finset ι
  ahead : ℕ → Finset ι
  cutoff : ℕ → ℝ
  size : ℕ → ℝ
  rounds : 1 ≤ b
  initial : size 0 = 1
  positive : ∀ j ≤ b, 0 < size j
  holder : ∀ j, 1 ≤ j → j ≤ b → winner ∈ pool j
  winner_gap : gap winner = 0
  positive_gap : ∀ i, i ≠ winner → 0 < gap i
  scale : ∀ j, 1 ≤ j → j ≤ b → weight (pool j) gap ≤ 1
  nested : ∀ j, 1 ≤ j → j+1 ≤ b → pool j ⊆ pool (j+1)
  leading : ∀ j, 1 ≤ j → j ≤ b → ahead j ⊆ pool j
  sized : ∀ j, j+1 ≤ b → ((ahead (j+1)).card:ℝ) = size j
  capacity : ∀ j, 1 ≤ j → j ≤ b → ((pool j).card:ℝ) ≤ size j
  high : ∀ j, 1 ≤ j → j ≤ b → ∀ i ∈ ahead j, cutoff j ≤ gain j i
  low : ∀ j, 1 ≤ j → j+1 ≤ b → ∀ i ∈ pool j, gain (j+1) i ≤ cutoff (j+1)
  beats : ∀ j, 1 ≤ j → j ≤ b → ∀ i ∈ ahead j, gain j winner ≤ gain j i

def rank_slope_stmt : Prop :=
  ∀ {ι : Type*} {b : ℕ} (R : RankPath ι b), ∀ j, 1 ≤ j → j ≤ b → R.size 1 ≤ R.size j

theorem rank_slope : rank_slope_stmt := by
  intro ι b R j hj h
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have sub := R.leading (j+1) (by omega) h
    have a : ((R.ahead (j+1)).card:ℝ) ≤ (R.pool (j+1)).card := by
      exact_mod_cast Finset.card_le_card sub
    rw [R.sized j h] at a
    exact (ih (by omega)).trans (a.trans (R.capacity _ (by omega) h))

def rank_product_stmt : Prop :=
  ∀ {ι : Type*} {b : ℕ} (R : RankPath ι b), 2 ≤ R.size 1 →
  ∀ j, j+2 ≤ b → squares (R.pool (j+1)) R.gap (R.gain (j+1)) ≤ R.size (j+1)/256 →
    R.size j * R.size (j+1) ≤ 64*squares (R.pool (j+2)) R.gap (R.gain (j+2))

theorem rank_product : rank_product_stmt := by
  intro ι b R h j hj he
  have a : 1 ≤ j+1 := by omega
  have b1 : j+1 ≤ b := by omega
  have b2 : 1 ≤ j+2 := by omega
  have e := nested_charge (R.pool (j+2)) (R.ahead (j+2)) (R.pool (j+1)) (R.ahead (j+1))
    R.gap (R.gain (j+2)) (R.gain (j+1)) R.winner (R.size (j+1)) (R.cutoff (j+2))
    (R.leading _ b2 hj) (R.nested _ a hj) (R.leading _ a b1) (R.holder _ a b1)
    R.winner_gap (R.sized _ hj) (h.trans (rank_slope R _ a b1)) (R.capacity _ a b1)
    (fun i _ hi => R.positive_gap i hi) (R.scale _ b2 hj) (R.high _ b2 hj)
    (R.low _ a hj) (R.beats _ a b1) he
  rwa [R.sized j b1, mul_comm (R.size (j+1))] at e

def rank_budget_stmt : Prop :=
  ∀ {ι : Type*} {b : ℕ} (R : RankPath ι b) (p : ℕ → ℝ) (ρ f A δ : ℝ),
    0 < ρ → 0 < f → 0 < A → 0 ≤ δ → powerIndex b * δ ≤ 1 →
    drift R.size ρ b = 0 →
    (∀ j ≤ b, 4*f*ρ < p j) →
    (∀ j ≤ b, ∃ i ≤ b, A-δ*|drift R.size ρ i| ≤ Real.log (p j) - Real.log f) →
    (∀ j, 1 ≤ j → j ≤ b →
      p j * (64*squares (R.pool j) R.gap (R.gain j)) ≤ f*ρ*R.size j) →
    f*ρ*R.size 1 < p 1

theorem rank_budget : rank_budget_stmt := by
  intro ι b R p ρ f A δ hr hf ha hδ hd he hfloor hw hcost
  have pos : ∀ j ≤ b, 0 < p j :=
    fun j hj => lt_trans (by positivity) (hfloor j hj)
  have hb := R.rounds
  by_contra! bad
  have hlarge : 2 ≤ R.size 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < f*ρ by positivity)
    linarith only [bad,hfloor 1 hb,mul_pos hf hr]
  refine bad.not_gt (terminal_path b R.size p ρ f A δ hb hr hf ha hδ hd R.initial
    he R.positive pos hw ?_)
  intro j hj
  have h1 : j+1 ≤ b := by omega
  have hsq : squares (R.pool (j+1)) R.gap (R.gain (j+1)) ≤ R.size (j+1)/256 := by
    apply le_of_mul_le_mul_left _ (pos (j+1) h1)
    have m := mul_le_mul_of_nonneg_right (hfloor (j+1) h1).le (R.positive _ h1).le
    linarith only [m,hcost (j+1) (by omega) h1]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (rank_product R hlarge j hj hsq)
    (pos (j+2) hj).le).trans (hcost _ (by omega) hj)

/-! ### Cancellation by reserving a second slot

The score paths below may have arbitrary dependence across time.
The candidates for one distinguished rival vary, all other tapes stay fixed.
No product of marginal survival probabilities is used.
-/
open scoped Classical

abbrev Curve := ℕ → ℝ
def clear (x z : Curve) (n : ℕ) : Prop := ∀ l < n, z l < x l

def passing {ι : Type*} (s : Finset ι) (y : ι → Curve) (z : Curve) (j : ℕ) :
    Finset ι := s.filter (fun i => clear (y i) z j ∧ z j ≤ y i j)

def Barrier {ι : Type*} (s : Finset ι) (y : ι → Curve) (m : ℕ → ℕ)
    (n : ℕ) (x z : Curve) : Prop :=
  ∀ j < n, ((passing s y z j).card +
    (if clear x z j ∧ z j ≤ x j then 1 else 0) = m j) ∧
    ((∃ i ∈ passing s y z j, y i j = z j) ∨ x j = z j)

def remove_slot_stmt : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (y : ι → Curve) (m : ℕ → ℕ)
    (n : ℕ) (x z : Curve), Barrier s y m n x z → clear x z n →
    ∀ j < n, (passing s y z j).card + 1 = m j ∧ ∃ i ∈ passing s y z j, y i j = z j

theorem remove_slot : remove_slot_stmt := by
  intro ι s y m n x z h hx j hj
  obtain ⟨a,b⟩ := h j hj
  have c : clear x z j ∧ z j ≤ x j :=
    ⟨fun k hk => hx k (lt_trans hk hj), (hx j hj).le⟩
  rw [if_pos c] at a
  exact ⟨a,b.resolve_right (hx j hj).ne'⟩

def compare_cut_stmt : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (y : ι → Curve) (z w : Curve) (j : ℕ),
    (∀ l < j, z l = w l) → (passing s y z j).card = (passing s y w j).card →
    (∃ i ∈ passing s y z j, y i j = z j) → w j ≤ z j

theorem compare_cut : compare_cut_stmt := by
  rintro ι s y z w j hprev hcard ⟨i,hi,he⟩
  by_contra! h
  have sub : passing s y w j ⊆ passing s y z j := by
    intro k hk
    obtain ⟨hs,hc,hw⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hs,?_,h.le.trans hw⟩
    intro l hl
    rw [hprev l hl]
    exact hc l hl
  have eqn := Finset.eq_of_subset_of_card_le sub hcard.le
  rw [←eqn] at hi
  have g := (Finset.mem_filter.mp hi).2.2
  linarith

def same_barrier_stmt : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (y : ι → Curve) (m : ℕ → ℕ)
    (n : ℕ) (x z u w : Curve), Barrier s y m n x z → clear x z n →
    Barrier s y m n u w → clear u w n → ∀ j < n, z j = w j

theorem same_barrier : same_barrier_stmt := by
  intro ι s y m n x z u w h1 c1 h2 c2 j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    obtain ⟨a,b⟩ := remove_slot s y m n x z h1 c1 j hj
    obtain ⟨e,f⟩ := remove_slot s y m n u w h2 c2 j hj
    have hc : (passing s y z j).card = (passing s y w j).card := by omega
    have p : ∀ l < j, z l = w l := fun l hl => ih l hl (lt_trans hl hj)
    exact le_antisymm (compare_cut s y w z j (fun l hl => (p l hl).symm) hc.symm f)
      (compare_cut s y z w j p hc b)

open scoped Classical

def survival {Ω : Type*} (P : Set Ω → ℝ) (b : Ω → Curve) (n : ℕ) (z : Curve) : ℝ :=
  P {ω | clear (b ω) z n}

/-- Conditional on all other rival paths, the denominator is constant
on the event of retention and dominates its probability. The set mass
may also be an outer probability. -/
def reserved_slot_stmt : Prop :=
  ∀ {ι Ω : Type*} (s : Finset ι) (y : ι → Curve) (m : ℕ → ℕ)
    (n : ℕ) (x b z : Ω → Curve) (P : Set Ω → ℝ),
    Monotone P → P ∅ = 0 →
    (∀ ω j, j < n → x ω j ≤ b ω j) →
    (∀ ω, Barrier s y m n (x ω) (z ω)) →
    ∃ q : ℝ, P {ω | clear (x ω) (z ω) n} ≤ q ∧
      ∀ ω, clear (x ω) (z ω) n → survival P b n (z ω) = q

theorem reserved_slot : reserved_slot_stmt := by
  intro ι Ω s y m n x b z P hp h0 hb hg
  by_cases h : ∃ ω, clear (x ω) (z ω) n
  · obtain ⟨u,hu⟩ := h
    refine ⟨survival P b n (z u),?_,?_⟩
    · apply hp
      intro v hv
      change clear (x v) (z v) n at hv
      change clear (b v) (z u) n
      intro j hj
      have e := same_barrier s y m n _ _ _ _ (hg u) hu (hg v) hv j hj
      rw [e]
      exact (hv j hj).trans_le (hb v j hj)
    intro v hv
    have e := same_barrier s y m n _ _ _ _ (hg u) hu (hg v) hv
    unfold survival
    congr 1
    ext ω
    change clear (b ω) (z v) n ↔ clear (b ω) (z u) n
    constructor
    · intro p j hj
      rw [e j hj]
      exact p j hj
    intro p j hj
    rw [←e j hj]
    exact p j hj
  refine ⟨0,?_,fun ω a => (h ⟨ω,a⟩).elim⟩
  apply le_trans _ h0.le
  exact hp (fun ω a => (h ⟨ω,a⟩).elim)

def mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (a : Set Ω) : ℝ :=
  ∑ ω, if ω ∈ a then w ω else 0

def mass_order_stmt : Prop :=
  ∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) → Monotone (mass w)

theorem mass_order : mass_order_stmt := by
  intro Ω _ w hw s t h
  apply Finset.sum_le_sum
  intro i _
  by_cases p : i ∈ s
  · rw [if_pos p,if_pos (h p)]
  rw [if_neg p]
  split
  · exact hw _
  exact le_rfl

def rival_cancellation_stmt : Prop :=
  ∀ {ι Ω : Type*} [Fintype Ω] (s : Finset ι) (y : ι → Curve) (m : ℕ → ℕ)
    (n : ℕ) (x b z : Ω → Curve) (w : Ω → ℝ),
    (∀ ω, 0 ≤ w ω) → (∀ ω j, j < n → x ω j ≤ b ω j) →
    (∀ ω, Barrier s y m n (x ω) (z ω)) →
    (∑ ω, if clear (x ω) (z ω) n then w ω / survival (mass w) b n (z ω) else 0) ≤ 1

theorem rival_cancellation : rival_cancellation_stmt := by
  intro ι Ω _ s y m n x b z w hw hb hg
  have h0 : mass w ∅ = 0 := by simp [mass]
  obtain ⟨q,hq,c⟩ := reserved_slot s y m n x b z (mass w) (mass_order w hw) h0 hb hg
  have e : (∑ ω, if clear (x ω) (z ω) n then w ω / survival (mass w) b n (z ω) else 0) =
       mass w {ω | clear (x ω) (z ω) n} / q := by
    unfold mass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    simp only [Set.mem_setOf_eq]
    split_ifs with h
    · exact congrArg (fun a : ℝ => w ω / a) (c ω h)
    · simp
  rw [e]
  have nq : 0 ≤ q := by
    exact h0.ge.trans (((mass_order w hw) (Set.empty_subset _)).trans hq)
  rcases nq.eq_or_lt with h|h
  · simp [← h]
  exact (div_le_iff₀ h).mpr (by simpa using hq)

/-! ### Survival and tilted laws

Here p(a,b) is the probability of meeting all score thresholds on
[a,b) under the winner law. The comparison laws q use the partial
drifts of the exponential mixture. The assumptions are on individual
intervals, count estimates and single-stage likelihoods.
-/
def aCut : ℝ := 117/100
def cTilt : ℝ := 212/100
def hCut : ℝ := 135/100
def theta : ℝ := 3/4

def ratio (Φ : ℝ → ℝ) (h u : ℝ) : ℝ := Φ (h-u) / Φ h
def profile (Φ : ℝ → ℝ) (h u : ℝ) : ℝ := u^2 * ratio Φ h u
def wager (h u : ℝ) : ℝ := Real.exp (theta*u*h - theta^2*u^2/2)

/-- The two scalar tail inequalities at the standardized shifts in use. -/
def Envelope (Φ : ℝ → ℝ) : Prop :=
  ∀ h u : ℝ, 0 ≤ u →
  (h ≤ hCut → profile Φ h u < aCut) ∧
  (hCut ≤ h → cTilt * profile Φ h u ≤ wager h u)

structure GridLaw (ι : Type*) (n : ℕ) where
  rivals : Finset ι
  nonempty : rivals.Nonempty
  d : ι → ℝ
  gap : ∀ i ∈ rivals, 0 < d i
  t : ℕ → ℝ
  h : ℕ → ℝ
  p : ℕ → ℕ → ℝ
  q : ι → ℕ → ℕ → ℝ
  alt : ℕ → ι → ℝ
  Φ : ℝ → ℝ
  shift : ℕ → ι → ℝ
  time_pos : ∀ j < n, 0 < t j
  nonneg : ∀ j < n, ∀ i ∈ rivals, 0 ≤ shift j i
  calibrated : ∀ j < n, ∀ i ∈ rivals, (shift j i)^2 = t j*(d i)^2
  start : ∀ a ≤ n, p a a = 1
  prob : ∀ a b, a ≤ b → b ≤ n → 0 ≤ p a b
  decrease : ∀ a b, a ≤ b → b < n → p a (b+1) ≤ p a b
  association : ∀ a ≤ n, p 0 a * p a n ≤ p 0 n
  tilted_start : ∀ i ∈ rivals, ∀ a ≤ n, q i a a = 1
  tilted_nonneg : ∀ i ∈ rivals, ∀ a b, a ≤ b → b ≤ n → 0 ≤ q i a b
  /-- Observation count after rounding by a simultaneous empirical bound. -/
  count : ∀ j < n, 1 ≤ t j * ∑ i ∈ rivals, alt j i
  /-- Probability bound under negative drift relative to joint survival. -/
  conditional : ∀ j < n, ∀ i ∈ rivals,
     alt j i ≤ p 0 (j+1) * ratio Φ (h j) (shift j i)
  /-- A first failure at j gives at least the barrier likelihood. -/
  tilt : ∀ i ∈ rivals, ∀ a j, a ≤ j → j < n →
    wager (h j) (shift j i) * (p a j - p a (j+1)) ≤ q i a j - q i a (j+1)

def totalGap {ι : Type*} {n : ℕ} (G : GridLaw ι n) : ℝ :=
  ∑ i ∈ G.rivals, invGap (G.d i)

def allowance {ι : Type*} {n : ℕ} (G : GridLaw ι n) (j : ℕ) : ℝ :=
  ∑ i ∈ G.rivals, invGap (G.d i) * profile G.Φ (G.h j) (G.shift j i)

def likelihood {ι : Type*} {n : ℕ} (G : GridLaw ι n) (j : ℕ) : ℝ :=
  ∑ i ∈ G.rivals, invGap (G.d i) * wager (G.h j) (G.shift j i)

def tiltMass {ι : Type*} {n : ℕ} (G : GridLaw ι n) (a b : ℕ) : ℝ :=
  ∑ i ∈ G.rivals, invGap (G.d i) * G.q i a b

def prefix_reciprocal_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n) (j : ℕ), j < n →
    1 ≤ G.p 0 (j+1) * allowance G j

theorem prefix_reciprocal : prefix_reciprocal_stmt := by
  intro ι n G j hj
  apply le_trans (G.count j hj)
  unfold allowance
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply le_trans (mul_le_mul_of_nonneg_left (G.conditional j hj i hi) (G.time_pos j hj).le)
  have hd := G.gap i hi
  unfold invGap profile
  rw [G.calibrated j hj i hi]
  apply le_of_eq
  field_simp

def tilt_difference_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n) (a j : ℕ), a ≤ j → j < n →
    likelihood G j * (G.p a j - G.p a (j+1)) ≤ tiltMass G a j - tiltMass G a (j+1)

theorem tilt_difference : tilt_difference_stmt := by
  intro ι n G a j ha hj
  unfold likelihood tiltMass
  rw [Finset.sum_mul, ←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left (G.tilt i hi a j ha hj) (by unfold invGap; positivity)

def shallow_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n), Envelope G.Φ →
    ∀ j < n, G.h j ≤ hCut → allowance G j < aCut * totalGap G

theorem shallow : shallow_stmt := by
  intro ι n G h j hj hh
  unfold allowance totalGap
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty G.nonempty
  intro i hi
  rw [mul_comm aCut]
  have hd := G.gap i hi
  exact mul_lt_mul_of_pos_left ((h _ _ (G.nonneg j hj i hi)).1 hh)
    (by unfold invGap; positivity)

def deep_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n), Envelope G.Φ →
    ∀ j < n, hCut ≤ G.h j → cTilt * allowance G j ≤ likelihood G j

theorem deep : deep_stmt := by
  intro ι n G h j hj hh
  unfold allowance likelihood
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((h _ _ (G.nonneg j hj i hi)).2 hh)
    (by unfold invGap; positivity)

def crossing_evidence_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n), Envelope G.Φ →
    ∀ j < n, G.p 0 (j+1) * (aCut*totalGap G) ≤ 1 →
      cTilt*(aCut*totalGap G) ≤ likelihood G j

theorem crossing_evidence : crossing_evidence_stmt := by
  intro ι n G h j hj hp
  have bound := prefix_reciprocal G j hj
  have p := G.prob 0 (j+1) (Nat.zero_le _) hj
  have q : 0 < G.p 0 (j+1) := lt_of_le_of_ne p (by
    intro z
    rw [←z,zero_mul] at bound
    norm_num at bound)
  have lb := le_of_mul_le_mul_left (hp.trans bound) q
  have b : hCut ≤ G.h j := by
    by_contra! small
    exact (shallow G h j hj small.le).not_ge lb
  exact (mul_le_mul_of_nonneg_left lb (by norm_num [cTilt] : 0 ≤ cTilt)).trans (deep G h j hj b)

def monotone_gate_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n), ∀ i j, i ≤ j → j ≤ n →
    G.p 0 j ≤ G.p 0 i

theorem monotone_gate : monotone_gate_stmt := by
  intro ι n G i j hij hj
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (G.decrease 0 j (Nat.zero_le _) hj).trans (ih (by omega))

def tilt_budget_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n), Envelope G.Φ → 0 < totalGap G →
    ∀ a < n, G.p 0 (a+1) * (aCut*totalGap G) ≤ 1 →
      ∀ j, a ≤ j → j ≤ n → cTilt*(aCut*totalGap G)*(1-G.p a j) ≤
        totalGap G - tiltMass G a j

theorem tilt_budget : tilt_budget_stmt := by
  intro ι n G h hg a ha hp j haj hj
  induction j,haj using Nat.le_induction with
  | base =>
    have init : tiltMass G a a = totalGap G := by
      unfold tiltMass totalGap
      apply Finset.sum_congr rfl
      intro i hi
      rw [G.tilted_start i hi a ha.le,mul_one]
    rw [G.start a ha.le,init]
    simp
  | succ j hj' ih =>
    have low := mul_le_mul_of_nonneg_right (monotone_gate G (a+1) (j+1) (by omega) hj)
      (show 0 ≤ aCut*totalGap G by unfold aCut; positivity)
    have L := crossing_evidence G h j hj (low.trans hp)
    have A := mul_le_mul_of_nonneg_right L (sub_nonneg.mpr (G.decrease a j hj' hj))
    have B := tilt_difference G a j hj' hj
    linarith only [ih (by omega),A,B]

def survival_tail_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n), Envelope G.Φ → 0 < totalGap G →
    ∀ a < n, G.p 0 (a+1) * (aCut*totalGap G) ≤ 1 → 5968/10000 ≤ G.p a n

theorem survival_tail : survival_tail_stmt := by
  intro ι n G h hg a ha hp
  have bound := tilt_budget G h hg a ha hp n ha.le le_rfl
  have nz : 0 ≤ tiltMass G a n := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (by unfold invGap; positivity) (G.tilted_nonneg i hi a n ha.le le_rfl)
  have y : cTilt*aCut*(1-G.p a n) ≤ 1 := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [nz,bound]
  norm_num [aCut,cTilt] at y
  linarith

/-- Conditional rare-success estimate after the simultaneous count test.
The scalar lower bound is uniform in the number of stages and labels. -/
def survival_bound_stmt : Prop :=
  ∀ {ι : Type*} {n : ℕ} (G : GridLaw ι n), Envelope G.Φ → 5 ≤ totalGap G →
     51/100 < totalGap G * G.p 0 n

theorem survival_bound : survival_bound_stmt := by
  classical
  intro ι n G h hg
  have pos : 0 < totalGap G := by linarith
  by_cases hit : ∃ a < n, G.p 0 (a+1) * (aCut*totalGap G) ≤ 1
  · let a := Nat.find hit
    obtain ⟨ha,hp⟩ := Nat.find_spec hit
    change a < n at ha
    change G.p 0 (a+1) * (aCut*totalGap G) ≤ 1 at hp
    have first : 1 < G.p 0 a * (aCut*totalGap G) := by
      by_cases z : a = 0
      · rw [z,G.start 0 (Nat.zero_le _),one_mul]
        unfold aCut
        linarith
      have mn := Nat.find_min hit (show a-1 < a by omega)
      have a0 : a-1+1 = a := by omega
      simp only [a0] at mn
      exact lt_of_not_ge (fun g => mn ⟨by omega,g⟩)
    have b := survival_tail G h pos a ha hp
    have c := mul_le_mul_of_nonneg_left b (G.prob 0 a (Nat.zero_le _) ha.le)
    have e := mul_le_mul_of_nonneg_left (c.trans (G.association a ha.le)) pos.le
    unfold aCut at first
    linarith only [e,first]
  have fp : 1 < G.p 0 n * (aCut*totalGap G) := by
    cases n with
    | zero =>
      rw [G.start 0 le_rfl]
      unfold aCut
      linarith
    | succ n =>
      exact lt_of_not_ge (fun p => hit ⟨n,by omega,p⟩)
  unfold aCut at fp
  linarith only [fp]

def end_point_stmt : Prop :=
  ∀ H p R : ℝ, 0 < H → 51/100 < H*p → 0 ≤ R →
    1 - (100/51+R/(200*H*p))/4 ≤ H * (p/(1+R/200))

theorem end_point : end_point_stmt := by
  intro H p R hp h hr
  have pp : 0 < p := pos_of_mul_pos_right (by linarith : 0 < H*p) hp.le
  have e1 : 1/(H*p) ≤ 100/51 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e2 : 1 - (1/(H*p)+R/(200*H*p))/4 ≤ H * (p/(1+R/200)) := by
    field_simp
    linarith only [sq_nonneg (400*H*p-200-R)]
  linarith only [e1,e2]

def rare_average_stmt : Prop :=
  ∀ {Ω : Type*} (s : Finset Ω) (w p R : Ω → ℝ) (H : ℝ), 0 < H →
    (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, 51/100 < H*p i) → (∀ i ∈ s, 0 ≤ R i) →
    999/1000 ≤ ∑ i ∈ s, w i → (∑ i ∈ s, w i*(R i/p i)) ≤ H →
    101/200 < H * ∑ i ∈ s, w i * (p i/(1+R i/200))

theorem rare_average : rare_average_stmt := by
  intro Ω s w p R H hH hw hp hR total risk
  have e : (∑ i ∈ s, ((1 - 25/51)*w i - (1/(800*H))*(w i*(R i/p i)))) ≤
      ∑ i ∈ s, H*(w i*(p i/(1+R i/200))) := by
    apply Finset.sum_le_sum
    intro i hi
    have v := mul_le_mul_of_nonneg_right
      (end_point H (p i) (R i) hH (hp i hi) (hR i hi)) (hw i hi)
    simp only [div_eq_mul_inv,mul_inv_rev] at v ⊢
    linarith only [v]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at e
  have small : 1/(800*H)*(∑ i ∈ s, w i*(R i/p i)) ≤ 1/800 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  linarith

/-! ### A hidden label at every budget

The stepwise inputs are stopped event probabilities, the independence
of the hidden index in the reference experiment (an expected count
budget), and the squared variation estimate from Gaussian likelihoods.
The levels, the normalization, and the number of batches are variable.
-/

def scale (B : ℝ) : ℝ := 1/(65536*B^3)
def limitN (B T a : ℝ) : ℝ := 16*B*T/a

def drop_limit_stmt : Prop :=
  ∀ B T s x y : ℝ, 0 < B → 0 < T → 0 < x → y*s = x →
    limitN B T x * (scale B * s/T*y) = (2*(1/(128*B)))^2

theorem drop_limit : drop_limit_stmt := by
  intro B T s x y hB hT hx h
  unfold limitN scale
  field_simp
  linarith only [h]

def count_budget_stmt : Prop :=
  ∀ B T a q : ℝ, 0 < B → 0 < T → 0 < a → limitN B T a * (a*q) ≤ T →
    q ≤ 1/(16*B)

theorem count_budget : count_budget_stmt := by
  intro B T a q hB hT ha h
  unfold limitN at h
  rw [div_mul_eq_mul_div,div_le_iff₀ ha] at h
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < T*a by positivity)
  linarith only [h]

def cross_event_stmt : Prop :=
  ∀ B p q r z : ℝ, 0 < B → r ≤ p+z → 4*(z-q)^2 ≤ (2*(1/(128*B)))^2 →
    r ≤ p+q+1/(128*B)

theorem cross_event : cross_event_stmt := by
  intro B p q r z h h₀ h₁
  by_contra! h₂
  have x : 0 < z-q-1/(128*B) := by linarith only [h₀,h₂]
  have y : 0 < z-q+1/(128*B) := by
    have t : 0 < 1/(128*B) := by positivity
    linarith
  linarith only [h₁,mul_pos x y]

/-- p j records a crossing at decision j. q j, z j compare events
under the reference given level at least j and the test with stopping.
For j=B the decision is the final answer, the shift factor is one. -/
structure Experiment (B : ℕ) (T s : ℝ) where
  count : 1 ≤ B
  horizon : 0 < T
  root : 8 ≤ s
  a : ℕ → ℝ
  ap : ∀ j, j < B → 0 < a j
  ratio_tail : ∀ j, j < B → a (j+1)*s = a j
  terminal : a B = 1
  p : ℕ → ℝ
  q : ℕ → ℝ
  z : ℕ → ℝ
  budget : ∀ j, j < B → limitN B T (a j) * (a j*q j) ≤ T
  guess : 8*q B ≤ 1
  first : p 1 ≤ q 0
  stop : ∀ j, j < B → p (j+2) ≤ p (j+1)+z (j+1)
  gaussian : ∀ j, j < B → 4*(z (j+1)-q (j+1))^2 ≤
    limitN B T (a j) * (scale B * s/T*a (j+1))

def after_stop_stmt : Prop :=
  ∀ {B : ℕ} {T s : ℝ} (E : Experiment B T s) (j : ℕ), j < B →
    E.p (j+2) ≤ E.p (j+1)+E.q (j+1)+1/(128*B)

theorem after_stop : after_stop_stmt := by
  intro B T s E j h
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast E.count
  apply cross_event B _ _ _ _ (by linarith) (E.stop j h)
  rw [←drop_limit B T s (E.a j) (E.a (j+1)) (by linarith)
    E.horizon (E.ap j h) (E.ratio_tail j h)]
  exact E.gaussian j h

def crossings_stmt : Prop :=
  ∀ {B : ℕ} {T s : ℝ} (E : Experiment B T s) (j : ℕ), j < B →
    E.p (j+1) ≤ (↑j+1)*(1/(16*B)) + ↑j*(1/(128*B))

theorem crossings : crossings_stmt := by
  intro B T s E j h
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast E.count
  induction j with
  | zero =>
    simpa using E.first.trans (count_budget _ _ _ _ (by linarith) E.horizon
      (E.ap 0 h) (E.budget 0 h))
  | succ j ih =>
    have hj : j < B := by omega
    have q := count_budget _ _ _ _ (by linarith) E.horizon
      (E.ap (j+1) h) (E.budget (j+1) h)
    push_cast
    linarith only [after_stop E j hj,ih hj,q]

def hidden_success_stmt : Prop :=
  ∀ {B : ℕ} {T s : ℝ} (E : Experiment B T s), E.p (B+1) ≤ 25/128

theorem hidden_success : hidden_success_stmt := by
  intro B T s E
  obtain _ | B := B
  · have := E.count
    omega
  have h := after_stop E B (by omega)
  have e := crossings E B (by omega)
  have b : ((B:ℝ)+1)*(1/(16*((B:ℝ)+1))) = 1/16 := by field_simp
  have d : ((B:ℝ)+1)*(1/(128*((B:ℝ)+1))) = 1/128 := by field_simp
  push_cast at h e
  linarith only [h,e,E.guess,b,d]

def weighted_obstruction_stmt : Prop :=
  ∀ {Ω : Type*} (S : Finset Ω) (w h p : Ω → ℝ) (M : ℝ), 0 < M →
    (∀ i ∈ S, 0 ≤ w i ∧ 0 ≤ h i ∧ 0 ≤ p i) →
    ∑ i ∈ S, w i = 1 → (∑ i ∈ S, w i * h i) ≤ M → (∑ i ∈ S, w i*p i) ≤ 25/128 →
    ∃ i ∈ S, h i ≤ 4*M ∧ 1/3 ≤ 1-p i

theorem weighted_obstruction : weighted_obstruction_stmt := by
  intro Ω S w h p M m good hw hh hp
  by_contra! fail
  have e : (∑ i ∈ S, 2*M * w i) ≤
      ∑ i ∈ S, (w i*h i + (3*M)*(w i*p i)) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨x,y,z⟩ := good i hi
    have u : 2*M ≤ h i + 3*M*p i := by
      by_cases v : h i ≤ 4*M
      · have f := mul_lt_mul_of_pos_left (fail i hi v) m
        linarith
      have f := mul_nonneg m.le z
      linarith
    linarith only [mul_le_mul_of_nonneg_left u x]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hw] at e
  linarith only [e,hh,m,mul_le_mul_of_nonneg_left hp m.le]

def hard_member_stmt : Prop :=
  ∀ {Ω : Type*} {B : ℕ} {T s : ℝ} (E : Experiment B T s)
    (S : Finset Ω) (w H p : Ω → ℝ),
    (∀ i ∈ S, 0 ≤ w i ∧ 0 < H i ∧ 0 ≤ p i) → ∑ i ∈ S, w i = 1 →
    (∑ i ∈ S, w i * (H i * (scale B * s/T))) ≤ B+8 →
    (∑ i ∈ S, w i * p i) = E.p (B+1) →
    ∃ i ∈ S, 1/3 ≤ 1-p i ∧
      H i/T * Real.log (1/(1-p i)) ≤ 4*(B+8)*Real.log 3/(scale B*s)

theorem hard_member : hard_member_stmt := by
  intro Ω B T s E S w H p good hw hh hp
  have hb : 0 < (B:ℝ) := by
    have h := E.count
    exact_mod_cast h
  have ss : 0 < s := by linarith only [E.root]
  have gd : 0 < scale B := by unfold scale; positivity
  have tp := E.horizon
  obtain ⟨i,hi,h,err⟩ := weighted_obstruction S w (fun j => H j*(scale B*s/T)) p
    (B+8) (by positivity) (by
      intro j hj
      obtain ⟨e,f,g⟩ := good j hj
      exact ⟨e,by positivity,g⟩) hw hh (hp.le.trans (hidden_success E))
  refine ⟨i,hi,err,?_⟩
  have gi := (good i hi).2.1
  have l : Real.log (1/(1-p i)) ≤ Real.log 3 :=
    Real.log_le_log (div_pos one_pos (by linarith)) (by
      rw [div_le_iff₀ (by linarith)]
      linarith)
  apply le_trans (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ H i/T))
  rw [le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)) using 1
  ring

/-! ### A positive feasible two-batch benchmark

With equal weights at both stages, report the largest sum of the two
responses. This certifies the usual uniform-allocation baseline at the
same total capital as the obstruction.
-/

def split_cost_stmt : Prop :=
  ∀ a b c x y z u v w : ℝ, b < a → c < a → x+u ≤ y+v →
    16/21 ≤ (16/21 * ((x-a)^2+(u-a)^2+(y-b)^2+(v-b)^2+(z-c)^2+(w-c)^2)) *
      gapCost a b c

theorem split_cost : split_cost_stmt := by
  intro a b c x y z u v w h1 h2 h3
  rw [mul_assoc]
  apply le_mul_of_one_le_right (by norm_num)
  apply gap_direct _ _ _ _ h1 h2
  have p := sq_le_sq₀ (by linarith : 0 ≤ a-b)
    (by linarith : 0 ≤ ((a-x)+(a-u)+(y-b)+(v-b))/2) |>.mpr (by linarith)
  linarith only [p,sq_nonneg ((a-x)-(a-u)),sq_nonneg ((y-b)-(v-b)),
    sq_nonneg ((a-x)+(a-u)-((y-b)+(v-b))),sq_nonneg (z-c),sq_nonneg (w-c)]

def equal_batches_stmt : Prop := Game (16/21)

theorem equal_batches : equal_batches_stmt := by
  refine ⟨fun _ => 16/21,by intros; norm_num,?_,?_⟩
  · norm_num [Fin.sum_univ_three,capital]
  intro x
  refine ⟨fun _ => 32/21,⟨by intros; norm_num,?_⟩,?_⟩
  · norm_num [Fin.sum_univ_three,capital]
  intro z
  obtain ⟨o,_,ho⟩ := Finset.exists_max_image Finset.univ (fun i => x i+z i)
    (Finset.univ_nonempty : (Finset.univ : Finset Label).Nonempty)
  refine ⟨o,?_⟩
  intro i j k u a b c hab hac ne
  have alt : o = j ∨ o = k := by
    by_contra! hh
    have v := order_sum i j k u (fun l => if o = l then 1 else 0)
    simp [ne,hh.1,hh.2] at v
  have hx : x i + z i ≤ x o + z o := ho i (Finset.mem_univ _)
  unfold debit
  rcases alt with rfl|rfl
  · convert split_cost a b c (x i) (x o) (x k) (z i) (z o) (z k) hab hac hx using 1
    ring
  convert split_cost a c b (x i) (x o) (x j) (z i) (z o) (z j) hac hab hx using 1
  unfold gapCost
  ring

end

end UniformRate

-- Public statement comparisons and dependency reports.
example : UniformRate.order_sum_stmt := UniformRate.order_sum
#print axioms UniformRate.order_sum
example : UniformRate.repeat_debit_stmt := UniformRate.repeat_debit
#print axioms UniformRate.repeat_debit
example : UniformRate.test_values_stmt := UniformRate.test_values
#print axioms UniformRate.test_values
example : UniformRate.forced_label_stmt := UniformRate.forced_label
#print axioms UniformRate.forced_label
example : UniformRate.pilot_line_stmt := UniformRate.pilot_line
#print axioms UniformRate.pilot_line
example : UniformRate.pair_line_stmt := UniformRate.pair_line
#print axioms UniformRate.pair_line
example : UniformRate.rigid_stmt := UniformRate.rigid
#print axioms UniformRate.rigid
example : UniformRate.small_pilot_stmt := UniformRate.small_pilot
#print axioms UniformRate.small_pilot
example : UniformRate.debit_identity_stmt := UniformRate.debit_identity
#print axioms UniformRate.debit_identity
example : UniformRate.charge_cap_stmt := UniformRate.charge_cap
#print axioms UniformRate.charge_cap
example : UniformRate.charge_bound_stmt := UniformRate.charge_bound
#print axioms UniformRate.charge_bound
example : UniformRate.quiet_charge_stmt := UniformRate.quiet_charge
#print axioms UniformRate.quiet_charge
example : UniformRate.full_charge_stmt := UniformRate.full_charge
#print axioms UniformRate.full_charge
example : UniformRate.incompatibility_stmt := UniformRate.incompatibility
#print axioms UniformRate.incompatibility
example : UniformRate.two_batches_stmt := UniformRate.two_batches
#print axioms UniformRate.two_batches
example : UniformRate.lower_spec_stmt := UniformRate.lower_spec
#print axioms UniformRate.lower_spec
example : UniformRate.advance_stmt := UniformRate.advance
#print axioms UniformRate.advance
example : UniformRate.count_bounds_stmt := UniformRate.count_bounds
#print axioms UniformRate.count_bounds
example : UniformRate.count_mono_stmt := UniformRate.count_mono
#print axioms UniformRate.count_mono
example : UniformRate.count_le_stmt := UniformRate.count_le
#print axioms UniformRate.count_le
example : UniformRate.pair_floor_stmt := UniformRate.pair_floor
#print axioms UniformRate.pair_floor
example : UniformRate.count_total_stmt := UniformRate.count_total
#print axioms UniformRate.count_total
example : UniformRate.level_le_stmt := UniformRate.level_le
#print axioms UniformRate.level_le
example : UniformRate.falling_stmt := UniformRate.falling
#print axioms UniformRate.falling
example : UniformRate.at_prefix_stmt := UniformRate.at_prefix
#print axioms UniformRate.at_prefix
example : UniformRate.recommendation_stmt := UniformRate.recommendation
#print axioms UniformRate.recommendation
example : UniformRate.omission_stmt := UniformRate.omission
#print axioms UniformRate.omission
example : UniformRate.prefix_comparison_stmt := UniformRate.prefix_comparison
#print axioms UniformRate.prefix_comparison
example : UniformRate.cap_stmt := UniformRate.cap
#print axioms UniformRate.cap
example : UniformRate.error_split_stmt := UniformRate.error_split
#print axioms UniformRate.error_split
example : UniformRate.step_pos_stmt := UniformRate.step_pos
#print axioms UniformRate.step_pos
example : UniformRate.tm_mono_stmt := UniformRate.tm_mono
#print axioms UniformRate.tm_mono
example : UniformRate.tm_pos_stmt := UniformRate.tm_pos
#print axioms UniformRate.tm_pos
example : UniformRate.endpoint_stmt := UniformRate.endpoint
#print axioms UniformRate.endpoint
example : UniformRate.budget_stmt := UniformRate.budget
#print axioms UniformRate.budget
example : UniformRate.grid_integer_stmt := UniformRate.grid_integer
#print axioms UniformRate.grid_integer
example : UniformRate.interval_loss_stmt := UniformRate.interval_loss
#print axioms UniformRate.interval_loss
example : UniformRate.loss_mono_stmt := UniformRate.loss_mono
#print axioms UniformRate.loss_mono
example : UniformRate.prefix_loss_stmt := UniformRate.prefix_loss
#print axioms UniformRate.prefix_loss
example : UniformRate.paired_support_stmt := UniformRate.paired_support
#print axioms UniformRate.paired_support
example : UniformRate.single_support_stmt := UniformRate.single_support
#print axioms UniformRate.single_support
example : UniformRate.variance_stmt := UniformRate.variance
#print axioms UniformRate.variance
example : UniformRate.time_variance_stmt := UniformRate.time_variance
#print axioms UniformRate.time_variance
example : UniformRate.direct_loss_stmt := UniformRate.direct_loss
#print axioms UniformRate.direct_loss
example : UniformRate.crossing_loss_stmt := UniformRate.crossing_loss
#print axioms UniformRate.crossing_loss
example : UniformRate.omitted_loss_stmt := UniformRate.omitted_loss
#print axioms UniformRate.omitted_loss
example : UniformRate.gap_aggregate_stmt := UniformRate.gap_aggregate
#print axioms UniformRate.gap_aggregate
example : UniformRate.gap_direct_stmt := UniformRate.gap_direct
#print axioms UniformRate.gap_direct
example : UniformRate.energy_nonnegative_stmt := UniformRate.energy_nonnegative
#print axioms UniformRate.energy_nonnegative
example : UniformRate.capped_pairs_stmt := UniformRate.capped_pairs
#print axioms UniformRate.capped_pairs
example : UniformRate.pair_bound_stmt := UniformRate.pair_bound
#print axioms UniformRate.pair_bound
example : UniformRate.pair_balance_stmt := UniformRate.pair_balance
#print axioms UniformRate.pair_balance
example : UniformRate.support_stmt := UniformRate.support
#print axioms UniformRate.support
example : UniformRate.supported_equality_stmt := UniformRate.supported_equality
#print axioms UniformRate.supported_equality
example : UniformRate.indivisible_stmt := UniformRate.indivisible
#print axioms UniformRate.indivisible
example : UniformRate.contact_cost_stmt := UniformRate.contact_cost
#print axioms UniformRate.contact_cost
example : UniformRate.arithmetic_rate_stmt := UniformRate.arithmetic_rate
#print axioms UniformRate.arithmetic_rate
example : UniformRate.weight_sub_stmt := UniformRate.weight_sub
#print axioms UniformRate.weight_sub
example : UniformRate.squares_sub_stmt := UniformRate.squares_sub
#print axioms UniformRate.squares_sub
example : UniformRate.one_square_stmt := UniformRate.one_square
#print axioms UniformRate.one_square
example : UniformRate.high_mark_stmt := UniformRate.high_mark
#print axioms UniformRate.high_mark
example : UniformRate.high_group_stmt := UniformRate.high_group
#print axioms UniformRate.high_group
example : UniformRate.score_close_stmt := UniformRate.score_close
#print axioms UniformRate.score_close
example : UniformRate.cut_charge_stmt := UniformRate.cut_charge
#print axioms UniformRate.cut_charge
example : UniformRate.nested_charge_stmt := UniformRate.nested_charge
#print axioms UniformRate.nested_charge
example : UniformRate.final_charge_stmt := UniformRate.final_charge
#print axioms UniformRate.final_charge
example : UniformRate.recurrence_values_stmt := UniformRate.recurrence_values
#print axioms UniformRate.recurrence_values
example : UniformRate.power_step_stmt := UniformRate.power_step
#print axioms UniformRate.power_step
example : UniformRate.power_mono_stmt := UniformRate.power_mono
#print axioms UniformRate.power_mono
example : UniformRate.increasing_offset_stmt := UniformRate.increasing_offset
#print axioms UniformRate.increasing_offset
example : UniformRate.bound_offset_stmt := UniformRate.bound_offset
#print axioms UniformRate.bound_offset
example : UniformRate.bounded_path_stmt := UniformRate.bounded_path
#print axioms UniformRate.bounded_path
example : UniformRate.no_drift_stmt := UniformRate.no_drift
#print axioms UniformRate.no_drift
example : UniformRate.product_step_stmt := UniformRate.product_step
#print axioms UniformRate.product_step
example : UniformRate.terminal_path_stmt := UniformRate.terminal_path
#print axioms UniformRate.terminal_path
example : UniformRate.rank_slope_stmt := UniformRate.rank_slope
#print axioms UniformRate.rank_slope
example : UniformRate.rank_product_stmt := UniformRate.rank_product
#print axioms UniformRate.rank_product
example : UniformRate.rank_budget_stmt := UniformRate.rank_budget
#print axioms UniformRate.rank_budget
example : UniformRate.remove_slot_stmt := UniformRate.remove_slot
#print axioms UniformRate.remove_slot
example : UniformRate.compare_cut_stmt := UniformRate.compare_cut
#print axioms UniformRate.compare_cut
example : UniformRate.same_barrier_stmt := UniformRate.same_barrier
#print axioms UniformRate.same_barrier
example : UniformRate.reserved_slot_stmt := UniformRate.reserved_slot
#print axioms UniformRate.reserved_slot
example : UniformRate.mass_order_stmt := UniformRate.mass_order
#print axioms UniformRate.mass_order
example : UniformRate.rival_cancellation_stmt := UniformRate.rival_cancellation
#print axioms UniformRate.rival_cancellation
example : UniformRate.prefix_reciprocal_stmt := UniformRate.prefix_reciprocal
#print axioms UniformRate.prefix_reciprocal
example : UniformRate.tilt_difference_stmt := UniformRate.tilt_difference
#print axioms UniformRate.tilt_difference
example : UniformRate.shallow_stmt := UniformRate.shallow
#print axioms UniformRate.shallow
example : UniformRate.deep_stmt := UniformRate.deep
#print axioms UniformRate.deep
example : UniformRate.crossing_evidence_stmt := UniformRate.crossing_evidence
#print axioms UniformRate.crossing_evidence
example : UniformRate.monotone_gate_stmt := UniformRate.monotone_gate
#print axioms UniformRate.monotone_gate
example : UniformRate.tilt_budget_stmt := UniformRate.tilt_budget
#print axioms UniformRate.tilt_budget
example : UniformRate.survival_tail_stmt := UniformRate.survival_tail
#print axioms UniformRate.survival_tail
example : UniformRate.survival_bound_stmt := UniformRate.survival_bound
#print axioms UniformRate.survival_bound
example : UniformRate.end_point_stmt := UniformRate.end_point
#print axioms UniformRate.end_point
example : UniformRate.rare_average_stmt := UniformRate.rare_average
#print axioms UniformRate.rare_average
example : UniformRate.drop_limit_stmt := UniformRate.drop_limit
#print axioms UniformRate.drop_limit
example : UniformRate.count_budget_stmt := UniformRate.count_budget
#print axioms UniformRate.count_budget
example : UniformRate.cross_event_stmt := UniformRate.cross_event
#print axioms UniformRate.cross_event
example : UniformRate.after_stop_stmt := UniformRate.after_stop
#print axioms UniformRate.after_stop
example : UniformRate.crossings_stmt := UniformRate.crossings
#print axioms UniformRate.crossings
example : UniformRate.hidden_success_stmt := UniformRate.hidden_success
#print axioms UniformRate.hidden_success
example : UniformRate.weighted_obstruction_stmt := UniformRate.weighted_obstruction
#print axioms UniformRate.weighted_obstruction
example : UniformRate.hard_member_stmt := UniformRate.hard_member
#print axioms UniformRate.hard_member
example : UniformRate.split_cost_stmt := UniformRate.split_cost
#print axioms UniformRate.split_cost
example : UniformRate.equal_batches_stmt := UniformRate.equal_batches
#print axioms UniformRate.equal_batches

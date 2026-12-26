import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# The hard control boundary in distributional learning

This file treats a three-state discrete recursion, its realization on a
clipped categorical grid, and finite inequalities used for quantile
projection and point convergence. The population recursion allows every
common positive stepsize at most one with divergent sum. No formal
argument relies on floating point simulations.
-/

open Finset Filter Topology

namespace HardControl

noncomputable section

abbrev SeqR := ℕ → ℝ

def Admissible (w : SeqR) : Prop :=
  (∀ n, 0 < w n ∧ w n ≤ 1) ∧ ¬ Summable w

def harmonic (n : ℕ) : ℝ := 1 / (n + 2 : ℝ)

def harmonic_steps_stmt : Prop :=
  Admissible harmonic ∧ Summable (fun n => harmonic n ^ 2)

theorem harmonic_steps : harmonic_steps_stmt := by
  constructor
  · constructor
    · intro n
      unfold harmonic
      exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    · intro h
      apply Real.not_summable_one_div_natCast
      rw [← summable_nat_add_iff 2]
      unfold harmonic at h
      simpa using h
  · have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    rw [← summable_nat_add_iff 2] at h
    simpa [harmonic, div_pow] using h

/-- Nonnegative gaps select A. Its predecessor is driven down. -/
def drive (q : ℝ) : ℝ := if 0 ≤ q then -1 else 1

def move (r x y : ℝ) : ℝ := (1-r)*x + r*drive y

def Mixed (x y z : ℝ) : Prop :=
  (0 ≤ x ∧ y < 0) ∨ (0 ≤ y ∧ z < 0) ∨ (0 ≤ z ∧ x < 0)

def mass (x y z : ℝ) : ℝ := |x|+|y|+|z|

def Cycles (w x y z : SeqR) : Prop :=
  ∀ n, x (n+1) = move (w n) (x n) (y n) ∧
       y (n+1) = move (w n) (y n) (z n) ∧
       z (n+1) = move (w n) (z n) (x n)

def JointLimit (x y z : SeqR) : Prop :=
  ∃ a b c : ℝ, Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 b) ∧ Tendsto z atTop (𝓝 c)

lemma mixed_rot {x y z : ℝ} (h : Mixed x y z) : Mixed z x y := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

lemma mass_rot (x y z : ℝ) : mass z x y = mass x y z := by
  unfold mass
  ring

lemma first_edge {x y z r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hx : 0 ≤ x) (hy : y < 0) :
    Mixed (move r x y) (move r y z) (move r z x) ∧
    (1-r)*mass x y z+r ≤ mass (move r x y) (move r y z) (move r z x) := by
  have hp : 0 ≤ 1-r := sub_nonneg.mpr hr'
  have hu : 0 < (1-r)*x+r := add_pos_of_nonneg_of_pos (mul_nonneg hp hx) hr
  have e : move r x y = (1-r)*x+r := by simp [move, drive, hy.not_ge]
  have f : move r z x = (1-r)*z-r := by simp [move, drive, hx, sub_eq_add_neg]
  rw [e,f]
  by_cases hz : 0 ≤ z
  · have g : move r y z = (1-r)*y-r := by simp [move, drive, hz, sub_eq_add_neg]
    rw [g]
    have hv : (1-r)*y-r < 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos hp hy.le]
    refine ⟨Or.inl ⟨hu.le,hv⟩, ?_⟩
    unfold mass
    rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_nonneg hz, abs_of_pos hu, abs_of_neg hv]
    linarith [le_abs_self ((1-r)*z-r)]
  · have hn := lt_of_not_ge hz
    have g : move r y z = (1-r)*y+r := by simp [move, drive, hz]
    rw [g]
    have hw : (1-r)*z-r < 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos hp hn.le]
    constructor
    · rcases lt_or_ge ((1-r)*y+r) 0 with hv|hv
      · exact Or.inl ⟨hu.le,hv⟩
      · exact Or.inr (Or.inl ⟨hv,hw⟩)
    · unfold mass
      rw [abs_of_nonneg hx, abs_of_neg hy, abs_of_neg hn, abs_of_pos hu, abs_of_neg hw]
      linarith [neg_le_abs ((1-r)*y+r)]

def mixed_step_stmt : Prop :=
  ∀ (x y z r : ℝ), 0 < r → r ≤ 1 → Mixed x y z →
    Mixed (move r x y) (move r y z) (move r z x) ∧
    (1-r)*mass x y z+r ≤ mass (move r x y) (move r y z) (move r z x)

theorem mixed_step : mixed_step_stmt := by
  intro x y z r hr hp hm
  rcases hm with h|h|h
  · exact first_edge hr hp h.1 h.2
  · obtain ⟨hu,hv⟩ := first_edge (z := x) hr hp h.1 h.2
    rw [mass_rot y z x, mass_rot (move r y z) (move r z x) (move r x y)]
    exact ⟨mixed_rot hu, hv⟩
  · obtain ⟨hu,hv⟩ := first_edge (z := y) hr hp h.1 h.2
    rw [mass_rot x y z, mass_rot (move r x y) (move r y z) (move r z x)] at hv
    exact ⟨mixed_rot (mixed_rot hu), hv⟩

def persistent_radius_stmt : Prop :=
  ∀ (w x y z : SeqR), Admissible w → Cycles w x y z → Mixed (x 0) (y 0) (z 0) →
  ∀ n, Mixed (x n) (y n) (z n) ∧
       min (mass (x 0) (y 0) (z 0)) 1 ≤ mass (x n) (y n) (z n)

theorem persistent_radius : persistent_radius_stmt := by
  intro w x y z hw hd hm n
  induction n with
  | zero => exact ⟨hm, min_le_left ..⟩
  | succ n ih =>
    rw [(hd n).1, (hd n).2.1, (hd n).2.2]
    have hr := hw.1 n
    obtain ⟨h,h'⟩ := mixed_step _ _ _ _ hr.1 hr.2 ih.1
    refine ⟨h, le_trans ?_ h'⟩
    have h₁ := mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hr.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (mass (x 0) (y 0) (z 0)) 1) hr.1.le
    linarith

/-- A row clock permits missed updates, with no density requirement. -/
def Clock (w : SeqR) := (∀ n, 0 ≤ w n ∧ w n ≤ 1) ∧ ¬ Summable w

lemma from_admissible {w : SeqR} (hw : Admissible w) : Clock w :=
  ⟨fun n => ⟨(hw.1 n).1.le,(hw.1 n).2⟩, hw.2⟩

def descent_impossible_stmt : Prop :=
  ∀ (w f : SeqR) (c : ℝ), Clock w →
    (∀ᶠ n in atTop, c ≤ f n ∧ w n ≤ f n - f (n+1)) → False

theorem descent_impossible : descent_impossible_stmt := by
  intro w f c hw h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  apply hw.2
  rw [← summable_nat_add_iff N]
  refine summable_of_sum_range_le (c := f N - c) (fun n => (hw.1 _).1) ?_
  intro n
  have a : ∑ i ∈ range n, w (i+N) ≤
      ∑ i ∈ range n, ((-f ((i+1)+N))-(-f (i+N))) := by
    apply sum_le_sum
    intro i _
    linarith [(hN (i+N) (by omega)).2, show f (i + N + 1) = f (i + 1 + N) by
      congr 1; omega]
  rw [sum_range_sub (fun i => -f (i+N)), zero_add] at a
  linarith [(hN (n+N) (by omega)).1]

def opposite_limits_stmt : Prop :=
  ∀ (w x y : SeqR) (a b : ℝ), Admissible w →
  (∀ n, x (n+1) = move (w n) (x n) (y n)) →
  Tendsto x atTop (𝓝 a) → Tendsto y atTop (𝓝 b) →
  (0 < b → a < 0) ∧ (b < 0 → 0 < a)

theorem opposite_limits : opposite_limits_stmt := by
  intro w x y a b hw he ha hb
  constructor
  · intro h
    by_contra! hn
    refine descent_impossible w (fun n => 2*x n) (-1) (from_admissible hw) ?_
    filter_upwards [ha.eventually_const_lt (show -(1/2 : ℝ) < a by linarith),
      hb.eventually_const_lt h] with n hx hy
    rw [he n]
    have hd : drive (y n) = -1 := if_pos hy.le
    unfold move
    rw [hd]
    constructor
    · linarith
    · nlinarith [(hw.1 n).1]
  · intro h
    by_contra! hn
    refine descent_impossible w (fun n => -2*x n) (-1) (from_admissible hw) ?_
    filter_upwards [ha.eventually_lt_const (show a < (1/2 : ℝ) by linarith),
      hb.eventually_lt_const h] with n hx hy
    rw [he n]
    have hd : drive (y n) = 1 := if_neg hy.not_ge
    unfold move
    rw [hd]
    constructor
    · linarith
    · nlinarith [(hw.1 n).1]

lemma odd_loop {a b c : ℝ} (hab : (0 < b → a < 0) ∧ (b < 0 → 0 < a))
    (hbc : (0 < c → b < 0) ∧ (c < 0 → 0 < b))
    (hca : (0 < a → c < 0) ∧ (a < 0 → 0 < c)) : a = 0 := by
  rcases lt_trichotomy a 0 with h|h|h
  · exact False.elim ((hab.2 (hbc.1 (hca.2 h))).not_ge h.le)
  · exact h
  · exact False.elim ((hab.1 (hbc.2 (hca.1 h))).not_ge h.le)

def relay_diverges_stmt : Prop :=
  ∀ w x y z : SeqR, Admissible w → Cycles w x y z →
    Mixed (x 0) (y 0) (z 0) → ¬ JointLimit x y z

theorem relay_diverges : relay_diverges_stmt := by
  intro w x y z hw ht hm h
  obtain ⟨a,b,c,ha,hb,hc⟩ := h
  have e := opposite_limits w x y a b hw (fun n => (ht n).1) ha hb
  have f := opposite_limits w y z b c hw (fun n => (ht n).2.1) hb hc
  have g := opposite_limits w z x c a hw (fun n => (ht n).2.2) hc ha
  have hh : min (mass (x 0) (y 0) (z 0)) 1 ≤ |a|+|b|+|c| :=
    ge_of_tendsto ((ha.abs.add hb.abs).add hc.abs)
      (Eventually.of_forall fun n => (persistent_radius w x y z hw ht hm n).2)
  rw [odd_loop e f g, odd_loop f g e, odd_loop g e f] at hh
  have hp : 0 < mass (x 0) (y 0) (z 0) := by
    unfold mass
    rcases hm with h|h|h
    · linarith [abs_nonneg (x 0), abs_nonneg (z 0), neg_le_abs (y 0), h.2]
    · linarith [abs_nonneg (x 0), abs_nonneg (y 0), neg_le_abs (z 0), h.2]
    · linarith [abs_nonneg (y 0), abs_nonneg (z 0), neg_le_abs (x 0), h.2]
  simp only [abs_zero, add_zero] at hh
  exact (lt_min hp zero_lt_one).not_ge hh

/-! ## Three occupied bins of an arbitrary grid -/

structure Grid where
  top : ℝ
  disc : ℝ
  prob : ℝ
  grid : 2 ≤ top
  disc_lo : 0 < disc
  disc_hi : disc < 1
  prob_lo : 0 < prob
  prob_hi : prob < 1
  balance : 2 * (prob * top - 1) = disc * prob * (1-prob)

def available_grid_stmt : Prop :=
  ∀ M g : ℝ, 2 ≤ M → 0 < g → g < 1 → ∃ p : Grid, p.top = M ∧ p.disc = g

theorem available_grid : available_grid_stmt := by
  intro M g hM hg hk
  let f : ℝ → ℝ := fun t => 2*(t*M-1)-g*t*(1-t)
  have hc : Continuous f := by unfold f; fun_prop
  have he : (0:ℝ) ∈ Set.Icc (f 0) (f 1) := by
    constructor <;> unfold f <;> linarith
  obtain ⟨p,hp,h⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1)
    zero_le_one hc.continuousOn he
  unfold f at h
  have hlo : 0 < p := by
    rcases hp.1.eq_or_lt with e|e
    · rw [← e] at h
      linarith
    · exact e
  have hhi : p < 1 := by
    rcases hp.2.eq_or_lt with e|e
    · rw [e] at h
      linarith
    · exact e
  exact ⟨⟨M,g,p,hM,hg,hk,hlo,hhi,sub_eq_zero.mp h⟩,rfl,rfl⟩

def instance3 : Grid :=
  ⟨2,15/28,8/15,le_rfl,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

def scale (p : Grid) := p.prob*p.top - 1

lemma scale_pos (p : Grid) : 0 < scale p := by
  have h := mul_pos (mul_pos p.disc_lo p.prob_lo) (sub_pos.mpr p.prob_hi)
  unfold scale
  linarith [p.balance]

def actualValue (p : Grid) := p.prob*(p.top-p.disc)/(1-p.prob*p.disc)

def true_optimum_stmt : Prop :=
  ∀ p : Grid, 1 < actualValue p ∧
    p.prob * (p.top-p.disc+p.disc*actualValue p) = actualValue p

theorem true_optimum : true_optimum_stmt := by
  intro p
  have h : 0 < 1-p.prob*p.disc := by
    nlinarith [p.prob_lo,p.disc_hi,p.prob_hi]
  have hx := scale_pos p
  unfold scale at hx
  unfold actualValue
  constructor
  · rw [lt_div_iff₀ h]
    linarith
  · field_simp
    ring

/-- The only possible occupied bins of the risky action after projection
are 0, M-1 and M. The safe action is fixed at the unit atom. -/
structure Row where
  zero : ℝ
  mid : ℝ
  high : ℝ

def Valid (v : Row) : Prop :=
  0 ≤ v.zero ∧ 0 ≤ v.mid ∧ 0 ≤ v.high ∧ v.zero + v.mid + v.high = 1

def mean (p : Grid) (v : Row) := (p.top-1)*v.mid + p.top*v.high

/-- Mass rounded to M-1 on a successful transition, given successor point x. -/
def midweight (p : Grid) (x : ℝ) :=
  p.top - min p.top (max (p.top-1) (p.top-p.disc+p.disc*x))

def endpoint_rounding_stmt : Prop :=
  ∀ p : Grid, midweight p 0 = p.disc ∧
    (∀ x : ℝ, 1 ≤ x → midweight p x = 0) ∧
    (∀ x : ℝ, 0 ≤ x → p.top-1 ≤ p.top-p.disc+p.disc*x)

theorem endpoint_rounding : endpoint_rounding_stmt := by
  intro p
  have hlow : ∀ x : ℝ, 0 ≤ x → p.top-1 ≤ p.top-p.disc+p.disc*x := by
    intro x hx
    linarith [p.disc_hi, mul_nonneg p.disc_lo.le hx]
  refine ⟨?_, ?_, hlow⟩
  · unfold midweight
    rw [max_eq_right (hlow 0 le_rfl), min_eq_right (by linarith [p.disc_lo])]
    ring
  · intro x hx
    unfold midweight
    rw [max_eq_right (hlow x (by linarith)), min_eq_left (by nlinarith [p.disc_lo]), sub_self]

def selectedMid (p : Grid) (v : Row) :=
  if 1 ≤ mean p v then v.zero*midweight p 0 +
    v.mid*midweight p (p.top-1) + v.high*midweight p p.top
  else midweight p 1

def backup (p : Grid) (v : Row) : Row :=
  ⟨1-p.prob,p.prob*selectedMid p v,p.prob*(1-selectedMid p v)⟩

def mixture (r : ℝ) (u v : Row) : Row :=
  ⟨(1-r)*u.zero+r*v.zero,(1-r)*u.mid+r*v.mid,(1-r)*u.high+r*v.high⟩

def ideal (p : Grid) (v : Row) : Prop :=
  Valid v ∧ v.zero = 1-p.prob

def signedGap (p : Grid) (v : Row) := (mean p v-1)/scale p

lemma choose_mid (p : Grid) (v : Row) :
    selectedMid p v = if 1 ≤ mean p v then v.zero*p.disc else 0 := by
  obtain ⟨h,k,_⟩ := endpoint_rounding p
  simp [selectedMid, h, k (p.top-1) (by linarith [p.grid]),
    k p.top (by linarith [p.grid]), k 1 le_rfl]

def backup_valid_stmt : Prop :=
  ∀ (p : Grid) (v : Row), Valid v → ideal p (backup p v)

theorem backup_valid : backup_valid_stmt := by
  intro p v hv
  obtain ⟨h,k,l,t⟩ := hv
  have b : 0 ≤ selectedMid p v ∧ selectedMid p v ≤ 1 := by
    rw [choose_mid]
    split
    · exact ⟨mul_nonneg h p.disc_lo.le, by nlinarith [p.disc_hi]⟩
    · exact ⟨le_rfl,zero_le_one⟩
  refine ⟨⟨(sub_nonneg.mpr p.prob_hi.le), mul_nonneg p.prob_lo.le b.1,
    mul_nonneg p.prob_lo.le (sub_nonneg.mpr b.2), ?_⟩,rfl⟩
  unfold backup
  dsimp
  ring

def projected_choice_stmt : Prop :=
  ∀ (p : Grid) (v : Row), ideal p v →
    signedGap p (backup p v) = drive (signedGap p v)

theorem projected_choice : projected_choice_stmt := by
  intro p v h
  have hz := scale_pos p
  have test : 0 ≤ signedGap p v ↔ 1 ≤ mean p v := by
    unfold signedGap
    rw [le_div_iff₀ hz, zero_mul, sub_nonneg]
  unfold drive
  rw [if_congr test rfl rfl]
  unfold signedGap backup mean
  dsimp
  rw [choose_mid, h.2]
  unfold mean
  rw [div_eq_iff hz.ne']
  unfold scale
  split
  · linarith [p.balance]
  · ring

lemma no_three {a b c : ℝ} (e : a = drive b) (f : b = drive c) (g : c = drive a) : False := by
  unfold drive at e f g
  split at e <;> split at f <;> split at g <;> linarith

def no_fixed_point_stmt : Prop :=
  ∀ (p : Grid) (a b c : Row), Valid a → Valid b → Valid c →
    ¬ (a = backup p b ∧ b = backup p c ∧ c = backup p a)

theorem no_fixed_point : no_fixed_point_stmt := by
  intro p a b c ha hb hc h
  have ua : ideal p a := h.1.symm ▸ backup_valid p b hb
  have ub : ideal p b := h.2.1.symm ▸ backup_valid p c hc
  have uc : ideal p c := h.2.2.symm ▸ backup_valid p a ha
  exact no_three ((congrArg (signedGap p) h.1).trans (projected_choice p b ub))
    ((congrArg (signedGap p) h.2.1).trans (projected_choice p c uc))
    ((congrArg (signedGap p) h.2.2).trans (projected_choice p a ua))

lemma mix_pos {r a b : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (1-r)*a+r*b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hu) ha) (mul_nonneg hr hb)

def row_step_stmt : Prop :=
  ∀ (p : Grid) (a b : Row) (r : ℝ), ideal p a → ideal p b → 0 ≤ r → r ≤ 1 →
    ideal p (mixture r a (backup p b)) ∧
    signedGap p (mixture r a (backup p b)) = move r (signedGap p a) (signedGap p b)

theorem row_step : row_step_stmt := by
  intro p a b r ha hb hr hu
  have hm : ∀ u v : Row, ideal p u → ideal p v → ideal p (mixture r u v) := by
    intro u v h k
    obtain ⟨⟨i,j,l,u₁⟩,u₀⟩ := h
    obtain ⟨⟨a',b',c',v₁⟩,v₀⟩ := k
    refine ⟨⟨mix_pos hr hu i a',mix_pos hr hu j b',mix_pos hr hu l c',?_⟩,?_⟩
    · unfold mixture
      dsimp
      linear_combination (1-r)*u₁ + r*v₁
    · unfold mixture
      dsimp
      rw [u₀,v₀]
      ring
  refine ⟨hm _ _ ha (backup_valid _ _ hb.1),?_⟩
  unfold move
  rw [← projected_choice p b hb]
  unfold signedGap mean mixture
  dsimp
  ring

structure Table where
  x : Row
  y : Row
  z : Row

def Legal (p : Grid) (u : Table) := ideal p u.x ∧ ideal p u.y ∧ ideal p u.z

def upper (p : Grid) : Row := ⟨1-p.prob,0,p.prob⟩

def initial (p : Grid) : Table := ⟨upper p, backup p (upper p), upper p⟩

def train (p : Grid) (w : SeqR) : ℕ → Table
  | 0 => initial p
  | n+1 =>
    let v := train p w n
    ⟨mixture (w n) v.x (backup p v.y),
     mixture (w n) v.y (backup p v.z),
     mixture (w n) v.z (backup p v.x)⟩

def legal_trajectory_stmt : Prop :=
  ∀ (p : Grid) (w : SeqR), Admissible w → ∀ n, Legal p (train p w n)

theorem legal_trajectory : legal_trajectory_stmt := by
  intro p w hw n
  induction n with
  | zero =>
    have h : ideal p (upper p) :=
      ⟨⟨sub_nonneg.mpr p.prob_hi.le,le_rfl,p.prob_lo.le,by simp [upper]⟩,rfl⟩
    exact ⟨h,backup_valid p _ h.1,h⟩
  | succ n ih =>
    obtain ⟨hr,hu⟩ := hw.1 n
    obtain ⟨u,v,q⟩ := ih
    exact ⟨(row_step _ _ _ _ u v hr.le hu).1, (row_step _ _ _ _ v q hr.le hu).1,
      (row_step _ _ _ _ q u hr.le hu).1⟩

def gapPath (p : Grid) (w : SeqR) (r : Table → Row) : SeqR :=
  fun n => signedGap p (r (train p w n))

def grid_recurrence_stmt : Prop :=
  ∀ (p : Grid) (w : SeqR), Admissible w →
    Cycles w (gapPath p w Table.x) (gapPath p w Table.y) (gapPath p w Table.z) ∧
    Mixed (gapPath p w Table.x 0) (gapPath p w Table.y 0) (gapPath p w Table.z 0)

theorem grid_recurrence : grid_recurrence_stmt := by
  intro p w hw
  constructor
  · intro n
    obtain ⟨hr,hu⟩ := hw.1 n
    obtain ⟨u,v,q⟩ := legal_trajectory p w hw n
    exact ⟨(row_step _ _ _ _ u v hr.le hu).2, (row_step _ _ _ _ v q hr.le hu).2,
      (row_step _ _ _ _ q u hr.le hu).2⟩
  · have he : signedGap p (upper p) = 1 := by
      unfold signedGap
      rw [div_eq_iff (scale_pos p).ne']
      unfold upper mean scale
      dsimp
      ring
    have hh : ideal p (upper p) := (legal_trajectory p w hw 0).1
    change Mixed (signedGap p (upper p)) (signedGap p (backup p (upper p))) _
    rw [projected_choice _ _ hh, he]
    exact Or.inl ⟨zero_le_one, by norm_num [drive]⟩

def MeansConverge (p : Grid) (w : SeqR) : Prop :=
  JointLimit (fun n => mean p (train p w n).x)
    (fun n => mean p (train p w n).y) (fun n => mean p (train p w n).z)

def clipped_control_stmt : Prop :=
  ∀ (p : Grid) (w : SeqR), Admissible w →
    1 < actualValue p ∧ (∀ n, Legal p (train p w n)) ∧ ¬ MeansConverge p w

theorem clipped_control : clipped_control_stmt := by
  intro p w hw
  refine ⟨(true_optimum p).1,legal_trajectory p w hw,?_⟩
  obtain ⟨ht,hm⟩ := grid_recurrence p w hw
  intro h
  obtain ⟨a,b,c,ha,hb,hc⟩ := h
  apply relay_diverges _ _ _ _ hw ht hm
  exact ⟨(a-1)/scale p,(b-1)/scale p,(c-1)/scale p,
    (ha.sub_const 1).div_const _,(hb.sub_const 1).div_const _,(hc.sub_const 1).div_const _⟩

/-- A concrete instance uses M=50, hence exactly 51 grid locations. -/
def fifty_one_stmt : Prop :=
  ∀ g : ℝ, 0 < g → g < 1 →
  ∃ p : Grid, p.top = 50 ∧ p.disc = g ∧ 1 < actualValue p ∧
    (∀ n, Legal p (train p harmonic n)) ∧
    Summable (fun n => harmonic n ^ 2) ∧ ¬ MeansConverge p harmonic

theorem fifty_one : fifty_one_stmt := by
  intro g hg hl
  obtain ⟨p,hp,he⟩ := available_grid 50 g (by norm_num) hg hl
  obtain ⟨h,k,l⟩ := clipped_control p harmonic harmonic_steps.1
  exact ⟨p,hp,he,h,k,harmonic_steps.2,l⟩

/-! ## Midpoint quantiles, for every resolution of at least two -/

/-- mk n g hn hg hk uses the N=n quantile model at discount g. -/
structure Resolution where
  n : ℕ
  g : ℝ
  hn : 2 ≤ n
  hg : 0 < g
  hk : g < 1

def continuation (p : Resolution) : ℝ := 1 / (2*(p.n:ℝ)-1)
def payment (p : Resolution) : ℝ := p.n-p.g/2
def level (p : Resolution) (j : ℕ) := (2*(j:ℝ)+1)/(2*p.n)
def lastLevel (p : Resolution) : ℝ := 1-1/(2*p.n)

lemma resolution_large (p : Resolution) : 2 ≤ (p.n:ℝ) := by
  exact_mod_cast p.hn

lemma pay_pos (p : Resolution) : 0 < payment p := by
  unfold payment
  linarith [p.hk,resolution_large p]

lemma edges (p : Resolution) :
    0 < continuation p ∧ continuation p < 1 ∧ (0:ℝ) < p.n := by
  have h := resolution_large p
  unfold continuation
  refine ⟨one_div_pos.mpr (by linarith),?_, by linarith⟩
  exact (div_lt_one (by linarith)).mpr (by linarith)

def quantile_optimum_stmt : Prop :=
  ∀ p : Resolution, continuation p * (payment p + p.g) < 1

theorem quantile_optimum : quantile_optimum_stmt := by
  intro p
  have h := resolution_large p
  unfold continuation payment
  rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
  linarith [p.hk]

def level_bounds_stmt : Prop :=
  ∀ (p : Resolution) (j : ℕ), j < p.n → 0 < level p j ∧
    ((j+1 = p.n ∧ level p j = lastLevel p) ∨
     (j+1 < p.n ∧ level p j < 1-continuation p))

theorem level_bounds : level_bounds_stmt := by
  intro p j hj
  have h := resolution_large p
  have hp := (edges p).2.2
  constructor
  · unfold level
    positivity
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with e|e
  · left
    refine ⟨e,?_⟩
    have t : (j:ℝ)+1 = p.n := by exact_mod_cast e
    unfold level lastLevel
    field_simp
    linarith
  · right
    refine ⟨e,?_⟩
    have t : (j:ℝ)+2 ≤ p.n := by exact_mod_cast (show j + 2 ≤ p.n by omega)
    have hv : 0 < 2*(p.n:ℝ)-1 := by linarith
    unfold level continuation
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right t hv.le]

def top_crossing_stmt : Prop :=
  ∀ p : Resolution, 1-continuation p < lastLevel p ∧ lastLevel p < 1 ∧
    lastLevel p < 1-continuation p+continuation p*(1-1/(p.n:ℝ))

theorem top_crossing : top_crossing_stmt := by
  intro p
  have h := resolution_large p
  have hp := (edges p).2.2
  have hv : 0 < 2*(p.n:ℝ)-1 := by linarith
  unfold continuation lastLevel
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> nlinarith

/-- Binary trees represent genuine finite mixtures of top locations.
The other N-1 locations stay at zero. -/
inductive Tail where
  | atom : ℝ → Tail
  | mix : ℝ → Tail → Tail → Tail

def Tail.ok : Tail → Prop
  | .atom t => 0 < t
  | .mix r u v => 0 ≤ r ∧ r ≤ 1 ∧ u.ok ∧ v.ok

def Tail.avg : Tail → ℝ
  | .atom t => t
  | .mix r u v => (1-r)*u.avg+r*v.avg

def cdfPoint (q x : ℝ) := if q ≤ x then (1:ℝ) else 0

def Tail.cdf : Tail → ℝ → ℝ
  | .atom t, x => cdfPoint t x
  | .mix r u v, x => (1-r)*u.cdf x + r*v.cdf x

lemma tail_facts (v : Tail) (h : v.ok) :
    0 < v.avg ∧ (∀ x ≤ (0:ℝ), v.cdf x = 0) := by
  induction v with
  | atom t =>
    change 0 < t at h
    refine ⟨h,?_⟩
    intro x hx
    exact if_neg (show ¬t ≤ x by linarith)
  | mix r u v hu hv =>
    obtain ⟨hl,hh,ha,hb⟩ := h
    obtain ⟨a,b⟩ := hu ha
    obtain ⟨c,d⟩ := hv hb
    refine ⟨?_,?_⟩
    · rw [Tail.avg]
      rcases hl.eq_or_lt with e|e
      · rw [← e]
        simpa using a
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hh) a.le) (mul_pos e c)
    · intro x hx
      rw [Tail.cdf,b x hx,d x hx]
      ring

def evalQ (p : Resolution) (v : Tail) := v.avg / p.n
def rowCDF (p : Resolution) (v : Tail) (x : ℝ) :=
  (1-1/(p.n:ℝ))*cdfPoint 0 x + v.cdf x/p.n

/-- Unprojected A target. A tie selects the successor A row. -/
def rawCDF (p : Resolution) (v : Tail) (x : ℝ) :=
  (1-continuation p)*cdfPoint 0 x + continuation p *
    (if 1 ≤ evalQ p v then rowCDF p v ((x-payment p)/p.g)
     else cdfPoint 1 ((x-payment p)/p.g))

def upperTarget (p : Resolution) (v : Tail) :=
  if 1 ≤ evalQ p v then payment p else payment p + p.g

def LowerQuantile (F : ℝ → ℝ) (t q : ℝ) :=
  t ≤ F q ∧ ∀ x < q, F x < t

lemma zero_cdf (p : Resolution) (v : Tail) (h : v.ok) (x : ℝ) (hx : x < 0) :
    rowCDF p v x = 0 := by
  simp [rowCDF, cdfPoint, hx.not_ge, (tail_facts v h).2 x hx.le]

lemma upperTarget_pos (p : Resolution) (v : Tail) : 0 < upperTarget p v := by
  unfold upperTarget
  split <;> linarith [pay_pos p,p.hg]

def pre_jump_stmt : Prop :=
  ∀ (p : Resolution) (v : Tail), v.ok → ∀ x < upperTarget p v,
    rawCDF p v x = (1-continuation p)*cdfPoint 0 x

theorem pre_jump : pre_jump_stmt := by
  intro p v h x hx
  unfold rawCDF
  unfold upperTarget at hx
  split
  next h' =>
    rw [if_pos h'] at hx
    have t := div_neg_of_neg_of_pos (sub_neg.mpr hx) p.hg
    rw [zero_cdf _ _ h _ t, mul_zero, add_zero]
  next h' =>
    rw [if_neg h'] at hx
    have t : (x-payment p)/p.g < 1 := (div_lt_one p.hg).mpr (by linarith)
    simp [cdfPoint,t.not_ge]

def hits_level_stmt : Prop :=
  ∀ (p : Resolution) (v : Tail), v.ok → lastLevel p < rawCDF p v (upperTarget p v)

theorem hits_level : hits_level_stmt := by
  intro p v h
  have a : cdfPoint 0 (upperTarget p v) = 1 := if_pos (upperTarget_pos p v).le
  unfold rawCDF
  rw [a,mul_one]
  by_cases he : 1 ≤ evalQ p v
  · rw [if_pos he, upperTarget, if_pos he, sub_self, zero_div]
    have t : rowCDF p v 0 = 1-1/(p.n:ℝ) := by
      simp [rowCDF,cdfPoint,(tail_facts v h).2 0 le_rfl]
    rw [t]
    exact (top_crossing p).2.2
  · rw [if_neg he, upperTarget, if_neg he, add_sub_cancel_left,
      div_self p.hg.ne']
    simpa [cdfPoint] using (top_crossing p).2.1

def projected_atom (p : Resolution) (v : Tail) (j : ℕ) : ℝ :=
  if j+1 = p.n then upperTarget p v else 0

def all_quantiles_stmt : Prop :=
  ∀ (p : Resolution) (v : Tail), v.ok → ∀ j < p.n,
    LowerQuantile (rawCDF p v) (level p j) (projected_atom p v j)

theorem all_quantiles : all_quantiles_stmt := by
  intro p v h j hj
  obtain ⟨ht,he⟩ := level_bounds p j hj
  unfold projected_atom
  rcases he with ⟨k,e⟩|⟨k,e⟩
  · rw [if_pos k,e]
    refine ⟨(hits_level p v h).le,?_⟩
    intro x hx
    rw [pre_jump _ _ h x hx]
    unfold cdfPoint
    split
    · simpa using (top_crossing p).1
    · simpa [← e] using ht
  · rw [if_neg k.ne]
    constructor
    · rw [pre_jump p v h 0 (upperTarget_pos p v)]
      simpa [cdfPoint] using e.le
    · intro x hx
      rw [pre_jump p v h x (hx.trans (upperTarget_pos p v))]
      simpa [cdfPoint,hx.not_ge] using ht

def QGap (p : Resolution) (v : Tail) := (evalQ p v-1)/(p.g/(2*p.n))

def q_drive_stmt : Prop :=
  ∀ (p : Resolution) (v : Tail),
    QGap p (.atom (upperTarget p v)) = drive (QGap p v)

theorem q_drive : q_drive_stmt := by
  intro p v
  have hg := p.hg
  have hn := (edges p).2.2
  have pos : 0 < p.g/(2*p.n) := by positivity
  have test : 0 ≤ QGap p v ↔ 1 ≤ evalQ p v := by
    unfold QGap
    rw [le_div_iff₀ pos, zero_mul, sub_nonneg]
  unfold drive
  rw [if_congr test rfl rfl]
  unfold QGap evalQ
  rw [Tail.avg, upperTarget]
  unfold evalQ payment
  split <;> field_simp <;> ring

/-- A location step keeps a single top atom. A law step retains all mass. -/
inductive Rule where
  | location
  | law

def adjust (k : Rule) (r : ℝ) (v : Tail) (h : ℝ) : Tail :=
  match k with
  | .location => .atom ((1-r)*v.avg+r*h)
  | .law => .mix r v (.atom h)

lemma adjust_mean (k : Rule) (r : ℝ) (v : Tail) (h : ℝ) :
    (adjust k r v h).avg = (1-r)*v.avg+r*h := by
  cases k <;> rfl

def q_step_stmt : Prop :=
  ∀ (p : Resolution) (k : Rule) (r : ℝ) (u v : Tail), 0 < r → r ≤ 1 → u.ok →
    (adjust k r u (upperTarget p v)).ok ∧
    QGap p (adjust k r u (upperTarget p v)) = move r (QGap p u) (QGap p v)

theorem q_step : q_step_stmt := by
  intro p k r u v hr hn h
  constructor
  · cases k with
    | law => exact ⟨hr.le,hn,h,upperTarget_pos _ _⟩
    | location =>
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hn) (tail_facts u h).1.le)
        (mul_pos hr (upperTarget_pos p v))
  · unfold move
    rw [← q_drive p v]
    unfold QGap evalQ
    rw [adjust_mean, Tail.avg]
    ring

structure Trio where
  a : Tail
  b : Tail
  c : Tail

def quantRun (p : Resolution) (k : Rule) (w : SeqR) : ℕ → Trio
  | 0 => ⟨.atom (payment p+p.g),.atom (payment p),.atom (payment p+p.g)⟩
  | n+1 =>
    let z := quantRun p k w n
    ⟨adjust k (w n) z.a (upperTarget p z.b),
     adjust k (w n) z.b (upperTarget p z.c),
     adjust k (w n) z.c (upperTarget p z.a)⟩

def Proper (t : Trio) : Prop := t.a.ok ∧ t.b.ok ∧ t.c.ok

def proper_qrun_stmt : Prop :=
  ∀ (p : Resolution) (k : Rule) (w : SeqR), Admissible w →
    ∀ n, Proper (quantRun p k w n)

theorem proper_qrun : proper_qrun_stmt := by
  intro p k w hw n
  induction n with
  | zero =>
    have h := add_pos (pay_pos p) p.hg
    exact ⟨h,pay_pos p,h⟩
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    obtain ⟨hr,hu⟩ := hw.1 n
    exact ⟨(q_step p k _ _ (quantRun p k w n).b hr hu ha).1,
      (q_step p k _ _ (quantRun p k w n).c hr hu hb).1,
      (q_step p k _ _ (quantRun p k w n).a hr hu hc).1⟩

def qPath (p : Resolution) (k : Rule) (w : SeqR) (f : Trio → Tail) : SeqR :=
  fun n => QGap p (f (quantRun p k w n))

def q_recurrence_stmt : Prop :=
  ∀ (p : Resolution) (k : Rule) (w : SeqR), Admissible w →
    Cycles w (qPath p k w Trio.a) (qPath p k w Trio.b) (qPath p k w Trio.c) ∧
    Mixed (qPath p k w Trio.a 0) (qPath p k w Trio.b 0) (qPath p k w Trio.c 0)

theorem q_recurrence : q_recurrence_stmt := by
  intro p k w hw
  constructor
  · intro n
    obtain ⟨ha,hb,hc⟩ := proper_qrun p k w hw n
    obtain ⟨hr,hu⟩ := hw.1 n
    exact ⟨(q_step p k _ _ (quantRun p k w n).b hr hu ha).2,
      (q_step p k _ _ (quantRun p k w n).c hr hu hb).2,
      (q_step p k _ _ (quantRun p k w n).a hr hu hc).2⟩
  · have hn := (edges p).2.2
    have hg := p.hg
    left
    change 0 ≤ QGap p (.atom (payment p+p.g)) ∧ QGap p (.atom (payment p)) < 0
    unfold QGap evalQ payment
    simp only [Tail.avg]
    constructor <;> field_simp <;> linarith

def quantile_control_stmt : Prop :=
  ∀ (p : Resolution) (k : Rule) (w : SeqR), Admissible w →
    continuation p * (payment p + p.g) < 1 ∧ (∀ n, Proper (quantRun p k w n)) ∧
    ¬ JointLimit (fun n => evalQ p (quantRun p k w n).a)
       (fun n => evalQ p (quantRun p k w n).b) (fun n => evalQ p (quantRun p k w n).c)

theorem quantile_control : quantile_control_stmt := by
  intro p k w hw
  refine ⟨quantile_optimum p,proper_qrun p k w hw,?_⟩
  obtain ⟨ht,hm⟩ := q_recurrence p k w hw
  intro h
  obtain ⟨a,b,c,ha,hb,hc⟩ := h
  apply relay_diverges _ _ _ _ hw ht hm
  let d := p.g/(2*p.n)
  exact ⟨(a-1)/d,(b-1)/d,(c-1)/d,(ha.sub_const 1).div_const d,
    (hb.sub_const 1).div_const d,(hc.sub_const 1).div_const d⟩

/-! ## A pathwise point theorem for interval roots -/

/-- z is the cumulative perturbation, not a bound on individual errors. -/
def Above (x z : SeqR) (l : ℝ) : Prop :=
  ∀ c : ℝ, l < c → ∀ᶠ n in atTop, c < x n → x (n+1)-x n ≤ z (n+1)-z n

def no_upcrossing_stmt : Prop :=
  ∀ (x z : SeqR) (a b l r : ℝ), a < b →
  (∀ c : ℝ, a < c → ∃ᶠ n in atTop, x n < c) →
  (∀ c : ℝ, c < b → ∃ᶠ n in atTop, c < x n) →
  Tendsto (fun n => x (n+1)-x n) atTop (𝓝 0) → Tendsto z atTop (𝓝 r) →
  Above x z l → b ≤ l

theorem no_upcrossing : no_upcrossing_stmt := by
  intro x z a b l r hab ha hb hd hz h
  by_contra! he
  obtain ⟨c,hc,hb'⟩ := exists_between (max_lt hab he)
  obtain ⟨hac,hlc⟩ := max_lt_iff.mp hc
  let d := (b-c)/5
  have hp : 0 < d := by unfold d; linarith
  have tails : ∀ᶠ n in atTop,
      (c < x n → x (n+1)-x n ≤ z (n+1)-z n) ∧ x (n+1)-x n < d ∧
      r-d < z n ∧ z n < r+d := by
    exact (h c hlc).and ((hd.eventually_lt_const hp).and
      ((hz.eventually_const_lt (sub_lt_self r hp)).and
      (hz.eventually_lt_const (lt_add_of_pos_right r hp))))
  obtain ⟨N,hN⟩ := eventually_atTop.mp tails
  obtain ⟨m,hm,hm'⟩ := ((ha c hac).and_eventually (eventually_ge_atTop N)).exists
  have guard : ∀ k ≥ m, x k-z k ≤ c+2*d-r := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => linarith [(hN m hm').2.2.1]
    | succ k hk ih =>
      have hk' := hm'.trans hk
      rcases lt_or_ge c (x k) with hc'|hc'
      · linarith [(hN k hk').1 hc']
      · linarith [(hN k hk').2.1,(hN (k+1) (Nat.le.step hk')).2.2.1]
  have hj : c+3*d < b := by unfold d; linarith
  obtain ⟨j,hx,hy⟩ := ((hb _ hj).and_eventually (eventually_ge_atTop m)).exists
  linarith [guard j hy,(hN j (hm'.trans hy)).2.2.2]

def no_downcrossing_stmt : Prop :=
  ∀ (x z : SeqR) (a b u r : ℝ), a < b →
  (∀ c : ℝ, a < c → ∃ᶠ n in atTop, x n < c) →
  (∀ c : ℝ, c < b → ∃ᶠ n in atTop, c < x n) →
  Tendsto (fun n => x (n+1)-x n) atTop (𝓝 0) → Tendsto z atTop (𝓝 r) →
  (∀ c : ℝ, c < u → ∀ᶠ n in atTop, x n < c → z (n+1)-z n ≤ x (n+1)-x n) → u ≤ a

theorem no_downcrossing : no_downcrossing_stmt := by
  intro x z a b u r hab ha hb hd hz h
  have s : Tendsto (fun n => -x (n+1) - -x n) atTop (𝓝 0) := by
    simpa only [neg_sub_neg,neg_sub,neg_zero] using hd.neg
  have hi : -a ≤ -u := by
    refine no_upcrossing (fun n => -x n) (fun n => -z n) (-b) (-a) _ _
      (neg_lt_neg hab) ?_ ?_ s hz.neg ?_
    · intro c he
      exact (hb (-c) (by linarith)).mono fun i h' => by linarith
    · intro c he
      exact (ha (-c) (by linarith)).mono fun i h' => by linarith
    · intro c hc
      filter_upwards [h (-c) (by linarith)] with n he
      intro hx
      linarith [he (by linarith)]
  linarith

abbrev V (d : ℕ) := Fin d → ℝ

/-- A one-sided comparison valid for both endpoints of monotone
location-equivariant functionals of discounted targets. -/
def Endpoint {d : ℕ} (g : ℝ) (f : V d → V d) :=
  ∀ (x y : V d) (r : ℝ), 0 ≤ r → (∀ i, x i ≤ y i + r) →
    ∀ i, f x i ≤ f y i + g*r

def Boxed (x : SeqR) :=
  IsBoundedUnder (· ≤ ·) atTop x ∧ IsBoundedUnder (· ≥ ·) atTop x

def path {d : ℕ} (x : ℕ → V d) (i : Fin d) : SeqR := fun n => x n i
def floorPath {d : ℕ} (x : ℕ → V d) : V d := fun i => liminf (path x i) atTop
def ceilPath {d : ℕ} (x : ℕ → V d) : V d := fun i => limsup (path x i) atTop

lemma close_upper {d : ℕ} {x : ℕ → V d} (bound : ∀ i, Boxed (path x i))
    {r : ℝ} (h : 0 < r) :
    ∀ᶠ n in atTop, ∀ i, x n i ≤ ceilPath x i + r := by
  apply eventually_all.mpr
  intro i
  exact (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ h) (bound i).1).mono
    fun n hn => hn.le

lemma close_lower {d : ℕ} {x : ℕ → V d} (bound : ∀ i, Boxed (path x i))
    {r : ℝ} (h : 0 < r) :
    ∀ᶠ n in atTop, ∀ i, floorPath x i ≤ x n i + r := by
  apply eventually_all.mpr
  intro i
  have t : ∀ᶠ n in atTop, floorPath x i-r < path x i n :=
    eventually_lt_of_lt_liminf (sub_lt_self _ h) (bound i).2
  exact t.mono fun n hn => by
    change floorPath x i ≤ path x i n + r
    linarith

/-- The path hypotheses concern observed increments, the root endpoints
and a cumulative noise path. They include no convergence conclusion for x. -/
structure Scores {d : ℕ} (g : ℝ) (l u : V d → V d) (x z : ℕ → V d) : Prop where
  disc : g < 1
  lower : Endpoint g l
  upper : Endpoint g u
  ordered : ∀ v i, l v i ≤ u v i
  bounded : ∀ i, Boxed (path x i)
  small : ∀ i, Tendsto (fun n => x (n+1) i - x n i) atTop (𝓝 0)
  noise : ∀ i, ∃ r, Tendsto (path z i) atTop (𝓝 r)
  down : ∀ n i, l (x n) i < x n i → x (n+1) i-x n i ≤ z (n+1) i-z n i
  up : ∀ n i, x n i < u (x n) i → z (n+1) i-z n i ≤ x (n+1) i-x n i

def inner_bounds_stmt : Prop :=
  ∀ {d : ℕ} (g : ℝ) (l u : V d → V d) (x z : ℕ → V d),
  Scores g l u x z → ∀ i, floorPath x i < ceilPath x i →
    ceilPath x i ≤ l (ceilPath x) i ∧ u (floorPath x) i ≤ floorPath x i

theorem inner_bounds : inner_bounds_stmt := by
  intro d g l u x z h i hi
  have ha : ∀ c, floorPath x i < c → ∃ᶠ n in atTop, path x i n < c :=
    fun _ t => frequently_lt_of_liminf_lt (h.bounded i).1.isCoboundedUnder_ge t
  have hb : ∀ c, c < ceilPath x i → ∃ᶠ n in atTop, c < path x i n :=
    fun _ t => frequently_lt_of_lt_limsup (h.bounded i).2.isCoboundedUnder_le t
  obtain ⟨r,hr⟩ := h.noise i
  constructor
  · apply no_upcrossing _ _ _ _ _ r hi ha hb (h.small i) hr
    intro c hc
    have hh := sub_pos.mpr hc
    filter_upwards [close_upper h.bounded hh] with n hn
    intro hx
    apply h.down
    change c < x n i at hx
    linarith [h.lower _ _ _ hh.le hn i,mul_lt_mul_of_pos_right h.disc hh]
  · apply no_downcrossing _ _ _ _ _ r hi ha hb (h.small i) hr
    intro c hc
    have hh := sub_pos.mpr hc
    filter_upwards [close_lower h.bounded hh] with n hn
    intro hx
    apply h.up
    change x n i < c at hx
    linarith [h.upper _ _ _ hh.le hn i,mul_lt_mul_of_pos_right h.disc hh]

def point_convergence_stmt : Prop :=
  ∀ {d : ℕ} (g : ℝ) (l u : V d → V d) (x z : ℕ → V d),
  Scores g l u x z → ∃ v : V d, ∀ i, Tendsto (path x i) atTop (𝓝 (v i))

theorem point_convergence : point_convergence_stmt := by
  intro d g l u x z h
  refine ⟨floorPath x,?_⟩
  intro i
  refine tendsto_of_liminf_eq_limsup rfl ?_ (h.bounded i).1 (h.bounded i).2
  change ceilPath x i = floorPath x i
  have ordered : ∀ j, floorPath x j ≤ ceilPath x j :=
    fun j => liminf_le_limsup (h.bounded j).1 (h.bounded j).2
  by_contra he
  let D : Fin d → ℝ := fun j => ceilPath x j - floorPath x j
  obtain ⟨j,_,hj⟩ := exists_max_image univ D ⟨i,mem_univ _⟩
  have hi : 0 < D i := sub_pos.mpr (lt_of_le_of_ne (ordered i) (Ne.symm he))
  have hp : 0 < D j := hi.trans_le (hj _ (mem_univ i))
  have t : ∀ k, ceilPath x k ≤ floorPath x k + D j := by
    intro k
    have b : D k ≤ D j := hj k (mem_univ _)
    unfold D at *
    linarith
  have hb := h.lower _ _ _ hp.le t j
  obtain ⟨b,a⟩ := inner_bounds _ _ _ _ _ h j (sub_pos.mp hp)
  have hh := mul_lt_mul_of_pos_right h.disc hp
  have hu := h.ordered (floorPath x) j
  unfold D at *
  linarith

/-! ## Why a common clock suffices for averaging projected laws -/

def Blends (w x y : SeqR) : Prop :=
  ∀ n, x (n+1) = (1-w n)*x n + w n * y n

def threshold_lock_stmt : Prop :=
  ∀ (w x y : SeqR) (a : ℝ) (m : ℕ), Clock w → Blends w x y →
    a ≤ x m → (∀ i ≥ m, a ≤ y i) → ∀ n ≥ m, a ≤ x n

theorem threshold_lock : threshold_lock_stmt := by
  intro w x y a m hw hb hx hy n hn
  induction n,hn using Nat.le_induction with
  | base => exact hx
  | succ i hi ih =>
    rw [hb i]
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hw.1 i).2),
      mul_le_mul_of_nonneg_left (hy i hi) (hw.1 i).1]

def paired_threshold_stmt : Prop :=
  ∀ (w x y u v : SeqR) (a : ℝ) (N : ℕ), Clock w →
    Blends w x u → Blends w y v →
    (∀ n, x n ≤ y n) → (∀ n ≥ N, ∀ m ≥ N, u n ≤ v m) →
    (∃ᶠ n in atTop, a ≤ x n) → (∃ᶠ n in atTop, y n < a) → False

theorem paired_threshold : paired_threshold_stmt := by
  intro w x y u v a N hw hx hy hxy htail hx' hy'
  have below : ∀ m ≥ N, a ≤ v m := by
    intro m hm
    by_contra! h
    have ge : ∀ n ≥ N, a ≤ x n := by
      intro n hn
      by_contra! t
      let c := max (x n) (v m)
      have fixed : ∀ i ≥ n, x i ≤ c := by
        intro i hi
        induction i,hi using Nat.le_induction with
        | base => exact le_max_left _ _
        | succ i hi ih =>
          rw [hx i]
          have hu : u i ≤ c := (htail i (hn.trans hi) m hm).trans (le_max_right _ _)
          linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hw.1 i).2),
            mul_le_mul_of_nonneg_left hu (hw.1 i).1]
      obtain ⟨i,ha,hi⟩ := (hx'.and_eventually (eventually_ge_atTop n)).exists
      exact (max_lt t h).not_ge (ha.trans (fixed i hi))
    have hd : 0 < a-v m := sub_pos.mpr h
    refine descent_impossible w (fun n => x n / (a-v m)) (a/(a-v m)) hw ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ⟨div_le_div_of_nonneg_right (ge n hn) hd.le,?_⟩
    rw [← sub_div,le_div_iff₀ hd,hx n]
    nlinarith [mul_le_mul_of_nonneg_left
      (show a-v m ≤ x n-u n by linarith [ge n hn, htail n hn m hm]) (hw.1 n).1]
  obtain ⟨m,hm,hN⟩ := (hx'.and_eventually (eventually_ge_atTop N)).exists
  have hy₀ := threshold_lock w y v a m hw hy (hm.trans (hxy m))
    (fun i h => below i (hN.trans h))
  obtain ⟨k,hk,hl⟩ := (hy'.and_eventually (eventually_ge_atTop m)).exists
  exact hk.not_ge (hy₀ k hl)

abbrev Cdfs (d : ℕ) := ℕ → Fin d → ℝ → ℝ

/-- The fields describe the CDF before projection and that of a new
Bellman target. The last field follows by coupling successor indices. -/
structure TargetPath {d : ℕ} (g : ℝ) (w : SeqR) (q : ℕ → V d)
    (t : V d) (F G : Cdfs d) : Prop where
  lower_disc : 0 ≤ g
  disc : g < 1
  steps : Clock w
  bounded : ∀ i, Boxed (path q i)
  order : ∀ n i, Monotone (F n i)
  reads : ∀ n i, LowerQuantile (F n i) (t i) (q n i)
  blend : ∀ i s, Blends w (fun n => F n i s) (fun n => G n i s)
  coupled : ∀ n m (r : ℝ), 0 ≤ r → (∀ j, |q n j-q m j| ≤ r) →
    ∀ i a b, a + g*r ≤ b → G n i a ≤ G m i b

def common_clock_stmt : Prop :=
  ∀ {d : ℕ} (g : ℝ) (w : SeqR) (q : ℕ → V d) (t : V d) (F G : Cdfs d),
  TargetPath g w q t F G → ∃ v : V d, ∀ i, Tendsto (path q i) atTop (𝓝 (v i))

theorem common_clock : common_clock_stmt := by
  intro d g w q t F G h
  refine ⟨floorPath q,?_⟩
  intro i
  refine tendsto_of_liminf_eq_limsup rfl ?_ (h.bounded i).1 (h.bounded i).2
  change ceilPath q i = floorPath q i
  have ordered : ∀ j, floorPath q j ≤ ceilPath q j :=
    fun j => liminf_le_limsup (h.bounded j).1 (h.bounded j).2
  by_contra he
  let D : Fin d → ℝ := fun j => ceilPath q j - floorPath q j
  obtain ⟨j,_,hj⟩ := exists_max_image univ D ⟨i,mem_univ _⟩
  have hi : 0 < D i := sub_pos.mpr (lt_of_le_of_ne (ordered i) (Ne.symm he))
  have hp : 0 < D j := hi.trans_le (hj _ (mem_univ i))
  let ε := (1-g) * D j / 6
  have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr h.disc) hp) (by norm_num)
  let a := floorPath q j + ε
  let b := ceilPath q j - ε
  have gh : a + g*(D j + 2*ε) ≤ b := by
    have h₀ : 6*ε = (1-g) * D j := by unfold ε; ring
    have h₁ := mul_lt_mul_of_pos_right h.disc hε
    have h₂ : D j = ceilPath q j - floorPath q j := rfl
    unfold a b
    linarith
  have hfa : ∃ᶠ n in atTop, path q j n < a :=
    frequently_lt_of_liminf_lt (h.bounded j).1.isCoboundedUnder_ge
      (lt_add_of_pos_right _ hε)
  have hfb : ∃ᶠ n in atTop, b < path q j n :=
    frequently_lt_of_lt_limsup (h.bounded j).2.isCoboundedUnder_le
      (sub_lt_self _ hε)
  have ha : ∃ᶠ n in atTop, t j ≤ F n j a :=
    hfa.mono fun n hn => (h.reads n j).1.trans (h.order n j hn.le)
  have hb : ∃ᶠ n in atTop, F n j b < t j :=
    hfb.mono fun n hn => (h.reads n j).2 b hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((close_upper h.bounded hε).and (close_lower h.bounded hε))
  have hab : a ≤ b := by
    have ht : 0 ≤ g := h.lower_disc
    linarith [mul_nonneg ht (show 0 ≤ D j + 2*ε by positivity)]
  refine paired_threshold w _ _ _ _ (t j) N h.steps (h.blend j a) (h.blend j b)
    (fun n => h.order n j hab) ?_ ha hb
  intro n hn m hm
  apply h.coupled n m _ (show 0 ≤ D j + 2*ε by positivity) _ j a b gh
  intro k
  have h₁ := (hN n hn).1 k
  have h₂ := (hN n hn).2 k
  have h₃ := (hN m hm).1 k
  have h₄ := (hN m hm).2 k
  have hd : ceilPath q k - floorPath q k ≤ D j := hj k (mem_univ k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## A one-action counterexample with serial sweeps -/

/-- The resolution here is m+1, including the single-median case. -/
def first (m : ℕ) : ℝ := 1/(2*((m:ℝ)+1))

def residual (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def residual_step_stmt : Prop :=
  residual 0 = 1 ∧ ∀ n, residual (n+1) = (1-harmonic n)*residual n ∧
    0 < residual (n+1) ∧ residual (n+1) < residual n ∧ residual n ≤ 1

theorem residual_step : residual_step_stmt := by
  refine ⟨by norm_num [residual],?_⟩
  intro n
  have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold residual harmonic
  rw [Nat.cast_succ]
  refine ⟨?_,by positivity,one_div_lt_one_div_of_lt (by positivity) (by linarith),
    (div_le_one (by positivity)).mpr (by linarith)⟩
  have e : (n:ℝ)+1+1 = (n:ℝ)+2 := by ring
  rw [e]
  field_simp
  ring

/-- u and v are the weights of their original, swapped terminal atoms. -/
def forkCDF (m : ℕ) (g u v x : ℝ) :=
  (1-u+v)*first m*cdfPoint 0 x + (1-v+u)*first m*cdfPoint g x +
  (1-2*first m)*cdfPoint 2 x

def pick (g u v : ℝ) := if u ≤ v then (0:ℝ) else g

def first_median_stmt : Prop :=
  ∀ (m : ℕ) (g u v : ℝ), 0 < g → g < 1 →
    LowerQuantile (forkCDF m g u v) (first m) (pick g u v)

theorem first_median : first_median_stmt := by
  intro m g u v hg hk
  have hp : 0 < first m := by unfold first; positivity
  have h₀ : forkCDF m g u v 0 = (1-u+v)*first m := by
    simp [forkCDF,cdfPoint,hg.not_ge]
  have hl : ∀ x < (0:ℝ), forkCDF m g u v x = 0 := by
    intro x hx
    simp [forkCDF,cdfPoint,hx.not_ge,(hx.trans hg).not_ge,
      (show ¬(2:ℝ) ≤ x by linarith)]
  unfold pick
  split
  next h =>
    constructor
    · rw [h₀]
      nlinarith
    · intro x hx
      rw [hl _ hx]
      exact hp
  next h =>
    have e : v < u := lt_of_not_ge h
    constructor
    · simp only [forkCDF,cdfPoint,if_pos hg.le,if_pos (le_refl g),
        if_neg (show ¬2 ≤ g by linarith)]
      linarith
    · intro x hx
      rcases lt_or_ge x 0 with hz|hz
      · rw [hl _ hz]
        exact hp
      · simp only [forkCDF,cdfPoint,if_pos hz,if_neg hx.not_ge,
          if_neg (show ¬2 ≤ x by linarith)]
        nlinarith

def upper_fork_stmt : Prop :=
  ∀ (m j : ℕ) (g u v : ℝ), 0 < j → j ≤ m → 0 < g → g < 1 →
    0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    LowerQuantile (forkCDF m g u v) ((2*j+1)*first m) 2

theorem upper_fork : upper_fork_stmt := by
  intro m j g u v hj hm hg hk hu hu' hv hv'
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (j:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < first m := by unfold first; positivity
  constructor
  · have h : forkCDF m g u v 2 = 1 := by
      simp only [forkCDF,cdfPoint,if_pos (show (0:ℝ) ≤ 2 by norm_num),
        if_pos (show g ≤ 2 by linarith),if_pos (le_refl (2:ℝ))]
      ring
    rw [h]
    unfold first
    field_simp
    linarith
  · intro x hx
    have ha : (1-u+v)*first m*cdfPoint 0 x ≤ (1-u+v)*first m := by
      apply mul_le_of_le_one_right (mul_nonneg (by linarith) hp.le)
      unfold cdfPoint
      split <;> norm_num
    have hb : (1-v+u)*first m*cdfPoint g x ≤ (1-v+u)*first m := by
      apply mul_le_of_le_one_right (mul_nonneg (by linarith) hp.le)
      unfold cdfPoint
      split <;> norm_num
    have hc : cdfPoint 2 x = 0 := if_neg hx.not_ge
    unfold forkCDF
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_right h₁ hp.le]

/-- At each sweep the root is visited in between the other two rows.
Only the first row visited is varied between sweeps. -/
def epoch : ℕ → ℕ
  | 0 => 0
  | k+1 => 4*epoch k+3

lemma epoch_mono : StrictMono epoch := by
  apply strictMono_nat_of_lt_succ
  intro k
  change epoch k < 4*epoch k+3
  omega

def FirstVisit (n : ℕ) := ∃ k, epoch k ≤ n ∧ n < epoch (k+1) ∧ Even k

open scoped Classical in
def atRoot (g : ℝ) (n : ℕ) :=
  if FirstVisit n then pick g (residual (n+1)) (residual n)
  else pick g (residual n) (residual (n+1))

def first_order_stmt : Prop :=
  ∀ (k n : ℕ) (g : ℝ), epoch k ≤ n → n < epoch (k+1) →
    atRoot g n = if Even k then (0:ℝ) else g

theorem first_order : first_order_stmt := by
  intro k n g h hn
  have test : FirstVisit n ↔ Even k := by
    constructor
    · rintro ⟨j,hj,hj',he⟩
      rcases lt_trichotomy j k with e|e|e
      · exact False.elim (hj'.not_ge ((epoch_mono.monotone e).trans h))
      · exact e ▸ he
      · exact False.elim (hn.not_ge ((epoch_mono.monotone e).trans hj))
    · exact fun he => ⟨k,h,hn,he⟩
  have hr := (residual_step.2 n).2.2.1
  simp [atRoot,pick,test,hr.le,hr.not_ge]

/-- Actual mass at zero in the projected target. The other m atoms are at 2. -/
def forkMass (m : ℕ) (g : ℝ) (n : ℕ) :=
  if atRoot g n = 0 then 1/((m:ℝ)+1) else 0

def empirical (s : SeqR) : SeqR
  | 0 => 0
  | n+1 => (1-harmonic n)*empirical s n + harmonic n*s n

lemma harmonic_row (s : SeqR) (n : ℕ) :
    ((n:ℝ)+2)*empirical s (n+1) = ((n:ℝ)+1)*empirical s n + s n := by
  rw [empirical]
  unfold harmonic
  field_simp
  ring

lemma harmonic_block (s : SeqR) (a b : ℕ) (c : ℝ) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → s i = c) :
    ((b:ℝ)+1)*empirical s b = ((a:ℝ)+1)*empirical s a + (b-a:ℝ)*c := by
  induction b,hab using Nat.le_induction with
  | base => ring
  | succ b hb ih =>
    rw [Nat.cast_succ, show (b:ℝ)+1+1 = b+2 by ring, harmonic_row]
    rw [ih (fun i h₁ h₂ => h i h₁ (Nat.lt_succ_of_lt h₂)), h b hb (Nat.lt_succ_self b)]
    ring

def order_identity_stmt : Prop :=
  ∀ (m k : ℕ) (g : ℝ), 0 < g →
  4 * empirical (forkMass m g) (epoch (k+1)) - empirical (forkMass m g) (epoch k) =
    3 * (if Even k then 1/((m:ℝ)+1) else 0)

theorem order_identity : order_identity_stmt := by
  intro m k g hg
  let c : ℝ := if Even k then 1/((m:ℝ)+1) else 0
  have h : ∀ n, epoch k ≤ n → n < epoch (k+1) → forkMass m g n = c := by
    intro n hn hk
    unfold forkMass c
    rw [first_order k n g hn hk]
    by_cases he : Even k <;> simp [he,hg.ne']
  have he := harmonic_block _ _ _ _ (epoch_mono.monotone (Nat.le_succ k)) h
  have hc : (epoch (k+1):ℝ) = 4 * (epoch k:ℝ) + 3 := by
    rw [epoch]
    push_cast
    rfl
  rw [hc] at he
  apply mul_left_cancel₀ (show (epoch k:ℝ)+1 ≠ 0 by positivity)
  change _ = _ * (3*c)
  linear_combination he

def serial_divergence_stmt : Prop :=
  ∀ (m : ℕ) (g : ℝ), 0 < g → g < 1 →
    ¬ ∃ r : ℝ, Tendsto (empirical (forkMass m g)) atTop (𝓝 r)

theorem serial_divergence : serial_divergence_stmt := by
  intro m g hg _ hh
  obtain ⟨r,hr⟩ := hh
  have h : Tendsto (fun k : ℕ => 3 * (if Even k then 1/((m:ℝ)+1) else 0)) atTop
      (𝓝 (4*r-r)) := by
    have ht : Tendsto (fun k : ℕ => epoch (k+1)) atTop atTop :=
      epoch_mono.tendsto_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
    exact (((hr.comp ht).const_mul 4).sub (hr.comp epoch_mono.tendsto_atTop)).congr
      (fun k => order_identity m k g hg)
  have u : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2*k; omega) tendsto_id
  have v : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2*k+1; omega) tendsto_id
  have a : Tendsto (fun _ : ℕ => 3 * (1/((m:ℝ)+1))) atTop (𝓝 (4*r-r)) := by
    simpa [Function.comp_def, even_two_mul] using h.comp u
  have b : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (4*r-r)) := by
    simpa [Function.comp_def, Nat.not_even_two_mul_add_one] using h.comp v
  have ha := tendsto_nhds_unique a tendsto_const_nhds
  have hb := tendsto_nhds_unique b tendsto_const_nhds
  linarith [show 0 < 1/((m:ℝ)+1) by positivity]

/-! ## Switching times in the continuous limit -/

def phi : ℝ := (1+Real.sqrt 5)/2

def phi_value_stmt : Prop := 1 < phi ∧ phi^2 = phi+1

theorem phi_value : phi_value_stmt := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have k := Real.sqrt_nonneg (5:ℝ)
  unfold phi_value_stmt phi
  constructor <;> nlinarith

/-- Record successive durations backwards from a switch. -/
def Backward (x : SeqR) : Prop :=
  (∀ n, 0 < x n) ∧ ∀ n, x n = x (n+1) + x (n+2)

def errorMode (x : SeqR) (n : ℕ) := x n - phi*x (n+1)

def backward_error_stmt : Prop :=
  ∀ x : SeqR, Backward x → ∀ n, |errorMode x n| = phi^n * |errorMode x 0|

theorem backward_error : backward_error_stmt := by
  intro x h n
  induction n with
  | zero => simp
  | succ n ih =>
    have he : errorMode x (n+1) = -phi * errorMode x n := by
      unfold errorMode
      rw [h.2 n]
      linear_combination -x (n+1)*phi_value.2
    rw [he,abs_mul,abs_neg,abs_of_pos (show 0 < phi by linarith [phi_value.1]),ih,pow_succ']
    ring

lemma duration_le {x : SeqR} (h : Backward x) (n : ℕ) : x n ≤ x 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    linarith [h.2 n,h.1 (n+2)]

def golden_ratio_stmt : Prop :=
  ∀ x : SeqR, Backward x → ∀ n, x n = phi*x (n+1)

theorem golden_ratio : golden_ratio_stmt := by
  intro x h n
  have hp : 0 < phi := by linarith [phi_value.1]
  have hz : errorMode x 0 = 0 := by
    by_contra he
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt
      ((x 0 + phi * x 0)/|errorMode x 0|) phi_value.1
    rw [div_lt_iff₀ (abs_pos.mpr he), ← backward_error x h i] at hi
    have hu := abs_sub (x i) (phi*x (i+1))
    rw [abs_of_pos (h.1 i), abs_of_pos (mul_pos hp (h.1 _))] at hu
    unfold errorMode at hi
    linarith [duration_le h i, mul_le_mul_of_nonneg_left (duration_le h (i+1)) hp.le]
  have he := backward_error x h n
  rw [hz,abs_zero,mul_zero,abs_eq_zero] at he
  exact sub_eq_zero.mp he

def face_stmt : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a+b = phi*b →
    (∀ s : ℝ, 0 < s → s < b →
      drive (a+s) = -1 ∧ drive (-b+s) = 1 ∧ drive (-s) = 1 ∧
      mass (-s) (a+s) (-b+s) = a+b+s) ∧
    a/(a+b) = 1/phi^2 ∧ b/(a+b) = 1/phi ∧
    (a+b)+b = phi*(a+b)

theorem face : face_stmt := by
  intro a b ha hb h
  have hp : 0 < phi := by linarith [phi_value.1]
  have he := congrArg (fun t : ℝ => t*b) phi_value.2
  dsimp at he
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs ht
    have hu : 0 < a+s := by linarith
    have hv : -b+s < 0 := by linarith
    have hw : -s < 0 := neg_neg_of_pos hs
    simp only [drive,if_pos hu.le,if_neg hv.not_ge,if_neg hw.not_ge,mass,
      abs_of_neg hw,abs_of_pos hu,abs_of_neg hv]
    exact ⟨trivial,trivial,trivial,by ring⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination phi*h + a*phi_value.2 + he
  · rw [div_eq_div_iff (by positivity) hp.ne']
    linarith
  · linear_combination (1-phi)*h - he

/-! ## Filtered action kernels and a scalar convergence criterion -/

def tracks_upper_stmt : Prop :=
  ∀ (w x y : SeqR) (a b : ℝ), Clock w → Blends w x y →
    a < b → (∀ᶠ n in atTop, y n ≤ a) → ∀ᶠ n in atTop, x n ≤ b

theorem tracks_upper : tracks_upper_stmt := by
  intro w x y a b hw hx ha hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp hy
  have hex : ∃ n ≥ N, x n ≤ b := by
    by_contra! h
    have hpos := sub_pos.mpr ha
    refine descent_impossible w (fun n => x n / (b-a)) (b/(b-a)) hw ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ⟨div_le_div_of_nonneg_right (h n hn).le hpos.le,?_⟩
    rw [← sub_div, le_div_iff₀ hpos, hx n]
    have e : b-a ≤ x n-y n := by linarith [h n hn,hN n hn]
    linarith [mul_le_mul_of_nonneg_left e (hw.1 n).1]
  obtain ⟨m,hm,hb⟩ := hex
  apply eventually_atTop.mpr
  refine ⟨m, ?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact hb
  | succ i hi ih =>
    rw [hx i]
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hw.1 i).2),
      mul_le_mul_of_nonneg_left ((hN i (hm.trans hi)).trans ha.le) (hw.1 i).1]

/-- x is the distance to a candidate limit, y the distance from
that candidate to its filtered backup, and e the norm error.
For every time we may choose a different incoming row i. -/
structure Comparison {d : ℕ} (g : ℝ) (w r : Fin d → SeqR) (x y e : SeqR) : Prop where
  lo : 0 ≤ g
  hi : g < 1
  step : ∀ i, Clock (w i)
  weights : ∀ i, Blends (w i) (r i) x
  bounded : Boxed x
  distance : ∀ n, 0 ≤ x n ∧ 0 ≤ y n
  noise : Tendsto e atTop (𝓝 0)
  gap : ∀ n, ∃ i, |x n-y n| ≤ g * r i n + e n

lemma bounded_filter {d : ℕ} {g : ℝ} {w r : Fin d → SeqR} {x y e : SeqR}
    (h : Comparison g w r x y e) {a b : ℝ} (ha : a < b)
    (hi : ∀ᶠ n in atTop, x n ≤ a) :
    ∀ᶠ n in atTop, ∀ i, r i n ≤ b :=
  eventually_all.mpr fun i => tracks_upper _ _ _ _ _ (h.step i) (h.weights i) ha hi

def filtered_test_stmt : Prop :=
  ∀ {d : ℕ} (g : ℝ) (w r : Fin d → SeqR) (x y e : SeqR),
  Comparison g w r x y e → (Tendsto x atTop (𝓝 0) ↔ Tendsto y atTop (𝓝 0))

theorem filtered_test : filtered_test_stmt := by
  intro d g w r x y e h
  constructor
  · intro hx
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (h.distance n).2
    intro b hb
    have hk : 0 < b/6 := by positivity
    have hl : b/6 < b/3 := by linarith
    have hu := hx.eventually_lt_const hk
    filter_upwards [hu,bounded_filter h hl (hu.mono fun _ t => t.le),
      h.noise.eventually_lt_const hk] with n hn hr he
    obtain ⟨i,hi⟩ := h.gap n
    linarith [neg_le_abs (x n-y n),mul_le_mul_of_nonneg_left (hr i) h.lo,
      mul_lt_mul_of_pos_right h.hi hb]
  · intro hy
    have hb := h.bounded
    let b := limsup x atTop
    have le : b ≤ 0 := by
      by_contra! hp
      let u := (1-g)*b/6
      have hk : 0 < u := by
        unfold u
        exact div_pos (mul_pos (sub_pos.mpr h.hi) hp) (by norm_num)
      have he : ∀ᶠ n in atTop, x n < b+u :=
        eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hk) hb.1
      have hr := bounded_filter h (show b+u < b+2*u by linarith)
        (he.mono fun _ t => t.le)
      have hf : ∃ᶠ n in atTop, b-u < x n :=
        frequently_lt_of_lt_limsup hb.2.isCoboundedUnder_le (sub_lt_self b hk)
      obtain ⟨n,hx,ht,hn,hj⟩ := (hf.and_eventually
        (hr.and ((h.noise.eventually_lt_const hk).and (hy.eventually_lt_const hk)))).exists
      obtain ⟨i,hi⟩ := h.gap n
      have ht' := mul_le_mul_of_nonneg_left (ht i) h.lo
      have hu : 6*u = (1-g)*b := by unfold u; ring
      linarith [le_abs_self (x n-y n),mul_lt_mul_of_pos_right h.hi hk]
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (h.distance n).1
    · intro a ha
      exact eventually_lt_of_limsup_lt (le.trans_lt ha) hb.1

/-! ## A pathwise lower bound for two-reward stochastic regression -/

def score (t k e : ℝ) :=
  if k = 0 then t - if e < 0 then 1 else 0
  else t * min (max e 0 / k) 1 - (1-t) * min (max (-e) 0 / k) 1

def score_bounds_stmt : Prop :=
  ∀ t k e : ℝ, 0 < t → t < 1 → 0 ≤ k →
    t-1 ≤ score t k e ∧ score t k e ≤ t ∧
    (k < e → score t k e = t) ∧ (e < -k → score t k e = t-1)

theorem score_bounds : score_bounds_stmt := by
  intro t k e ht hu hk
  rcases hk.eq_or_lt with h|h
  · rw [← h]
    unfold score
    rw [if_pos rfl]
    by_cases he : e < 0
    · rw [if_pos he]
      exact ⟨le_rfl,by linarith,fun ha => False.elim (he.not_ge ha.le),fun _ => rfl⟩
    · rw [if_neg he,sub_zero]
      exact ⟨by linarith,le_rfl,fun _ => rfl,fun ha => False.elim (he (by linarith))⟩
  · unfold score
    rw [if_neg h.ne']
    have hm : ∀ r : ℝ, 0 ≤ min (max r 0 / k) 1 ∧ min (max r 0 / k) 1 ≤ 1 :=
      fun r => ⟨le_min (div_nonneg (le_max_right _ _) h.le) zero_le_one, min_le_right _ _⟩
    have h₁ := mul_nonneg ht.le (hm e).1
    have h₂ := mul_nonneg (sub_nonneg.mpr hu.le) (hm (-e)).1
    have h₃ := mul_le_mul_of_nonneg_left (hm e).2 ht.le
    have h₄ := mul_le_mul_of_nonneg_left (hm (-e)).2 (sub_nonneg.mpr hu.le)
    refine ⟨by linarith,by linarith,?_,?_⟩
    · intro he
      rw [max_eq_left (by linarith : 0 ≤ e),max_eq_right (by linarith : -e ≤ 0),
        min_eq_right ((one_le_div h).mpr he.le),zero_div,min_eq_left zero_le_one]
      ring
    · intro he
      rw [max_eq_right (by linarith : e ≤ 0),max_eq_left (by linarith : 0 ≤ -e),
        min_eq_right ((one_le_div h).mpr (show k ≤ -e by linarith)),zero_div,
        min_eq_left zero_le_one]
      ring

def twoScore (t : ℝ) (s : Bool) := if s then t else t-1

def reward (J : ℝ) (s : Bool) := if s then J else 0

def plateau_comparison_stmt : Prop :=
  ∀ (t k J x : ℝ) (s : Bool), 0 < t → t < 1 → 0 ≤ k →
    (x < J-k → twoScore t s ≤ score t k (reward J s - x)) ∧
    (k < x → score t k (reward J s - x) ≤ twoScore t s)

theorem plateau_comparison : plateau_comparison_stmt := by
  intro t k J x s ht hu hk
  obtain ⟨a,b,c,d⟩ := score_bounds t k (reward J s-x) ht hu hk
  cases s
  · refine ⟨fun _ => a,fun he => (d ?_).le⟩
    simp [reward,he]
  · refine ⟨fun he => (c ?_).ge,fun _ => b⟩
    simp only [reward,if_true]
    linarith

def walk (w : SeqR) (s : ℕ → Bool) (t : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, w j * twoScore t (s j)

def Excursions (u : SeqR) :=
  ∀ c : ℝ, (∃ᶠ n in atTop, c < u n) ∧ (∃ᶠ n in atTop, u n < c)

def regression_diverges_stmt : Prop :=
  ∀ (t k J : ℝ) (w x : SeqR) (s : ℕ → Bool),
    0 < t → t < 1 → 0 ≤ k → 2*k < J → (∀ n, 0 ≤ w n) →
    Excursions (walk w s t) →
    (∀ n, x (n+1) = x n + w n * score t k (reward J (s n) - x n)) →
    ¬ ∃ a, Tendsto x atTop (𝓝 a)

theorem regression_diverges : regression_diverges_stmt := by
  intro t k J w x s ht hu hk hj hw hwalk h hh
  obtain ⟨a,ha⟩ := hh
  have step : ∀ n, walk w s t (n+1) = walk w s t n + w n * twoScore t (s n) :=
    fun n => sum_range_succ _ n
  rcases lt_or_ge a (J-k) with he|he
  · obtain ⟨m,hm⟩ := eventually_atTop.mp (ha.eventually_lt_const he)
    have tl : ∀ j ≥ m, x m - walk w s t m ≤ x j - walk w s t j := by
      intro j hj'
      induction j,hj' using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj' ih =>
        rw [step,h]
        linarith [mul_le_mul_of_nonneg_left
          ((plateau_comparison t k J (x j) (s j) ht hu hk).1 (hm j hj')) (hw j)]
    obtain ⟨i,hi,hi'⟩ := ((hwalk (J-k-x m+walk w s t m)).1.and_eventually
      (eventually_ge_atTop m)).exists
    linarith [tl i hi',hm i hi']
  · obtain ⟨m,hm⟩ := eventually_atTop.mp
      (ha.eventually_const_lt (show k < a by linarith))
    have tl : ∀ j ≥ m, x j - walk w s t j ≤ x m - walk w s t m := by
      intro j hj'
      induction j,hj' using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj' ih =>
        rw [step,h]
        linarith [mul_le_mul_of_nonneg_left
          ((plateau_comparison t k J (x j) (s j) ht hu hk).2 (hm j hj')) (hw j)]
    obtain ⟨i,hi,hi'⟩ := ((hwalk (k-x m+walk w s t m)).2.and_eventually
      (eventually_ge_atTop m)).exists
    linarith [tl i hi',hm i hi']

/-! ## Local Huber-score arithmetic in the three-state example -/

def frequency (p : Resolution) := 2/(3*(p.n:ℝ))
def width (p : Resolution) := 5*p.g
def fraction (p : Resolution) := (p.n:ℝ)/(4*(p.n-1:ℝ))
def slope (p : Resolution) :=
  frequency p * ((p.n:ℝ)-1)/((p.n:ℝ)*width p)

def rank_geometry_stmt : Prop :=
  ∀ p : Resolution, 0 < slope p ∧ 1/4 ≤ fraction p ∧ fraction p ≤ 1/2 ∧
    slope p * width p * fraction p = frequency p - 1/(2*(p.n:ℝ))

theorem rank_geometry : rank_geometry_stmt := by
  intro p
  have hn := resolution_large p
  have hp : (0:ℝ) < p.n := by linarith
  have hh : (0:ℝ) < (p.n:ℝ)-1 := by linarith
  have hg := p.hg
  unfold slope frequency width fraction
  refine ⟨by positivity,?_,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    ring

def shift (p : Resolution) (k : ℝ) := (1-2*lastLevel p)*k/2
def origin (p : Resolution) (D a k : ℝ) :=
  D-p.g*(1/2+a)-width p*fraction p-shift p k

/-- Local F(T) for a mixture of a lower terminal component of mass
1-p and N-1 translated uniforms whose interiors all contain T. -/
def topCDF (p : Resolution) (D a k m T : ℝ) :=
  1-frequency p+slope p*(T-origin p D a k-p.g*m)

def high_drift_stmt : Prop :=
  ∀ (p : Resolution) (D a k m T : ℝ),
    lastLevel p - topCDF p D a k m T + slope p*shift p k =
    slope p * (D-T+p.g*(m-a-1/2))

theorem high_drift : high_drift_stmt := by
  intro p D a k m T
  have h := (rank_geometry p).2.2.2
  unfold topCDF origin lastLevel
  linear_combination -h

def uniform_interior_stmt : Prop :=
  ∀ (p : Resolution) (D a k x T : ℝ),
    0 ≤ k → k ≤ p.g/100 → |x-a-1/2| ≤ 13/25 →
    |T-D| ≤ 3*p.g/5 →
      origin p D a k + p.g*x + k < T ∧
      T < origin p D a k + p.g*x + width p - k

theorem uniform_interior : uniform_interior_stmt := by
  intro p D a k x T hk hu hx ht
  have hg := p.hg
  have he := (top_crossing p).2.1
  have hl : 0 < lastLevel p := by
    linarith [(top_crossing p).1,(edges p).2.1]
  have hs : -k/2 ≤ shift p k ∧ shift p k ≤ k/2 := by
    unfold shift
    constructor <;> nlinarith
  obtain ⟨_,h₁,h₂,_⟩ := rank_geometry p
  obtain ⟨a₁,a₂⟩ := abs_le.mp hx
  obtain ⟨b₁,b₂⟩ := abs_le.mp ht
  have c₁ := mul_le_mul_of_nonneg_left a₁ hg.le
  have c₂ := mul_le_mul_of_nonneg_left a₂ hg.le
  have d₁ := mul_le_mul_of_nonneg_left h₁ hg.le
  have d₂ := mul_le_mul_of_nonneg_left h₂ hg.le
  unfold origin width
  constructor <;> linarith [hs.1,hs.2]

/-- The two actions have the same total reference location. Summing
the low and high drifts therefore isolates the actual greedy gap. -/
def summed_score_stmt : Prop :=
  ∀ (p : Resolution) (D a k m T A B L e q : ℝ),
  m = a+(1+drive q)/2+e →
  ((slope p*(L-A)+(lastLevel p-topCDF p D a k m T+slope p*shift p k)) -
    slope p*(L+D-B)) / slope p / (p.g/2) =
    -(A+T-B)/(p.g/2) + drive q + 2*e

theorem summed_score : summed_score_stmt := by
  intro p D a k m T A B L e q h
  rw [high_drift,h]
  have hg := p.hg
  have hs := (rank_geometry p).1
  field_simp
  ring

end

end HardControl

-- Public statement comparisons and dependency reports.
example : HardControl.harmonic_steps_stmt := HardControl.harmonic_steps
#print axioms HardControl.harmonic_steps
example : HardControl.mixed_step_stmt := HardControl.mixed_step
#print axioms HardControl.mixed_step
example : HardControl.persistent_radius_stmt := HardControl.persistent_radius
#print axioms HardControl.persistent_radius
example : HardControl.descent_impossible_stmt := HardControl.descent_impossible
#print axioms HardControl.descent_impossible
example : HardControl.opposite_limits_stmt := HardControl.opposite_limits
#print axioms HardControl.opposite_limits
example : HardControl.relay_diverges_stmt := HardControl.relay_diverges
#print axioms HardControl.relay_diverges
example : HardControl.available_grid_stmt := HardControl.available_grid
#print axioms HardControl.available_grid
example : HardControl.true_optimum_stmt := HardControl.true_optimum
#print axioms HardControl.true_optimum
example : HardControl.endpoint_rounding_stmt := HardControl.endpoint_rounding
#print axioms HardControl.endpoint_rounding
example : HardControl.backup_valid_stmt := HardControl.backup_valid
#print axioms HardControl.backup_valid
example : HardControl.projected_choice_stmt := HardControl.projected_choice
#print axioms HardControl.projected_choice
example : HardControl.no_fixed_point_stmt := HardControl.no_fixed_point
#print axioms HardControl.no_fixed_point
example : HardControl.row_step_stmt := HardControl.row_step
#print axioms HardControl.row_step
example : HardControl.legal_trajectory_stmt := HardControl.legal_trajectory
#print axioms HardControl.legal_trajectory
example : HardControl.grid_recurrence_stmt := HardControl.grid_recurrence
#print axioms HardControl.grid_recurrence
example : HardControl.clipped_control_stmt := HardControl.clipped_control
#print axioms HardControl.clipped_control
example : HardControl.fifty_one_stmt := HardControl.fifty_one
#print axioms HardControl.fifty_one
example : HardControl.quantile_optimum_stmt := HardControl.quantile_optimum
#print axioms HardControl.quantile_optimum
example : HardControl.level_bounds_stmt := HardControl.level_bounds
#print axioms HardControl.level_bounds
example : HardControl.top_crossing_stmt := HardControl.top_crossing
#print axioms HardControl.top_crossing
example : HardControl.pre_jump_stmt := HardControl.pre_jump
#print axioms HardControl.pre_jump
example : HardControl.hits_level_stmt := HardControl.hits_level
#print axioms HardControl.hits_level
example : HardControl.all_quantiles_stmt := HardControl.all_quantiles
#print axioms HardControl.all_quantiles
example : HardControl.q_drive_stmt := HardControl.q_drive
#print axioms HardControl.q_drive
example : HardControl.q_step_stmt := HardControl.q_step
#print axioms HardControl.q_step
example : HardControl.proper_qrun_stmt := HardControl.proper_qrun
#print axioms HardControl.proper_qrun
example : HardControl.q_recurrence_stmt := HardControl.q_recurrence
#print axioms HardControl.q_recurrence
example : HardControl.quantile_control_stmt := HardControl.quantile_control
#print axioms HardControl.quantile_control
example : HardControl.no_upcrossing_stmt := HardControl.no_upcrossing
#print axioms HardControl.no_upcrossing
example : HardControl.no_downcrossing_stmt := HardControl.no_downcrossing
#print axioms HardControl.no_downcrossing
example : HardControl.inner_bounds_stmt := HardControl.inner_bounds
#print axioms HardControl.inner_bounds
example : HardControl.point_convergence_stmt := HardControl.point_convergence
#print axioms HardControl.point_convergence
example : HardControl.threshold_lock_stmt := HardControl.threshold_lock
#print axioms HardControl.threshold_lock
example : HardControl.paired_threshold_stmt := HardControl.paired_threshold
#print axioms HardControl.paired_threshold
example : HardControl.common_clock_stmt := HardControl.common_clock
#print axioms HardControl.common_clock
example : HardControl.residual_step_stmt := HardControl.residual_step
#print axioms HardControl.residual_step
example : HardControl.first_median_stmt := HardControl.first_median
#print axioms HardControl.first_median
example : HardControl.upper_fork_stmt := HardControl.upper_fork
#print axioms HardControl.upper_fork
example : HardControl.first_order_stmt := HardControl.first_order
#print axioms HardControl.first_order
example : HardControl.order_identity_stmt := HardControl.order_identity
#print axioms HardControl.order_identity
example : HardControl.serial_divergence_stmt := HardControl.serial_divergence
#print axioms HardControl.serial_divergence
example : HardControl.phi_value_stmt := HardControl.phi_value
#print axioms HardControl.phi_value
example : HardControl.backward_error_stmt := HardControl.backward_error
#print axioms HardControl.backward_error
example : HardControl.golden_ratio_stmt := HardControl.golden_ratio
#print axioms HardControl.golden_ratio
example : HardControl.face_stmt := HardControl.face
#print axioms HardControl.face
example : HardControl.tracks_upper_stmt := HardControl.tracks_upper
#print axioms HardControl.tracks_upper
example : HardControl.filtered_test_stmt := HardControl.filtered_test
#print axioms HardControl.filtered_test
example : HardControl.score_bounds_stmt := HardControl.score_bounds
#print axioms HardControl.score_bounds
example : HardControl.plateau_comparison_stmt := HardControl.plateau_comparison
#print axioms HardControl.plateau_comparison
example : HardControl.regression_diverges_stmt := HardControl.regression_diverges
#print axioms HardControl.regression_diverges
example : HardControl.rank_geometry_stmt := HardControl.rank_geometry
#print axioms HardControl.rank_geometry
example : HardControl.high_drift_stmt := HardControl.high_drift
#print axioms HardControl.high_drift
example : HardControl.uniform_interior_stmt := HardControl.uniform_interior
#print axioms HardControl.uniform_interior
example : HardControl.summed_score_stmt := HardControl.summed_score
#print axioms HardControl.summed_score

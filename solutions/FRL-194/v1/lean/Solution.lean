import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace FrontierRL.CrossEntropy
noncomputable section

abbrev Ix := Fin 3
abbrev Vec := Ix → ℝ
abbrev State := Bool × Ix
abbrev Policy := State → Vec
abbrev Value := State → ℝ
abbrev Row := State → ℝ
abbrev Kernel := State → Ix → Row

def triple (a b c : ℝ) : Vec :=
  fun i => if i = 0 then a else if i = 1 then b else c

def soft (x : Vec) (a : Ix) : ℝ := Real.exp (x a) / ∑ b, Real.exp (x b)

def ce (x : Vec) (a : Ix) (h : ℝ) : Vec :=
  fun b => x b + h * ((if b = a then 1 else 0) - soft x b)

structure Cycle where
  x : Ix → Vec
  h : Vec
  pos : ∀ i, 0 < h i
  advance : ∀ i, x (i + 1) = ce (x i) i (h i)

def Initial (u : Bool) (p : Vec) : Prop :=
  if u then
    0.140 < p 0 ∧ p 0 < 0.142 ∧ 0.0057 < p 1 ∧ p 1 < 0.0058 ∧
    0.852 < p 2 ∧ p 2 < 0.854
  else
    0.0003 < p 0 ∧ p 0 < 0.0004 ∧ 0.0001 < p 1 ∧ p 1 < 0.0002 ∧
    0.9994 < p 2 ∧ p 2 < 0.9996

def Fits (u : Bool) (c : Cycle) : Prop :=
  Initial u (soft (c.x 0)) ∧ 0.999 < soft (c.x 1) 0 ∧ 0.999 < soft (c.x 2) 0

def γ : ℝ := 0.9999
def profile (u : Bool) : Vec := if u then triple 0 0.5 1 else triple 0 1 0.5
def phaseValue (t : Ix) (s : State) : ℝ := profile s.1 (t + s.2)

def Prob (p : Vec) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1
def Law (p : Row) : Prop := (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1
def Valid (P : Kernel) : Prop := ∀ s a, Law (P s a)
def dot (p : Row) (v : Value) : ℝ := ∑ s, p s * v s
def avg (z : Vec) : ℝ := (z 0 + z 1 + z 2) / 3
def Inside (z : Vec) : Prop := ∀ t, |z t - avg z| < γ / 2

def Scores (P : Kernel) (r : Policy) (v : Value) : Policy :=
  fun s a => r s a + γ * dot (P s a) v

def Exact (P : Kernel) (r π Q : Policy) : Prop :=
  Q = Scores P r (fun s => ∑ a, π s a * Q s a)

def Best (v : Vec) (a : Ix) : Prop := ∀ b, b ≠ a → v b < v a

def Optimal (P : Kernel) (r Q : Policy) : Prop :=
  Q = Scores P r (fun s => max (Q s 0) (max (Q s 1) (Q s 2)))

theorem soft_prob (x : Vec) : Prob (soft x) := by
  have h : 0 < ∑ a, Real.exp (x a) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  exact ⟨fun a => div_nonneg (Real.exp_pos _).le h.le, by
    simp only [soft, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ h.ne']⟩

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section

-- Across the three phases, successor profiles are the six permutations
-- of (0,1/2,1). The centered vectors form a hexagon. Each interior point
-- uses at most two nonzero signed edge coefficients and a neutral pair.
theorem balance (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a+b| ≤ 1) :
    ∃ t : ℝ, |t-a| + |t+b| + |t| ≤ 1 := by
  by_cases h : 0 ≤ a
  · by_cases j : 0 ≤ b
    · exact ⟨0, by simpa [abs_of_nonneg h, abs_of_nonneg j] using
        (abs_le.mp hab).2⟩
    by_cases k : 0 ≤ a+b
    · refine ⟨-b, ?_⟩
      rw [abs_of_nonpos (show -b - a ≤ 0 by linarith), neg_add_cancel,
        abs_zero, abs_neg, abs_of_nonpos (le_of_not_ge j)]
      linarith [(abs_le.mp ha).2]
    refine ⟨a, ?_⟩
    rw [sub_self, abs_zero, abs_of_nonpos (le_of_not_ge k), abs_of_nonneg h]
    linarith [(abs_le.mp hb).1]
  by_cases j : 0 ≤ b
  · by_cases k : 0 ≤ a+b
    · refine ⟨a, ?_⟩
      rw [sub_self, abs_zero, abs_of_nonneg k, abs_of_nonpos (le_of_not_ge h)]
      linarith [(abs_le.mp hb).2]
    refine ⟨-b, ?_⟩
    rw [abs_of_nonneg (show 0 ≤ -b - a by linarith), neg_add_cancel,
      abs_zero, abs_neg, abs_of_nonneg j]
    linarith [(abs_le.mp ha).1]
  refine ⟨0, ?_⟩
  rw [zero_sub, abs_neg, zero_add, abs_zero, abs_of_nonpos (le_of_not_ge h),
    abs_of_nonpos (le_of_not_ge j)]
  linarith [(abs_le.mp hab).1]

def mix (x y z : ℝ) (s : State) : ℝ :=
  let w := (1 - |x| - |y| - |z|) / 2
  if s.1 then triple ((|x| + x)/2 + w) ((|y| + y)/2) ((|z| + z)/2) s.2
  else triple ((|z| - z)/2) ((|x| - x)/2 + w) ((|y| - y)/2) s.2

theorem tri0 (a b c : ℝ) : triple a b c 0 = a := rfl
theorem tri1 (a b c : ℝ) : triple a b c 1 = b := rfl
theorem tri2 (a b c : ℝ) : triple a b c 2 = c := rfl

theorem ix_cases (i : Ix) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

theorem mix_law (x y z : ℝ) (h : |x| + |y| + |z| ≤ 1) : Law (mix x y z) := by
  constructor
  · rintro ⟨u,i⟩
    cases u <;> fin_cases i <;> norm_num [mix, triple] <;>
      linarith [le_abs_self x, le_abs_self y, le_abs_self z,
        neg_le_abs x, neg_le_abs y, neg_le_abs z]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [mix, tri0, tri1, tri2]
    ring

theorem mix_eval (x y z : ℝ) (t : Ix) :
    dot (mix x y z) (phaseValue t) =
      (1 + triple (z-x) (y-z) (x-y) t) / 2 := by
  unfold dot
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_three]
  rcases ix_cases t with rfl|rfl|rfl <;>
    norm_num [mix, tri0, tri1, tri2, phaseValue, profile, show (1:Ix)+2 = 0 from rfl,
    show (2:Ix)+1 = 0 from rfl, show (1:Ix)+1 = 2 from rfl, show (2:Ix)+2 = 1 from rfl] <;>
    ring

theorem realize_column (z : Vec) (hz : Inside z) :
    ∃ p : Row, Law p ∧ ∀ t, avg z - γ / 2 + γ * dot p (phaseValue t) = z t := by
  let d : Vec := fun i => (z i - avg z) * 2 / γ
  have pos : 0 < γ := by norm_num [γ]
  have hb (i : Ix) : |d i| ≤ 1 := by
    dsimp [d]
    rw [abs_div, abs_mul, abs_of_pos pos, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ pos]
    linarith [hz i]
  have hsum : d 0 + d 1 = -d 2 := by
    dsimp [d, avg]
    ring
  obtain ⟨m, hm⟩ := balance (d 0) (d 1) (hb 0) (hb 1)
    (by rw [hsum, abs_neg]; exact hb 2)
  refine ⟨mix (m - d 0) (m + d 1) m, mix_law _ _ _ hm, fun t => ?_⟩
  rw [mix_eval]
  have he : triple (m - (m - d 0)) (m + d 1 - m) (m - d 0 - (m + d 1)) t = d t := by
    rcases ix_cases t with rfl|rfl|rfl <;> simp only [tri0, tri1, tri2] <;> linarith
  rw [he]
  dsimp [d]
  field_simp
  ring

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section

def label (t : Ix) (s : State) : Ix := t + s.2
def phaseLogits (c : Bool → Cycle) (t : Ix) (s : State) : Vec := (c s.1).x (label t s)
def phasePolicy (c : Bool → Cycle) (t : Ix) (s : State) : Vec := soft (phaseLogits c t s)

theorem rotate_mean (z : Vec) (j : Ix) : avg (fun t => z (t + j)) = avg z := by
  rcases ix_cases j with rfl|rfl|rfl <;>
    simp [avg, show (1:Ix)+2 = 0 from rfl, show (2:Ix)+1 = 0 from rfl,
      show (1:Ix)+1 = 2 from rfl, show (2:Ix)+2 = 1 from rfl] <;> ring

theorem rotate_inside (z : Vec) (j : Ix) (hz : Inside z) :
    Inside (fun t => z (t + j)) := by
  intro t
  rw [rotate_mean]
  exact hz (t+j)

def Consistent (c : Cycle) (u : Bool) (M : Ix → Vec) : Prop :=
  (∀ i, ∑ a, soft (c.x i) a * M i a = profile u i) ∧
  (∀ i a, a ≠ i → M i a + 0.0005 < M i i) ∧
  (∀ a, Inside (fun i => M i a))

-- Each action has one successor law, common to all three policies.
theorem realize_game (c : Bool → Cycle) (M : Bool → Ix → Vec)
    (hm : ∀ u, Consistent (c u) u (M u)) :
    ∃ (P : Kernel) (r : Policy) (Q : Ix → Policy), Valid P ∧
      (∀ t, Exact P r (phasePolicy c t) (Q t)) ∧
      (∀ t s a, a ≠ label t s → Q t s a + 0.0005 < Q t s (label t s)) := by
  let Q : Ix → Policy := fun t s => M s.1 (label t s)
  let r : Policy := fun s a => avg (fun t => Q t s a) - γ/2
  have place (s : State) (a : Ix) :
      ∃ p : Row, Law p ∧ ∀ t, r s a + γ * dot p (phaseValue t) = Q t s a :=
    realize_column (fun t => Q t s a)
      (rotate_inside (fun i => M s.1 i a) s.2 ((hm s.1).2.2 a))
  choose P hP fit using place
  refine ⟨P, r, Q, hP, ?_, ?_⟩
  · intro t
    have he : (fun s => ∑ a, phasePolicy c t s a * Q t s a) = phaseValue t := by
      funext s
      exact (hm s.1).1 (label t s)
    unfold Exact
    rw [he]
    funext s a
    exact (fit s a t).symm
  · intro t s a h
    exact (hm s.1).2.1 (label t s) a h

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section
open Filter
open scoped Topology

def clock (n : ℕ) : Ix := ⟨n % 3, Nat.mod_lt n (by decide)⟩

theorem clock_step (n : ℕ) : clock (n+1) = clock n + 1 := by
  apply Fin.ext
  change (n+1) % 3 = (n % 3 + 1) % 3
  omega

def rate (c : Bool → Cycle) (t : Ix) (s : State) := (c s.1).h (label t s)

def η (c : Bool → Cycle) := ∑ s, rate c 0 s

def share (c : Bool → Cycle) (n : ℕ) (s : State) := rate c (clock n) s / η c

theorem rate_positive (c : Bool → Cycle) (t : Ix) (s : State) : 0 < rate c t s :=
  (c s.1).pos _

theorem eta_positive (c : Bool → Cycle) : 0 < η c :=
  Finset.sum_pos (fun s _ => rate_positive c _ s) Finset.univ_nonempty

theorem rate_sum (c : Bool → Cycle) (t : Ix) : ∑ s, rate c t s = η c := by
  unfold η
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hh := rotate_mean (c u).h t
  simp only [rate, label, zero_add, add_comm t]
  simp only [avg, zero_add] at hh
  linarith

theorem rate_weights (c : Bool → Cycle) (n : ℕ) :
    Law (share c n) ∧ (∀ s, 0 < share c n s) := by
  have hp (s : State) : 0 < share c n s :=
    div_pos (rate_positive c _ _) (eta_positive c)
  refine ⟨⟨fun s => (hp s).le, ?_⟩, hp⟩
  simp only [share, div_eq_mul_inv, ← Finset.sum_mul, rate_sum,
    mul_inv_cancel₀ (eta_positive c).ne']

theorem weight_identity (c : Bool → Cycle) (n : ℕ) (s : State) :
    η c * share c n s = rate c (clock n) s := by
  unfold share
  exact mul_div_cancel₀ _ (eta_positive c).ne'

theorem persistent (c : Bool → Cycle) (s : State) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, η c * share c n s) atTop atTop := by
  obtain ⟨lo, hl⟩ := Finite.exists_min (fun t => rate c t s)
  have h : Tendsto (fun N : ℕ => (N : ℝ) * rate c lo s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (rate_positive c lo s)
  refine tendsto_atTop_mono (fun N => ?_) h
  calc
    _ = ∑ _n ∈ Finset.range N, rate c lo s := by simp
    _ ≤ _ := Finset.sum_le_sum (fun n _ => by rw [weight_identity]; exact hl _)

theorem actor_step (c : Bool → Cycle) (n : ℕ) (s : State) :
    phaseLogits c (clock (n+1)) s =
    ce (phaseLogits c (clock n) s) (label (clock n) s) (η c * share c n s) := by
  rw [weight_identity]
  have he : label (clock (n+1)) s = label (clock n) s + 1 := by
    rw [clock_step]
    unfold label
    ac_rfl
  unfold phaseLogits
  rw [he]
  exact (c s.1).advance _

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section
open Filter
open scoped Topology

theorem every_third (n : ℕ) : clock (3*n) = 0 := by
  apply Fin.ext
  change (3*n)%3 = 0
  omega

theorem no_limit (q : Ix → Policy)
    (hq : ∀ t s, Best (q t s) (label t s)) (L : Policy) :
    ¬ Tendsto (fun n => q (clock n)) atTop (𝓝 L) := by
  intro h
  have h0 : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 3*n by omega) tendsto_id
  have h1 : Tendsto (fun n : ℕ => 3*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 3*n+1 by omega) tendsto_id
  have ha : Tendsto (fun _ : ℕ => q 0) atTop (𝓝 L) := by
    simpa only [Function.comp_def, every_third] using h.comp h0
  have hb : Tendsto (fun _ : ℕ => q 1) atTop (𝓝 L) := by
    simpa only [Function.comp_def, clock_step, every_third, zero_add] using h.comp h1
  have he : q 0 = q 1 :=
    (tendsto_nhds_unique tendsto_const_nhds ha).trans
      (tendsto_nhds_unique tendsto_const_nhds hb).symm
  have e0 : q 0 (true,0) 1 < q 0 (true,0) 0 := hq 0 (true,0) 1 (by decide)
  have e1 : q 1 (true,0) 0 < q 1 (true,0) 1 := hq 1 (true,0) 0 (by decide)
  rw [he] at e0
  exact (lt_asymm e0 e1)

-- Every visited time is a genuine strict greedy comparison. The
-- distribution over states is chosen ahead of the iteration.
def Experiment (P : Kernel) (r : Policy) (step : ℝ) (d : ℕ → Row)
    (θ Q : ℕ → Policy) (g : ℕ → State → Ix) : Prop :=
  Valid P ∧ 0 < γ ∧ γ < 1 ∧
  (∃ R : ℝ, ∀ s a, |r s a| ≤ R) ∧
  (∃ Qstar : Policy, Optimal P r Qstar ∧ (∀ s, ∃ a, Best (Qstar s) a) ∧
     (∀ U, Optimal P r U → U = Qstar)) ∧
  0 < step ∧
  (∀ n, Law (d n) ∧ (∀ s, 0 < d n s)) ∧
  (∀ s, Tendsto (fun N => ∑ n ∈ Finset.range N, step * d n s) atTop atTop) ∧
  (∀ n, Exact P r (fun s => soft (θ n s)) (Q n) ∧
     ∀ U, Exact P r (fun s => soft (θ n s)) U → U = Q n) ∧
  (∀ n s, Best (Q n s) (g n s)) ∧
  (∀ n s, θ (n+1) s = ce (θ n s) (g n s) (step * d n s))

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section

def largest (x : Vec) : ℝ := max (x 0) (max (x 1) (x 2))

theorem top_value (x : Vec) (i : Ix) (h : ∀ j, x j ≤ x i) : largest x = x i := by
  unfold largest
  refine le_antisymm (max_le (h _) (max_le (h _) (h _))) ?_
  rcases ix_cases i with rfl|rfl|rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

-- Keep one maximizing action per state. Penalizing all other actions
-- preserves the optimal state values and eliminates ties.
theorem strict_rewards (P : Kernel) (r Q : Policy) (h : Optimal P r Q) :
    ∃ (r' Q' : Policy), Optimal P r' Q' ∧
      (∀ s, ∃ i, Best (Q' s) i) ∧
      (∀ s a, |r s a - r' s a| ≤ 0.000000001) := by
  have select (s : State) : ∃ i, ∀ a, Q s a ≤ Q s i := Finite.exists_max (Q s)
  choose g hg using select
  let pen : Policy := fun s a => if a = g s then 0 else 0.000000001
  let r' : Policy := fun s a => r s a - pen s a
  let Q' : Policy := fun s a => Q s a - pen s a
  have hb (s : State) : Best (Q' s) (g s) := by
    intro b hne
    simp [Q', pen, hne]
    linarith [hg s b]
  have hv : (fun s => largest (Q' s)) = (fun s => largest (Q s)) := by
    funext s
    have ht (a : Ix) : Q' s a ≤ Q' s (g s) := by
      by_cases ha : a = g s
      · exact le_of_eq (congrArg (Q' s) ha)
      exact (hb s a ha).le
    rw [top_value _ _ ht, top_value _ _ (hg s)]
    simp [Q', pen]
  refine ⟨r', Q', ?_, fun s => ⟨g s, hb s⟩, ?_⟩
  · change Q' = Scores P r' (fun s => largest (Q' s))
    rw [hv]
    funext s a
    change Q s a - pen s a = r s a - pen s a + γ * dot (P s a) (fun t => largest (Q t))
    have hv0 : Q s a = r s a + γ * dot (P s a) (fun t => largest (Q t)) :=
      congrFun (congrFun h s) a
    linarith
  · intro s a
    by_cases ha : a = g s <;> simp [r', pen, ha] <;> norm_num

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section

private theorem weighted_distance_bound {I : Type*} [Fintype I]
    (p v w : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {D : ℝ} (h : ∀ i, |v i - w i| ≤ D) :
    |(∑ i, p i * v i) - ∑ i, p i * w i| ≤ D := by
  calc
    |(∑ i, p i * v i) - ∑ i, p i * w i| = |∑ i, p i * (v i - w i)| := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |p i * (v i - w i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * |v i - w i| := by
      simp only [abs_mul, abs_of_nonneg (hp _)]
    _ ≤ ∑ i, p i * D := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = D := by rw [← Finset.sum_mul, hs, one_mul]

private theorem policy_coordinate_bound (Q Q' : Policy) (s : State) (a : Ix) :
    |Q s a - Q' s a| ≤ dist Q Q' := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (Q s) (Q' s) a).trans (dist_le_pi_dist Q Q' s)

private theorem policy_distance_bound (Q Q' : Policy) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ s a, |Q s a - Q' s a| ≤ D) : dist Q Q' ≤ D := by
  apply (dist_pi_le_iff hD).mpr
  intro s
  apply (dist_pi_le_iff hD).mpr
  intro a
  rw [Real.dist_eq]
  exact h s a

private theorem max_three_shift (v w : Vec) (D : ℝ)
    (h : ∀ a, v a - w a ≤ D) :
    max (v 0) (max (v 1) (v 2)) ≤ max (w 0) (max (w 1) (w 2)) + D := by
  apply max_le
  · linarith [h 0, le_max_left (w 0) (max (w 1) (w 2))]
  · apply max_le
    · linarith [h 1, le_max_left (w 1) (w 2), le_max_right (w 0) (max (w 1) (w 2))]
    · linarith [h 2, le_max_right (w 1) (w 2), le_max_right (w 0) (max (w 1) (w 2))]

private def max_value (Q : Policy) : Value :=
  fun s => max (Q s 0) (max (Q s 1) (Q s 2))

private theorem max_value_bound (Q Q' : Policy) (s : State) :
    |max_value Q s - max_value Q' s| ≤ dist Q Q' := by
  have hc (a : Ix) := abs_sub_le_iff.mp (policy_coordinate_bound Q Q' s a)
  apply abs_sub_le_iff.mpr
  constructor
  · have h := max_three_shift (Q s) (Q' s) (dist Q Q') fun a => (hc a).1
    dsimp [max_value]
    linarith
  · have h := max_three_shift (Q' s) (Q s) (dist Q Q') fun a => (hc a).2
    dsimp [max_value]
    linarith

private def expected_value (π Q : Policy) : Value :=
  fun s => ∑ a, π s a * Q s a

private theorem expected_value_bound (π : Policy) (hπ : ∀ s, Prob (π s))
    (Q Q' : Policy) (s : State) :
    |expected_value π Q s - expected_value π Q' s| ≤ dist Q Q' := by
  exact weighted_distance_bound (π s) (Q s) (Q' s) (hπ s).1 (hπ s).2
    (policy_coordinate_bound Q Q' s)

private theorem scores_component_bound (P : Kernel) (hp : Valid P)
    (r r' Q Q' : Policy) (F : Policy → Value)
    (hF : ∀ A B s, |F A s - F B s| ≤ dist A B)
    {ε : ℝ} (hr : ∀ s a, |r s a - r' s a| ≤ ε) (s : State) (a : Ix) :
    |Scores P r (F Q) s a - Scores P r' (F Q') s a| ≤ ε + γ * dist Q Q' := by
  have hγ : 0 ≤ γ := by norm_num [γ]
  have hdot : |dot (P s a) (F Q) - dot (P s a) (F Q')| ≤ dist Q Q' :=
    weighted_distance_bound (P s a) (F Q) (F Q') (hp s a).1 (hp s a).2 (hF Q Q')
  calc
    |Scores P r (F Q) s a - Scores P r' (F Q') s a| =
        |(r s a - r' s a) + γ * (dot (P s a) (F Q) - dot (P s a) (F Q'))| := by
      unfold Scores
      congr 1
      ring
    _ ≤ |r s a - r' s a| + |γ * (dot (P s a) (F Q) - dot (P s a) (F Q'))| :=
      abs_add_le _ _
    _ = |r s a - r' s a| + γ * |dot (P s a) (F Q) - dot (P s a) (F Q')| := by
      rw [abs_mul, abs_of_nonneg hγ]
    _ ≤ ε + γ * dist Q Q' := add_le_add (hr s a) (mul_le_mul_of_nonneg_left hdot hγ)

private def discount_nn : NNReal := ⟨γ, by norm_num [γ]⟩

private theorem bellman_contracting (P : Kernel) (hp : Valid P) (r : Policy)
    (F : Policy → Value) (hF : ∀ Q Q' s, |F Q s - F Q' s| ≤ dist Q Q') :
    ContractingWith discount_nn (fun Q => Scores P r (F Q)) := by
  constructor
  · change γ < 1
    norm_num [γ]
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro Q Q'
    change dist (Scores P r (F Q)) (Scores P r (F Q')) ≤ γ * dist Q Q'
    have hD : 0 ≤ γ * dist Q Q' :=
      mul_nonneg (by norm_num [γ]) dist_nonneg
    apply policy_distance_bound _ _ hD
    intro s a
    have hr : ∀ t b, |r t b - r t b| ≤ (0 : ℝ) := by
      intro t b
      simp
    simpa only [zero_add] using scores_component_bound P hp r r Q Q' F hF hr s a

private theorem bellman_exists (P : Kernel) (hp : Valid P) (r : Policy)
    (F : Policy → Value) (hF : ∀ Q Q' s, |F Q s - F Q' s| ≤ dist Q Q') :
    ∃! Q : Policy, Q = Scores P r (F Q) := by
  let f : Policy → Policy := fun Q => Scores P r (F Q)
  have hf : ContractingWith discount_nn f := bellman_contracting P hp r F hF
  refine ⟨ContractingWith.fixedPoint f hf, ?_, ?_⟩
  · exact (ContractingWith.fixedPoint_isFixedPt hf).symm
  · intro Q h
    exact ContractingWith.fixedPoint_unique hf h.symm

theorem optimal_exists (P : Kernel) (hp : Valid P) (r : Policy) : ∃! Q, Optimal P r Q :=
  bellman_exists P hp r max_value max_value_bound

theorem exact_exists (P : Kernel) (hp : Valid P) (r π : Policy) (hπ : ∀ s, Prob (π s)) :
    ∃! Q, Exact P r π Q :=
  bellman_exists P hp r (expected_value π) (expected_value_bound π hπ)

theorem exact_close (P : Kernel) (hp : Valid P) (r r' π Q Q' : Policy) (hπ : ∀ s, Prob (π s))
    (h : Exact P r π Q) (h' : Exact P r' π Q') (hr : ∀ s a, |r s a - r' s a| ≤ 0.000000001) :
    ∀ s a, |Q s a - Q' s a| ≤ 0.00001 := by
  let F : Policy → Value := expected_value π
  have hF : ∀ A B s, |F A s - F B s| ≤ dist A B := expected_value_bound π hπ
  have hγ : 0 ≤ γ := by norm_num [γ]
  have hD : 0 ≤ 0.000000001 + γ * dist Q Q' :=
    add_nonneg (by norm_num) (mul_nonneg hγ dist_nonneg)
  have hd : dist (Scores P r (F Q)) (Scores P r' (F Q')) ≤ 0.000000001 + γ * dist Q Q' :=
    policy_distance_bound _ _ hD (scores_component_bound P hp r r' Q Q' F hF hr)
  have hdist : dist Q Q' ≤ 0.000000001 + γ * dist Q Q' :=
    le_of_eq_of_le (congrArg₂ dist h h') hd
  norm_num [γ] at hdist
  have hglob : dist Q Q' ≤ 0.00001 := by linarith
  intro s a
  exact (policy_coordinate_bound Q Q' s a).trans hglob

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section
open Filter
open scoped Topology

theorem strict_game (c : Bool → Cycle) (M : Bool → Ix → Vec)
    (hm : ∀ u, Consistent (c u) u (M u)) :
    ∃ (P : Kernel) (r : Policy) (Q : Ix → Policy), Valid P ∧
      (∃ Qstar, Optimal P r Qstar ∧ ∀ s, ∃ a, Best (Qstar s) a) ∧
      (∀ t, Exact P r (phasePolicy c t) (Q t)) ∧
      ∀ t s, Best (Q t s) (label t s) := by
  obtain ⟨P,r,Q,hP,hep,hgap⟩ := realize_game c M hm
  obtain ⟨Qstar,opt⟩ := (optimal_exists P hP r).exists
  obtain ⟨r',U,hu,hb,hr⟩ := strict_rewards P r Qstar opt
  have get (t : Ix) : ∃ X, Exact P r' (phasePolicy c t) X :=
    (exact_exists P hP r' _ (fun s => soft_prob _)).exists
  choose X hX using get
  refine ⟨P,r',X,hP,⟨U,hu,hb⟩,hX,?_⟩
  intro t s a ha
  have hc := exact_close P hP r r' (phasePolicy c t) (Q t) (X t)
    (fun _ => soft_prob _) (hep t) (hX t) hr
  linarith [(abs_le.mp (hc s a)).1, (abs_le.mp (hc s (label t s))).2, hgap t s a ha]

theorem run_cycle (c : Bool → Cycle) (P : Kernel) (r : Policy) (Q : Ix → Policy)
    (hP : Valid P) (ho : ∃ Qstar, Optimal P r Qstar ∧ ∀ s, ∃ a, Best (Qstar s) a)
    (he : ∀ t, Exact P r (phasePolicy c t) (Q t)) (hb : ∀ t s, Best (Q t s) (label t s)) :
    Experiment P r (η c) (share c) (fun n => phaseLogits c (clock n))
      (fun n => Q (clock n)) (fun n => label (clock n)) := by
  obtain ⟨Z,hZ,hbZ⟩ := ho
  obtain ⟨j,hj⟩ := Finite.exists_max (fun p : State × Ix => |r p.1 p.2|)
  refine ⟨hP, by norm_num [γ], by norm_num [γ], ⟨_, fun s a => hj (s,a)⟩,
    ⟨Z,hZ,hbZ,fun U hU => (optimal_exists P hP r).unique hU hZ⟩,
    eta_positive c,rate_weights c,persistent c,?_,fun n => hb (clock n),actor_step c⟩
  intro n
  refine ⟨he (clock n),fun U hU => ?_⟩
  exact (exact_exists P hP r (phasePolicy c (clock n)) (fun _ => soft_prob _)).unique
    hU (he (clock n))

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section

namespace TableProof

@[local simp] private theorem triple_zero (a b c : ℝ) : triple a b c 0 = a := rfl
@[local simp] private theorem triple_one (a b c : ℝ) : triple a b c 1 = b := rfl
@[local simp] private theorem triple_two (a b c : ℝ) : triple a b c 2 = c := rfl

private theorem three_cases (i : Ix) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private def uA (c : Cycle) : Vec :=
  let p := soft (c.x 0)
  let q := soft (c.x 1)
  let w := soft (c.x 2)
  triple ((0.4952 * p 1 - 0.0026 * p 2) / p 0)
    (0.5 - (0.0036 * q 1 + 0.002 * q 2) / q 0)
    (1 + (0.9957 * w 1 - 0.0016 * w 2) / w 0)

private def wA (c : Cycle) : Vec :=
  let p := soft (c.x 0)
  let q := soft (c.x 1)
  let w := soft (c.x 2)
  triple (-(1.496 * p 0 + 0.998 * p 1) / p 2)
    (1 - (0.498 * q 1 - 0.502 * q 2) / q 0)
    (0.5 - 0.498 * w 2 / w 0)

private def uMat (c : Cycle) (i : Ix) : Vec :=
  if i = 0 then triple (uA c 0) (-0.4952) 0.0026
  else if i = 1 then triple (uA c 1) 0.5036 0.5020
  else triple (uA c 2) 0.0043 1.0016

private def wMat (c : Cycle) (i : Ix) : Vec :=
  if i = 0 then triple 1.496 0.998 (wA c 0)
  else if i = 1 then triple (wA c 1) 1.498 0.498
  else triple (wA c 2) 0.5 0.998

@[local simp] private theorem uMat_zero (c : Cycle) :
    uMat c 0 = triple (uA c 0) (-0.4952) 0.0026 := rfl
@[local simp] private theorem uMat_one (c : Cycle) :
    uMat c 1 = triple (uA c 1) 0.5036 0.5020 := rfl
@[local simp] private theorem uMat_two (c : Cycle) :
    uMat c 2 = triple (uA c 2) 0.0043 1.0016 := rfl
@[local simp] private theorem wMat_zero (c : Cycle) :
    wMat c 0 = triple 1.496 0.998 (wA c 0) := rfl
@[local simp] private theorem wMat_one (c : Cycle) :
    wMat c 1 = triple (wA c 1) 1.498 0.498 := rfl
@[local simp] private theorem wMat_two (c : Cycle) :
    wMat c 2 = triple (wA c 2) 0.5 0.998 := rfl

private theorem tail_probs (p : Vec) (hp : Prob p) (hm : 0.999 < p 0) :
    0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 1 + p 2 < 0.001 := by
  have hs : p 0 + p 1 + p 2 = 1 := by
    simpa only [Fin.sum_univ_three] using hp.2
  exact ⟨hp.1 1, hp.1 2, by linarith⟩

private theorem u_bounds (c : Cycle) (hc : Fits true c) :
    0.0042 < uA c 0 ∧ uA c 0 < 0.0048 ∧
    0.499996 < uA c 1 ∧ uA c 1 ≤ 0.5 ∧
    0.999998 < uA c 2 ∧ uA c 2 < 1.001 := by
  obtain ⟨hi, hq, hw⟩ := hc
  simp only [Initial] at hi
  obtain ⟨hp0, hp0', hp1, hp1', hp2, hp2'⟩ := hi
  have hp : 0 < soft (c.x 0) 0 := by linarith
  have hq0 : 0 < soft (c.x 1) 0 := by linarith
  have hw0 : 0 < soft (c.x 2) 0 := by linarith
  obtain ⟨hq1, hq2, hq12⟩ := tail_probs _ (soft_prob (c.x 1)) hq
  obtain ⟨hw1, hw2, hw12⟩ := tail_probs _ (soft_prob (c.x 2)) hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [uA]
    apply (lt_div_iff₀ hp).2
    linarith
  · simp [uA]
    apply (div_lt_iff₀ hp).2
    linarith
  · simp [uA]
    have hb : (0.0036 * soft (c.x 1) 1 + 0.002 * soft (c.x 1) 2) /
        soft (c.x 1) 0 < 0.000004 :=
      (div_lt_iff₀ hq0).2 (by linarith)
    linarith
  · simp [uA]
    have hb : 0 ≤ (0.0036 * soft (c.x 1) 1 + 0.002 * soft (c.x 1) 2) /
        soft (c.x 1) 0 := div_nonneg (by linarith) hq0.le
    linarith
  · simp [uA]
    have hb : -0.000002 < (0.9957 * soft (c.x 2) 1 - 0.0016 * soft (c.x 2) 2) /
        soft (c.x 2) 0 :=
      (lt_div_iff₀ hw0).2 (by linarith)
    linarith
  · simp [uA]
    have hb : (0.9957 * soft (c.x 2) 1 - 0.0016 * soft (c.x 2) 2) /
        soft (c.x 2) 0 < 0.001 :=
      (div_lt_iff₀ hw0).2 (by linarith)
    linarith

private theorem w_bounds (c : Cycle) (hc : Fits false c) :
    -0.0008 < wA c 0 ∧ wA c 0 < -0.0005 ∧
    0.9994 < wA c 1 ∧ wA c 1 < 1.0006 ∧
    0.4995 < wA c 2 ∧ wA c 2 ≤ 0.5 := by
  obtain ⟨hi, hq, hw⟩ := hc
  simp only [Initial] at hi
  obtain ⟨hp0, hp0', hp1, hp1', hp2, hp2'⟩ := hi
  have hp : 0 < soft (c.x 0) 2 := by linarith
  have hq0 : 0 < soft (c.x 1) 0 := by linarith
  have hw0 : 0 < soft (c.x 2) 0 := by linarith
  obtain ⟨hq1, hq2, hq12⟩ := tail_probs _ (soft_prob (c.x 1)) hq
  obtain ⟨_, hw2, hw12⟩ := tail_probs _ (soft_prob (c.x 2)) hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wA]
    apply (lt_div_iff₀ hp).2
    linarith
  · simp [wA]
    apply (div_lt_iff₀ hp).2
    linarith
  · simp [wA]
    have hb : (0.498 * soft (c.x 1) 1 - 0.502 * soft (c.x 1) 2) /
        soft (c.x 1) 0 < 0.0006 :=
      (div_lt_iff₀ hq0).2 (by linarith)
    linarith
  · simp [wA]
    have hb : -0.0006 < (0.498 * soft (c.x 1) 1 - 0.502 * soft (c.x 1) 2) /
        soft (c.x 1) 0 :=
      (lt_div_iff₀ hq0).2 (by linarith)
    linarith
  · simp [wA]
    have hb : 0.498 * soft (c.x 2) 2 / soft (c.x 2) 0 < 0.0005 :=
      (div_lt_iff₀ hw0).2 (by linarith)
    linarith
  · simp [wA]
    have hb : 0 ≤ 0.498 * soft (c.x 2) 2 / soft (c.x 2) 0 :=
      div_nonneg (by linarith) hw0.le
    linarith

private theorem u_expect (c : Cycle) (hc : Fits true c) (i : Ix) :
    ∑ a, soft (c.x i) a * uMat c i a = profile true i := by
  obtain ⟨hi, hq, hw⟩ := hc
  have hp : 0 < soft (c.x 0) 0 := hi.1.trans' (by norm_num)
  have hq0 : 0 < soft (c.x 1) 0 := by linarith
  have hw0 : 0 < soft (c.x 2) 0 := by linarith
  have hsum (j : Ix) : soft (c.x j) 0 + soft (c.x j) 1 + soft (c.x j) 2 = 1 := by
    simpa only [Fin.sum_univ_three] using (soft_prob (c.x j)).2
  rcases three_cases i with rfl | rfl | rfl <;> rw [Fin.sum_univ_three] <;> simp [uA, profile]
  · field_simp [hp.ne']
    ring
  · field_simp [hq0.ne']
    nlinarith [hsum 1]
  · field_simp [hw0.ne']
    nlinarith [hsum 2]

private theorem w_expect (c : Cycle) (hc : Fits false c) (i : Ix) :
    ∑ a, soft (c.x i) a * wMat c i a = profile false i := by
  obtain ⟨hi, hq, hw⟩ := hc
  have hp : 0 < soft (c.x 0) 2 := hi.2.2.2.2.1.trans' (by norm_num)
  have hq0 : 0 < soft (c.x 1) 0 := by linarith
  have hw0 : 0 < soft (c.x 2) 0 := by linarith
  have hsum (j : Ix) : soft (c.x j) 0 + soft (c.x j) 1 + soft (c.x j) 2 = 1 := by
    simpa only [Fin.sum_univ_three] using (soft_prob (c.x j)).2
  rcases three_cases i with rfl | rfl | rfl <;> rw [Fin.sum_univ_three] <;> simp [wA, profile]
  · field_simp [hp.ne']
    ring
  · field_simp [hq0.ne']
    nlinarith [hsum 1]
  · field_simp [hw0.ne']
    nlinarith [hsum 2]

private theorem u_greedy (c : Cycle) (hc : Fits true c) (i a : Ix) (ha : a ≠ i) :
    uMat c i a + 0.0005 < uMat c i i := by
  obtain ⟨h0, h0', h1, h1', h2, h2'⟩ := u_bounds c hc
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases a with rfl | rfl | rfl <;>
    first | exact (ha rfl).elim | (simp; linarith)

private theorem w_greedy (c : Cycle) (hc : Fits false c) (i a : Ix) (ha : a ≠ i) :
    wMat c i a + 0.0005 < wMat c i i := by
  obtain ⟨h0, h0', h1, h1', h2, h2'⟩ := w_bounds c hc
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases a with rfl | rfl | rfl <;>
    first | exact (ha rfl).elim | (simp; linarith)

private theorem u_inside (c : Cycle) (hc : Fits true c) (a : Ix) :
    Inside (fun i => uMat c i a) := by
  obtain ⟨h0, h0', h1, h1', h2, h2'⟩ := u_bounds c hc
  intro i
  rw [abs_lt]
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases a with rfl | rfl | rfl <;>
    simp [avg, γ] <;> constructor <;> linarith

private theorem w_inside (c : Cycle) (hc : Fits false c) (a : Ix) :
    Inside (fun i => wMat c i a) := by
  obtain ⟨h0, h0', h1, h1', h2, h2'⟩ := w_bounds c hc
  intro i
  rw [abs_lt]
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases a with rfl | rfl | rfl <;>
    simp [avg, γ] <;> constructor <;> linarith

theorem tables_aux (u : Bool) (c : Cycle) (hc : Fits u c) :
    ∃ M : Ix → Vec,
      (∀ i, ∑ a, soft (c.x i) a * M i a = profile u i) ∧
      (∀ i a, a ≠ i → M i a + 0.0005 < M i i) ∧
      (∀ a, Inside (fun i => M i a)) := by
  cases u
  · exact ⟨wMat c, w_expect c hc, w_greedy c hc, w_inside c hc⟩
  · exact ⟨uMat c, u_expect c hc, u_greedy c hc, u_inside c hc⟩

end TableProof

theorem tables (u : Bool) (c : Cycle) (hc : Fits u c) :
    ∃ M : Ix → Vec,
      (∀ i, ∑ a, soft (c.x i) a * M i a = profile u i) ∧
      (∀ i a, a ≠ i → M i a + 0.0005 < M i i) ∧
      (∀ a, Inside (fun i => M i a)) :=
  TableProof.tables_aux u c hc

end
end FrontierRL.CrossEntropy

namespace FrontierRL.CrossEntropy
noncomputable section

private def seed (u : Bool) : Vec :=
  if u then triple 0.141 0.00575 0.85325 else triple 0.000335 0.00012 0.999545

private def startLogits (u : Bool) : Vec :=
  fun a => Real.log (seed u a)

private theorem fin_two_zero : (2 : Ix) ≠ 0 := by decide
private theorem fin_two_one : (2 : Ix) ≠ 1 := by decide

private theorem seed_positive (u : Bool) (a : Ix) : 0 < seed u a := by
  cases u <;> fin_cases a <;> norm_num [seed, triple, fin_two_zero, fin_two_one]

private theorem seed_sum (u : Bool) : ∑ a, seed u a = 1 := by
  rw [Fin.sum_univ_three]
  cases u <;> norm_num [seed, triple, fin_two_zero, fin_two_one]

private theorem soft_start (u : Bool) : soft (startLogits u) = seed u := by
  funext a
  unfold soft startLogits
  simp only [Real.exp_log (seed_positive u _), seed_sum, div_one]

private theorem seed_initial (u : Bool) : Initial u (soft (startLogits u)) := by
  rw [soft_start]
  cases u <;> norm_num [Initial, seed, triple, fin_two_zero, fin_two_one]

private theorem soft_positive (x : Vec) (a : Ix) : 0 < soft x a := by
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

private theorem soft_sum_three (x : Vec) : soft x 0 + soft x 1 + soft x 2 = 1 := by
  have h := (soft_prob x).2
  rwa [Fin.sum_univ_three] at h

private theorem soft_lt_one (x : Vec) (a : Ix) : soft x a < 1 := by
  have h := soft_sum_three x
  have h0 := soft_positive x 0
  have h1 := soft_positive x 1
  have h2 := soft_positive x 2
  fin_cases a
  · change soft x 0 < 1
    linarith
  · change soft x 1 < 1
    linarith
  · change soft x 2 < 1
    linarith

private theorem exp_pow_bound (n : ℕ) : (2 : ℝ)^n ≤ Real.exp (n : ℝ) := by
  have h : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
  gcongr

private theorem start_gaps (u : Bool) :
    0 < startLogits u 0 - startLogits u 1 ∧
    -14 < startLogits u 0 - startLogits u 2 := by
  have h0 : 1 / (2 : ℝ)^14 < seed u 0 := by
    cases u <;> norm_num [seed, triple, fin_two_zero, fin_two_one]
  have h1 : seed u 1 < seed u 0 := by
    cases u <;> norm_num [seed, triple, fin_two_zero, fin_two_one]
  have h2 : seed u 2 < 1 := by
    cases u <;> norm_num [seed, triple, fin_two_zero, fin_two_one]
  have hExp : Real.exp (-14 : ℝ) < seed u 0 := by
    rw [Real.exp_neg]
    have h14 : (2 : ℝ)^14 ≤ Real.exp 14 := by exact_mod_cast exp_pow_bound 14
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < (2 : ℝ)^14) |>.mpr h14).trans_lt (by simpa [one_div] using h0)
  have hLog0 := (Real.lt_log_iff_exp_lt (seed_positive u 0)).2 hExp
  have hLog1 := Real.log_lt_log (seed_positive u 1) h1
  have hLog2 := Real.log_neg (seed_positive u 2) h2
  unfold startLogits at *
  exact ⟨by linarith, by linarith⟩

private theorem soft_ratio (x : Vec) (a b : Ix) :
    soft x a = Real.exp (x a - x b) * soft x b := by
  simp only [soft, Real.exp_sub, ← mul_div_assoc]
  congr 1
  exact (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm

private theorem concentrated (x : Vec) (h1 : 13 < x 0 - x 1) (h2 : 13 < x 0 - x 2) :
    0.999 < soft x 0 := by
  have hExp : (8192 : ℝ) ≤ Real.exp 13 := by
    convert exp_pow_bound 13 using 1; norm_num
  have hE1 : (8192 : ℝ) < Real.exp (x 0 - x 1) := hExp.trans_lt ((Real.exp_lt_exp).2 h1)
  have hE2 : (8192 : ℝ) < Real.exp (x 0 - x 2) := hExp.trans_lt ((Real.exp_lt_exp).2 h2)
  have hP1 := mul_lt_mul_of_pos_right hE1 (soft_positive x 1)
  have hP2 := mul_lt_mul_of_pos_right hE2 (soft_positive x 2)
  rw [← soft_ratio x 0 1] at hP1
  rw [← soft_ratio x 0 2] at hP2
  linarith [soft_sum_three x]

private def firstLogits (u : Bool) : Vec := ce (startLogits u) 0 32

private theorem first_gaps (u : Bool) :
    27 < firstLogits u 0 - firstLogits u 1 ∧
    40 < firstLogits u 0 - firstLogits u 2 := by
  obtain ⟨h1, h2⟩ := start_gaps u
  cases u <;>
    norm_num [firstLogits, ce, soft_start, seed, triple, fin_two_zero, fin_two_one] at * <;>
    constructor <;> linarith

private theorem first_concentrated (u : Bool) : 0.999 < soft (firstLogits u) 0 :=
  concentrated _ (lt_trans (by norm_num) (first_gaps u).1)
    (lt_trans (by norm_num) (first_gaps u).2)

private theorem second_concentrated (u : Bool) (h : ℝ) (hp : 0 < h) (h1 : h < 1) :
    0.999 < soft (ce (firstLogits u) 1 h) 0 := by
  let y := firstLogits u
  have h0 : h * soft y 0 ≤ 1 := calc
    _ ≤ h * 1 := mul_le_mul_of_nonneg_left (soft_lt_one y 0).le hp.le
    _ ≤ 1 := by linarith
  have h1' : h * (1 - soft y 1) ≤ 1 := calc
    _ ≤ h * 1 := mul_le_mul_of_nonneg_left (by linarith [soft_positive y 1]) hp.le
    _ ≤ 1 := by linarith
  have h2 : 0 ≤ h * soft y 2 := mul_nonneg hp.le (soft_positive y 2).le
  apply concentrated
  · simp only [ce, show (0 : Ix) ≠ 1 by decide, if_false, zero_sub, mul_neg]
    change 13 < y 0 + -(h * soft y 0) - (y 1 + h * (1 - soft y 1))
    linarith [(first_gaps u).1]
  · simp only [ce, show (0 : Ix) ≠ 1 by decide, fin_two_one, if_false, zero_sub, mul_neg]
    change 13 < y 0 + -(h * soft y 0) - (y 2 + -(h * soft y 2))
    linarith [(first_gaps u).2]

theorem cycles (u : Bool) : ∃ c : Cycle, Fits u c := by
  let x := startLogits u
  let y := firstLogits u
  let p := soft x
  let q := soft y
  let A := fun h : ℝ => 32 * (1 - p 0) - h * q 0
  let B := fun h : ℝ => -(32 * p 1) + h * (1 - q 1)
  let l := 32 * p 1 / (1 - q 1)
  let f := fun h : ℝ => A h - B h * Real.exp (x 0 - x 1 + A h - B h)
  have hp0 : p 0 < 0.142 := by
    dsimp [p, x]
    rw [soft_start]
    cases u <;> norm_num [seed, triple]
  have hp1 : p 1 < 0.0058 := by
    dsimp [p, x]
    rw [soft_start]
    cases u <;> norm_num [seed, triple]
  have hpp0 : 0 < p 0 := soft_positive x 0
  have hpp1 : 0 < p 1 := soft_positive x 1
  have hq0 : 0 < q 0 := soft_positive y 0
  have hq01 : q 0 < 1 := soft_lt_one y 0
  have hq1 : 0 < q 1 := soft_positive y 1
  have hq11 : q 1 < 0.001 := by
    have hs : q 0 + q 1 + q 2 = 1 := soft_sum_three y
    have h2 : 0 < q 2 := soft_positive y 2
    linarith [first_concentrated u]
  have hden : 0 < 1 - q 1 := by linarith
  have hA : 26 < A 1 ∧ A 1 < 32 := by
    dsimp [A]
    constructor <;> linarith
  have hB : 0.8 < B 1 ∧ B 1 < 1 := by
    dsimp [B]
    constructor <;> linarith
  have hl0 : 0 < l := div_pos (mul_pos (by norm_num) hpp1) hden
  have hl1 : l < 1 := by
    apply (div_lt_iff₀ hden).2
    dsimp [B] at hB
    linarith [hB.1]
  have hlB : B l = 0 := by
    dsimp [B, l]
    rw [div_mul_cancel₀ _ hden.ne']
    ring
  have hAl : 0 < A l := by
    have hh := mul_le_mul_of_nonneg_right hl1.le hq0.le
    dsimp [A] at *
    linarith [hA.1]
  have hfl : 0 < f l := by simpa [f, hlB] using hAl
  have hx01 : 0 < x 0 - x 1 := (start_gaps u).1
  have hExp : (64 : ℝ) < Real.exp (x 0 - x 1 + A 1 - B 1) := by
    have h6 : (64 : ℝ) ≤ Real.exp 6 := by
      convert exp_pow_bound 6 using 1; norm_num
    exact h6.trans_lt ((Real.exp_lt_exp).2 (by linarith [hA.1, hB.2]))
  have hf1 : f 1 < 0 := by
    have hmul := mul_lt_mul_of_pos_left hExp (show 0 < B 1 by linarith [hB.1])
    dsimp only [f]
    linarith [hA.2, hB.1, hmul]
  have hAc : Continuous A := continuous_const.sub (continuous_id.mul continuous_const)
  have hBc : Continuous B := continuous_const.add (continuous_id.mul continuous_const)
  have hfc : Continuous f :=
    hAc.sub (hBc.mul (Real.continuous_exp.comp ((continuous_const.add hAc).sub hBc)))
  have hzmem : (0 : ℝ) ∈ Set.Icc (f 1) (f l) := ⟨hf1.le, hfl.le⟩
  obtain ⟨h, hh, hfzero⟩ := intermediate_value_Icc' hl1.le hfc.continuousOn hzmem
  have hleft : l < h := by
    refine lt_of_le_of_ne hh.1 ?_
    intro he
    rw [← he] at hfzero
    exact hfl.ne' hfzero
  have hright : h < 1 := by
    refine lt_of_le_of_ne hh.2 ?_
    intro he
    rw [he] at hfzero
    exact hf1.ne hfzero
  have hh0 := hl0.trans hleft
  have hAo : 0 < A h := by
    have hm := mul_le_mul_of_nonneg_right hright.le hq0.le
    dsimp [A] at *
    linarith [hA.1]
  have hBo : 0 < B h := by
    have hd := (div_lt_iff₀ hden).1 hleft
    dsimp [B]
    linarith
  let z := ce y 1 h
  have hz0 : z 0 = x 0 + A h := by
    dsimp [z, y, firstLogits, x, A, p, q]
    simp [ce, show (0 : Ix) ≠ 1 by decide]
    ring
  have hz1 : z 1 = x 1 + B h := by
    dsimp [z, y, firstLogits, x, B, p, q]
    simp [ce]
    ring
  have hz2 : z 2 = x 2 - A h - B h := by
    have hsP : p 0 + p 1 + p 2 = 1 := soft_sum_three x
    have hsQ : q 0 + q 1 + q 2 = 1 := soft_sum_three y
    have hy2 : y 2 = x 2 - 32 * p 2 := by
      dsimp [x, y, firstLogits, p]
      simp [ce, fin_two_zero]
      ring
    have hz : z 2 = y 2 - h * q 2 := by
      dsimp [z, q]
      simp [ce, fin_two_one]
      ring
    rw [hz, hy2]
    dsimp [A, B]
    linear_combination -32 * hsP - h * hsQ
  have hAB : A h = B h * Real.exp (z 0 - z 1) := by
    rw [hz0, hz1]
    have hfz : A h = B h * Real.exp (x 0 - x 1 + A h - B h) := sub_eq_zero.mp hfzero
    rw [show x 0 + A h - (x 1 + B h) = x 0 - x 1 + A h - B h by ring]
    exact hfz
  let k := A h / soft z 0
  have hk : 0 < k := div_pos hAo (soft_positive z 0)
  have hk0 : k * soft z 0 = A h := div_mul_cancel₀ _ (soft_positive z 0).ne'
  have hk1 : k * soft z 1 = B h := by
    dsimp [k]
    rw [hAB, soft_ratio z 0 1]
    field_simp [(Real.exp_pos (z 0 - z 1)).ne', (soft_positive z 1).ne']
  have hk2 : k * (1 - soft z 2) = A h + B h := by
    have hs := soft_sum_three z
    linear_combination -k * hs + hk0 + hk1
  have hclose : ce z 2 k = x := by
    funext a
    fin_cases a
    · change ce z 2 k 0 = x 0
      simp only [ce, show (0 : Ix) ≠ 2 by decide, if_false, zero_sub, mul_neg]
      rw [hz0, hk0]
      ring
    · change ce z 2 k 1 = x 1
      simp only [ce, show (1 : Ix) ≠ 2 by decide, if_false, zero_sub, mul_neg]
      rw [hz1, hk1]
      ring
    · change ce z 2 k 2 = x 2
      simp only [ce, if_true]
      rw [hz2, hk2]
      ring
  let c : Cycle :=
    { x := fun i => if i = 0 then x else if i = 1 then y else z
      h := triple 32 h k
      pos := by
        intro i
        fin_cases i
        · norm_num [triple]
        · exact hh0
        · exact hk
      advance := by
        intro i
        fin_cases i
        · change y = ce x 0 32
          rfl
        · change z = ce y 1 h
          rfl
        · change x = ce z 2 k
          exact hclose.symm }
  refine ⟨c, ?_⟩
  change Initial u (soft x) ∧ 0.999 < soft y 0 ∧ 0.999 < soft z 0
  exact ⟨seed_initial u, first_concentrated u, second_concentrated u h hh0 hright⟩

end
end FrontierRL.CrossEntropy
namespace FrontierRL.CrossEntropy
noncomputable section
open Filter
open scoped Topology

def closure : Prop := ∀ u, ∃ c : Cycle, Fits u c
theorem checkedClosure : closure := cycles

def action_values : Prop := ∀ u (c : Cycle), Fits u c → ∃ M, Consistent c u M
theorem checkedValues : action_values := tables

def successor_law : Prop := ∀ z : Vec, Inside z →
  ∃ p : Row, Law p ∧ ∀ t, avg z - γ / 2 + γ * dot p (phaseValue t) = z t
theorem checkedLaw : successor_law := realize_column

def common_game : Prop := ∀ (c : Bool → Cycle) (M : Bool → Ix → Vec),
    (∀ u, Consistent (c u) u (M u)) →
    ∃ (P : Kernel) (r : Policy) (Q : Ix → Policy), Valid P ∧
      (∀ t, Exact P r (phasePolicy c t) (Q t)) ∧
      (∀ t s a, a ≠ label t s → Q t s a + 0.0005 < Q t s (label t s))
theorem checkedGame : common_game := realize_game

def evaluation : Prop := ∀ (P : Kernel), Valid P → ∀ r,
  (∃! Q, Optimal P r Q) ∧ (∀ π, (∀ s, Prob (π s)) → ∃! Q, Exact P r π Q)
theorem checkedEvaluation : evaluation :=
  fun P hp r => ⟨optimal_exists P hp r, exact_exists P hp r⟩

def stability : Prop := ∀ (P : Kernel), Valid P → ∀ r r' π Q Q',
    (∀ s, Prob (π s)) → Exact P r π Q → Exact P r' π Q' →
    (∀ s a, |r s a - r' s a| ≤ 0.000000001) →
    ∀ s a, |Q s a - Q' s a| ≤ 0.00001
theorem checkedStability : stability := exact_close

def uniqueness : Prop := ∀ (P : Kernel) r Q, Optimal P r Q →
    ∃ (r' Q' : Policy), Optimal P r' Q' ∧
      (∀ s, ∃ i, Best (Q' s) i) ∧
      (∀ s a, |r s a - r' s a| ≤ 0.000000001)
theorem checkedOptimum : uniqueness := strict_rewards

def coverage : Prop := ∀ c : Bool → Cycle, 0 < η c ∧
    (∀ n, Law (share c n) ∧ ∀ s, 0 < share c n s) ∧
    (∀ s, Tendsto (fun N => ∑ n ∈ Finset.range N, η c * share c n s) atTop atTop)
theorem checkedCoverage : coverage :=
  fun c => ⟨eta_positive c, rate_weights c, persistent c⟩

def rotation : Prop := ∀ q : Ix → Policy, (∀ t s, Best (q t s) (label t s)) →
  ∀ L : Policy, ¬ Tendsto (fun n => q (clock n)) atTop (𝓝 L)
theorem checkedRotation : rotation := no_limit

-- The scalar step is fixed in time. All three components of the orbit,
-- including the action values, are recomputed in a single fixed game.
def failure : Prop :=
  ∃ (P : Kernel) (r : Policy) (step : ℝ) (d : ℕ → Row) (θ Q : ℕ → Policy)
      (g : ℕ → State → Ix), Experiment P r step d θ Q g ∧
    (∀ n, d (n+3) = d n ∧ θ (n+3) = θ n ∧ Q (n+3) = Q n) ∧
    (∀ n s, g n s = clock n + s.2) ∧
    ∀ L : Policy, ¬ Tendsto Q atTop (𝓝 L)

theorem checkedFailure : failure := by
  choose c hc using (show ∀ u, ∃ c, Fits u c from checkedClosure)
  have scores (u : Bool) : ∃ M, Consistent (c u) u M :=
    checkedValues u (c u) (hc u)
  choose M hm using scores
  obtain ⟨P,r,q,hp,ho,he,hb⟩ := strict_game c M hm
  refine ⟨P,r,η c,share c,fun n => phaseLogits c (clock n),fun n => q (clock n),
    fun n => label (clock n),run_cycle c P r q hp ho he hb,?_,fun _ _ => rfl,
    checkedRotation q hb⟩
  intro n
  have shift : clock (n+3) = clock n := by
    apply Fin.ext
    change (n+3) % 3 = n % 3
    omega
  exact ⟨by funext s; unfold share; rw [shift], congrArg (phaseLogits c) shift,
    congrArg q shift⟩

end
end FrontierRL.CrossEntropy

-- Public target comparisons and axiom reports.
example : FrontierRL.CrossEntropy.closure := FrontierRL.CrossEntropy.checkedClosure
#print axioms FrontierRL.CrossEntropy.checkedClosure
example : FrontierRL.CrossEntropy.action_values := FrontierRL.CrossEntropy.checkedValues
#print axioms FrontierRL.CrossEntropy.checkedValues
example : FrontierRL.CrossEntropy.successor_law := FrontierRL.CrossEntropy.checkedLaw
#print axioms FrontierRL.CrossEntropy.checkedLaw
example : FrontierRL.CrossEntropy.common_game := FrontierRL.CrossEntropy.checkedGame
#print axioms FrontierRL.CrossEntropy.checkedGame
example : FrontierRL.CrossEntropy.evaluation := FrontierRL.CrossEntropy.checkedEvaluation
#print axioms FrontierRL.CrossEntropy.checkedEvaluation
example : FrontierRL.CrossEntropy.stability := FrontierRL.CrossEntropy.checkedStability
#print axioms FrontierRL.CrossEntropy.checkedStability
example : FrontierRL.CrossEntropy.uniqueness := FrontierRL.CrossEntropy.checkedOptimum
#print axioms FrontierRL.CrossEntropy.checkedOptimum
example : FrontierRL.CrossEntropy.coverage := FrontierRL.CrossEntropy.checkedCoverage
#print axioms FrontierRL.CrossEntropy.checkedCoverage
example : FrontierRL.CrossEntropy.rotation := FrontierRL.CrossEntropy.checkedRotation
#print axioms FrontierRL.CrossEntropy.checkedRotation
example : FrontierRL.CrossEntropy.failure := FrontierRL.CrossEntropy.checkedFailure
#print axioms FrontierRL.CrossEntropy.checkedFailure

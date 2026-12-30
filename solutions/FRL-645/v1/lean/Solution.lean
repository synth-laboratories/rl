import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse games and the cost of a rare cell

Every demonstration is a full action profile. A procedure may use every
observation and output a random set of entire reward tables. The test
below uses one cell of a table to distinguish two soft equilibrium laws.

We adapt the elementary logarithmic test of FRL-647 to finite alphabets.
-/

namespace InverseGames
noncomputable section
open Finset
open scoped Classical

variable {X Y : Type} {n d k : ℕ}

def unit (a : ℝ) := 0 ≤ a ∧ a ≤ 1

structure Law (X : Type) [Fintype X] where
  mass : X → ℝ
  pos : ∀ x, 0 < mass x
  total : ∑ x, mass x = 1

variable [Fintype X] [Fintype Y]

def avg (P : Law X) (f : X → ℝ) := ∑ x, P.mass x * f x

def avg_const_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P : Law X) (c : ℝ), avg P (fun _ => c) = c

theorem avg_const : avg_const_stmt := by
  intro X _ P c
  unfold avg
  rw [← sum_mul,P.total,one_mul]

def avg_mono_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P : Law X) {f g : X → ℝ}, (∀ x, f x ≤ g x) → avg P f ≤ avg P g

theorem avg_mono : avg_mono_stmt := by
  intro X _ P f g h
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.pos x).le

def avg_unit_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P : Law X) {f : X → ℝ}, (∀ x, unit (f x)) → unit (avg P f)

theorem avg_unit : avg_unit_stmt := by
  intro X _ P f hf
  exact ⟨(avg_const P 0).symm.le.trans (avg_mono P fun x => (hf x).1),
    (avg_mono P fun x => (hf x).2).trans_eq (avg_const P 1)⟩

def at_zero_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P : Law X) {f : X → ℝ}, (∀ x, 0 ≤ f x) →
    avg P f = 0 → ∀ x, f x = 0

theorem at_zero : at_zero_stmt := by
  intro X _ P f hf he x
  by_contra h
  have hh : 0 < avg P f := by
    unfold avg
    refine sum_pos' (s := univ) (fun i _ => mul_nonneg (P.pos i).le (hf i)) ?_
    exact ⟨x,mem_univ x,mul_pos (P.pos x) (lt_of_le_of_ne (hf x) (Ne.symm h))⟩
  exact hh.ne' he

def pair (P : Law X) (Q : Law Y) : Law (X × Y) where
  mass z := P.mass z.1 * Q.mass z.2
  pos z := mul_pos (P.pos z.1) (Q.pos z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Q.total,mul_one,P.total]

def pair_left_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (P : Law X) (Q : Law Y) (f : X → ℝ),
    avg (pair P Q) (fun z => f z.1) = avg P f

theorem pair_left : pair_left_stmt := by
  intro X Y _ _ P Q f
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [pair,← sum_mul,← mul_sum,Q.total,mul_one]

def pair_right_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (P : Law X) (Q : Law Y) (f : Y → ℝ),
    avg (pair P Q) (fun z => f z.2) = avg Q f

theorem pair_right : pair_right_stmt := by
  intro X Y _ _ P Q f
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [pair,mul_assoc,← mul_sum,← sum_mul,P.total,one_mul]

def divergence (P Q : Law X) :=
  avg P (fun x => Real.log (P.mass x) - Real.log (Q.mass x))

def shared_side_stmt : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (P Q : Law X) (R : Law Y),
    divergence (pair P R) (pair Q R) = divergence P Q

theorem shared_side : shared_side_stmt := by
  intro X Y _ _ P Q R
  unfold divergence
  rw [← pair_left P R]
  apply congrArg (avg (pair P R))
  funext z
  change Real.log (P.mass z.1*R.mass z.2) - Real.log (Q.mass z.1*R.mass z.2) = _
  rw [Real.log_mul (P.pos _).ne' (R.pos _).ne',
    Real.log_mul (Q.pos _).ne' (R.pos _).ne']
  ring

/-! ## A finite-sample test inequality -/

def penalty (a b : ℝ) := a*(Real.log a-Real.log b)-a+b
def ticket (a b r : ℝ) := a*Real.log r - b*(r-1)

def mass_test_stmt : Prop :=
  ∀ {a b r : ℝ}, 0 < a → 0 < b → 0 < r → ticket a b r ≤ penalty a b

theorem mass_test : mass_test_stmt := by
  intro a b r ha hb hr
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb hr) ha)
  rw [Real.log_div (mul_pos hb hr).ne' ha.ne',Real.log_mul hb.ne' hr.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul (b*r/a) 1 a,div_mul_cancel₀ _ ha.ne'] at h₁
  unfold ticket penalty
  linarith only [h₁]

def penalty_nn_stmt : Prop :=
  ∀ {a b : ℝ}, 0 < a → 0 < b → 0 ≤ penalty a b

theorem penalty_nn : penalty_nn_stmt := by
  intro a b ha hb
  simpa [ticket] using (mass_test ha hb zero_lt_one)


def randomized_leaf_stmt : Prop :=
  ∀ {a b r z : ℝ}, 0 < a → 0 < b → 0 < r → unit z →
    ticket (a*z) (b*z) r ≤ penalty a b

theorem randomized_leaf : randomized_leaf_stmt := by
  intro a b r z ha hb hr hz
  have he : ticket (a*z) (b*z) r = ticket a b r*z := by unfold ticket; ring
  rw [he]
  exact (mul_le_mul_of_nonneg_right (mass_test ha hb hr) hz.1).trans
    (mul_le_of_le_one_right (penalty_nn ha hb) hz.2)

def penalty_sum_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P Q : Law X) {a b : ℝ}, 0 < a → 0 < b →
    ∑ x, penalty (a*P.mass x) (b*Q.mass x) = penalty a b + a*divergence P Q

theorem penalty_sum : penalty_sum_stmt := by
  intro X _ P Q a b ha hb
  have h (x : X) :
      penalty (a*P.mass x) (b*Q.mass x) =
        (a*(Real.log a-Real.log b)-a)*P.mass x + b*Q.mass x +
        a*(P.mass x*(Real.log (P.mass x)-Real.log (Q.mass x))) := by
    unfold penalty
    rw [Real.log_mul ha.ne' (P.pos _).ne',Real.log_mul hb.ne' (Q.pos _).ne']
    ring
  simp only [h,sum_add_distrib,← mul_sum,P.total,Q.total,mul_one]
  unfold penalty divergence avg
  ring

def test_step_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P Q : Law X) (f g : X → ℝ) {a b : ℝ} (r t : ℝ),
    0 < a → 0 < b →
    (∀ x, ticket (a*P.mass x*f x) (b*Q.mass x*g x) r ≤
      penalty (a*P.mass x) (b*Q.mass x) + a*P.mass x*t) →
    ticket (a*avg P f) (b*avg Q g) r ≤ penalty a b + a*(divergence P Q+t)

theorem test_step : test_step_stmt := by
  intro X _ P Q f g a b r t ha hb h
  have H := sum_le_sum (s := univ) (fun i _ => h i)
  have left : ∑ x, ticket (a*P.mass x*f x) (b*Q.mass x*g x) r =
      ticket (a*avg P f) (b*avg Q g) r := by
    unfold ticket avg
    simp only [sum_sub_distrib,← sum_mul]
    simp only [mul_assoc,← mul_sum]
  rw [left,sum_add_distrib,penalty_sum P Q ha hb,← sum_mul,← mul_sum,P.total] at H
  linarith only [H]

/-- A tree of observations ending in a finitely randomized output.
The menu of possible outputs can be different at every leaf. -/
inductive Rule (X Z : Type) : ℕ → Type
  | leaf {j : ℕ} (coin : Law (Fin j)) (output : Fin j → Z) : Rule X Z 0
  | read {n : ℕ} (child : X → Rule X Z n) : Rule X Z (n+1)

def chance {Z : Type} (P : Law X) (E : Z → Prop) : {n : ℕ} → Rule X Z n → ℝ
  | _, .leaf coin out => avg coin (fun i => if E (out i) then 1 else 0)
  | _, .read child => avg P (fun x => chance P E (child x))

def event_unit_stmt : Prop :=
  ∀ {X Z : Type} [Fintype X] (P : Law X) (E : Z → Prop) {n} (A : Rule X Z n),
    unit (chance P E A)

theorem event_unit : event_unit_stmt := by
  intro X Z _ P E n A
  induction A with
  | leaf coin out =>
    rw [chance]
    apply avg_unit
    intro i
    split <;> norm_num [unit]
  | read _ ih =>
    rw [chance]
    exact avg_unit P ih

def disjoint_events_stmt : Prop :=
  ∀ {X Z : Type} [Fintype X] (P : Law X) {E F : Z → Prop}, (∀ z, E z → ¬ F z) →
    ∀ {n} (A : Rule X Z n), chance P E A + chance P F A ≤ 1

theorem disjoint_events : disjoint_events_stmt := by
  intro X Z _ P E F h n A
  induction A with
  | leaf coin out =>
    rw [chance,chance]
    apply le_trans _ (avg_const coin 1).le
    unfold avg
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases he : E (out i)
    · simp [he,h _ he]
    simp only [if_neg he,mul_zero,zero_add,mul_one]
    split <;> simp [(coin.pos i).le]
  | read child ih =>
    rw [chance,chance]
    calc
      _ = avg P (fun x => chance P E (child x)+chance P F (child x)) := by
        simp only [avg,mul_add,sum_add_distrib]
      _ ≤ avg P (fun _ => 1) := avg_mono P ih
      _ = _ := avg_const P _

def information_stmt : Prop :=
  ∀ {X Z : Type} [Fintype X] (P Q : Law X) (E : Z → Prop) {r : ℝ}, 0 < r →
    ∀ {n} (A : Rule X Z n) {a b : ℝ}, 0 < a → 0 < b →
    ticket (a*chance P E A) (b*chance Q E A) r ≤ penalty a b + a*(n*divergence P Q)

theorem information : information_stmt := by
  intro X Z _ P Q E r hr n A
  induction A with
  | leaf coin out =>
    intro a b ha hb
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
    exact randomized_leaf ha hb hr (event_unit P E (.leaf coin out))
  | @read n child ih =>
    intro a b ha hb
    have H := test_step P Q (fun x => chance P E (child x)) (fun x => chance Q E (child x))
      r (n*divergence P Q) ha hb fun x => ih x (mul_pos ha (P.pos x)) (mul_pos hb (Q.pos x))
    rw [chance,chance,Nat.cast_succ]
    exact H.trans_eq (by ring)

def testing_stmt : Prop :=
  ∀ {X Z : Type} [Fintype X] (P Q : Law X) (E F : Z → Prop)
    {n} (A : Rule X Z n) {δ : ℝ}, 0 < δ → δ ≤ 1 → (∀ z, E z → ¬ F z) →
    1-δ ≤ chance P E A → 1-δ ≤ chance Q F A →
    (1-δ)*Real.log (1/δ) - 1 ≤ n*divergence P Q

theorem testing : testing_stmt := by
  intro X Z _ P Q E F n A δ hd hd' h he hf
  have hp : 1 ≤ 1/δ := (le_div_iff₀ hd).mpr (by simpa using hd')
  have hq : chance Q E A ≤ δ := by linarith only [hf,disjoint_events Q h A]
  have H := information P Q E (lt_of_lt_of_le zero_lt_one hp) A zero_lt_one zero_lt_one
  simp only [ticket,penalty,Real.log_one,sub_self,one_mul,mul_zero] at H
  have hc := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hp)
  rw [mul_sub δ,mul_one,mul_one_div,div_self hd.ne'] at hc
  linarith only [H,hc,hd,mul_le_mul_of_nonneg_right he (Real.log_nonneg hp)]

/-! ## One low row and d high rows -/

abbrev Act (d : ℕ) := Fin (d+1)
abbrev Side (k d : ℕ) := Fin k → Act d
abbrev Profile (k d : ℕ) := Act d × Side k d
abbrev Agent (k : ℕ) := Option (Fin k)

def normal (d : ℕ) (t v : ℝ) := Real.exp v + d * Real.exp (1/t)
def logits (t v : ℝ) (x : Act d) := if x = 0 then v else 1/t

def normal_pos_stmt : Prop :=
  ∀ (d : ℕ) (t v : ℝ), 0 < normal d t v

theorem normal_pos : normal_pos_stmt := by
  intro d t v
  unfold normal
  positivity

def marginal (d : ℕ) (t v : ℝ) : Law (Act d) where
  mass x := Real.exp (logits t v x)/normal d t v
  pos x := div_pos (Real.exp_pos _) (normal_pos _ _ _)
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,Fin.sum_univ_succ]
    simp only [logits,if_true,Fin.succ_ne_zero,if_false,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    exact div_self (normal_pos d t v).ne'

def log_mass_stmt : Prop :=
  ∀ {d} (t v : ℝ) (x : Act d), Real.log ((marginal d t v).mass x) =
    logits t v x - Real.log (normal d t v)

theorem log_mass : log_mass_stmt := by
  intro d t v x
  change Real.log (Real.exp _ / normal d t v) = _
  rw [Real.log_div (Real.exp_pos _).ne' (normal_pos _ _ _).ne',Real.log_exp]

def atom (d : ℕ) (t : ℝ) := 1 / normal d t 0
def side (k d : ℕ) (t : ℝ) : Law (Side k d) where
  mass y := ∏ i, (marginal d t 0).mass (y i)
  pos y := prod_pos fun i _ => (marginal d t 0).pos (y i)
  total := by
    rw [← Fintype.sum_pow (marginal d t 0).mass k,(marginal d t 0).total,one_pow]

def rare (k d : ℕ) : Side k d := fun _ => 0

def atom_value_stmt : Prop :=
  ∀ (d : ℕ) (t : ℝ), (marginal d t 0).mass 0 = atom d t ∧
    atom d t = 1/(1+d*Real.exp (1/t))

theorem atom_value : atom_value_stmt := by
  intro d t
  simp [marginal,logits,atom,normal]

def rare_probability_stmt : Prop :=
  ∀ (k d : ℕ) (t : ℝ), (side k d t).mass (rare k d) = atom d t ^ k

theorem rare_probability : rare_probability_stmt := by
  intro k d t
  change ∏ _ : Fin k, (marginal d t 0).mass 0 = _
  simp [(atom_value d t).1]

def atom_bounds_stmt : Prop :=
  ∀ {d : ℕ} {t : ℝ}, 0 < d → 0 < t → 0 < atom d t ∧ atom d t ≤ 1 ∧ atom d t ≤ t

theorem atom_bounds : atom_bounds_stmt := by
  intro d t hd ht
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hb := Real.add_one_le_exp (1/t)
  have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (1/t)).le
  rw [(atom_value d t).2]
  have hu : 0 ≤ (d:ℝ)*Real.exp (1/t) := by positivity
  have hv : (0:ℝ) < 1 + d*Real.exp (1/t) := by positivity
  refine ⟨by positivity,(div_le_iff₀ hv).mpr (by linarith only [hu]),(div_le_iff₀ hv).mpr ?_⟩
  have hx : 1/t ≤ 1 + (d:ℝ)*Real.exp (1/t) := by linarith only [hb,he]
  simpa [mul_comm] using (div_le_iff₀ ht).mp hx

def tilt (k d : ℕ) (t u : ℝ) := u * atom d t ^ k / t

def tilt_range_stmt : Prop :=
  ∀ {k d : ℕ} {t u : ℝ}, 0 < k → 0 < d → 0 < t → 0 < u → u ≤ 1/2 →
    0 < tilt k d t u ∧ tilt k d t u ≤ 1/2

theorem tilt_range : tilt_range_stmt := by
  intro k d t u hk hd ht hu hu'
  obtain ⟨ha,hb,hc⟩ := atom_bounds hd ht
  have h : atom d t ^ k ≤ t := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    exact (mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le hb)).trans hc
  unfold tilt
  exact ⟨by positivity,(div_le_iff₀ ht).mpr (mul_le_mul hu' h (by positivity) (by norm_num))⟩

def tilt_cost_stmt : Prop :=
  ∀ (d : ℕ) (t : ℝ) {v : ℝ}, 0 < v → v ≤ 1/2 →
    divergence (marginal d t v) (marginal d t 0) ≤ 2 * atom d t * v^2

def tilt_exact_stmt : Prop :=
  ∀ (d : ℕ) (t v : ℝ),
    divergence (marginal d t v) (marginal d t 0) =
    Real.exp v / normal d t v * v + Real.log (normal d t 0) - Real.log (normal d t v)

theorem tilt_exact : tilt_exact_stmt := by
  intro d t v
  let P := marginal d t v
  let c := Real.log (normal d t 0) - Real.log (normal d t v)
  have h (x : Act d) :
      Real.log (P.mass x) - Real.log ((marginal d t 0).mass x) =
      (if x = 0 then v else 0) + c := by
    unfold P c
    rw [log_mass,log_mass]
    unfold logits
    split <;> ring
  have he : divergence P (marginal d t 0) =
      avg P (fun x => if x = 0 then v else 0) + avg P (fun _ => c) := by
    simp only [divergence,avg,h,mul_add,sum_add_distrib]
  change divergence P (marginal d t 0) = _
  rw [he,avg_const]
  have hs : avg P (fun x => if x = 0 then v else 0) = Real.exp v / normal d t v * v := by
    unfold avg
    simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
    simp [P,marginal,logits]
  rw [hs]
  unfold c
  ring

def exp_small_stmt : Prop :=
  ∀ {v : ℝ}, 0 < v → v ≤ 1/2 → Real.exp v*v+1-Real.exp v ≤ 2*v^2

theorem exp_small : exp_small_stmt := by
  intro v hv hb
  have h := Real.add_one_le_exp v
  have h₀ := Real.add_one_le_exp (-v)
  rw [Real.exp_neg] at h₀
  rw [← one_div] at h₀
  have hp := (le_div_iff₀ (Real.exp_pos v)).mp h₀
  have h₁ : Real.exp v ≤ 1+2*v := by
    have he : (1+2*v)*(1-v) ≥ 1 := by
      nlinarith only [mul_nonneg hv.le (sub_nonneg.mpr hb)]
    apply le_of_mul_le_mul_right _ (show 0 < 1-v by linarith only [hb])
    linarith only [hp,he]
  linarith only [h,mul_le_mul_of_nonneg_right h₁ hv.le]

theorem tilt_cost : tilt_cost_stmt := by
  intro d t v hv hh
  rw [tilt_exact]
  have ha := normal_pos d t v
  have hb := normal_pos d t 0
  have hc : normal d t 0 ≤ normal d t v := by
    unfold normal
    exact add_le_add_right (Real.exp_le_exp.mpr hv.le) _
  have he := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at he
  have hp : Real.exp v / normal d t v * v + normal d t 0 / normal d t v - 1 ≤
      2*v^2 / normal d t v := by
    rw [div_mul_eq_mul_div,← add_div,div_sub_one ha.ne',div_le_div_iff_of_pos_right ha]
    simp only [normal,Real.exp_zero]
    linarith only [exp_small hv hh]
  have hq := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2*v^2 by positivity) hb hc
  have ht : 2*v^2 / normal d t 0 = 2*atom d t*v^2 := by unfold atom; ring
  linarith only [he,hp,hq,ht]

/-! ## The full reward cube and unilateral logit tests -/

abbrev Table (k d : ℕ) := Agent k → Profile k d → ℝ
abbrev RewardSet (k d : ℕ) := Set (Table k d)

def action (i : Agent k) (a : Profile k d) : Act d :=
  match i with
  | none => a.1
  | some j => a.2 j

def replace (i : Agent k) (x : Act d) (a : Profile k d) : Profile k d :=
  match i with
  | none => (x,a.2)
  | some j => (a.1,Function.update a.2 j x)

def source (k d : ℕ) (t v : ℝ) : Law (Profile k d) := pair (marginal d t v) (side k d t)

def playerLaw (d : ℕ) (t v : ℝ) (i : Agent k) : Law (Act d) :=
  match i with
  | none => marginal d t v
  | some _ => marginal d t 0

def pay (t v : ℝ) (R : Table k d) (i : Agent k) (x : Act d) :=
  avg (source k d t v) (fun a => R i (replace i x a))

def cube (R : Table k d) := ∀ i a, unit (R i a)

def feasible (k d : ℕ) (t v : ℝ) : RewardSet k d :=
  {R | cube R ∧ ∀ i, ∃ c : ℝ, ∀ x, pay t v R i x =
    c + t * Real.log ((playerLaw d t v i).mass x)}

def first_pay_stmt : Prop :=
  ∀ {k d} (t v : ℝ) (R : Table k d) (x : Act d),
    pay t v R none x = avg (side k d t) (fun y => R none (x,y))

theorem first_pay : first_pay_stmt := by
  intro k d t v R x
  exact pair_right (marginal d t v) (side k d t) (fun y => R none (x,y))

def move_ok_stmt : Prop :=
  ∀ {k d} (i : Agent k) (x : Act d) (a : Profile k d), action i (replace i x a) = x

theorem move_ok : move_ok_stmt := by
  intro k d i x a
  cases i <;> simp [action,replace]

def ordinary (x : Act d) : ℝ := if x = 0 then 0 else 1

/-- Player zero changes just one low payoff against the least likely profile.
Every other player has a strictly own-action table. -/
def exampleGame (k d : ℕ) (u : ℝ) : Table k d
  | none, a => if a.1 = 0 then (if a.2 = rare k d then u else 0) else 1
  | some j, a => ordinary (action (some j) a)

def example_cube_stmt : Prop :=
  ∀ (k d : ℕ) {u}, unit u → cube (exampleGame k d u)

theorem example_cube : example_cube_stmt := by
  intro k d u hu i a
  cases i
  · simp only [exampleGame]
    split
    · split
      · exact hu
      · norm_num [unit]
    · norm_num [unit]
  · simp only [exampleGame,ordinary]
    split <;> norm_num [unit]

def example_low_stmt : Prop :=
  ∀ (k d : ℕ) (t v u : ℝ),
    pay t v (exampleGame k d u) none 0 = u * atom d t ^ k

theorem example_low : example_low_stmt := by
  intro k d t v u
  rw [first_pay]
  simp only [avg,exampleGame,if_true,mul_ite,mul_zero,sum_ite_eq',mem_univ]
  rw [rare_probability,mul_comm]

def example_high_stmt : Prop :=
  ∀ {d} (k : ℕ) (t v u : ℝ) (x : Act d), x ≠ 0 →
    pay t v (exampleGame k d u) none x = 1

theorem example_high : example_high_stmt := by
  intro d k t v u x h
  rw [first_pay]
  simp only [exampleGame,if_neg h]
  exact avg_const _ _

def example_side_stmt : Prop :=
  ∀ {k d} (t v u : ℝ) (j : Fin k) (x : Act d),
    pay t v (exampleGame k d u) (some j) x = ordinary x

theorem example_side : example_side_stmt := by
  intro k d t v u j x
  simp only [pay,exampleGame,move_ok (some j) x]
  exact avg_const _ _

def soft_value_stmt : Prop :=
  ∀ {d} {t : ℝ} (v : ℝ) (x : Act d), 0 < t →
    t * Real.log (normal d t v) + t * Real.log ((marginal d t v).mass x) =
      if x = 0 then t*v else 1

theorem soft_value : soft_value_stmt := by
  intro d t v x ht
  rw [log_mass,← mul_add,add_comm (Real.log _),sub_add_cancel,logits]
  split
  · rfl
  · field_simp

def rationalizes_stmt : Prop :=
  ∀ (k d : ℕ) {t u : ℝ}, 0 < t → unit u →
    exampleGame k d u ∈ feasible k d t (tilt k d t u)

theorem rationalizes : rationalizes_stmt := by
  intro k d t u ht hu
  let v := tilt k d t u
  refine ⟨example_cube k d hu,?_⟩
  intro i
  cases i with
  | none =>
    refine ⟨t*Real.log (normal d t v),fun x => ?_⟩
    change pay t v (exampleGame k d u) none x =
      t*Real.log (normal d t v) + t*Real.log ((marginal d t v).mass x)
    rw [soft_value v x ht]
    split
    next h =>
      subst x
      rw [example_low]
      unfold v tilt
      field_simp
    next h => exact example_high k t v u x h
  | some j =>
    refine ⟨t*Real.log (normal d t 0),fun x => ?_⟩
    rw [example_side]
    change ordinary x = t*Real.log (normal d t 0) + t*Real.log ((marginal d t 0).mass x)
    rw [soft_value 0 x ht,mul_zero]
    rfl

def baseline_exists_stmt : Prop :=
  ∀ (k d : ℕ) {t : ℝ}, 0 < t → exampleGame k d 0 ∈ feasible k d t 0

theorem baseline_exists : baseline_exists_stmt := by
  intro k d t ht
  simpa [tilt] using rationalizes k d ht (show unit 0 by norm_num [unit])

def forced_zero_stmt : Prop :=
  ∀ {k d} {t : ℝ} {R : Table k d}, 0 < d → 0 < t →
    R ∈ feasible k d t 0 → ∀ y, R none (0,y) = 0

theorem forced_zero : forced_zero_stmt := by
  rintro k d t R hd ht ⟨hc,hr⟩
  obtain ⟨c,hc'⟩ := hr none
  let x : Act d := ⟨1,Nat.succ_lt_succ hd⟩
  have hx : x ≠ 0 := by
    intro h
    have hu := congrArg Fin.val h
    exact Nat.one_ne_zero hu
  have he (a : Act d) : pay t 0 R none a =
      c - t*Real.log (normal d t 0) + (if a = 0 then 0 else 1) := by
    rw [hc']
    change c + t*Real.log ((marginal d t 0).mass a) = _
    have hs := soft_value 0 a ht
    rw [mul_zero] at hs
    linarith only [hs]
  have hq (a : Act d) : unit (pay t 0 R none a) :=
    avg_unit (source k d t 0) (fun b => hc none (replace none a b))
  have h₀ := he 0
  have h₁ := he x
  rw [if_pos rfl] at h₀
  rw [if_neg hx] at h₁
  have h : pay t 0 R none 0 = 0 := by linarith only [h₀,h₁,(hq 0).1,(hq x).2]
  rw [first_pay] at h
  exact at_zero (side k d t) (fun y => (hc none (0,y)).1) h

/-- Mutual sup-norm coverage by closed balls. For the true nonempty
compact inverse sets this is the usual Hausdorff test on compact reports. -/
def near (ε : ℝ) (R S : Table k d) := ∀ i a, |R i a-S i a| ≤ ε
def directed (ε : ℝ) (C D : RewardSet k d) := ∀ R ∈ C, ∃ S ∈ D, near ε R S
def good (ε : ℝ) (C D : RewardSet k d) := directed ε C D ∧ directed ε D C

def separated_stmt : Prop :=
  ∀ {k d} {t u ε : ℝ}, 0 < d → 0 < t → unit u → 2*ε < u →
    ∀ Z : RewardSet k d, good ε (feasible k d t (tilt k d t u)) Z →
      ¬ good ε (feasible k d t 0) Z

theorem separated : separated_stmt := by
  intro k d t u ε hd ht hu he Z h h'
  obtain ⟨R,hR,hr⟩ := h.1 _ (rationalizes k d ht hu)
  obtain ⟨S,hS,hs⟩ := h'.2 _ hR
  have ha := (abs_le.mp (hr none (0,rare k d))).2
  have hb := (abs_le.mp (hs none (0,rare k d))).2
  simp only [exampleGame,if_true] at ha
  rw [forced_zero hd ht hS] at hb
  linarith only [he,ha,hb]

def rare_cell_stmt : Prop :=
  ∀ {k d n : ℕ} {t ε δ : ℝ}, 0 < k → 0 < d → 0 < t →
    0 < ε → ε ≤ 1/8 → 0 < δ → δ ≤ 1 →
    ∀ A : Rule (Profile k d) (RewardSet k d) n,
    1-δ ≤ chance (source k d t 0) (good ε (feasible k d t 0)) A →
    1-δ ≤ chance (source k d t (tilt k d t (4*ε)))
      (good ε (feasible k d t (tilt k d t (4*ε)))) A →
    (1-δ)*Real.log (1/δ)-1 ≤ (n:ℝ) * (32 * atom d t ^ (2*k+1) * ε^2 / t^2)

theorem rare_cell : rare_cell_stmt := by
  intro k d n t ε δ hk hd ht he he' hδ hδ' A hQ hP
  have hu : 0 < 4*ε := by positivity
  have hu' : 4*ε ≤ 1/2 := by linarith only [he']
  let v := tilt k d t (4*ε)
  have h := testing (source k d t v) (source k d t 0)
    (good ε (feasible k d t v)) (good ε (feasible k d t 0)) A hδ hδ'
    (separated hd ht ⟨hu.le,by linarith only [hu']⟩ (by linarith only [he])) hP hQ
  obtain ⟨hv,hv'⟩ := tilt_range hk hd ht hu hu'
  unfold source at h
  rw [shared_side] at h
  refine h.trans (mul_le_mul_of_nonneg_left ((tilt_cost d t hv hv').trans_eq ?_) (Nat.cast_nonneg n))
  unfold tilt
  rw [pow_succ (atom d t) (2*k), mul_comm 2 k, pow_mul]
  ring

/-! ## A deterministic upper estimate for a player's entire inverse -/

def rowUnit (f : X → ℝ) := ∀ x, unit (f x)
def apart (e : ℝ) (f g : X → ℝ) := ∀ x, |f x-g x| ≤ e

def avg_sub_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P : Law X) (f g : X → ℝ),
    avg P (fun x => f x-g x) = avg P f-avg P g

theorem avg_sub : avg_sub_stmt := by
  intro X _ P f g
  simp only [avg,mul_sub,sum_sub_distrib]

def avg_scale_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P : Law X) (c : ℝ) (f : X → ℝ),
    avg P (fun x => c*f x) = c*avg P f

theorem avg_scale : avg_scale_stmt := by
  intro X _ P c f
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

def complement (f : X → ℝ) := fun x => 1-f x

def comp_unit_stmt : Prop :=
  ∀ {X : Type} {f : X → ℝ}, rowUnit f → rowUnit (complement f)

theorem comp_unit : comp_unit_stmt := by
  intro X f h x
  exact ⟨sub_nonneg.mpr (h x).2,sub_le_self _ (h x).1⟩

def comp_avg_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (P : Law X) (f : X → ℝ),
    avg P (complement f) = 1-avg P f

theorem comp_avg : comp_avg_stmt := by
  intro X _ P f
  unfold complement
  rw [avg_sub,avg_const]

def minor (P Q : Law X) (s b : ℝ) :=
  (∀ x, (1-s)*Q.mass x ≤ P.mass x) ∧ (∀ x, b ≤ Q.mass x)

def minor_mean_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {P Q : Law X} {f : X → ℝ} {s b : ℝ},
    minor P Q s b → rowUnit f → (1-s)*avg Q f ≤ avg P f

theorem minor_mean : minor_mean_stmt := by
  intro X _ P Q f s b h hf
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.1 x) (hf x).1

def pay_floor_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {Q : Law X} {f : X → ℝ} {b : ℝ},
    (∀ x, b ≤ Q.mass x) → rowUnit f → ∀ x, b*f x ≤ avg Q f

theorem pay_floor : pay_floor_stmt := by
  intro X _ Q f b h hf x
  have hu := mul_le_mul_of_nonneg_right (h x) (hf x).1
  exact hu.trans (single_le_sum (s := univ) (f := fun i => Q.mass i*f i)
    (fun i _ => mul_nonneg (Q.pos i).le (hf i).1) (mem_univ x))

def adjust_down_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {P Q : Law X} {f : X → ℝ} {v s b a : ℝ},
    minor P Q s b → rowUnit f → 0 ≤ s → 0 < b → 0 ≤ a →
    0 ≤ v → v ≤ avg Q f → avg P f-v ≤ a →
    ∃ g, rowUnit g ∧ avg Q g = v ∧ apart (s+a/b) f g

theorem adjust_down : adjust_down_stmt := by
  intro X _ P Q f v s b a h hf hs hb ha hv hq hp
  let u := avg Q f
  have ht : 0 ≤ s+a/b := by positivity
  rcases lt_or_eq_of_le (hv.trans hq) with hu|hu
  · change 0 < u at hu
    change v ≤ u at hq
    have hw := minor_mean h hf
    change (1-s)*u ≤ _ at hw
    have he : u-v ≤ s*u+a := by linarith only [hw,hp]
    have hvu : v/u ≤ 1 := (div_le_iff₀ hu).mpr (by simpa using hq)
    refine ⟨fun x => v/u*f x,fun x => ⟨mul_nonneg (div_nonneg hv hu.le) (hf x).1,
      (mul_le_of_le_one_left (hf x).1 hvu).trans (hf x).2⟩,?_,?_⟩
    · rw [avg_scale]
      exact div_mul_cancel₀ v hu.ne'
    intro x
    have hf' := hf x
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left hf'.1 hvu))]
    have hm : b*f x ≤ u := pay_floor h.2 hf x
    have h₁ : (u-v)*f x ≤ (s+a/b)*u := by
      have hw' : a*f x ≤ a/b*u := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hb]
        linarith only [mul_le_mul_of_nonneg_left hm ha]
      linarith only [hw',mul_le_mul_of_nonneg_right he hf'.1,
        mul_le_mul_of_nonneg_left hf'.2 (mul_nonneg hs hu.le)]
    have hx : f x - v/u*f x = (u-v)*f x/u := by field_simp
    rw [hx]
    exact (div_le_iff₀ hu).mpr h₁
  · refine ⟨f,hf,by linarith only [hu,hv,hq],?_⟩
    exact fun x => by simpa using ht

def adjust_row_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {P Q : Law X} {f : X → ℝ} {v s b a : ℝ},
    minor P Q s b → rowUnit f → 0 ≤ s → 0 < b → 0 ≤ a →
    unit v → |avg P f-v| ≤ a →
    ∃ g, rowUnit g ∧ avg Q g = v ∧ apart (s+a/b) f g

theorem adjust_row : adjust_row_stmt := by
  intro X _ P Q f v s b a h hf hs hb ha hv he
  obtain ⟨h₀,h₁⟩ := abs_le.mp he
  rcases le_total v (avg Q f) with hq|hq
  · exact adjust_down h hf hs hb ha hv.1 hq h₁
  have hc : 1-v ≤ avg Q (complement f) := by
    rw [comp_avg]
    exact sub_le_sub_left hq 1
  have hd : avg P (complement f) - (1-v) ≤ a := by
    rw [comp_avg]
    linarith only [h₀]
  obtain ⟨g,hg,hm,ha'⟩ :=
    adjust_down h (comp_unit hf) hs hb ha (sub_nonneg.mpr hv.2) hc hd
  refine ⟨complement g,comp_unit hg,?_,?_⟩
  · rw [comp_avg,hm,sub_sub_cancel]
  intro i
  rw [show f i-complement g i = -(complement f i-g i) by unfold complement; ring,abs_neg]
  exact ha' i

def shifts (L : X → ℝ) (c : ℝ) := ∀ x, unit (c+L x)

def shift_fit_stmt : Prop :=
  ∀ {X : Type} {L K : X → ℝ} {c r a : ℝ}, shifts L c → shifts K r → 0 ≤ a →
    apart a L K → ∃ q, shifts K q ∧ |c-q| ≤ a

theorem shift_fit : shift_fit_stmt := by
  intro X L K c r a hc hr ha he
  rcases lt_or_ge r (c-a) with h|h
  · refine ⟨c-a,fun x => ⟨?_,?_⟩,?_⟩
    · linarith only [h,(hr x).1]
    · linarith only [(abs_le.mp (he x)).1,(hc x).2]
    · rw [sub_sub_cancel,abs_of_nonneg ha]
  rcases lt_or_ge (c+a) r with h'|h'
  · refine ⟨c+a,fun x => ⟨?_,?_⟩,?_⟩
    · linarith only [(abs_le.mp (he x)).2,(hc x).1]
    · linarith only [h',(hr x).2]
    · exact abs_le.mpr ⟨by linarith,by linarith only [ha]⟩
  exact ⟨r,hr,abs_le.mpr ⟨by linarith only [h'],by linarith only [h]⟩⟩

/-- L gives the log probabilities of the player's actions in reward units.
The opponent law P need not be presented as a product for this comparison. -/
def inverseRows (P : Law Y) (L : X → ℝ) (R : X → Y → ℝ) :=
  (∀ x, rowUnit (R x)) ∧ ∃ c : ℝ, ∀ x, avg P (R x) = c+L x

def transport_rows_stmt : Prop :=
  ∀ {X Y : Type} [Fintype Y] {P Q : Law Y} {L K : X → ℝ} {s b a : ℝ},
    minor P Q s b → 0 ≤ s → 0 < b → 0 ≤ a → apart a L K → (∃ r, shifts K r) →
    ∀ R, inverseRows P L R → ∃ S, inverseRows Q K S ∧ ∀ x, apart (s+2*a/b) (R x) (S x)

theorem transport_rows : transport_rows_stmt := by
  rintro X Y _ P Q L K s b a h hs hb ha he ⟨r,hr⟩ R ⟨hf,c,hc⟩
  have hc' : shifts L c := by
    intro x
    rw [← hc x]
    exact avg_unit P (hf x)
  obtain ⟨q,hq,hc''⟩ := shift_fit hc' hr ha he
  have hd (x : X) : |avg P (R x)-(q+K x)| ≤ 2*a := by
    rw [hc]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (he x)
    obtain ⟨h₃,h₄⟩ := abs_le.mp hc''
    exact abs_le.mpr ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩
  have H := fun x => adjust_row h (hf x) hs hb (by positivity : 0 ≤ 2*a) (hq x) (hd x)
  let S := fun x => Classical.choose (H x)
  have hS := fun x => Classical.choose_spec (H x)
  exact ⟨S,⟨fun x => (hS x).1,q,fun x => (hS x).2.1⟩,fun x => (hS x).2.2⟩

/-! ## Coarse equilibrium on two binary actions -/

abbrev Toss := Bool × Bool
abbrev Duel := Bool → Toss → ℝ

def signed (t : ℝ) (x : Toss) := if x.1 = x.2 then (1+t)/4 else (1-t)/4
def limited (t : ℝ) := -(1:ℝ)/2 ≤ t ∧ t ≤ 1/2

def floor_mass_stmt : Prop :=
  ∀ {t}, limited t → ∀ z, 1/8 ≤ signed t z

theorem floor_mass : floor_mass_stmt := by
  rintro t ⟨hl,hu⟩ z
  unfold signed
  split <;> linarith

def coins (t : ℝ) (h : limited t) : Law Toss where
  mass := signed t
  pos z := lt_of_lt_of_le (by norm_num) (floor_mass h z)
  total := by
    rw [Fintype.sum_prod_type]
    simp [signed]
    ring

def pinned (i x : Bool) (z : Toss) : Toss :=
  if i then (z.1,x) else (x,z.2)

def even_sides_stmt : Prop :=
  ∀ {t} (h : limited t) (f : Toss → ℝ) (i x : Bool),
    avg (coins t h) (fun z => f (pinned i x z)) =
      (f (pinned i x (false,false)) + f (pinned i x (true,true)))/2

theorem even_sides : even_sides_stmt := by
  intro t h f i x
  unfold avg
  rw [Fintype.sum_prod_type]
  cases i <;> cases x <;> simp [pinned,coins,signed] <;> ring

def coarse (P : Law Toss) : Set Duel :=
  {R | (∀ i z, unit (R i z)) ∧
    ∀ i x, avg P (fun z => R i (pinned i x z)) ≤ avg P (R i)}

def matchReward : Duel := fun i z => if i then 0 else if z.1 = z.2 then 1 else 0

def centered (f : Toss → ℝ) :=
  f (true,true) + f (false,false) - f (true,false) - f (false,true)

def overall_stmt : Prop :=
  ∀ {t} (h : limited t) (f : Toss → ℝ),
    4*avg (coins t h) f =
      f (true,true)+f (false,false)+f (true,false)+f (false,true)+t*centered f

theorem overall : overall_stmt := by
  intro t h f
  unfold avg
  rw [Fintype.sum_prod_type]
  simp [coins,signed,centered]
  ring

def match_ok_stmt : Prop :=
  ∀ {t} (h : limited t), 0 ≤ t → matchReward ∈ coarse (coins t h)

theorem match_ok : match_ok_stmt := by
  intro t h ht
  constructor
  · rintro i ⟨a,b⟩
    cases i <;> cases a <;> cases b <;> norm_num [matchReward,unit]
  intro i x
  rw [even_sides]
  have he := overall h (matchReward i)
  cases i <;> cases x <;> simp [pinned,matchReward,centered] at he ⊢ <;> linarith only [ht,he]

def reversed_sign_stmt : Prop :=
  ∀ {t} {h : limited t} {R : Duel}, t < 0 → R ∈ coarse (coins t h) →
    centered (R false) ≤ 0

theorem reversed_sign : reversed_sign_stmt := by
  intro t h R ht hr
  have h₁ := hr.2 false true
  have h₂ := hr.2 false false
  rw [even_sides] at h₁ h₂
  simp only [pinned,Bool.false_eq_true,if_false] at h₁ h₂
  by_contra! hl
  linarith only [overall h (R false),h₁,h₂,mul_neg_of_neg_of_pos ht hl]

def cover2 (ε : ℝ) (C D : Set Duel) :=
  ∀ R ∈ C, ∃ S ∈ D, ∀ i z, |R i z-S i z| ≤ ε

def fit2 (ε : ℝ) (P : Law Toss) (Z : Set Duel) :=
  cover2 ε (coarse P) Z ∧ cover2 ε Z (coarse P)

def opposite_stmt : Prop :=
  ∀ {p q ε : ℝ} {hp : limited p} {hq : limited q}, 0 < p → q < 0 → ε < 1/4 →
    ∀ Z, fit2 ε (coins p hp) Z → ¬fit2 ε (coins q hq) Z

theorem opposite : opposite_stmt := by
  intro p q ε hp hq hp' hq' he Z h g
  obtain ⟨R,hr,h₁⟩ := h.1 _ (match_ok hp hp'.le)
  obtain ⟨S,hs,h₂⟩ := g.2 R hr
  have ha (x y : Bool) : |matchReward false (x,y)-S false (x,y)| ≤ 2*ε := by
    have hl := abs_sub_le (matchReward false (x,y)) (R false (x,y)) (S false (x,y))
    linarith only [hl,h₁ false (x,y),h₂ false (x,y)]
  have hb := (abs_le.mp (ha true true)).2
  have hc := (abs_le.mp (ha false false)).2
  have hd := (abs_le.mp (ha true false)).1
  have hf := (abs_le.mp (ha false true)).1
  simp only [matchReward,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false] at hb hc hd hf
  have hneg := reversed_sign hq' hs
  unfold centered at hneg
  linarith only [he,hb,hc,hd,hf,hneg]

def sign_cost_stmt : Prop :=
  ∀ {t} (h : limited t) (g : limited (-t)), 0 < t →
    divergence (coins t h) (coins (-t) g) ≤ 4*t^2

theorem sign_cost : sign_cost_stmt := by
  intro t h g ht
  have ha : 0 < (1+t)/4 := by positivity
  have hb : 0 < (1-t)/4 := by linarith only [h.2]
  have hu := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hu
  have hr : ((1+t)/4)/((1-t)/4) ≤ 1+4*t := by
    rw [div_le_iff₀ hb]
    linarith only [mul_nonneg ht.le (sub_nonneg.mpr h.2)]
  have he : divergence (coins t h) (coins (-t) g) =
      t*(Real.log ((1+t)/4) - Real.log ((1-t)/4)) := by
    unfold divergence avg
    rw [Fintype.sum_prod_type]
    simp [coins,signed,← sub_eq_add_neg]
    ring
  rw [he]
  have hd : Real.log ((1+t)/4) - Real.log ((1-t)/4) ≤ 4*t := by
    linarith only [hu,hr]
  linarith only [mul_le_mul_of_nonneg_left hd ht.le]

def sign_test_stmt : Prop :=
  ∀ {t} (h : limited t) (g : limited (-t)) {ε δ : ℝ}, 0 < t → ε < 1/4 →
    0 < δ → δ ≤ 1 → ∀ {n} (A : Rule Toss (Set Duel) n),
    1-δ ≤ chance (coins t h) (fit2 ε (coins t h)) A →
    1-δ ≤ chance (coins (-t) g) (fit2 ε (coins (-t) g)) A →
    (1-δ)*Real.log (1/δ) - 1 ≤ n*(4*t^2)

theorem sign_test : sign_test_stmt := by
  intro t h g ε δ ht he hd hd' n A hp hq
  have H := testing _ _ _ _ A hd hd' (opposite ht (neg_lt_zero.mpr ht) he) hp hq
  exact H.trans (mul_le_mul_of_nonneg_left (sign_cost h g ht) (Nat.cast_nonneg n))

def log_sixteen_stmt : Prop := 2 ≤ Real.log 16

theorem log_sixteen : log_sixteen_stmt := by
  unfold log_sixteen_stmt
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
  norm_num at h ⊢
  linarith only [h]

def coarse_no_bound_stmt : Prop :=
  ∀ {n} (A : Rule Toss (Set Duel) n) {ε : ℝ}, 0 ≤ ε → ε < 1/4 →
    ∃ (t : ℝ) (h : limited t), t ≠ 0 ∧ (∀ z, 1/8 ≤ (coins t h).mass z) ∧
      chance (coins t h) (fit2 ε (coins t h)) A < 15/16

theorem coarse_no_bound : coarse_no_bound_stmt := by
  intro n A ε _ he
  let t : ℝ := 1/(4*(n+1:ℝ))
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have ht : 0 < t := by unfold t; positivity
  have h' : t*(4*((n:ℝ)+1)) = 1 := by
    unfold t
    exact div_mul_cancel₀ _ (by positivity)
  have hs : t ≤ 1/4 := by linarith only [h',mul_nonneg ht.le hn]
  have hp : limited t := ⟨by linarith,by linarith⟩
  have hq : limited (-t) := ⟨by linarith,by linarith⟩
  by_contra! h
  have H := sign_test hp hq ht he (by norm_num : (0:ℝ) < 1/16) (by norm_num) A
    (by rw [show (1:ℝ)-1/16=15/16 by norm_num]; exact h t hp ht.ne' (floor_mass hp))
    (by rw [show (1:ℝ)-1/16=15/16 by norm_num]; exact h (-t) hq (neg_ne_zero.mpr ht.ne') (floor_mass hq))
  norm_num at H
  have hlow : (2:ℝ) ≤ Real.log 16 := log_sixteen
  have hmul : t*(4*((n:ℝ)+1))*t = t := by rw [h',one_mul]
  linarith only [H,hlow,hs,hmul,sq_nonneg t]

end

end InverseGames

-- Public statement comparisons and dependency reports.
example : InverseGames.avg_const_stmt := InverseGames.avg_const
#print axioms InverseGames.avg_const
example : InverseGames.avg_mono_stmt := InverseGames.avg_mono
#print axioms InverseGames.avg_mono
example : InverseGames.avg_unit_stmt := InverseGames.avg_unit
#print axioms InverseGames.avg_unit
example : InverseGames.at_zero_stmt := InverseGames.at_zero
#print axioms InverseGames.at_zero
example : InverseGames.pair_left_stmt := InverseGames.pair_left
#print axioms InverseGames.pair_left
example : InverseGames.pair_right_stmt := InverseGames.pair_right
#print axioms InverseGames.pair_right
example : InverseGames.shared_side_stmt := InverseGames.shared_side
#print axioms InverseGames.shared_side
example : InverseGames.mass_test_stmt := InverseGames.mass_test
#print axioms InverseGames.mass_test
example : InverseGames.penalty_nn_stmt := InverseGames.penalty_nn
#print axioms InverseGames.penalty_nn
example : InverseGames.randomized_leaf_stmt := InverseGames.randomized_leaf
#print axioms InverseGames.randomized_leaf
example : InverseGames.penalty_sum_stmt := InverseGames.penalty_sum
#print axioms InverseGames.penalty_sum
example : InverseGames.test_step_stmt := InverseGames.test_step
#print axioms InverseGames.test_step
example : InverseGames.event_unit_stmt := InverseGames.event_unit
#print axioms InverseGames.event_unit
example : InverseGames.disjoint_events_stmt := InverseGames.disjoint_events
#print axioms InverseGames.disjoint_events
example : InverseGames.information_stmt := InverseGames.information
#print axioms InverseGames.information
example : InverseGames.testing_stmt := InverseGames.testing
#print axioms InverseGames.testing
example : InverseGames.normal_pos_stmt := InverseGames.normal_pos
#print axioms InverseGames.normal_pos
example : InverseGames.log_mass_stmt := InverseGames.log_mass
#print axioms InverseGames.log_mass
example : InverseGames.atom_value_stmt := InverseGames.atom_value
#print axioms InverseGames.atom_value
example : InverseGames.rare_probability_stmt := InverseGames.rare_probability
#print axioms InverseGames.rare_probability
example : InverseGames.atom_bounds_stmt := InverseGames.atom_bounds
#print axioms InverseGames.atom_bounds
example : InverseGames.tilt_range_stmt := InverseGames.tilt_range
#print axioms InverseGames.tilt_range
example : InverseGames.tilt_exact_stmt := InverseGames.tilt_exact
#print axioms InverseGames.tilt_exact
example : InverseGames.exp_small_stmt := InverseGames.exp_small
#print axioms InverseGames.exp_small
example : InverseGames.tilt_cost_stmt := InverseGames.tilt_cost
#print axioms InverseGames.tilt_cost
example : InverseGames.first_pay_stmt := InverseGames.first_pay
#print axioms InverseGames.first_pay
example : InverseGames.move_ok_stmt := InverseGames.move_ok
#print axioms InverseGames.move_ok
example : InverseGames.example_cube_stmt := InverseGames.example_cube
#print axioms InverseGames.example_cube
example : InverseGames.example_low_stmt := InverseGames.example_low
#print axioms InverseGames.example_low
example : InverseGames.example_high_stmt := InverseGames.example_high
#print axioms InverseGames.example_high
example : InverseGames.example_side_stmt := InverseGames.example_side
#print axioms InverseGames.example_side
example : InverseGames.soft_value_stmt := InverseGames.soft_value
#print axioms InverseGames.soft_value
example : InverseGames.rationalizes_stmt := InverseGames.rationalizes
#print axioms InverseGames.rationalizes
example : InverseGames.baseline_exists_stmt := InverseGames.baseline_exists
#print axioms InverseGames.baseline_exists
example : InverseGames.forced_zero_stmt := InverseGames.forced_zero
#print axioms InverseGames.forced_zero
example : InverseGames.separated_stmt := InverseGames.separated
#print axioms InverseGames.separated
example : InverseGames.rare_cell_stmt := InverseGames.rare_cell
#print axioms InverseGames.rare_cell
example : InverseGames.avg_sub_stmt := InverseGames.avg_sub
#print axioms InverseGames.avg_sub
example : InverseGames.avg_scale_stmt := InverseGames.avg_scale
#print axioms InverseGames.avg_scale
example : InverseGames.comp_unit_stmt := InverseGames.comp_unit
#print axioms InverseGames.comp_unit
example : InverseGames.comp_avg_stmt := InverseGames.comp_avg
#print axioms InverseGames.comp_avg
example : InverseGames.minor_mean_stmt := InverseGames.minor_mean
#print axioms InverseGames.minor_mean
example : InverseGames.pay_floor_stmt := InverseGames.pay_floor
#print axioms InverseGames.pay_floor
example : InverseGames.adjust_down_stmt := InverseGames.adjust_down
#print axioms InverseGames.adjust_down
example : InverseGames.adjust_row_stmt := InverseGames.adjust_row
#print axioms InverseGames.adjust_row
example : InverseGames.shift_fit_stmt := InverseGames.shift_fit
#print axioms InverseGames.shift_fit
example : InverseGames.transport_rows_stmt := InverseGames.transport_rows
#print axioms InverseGames.transport_rows
example : InverseGames.floor_mass_stmt := InverseGames.floor_mass
#print axioms InverseGames.floor_mass
example : InverseGames.even_sides_stmt := InverseGames.even_sides
#print axioms InverseGames.even_sides
example : InverseGames.overall_stmt := InverseGames.overall
#print axioms InverseGames.overall
example : InverseGames.match_ok_stmt := InverseGames.match_ok
#print axioms InverseGames.match_ok
example : InverseGames.reversed_sign_stmt := InverseGames.reversed_sign
#print axioms InverseGames.reversed_sign
example : InverseGames.opposite_stmt := InverseGames.opposite
#print axioms InverseGames.opposite
example : InverseGames.sign_cost_stmt := InverseGames.sign_cost
#print axioms InverseGames.sign_cost
example : InverseGames.sign_test_stmt := InverseGames.sign_test
#print axioms InverseGames.sign_test
example : InverseGames.log_sixteen_stmt := InverseGames.log_sixteen
#print axioms InverseGames.log_sixteen
example : InverseGames.coarse_no_bound_stmt := InverseGames.coarse_no_bound
#print axioms InverseGames.coarse_no_bound

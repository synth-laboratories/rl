import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.Warm494

noncomputable section

open Finset

-- A state is a live branch or the absorbing dead state.
-- The same index type names a specialist for each branch, plus the expert.
abbrev Branch (n : ℕ) := Fin (4 * n)
abbrev State (n : ℕ) := Option (Branch n)
abbrev Pool (n : ℕ) := Finset (State n)

variable {n : ℕ}

-- False is safe. Only the specialist for the current live branch fails.
def act (p s : State n) : Bool :=
  if s = none then false else decide (p = s)

def nextState (s : State n) (a : Bool) : State n :=
  if a then none else s

-- We first count unit rewards, then divide by the length of the episode.
def gain (s : State n) (a : Bool) : ℝ :=
  if s = none ∨ a = true then 0 else 1

def filterAt (P : Pool n) (s : State n) : Pool n :=
  P.filter fun p => act p s = act none s

def banned (off : Fin n → Branch n) (ask : Fin n → State n) (t : ℕ) : Pool n :=
  ((univ.image (fun u => some (off u))) ∪
    ((univ.filter fun u => u.val < t).image ask)).erase none

def pool (off : Fin n → Branch n) (ask : Fin n → State n) (t : ℕ) : Pool n :=
  univ \ banned off ask t

def active (P : Pool n) : Finset (Branch n) :=
  univ.filter fun i => some i ∈ P

def safe (P : Pool n) (s : State n) : ℝ :=
  ((filterAt P s).card : ℝ) / P.card

-- With independent draws at each decision, the continuation uses the same P.
def units (P : Pool n) : ℕ → State n → ℝ
  | 0, _ => 0
  | k + 1, s =>
    safe P s * (gain s false + units P k (nextState s false)) +
    (1 - safe P s) * (gain s true + units P k (nextState s true))

def score (P : Pool n) : ℝ :=
  (∑ i : Branch n, units P (8 * n) (some i)) / ((4 * n : ℝ) * (8 * n : ℝ))

def output (off : Fin n → Branch n) (ask : Fin n → State n) : ℝ :=
  (∑ u : Fin n, score (pool off ask u.val)) / n

def bound (C : ℝ) (n : ℕ) : ℝ :=
  C * Real.log ((4 * (n : ℝ) + 1) / (1 / 2)) / n

end

end FrontierRL.Warm494
namespace FrontierRL.Warm494

noncomputable section

open Finset

variable {n : ℕ}

theorem expertSafe (s : State n) : act none s = false := by
  cases s <;> simp [act]

theorem distinctPolicies : Function.Injective (@act n) := by
  intro p q h
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some j =>
      have h' := congrFun h (some j)
      simp [act] at h'
  | some i =>
    have h' := congrFun h (some i)
    simp [act] at h'
    exact h'.symm

theorem liveFilter (P : Pool n) (i : Branch n) :
    filterAt P (some i) = P.erase (some i) := by
  ext p
  simp [filterAt, act, and_comm]

theorem deadFilter (P : Pool n) : filterAt P none = P := by
  ext p
  simp [filterAt, act]

theorem memberPool (off : Fin n → Branch n) (ask : Fin n → State n) (t : ℕ)
    (p : State n) :
    p ∈ pool off ask t ↔
      (∀ u, act p (some (off u)) = false) ∧
      (∀ u, u.val < t → act p (ask u) = false) := by
  cases p with
  | none => simp [pool, banned, expertSafe]
  | some i =>
    have iffBad (s : State n) : act (some i) s = false ↔ s ≠ some i := by
      cases s <;> simp [act, ne_comm]
    simp only [iffBad]
    simp [pool, banned, not_or, ne_eq]

theorem warmStart (off : Fin n → Branch n) (ask : Fin n → State n) :
    pool off ask 0 =
      univ.filter (fun p => ∀ u, act p (some (off u)) = false) := by
  ext p
  simp [memberPool]

theorem update (off : Fin n → Branch n) (ask : Fin n → State n) (t : Fin n) :
    pool off ask (t.val + 1) = filterAt (pool off ask t.val) (ask t) := by
  ext p
  simp only [filterAt, mem_filter, memberPool, expertSafe]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨a, fun u h => b u (by omega)⟩, b t (by omega)⟩
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a, fun u h => ?_⟩
    by_cases h' : u.val < t.val
    · exact b u h'
    · have he : u = t := Fin.ext (by omega)
      exact he ▸ c

theorem keepExpert (off : Fin n → Branch n) (ask : Fin n → State n) (t : ℕ) :
    none ∈ pool off ask t := by
  simp [memberPool, expertSafe]

theorem countPool (P : Pool n) (hp : none ∈ P) :
    P.card = (active P).card + 1 := by
  have h : P = insert none ((active P).image some) := by
    ext p
    cases p <;> simp [active, hp]
  calc
    P.card = (insert none ((active P).image some)).card := congrArg Finset.card h
    _ = _ := by rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)]

theorem sizeClass : Fintype.card (State n) = 4 * n + 1 := by
  simp [State, Branch]

theorem manyActive (off : Fin n → Branch n) (ask : Fin n → State n) (t : ℕ) :
    2 * n ≤ (active (pool off ask t)).card := by
  have hb : (banned off ask t).card ≤ 2 * n := by
    refine le_trans card_erase_le (le_trans (card_union_le _ _) ?_)
    refine le_trans (Nat.add_le_add card_image_le card_image_le) ?_
    have hc := card_le_univ (univ.filter fun u : Fin n => u.val < t)
    simp only [card_univ, Fintype.card_fin] at *
    omega
  have hp := countPool _ (keepExpert off ask t)
  have hk : (pool off ask t).card = 4 * n + 1 - (banned off ask t).card := by
    rw [pool, card_sdiff_of_subset (subset_univ _), card_univ, sizeClass]
  omega

end

end FrontierRL.Warm494
namespace FrontierRL.Warm494

noncomputable section

open Finset

variable {n : ℕ}

-- Weight before an interactive update and its unnormalized log-loss update.
def weight (P : Pool n) (p : State n) : ℝ := if p ∈ P then 1 / P.card else 0

def scaled (P : Pool n) (s p : State n) : ℝ :=
  weight P p * (if act p s = act none s then (1 : ℝ) else 0)

theorem scaledValue (P : Pool n) (s p : State n) :
    scaled P s p = if p ∈ filterAt P s then 1 / (P.card : ℝ) else 0 := by
  by_cases h : p ∈ P <;> by_cases a : act p s = act none s <;>
    simp [scaled, weight, filterAt, h, a]

theorem scaledTotal (P : Pool n) (s : State n) :
    (∑ p : State n, scaled P s p) = safe P s := by
  simp_rw [scaledValue]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, safe, mul_one_div]

theorem weightsNormalized (P : Pool n) (hp : none ∈ P) :
    (∑ p : State n, weight P p) = 1 := by
  have h : 0 < P.card := card_pos.mpr ⟨_,hp⟩
  unfold weight
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div, div_self (by positivity)]

theorem reweight (P : Pool n) (s p : State n) (hp : none ∈ P) :
    0 < (∑ j : State n, scaled P s j) ∧
    scaled P s p / (∑ j : State n, scaled P s j) = weight (filterAt P s) p := by
  have h : 0 < P.card := card_pos.mpr ⟨_,hp⟩
  have h' : 0 < (filterAt P s).card := card_pos.mpr ⟨none,by simp [filterAt,hp]⟩
  rw [scaledTotal, scaledValue, safe, weight]
  refine ⟨by positivity, ?_⟩
  by_cases a : p ∈ filterAt P s
  · rw [if_pos a, if_pos a]
    field_simp
  · simp [a]

theorem matchMass (P : Pool n) (s : State n) :
    (∑ p : State n, weight P p * (if act p s = false then (1 : ℝ) else 0)) =
      safe P s := by
  simpa only [scaled, expertSafe] using scaledTotal P s

end

end FrontierRL.Warm494
namespace FrontierRL.Warm494

noncomputable section

open Finset

variable {n : ℕ}

theorem deadZero (P : Pool n) (k : ℕ) : units P k none = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [units, nextState, gain, ih]

theorem liveStep (P : Pool n) (i : Branch n) (k : ℕ) :
    units P (k + 1) (some i) = safe P (some i) * (1 + units P k (some i)) := by
  simp [units, nextState, gain, deadZero]

theorem activeSafe (P : Pool n) (i : Branch n) (hi : some i ∈ P) :
    safe P (some i) = ((P.card : ℝ) - 1) / P.card := by
  have h : 1 ≤ P.card := card_pos.mpr ⟨_,hi⟩
  rw [safe, liveFilter, card_erase_of_mem hi, Nat.cast_sub h, Nat.cast_one]

theorem inactiveSafe (P : Pool n) (i : Branch n) (hi : some i ∉ P) (hp : none ∈ P) :
    safe P (some i) = 1 := by
  have h : 0 < P.card := card_pos.mpr ⟨_,hp⟩
  rw [safe, liveFilter, erase_eq_of_notMem hi, div_self (by positivity)]

theorem activeUnits (P : Pool n) (i : Branch n) (hi : some i ∈ P) (k : ℕ) :
    units P k (some i) ≤ (P.card : ℝ) - 1 := by
  have h : 1 ≤ P.card := card_pos.mpr ⟨_,hi⟩
  have h' : 1 ≤ (P.card : ℝ) := by exact_mod_cast h
  have pos : 0 < (P.card : ℝ) := by linarith
  induction k with
  | zero => simpa [units] using sub_nonneg.mpr h'
  | succ k ih =>
    rw [liveStep, activeSafe _ _ hi, div_mul_eq_mul_div, div_le_iff₀ pos]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem inactiveUnits (P : Pool n) (i : Branch n) (hi : some i ∉ P) (hp : none ∈ P)
    (k : ℕ) : units P k (some i) = k := by
  induction k with
  | zero => simp [units]
  | succ k ih => rw [liveStep, inactiveSafe _ _ hi hp, ih, one_mul, Nat.cast_succ, add_comm]

theorem branchBound (P : Pool n) (hp : none ∈ P) (i : Branch n) :
    units P (8 * n) (some i) ≤
      8 * (n : ℝ) - (if i ∈ active P then 4 * (n : ℝ) else 0) := by
  by_cases hi : some i ∈ P
  · have hs : P.card ≤ 4 * n + 1 := by simpa only [sizeClass] using card_le_univ P
    have h' : (P.card : ℝ) ≤ 4 * (n : ℝ) + 1 := by exact_mod_cast hs
    have h := activeUnits P i hi (8 * n)
    simp only [active, mem_filter, mem_univ, true_and, if_pos hi]
    linarith
  · simp [inactiveUnits P i hi hp, active, hi]

theorem expertScore (hn : 0 < n) : score ({none} : Pool n) = 1 := by
  have h (i : Branch n) : units {none} (8 * n) (some i) = 8 * (n : ℝ) := by
    rw [inactiveUnits _ _ (by simp) (by simp)]
    norm_num
  unfold score
  simp_rw [h]
  rw [sum_const, nsmul_eq_mul, card_univ]
  simp only [Branch, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  exact div_self (by positivity)

theorem smallScore (hn : 0 < n) (P : Pool n) (hp : none ∈ P)
    (hm : 2 * n ≤ (active P).card) : score P ≤ 3 / 4 := by
  have hm' : 2 * (n : ℝ) ≤ ((active P).card : ℝ) := by exact_mod_cast hm
  have hp' := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 4 * (n : ℝ) by positivity)
  have h := sum_le_sum (s := univ) (fun i _ => branchBound P hp i)
  rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ] at h
  simp only [nsmul_eq_mul, Branch, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [score, div_le_iff₀ (by positivity)]
  linarith

theorem uniformGap (hn : 0 < n) (off : Fin n → Branch n) (ask : Fin n → State n) :
    (1 : ℝ) / 4 ≤ score ({none} : Pool n) - output off ask := by
  have h := sum_le_sum (s := univ) (fun t : Fin n => fun _ =>
    smallScore hn _ (keepExpert off ask t.val) (manyActive off ask t.val))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hb : output off ask ≤ 3 / 4 := by
    rw [output, div_le_iff₀ (by positivity), mul_comm ((3 : ℝ) / 4)]
    exact h
  rw [expertScore hn]
  linarith

end

end FrontierRL.Warm494
namespace FrontierRL.Warm494

noncomputable section

open Finset

variable {n : ℕ}

-- Draw a single policy for the entire deployment episode, with no new data.
def committed (P : Pool n) : ℝ := (∑ p ∈ P, score ({p} : Pool n)) / P.card

def committedOutput (off : Fin n → Branch n) (ask : Fin n → State n) : ℝ :=
  (∑ u : Fin n, committed (pool off ask u.val)) / n

theorem oneSpecialist (i j : Branch n) (k : ℕ) :
    units {some i} k (some j) = (k : ℝ) - (if j = i then (k : ℝ) else 0) := by
  induction k with
  | zero => simp [units]
  | succ k ih =>
    by_cases h : j = i
    · subst j
      simp [liveStep, safe, liveFilter]
    · rw [liveStep, ih]
      simp [safe, liveFilter, erase_eq_of_notMem, h, add_comm]

theorem specialistScore (hn : 0 < n) (i : Branch n) :
    score {some i} = 1 - 1 / (4 * (n : ℝ)) := by
  unfold score
  simp_rw [oneSpecialist]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  simp only [sum_ite_eq', mem_univ, if_true, Branch, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp

theorem everyCommitment (hn : 0 < n) (P : Pool n) (hp : none ∈ P) :
    1 - 1 / (4 * (n : ℝ)) ≤ committed P := by
  have h (p : State n) (_ : p ∈ P) : 1 - 1 / (4 * (n : ℝ)) ≤ score {p} := by
    cases p with
    | none => rw [expertScore hn]; exact sub_le_self _ (by positivity)
    | some i => exact (specialistScore hn i).ge
  have hc : 0 < P.card := card_pos.mpr ⟨_,hp⟩
  have hs := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at hs
  rw [committed, le_div_iff₀ (by positivity), mul_comm]
  exact hs

theorem smallCommittedGap (hn : 0 < n) (off : Fin n → Branch n) (ask : Fin n → State n) :
    score ({none} : Pool n) - committedOutput off ask ≤ 1 / (4 * (n : ℝ)) := by
  have h := sum_le_sum (s := univ) (fun t : Fin n => fun _ =>
    everyCommitment hn _ (keepExpert off ask t.val))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hb : 1 - 1 / (4 * (n : ℝ)) ≤ committedOutput off ask := by
    rw [committedOutput, le_div_iff₀ (by positivity), mul_comm]
    exact h
  rw [expertScore hn]
  linarith

end

end FrontierRL.Warm494
namespace FrontierRL.Warm494

noncomputable section

open Finset

variable {n : ℕ}

-- An explicit choice n = k² gives a strict violation at confidence 1/2.
theorem squareBound (C : ℝ) (hc : 0 ≤ C) (k : ℕ) (hk : 32 * C < k) :
    bound C (k ^ 2) < 1 / 4 := by
  have h0 : 0 < (k : ℝ) := by linarith
  have h1 : 1 ≤ (k : ℝ) := by
    have hk' : 0 < k := by exact_mod_cast h0
    exact_mod_cast Nat.succ_le_of_lt hk'
  have logBound : Real.log ((4 * (k : ℝ)^2 + 1) / (1 / 2)) ≤ 8 * k := by
    calc
      _ ≤ Real.log ((4 * (k : ℝ))^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ ≤ _ := by
        rw [Real.log_pow]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (show 0 < 4 * (k : ℝ) by positivity)]
  unfold bound
  rw [Nat.cast_pow, div_lt_iff₀ (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left logBound hc) ?_
  nlinarith [mul_lt_mul_of_pos_right hk h0]

theorem violation (C : ℝ) (hc : 0 ≤ C) (k : ℕ) (hk : 32 * C < k)
    (off : Fin (k ^ 2) → Branch (k ^ 2)) (ask : Fin (k ^ 2) → State (k ^ 2)) :
    bound C (k ^ 2) < score ({none} : Pool (k ^ 2)) - output off ask := by
  have h : 0 < (k : ℝ) := by linarith
  have h' : 0 < k := by exact_mod_cast h
  exact (squareBound C hc k hk).trans_le (uniformGap (by positivity) off ask)

theorem arbitrarilyLarge (C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ m : ℕ, 0 < m ∧ N ≤ m ∧ ∀ (off : Fin m → Branch m) (ask : Fin m → State m),
      bound C m < score ({none} : Pool m) - output off ask := by
  obtain ⟨k,h⟩ := exists_nat_gt (32 * C + N)
  have hk : 32 * C < k := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hl : N < k := by
    have : (N : ℝ) < k := by linarith
    exact_mod_cast this
  exact ⟨k ^ 2, by nlinarith, by nlinarith, violation C hc k hk⟩

end

end FrontierRL.Warm494
namespace FrontierRL.Warm494.Certificate

open Finset

def instanceSize : Prop :=
  ∀ n : ℕ, Fintype.card (State n) = 4 * n + 1 ∧ Function.Injective (@act n) ∧
    ∀ s : State n, act none s = false

theorem checkedInstance : instanceSize :=
  fun _ => ⟨sizeClass, distinctPolicies, expertSafe⟩

def initialization : Prop :=
  ∀ {n : ℕ} (off : Fin n → Branch n) (ask : Fin n → State n),
    pool off ask 0 = univ.filter (fun p => ∀ u, act p (some (off u)) = false)

theorem checkedInitialization : initialization := warmStart

def likelihood : Prop :=
  ∀ {n : ℕ} (P : Pool n) (s p : State n), none ∈ P →
    (∑ j : State n, weight P j) = 1 ∧
    0 < (∑ j : State n, scaled P s j) ∧
    scaled P s p / (∑ j : State n, scaled P s j) = weight (filterAt P s) p

theorem checkedLikelihood : likelihood :=
  fun P s p hp => ⟨weightsNormalized P hp, reweight P s p hp⟩

def onlineStep : Prop :=
  ∀ {n : ℕ} (off : Fin n → Branch n) (ask : Fin n → State n) (u : Fin n),
    pool off ask (u.val + 1) = filterAt (pool off ask u.val) (ask u)

theorem checkedOnlineStep : onlineStep := update

def survivors : Prop :=
  ∀ {n : ℕ} (off : Fin n → Branch n) (ask : Fin n → State n) (t : ℕ),
    none ∈ pool off ask t ∧ 2 * n ≤ (active (pool off ask t)).card

theorem checkedSurvivors : survivors :=
  fun off ask t => ⟨keepExpert off ask t, manyActive off ask t⟩

def stepValue : Prop :=
  ∀ {n : ℕ} (P : Pool n) (i : Branch n) (k : ℕ),
    (∑ p : State n, weight P p * (if act p (some i) = false then (1 : ℝ) else 0)) =
      safe P (some i) ∧
    units P k none = 0 ∧
    units P (k + 1) (some i) = safe P (some i) * (1 + units P k (some i)) ∧
    (some i ∈ P → units P k (some i) ≤ (P.card : ℝ) - 1)

theorem checkedStepValue : stepValue :=
  fun P i k => ⟨matchMass P _, deadZero P k, liveStep P i k, fun h => activeUnits P i h k⟩

def regret : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (off : Fin n → Branch n) (ask : Fin n → State n),
    score ({none} : Pool n) = 1 ∧
    (1 : ℝ) / 4 ≤ score ({none} : Pool n) - output off ask

theorem checkedRegret : regret :=
  fun hn off ask => ⟨expertScore hn, uniformGap hn off ask⟩

def control : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (off : Fin n → Branch n) (ask : Fin n → State n),
    score ({none} : Pool n) - committedOutput off ask ≤ 1 / (4 * (n : ℝ))

theorem checkedControl : control := smallCommittedGap

def explicitScale : Prop :=
  ∀ (C : ℝ), 0 ≤ C → ∀ k : ℕ, 32 * C < k → bound C (k ^ 2) < 1 / 4

theorem checkedScale : explicitScale := squareBound

def counterexample : Prop :=
  ∀ (C : ℝ), 0 ≤ C → ∀ N : ℕ,
    ∃ m : ℕ, 0 < m ∧ N ≤ m ∧ ∀ (off : Fin m → Branch m) (ask : Fin m → State m),
      bound C m < score ({none} : Pool m) - output off ask

theorem checkedCounterexample : counterexample := arbitrarilyLarge

end FrontierRL.Warm494.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Warm494.Certificate.instanceSize := FrontierRL.Warm494.Certificate.checkedInstance
#print axioms FrontierRL.Warm494.Certificate.checkedInstance
example : FrontierRL.Warm494.Certificate.initialization := FrontierRL.Warm494.Certificate.checkedInitialization
#print axioms FrontierRL.Warm494.Certificate.checkedInitialization
example : FrontierRL.Warm494.Certificate.likelihood := FrontierRL.Warm494.Certificate.checkedLikelihood
#print axioms FrontierRL.Warm494.Certificate.checkedLikelihood
example : FrontierRL.Warm494.Certificate.onlineStep := FrontierRL.Warm494.Certificate.checkedOnlineStep
#print axioms FrontierRL.Warm494.Certificate.checkedOnlineStep
example : FrontierRL.Warm494.Certificate.survivors := FrontierRL.Warm494.Certificate.checkedSurvivors
#print axioms FrontierRL.Warm494.Certificate.checkedSurvivors
example : FrontierRL.Warm494.Certificate.stepValue := FrontierRL.Warm494.Certificate.checkedStepValue
#print axioms FrontierRL.Warm494.Certificate.checkedStepValue
example : FrontierRL.Warm494.Certificate.regret := FrontierRL.Warm494.Certificate.checkedRegret
#print axioms FrontierRL.Warm494.Certificate.checkedRegret
example : FrontierRL.Warm494.Certificate.control := FrontierRL.Warm494.Certificate.checkedControl
#print axioms FrontierRL.Warm494.Certificate.checkedControl
example : FrontierRL.Warm494.Certificate.explicitScale := FrontierRL.Warm494.Certificate.checkedScale
#print axioms FrontierRL.Warm494.Certificate.checkedScale
example : FrontierRL.Warm494.Certificate.counterexample := FrontierRL.Warm494.Certificate.checkedCounterexample
#print axioms FrontierRL.Warm494.Certificate.checkedCounterexample

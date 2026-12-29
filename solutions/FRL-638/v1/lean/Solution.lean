import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information and incentives in a population game

The first part proves a deviation inequality for a finite probability
space with a finite family of observation times. The observations and
branch may be dependent. Each effort in the correlation term must use
a cell of the appropriate observation partition. The signed masses
of those cells measure the value of early information.

The inputs include the identities for the value processes and a centered
residual. Deriving them for a Brownian game uses stochastic calculus.
That derivation and the limit construction are in the manuscript.
-/

namespace FlowGames
open Finset
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ

def avg {n} (p f : Vec n) : ℝ := ∑ i, p i * f i

structure Experiment (n k b : ℕ) where
  weight : Vec n
  direction : Vec n
  own : Vec n
  population : Vec n
  earlyReward : Vec n
  lateReward : Vec n
  midpoint : Vec n
  contrast : Vec n
  earlyLoss : Vec n
  lateLoss : Vec n
  firstNoise : Vec n
  secondNoise : Vec n
  heatNoise : Vec n
  read : Fin k → Fin n → Fin b
  choice : Fin k → Fin b → ℝ

variable {n k b : ℕ}

def signedMass (e : Experiment n k b) (t : Fin k) (r : Fin b) :=
  ∑ i, if e.read t i = r then e.weight i * e.direction i else 0

def prediction (e : Experiment n k b) :=
  ∑ t, ∑ r, |signedMass e t r|

def work (e : Experiment n k b) (i : Fin n) :=
  ∑ t, e.choice t (e.read t i)

def residual (e : Experiment n k b) (i : Fin n) :=
  e.firstNoise i + e.secondNoise i + e.direction i * e.heatNoise i

def loss (e : Experiment n k b) (i : Fin n) :=
  e.earlyLoss i + e.lateLoss i

def realized (e : Experiment n k b) (K : ℝ) (i : Fin n) :=
  e.earlyReward i + e.lateReward i + K * e.own i * e.population i

def adjustment (e : Experiment n k b) (K z : ℝ) (i : Fin n) :=
  K * e.own i * (e.population i - e.direction i * z)

def value (e : Experiment n k b) (K : ℝ) := avg e.weight (realized e K)

def meanLoss (e : Experiment n k b) := avg e.weight (loss e)

def discrepancy (e : Experiment n k b) (z : ℝ) :=
  avg e.weight fun i => |e.population i - e.direction i * z|

def exposure (e : Experiment n k b) (K z C : ℝ) :=
  C * prediction e + K * discrepancy e z

structure Verified (e : Experiment n k b) (K z C start : ℝ) : Prop where
  positive : ∀ i, 0 ≤ e.weight i
  unitMass : ∑ i, e.weight i = 1
  bounded : ∀ i, |e.own i| ≤ 1
  branch : ∀ i, e.direction i = 1 ∨ e.direction i = -1
  control : ∀ t r, |e.choice t r| ≤ C
  early : ∀ i, e.earlyReward i + e.midpoint i =
    start + e.firstNoise i - e.earlyLoss i
  late : ∀ i, e.lateReward i + K * e.own i * (e.direction i * z) =
    e.midpoint i + e.direction i * e.contrast i + e.secondNoise i - e.lateLoss i
  heat : ∀ i, e.contrast i = e.heatNoise i + work e i
  centered : avg e.weight (residual e) = 0
  gap : ∀ i, 0 ≤ e.earlyLoss i ∧ 0 ≤ e.lateLoss i

/- Group by what the player has observed. The cells of zero
probability require no division and make no contribution. -/

def cell_identity_stmt : Prop :=
  ∀ {n k b} (e : Experiment n k b) (t : Fin k),
    (∑ i, e.weight i * e.direction i * e.choice t (e.read t i)) =
      ∑ r, signedMass e t r * e.choice t r

theorem cell_identity : cell_identity_stmt := by
  intro n k b e t
  unfold signedMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

def work_identity_stmt : Prop :=
  ∀ {n k b} (e : Experiment n k b),
    avg e.weight (fun i => e.direction i * work e i) =
      ∑ t, ∑ r, signedMass e t r * e.choice t r

theorem work_identity : work_identity_stmt := by
  intro n k b e
  unfold work avg
  simp only [← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => cell_identity e t

def predictable_gain_stmt : Prop :=
  ∀ {n k b} {e : Experiment n k b} {C : ℝ},
    (∀ t r, |e.choice t r| ≤ C) →
    |avg e.weight (fun i => e.direction i * work e i)| ≤ C * prediction e

theorem predictable_gain : predictable_gain_stmt := by
  intro n k b e C h
  unfold prediction
  rw [work_identity e, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _) _
  apply Finset.sum_le_sum
  intro t _
  rw [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _) _
  apply Finset.sum_le_sum
  intro r _
  rw [abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (h t r) (abs_nonneg _)

def saturate (C x : ℝ) := if 0 ≤ x then C else -C

def cell_optimum_stmt : Prop :=
  ∀ {C : ℝ}, 0 ≤ C → ∀ x,
    |saturate C x| ≤ C ∧ x * saturate C x = C * |x|

theorem cell_optimum : cell_optimum_stmt := by
  intro C h x
  unfold saturate
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, abs_of_nonneg h, abs_of_nonneg hx]
    exact ⟨le_rfl, mul_comm _ _⟩
  · rw [if_neg hx, abs_neg, abs_of_nonneg h, abs_of_neg (lt_of_not_ge hx)]
    exact ⟨le_rfl, by ring⟩

def sharp_prediction_stmt : Prop :=
  ∀ {n k b} (e : Experiment n k b) {C : ℝ}, 0 ≤ C →
    ∃ a : Fin k → Fin b → ℝ, (∀ t r, |a t r| ≤ C) ∧
      (∑ t, ∑ i, e.weight i * e.direction i * a t (e.read t i)) = C * prediction e

theorem sharp_prediction : sharp_prediction_stmt := by
  intro n k b e C hC
  let a (t : Fin k) (r : Fin b) := saturate C (signedMass e t r)
  refine ⟨a, fun t r => (cell_optimum hC _).1, ?_⟩
  unfold prediction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hv := cell_identity { e with choice := a } t
  change (∑ i, e.weight i * e.direction i * a t (e.read t i)) =
    ∑ r, signedMass e t r * a t r at hv
  rw [hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => (cell_optimum hC _).2

/- Pay the actual empirical prize on every path. -/

def replace_prize_stmt : Prop :=
  ∀ {K x m d z : ℝ}, 0 ≤ K → |x| ≤ 1 →
    |K * x * (m - d*z)| ≤ K * |m - d*z|

theorem replace_prize : replace_prize_stmt := by
  intro K x m d z hK hx
  rw [abs_mul, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hx) (abs_nonneg _)

def empirical_charge_stmt : Prop :=
  ∀ {n k b} {e : Experiment n k b} {K z C v : ℝ}, 0 ≤ K →
    Verified e K z C v →
    |avg e.weight (adjustment e K z)| ≤ K * discrepancy e z

theorem empirical_charge : empirical_charge_stmt := by
  intro n k b e K z C v hK h
  unfold discrepancy avg
  rw [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _) _
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (h.positive i), mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (replace_prize hK (h.bounded i)) (h.positive i)

def path_identity_stmt : Prop :=
  ∀ {n k b} {e : Experiment n k b} {K z C v : ℝ},
    Verified e K z C v → ∀ i,
      realized e K i + loss e i =
        v + residual e i + e.direction i * work e i + adjustment e K z i

theorem path_identity : path_identity_stmt := by
  intro n k b e K z C v h i
  unfold realized loss residual adjustment
  have he := h.early i
  have hl := h.late i
  rw [h.heat i] at hl
  linear_combination he + hl

def payment_identity_stmt : Prop :=
  ∀ {n k b} {e : Experiment n k b} {K z C v : ℝ},
    Verified e K z C v →
      value e K + meanLoss e =
        v + avg e.weight (fun i => e.direction i * work e i) +
          avg e.weight (adjustment e K z)

theorem payment_identity : payment_identity_stmt := by
  intro n k b e K z C v h
  have hp : (∑ i, e.weight i * (realized e K i + loss e i)) =
      ∑ i, e.weight i * (v + residual e i + e.direction i * work e i + adjustment e K z i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [path_identity h i]
  have hz := h.centered
  unfold avg at hz
  simp only [mul_add, Finset.sum_add_distrib] at hp
  rw [← Finset.sum_mul, h.unitMass, one_mul, hz, add_zero] at hp
  unfold value meanLoss avg
  exact hp

def payment_control_stmt : Prop :=
  ∀ {n k b} {e : Experiment n k b} {K z C v : ℝ},
    0 ≤ K → Verified e K z C v →
      |value e K + meanLoss e - v| ≤ exposure e K z C

theorem payment_control : payment_control_stmt := by
  intro n k b e K z C v hK h
  rw [payment_identity h, add_assoc v, add_sub_cancel_left]
  exact le_trans (abs_add_le _ _)
    (add_le_add (predictable_gain h.control) (empirical_charge hK h))

def nonnegative_loss_stmt : Prop :=
  ∀ {n k b} {e : Experiment n k b} {K z C v : ℝ},
    Verified e K z C v → 0 ≤ meanLoss e

theorem nonnegative_loss : nonnegative_loss_stmt := by
  intro n k b e K z C v h
  unfold meanLoss avg
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (h.positive i) (add_nonneg (h.gap i).1 (h.gap i).2)

def deviation_bound_stmt : Prop :=
  ∀ {n k b m l a} {f : Experiment n k b} {g : Experiment m l a}
    {K z V C D : ℝ}, 0 ≤ K → Verified f K z C V → Verified g K z D V →
      value g K - value f K ≤ exposure g K z D + exposure f K z C + meanLoss f

theorem deviation_bound : deviation_bound_stmt := by
  intro n k b m l a f g K z V C D hK hf hg
  have hu := (abs_le.mp (payment_control hK hg)).2
  have hl := (abs_le.mp (payment_control hK hf)).1
  linarith only [hu, hl, nonnegative_loss hg]

/- A binary example. A single informative observation can attain
the entire prediction charge. -/

def bit (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def toy (reveal : Bool) : Experiment 2 1 2 where
  weight := fun _ => 1/2
  direction := bit
  own := fun _ => 0
  population := fun i => bit i / 2
  earlyReward := fun _ => 0
  lateReward := fun i => bit i * (if reveal then bit i else 0)
  midpoint := fun _ => 0
  contrast := fun i => if reveal then bit i else 0
  earlyLoss := fun _ => 0
  lateLoss := fun _ => 0
  firstNoise := fun _ => 0
  secondNoise := fun _ => 0
  heatNoise := fun _ => 0
  read := fun _ i => if reveal then i else 0
  choice := fun _ j => if reveal then bit j else 0

def toy_verified_stmt : Prop :=
  ∀ u : Bool, Verified (toy u) 1 (1/2) 1 0

theorem toy_verified : toy_verified_stmt := by
  intro u
  constructor
  · intro i; norm_num [toy]
  · norm_num [toy, Fin.sum_univ_two]
  · intro i; norm_num [toy]
  · intro i; fin_cases i <;> norm_num [toy, bit]
  · intro t r; cases u <;> fin_cases r <;> norm_num [toy, bit]
  · intro i; norm_num [toy]
  · intro i; simp [toy]
  · intro i; cases u <;> simp [toy, work]
  · simp [residual, toy, avg]
  · intro i; norm_num [toy]

def gain_attained_stmt : Prop :=
  value (toy true) 1 - value (toy false) 1 = 1 ∧
    exposure (toy true) 1 (1/2) 1 = 1 ∧
    exposure (toy false) 1 (1/2) 1 + meanLoss (toy false) = 0

theorem gain_attained : gain_attained_stmt := by
  norm_num [gain_attained_stmt, exposure, prediction, signedMass, discrepancy, value,
    realized, meanLoss, loss, avg, toy, bit, Fin.sum_univ_two]

def branch_discrepancy_stmt : Prop :=
  ∀ {n k b} {e : Experiment n k b} {K z C V : ℝ}, Verified e K z C V →
    ∀ a b' : Vec n,
    discrepancy e z ≤
      avg e.weight (fun i => |e.population i -
        (if e.direction i = 1 then a i else b' i)|) +
      avg e.weight (fun i => |a i-z|) + avg e.weight (fun i => |b' i+z|)

theorem branch_discrepancy : branch_discrepancy_stmt := by
  intro n k b e K z C V h a b'
  unfold discrepancy avg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.positive i)
  dsimp only
  rcases h.branch i with hs | hs
  · rw [hs, one_mul, if_pos rfl]
    exact (abs_sub_le (e.population i) (a i) z).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · rw [hs, neg_one_mul, if_neg (by norm_num : (-1:ℝ) ≠ 1)]
    have hh := abs_sub_le (e.population i) (b' i) (-z)
    rw [sub_neg_eq_add (b' i)] at hh
    linarith only [hh, abs_nonneg (a i - z)]

def write_loss_stmt : Prop :=
  ∀ {K u a : ℝ}, |u| ≤ K → |a| ≤ K →
    0 ≤ (u-a)^2/2 ∧ (u-a)^2/2 ≤ 2*K^2

theorem write_loss : write_loss_stmt := by
  intro K u a hu ha
  have hb : |u-a| ≤ 2*K := by
    rw [sub_eq_add_neg]
    have ht := abs_add_le u (-a)
    rw [abs_neg] at ht
    linarith
  have hc := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hc
  constructor <;> nlinarith [sq_nonneg (u-a)]

/- The flat effort cost gives a lower bound against every target
law at once. Integrating h of the terminal state represents the
scalar statistic. The hypotheses keep the effort comparison and
the separation by this statistic distinct. -/

def population_test_stmt : Prop :=
  ∀ {n} {p actual limit cost : Vec n} {N val prize fee : ℝ},
  (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ cost i) → (∀ i, limit i = 0) →
  0 < N → val = avg p (fun i => actual i / N - cost i) →
  prize / N - fee ≤ val →
  prize - N * fee ≤ avg p (fun i => |actual i - limit i|)

theorem population_test : population_test_stmt := by
  intro n p actual limit cost N val prize fee hw hc hz hN hv hu
  have ht := mul_le_mul_of_nonneg_left hu hN.le
  have hs : N * (prize / N - fee) = prize - N*fee := by
    rw [mul_sub, mul_div_cancel₀ _ hN.ne']
  rw [hs, hv] at ht
  apply ht.trans
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  rw [hz i, sub_zero, mul_left_comm N]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hq : N * (actual i / N - cost i) = actual i - N * cost i := by
    rw [mul_sub, mul_div_cancel₀ _ hN.ne']
  rw [hq]
  exact (sub_le_self _ (mul_nonneg hN.le (hc i))).trans (le_abs_self _)

def flatChoice (N : ℝ) := 1 / Real.sqrt (2 * Real.log N)

def flat_exponent_stmt : Prop :=
  ∀ {N : ℝ}, 1 < N →
    Real.exp (-(1 / flatChoice N ^ 2)) = 1 / N ^ 2

theorem flat_exponent : flat_exponent_stmt := by
  intro N h
  have hp : 0 < N := by linarith
  have hl := Real.log_pos h
  have he : 1 / flatChoice N ^ 2 = Real.log N + Real.log N := by
    unfold flatChoice
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div, one_div, inv_inv]
    ring
  rw [he, Real.exp_neg, Real.exp_add, Real.exp_log hp, one_div, sq]

def flat_cost_stmt : Prop :=
  ∀ {N c fee : ℝ}, 1 < N → 2 ≤ c*N →
  fee ≤ flatChoice N * Real.exp (-(1 / flatChoice N ^ 2)) →
  N*fee ≤ c * flatChoice N / 2

theorem flat_cost : flat_cost_stmt := by
  intro N c fee h hsize hf
  have hN : 0 < N := by linarith
  have hu : 0 ≤ flatChoice N := by unfold flatChoice; positivity
  rw [flat_exponent h] at hf
  apply le_trans (mul_le_mul_of_nonneg_left hf hN.le)
  calc
    _ = flatChoice N / N := by
      rw [← mul_div_assoc, mul_one, sq, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hN.ne']
    _ ≤ _ := by
      rw [div_le_iff₀ hN]
      nlinarith only [mul_le_mul_of_nonneg_right hsize hu]

def flat_separation_stmt : Prop :=
  ∀ {N c val prize fee distance : ℝ}, 1 < N → 2 ≤ c*N →
    c * flatChoice N ≤ prize →
    fee ≤ flatChoice N * Real.exp (-(1 / flatChoice N ^ 2)) →
    prize / N - fee ≤ val → N * val ≤ distance →
    c / (2 * Real.sqrt (2 * Real.log N)) ≤ distance

theorem flat_separation : flat_separation_stmt := by
  intro N c val prize fee distance h hsize hp hf hv hd
  have hN : 0 < N := by linarith
  have he : N * (prize/N - fee) = prize - N*fee := by
    rw [mul_sub, mul_div_cancel₀ _ hN.ne']
  have hh : c / (2 * Real.sqrt (2 * Real.log N)) = c * flatChoice N / 2 := by
    unfold flatChoice
    rw [div_mul_eq_div_div_swap]
    ring
  rw [hh]
  have hl := flat_cost h hsize hf
  linarith only [hl, hd, hp, he, mul_le_mul_of_nonneg_left hv hN.le]

def dominance_stmt : Prop :=
  ∀ {N B c β : ℝ}, 1 < N → 0 < c → 0 < β →
    8*B^2 < β*c^2*N^β →
    B < N^β * (c / (2 * Real.sqrt (2 * Real.log N)))

theorem dominance : dominance_stmt := by
  intro N B c β hN hc hb h
  have hn : 0 < N := by linarith
  have hp := Real.rpow_pos_of_pos hn β
  have hl := Real.log_pos hN
  have hs : 0 < Real.sqrt (2 * Real.log N) := by positivity
  have hw := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hn] at hw
  have ht : β*(8*B^2*Real.log N) < β*((N^β*c)^2) := by
    calc
      _ = 8*B^2*(β*Real.log N) := by ring
      _ ≤ 8*B^2*N^β := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < β*c^2*N^β*N^β := mul_lt_mul_of_pos_right h hp
      _ = _ := by ring
  have ht' := lt_of_mul_lt_mul_left ht hb.le
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos hp hc).le
  have he : (B*(2*Real.sqrt (2*Real.log N)))^2 = 8*B^2*Real.log N := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [he]
  exact ht'

def large_power_stmt : Prop :=
  ∀ {β A : ℝ}, 0 < β → 0 < A → ∀ m : ℕ,
    ∃ n : ℕ, m ≤ n ∧ 1 < (n : ℝ) ∧ A < (n : ℝ)^β

theorem large_power : large_power_stmt := by
  intro β A hβ hA m
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (m : ℝ) 1) (Real.exp (Real.log A / β)))
  have hm := (le_max_left _ _).trans_lt hn
  have hn1 := (le_max_right _ _).trans_lt hm
  have hn2 := (le_max_left _ _).trans_lt hm
  refine ⟨n, (Nat.cast_le (α := ℝ)).mp hn2.le, hn1, ?_⟩
  have hx := Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hn)
  rw [Real.log_exp, div_lt_iff₀ hβ] at hx
  rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < n) β]
  exact (Real.log_lt_iff_lt_exp hA).mp hx

def not_polynomial_stmt : Prop :=
  ∀ (d : ℕ → ℝ) {c β : ℝ} {m : ℕ}, 0 < c → 0 < β →
    (∀ n ≥ m, c / (2 * Real.sqrt (2 * Real.log (n:ℝ))) ≤ d n) →
    ∀ (B : ℝ) (M : ℕ), ∃ n ≥ M, B < (n:ℝ)^β * d n

theorem not_polynomial : not_polynomial_stmt := by
  intro d c β m hc hb h B M
  have hp : 0 < β*c^2 := by positivity
  obtain ⟨n, hn, hn1, hn2⟩ :=
    large_power hb (by positivity : 0 < (8*B^2+1)/(β*c^2)) (max m M)
  have hu := (div_lt_iff₀ hp).mp hn2
  have hs : 8*B^2 < β*c^2*(n:ℝ)^β := by linarith
  refine ⟨n, (le_max_right m M).trans hn, ?_⟩
  apply (dominance hn1 hc hb hs).trans_le
  exact mul_le_mul_of_nonneg_left (h n ((le_max_left _ _).trans hn))
    (Real.rpow_nonneg (by positivity) _)

/- Diagonal construction for a prescribed vanishing sequence. -/

def diagonal_fee_stmt : Prop :=
  ∀ {u N c fee slope : ℝ}, 0 ≤ u → 0 < N →
  slope ≤ c/(2*N) → fee ≤ u*slope →
  N*fee ≤ c*u/2

theorem diagonal_fee : diagonal_fee_stmt := by
  intro u N c fee slope hu hN hs hf
  have hb := (le_div_iff₀ (by positivity : 0 < 2*N)).mp hs
  linarith only [mul_le_mul_of_nonneg_left hb hu, mul_le_mul_of_nonneg_left hf hN.le]

def no_uniform_modulus_stmt : Prop :=
  ∀ {d r : ℕ → ℝ} {c : ℝ}, 0 < c →
  (∀ M : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ N ≥ M, ∃ u : ℝ, 0 < u ∧ u < δ ∧ r N ≤ u^2 ∧ c*u/2 ≤ d N) →
  ∀ M : ℕ, ∀ B : ℝ, 0 < B → ∃ N ≥ M, B*r N < d N

theorem no_uniform_modulus : no_uniform_modulus_stmt := by
  intro d r c hc h M B hb
  obtain ⟨N, hn, u, hu, ht, hr, hd⟩ := h M (c/(2*B)) (by positivity)
  have hx := (lt_div_iff₀ (by positivity : 0 < 2*B)).mp ht
  refine ⟨N, hn, ?_⟩
  linarith only [mul_lt_mul_of_pos_right hx hu, mul_le_mul_of_nonneg_left hr hb.le, hd]

def excluded_prize_stmt : Prop :=
  ∀ {n} {w other cost : Vec n},
    (∀ i, 0 ≤ w i) → 0 < avg w cost →
    avg w (fun i => other i-cost i) < avg w other

theorem excluded_prize : excluded_prize_stmt := by
  intro n w other cost _ hc
  unfold avg at *
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact sub_lt_self _ hc

def nonmonotone_pair_stmt : Prop :=
  ∀ {K p q x slope : ℝ}, 0 < K → p ≠ q → 0 < x → 0 < slope →
    -K*p*(p-q) + K*q*(p-q) < 0 ∧ -K*x*slope*x < 0

theorem nonmonotone_pair : nonmonotone_pair_stmt := by
  intro K p q x slope hk h hX hs
  have he := mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  constructor
  · linarith only [he]
  · have he' := mul_pos (mul_pos (mul_pos hk hX) hs) hX
    linarith only [he']

def heat_selector_stmt : Prop :=
  ∀ {a g K : ℝ}, |g| ≤ K →
    |g| ≤ K ∧ g*a-a^2/2 = g^2/2-(a-g)^2/2 ∧
    g*a-a^2/2 ≤ g^2/2 ∧ (g*a-a^2/2 = g^2/2 ↔ a = g)

theorem heat_selector : heat_selector_stmt := by
  intro a g K h
  refine ⟨h, by ring, by nlinarith [sq_nonneg (a-g)], ?_⟩
  constructor
  · intro he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [he] : (a-g)^2 = 0))
  · intro he
    rw [he]
    ring

def positive_branch_stmt : Prop :=
  ∀ (R : ℝ → ℝ) {l : ℝ}, 0 < l → l < 1 → l < R l → R 1 < 1 →
    ContinuousOn R (Set.Icc l 1) → ∃ z, 0 < z ∧ z < 1 ∧ R z = z

theorem positive_branch : positive_branch_stmt := by
  intro R l hl hu ha hb h
  have hc : ContinuousOn (fun z => z - R z) (Set.Icc l 1) :=
    continuousOn_id.sub h
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hu.le hc
    (show (0:ℝ) ∈ Set.Icc (l-R l) (1-R 1) from ⟨by linarith, by linarith⟩)
  change z - R z = 0 at he
  refine ⟨z, hl.trans_le hz.1, lt_of_le_of_ne hz.2 ?_, by linarith⟩
  intro hh
  rw [hh] at he
  linarith

/- Passive fluctuations. Express the heat covariance formula as
a contraction of independent scalar variations. -/

def squareMoment {n} (q : Vec n) : ℝ := ∑ i, (q i)^2

def bracket {n} (q : Vec n) : ℝ := ∑ i, (q i / n)^2

def empirical_variation_stmt : Prop :=
  ∀ {n} (q : Vec n), bracket q = (squareMoment q / n)/n

theorem empirical_variation : empirical_variation_stmt := by
  intro n q
  unfold bracket squareMoment
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

def variation_scale_stmt : Prop :=
  ∀ {n} (q : Vec n), 0 < n → (∀ i, |q i| ≤ 1) →
    0 ≤ bracket q ∧ bracket q ≤ 1/(n:ℝ)

theorem variation_scale : variation_scale_stmt := by
  intro n q hn hq
  have h : squareMoment q ≤ n := by
    have ht (i) : (q i)^2 ≤ 1 := by
      have hi := abs_le.mp (hq i)
      nlinarith only [hi.1,hi.2]
    have hs := Finset.sum_le_sum (s := univ) fun i _ => ht i
    simpa [squareMoment] using hs
  rw [empirical_variation]
  have hp : (0:ℝ) < n := by positivity
  have hv : 0 ≤ squareMoment q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hp.le⟩
  rw [div_le_iff₀ hp, one_mul]
  exact h

def product_generator_stmt : Prop :=
  ∀ {ρ dr f df m dm V W : ℝ}, df = 0 → dm = 0 → W = 0 →
    dr*f*m^2 + ρ*df*m^2 + ρ*f*(2*m*dm+V) + 2*ρ*m*W - dr*f*m^2 = ρ*f*V

theorem product_generator : product_generator_stmt := by
  intro ρ dr f df m dm V W hf hm hw
  rw [hf, hm, hw]
  ring

def discrete_variation_stmt : Prop :=
  ∀ {n} (w x : Vec n) (m : ℝ), (∑ i, w i) = 1 → avg w x = 0 →
    avg w (fun i => (m+x i)^2) - m^2 = avg w (fun i => (x i)^2)

theorem discrete_variation : discrete_variation_stmt := by
  intro n w x m hw hx
  have he (i : Fin n) : w i * (m+x i)^2 =
      w i*m^2 + (2*m)*(w i*x i) + w i*(x i)^2 := by ring
  unfold avg at *
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hw, hx]
  ring

def dependent_prize_stmt : Prop :=
  ∀ {n} {w H free v : Vec n}, (∀ i, 0 ≤ w i) → (∀ i, free i ≤ H i) →
    (∀ i, v i ≤ 1) → avg w (fun i => free i * v i) = 0 → avg w free = 0 →
    avg w (fun i => H i * v i) ≤ avg w H

theorem dependent_prize : dependent_prize_stmt := by
  intro n w H f v hw he hv h0 hf
  have h (i) : w i*(H i*v i) - w i*(f i*v i) ≤ w i*H i - w i*f i := by
    rw [← mul_sub, ← mul_sub, ← sub_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sub_nonneg.mpr (he i)) (hv i)) (hw i)
  have hs := Finset.sum_le_sum (s := univ) fun i _ => h i
  unfold avg at *
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h0, hf, sub_zero, sub_zero] at hs
  exact hs

def effort (a : ℝ) := (a + a^2)/2

def curvature_stmt : Prop :=
  ∀ a b s : ℝ, s*effort a + (1-s)*effort b - effort (s*a+(1-s)*b)
    = s*(1-s)*(a-b)^2/2

theorem curvature : curvature_stmt := by
  intro a b s
  unfold effort
  ring

def effort_range_stmt : Prop :=
  ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ effort a ∧ effort a ≤ 1 ∧ a/2 ≤ effort a

theorem effort_range : effort_range_stmt := by
  intro a ha hb
  unfold effort
  exact ⟨by positivity, by nlinarith, by linarith [sq_nonneg a]⟩

def transformed_cost_stmt : Prop :=
  ∀ {q c x v : ℝ}, c ≤ q → x ≤ 1 → v = q-c → c ≤ q-x*v

theorem transformed_cost : transformed_cost_stmt := by
  intro q c x v hc hx hv
  have ht := mul_le_of_le_one_left (show 0 ≤ v by linarith) hx
  linarith

def inverse_convex_stmt : Prop :=
  ∀ {p g : ℝ → ℝ}, (∀ x y, p x ≤ p y → x ≤ y) →
    ∀ {u v s : ℝ}, p (g (s*p u + (1-s)*p v)) = s*p u + (1-s)*p v →
    s*p u+(1-s)*p v ≤ p (s*u+(1-s)*v) →
    g (s*p u+(1-s)*p v) ≤ s*u+(1-s)*v

theorem inverse_convex : inverse_convex_stmt := by
  intro p g h u v s hi hc
  apply h
  rw [hi]
  exact hc

/- The controls in this comparison need not be independent of the
passive coordinates. Only the lower test uses that independence. -/

def variance_floor_stmt : Prop :=
  ∀ {n A v c b J U m fee : ℝ},
    0 < n → 0 < A → 0 ≤ b → 0 ≤ fee →
    c*v/n - b/4 ≤ J → J ≤ A*m/n - fee → m ≤ U →
    c*v-n*b/4 ≤ A*m ∧ A*m-n*fee ≤ A*U-n*fee

theorem variance_floor : variance_floor_stmt := by
  intro n A v c b J U m fee hn ha _ hf hl hu he
  have hp := mul_le_mul_of_nonneg_left (hl.trans hu) hn.le
  rw [mul_sub, mul_div_cancel₀ _ hn.ne', mul_sub, mul_div_cancel₀ _ hn.ne'] at hp
  exact ⟨by linarith [mul_nonneg hn.le hf],
    by linarith [mul_le_mul_of_nonneg_left he ha.le]⟩

def variance_half_stmt : Prop :=
  ∀ {n A v c b m : ℝ}, 0 < A →
    n*b ≤ 2*c*v → c*v-n*b/4 ≤ A*m → c*v/(2*A) ≤ m

theorem variance_half : variance_half_stmt := by
  intro n A v c b m ha hb he
  rw [div_le_iff₀ (by positivity)]
  linarith

def expense_cap_stmt : Prop :=
  ∀ {n A U fee : ℝ}, 0 < n → 0 < A → 0 < U → 2*A < n →
    U/2 * Real.exp (-(4/U^2)) ≤ fee → n*fee ≤ A*U →
    U ≤ 2 / Real.sqrt (Real.log (n/(2*A)))

theorem expense_cap : expense_cap_stmt := by
  intro n A U f hn ha hu he hl ht
  have hq : 1 < n/(2*A) := (one_lt_div (by positivity)).mpr he
  have hlog := Real.log_pos hq
  have hp : 0 < Real.sqrt (Real.log (n/(2*A))) := by positivity
  have hx : n/(2*A) ≤ Real.exp (4/U^2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv] at hl
    have hb := (div_le_iff₀ (Real.exp_pos _)).mp hl
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hu
    have hs := mul_le_mul_of_nonneg_left ht (Real.exp_pos (4/U^2)).le
    linarith only [hs, mul_le_mul_of_nonneg_left hb hn.le]
  have hy := Real.log_le_log (by linarith) hx
  rw [Real.log_exp, le_div_iff₀ (by positivity)] at hy
  rw [le_div_iff₀ hp]
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by norm_num)
  rw [mul_pow, Real.sq_sqrt hlog.le]
  linarith

/- The bridge obstruction. The mean of the omitted bridge test
is zero. Independence then kills its product with any bounded
function of the later observation, in every finite array. -/

def separate_factors_stmt : Prop :=
  ∀ {n m} (p c : Vec n) (q y : Vec m), avg p c = 0 →
    (∑ i, ∑ j, p i*q j*(c i*y j)) = 0

theorem separate_factors : separate_factors_stmt := by
  intro n m p c q y hc
  have he (i : Fin n) (j : Fin m) :
      p i * q j * (c i * y j) = p i * c i * (q j * y j) := by ring
  simp only [he, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold avg at hc
  rw [hc, zero_mul]

def noisy_bridge_stmt : Prop :=
  ∀ {n} {p c x y : Vec n}, (∀ i, 0 ≤ p i) → (∀ i, |y i| ≤ 1) →
    avg p (fun i => c i*y i) = 0 →
    |avg p (fun i => x i*y i)| ≤ avg p (fun i => |x i-c i|)

theorem noisy_bridge : noisy_bridge_stmt := by
  intro n p c x y hp hy h
  rw [← sub_zero (avg p (fun i => x i*y i)), ← h]
  unfold avg
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, ← sub_mul, abs_mul, abs_of_nonneg (hp i), abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg _) (hy i)) (hp i)

def bridge_mean_square_stmt : Prop :=
  ∀ {n} {p x : Vec n}, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    avg p (fun i => |x i|) ^ 2 ≤ avg p (fun i => (x i)^2)

theorem bridge_mean_square : bridge_mean_square_stmt := by
  intro n p x hp h
  let a := avg p (fun i => |x i|)
  have he (i) : 0 ≤ p i*(x i)^2 - (2*a)*(p i*|x i|) + p i*a^2 := by
    have hq := mul_nonneg (hp i) (sq_nonneg (|x i|-a))
    rw [sub_sq, sq_abs] at hq
    linarith only [hq]
  have hs := Finset.sum_nonneg (s := univ) fun i _ => he i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h] at hs
  change 0 ≤ avg p (fun i => (x i)^2) - 2*a*a + 1*a^2 at hs
  change a^2 ≤ _
  linarith only [hs]

def independent_limit_stmt : Prop :=
  ∀ {n} {p c x y : Vec n} {N : ℝ}, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ i, |y i| ≤ 1) → avg p (fun i => c i*y i) = 0 →
    avg p (fun i => (x i-c i)^2) ≤ 1/(4*N) →
    avg p (fun i => x i*y i) ≤ Real.sqrt (1/(4*N))

theorem independent_limit : independent_limit_stmt := by
  intro n p c x y N hp hu hy hc he
  apply (le_abs_self _).trans
  apply (noisy_bridge hp hy hc).trans
  have hs := bridge_mean_square (x := fun i => x i-c i) hp hu
  exact le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (hs.trans he)))

def product_test_stmt : Prop :=
  ∀ {c c' y y' : ℝ}, |c| ≤ 1 → |y'| ≤ 1 →
    |c*y-c'*y'| ≤ |y-y'| + |c-c'|

theorem product_test : product_test_stmt := by
  intro c c' y y' hc hy
  have he : c*y-c'*y' = c*(y-y') + (c-c')*y' := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hc)
    (mul_le_of_le_one_right (abs_nonneg _) hy)

def flow_witness_stmt : Prop :=
  ∀ {n} {w c x y C Y d : Vec n} {N L : ℝ},
  (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
  (∀ i, |y i| ≤ 1) → (∀ i, |C i| ≤ 1) →
  (∀ i, C i * Y i = |C i|) →
  (∀ i, |Y i-y i| + |C i-x i| ≤ L*d i) →
  avg w (fun i => c i*y i) = 0 → avg w (fun i => (x i-c i)^2) ≤ 1/(4*N) →
  avg w (fun i => |C i|) - Real.sqrt (1/(4*N)) ≤ L*avg w d

theorem flow_witness : flow_witness_stmt := by
  intro n w c x y C Y d N L hw hu hy hc hf hd hh he
  have ha := independent_limit hw hu hy hh he
  apply le_trans (sub_le_sub_left ha _) _
  unfold avg
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  rw [← hf i, ← mul_sub, mul_left_comm L]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((product_test (y := Y i) (c' := x i) (hc i) (hy i)).trans (hd i))) (hw i)

def bridge_projection_stmt : Prop :=
  ∀ {a b : ℝ}, 0 < a → 0 < b →
    b/(a+b)*a - a/(a+b)*b = 0 ∧
    (b/(a+b))^2*a + (a/(a+b))^2*b = a*b/(a+b)

theorem bridge_projection : bridge_projection_stmt := by
  intro a b ha hb
  have hp : 0 < a+b := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm b a, sub_self]
  · field_simp
    ring

def distinct_couplings_stmt : Prop :=
  ∃ (p x y y' : Vec 4), (∑ i, p i) = 1 ∧ (∀ i, 0 ≤ p i) ∧
    (∀ f : ℝ → ℝ, avg p (fun i => f (y i)) = avg p (fun i => f (y' i))) ∧
    avg p (fun i => x i*y i) = 1 ∧ avg p (fun i => x i*y' i) = 0

theorem distinct_couplings : distinct_couplings_stmt := by
  let x : Vec 4 := fun i => if i.val < 2 then 1 else -1
  let y : Vec 4 := fun i => if i.val % 2 = 0 then 1 else -1
  refine ⟨fun _ => 1/4, x, x, y,
    ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ]
  · intro i; norm_num
  · intro f
    norm_num [avg, x, y, Fin.sum_univ_succ]
    ring
  · norm_num [avg, x, y, Fin.sum_univ_succ]
  · norm_num [avg, x, y, Fin.sum_univ_succ]

/- Finite versions of conditional action projection and optimality. -/

def cellLoss {n} (p a : Vec n) (b : ℝ) := avg p (fun i => (a i-b)^2)

def conditional_squares_stmt : Prop :=
  ∀ {n} {p a : Vec n} {b : ℝ}, avg p a = (∑ i, p i)*b →
    cellLoss p a b = avg p (fun i => (a i)^2) - (∑ i, p i)*b^2

theorem conditional_squares : conditional_squares_stmt := by
  intro n p a b h
  have he (i : Fin n) : p i*(a i-b)^2 =
      p i*(a i)^2 - (2*b)*(p i*a i) + p i*b^2 := by ring
  unfold cellLoss avg
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  unfold avg at h
  rw [h]
  ring

def projection_saves_stmt : Prop :=
  ∀ {n} {p a : Vec n} {b : ℝ}, (∀ i, 0 ≤ p i) →
    avg p a = (∑ i, p i)*b →
    (∑ i, p i)*b^2 ≤ avg p (fun i => (a i)^2)

theorem projection_saves : projection_saves_stmt := by
  intro n p a b hp h
  rw [← sub_nonneg, ← conditional_squares h]
  unfold cellLoss avg
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg (a i - b))

def affine_projection_stmt : Prop :=
  ∀ {n} (p a : Vec n) (b r s : ℝ), avg p a = (∑ i, p i)*b →
    avg p (fun i => r + s*a i) = (∑ i, p i)*(r+s*b)

theorem affine_projection : affine_projection_stmt := by
  intro n p a b r s h
  have he (i) : p i*(r+s*a i) = p i*r+s*(p i*a i) := by ring
  unfold avg at *
  simp only [he, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, h]
  ring

def conditional_interval_stmt : Prop :=
  ∀ {n} {p a : Vec n} {b K : ℝ}, (∀ i, 0 ≤ p i) → 0 < ∑ i, p i →
    (∀ i, |a i| ≤ K) → avg p a = (∑ i, p i)*b → |b| ≤ K

theorem conditional_interval : conditional_interval_stmt := by
  intro n p a b K hp hm hk h
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm, ← abs_mul, ← h, abs_of_pos hm, Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _) _
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left (hk i) (hp i)

/- Cauchy and entropy estimates used in the comparison of laws.
These do not require bounded test values. -/

def pair (a b : Vec n) := ∑ i, a i * b i

def squares_bound_stmt : Prop :=
  ∀ {n} (a b : Vec n) (u v : ℝ),
    0 ≤ u^2*squareMoment a - 2*u*v*pair a b + v^2*squareMoment b

theorem squares_bound : squares_bound_stmt := by
  intro n a b u v
  have he (i : Fin n) : 0 ≤ u^2*(a i)^2 - 2*u*v*(a i*b i) + v^2*(b i)^2 := by
    linarith only [sq_nonneg (u*a i-v*b i)]
  unfold squareMoment pair
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => he i

def cauchy_stmt : Prop :=
  ∀ {n} (a b : Vec n), (pair a b)^2 ≤ squareMoment a * squareMoment b

theorem cauchy : cauchy_stmt := by
  intro n a b
  have hp : 0 ≤ squareMoment a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hp.eq_or_lt with he | ht
  · have ha (i : Fin n) : a i = 0 := by
      have hb : (a i)^2 ≤ squareMoment a :=
        Finset.single_le_sum (f := fun j => (a j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hb.trans he.ge) (sq_nonneg _))
    simp [pair, ha, ← he]
  · have hs := squares_bound a b (pair a b) (squareMoment a)
    apply le_of_mul_le_mul_left _ ht
    linarith only [hs]

def hellinger_test_stmt : Prop :=
  ∀ {n} (p q f : Vec n) {D M : ℝ},
    squareMoment (fun i => p i-q i) ≤ D →
    (∑ i, ((p i)^2+(q i)^2)*(f i)^2) ≤ M →
    (avg (fun i => (p i)^2) f - avg (fun i => (q i)^2) f)^2 ≤ D*(2*M)

theorem hellinger_test : hellinger_test_stmt := by
  intro n p q f D M hd hm
  let a : Vec n := fun i => p i-q i
  let b : Vec n := fun i => (p i+q i)*f i
  have h : squareMoment b ≤ 2*M := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ((p i+q i)*f i)^2 ≤ _
    linarith only [sq_nonneg ((p i-q i)*f i)]
  have hu : 0 ≤ squareMoment b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ squareMoment a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : avg (fun i => (p i)^2) f - avg (fun i => (q i)^2) f = pair a b := by
    unfold avg pair
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold a b
    ring
  rw [hz]
  exact (cauchy a b).trans (mul_le_mul hd h hu (hv.trans hd))

def entropyRoot (p q : Vec n) :=
  ∑ i, 2*(p i)^2*Real.log (p i/q i)

def point_entropy_stmt : Prop :=
  ∀ {p q : ℝ}, 0 < p → 0 < q →
    (p-q)^2+p^2-q^2 ≤ 2*p^2*Real.log (p/q)

theorem point_entropy : point_entropy_stmt := by
  intro p q hp hq
  have hl := Real.log_le_sub_one_of_pos (show 0 < q/p by positivity)
  have he : Real.log (p/q) = -Real.log (q/p) := by
    rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    ring
  rw [he]
  have he' : p^2*(q/p-1) = p*q - p^2 := by
    rw [mul_sub, mul_one, sq, mul_assoc, mul_div_cancel₀ _ hp.ne']
  linarith only [he', mul_le_mul_of_nonneg_left hl (sq_nonneg p)]

def entropy_dominates_stmt : Prop :=
  ∀ {n} (p q : Vec n), (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    squareMoment p = squareMoment q →
    squareMoment (fun i => p i-q i) ≤ entropyRoot p q

theorem entropy_dominates : entropy_dominates_stmt := by
  intro n p q hp hq h
  have hs := Finset.sum_le_sum (s := univ) fun i _ => point_entropy (hp i) (hq i)
  unfold squareMoment at h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h, add_sub_cancel_right] at hs
  exact hs

def entropy_change_stmt : Prop :=
  ∀ {n} (p q f : Vec n) {M : ℝ},
    (∀ i, 0 < p i) → (∀ i, 0 < q i) → squareMoment p = squareMoment q →
    (∑ i, ((p i)^2 + (q i)^2)*(f i)^2) ≤ M →
    (avg (fun i => (p i)^2) f - avg (fun i => (q i)^2) f)^2 ≤
      entropyRoot p q * (2*M)

theorem entropy_change : entropy_change_stmt := by
  intro n p q f M hp hq he hm
  exact hellinger_test p q f (entropy_dominates p q hp hq he) hm

def cell_entropy_stmt : Prop :=
  ∀ {p q t : ℝ}, 0 < p → 0 < q →
    p*t ≤ p*Real.log (p/q) + q*Real.exp t - p

theorem cell_entropy : cell_entropy_stmt := by
  intro p q t hp hq
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < q*Real.exp t/p)
  rw [Real.log_div (by positivity) hp.ne', Real.log_mul hq.ne' (Real.exp_pos t).ne',
    Real.log_exp] at he
  rw [Real.log_div hp.ne' hq.ne']
  have hu := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_sub p (q*Real.exp t/p) 1, mul_div_cancel₀ _ hp.ne', mul_one] at hu
  linarith only [hu]

def entropy_transport_stmt : Prop :=
  ∀ {n} (p q t : Vec n) {B : ℝ},
    (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∑ i, p i) = 1 →
    (∑ i, q i * Real.exp (t i - B)) ≤ 1 →
    avg p t ≤ (∑ i, p i * Real.log (p i/q i)) + B

theorem entropy_transport : entropy_transport_stmt := by
  intro n p q t B hp hq h he
  have hs := Finset.sum_le_sum (s := univ) fun i _ =>
    cell_entropy (t := t i-B) (hp i) (hq i)
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  rw [← Finset.sum_mul, h, one_mul] at hs
  unfold avg
  linarith only [hs,he]

/- Frequency calculation after translation. Here a represents
A y, f represents the perturbation and r the frequency. -/

def frequency_center_stmt : Prop :=
  ∀ {n} (a y : Vec n) {r : ℝ}, pair a y = r*squareMoment y →
    pair (fun i => a i-r*y i) y = 0

theorem frequency_center : frequency_center_stmt := by
  intro n a y r hr
  have he (i) : (a i-r*y i)*y i = a i*y i-r*(y i)^2 := by ring
  unfold pair
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold pair squareMoment at hr
  exact sub_eq_zero.mpr hr

def energy_delta_stmt : Prop :=
  ∀ {n} (a y f : Vec n) {r : ℝ}, pair a y = r*squareMoment y →
    2*pair a (fun i => -a i+f i) - r*(2*pair y (fun i => -a i+f i)) =
      -2*squareMoment (fun i => a i-r*y i) + 2*pair (fun i => a i-r*y i) f

theorem energy_delta : energy_delta_stmt := by
  intro n a y f r h
  have hc := frequency_center a y h
  have he (i : Fin n) :
      2*(a i*(-a i+f i)) - r*(2*(y i*(-a i+f i))) =
      -2*(a i-r*y i)^2 + 2*((a i-r*y i)*f i) - 2*r*((a i-r*y i)*y i) := by ring
  have hs := congrArg (fun g : Vec n => ∑ i, g i) (funext he)
  dsimp only at hs
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold pair at hc
  rw [hc, mul_zero, sub_zero] at hs
  exact hs

def frequency_growth_stmt : Prop :=
  ∀ {n} (a y f : Vec n) {r R C : ℝ}, 0 < squareMoment y →
    pair a y = r*squareMoment y → squareMoment f ≤ C*pair a y →
    R*squareMoment y =
      2*pair a (fun i => -a i+f i) - r*(2*pair y (fun i => -a i+f i)) →
    R ≤ C*r

theorem frequency_growth : frequency_growth_stmt := by
  intro n a y f r R C hy hr hf hd
  rw [energy_delta a y f hr] at hd
  rw [hr] at hf
  let x : Vec n := fun i => a i-r*y i
  have hx : 0 ≤ squareMoment x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := squares_bound x f 1 1
  change R*squareMoment y = -2*squareMoment x + 2*pair x f at hd
  apply le_of_mul_le_mul_right _ hy
  linarith only [hx, hs, hf, hd]

def log_decay_stmt : Prop :=
  ∀ {n} (a y f : Vec n) {r D C : ℝ}, 0 < squareMoment y →
    pair a y = r*squareMoment y → squareMoment f ≤ C*pair a y →
    D*squareMoment y = 2*pair y (fun i => -a i+f i) →
    -(2+C)*r-1 ≤ D

theorem log_decay : log_decay_stmt := by
  intro n a y f r D C hy hr hf hd
  have he : pair y (fun i => -a i+f i) = pair y f - pair a y := by
    unfold pair
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,hr] at hd
  rw [hr] at hf
  apply le_of_mul_le_mul_right _ hy
  linarith only [hd, hf, squares_bound y f 1 (-1)]

/- A quantitative separation persists under the integrated energy
bounds. The time interval may be half open at its right endpoint.
A single positive lower bound applies to every time in it. -/

def integrated_frequency_stmt : Prop :=
  ∀ {R F C t : ℝ}, 0 ≤ t → 0 ≤ C → R * Real.exp (-(C*t)) ≤ F →
    R ≤ F * Real.exp (C*t)

theorem integrated_frequency : integrated_frequency_stmt := by
  intro R F C t _ _ h
  rw [Real.exp_neg, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

def persistence_stmt : Prop :=
  ∀ {C A R₀ T : ℝ} (energy freq : ℝ → ℝ), 0 ≤ C → 0 < A → 0 ≤ R₀ →
    (∀ t ∈ Set.Ico (0:ℝ) T, 0 < energy t) →
    (∀ t ∈ Set.Ico (0:ℝ) T, freq t * Real.exp (-(C*t)) ≤ R₀) →
    (∀ t ∈ Set.Ico (0:ℝ) T, ∀ B ≥ (0:ℝ),
      (∀ s ∈ Set.Icc (0:ℝ) t, freq s ≤ B) →
      -((2+C)*B+1)*t ≤ Real.log (energy t) - Real.log A) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ico (0:ℝ) T, δ ≤ energy t

theorem persistence : persistence_stmt := by
  intro C A R₀ T energy freq hc ha hr he hf hl
  let B := R₀ * Real.exp (C*T)
  have hb : 0 ≤ B := by unfold B; positivity
  have hu (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) T) : freq s ≤ B := by
    apply (integrated_frequency hs.1 hc (hf s hs)).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2.le hc)) hr
  refine ⟨Real.exp (Real.log A - ((2+C)*B+1)*T), Real.exp_pos _, ?_⟩
  intro t ht
  have hi := hl t ht B hb (fun s hs => hu s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  apply (Real.le_log_iff_exp_le (he t ht)).mp
  have hm := mul_le_mul_of_nonneg_left ht.2.le
    (show 0 ≤ (2+C)*B+1 by positivity)
  linarith only [hi,hm]

def guard_threshold_stmt : Prop :=
  ∀ {d δ x y : ℝ}, 0 < δ → 3*δ ≤ d → |x-d| ≤ δ → |y| ≤ δ →
    y < 3*δ/2 ∧ 3*δ/2 < x

theorem guard_threshold : guard_threshold_stmt := by
  intro d δ x y h hd hx hy
  rw [abs_le] at hx hy
  constructor <;> linarith

def variation_window_stmt : Prop :=
  ∀ {t u T δ c x y : ℝ}, t ≤ u → u ≤ T → 0 ≤ c →
    |x-y| ≤ c*(u-t) → c*(T-t) < δ → y - δ < x ∧ x < y+δ

theorem variation_window : variation_window_stmt := by
  intro t u T δ c x y _ hu hc h ht
  rw [abs_le] at h
  constructor <;> linarith [mul_le_mul_of_nonneg_left hu hc]

/- The price of measuring the common displacement. Empty intervals
can be assigned zero weights. -/

def reconstruct (observed initial : ℝ) (length sample : Vec n) :=
  observed - initial - pair length sample

def common_reconstruction_stmt : Prop :=
  ∀ {n} (w u v : Vec n) {x a z y r e D : ℝ},
    (∀ i, 0 ≤ w i) → (∀ i, |u i-v i| ≤ e) → |x-y| ≤ r →
    |y-a-z-pair w v| ≤ D →
    |reconstruct x a w u-z| ≤ r + D + (∑ i, w i)*e

theorem common_reconstruction : common_reconstruction_stmt := by
  intro n w u v x a z y r e D hw hv hx hd
  have h : |pair w v-pair w u| ≤ (∑ i, w i)*e := by
    unfold pair
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw i), abs_sub_comm (v i)]
    exact mul_le_mul_of_nonneg_left (hv i) (hw i)
  unfold reconstruct
  rw [abs_le] at h hx hd ⊢
  constructor <;> linarith

def grid_read_stmt : Prop :=
  ∀ {x y l r δ : ℝ}, l+δ < x → x < r-δ → |x-y| ≤ δ →
    l < y ∧ y < r

theorem grid_read : grid_read_stmt := by
  intro x y l r δ hl hr he
  rw [abs_le] at he
  constructor <;> linarith

def preserve_record_stmt : Prop :=
  ∀ {n} {x y : Vec n} {r δ : ℝ}, 0 < δ →
  (∀ i, |x i-y i| ≤ δ) → (∀ i, x i < r-δ ∨ r+δ < x i) →
  ((∃ i, r ≤ x i) ↔ (∃ i, r ≤ y i))

theorem preserve_record : preserve_record_stmt := by
  intro n x y r δ hd h hgap
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hu := abs_le.mp (h i)
    rcases hgap i with hm | hm <;> linarith
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hu := abs_le.mp (h i)
    rcases hgap i with hm | hm <;> linarith

def finite_tracking_stmt : Prop :=
  ∀ {n} {p d e : Vec n} {δ L : ℝ}, (∀ i, 0 ≤ p i) →
    (∀ i, 0 ≤ e i) → (∀ i, d i ≤ δ + L*e i) → (∑ i, p i) = 1 →
    avg p d ≤ δ + L*avg p e

theorem finite_tracking : finite_tracking_stmt := by
  intro n p d e δ L hp _ h hu
  have he (i) : p i*d i ≤ p i*δ+L*(p i*e i) := by
    apply (mul_le_mul_of_nonneg_left (h i) (hp i)).trans
    exact le_of_eq (by ring)
  have hs := Finset.sum_le_sum (s := univ) fun i _ => he i
  rw [Finset.sum_add_distrib] at hs
  rw [← Finset.sum_mul, ← Finset.mul_sum, hu, one_mul] at hs
  exact hs

/- On a finite uniform group, either supplier can be the tag.
Fixing its increment and translating the other remains uniform. -/

def uniform_translate_stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) (x : G),
    (∑ y, f (x-y)) = ∑ y, f y

theorem uniform_translate : uniform_translate_stmt := by
  intro G _ _ f x
  let e : G ≃ G := {
    toFun := fun y => x-y
    invFun := fun y => x-y
    left_inv := fun y => sub_sub_cancel x y
    right_inv := fun y => sub_sub_cancel x y }
  exact Equiv.sum_comp e f

def second_supplier_stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) (y : G),
    (∑ x, f (x-y)) = ∑ x, f x

theorem second_supplier : second_supplier_stmt := by
  intro G _ _ f y
  let e : G ≃ G := {
    toFun := fun x => x-y
    invFun := fun x => x+y
    left_inv := fun x => sub_add_cancel x y
    right_inv := fun x => add_sub_cancel_right x y }
  exact Equiv.sum_comp e f

def tagged_independence_stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (f g : G → ℝ),
    (∑ x, ∑ y, g x * f (x-y)) = (∑ x, g x)*(∑ y, f y) ∧
    (∑ x, ∑ y, g y * f (x-y)) = (∑ y, g y)*(∑ x, f x)

theorem tagged_independence : tagged_independence_stmt := by
  intro G _ _ f g
  constructor
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum, uniform_translate]
  · rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.mul_sum, second_supplier]

def quantile_stability_stmt : Prop :=
  ∀ {n} (x q p : Vec n) {δ : ℝ},
    (∀ i, |q i-p i| ≤ δ) → (∀ i, δ < |x i-p i|) →
    ∀ i, (x i < p i ↔ x i < q i)

theorem quantile_stability : quantile_stability_stmt := by
  intro n x q p δ h h' i
  have ht := abs_le.mp (h i)
  rcases lt_abs.mp (h' i) with h1 | h1
  · constructor <;> intro hi <;> linarith
  · constructor <;> intro hi <;> linarith

/- The symmetric implementation. A common velocity cancels in
the evolution of the centered sum of squares. -/

def spread (x : Vec n) (m : ℝ) := ∑ i, (x i-m)^2

def center_sum_stmt : Prop :=
  ∀ {n} {x : Vec n} {m : ℝ}, (∑ i, x i) = n*m → ∑ i, (x i-m) = 0

theorem center_sum : center_sum_stmt := by
  intro n x m h
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_self]

def spread_formula_stmt : Prop :=
  ∀ {n} {x : Vec n} {m : ℝ}, (∑ i, x i) = n*m →
    spread x m = squareMoment x - n*m^2

theorem spread_formula : spread_formula_stmt := by
  intro n x m h
  unfold spread squareMoment
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

def spread_translate_stmt : Prop :=
  ∀ {n} (x : Vec n) (m a : ℝ), spread (fun i => x i+a) (m+a) = spread x m

theorem spread_translate : spread_translate_stmt := by
  intro n x m a
  simp [spread]

def tag_removed_stmt : Prop :=
  ∀ {n} {x : Vec n} {m : ℝ}, (∑ i, x i) = n*m → ∀ j,
    spread x m - (∑ i ∈ univ.erase j, (x i)^2) = (x j)^2 - n*m^2

theorem tag_removed : tag_removed_stmt := by
  intro n x m h j
  rw [spread_formula h]
  unfold squareMoment
  have he := Finset.sum_erase_add (s := univ) (fun i => (x i)^2) (mem_univ j)
  linarith only [he]

def drift_cancel_stmt : Prop :=
  ∀ {n} {x : Vec n} {m : ℝ}, (∑ i, x i) = n*m → ∀ (j : Fin n) (u v : ℝ),
    (∑ i, (x i-m)*(if i = j then u else v)) = (x j-m)*(u-v)

theorem drift_cancel : drift_cancel_stmt := by
  intro n x m h j u v
  have hh (i : Fin n) : (x i-m)*(if i = j then u else v) =
      (x i-m)*v + (if i = j then (x j-m)*(u-v) else 0) := by
    by_cases hi : i = j
    · rw [hi, if_pos rfl, if_pos rfl]; ring
    · rw [if_neg hi, if_neg hi, add_zero]
  simp only [hh, Finset.sum_add_distrib, ← Finset.sum_mul, center_sum h, zero_mul,
    zero_add]
  simp

def compensation_stmt : Prop :=
  ∀ {n : ℕ}, 0 < n →
    (∑ _i : Fin n, (1-1/(n:ℝ))) = (n:ℝ)-1

theorem compensation : compensation_stmt := by
  intro n hn
  have hp : 0 < (n:ℝ) := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
    mul_one, mul_div_cancel₀ _ hp.ne']

/- Real and imaginary components of a characteristic function. -/

def phaseGain (x y : Vec n) (i j : Fin n) := 1-x i*x j-y i*y j

def phaseAverage (p x y : Vec n) :=
  ∑ i, ∑ j, p i*p j * phaseGain x y i j

def phase_variance_stmt : Prop :=
  ∀ {n} {p : Vec n} (x y : Vec n), (∑ i, p i) = 1 →
    phaseAverage p x y = 1-(avg p x)^2-(avg p y)^2

theorem phase_variance : phase_variance_stmt := by
  intro n p x y h
  have he (i j) : p i*p j * phaseGain x y i j =
      p i*p j - (p i*x i)*(p j*x j) - (p i*y i)*(p j*y j) := by
    unfold phaseGain
    ring
  unfold phaseAverage avg
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h]
  ring

def chord_stmt : Prop :=
  ∀ {n} {x y : Vec n}, (∀ i, (x i)^2 + (y i)^2 = 1) →
    ∀ i j, 0 ≤ phaseGain x y i j

theorem chord : chord_stmt := by
  intro n x y h i j
  unfold phaseGain
  linarith only [h i, h j, sq_nonneg (x i-x j), sq_nonneg (y i-y j)]

def tilted_phase_stmt : Prop :=
  ∀ {n} {p q x y : Vec n} {c : ℝ}, 0 ≤ c → (∀ i, 0 ≤ q i) →
    (∑ i, p i) = 1 → (∑ i, q i) = 1 → (∀ i, c*q i ≤ p i) →
    (∀ i, (x i)^2 + (y i)^2 = 1) →
      c^2*(1-(avg q x)^2-(avg q y)^2) ≤ 1-(avg p x)^2-(avg p y)^2

theorem tilted_phase : tilted_phase_stmt := by
  intro n p q x y c hc hq hp hu he h
  rw [← phase_variance x y hu, ← phase_variance x y hp]
  unfold phaseAverage
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (chord h i j)
  have hi := (mul_nonneg hc (hq i)).trans (he i)
  calc
    _ = (c*q i)*(c*q j) := by ring
    _ ≤ _ := mul_le_mul (he i) (he j) (mul_nonneg hc (hq j)) hi

def fourier_price_stmt : Prop :=
  ∀ {x δ c : ℝ}, 0 ≤ x → x^2 ≤ 1-c*δ →
    x ≤ Real.exp (-(c*δ)/2)

theorem fourier_price : fourier_price_stmt := by
  intro x δ c _ h
  have he : Real.exp (-(c*δ)/2)^2 = Real.exp (-(c*δ)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (Real.exp_pos _).le
  rw [he]
  linarith only [h, Real.add_one_le_exp (-(c*δ))]

/- Integrate a conditional crossing estimate at geometrically
increasing distances from either boundary. -/

def halve_sum_stmt : Prop :=
  ∀ (a : ℕ → ℝ), (∀ j, 0 ≤ a j) → (∀ j, 2*a (j+1) ≤ a j) →
    ∀ k, ∑ j ∈ range k, a j ≤ 2*a 0

theorem halve_sum : halve_sum_stmt := by
  intro a ha he k
  have h (m : ℕ) : (∑ j ∈ range m, a j) + 2*a m ≤ 2*a 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      linarith only [ih,he m]
  linarith only [h k,ha k]

def shell_price_stmt : Prop :=
  ∀ {r B : ℝ} (p f : ℕ → ℝ), 0 ≤ B → 0 ≤ r →
    (∀ j, 0 ≤ p j) → (∀ j, p j ≤ B*2^j*r) →
    (∀ j, f j ≤ 1/((2:ℝ)^j)^2) →
    ∀ k, ∑ j ∈ range k, p j*f j ≤ 2*B*r

theorem shell_price : shell_price_stmt := by
  intro r B p f hb hr hp hq hf k
  let a (j : ℕ) := B*r/2^j
  have ha (j) : 0 ≤ a j := by unfold a; positivity
  have he (j) : 2*a (j+1) ≤ a j := by
    unfold a
    rw [pow_succ]
    apply le_of_eq
    field_simp
  have ht (j) : p j*f j ≤ a j := by
    apply (mul_le_mul_of_nonneg_left (hf j) (hp j)).trans
    apply (mul_le_mul_of_nonneg_right (hq j) (by positivity)).trans
    unfold a
    apply le_of_eq
    field_simp
  apply (Finset.sum_le_sum fun j _ => ht j).trans
  apply (halve_sum a ha he k).trans
  simp only [a,pow_zero,div_one]
  exact le_of_eq (by ring)

def balanced_rate_stmt : Prop :=
  ∀ {L : ℝ}, 0 < L →
    L * Real.sqrt (1/L^6) = 1/L^2 ∧ (1/L^2)^3 = 1/L^6

theorem balanced_rate : balanced_rate_stmt := by
  intro L h
  have he : (1/L^3)^2 = 1/L^6 := by rw [div_pow, one_pow, ← pow_mul]
  rw [← he, Real.sqrt_sq (by positivity)]
  constructor <;> field_simp

def balance_lower_stmt : Prop :=
  ∀ {a w : ℝ}, 0 < a → 0 < w →
    w ≤ (max (a * Real.sqrt w) (1/a^2))^3

theorem balance_lower : balance_lower_stmt := by
  intro a w ha hw
  let M := max (a * Real.sqrt w) (1/a^2)
  have h1 : a * Real.sqrt w ≤ M := le_max_left _ _
  have h2 : 1/a^2 ≤ M := le_max_right _ _
  have h0 : 0 ≤ a * Real.sqrt w := by positivity
  have h3 := pow_le_pow_left₀ h0 h1 2
  rw [mul_pow, Real.sq_sqrt hw.le] at h3
  have he : w = a^2*w*(1/a^2) := by field_simp
  change w ≤ M^3
  rw [pow_succ]
  calc
    _ = _ := he
    _ ≤ _ := mul_le_mul h3 h2 (by positivity) (sq_nonneg _)

/- A translation writes the sign. The error in the average drift
can include the entire action of one opposing player. -/

def write_margin_stmt : Prop :=
  ∀ {m z u r K w N : ℝ}, 0 < N → 8 ≤ N → 0 < K → 0 < w →
    |m| ≤ K*w/8 → |z| ≤ K*w/8 → |u| ≤ 2*K*w/N → 0 ≤ r →
    K*w/2 ≤ m + z + K*w + u + r

theorem write_margin : write_margin_stmt := by
  intro m z u r K w N hn hs hk hw hm hz hu hr
  have hq : 2*K*w/N ≤ K*w/4 := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hs (mul_pos hk hw).le]
  rw [abs_le] at hm hz hu
  linarith

def persists_after_write_stmt : Prop :=
  ∀ {m z u r K w N : ℝ}, 0 < N → 8 ≤ N → 0 < K → 0 < w → 4 ≤ N*w →
    |m| ≤ K*w/8 → |z| ≤ K*w/8 → |u| ≤ 2*K*w/N → 0 ≤ r →
    0 < m + z + K*w + u + r - K/N

theorem persists_after_write : persists_after_write_stmt := by
  intro m z u r K w N hn hs hk hw he hm hz hu hr
  have hx : K/N ≤ K*w/4 := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left he hk.le]
  linarith only [write_margin hn hs hk hw hm hz hu hr, hx, mul_pos hk hw]

def threshold_miss_stmt : Prop :=
  ∀ {a b r δ : ℝ}, 0 < δ → 2*δ < r → |a| ≤ δ → r ≤ |a+b| →
    r/2 ≤ |b|

theorem threshold_miss : threshold_miss_stmt := by
  intro a b r δ _ h ha hb
  linarith only [h, ha, hb, abs_add_le a b]

def success_loss_stmt : Prop :=
  ∀ {n} {w p e : Vec n} {t K : ℝ}, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ i, e i ≤ 2*K^2*(t + p i)) →
    avg w e ≤ 2*K^2*(t + avg w p)

theorem success_loss : success_loss_stmt := by
  intro n w p e t K h hu he
  have hv (i) : w i * e i ≤ 2*K^2*(w i*t + w i*p i) := by
    apply (mul_le_mul_of_nonneg_left (he i) (h i)).trans
    exact le_of_eq (by ring)
  have hs := Finset.sum_le_sum (s := univ) fun i _ => hv i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hu, one_mul] at hs
  exact hs

def sign_rate_stmt : Prop :=
  ∀ {n k b m l a} {f : Experiment n k b} {g : Experiment m l a}
    {K z V C D L r : ℝ}, 0 ≤ K → 0 ≤ C → 0 ≤ D →
    Verified f K z C V → Verified g K z D V →
    prediction f ≤ L*r → prediction g ≤ L*r →
    discrepancy f z ≤ L*r → discrepancy g z ≤ L*r → meanLoss f ≤ L*r →
    value g K - value f K ≤ (C+D+2*K+1)*L*r

theorem sign_rate : sign_rate_stmt := by
  intro n k b m l a f g K z V C D L r hk hc hd hf hg pf pg df dg lf
  have h := deviation_bound hk hf hg
  unfold exposure at h
  linarith only [h, mul_le_mul_of_nonneg_left pf hc, mul_le_mul_of_nonneg_left pg hd,
    mul_le_mul_of_nonneg_left df hk, mul_le_mul_of_nonneg_left dg hk, lf]

end

end FlowGames

-- Public statement comparisons and dependency reports.
example : FlowGames.cell_identity_stmt := FlowGames.cell_identity
#print axioms FlowGames.cell_identity
example : FlowGames.work_identity_stmt := FlowGames.work_identity
#print axioms FlowGames.work_identity
example : FlowGames.predictable_gain_stmt := FlowGames.predictable_gain
#print axioms FlowGames.predictable_gain
example : FlowGames.cell_optimum_stmt := FlowGames.cell_optimum
#print axioms FlowGames.cell_optimum
example : FlowGames.sharp_prediction_stmt := FlowGames.sharp_prediction
#print axioms FlowGames.sharp_prediction
example : FlowGames.replace_prize_stmt := FlowGames.replace_prize
#print axioms FlowGames.replace_prize
example : FlowGames.empirical_charge_stmt := FlowGames.empirical_charge
#print axioms FlowGames.empirical_charge
example : FlowGames.path_identity_stmt := FlowGames.path_identity
#print axioms FlowGames.path_identity
example : FlowGames.payment_identity_stmt := FlowGames.payment_identity
#print axioms FlowGames.payment_identity
example : FlowGames.payment_control_stmt := FlowGames.payment_control
#print axioms FlowGames.payment_control
example : FlowGames.nonnegative_loss_stmt := FlowGames.nonnegative_loss
#print axioms FlowGames.nonnegative_loss
example : FlowGames.deviation_bound_stmt := FlowGames.deviation_bound
#print axioms FlowGames.deviation_bound
example : FlowGames.toy_verified_stmt := FlowGames.toy_verified
#print axioms FlowGames.toy_verified
example : FlowGames.gain_attained_stmt := FlowGames.gain_attained
#print axioms FlowGames.gain_attained
example : FlowGames.branch_discrepancy_stmt := FlowGames.branch_discrepancy
#print axioms FlowGames.branch_discrepancy
example : FlowGames.write_loss_stmt := FlowGames.write_loss
#print axioms FlowGames.write_loss
example : FlowGames.population_test_stmt := FlowGames.population_test
#print axioms FlowGames.population_test
example : FlowGames.flat_exponent_stmt := FlowGames.flat_exponent
#print axioms FlowGames.flat_exponent
example : FlowGames.flat_cost_stmt := FlowGames.flat_cost
#print axioms FlowGames.flat_cost
example : FlowGames.flat_separation_stmt := FlowGames.flat_separation
#print axioms FlowGames.flat_separation
example : FlowGames.dominance_stmt := FlowGames.dominance
#print axioms FlowGames.dominance
example : FlowGames.large_power_stmt := FlowGames.large_power
#print axioms FlowGames.large_power
example : FlowGames.not_polynomial_stmt := FlowGames.not_polynomial
#print axioms FlowGames.not_polynomial
example : FlowGames.diagonal_fee_stmt := FlowGames.diagonal_fee
#print axioms FlowGames.diagonal_fee
example : FlowGames.no_uniform_modulus_stmt := FlowGames.no_uniform_modulus
#print axioms FlowGames.no_uniform_modulus
example : FlowGames.excluded_prize_stmt := FlowGames.excluded_prize
#print axioms FlowGames.excluded_prize
example : FlowGames.nonmonotone_pair_stmt := FlowGames.nonmonotone_pair
#print axioms FlowGames.nonmonotone_pair
example : FlowGames.heat_selector_stmt := FlowGames.heat_selector
#print axioms FlowGames.heat_selector
example : FlowGames.positive_branch_stmt := FlowGames.positive_branch
#print axioms FlowGames.positive_branch
example : FlowGames.empirical_variation_stmt := FlowGames.empirical_variation
#print axioms FlowGames.empirical_variation
example : FlowGames.variation_scale_stmt := FlowGames.variation_scale
#print axioms FlowGames.variation_scale
example : FlowGames.product_generator_stmt := FlowGames.product_generator
#print axioms FlowGames.product_generator
example : FlowGames.discrete_variation_stmt := FlowGames.discrete_variation
#print axioms FlowGames.discrete_variation
example : FlowGames.dependent_prize_stmt := FlowGames.dependent_prize
#print axioms FlowGames.dependent_prize
example : FlowGames.curvature_stmt := FlowGames.curvature
#print axioms FlowGames.curvature
example : FlowGames.effort_range_stmt := FlowGames.effort_range
#print axioms FlowGames.effort_range
example : FlowGames.transformed_cost_stmt := FlowGames.transformed_cost
#print axioms FlowGames.transformed_cost
example : FlowGames.inverse_convex_stmt := FlowGames.inverse_convex
#print axioms FlowGames.inverse_convex
example : FlowGames.variance_floor_stmt := FlowGames.variance_floor
#print axioms FlowGames.variance_floor
example : FlowGames.variance_half_stmt := FlowGames.variance_half
#print axioms FlowGames.variance_half
example : FlowGames.expense_cap_stmt := FlowGames.expense_cap
#print axioms FlowGames.expense_cap
example : FlowGames.separate_factors_stmt := FlowGames.separate_factors
#print axioms FlowGames.separate_factors
example : FlowGames.noisy_bridge_stmt := FlowGames.noisy_bridge
#print axioms FlowGames.noisy_bridge
example : FlowGames.bridge_mean_square_stmt := FlowGames.bridge_mean_square
#print axioms FlowGames.bridge_mean_square
example : FlowGames.independent_limit_stmt := FlowGames.independent_limit
#print axioms FlowGames.independent_limit
example : FlowGames.product_test_stmt := FlowGames.product_test
#print axioms FlowGames.product_test
example : FlowGames.flow_witness_stmt := FlowGames.flow_witness
#print axioms FlowGames.flow_witness
example : FlowGames.bridge_projection_stmt := FlowGames.bridge_projection
#print axioms FlowGames.bridge_projection
example : FlowGames.distinct_couplings_stmt := FlowGames.distinct_couplings
#print axioms FlowGames.distinct_couplings
example : FlowGames.conditional_squares_stmt := FlowGames.conditional_squares
#print axioms FlowGames.conditional_squares
example : FlowGames.projection_saves_stmt := FlowGames.projection_saves
#print axioms FlowGames.projection_saves
example : FlowGames.affine_projection_stmt := FlowGames.affine_projection
#print axioms FlowGames.affine_projection
example : FlowGames.conditional_interval_stmt := FlowGames.conditional_interval
#print axioms FlowGames.conditional_interval
example : FlowGames.squares_bound_stmt := FlowGames.squares_bound
#print axioms FlowGames.squares_bound
example : FlowGames.cauchy_stmt := FlowGames.cauchy
#print axioms FlowGames.cauchy
example : FlowGames.hellinger_test_stmt := FlowGames.hellinger_test
#print axioms FlowGames.hellinger_test
example : FlowGames.point_entropy_stmt := FlowGames.point_entropy
#print axioms FlowGames.point_entropy
example : FlowGames.entropy_dominates_stmt := FlowGames.entropy_dominates
#print axioms FlowGames.entropy_dominates
example : FlowGames.entropy_change_stmt := FlowGames.entropy_change
#print axioms FlowGames.entropy_change
example : FlowGames.cell_entropy_stmt := FlowGames.cell_entropy
#print axioms FlowGames.cell_entropy
example : FlowGames.entropy_transport_stmt := FlowGames.entropy_transport
#print axioms FlowGames.entropy_transport
example : FlowGames.frequency_center_stmt := FlowGames.frequency_center
#print axioms FlowGames.frequency_center
example : FlowGames.energy_delta_stmt := FlowGames.energy_delta
#print axioms FlowGames.energy_delta
example : FlowGames.frequency_growth_stmt := FlowGames.frequency_growth
#print axioms FlowGames.frequency_growth
example : FlowGames.log_decay_stmt := FlowGames.log_decay
#print axioms FlowGames.log_decay
example : FlowGames.integrated_frequency_stmt := FlowGames.integrated_frequency
#print axioms FlowGames.integrated_frequency
example : FlowGames.persistence_stmt := FlowGames.persistence
#print axioms FlowGames.persistence
example : FlowGames.guard_threshold_stmt := FlowGames.guard_threshold
#print axioms FlowGames.guard_threshold
example : FlowGames.variation_window_stmt := FlowGames.variation_window
#print axioms FlowGames.variation_window
example : FlowGames.common_reconstruction_stmt := FlowGames.common_reconstruction
#print axioms FlowGames.common_reconstruction
example : FlowGames.grid_read_stmt := FlowGames.grid_read
#print axioms FlowGames.grid_read
example : FlowGames.preserve_record_stmt := FlowGames.preserve_record
#print axioms FlowGames.preserve_record
example : FlowGames.finite_tracking_stmt := FlowGames.finite_tracking
#print axioms FlowGames.finite_tracking
example : FlowGames.uniform_translate_stmt := FlowGames.uniform_translate
#print axioms FlowGames.uniform_translate
example : FlowGames.second_supplier_stmt := FlowGames.second_supplier
#print axioms FlowGames.second_supplier
example : FlowGames.tagged_independence_stmt := FlowGames.tagged_independence
#print axioms FlowGames.tagged_independence
example : FlowGames.quantile_stability_stmt := FlowGames.quantile_stability
#print axioms FlowGames.quantile_stability
example : FlowGames.center_sum_stmt := FlowGames.center_sum
#print axioms FlowGames.center_sum
example : FlowGames.spread_formula_stmt := FlowGames.spread_formula
#print axioms FlowGames.spread_formula
example : FlowGames.spread_translate_stmt := FlowGames.spread_translate
#print axioms FlowGames.spread_translate
example : FlowGames.tag_removed_stmt := FlowGames.tag_removed
#print axioms FlowGames.tag_removed
example : FlowGames.drift_cancel_stmt := FlowGames.drift_cancel
#print axioms FlowGames.drift_cancel
example : FlowGames.compensation_stmt := FlowGames.compensation
#print axioms FlowGames.compensation
example : FlowGames.phase_variance_stmt := FlowGames.phase_variance
#print axioms FlowGames.phase_variance
example : FlowGames.chord_stmt := FlowGames.chord
#print axioms FlowGames.chord
example : FlowGames.tilted_phase_stmt := FlowGames.tilted_phase
#print axioms FlowGames.tilted_phase
example : FlowGames.fourier_price_stmt := FlowGames.fourier_price
#print axioms FlowGames.fourier_price
example : FlowGames.halve_sum_stmt := FlowGames.halve_sum
#print axioms FlowGames.halve_sum
example : FlowGames.shell_price_stmt := FlowGames.shell_price
#print axioms FlowGames.shell_price
example : FlowGames.balanced_rate_stmt := FlowGames.balanced_rate
#print axioms FlowGames.balanced_rate
example : FlowGames.balance_lower_stmt := FlowGames.balance_lower
#print axioms FlowGames.balance_lower
example : FlowGames.write_margin_stmt := FlowGames.write_margin
#print axioms FlowGames.write_margin
example : FlowGames.persists_after_write_stmt := FlowGames.persists_after_write
#print axioms FlowGames.persists_after_write
example : FlowGames.threshold_miss_stmt := FlowGames.threshold_miss
#print axioms FlowGames.threshold_miss
example : FlowGames.success_loss_stmt := FlowGames.success_loss
#print axioms FlowGames.success_loss
example : FlowGames.sign_rate_stmt := FlowGames.sign_rate
#print axioms FlowGames.sign_rate

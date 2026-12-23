import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.Greedy070
open Real

noncomputable section

-- Decoy A beats O and B with probability 1-q. Truth lowers A against O
-- to 1-2q and reverses A against B. In both models B ties O.
def q (η : ℝ) := (η+1) / exp (η-6)
def a (η : ℝ) := 1/2 - q η
def p (η : ℝ) := η / exp (η * a η)
def o (η : ℝ) := 1 - p η - q η
def Z (η : ℝ) := 1 + η - p η
def T (η : ℝ) := ⌊1 / (16*q η)⌋₊

variable {η : ℝ}

lemma tiny (h : 64 ≤ η) : 0 < q η ∧ η*q η ≤ 1/4 ∧ q η ≤ 1/256 := by
  have hs : 0 < η := by linarith
  have hu := pow_le_pow_left₀ (by linarith : 0 ≤ η/4 - 3/2 + 1)
    (add_one_le_exp (η/4-3/2)) 4
  rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ) * (η/4-3/2) = η-6 by norm_num; ring] at hu
  have ht : 3 * η ≤ (η/4-3/2+1)^2 := by nlinarith
  have ht' := pow_le_pow_left₀ (by positivity) ht 2
  have hp : 0 < q η := by unfold q; positivity
  have hy : η*q η ≤ 1/4 := by
    rw [q, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨hp,hy,by nlinarith⟩

lemma rare (h : 64 ≤ η) : p η ≤ 1/16 := by
  have he : 0 < η := by linarith
  have ha : η/2 - 1 ≤ η * a η := by unfold a; linarith [(tiny h).2.1]
  have hu := pow_le_pow_left₀ (by linarith : 0 ≤ η/6-1/3+1) (add_one_le_exp (η/6-1/3)) 3
  rw [← Real.exp_nat_mul, show ((3:ℕ):ℝ)*(η/6-1/3) = η/2-1 by norm_num; ring] at hu
  have ht := pow_le_pow_left₀ (show 0 ≤ η/6 by positivity) (show η/6 ≤ η/6-1/3+1 by linarith) 3
  have hc := mul_le_mul_of_nonneg_left (by nlinarith : 3456 ≤ η^2) he.le
  rw [p,div_le_iff₀ (exp_pos _)]
  linarith [Real.exp_le_exp.mpr ha]

theorem admissible (h : 64 ≤ η) :
    0 < a η ∧ a η < 1/2 ∧ 0 < p η ∧ p η ≤ 1/2 ∧ 0 < q η ∧ q η ≤ 1/32 ∧
    0 < o η ∧ η ≤ Z η ∧ Z η ≤ η+1 := by
  have hs : 0 < η := by linarith
  obtain ⟨hq,_,hu⟩ := tiny h
  have hp : 0 < p η := by unfold p; positivity
  have hp' := rare h
  refine ⟨?_, ?_, hp, by linarith, hq, by linarith, ?_, ?_, ?_⟩
  · unfold a; linarith
  · unfold a; linarith
  · unfold o; linarith
  · unfold Z; linarith
  · unfold Z; linarith

lemma clock_bounds (h : 64 ≤ η) :
    2 ≤ T η ∧ (T η:ℝ)*q η ≤ 1/16 ∧ exp (η-6) ≤ 32*(η+1)*(T η:ℝ) := by
  obtain ⟨_,_,_,_,hq,hu,_⟩ := admissible h
  have hz : 0 < 16*q η := by positivity
  have hm : (2:ℝ) ≤ 1 / (16*q η) := (le_div_iff₀ hz).mpr (by linarith)
  have ht : 2 ≤ T η := Nat.le_floor (by simpa using hm)
  have hh := (le_div_iff₀ hz).mp (Nat.floor_le (by positivity : 0 ≤ 1 / (16*q η)))
  have hx := (div_lt_iff₀ hz).mp (Nat.lt_floor_add_one (1/(16*q η)))
  change (T η:ℝ) * _ ≤ _ at hh
  change 1 < ((T η:ℝ)+1) * _ at hx
  refine ⟨ht, by linarith, ?_⟩
  have ha : 2 ≤ (T η:ℝ) := by exact_mod_cast ht
  have hb : 1 ≤ 32*(T η:ℝ)*q η := by nlinarith
  rw [q, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at hb
  linarith

def cost (x p : ℝ) := x * log (x/p)
def value (η x y z : ℝ) :=
  η*a η*x - (cost x (p η) + cost y (q η) + cost z (o η))

lemma tangent {x r y : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hy : 0 < y) :
    x * log (y/r) + x - y ≤ cost x r := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, cost]
    linarith
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) hx
  rw [log_div hy.ne' h.ne', mul_sub x (y/x) 1, mul_div_cancel₀ _ h.ne'] at ht
  rw [cost, log_div h.ne' hr.ne', log_div hy.ne' hr.ne']
  linarith

lemma ratios (h : 64 ≤ η) :
    log ((η / Z η) / p η) = η * a η - log (Z η) ∧
    log ((q η / Z η) / q η) = -log (Z η) ∧
    log ((o η / Z η) / o η) = -log (Z η) := by
  obtain ⟨_,_,hp,_,hq,_,ho,hz,_⟩ := admissible h
  have hη : 0 < η := by linarith
  have hZ : 0 < Z η := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [log_div (by positivity) hp.ne', log_div hη.ne' hZ.ne', p,
      log_div hη.ne' (exp_pos _).ne', log_exp]
    ring
  · rw [log_div (by positivity) hq.ne', log_div hq.ne' hZ.ne']
    ring
  · rw [log_div (by positivity) ho.ne', log_div ho.ne' hZ.ne']
    ring

lemma total (h : 64 ≤ η) : η / Z η + q η / Z η + o η / Z η = 1 := by
  have hz := (admissible h).2.2.2.2.2.2.2.1
  have hz' : 0 < Z η := by linarith
  rw [← add_div, ← add_div, div_eq_iff hz'.ne']
  unfold o Z
  ring

theorem equilibrium (h : 64 ≤ η) :
    value η (η/Z η) (q η/Z η) (o η/Z η) = log (Z η) ∧
    ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 → value η x y z ≤ log (Z η) := by
  obtain ⟨_,_,hp,_,hq,_,ho,hz,_⟩ := admissible h
  have he : 0 < η := by linarith
  have hu : 0 < Z η := by linarith
  obtain ⟨ha,hb,hc⟩ := ratios h
  constructor
  · rw [value, cost, cost, cost, ha, hb, hc]
    linarith [congrArg (fun x : ℝ => x * log (Z η)) (total h)]
  intro x y z hx hy hz' heq
  have tx := tangent hx hp (div_pos he hu)
  have ty := tangent hy hq (div_pos hq hu)
  have tz := tangent hz' ho (div_pos ho hu)
  rw [ha] at tx
  rw [hb] at ty
  rw [hc] at tz
  unfold value
  linarith [total h, congrArg (fun x : ℝ => x * log (Z η)) heq]

-- The true pure-B best-response test, in units of η times the value gap.
def exploit (η : ℝ) :=
  η*a η*(η/Z η) + (cost (η/Z η) (p η) + cost (q η/Z η) (q η) +
    cost (o η/Z η) (o η)) - log (1/q η)

theorem exploitation (h : 64 ≤ η) : 3 ≤ exploit η := by
  obtain ⟨_,_,_,_,hq,_,_,hz,hz'⟩ := admissible h
  have he : 0 < η := by linarith
  have hu : 0 < Z η := by linarith
  have hq' : log (1 / q η) = η-6-log (η+1) := by
    rw [one_div, log_inv, q, log_div (by positivity) (exp_pos _).ne', log_exp]
    ring
  have ha : η-2 ≤ 2*η*a η := by
    unfold a
    linarith [(tiny h).2.1]
  have hb : η-3 ≤ 2*η*a η*(η/Z η) := by
    rw [← mul_div_assoc, le_div_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_right ha he.le]
  have hu' := (equilibrium h).1
  unfold value at hu'
  rw [exploit, hq']
  linarith [log_le_log hu hz']


end

example : ∀ {η : ℝ}, 64 ≤ η → 0 < a η ∧ a η < 1/2 ∧ 0 < p η ∧ p η ≤ 1/2 ∧ 0 < q η ∧ q η ≤ 1/32 ∧ 0 < o η ∧ η ≤ Z η ∧ Z η ≤ η+1 := FrontierRL.Greedy070.admissible
#print axioms FrontierRL.Greedy070.admissible
example : ∀ {η : ℝ}, 64 ≤ η → 2 ≤ T η ∧ (T η:ℝ)*q η ≤ 1/16 ∧ exp (η-6) ≤ 32*(η+1)*(T η:ℝ) := FrontierRL.Greedy070.clock_bounds
#print axioms FrontierRL.Greedy070.clock_bounds
example : ∀ {η : ℝ}, 64 ≤ η → value η (η/Z η) (q η/Z η) (o η/Z η) = log (Z η) ∧ ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 → value η x y z ≤ log (Z η) := FrontierRL.Greedy070.equilibrium
#print axioms FrontierRL.Greedy070.equilibrium
example : ∀ {η : ℝ}, 64 ≤ η → 3 ≤ exploit η := FrontierRL.Greedy070.exploitation
#print axioms FrontierRL.Greedy070.exploitation
end FrontierRL.Greedy070

namespace FrontierRL.Greedy070
open Real

noncomputable section
variable {η : ℝ}

lemma ordinary (h : 64 ≤ η) : 9/10 ≤ o η ∧ o η ≤ 1 := by
  obtain ⟨_,_,hp,_,hq,hu,_⟩ := admissible h
  unfold o
  constructor <;> linarith [rare h]

-- Odds for the true entropy-regularized equilibrium against itself.
def gainA (η y : ℝ) := a η - q η - (2*a η-q η)*y
def gainB (η x : ℝ) := (2*a η-q η)*x

def response (η x y z : ℝ) : Prop :=
  x * o η = z * p η * exp (η * gainA η y) ∧
  y * o η = z * q η * exp (η * gainB η x)

lemma y_small (h : 64 ≤ η) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : x + y + z = 1) (he : response η x y z) (hx' : x ≤ 1/2) : η*y ≤ 2 := by
  have hs : 0 < η := by linarith
  obtain ⟨_,_,_,_,hq,_,ho,_⟩ := admissible h
  have hb : gainB η x ≤ 1/2 := by
    unfold gainB a
    nlinarith
  have hh : y * o η ≤ q η * exp (η/2) := by
    rw [he.2]
    exact mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (by nlinarith)) (exp_pos _).le hq.le
  have hq' : q η * exp (η/2) = (η+1)/exp (η/2-6) := by
    rw [q, show η-6 = (η/2-6) + η/2 by ring, exp_add]
    field_simp
  rw [hq',le_div_iff₀ (exp_pos _)] at hh
  have hu := pow_le_pow_left₀ (by linarith : 0 ≤ η/8-3/2+1) (add_one_le_exp (η/8-3/2)) 4
  rw [← exp_nat_mul, show ((4:ℕ):ℝ)*(η/8-3/2) = η/2-6 by norm_num; ring] at hu
  have hh' : 4*η/5 ≤ (η/8-3/2+1)^2 := by nlinarith
  have hb' : (4*η/5)^2 ≤ exp (η/2-6) := (pow_le_pow_left₀ (by positivity) hh' 2).trans
    (by linarith)
  have hd := mul_le_mul_of_nonneg_left (mul_le_mul (ordinary h).1 hb'
    (sq_nonneg _) ho.le) hy
  have hdy : y * η^2 * (72/125) ≤ η+1 := by linarith
  apply le_of_mul_le_mul_left _ hs
  linarith

lemma z_small (h : 64 ≤ η) {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : response η x y z) (hy' : η*y ≤ 2) : 2*z ≤ x := by
  have hs : 0 < η := by linarith
  have hq := (tiny h).1
  have hg : -3 ≤ η * gainA η y - η * a η := by
    have hu : a η - q η - y ≤ gainA η y := by unfold gainA a; nlinarith
    linarith [mul_le_mul_of_nonneg_left hu hs.le,(tiny h).2.1]
  have hl : 1/32 ≤ exp (-3) := by
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -1/4+1) (add_one_le_exp (-1/4)) 12
    rw [← exp_nat_mul] at u
    norm_num at u
    linarith
  have hu : 2 ≤ η * exp (η * gainA η y - η * a η) := by
    nlinarith [hl.trans (Real.exp_le_exp.mpr hg)]
  have hr : 2 * z ≤ x * o η := by
    rw [he.1, p]
    have h' := mul_le_mul_of_nonneg_left hu hz
    rw [exp_sub] at h'
    convert h' using 1 <;> ring
  have hx : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_left _ (admissible h).2.2.2.2.2.2.1
    linarith
  exact hr.trans (mul_le_of_le_one_right hx (ordinary h).2)

theorem true_mass (h : 64 ≤ η) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x + y + z = 1) (he : response η x y z) : 1/2 ≤ x := by
  by_contra! h'
  have hu := y_small h hx hy ht he h'.le
  have hl := z_small h hy hz he hu
  nlinarith

theorem either_mass (h : 64 ≤ η) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x + y + z = 1) (he : response η x y z ∨ x = η/Z η) : 1/2 ≤ x := by
  rcases he with he|he
  · exact true_mass h hx hy hz ht he
  obtain ⟨_,_,_,_,_,_,_,hz',hu⟩ := admissible h
  rw [he,le_div_iff₀ (by linarith : 0 < Z η)]
  linarith

-- With two hypotheses the normalized width is the squared discrepancy divided
-- by one plus the accumulated squared discrepancy for this same model pair.
def budget (u : ℕ → ℝ) (k : ℕ) := 1 + ∑ j ∈ Finset.range k, u j
def mixed (u : ℕ → ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, u j / budget u j

lemma mixed_control (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (k : ℕ) :
    1 ≤ budget u k ∧ budget u k ≤ (k:ℝ)+1 ∧ mixed u k ≤ 2 * log (budget u k) := by
  induction k with
  | zero => simp [budget,mixed]
  | succ k ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    obtain ⟨hd,he⟩ := hu k
    have hp : 0 < budget u k := by linarith
    have ht : budget u (k+1) = budget u k + u k := by
      rw [budget,budget,Finset.sum_range_succ,add_assoc]
    rw [ht]
    push_cast
    refine ⟨by linarith, by linarith, ?_⟩
    have hs := log_le_sub_one_of_pos (div_pos hp (show 0 < budget u k + u k by linarith))
    rw [Real.log_div hp.ne' (by positivity)] at hs
    have hl : u k / budget u k ≤ 2 * (1 - budget u k / (budget u k + u k)) := by
      field_simp
      nlinarith
    unfold mixed at *
    rw [Finset.sum_range_succ]
    linarith

theorem mixed_dim (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (k : ℕ) :
    mixed u k ≤ 2 * log ((k:ℝ)+1) := by
  obtain ⟨ha,hb,hc⟩ := mixed_control u hu k
  linarith [log_le_log (by linarith : 0 < budget u k) hb]


-- On O-O (any label), then A-O with A winning, all later likelihood fits
-- strictly favor the decoy along every no-B, no-upset continuation.
-- A true bit below denotes a win by A over O, in either orientation.
def factor (r : ℝ) (wins : Bool) := if wins then 1-r else 1/2
def likelihood (r : ℝ) (w : ℕ → Bool) (k : ℕ) :=
  (1/2) * (1-r) * ∏ i ∈ Finset.range k, factor r (w i)

theorem strict_fit (h : 64 ≤ η) (w : ℕ → Bool) (k : ℕ) :
    likelihood (2*q η) w k < likelihood (q η) w k := by
  obtain ⟨hq,_,hu⟩ := tiny h
  have hp (i : ℕ) : 0 < factor (2*q η) (w i) := by unfold factor; split <;> linarith
  have he (i : ℕ) : factor (2*q η) (w i) ≤ factor (q η) (w i) := by
    unfold factor; split <;> linarith
  unfold likelihood
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (show 1/2*(1-2*q η) < 1/2*(1-q η) by
    linarith) (Finset.prod_pos (fun i _ => hp i)))
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => (hp i).le)
    (fun i _ => he i)) (by linarith)

-- Under decoy play, the four allowed ordered pairs are AA, AO, OA, OO.
def stay (η : ℝ) :=
  (η/Z η) * (p η + o η * (1-2*q η)) + (o η/Z η) * (o η + p η * (1-2*q η))

lemma stay_bound (h : 64 ≤ η) : 1-4*q η ≤ stay η := by
  obtain ⟨_,_,hp,_,hq,hu,ho,hz,_⟩ := admissible h
  have hs : 0 < η := by linarith
  have hZ : 0 < Z η := by linarith
  have h1 : 1-3*q η ≤ p η + o η*(1-2*q η) := by
    have he : p η + o η = 1-q η := by unfold o; ring
    nlinarith [(ordinary h).2]
  have h2 : 1-3*q η ≤ o η + p η*(1-2*q η) := by
    have he : p η + o η = 1-q η := by unfold o; ring
    nlinarith [rare h]
  have h3 : q η / Z η ≤ q η := (div_le_iff₀ hZ).mpr (by nlinarith)
  have h4 : 1-q η ≤ η/Z η + o η/Z η := by linarith [total h]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h1 (div_pos hs hZ).le)
    (mul_le_mul_of_nonneg_left h2 (div_pos ho hZ).le))
  rw [← add_mul]
  exact le_trans (by nlinarith : 1-4*q η ≤ (1-q η)*(1-3*q η))
    (mul_le_mul_of_nonneg_right h4 (by linarith))

def prefixMass (η x : ℝ) :=
  o η ^ 2 * (x * o η * (1-2*q η)) * stay η ^ (T η - 2)

theorem mass_bound (h : 64 ≤ η) {x : ℝ} (hx : 1/2 ≤ x) : 1/4 < prefixMass η x := by
  obtain ⟨_,_,_,_,hq,hu,ho,_⟩ := admissible h
  have hx' := (ordinary h).1
  have hs := stay_bound h
  have ht : 3/4 ≤ stay η ^ (T η - 2) := by
    have hu' := pow_le_pow_left₀ (by linarith : 0 ≤ 1-4*q η) hs (T η - 2)
    have hl := one_add_mul_le_pow (show -2 ≤ -(4*q η) by linarith) (T η - 2)
    rw [← sub_eq_add_neg] at hl
    have hh : ((T η-2:ℕ):ℝ) ≤ (T η:ℝ) := by exact_mod_cast Nat.sub_le (T η) 2
    linarith [mul_le_mul_of_nonneg_right hh hq.le,(clock_bounds h).2.1]
  have h1 : 1/2 * (9/10) ≤ x * o η := mul_le_mul hx hx' (by norm_num) (by linarith)
  have h2 : 1/2 * (9/10) * (15/16) ≤ x * o η * (1-2*q η) :=
    mul_le_mul h1 (by linarith) (by norm_num) (by linarith)
  have h3 := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) hx' 2)
    h2 (by norm_num) (sq_nonneg _)
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul h3 ht (by norm_num) (by linarith))

theorem every_rule (h : 64 ≤ η) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x + y + z = 1) (he : response η x y z ∨ x = η / Z η) :
    1/4 < prefixMass η x ∧ ∀ w : ℕ → Bool, ∀ k, likelihood (2*q η) w k < likelihood (q η) w k :=
  ⟨mass_bound h (either_mass h hx hy hz ht he),strict_fit h⟩

lemma many (h : 64 ≤ η) : 4 ≤ T η := by
  obtain ⟨hq,_,hu⟩ := tiny h
  have hs : (4:ℝ) ≤ 1 / (16*q η) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact Nat.le_floor (by simpa using hs)

theorem strict_necessary (h : 64 ≤ η) {f D : ℝ} (hf : 0 < f)
    (hd : D ≤ 2*log ((T η:ℝ)+1))
    (hfit : ((T η:ℝ)-2) * (exploit η / η) ≤ f * (D + log 4) * log (8 * T η)) :
    exp (η-6) ≤ 64 * (η+1) * η^3 * f := by
  have hs : 4 ≤ (T η:ℝ) := by exact_mod_cast many h
  have he : 0 < η := by linarith
  obtain ⟨_,hq,ht'⟩ := clock_bounds h
  have hx : 8 * (T η:ℝ) ≤ exp η := by
    rw [q, ← mul_div_assoc, div_le_iff₀ (exp_pos _)] at hq
    have hy : exp (η-6) ≤ exp η := exp_le_exp.mpr (by linarith)
    nlinarith
  have hu := (log_le_iff_le_exp (by linarith : 0 < 8*(T η:ℝ))).mpr hx
  have hd' := log_le_log (by linarith : 0 < (T η:ℝ)+1)
    (by linarith : (T η:ℝ)+1 ≤ 8*(T η:ℝ))
  have hl : 0 ≤ log (8*T η) := log_nonneg (by linarith)
  have hk : log 4 ≤ η := by linarith [log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))]
  have hD : D + log 4 ≤ 3*η := by linarith
  have hq' : ((T η:ℝ)-2) * (exploit η / η) ≤ f*(3*η)*η :=
    hfit.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hf.le) hl).trans
      (mul_le_mul_of_nonneg_left hu (by positivity)))
  rw [← mul_div_assoc, div_le_iff₀ he] at hq'
  have hv : (T η:ℝ) ≤ 2 * η^3 * f := by
    nlinarith [exploitation h]
  linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 32*(η+1))]

end


example : ∀ {η : ℝ}, 64 ≤ η → ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 → response η x y z → 1/2 ≤ x := FrontierRL.Greedy070.true_mass
#print axioms FrontierRL.Greedy070.true_mass
example : ∀ u : ℕ → ℝ, (∀ j, 0 ≤ u j ∧ u j ≤ 1) → ∀ k, mixed u k ≤ 2 * log ((k:ℝ)+1) := FrontierRL.Greedy070.mixed_dim
#print axioms FrontierRL.Greedy070.mixed_dim
example : ∀ {η : ℝ}, 64 ≤ η → 1-4*q η ≤ stay η := FrontierRL.Greedy070.stay_bound
#print axioms FrontierRL.Greedy070.stay_bound
example : ∀ {η : ℝ}, 64 ≤ η → ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 → (response η x y z ∨ x = η / Z η) → 1/4 < prefixMass η x ∧ ∀ w : ℕ → Bool, ∀ k, likelihood (2*q η) w k < likelihood (q η) w k := FrontierRL.Greedy070.every_rule
#print axioms FrontierRL.Greedy070.every_rule
example : ∀ {η : ℝ}, 64 ≤ η → ∀ {f D : ℝ}, 0 < f → D ≤ 2*log ((T η:ℝ)+1) → ((T η:ℝ)-2) * (exploit η / η) ≤ f * (D + log 4) * log (8 * T η) → exp (η-6) ≤ 64 * (η+1) * η^3 * f := FrontierRL.Greedy070.strict_necessary
#print axioms FrontierRL.Greedy070.strict_necessary

end FrontierRL.Greedy070

namespace FrontierRL.Greedy070
open Real

noncomputable section
variable {η : ℝ}

-- Entropic maximization for a three-action best response, including boundary policies.
lemma tangent_eq {x r y : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hy : 0 < y)
    (he : cost x r ≤ x * log (y/r) + x - y) : x = y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, cost] at he
    linarith
  by_contra hne
  have hu : y/x ≠ 1 := fun e => hne ((div_eq_one_iff_eq h.ne').mp e).symm
  have ht := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hy h) hu) h
  rw [log_div hy.ne' h.ne', mul_sub x (y/x) 1, mul_div_cancel₀ _ h.ne'] at ht
  rw [cost, log_div h.ne' hr.ne', log_div hy.ne' hr.ne'] at he
  linarith

def reg (η x y z : ℝ) := cost x (p η) + cost y (q η) + cost z (o η)
def obj (η u v x y z : ℝ) := η * (u*x + v*y) - reg η x y z

def maximizes (η u v x y z : ℝ) : Prop :=
  ∀ X Y W : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ W → X+Y+W = 1 → obj η u v X Y W ≤ obj η u v x y z

lemma tilt (h : 64 ≤ η) {x y z u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x+y+z = 1) (hm : maximizes η u v x y z) :
    x*o η = z*p η*exp (η*u) ∧ y*o η = z*q η*exp (η*v) := by
  obtain ⟨_,_,hp,_,hq,_,ho,_⟩ := admissible h
  let r := p η * exp (η*u) + q η * exp (η*v) + o η
  have hr : 0 < r := by unfold r; positivity
  let X := p η * exp (η*u)/r
  let Y := q η * exp (η*v)/r
  let W := o η/r
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hW : 0 < W := by unfold W; positivity
  have hTotal : X+Y+W = 1 := by
    unfold X Y W
    rw [← add_div, ← add_div]
    exact div_self hr.ne'
  have hlx : log (X / p η) = η*u - log r := by
    unfold X
    rw [log_div hX.ne' hp.ne', log_div (by positivity) hr.ne',
      log_mul hp.ne' (exp_pos _).ne', log_exp]
    ring
  have hly : log (Y / q η) = η*v - log r := by
    unfold Y
    rw [log_div hY.ne' hq.ne', log_div (by positivity) hr.ne',
      log_mul hq.ne' (exp_pos _).ne', log_exp]
    ring
  have hlz : log (W / o η) = -log r := by
    unfold W
    rw [log_div hW.ne' ho.ne', log_div ho.ne' hr.ne']
    ring
  have hX' := tangent hx hp hX
  have hY' := tangent hy hq hY
  have hZ' := tangent hz ho hW
  have hleft := hm X Y W hX.le hY.le hW.le hTotal
  have hbound : reg η x y z ≤ x * log (X/p η) + y * log (Y/q η) + z * log (W/o η) := by
    unfold obj reg at hleft
    unfold reg
    rw [cost, cost, cost, hlx, hly, hlz] at hleft
    rw [hlx,hly,hlz]
    linarith [congrArg (fun a : ℝ => a * log r) ht,congrArg (fun a : ℝ => a * log r) hTotal]
  unfold reg at hbound
  have ex : x = X := tangent_eq hx hp hX (by linarith)
  have ey : y = Y := tangent_eq hy hq hY (by linarith)
  have ez : z = W := tangent_eq hz ho hW (by linarith)
  rw [ex,ey,ez]
  unfold X Y W
  constructor <;> ring

-- Payoff in units of η relative to 1/2. The first triple is the row player.
def game (η x y z X Y W : ℝ) :=
  η * (a η * (y*X - x*Y) + (a η-q η) * (x*W - z*X)) - reg η x y z + reg η X Y W

lemma game_shift {x y z X Y W : ℝ} (ht : x+y+z = 1) (ht' : X+Y+W = 1) :
    game η X Y W x y z =
      obj η (gainA η y) (gainB η x) X Y W - η*(a η - q η)*x + reg η x y z := by
  unfold game obj gainA gainB
  rw [show z = 1-x-y by linarith, show W = 1-X-Y by linarith]
  ring

theorem self_response (h : 64 ≤ η) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x+y+z = 1)
    (hm : ∀ X Y W : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ W → X+Y+W = 1 →
      game η X Y W x y z ≤ game η x y z x y z) : response η x y z := by
  apply tilt h hx hy hz ht
  intro X Y W hX hY hW hs
  have hu := hm X Y W hX hY hW hs
  rw [game_shift ht hs, game_shift ht ht] at hu
  linarith

theorem deviation (h : 64 ≤ η) :
    game η (η/Z η) (q η/Z η) (o η/Z η) 0 1 0 ≤ -3 := by
  have hr : game η (η/Z η) (q η/Z η) (o η/Z η) 0 1 0 = -exploit η := by
    unfold game reg exploit cost
    ring
  linarith [exploitation h]

end


example : ∀ {η : ℝ}, 64 ≤ η → ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z = 1 → (∀ X Y W : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ W → X+Y+W = 1 → game η X Y W x y z ≤ game η x y z x y z) → response η x y z := FrontierRL.Greedy070.self_response
#print axioms FrontierRL.Greedy070.self_response
example : ∀ {η : ℝ}, 64 ≤ η → game η (η/Z η) (q η/Z η) (o η/Z η) 0 1 0 ≤ -3 := FrontierRL.Greedy070.deviation
#print axioms FrontierRL.Greedy070.deviation

end FrontierRL.Greedy070

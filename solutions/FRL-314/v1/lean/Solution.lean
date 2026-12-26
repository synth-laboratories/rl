import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
# An equal pilot and a single allocation update

A count vector in a Bernoulli batch has independent binomial entries.
The second batch uses the actual conditional law given the first one.
The exponential comparisons are made only after covering a selected
allocation by its event in a fixed experiment.

The principal results are strict_gain and compact_gain on the two-batch
risk, and sharp_oracle_price and no_fixed_gain on general sampling rules.
The latter comparison uses the variational static benchmark, with an
explicit realization of rounded uniform sampling on Bernoulli tapes.

All logarithms are natural. Exponents are stated by eventual exponential
bounds, which implement the lower limit also when an error is zero.
-/

open Finset Filter Topology

namespace EqualPilot

noncomputable section

def interior (p : ℝ) : Prop := 0 < p ∧ p < 1

def moment (p t : ℝ) := 1-p+p*Real.exp t

def bin (p : ℝ) (n k : ℕ) := (n.choose k : ℝ)*p^k*(1-p)^(n-k)

abbrev Counts (ι : Type) (T : ℕ) := ι → Fin (T+1)

def law {ι : Type} [Fintype ι] {T : ℕ} (p : ι → ℝ) (n : ι → ℕ)
    (x : Counts ι T) := ∏ i, bin (p i) (n i) (x i).val

def score {ι : Type} [Fintype ι] {T : ℕ} (u : ι → ℝ) (x : Counts ι T) :=
  ∑ i, u i * (x i).val

def bin_pos_stmt : Prop := ∀ {p : ℝ}, interior p → ∀ n k, 0 ≤ bin p n k
theorem bin_pos : bin_pos_stmt := by
  intro p hp n k
  have h := hp.1
  have g : 0 < 1-p := sub_pos.mpr hp.2
  unfold bin
  positivity

def law_pos_stmt : Prop := ∀ {ι : Type} [Fintype ι] {T : ℕ} {p : ι → ℝ},
    (∀ i, interior (p i)) → ∀ n (x : Counts ι T), 0 ≤ law p n x
theorem law_pos : law_pos_stmt := by
  intro ι _ T p hp n x
  exact prod_nonneg (fun i _ => bin_pos (hp i) _ _)

def moment_pos_stmt : Prop := ∀ {p : ℝ}, interior p → ∀ t, 0 < moment p t
theorem moment_pos : moment_pos_stmt := by
  intro p hp t
  exact add_pos (sub_pos.mpr hp.2) (mul_pos hp.1 (Real.exp_pos _))

def moment_zero_stmt : Prop := ∀ p, moment p 0 = 1
theorem moment_zero : moment_zero_stmt := by
  intro p
  simp [moment]

def bin_moment_stmt : Prop := ∀ (p t : ℝ) (n T : ℕ), n ≤ T →
    ∑ k : Fin (T+1), bin p n k.val * Real.exp (t*k.val) = moment p t ^ n
theorem bin_moment : bin_moment_stmt := by
  intro p t n T hn
  rw [← Finset.sum_range (fun k => bin p n k * Real.exp (t*k))]
  refine (Finset.sum_subset (range_mono (Nat.succ_le_succ hn)) ?_).symm.trans ?_
  · intro i _ hi
    have e : n < i := by simp only [mem_range, not_lt] at hi; omega
    simp [bin, Nat.choose_eq_zero_of_lt e]
  unfold moment
  rw [add_comm (1-p), add_pow]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_comm t, Real.exp_nat_mul, mul_pow]
  unfold bin
  ring

def law_moment_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (p u : ι → ℝ) (n : ι → ℕ), (∀ i, n i ≤ T) →
    ∑ x : Counts ι T, law p n x * Real.exp (score u x) =
      ∏ i, moment (p i) (u i) ^ n i
theorem law_moment : law_moment_stmt := by
  intro ι _ _ T p u n hn
  have e := Fintype.prod_sum (κ := fun _ : ι => Fin (T+1))
    (fun i k => bin (p i) (n i) k.val * Real.exp (u i*k.val))
  refine Eq.trans ?_ (e.symm.trans ?_)
  · exact sum_congr rfl (fun x _ => by rw [score, Real.exp_sum, law, prod_mul_distrib])
  exact prod_congr rfl (fun i _ => bin_moment _ _ _ _ (hn i))

def mass_one_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (p : ι → ℝ) (n : ι → ℕ), (∀ i, n i ≤ T) →
    ∑ x : Counts ι T, law p n x = 1
theorem mass_one : mass_one_stmt := by
  classical
  intro ι _ _ T p n hn
  simpa [score, moment] using law_moment (T := T) p (fun _ => 0) n hn

def mgf {ι : Type} [Fintype ι] (p : ι → ℝ) (n : ι → ℕ) (u : ι → ℝ) :=
  ∏ i, moment (p i) (u i) ^ n i

def atArm {ι : Type} [DecidableEq ι] (i : ι) (a : ℝ) : ι → ℝ :=
  fun l => if l = i then a else 0

def three {ι : Type} [DecidableEq ι] (i j l : ι) (a b c : ℝ) : ι → ℝ :=
  atArm i a + atArm j b + atArm l c

def score_add_stmt : Prop := ∀ {ι : Type} [Fintype ι] {T : ℕ}
    (u v : ι → ℝ) (x : Counts ι T),
    score (u+v) x = score u x + score v x
theorem score_add : score_add_stmt := by
  intro ι _ T u v x
  simp only [score, Pi.add_apply, add_mul, sum_add_distrib]

def single_score_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (i : ι) (a : ℝ) (x : Counts ι T), score (atArm i a) x = a*(x i).val
theorem single_score : single_score_stmt := by
  intro ι _ _ T i a x
  simp [score, atArm, ite_mul]

def score_three_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (i j l : ι) (a b c : ℝ) (x : Counts ι T),
    score (three i j l a b c) x = a*(x i).val + b*(x j).val + c*(x l).val
theorem score_three : score_three_stmt := by
  intro ι _ _ T i j l a b c x
  rw [three, score_add _ _ _, score_add _ _ _, single_score _ _ _, single_score _ _ _, single_score _ _ _]

def mgf_three_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j l : ι}, i ≠ j → i ≠ l → j ≠ l →
    ∀ p n a b c, mgf p n (three i j l a b c) =
    moment (p i) a ^ n i * moment (p j) b ^ n j * moment (p l) c ^ n l
theorem mgf_three : mgf_three_stmt := by
  intro ι _ _ i j l hij hil hjl p n a b c
  have pf (r : ι) (t : ℝ) :
      (∏ k, if k=r then moment (p k) t ^ n k else 1) = moment (p r) t ^ n r :=
    Fintype.prod_ite_eq' r (fun k => moment (p k) t ^ n k)
  refine Eq.trans ?_ (congrArg₂ (· * ·) (congrArg₂ (· * ·) (pf i a) (pf j b)) (pf l c))
  dsimp only
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro k _
  by_cases ei : k = i
  · subst k
    simp [three, atArm, hij, hil]
  by_cases ej : k = j
  · subst k
    simp [three, atArm, ei, hjl]
  by_cases el : k = l
  · subst k
    simp [three, atArm, ei, ej]
  simp [three, atArm, ei, ej, el, moment]

def logistic (r : ℝ) := r/(1+r)

def logistic_open_stmt : Prop := ∀ {r : ℝ}, 0 < r → interior (logistic r)
theorem logistic_open : logistic_open_stmt := by
  intro r hr
  unfold interior logistic
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

def logistic_moment_stmt : Prop := ∀ {r : ℝ}, 0 < r → ∀ t,
    moment (logistic r) t = (1+r*Real.exp t)/(1+r)
theorem logistic_moment : logistic_moment_stmt := by
  intro r hr t
  unfold logistic moment
  have h : 0 < 1+r := by positivity
  field_simp
  ring

def logistic_tilt_stmt : Prop := ∀ {r : ℝ}, 0 < r → ∀ t z,
    moment (logistic r) (t+z) = moment (logistic r) t *
      moment (logistic (r*Real.exp t)) z
theorem logistic_tilt : logistic_tilt_stmt := by
  intro r hr t z
  rw [logistic_moment hr, logistic_moment hr, logistic_moment (mul_pos hr (Real.exp_pos t)),
    Real.exp_add]
  have h : 0 < 1+r*Real.exp t := by positivity
  field_simp

def odds_cover_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b → b < a →
    ∃ r x : ℝ, 0 < r ∧ 1 < x ∧ a = logistic (r*x^4) ∧ b = logistic r
theorem odds_cover : odds_cover_stmt := by
  intro a b ha hb hba
  have ap := ha.1
  have bp := hb.1
  have aq : 0 < 1-a := sub_pos.mpr ha.2
  have bq : 0 < 1-b := sub_pos.mpr hb.2
  let r := b/(1-b)
  let v := (a/(1-a))/r
  have hr : 0 < r := div_pos bp bq
  have hv : 1 < v := by
    apply (one_lt_div hr).mpr
    exact (div_lt_div_iff₀ bq aq).mpr (by linarith)
  let x := Real.sqrt (Real.sqrt v)
  have v0 : 0 ≤ v := by linarith
  have hx : 1 < x := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hv
    rw [Real.sqrt_one] at this
    simpa [x] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) this
  have ex : r*x^4 = a/(1-a) := by
    rw [show x^4=(x^2)^2 by ring]
    dsimp only [x]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt v0]
    exact mul_div_cancel₀ _ hr.ne'
  have inv (p : ℝ) (q : 0 < 1-p) : p = logistic (p/(1-p)) := by
    unfold logistic
    rw [show 1+p/(1-p) = 1/(1-p) by field_simp; ring]
    field_simp
  refine ⟨r,x,hr,hx,?_,inv b bq⟩
  rw [ex, ← inv a aq]

def discount (r x : ℝ) := (x-1)^2/(x*(1+r*x))
def excess (r x : ℝ) := r*(x^2-1)^2/(1+r*x^2)^2

def positive_polynomial_stmt : Prop := ∀ {r x : ℝ}, 0 < r → 1 < x →
    excess r x < 4*discount r x+(discount r x)^2
theorem positive_polynomial : positive_polynomial_stmt := by
  intro r x hr hx
  let v := x-1
  have hv : 0 < v := sub_pos.mpr hx
  have xp : 0 < x := by linarith
  let P := (v+2)^2 + r*(v^4+6*v^3+17*v^2+20*v+8)
    + r^2*(v^6+6*v^5+20*v^4+38*v^3+39*v^2+20*v+4)
    + r^3*(3*v^6+16*v^5+34*v^4+36*v^3+19*v^2+4*v)
  let den := x^2*(1+r*x)^2*(1+r*x^2)^2
  have hp : 0 < P := by unfold P; positivity
  have hd : 0 < den := by unfold den; positivity
  have h : (4*discount r x+(discount r x)^2-excess r x)*den = v^2*P := by
    unfold discount excess den P v
    field_simp
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ hd.le
  rw [h]
  positivity

structure Balance (a b : ℝ) where
  t : ℝ
  J : ℝ
  u : ℝ
  ht : 0 < t
  hJ : 0 < J
  comp : J ≤ t
  hu : interior u
  cost : moment a (-t) * moment b t = Real.exp (-J)
  left : ∀ z, moment a (-t+z) = moment a (-t) * moment u z
  right : ∀ z, moment b (t+z) = moment b t * moment u z
  quarter : moment u (-(t/2)) * moment b (t/2+J/4) < 1

def coupon_stmt : Prop := ∀ {r x J : ℝ}, 0 < r → 1 < x →
    Real.exp J = 1+excess r x → Real.exp (J/4) < 1+discount r x
theorem coupon : coupon_stmt := by
  intro r x J hr hx he
  have xp : 0 < x := by linarith
  have hd : 0 ≤ discount r x := by unfold discount; positivity
  by_contra! h
  have e := pow_le_pow_left₀ (show 0 ≤ 1+discount r x by linarith) h 4
  have k : Real.exp (J/4)^4 = 1+excess r x := by
    rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ)*(J/4)=J by norm_num; ring, he]
  rw [k] at e
  linarith [positive_polynomial hr hx, pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

def third_moment_stmt : Prop := ∀ {r x t J : ℝ}, 0 < r → 1 < x →
    Real.exp (t/2)=x → Real.exp J = 1+excess r x →
    moment (logistic (r*x^2)) (-(t/2)) * moment (logistic r) (t/2+J/4) < 1
theorem third_moment : third_moment_stmt := by
  intro r x t J hr hx he hJ
  have xp : 0 < x := by linarith
  have hq : 0 < r*x^2 := by positivity
  have f := coupon hr hx hJ
  rw [logistic_moment hq _, logistic_moment hr _, Real.exp_neg, Real.exp_add, he]
  rw [show r*x^2*x⁻¹=r*x by field_simp]
  rw [← mul_assoc r x]
  have hf : 1+r*x*Real.exp (J/4)<1+r*x*(1+discount r x) := by
    linarith [mul_lt_mul_of_pos_left f (by positivity : 0 < r*x)]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hf
    (by positivity : 0 < 1+r)) (by positivity : 0 < (1+r*x)/(1+r*x^2))) ?_
  unfold discount
  field_simp
  ring

def balance_exists_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b → b < a →
    Nonempty (Balance a b)
theorem balance_exists : balance_exists_stmt := by
  intro a b ha hb hba
  obtain ⟨r,x,hr,hx,rfl,rfl⟩ := odds_cover ha hb hba
  have xp : 0 < x := by linarith
  have rx4 : 0 < r*x^4 := by positivity
  let t := 2*Real.log x
  let J := Real.log (1+excess r x)
  have exs : 0 < excess r x := by
    have : 0 < x^2-1 := by nlinarith
    unfold excess
    positivity
  have ht : 0 < t := mul_pos (by norm_num) (Real.log_pos hx)
  have e2 : Real.exp (t/2)=x := by
    rw [show t/2=Real.log x by unfold t; ring, Real.exp_log xp]
  have e : Real.exp t=x^2 := by
    rw [show t = t/2+t/2 by ring, Real.exp_add, e2, sq]
  have ej : Real.exp J=1+excess r x := Real.exp_log (by positivity)
  have ea : r*x^4*Real.exp (-t)=r*x^2 := by
    rw [Real.exp_neg, e]
    field_simp
  have hcost : moment (logistic (r*x^4)) (-t) * moment (logistic r) t = Real.exp (-J) := by
    rw [logistic_moment rx4 _, logistic_moment hr _, ea, e, Real.exp_neg, ej]
    have pos : 0 < 1+excess r x := by positivity
    rw [← one_div, eq_div_iff pos.ne']
    unfold excess
    field_simp
    ring
  have hjt : J ≤ t := by
    have e₁ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have e₂ : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht.le
    have e₃ : Real.exp (-t) ≤ moment (logistic (r*x^4)) (-t) := by
      unfold moment
      nlinarith [ha.2]
    have e₄ : 1 ≤ moment (logistic r) t := by
      unfold moment
      nlinarith [hb.1]
    have h := mul_le_mul e₃ e₄ zero_le_one (moment_pos ha _).le
    rw [hcost, mul_one, Real.exp_le_exp, neg_le_neg_iff] at h
    exact h
  refine ⟨⟨t,J,logistic (r*x^2),ht,Real.log_pos (by linarith),hjt,
    logistic_open (by positivity),hcost,?_,?_,third_moment hr hx e2 ej⟩⟩
  · intro z
    rw [logistic_tilt rx4 _ _, ea]
  · intro z
    rw [logistic_tilt hr _ _, e]

def moment_order_stmt : Prop := ∀ {a b t : ℝ}, a ≤ b → 0 ≤ t → moment a t ≤ moment b t
theorem moment_order : moment_order_stmt := by
  intro a b t hab ht
  unfold moment
  nlinarith [Real.one_le_exp_iff.mpr ht]

def scaled_exp_stmt : Prop := ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → ∀ z,
    Real.exp (u*z) ≤ u*Real.exp z+(1-u)
theorem scaled_exp : scaled_exp_stmt := by
  intro u hu hv z
  have h := convexOn_exp.2 (Set.mem_univ z) (Set.mem_univ 0) hu
    (sub_nonneg.mpr hv) (show u+(1-u)=1 by ring)
  simpa [smul_eq_mul] using h

def scaled_moment_stmt : Prop := ∀ {p u : ℝ}, interior p → 0 ≤ u → u ≤ 1 → ∀ t,
    moment p (u*t) ≤ Real.exp (u*Real.log (moment p t))
theorem scaled_moment : scaled_moment_stmt := by
  intro p u hp hu hv t
  let a := Real.log (moment p t)
  have hm := moment_pos hp t
  have aux := add_le_add
    (mul_le_mul_of_nonneg_left (scaled_exp hu hv (-a)) (sub_nonneg.mpr hp.2.le))
    (mul_le_mul_of_nonneg_left (scaled_exp hu hv (t-a)) hp.1.le)
  have id : (1-p)*Real.exp (-a)+p*Real.exp (t-a)=1 := by
    rw [Real.exp_sub, Real.exp_neg, show Real.exp a = moment p t from Real.exp_log hm]
    field_simp
    unfold moment
    ring
  have eq : (1-p)*Real.exp (u * -a)+p*Real.exp (u*(t-a)) =
      moment p (u*t)/Real.exp (u*a) := by
    rw [mul_neg, Real.exp_neg, mul_sub, Real.exp_sub]
    unfold moment
    ring
  apply (div_le_one (Real.exp_pos _)).mp
  change moment p (u*t)/Real.exp (u*a) ≤ 1
  rw [← eq]
  linarith [congrArg (u * ·) id]

def paid_count_stmt : Prop := ∀ {p : ℝ} {m n : ℕ}, interior p → 0 < n → m ≤ n →
    ∀ t : ℝ, moment p (t*(m:ℝ)/n)^n ≤ moment p t^m
theorem paid_count : paid_count_stmt := by
  intro p m n hp hn hmn t
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have uu : (m:ℝ)/n ≤ 1 := (div_le_one nn).mpr (by exact_mod_cast hmn)
  rw [show t*(m:ℝ)/n = ((m:ℝ)/n)*t by ring]
  refine le_trans (pow_le_pow_left₀ (moment_pos hp _).le
    (scaled_moment hp (by positivity) uu _) n) ?_
  rw [← Real.exp_nat_mul, show (n:ℝ)*(m/n*Real.log (moment p t)) =
    (m:ℝ)*Real.log (moment p t) by field_simp, Real.exp_nat_mul, Real.exp_log (moment_pos hp _)]

def gain {a b : ℝ} (B : Balance a b) (d : ℕ) :=
  max (moment B.u (-(B.t/2)) * moment b (B.t/2+B.J/4))
    (moment B.u (-(B.J/(4*d))))

def gain_open_stmt : Prop := ∀ {a b : ℝ}, interior b → ∀ (B : Balance a b) {d : ℕ},
    0 < d → interior (gain B d)
theorem gain_open : gain_open_stmt := by
  intro a b hb B d hd
  have hj := B.hJ
  have h : Real.exp (-(B.J/(4*d))) < 1 := Real.exp_lt_one_iff.mpr (by
    apply neg_neg_of_pos
    positivity)
  exact ⟨lt_max_of_lt_left (mul_pos (moment_pos B.hu _) (moment_pos hb _)),
    max_lt B.quarter (by unfold moment; nlinarith [B.hu.1])⟩

def room_stmt : Prop := ∀ {ι : Type} [Fintype ι], 3 ≤ Fintype.card ι →
    ∀ i j : ι, ∃ l, i ≠ l ∧ j ≠ l
theorem room : room_stmt := by
  classical
  intro ι _ hk i j
  by_contra! h
  have sub : (univ : Finset ι) ⊆ {i,j} := by
    intro l _
    by_cases e : i = l
    · simp [e]
    simp [h l e]
  have h₁ := card_le_card sub
  rw [card_univ] at h₁
  have h₂ := card_insert_le i ({j} : Finset ι)
  rw [card_singleton] at h₂
  omega

def winnerPair {ι : Type} (p : ι → ℝ) (i j : ι) : Prop :=
  (∀ k, interior (p k)) ∧ i ≠ j ∧ p j < p i ∧ ∀ k, i ≠ k → p k ≤ p j

def rivals_stmt : Prop := ∀ {ι : Type} [Fintype ι], 2 ≤ Fintype.card ι →
    ∀ (p : ι → ℝ), (∀ k, interior (p k)) → ∀ i,
    (∀ k, k ≠ i → p k < p i) → ∃ j, winnerPair p i j
theorem rivals : rivals_stmt := by
  classical
  intro ι _ hK p hp i hi
  obtain ⟨l,_,q⟩ := exists_mem_ne (s := (univ : Finset ι)) (by rwa [card_univ]) i
  have e := Ne.symm q
  obtain ⟨j,hj,h⟩ := exists_max_image (univ.erase i) p
    ⟨l,mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩⟩
  have e' := (mem_erase.mp hj).1
  exact ⟨j,hp,Ne.symm e',hi j e',fun k ek => h k (mem_erase.mpr ⟨Ne.symm ek,mem_univ _⟩)⟩

def second {ι : Type} [Fintype ι] {n : ℕ} (x : Counts ι n) : ℕ := by
  classical
  exact ((univ : Finset (ι × ι)).filter (fun ij => ij.1 ≠ ij.2)).sup
    (fun ij => min (x ij.1).val (x ij.2).val)

def second_bounds_stmt : Prop := ∀ {ι : Type} [Fintype ι] {n : ℕ} (x : Counts ι n),
    second x ≤ n ∧ ∀ i j, i ≠ j → min (x i).val (x j).val ≤ second x
theorem second_bounds : second_bounds_stmt := by
  classical
  intro ι _ n x
  constructor
  · unfold second
    exact Finset.sup_le (fun a _ => le_trans (min_le_left _ _) (Nat.le_of_lt_succ (x a.1).isLt))
  intro i j hij
  unfold second
  exact Finset.le_sup (f := fun ij : ι × ι => min (x ij.1).val (x ij.2).val)
    (b := (i,j)) (mem_filter.mpr ⟨mem_univ _,hij⟩)

def small {ι : Type} {n : ℕ} (x : Counts ι n) (i : ι) :=
  ∀ j, (x i).val ≤ (x j).val

def chooseLow {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ} (x : Counts ι n) :=
  Classical.choose (exists_min_image univ (fun i => (x i).val) univ_nonempty)

def low_stmt : Prop := ∀ {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ}
    (x : Counts ι n), small x (chooseLow x)
theorem low : low_stmt := by
  intro ι _ _ n x j
  exact (Classical.choose_spec (exists_min_image univ (fun i => (x i).val) univ_nonempty)).2
    j (mem_univ j)

def outside_stmt : Prop := ∀ {ι : Type} [Fintype ι], 3 ≤ Fintype.card ι →
    ∀ {n : ℕ} (x : Counts ι n) (i j : ι), small x i →
    ∃ l, i ≠ l ∧ j ≠ l ∧ second x ≤ (x l).val
theorem outside : outside_stmt := by
  classical
  intro ι _ hk n x i j hi
  obtain ⟨r,ir,jr⟩ := room hk i j
  let s := (univ : Finset ι).filter (fun l => i ≠ l ∧ j ≠ l)
  obtain ⟨l,hl,hmax⟩ := exists_max_image s (fun k => (x k).val)
    ⟨r,mem_filter.mpr ⟨mem_univ _,ir,jr⟩⟩
  obtain ⟨il,jl⟩ := (mem_filter.mp hl).2
  refine ⟨l,il,jl,?_⟩
  have other (k) (e : j ≠ k) : (x k).val ≤ (x l).val := by
    by_cases v : i = k
    · subst k
      exact hi l
    exact hmax k (mem_filter.mpr ⟨mem_univ _,v,e⟩)
  unfold second
  refine Finset.sup_le ?_
  intro p hp
  by_cases e : j = p.1
  · have f : j ≠ p.2 := by rw [e]; exact (mem_filter.mp hp).2
    exact le_trans (min_le_right _ _) (other _ f)
  exact le_trans (min_le_left _ _) (other _ e)

def shift (d w : ℕ) := w / (4*d)
def total {ι : Type} [DecidableEq ι] (n d s : ℕ) (h : ι) : ι → ℕ :=
  fun k => if k = h then 2*n-d*s else 2*n+s
def extra {ι : Type} [DecidableEq ι] (n d s : ℕ) (h : ι) : ι → ℕ :=
  fun k => total n d s h k - n

def shift_bounds_stmt : Prop := ∀ {d n : ℕ}, 0 < d → ∀ {w}, w ≤ n →
    4*d*shift d w ≤ w ∧ w < 4*d*(shift d w+1) ∧ d*shift d w ≤ n ∧ shift d w ≤ n
theorem shift_bounds : shift_bounds_stmt := by
  intro d n hd w hw
  have h := Nat.mul_div_le w (4*d)
  have k : 0 < 4*d := by omega
  have m := Nat.mod_add_div w (4*d)
  have b := Nat.mod_lt w k
  unfold shift
  have s := Nat.mul_le_mul_right (w/(4*d)) (show 1 ≤ d from hd)
  rw [Nat.one_mul] at s
  rw [Nat.mul_add, Nat.mul_one]
  simp only [Nat.mul_assoc 4 d] at h m ⊢
  omega

def counts_ok_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n d s : ℕ},
    Fintype.card ι = d+1 → d*s ≤ n → ∀ h : ι,
    (∀ k, n ≤ total n d s h k) ∧
    (∀ k, n + extra n d s h k = total n d s h k) ∧
    (∑ k, total n d s h k) = 2*n*(d+1)
theorem counts_ok : counts_ok_stmt := by
  intro ι _ _ n d s hk hs h
  have lo (k) : n ≤ total n d s h k := by unfold total; split <;> omega
  refine ⟨lo,fun k => Nat.add_sub_of_le (lo k),?_⟩
  rw [← add_sum_erase _ _ (mem_univ h)]
  have u : (∑ k ∈ univ.erase h, total n d s h k) =
      ∑ _k ∈ univ.erase h, (2*n+s) := by
    refine sum_congr rfl ?_
    intro k e
    simp [total,(mem_erase.mp e).1]
  rw [u, sum_const, card_erase_of_mem (mem_univ h), card_univ, hk, smul_eq_mul]
  simp only [total, ↓reduceIte, Nat.add_sub_cancel]
  rw [Nat.mul_add d (2*n), add_comm (d*(2*n)), ← Nat.add_assoc,
    Nat.sub_add_cancel (show d*s ≤ 2*n by omega)]
  ring

def total_bound_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n d s T : ℕ},
    Fintype.card ι = d+1 → d*s ≤ n → 2*n*(d+1) ≤ T → ∀ h k : ι,
    extra n d s h k ≤ T ∧ total n d s h k ≤ T
theorem total_bound : total_bound_stmt := by
  intro ι _ _ n d s T hk hs ht h k
  have l : total n d s h k ≤ T := by
    apply le_trans (single_le_sum (f := total n d s h) (fun _ _ => Nat.zero_le _) (mem_univ k))
    rw [(counts_ok hk hs h).2.2]
    exact ht
  exact ⟨le_trans (Nat.sub_le _ _) l, l⟩

def estimate {ι : Type} [DecidableEq ι] {n T : ℕ} (d s : ℕ) (h : ι)
    (x : Counts ι n) (y : Counts ι T) (k : ι) :=
  ((x k).val+(y k).val:ℝ)/(total n d s h k:ℝ)

def top {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ι :=
  Classical.choose (exists_max_image univ f univ_nonempty)

def top_le_stmt : Prop := ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (i : ι), f i ≤ f (top f)
theorem top_le : top_le_stmt := by
  intro ι _ _ f i
  exact (Classical.choose_spec (exists_max_image univ f univ_nonempty)).2 i (mem_univ _)

def errorCell {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n T : ℕ}
    (p : ι → ℝ) (i : ι) (d : ℕ) (x : Counts ι n) (y : Counts ι T) :=
  let h := chooseLow x
  let s := shift d (second x)
  if top (estimate d s h x y) = i then (0:ℝ) else
    law p (fun _ => n) x * law p (extra n d s h) y

def pilotRisk {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℝ) (i : ι) (d n T : ℕ) :=
  ∑ x : Counts ι n, ∑ y : Counts ι T, errorCell p i d x y

def charge_stream_stmt : Prop := ∀ {p w q t z : ℝ} {m n g : ℕ},
    interior p → interior w → interior q →
    moment q (t+z) = moment q t * moment w z →
    (p=q ∨ (p ≤ q ∧ 0 ≤ t ∧ 0 ≤ t*(m:ℝ)/(n+g)+z)) →
    0 < n → m ≤ n+g → (z=0 ∨ m=n+g) →
    moment p (t*m/(n+g)+z)^n * moment p (t*m/(n+g))^g ≤
    moment q t^m * moment w z^n
theorem charge_stream : charge_stream_stmt := by
  intro p w q t z m n g hp hw hq eq rel hn hm hz
  have c : 0 < ((n:ℝ)+g) := by positivity
  have upper : moment p (t*m/(n+g)+z)^n * moment p (t*m/(n+g))^g ≤
      moment q (t*m/(n+g)+z)^n * moment q (t*m/(n+g))^g := by
    rcases rel with rfl|⟨hpq,ht,hb⟩
    · exact le_rfl
    exact mul_le_mul (pow_le_pow_left₀ (moment_pos hp _).le (moment_order hpq hb) _)
      (pow_le_pow_left₀ (moment_pos hp _).le (moment_order hpq (by positivity)) _)
      (pow_nonneg (moment_pos hp _).le _) (pow_nonneg (moment_pos hq _).le _)
  apply le_trans upper
  rcases hz with rfl|rfl
  · rw [add_zero, moment_zero _, one_pow, mul_one, ← pow_add]
    simpa only [Nat.cast_add] using paid_count hq (by omega : 0<n+g) hm t
  rw [Nat.cast_add, mul_div_cancel_right₀ _ c.ne', eq, mul_pow, pow_add]
  exact le_of_eq (by ring)

def compareMoment {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (i j l : ι)
    (n : ℕ) (g : ι → ℕ) (t v a b c : ℝ) :=
  mgf p (fun _ => n) (three i j l (t+a) (v+b) c) *
    mgf p g (three i j l t v 0)

def charge_all_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {i j l : ι} {b : ℝ} (B : Balance (p i) b)
    (g : ι → ℕ) {n m : ℕ} (a z c : ℝ), (∀ k, interior (p k)) → interior b →
    p j ≤ b → p l ≤ b → i ≠ j → i ≠ l → j ≠ l →
    0 < n → m ≤ n+g i → m ≤ n+g j →
    (a=0 ∨ m=n+g i) → (z=0 ∨ m=n+g j) →
    0 ≤ B.t*m/(n+g j)+z → 0 ≤ c →
    compareMoment p i j l n g (-B.t*m/(n+g i)) (B.t*m/(n+g j)) a z c ≤
    Real.exp (-B.J)^m * (moment B.u a * moment B.u z * moment b c)^n
theorem charge_all : charge_all_stmt := by
  intro ι _ _ p i j l b B g n m a z c hp hb hj hl ij il jl hn mi mj ha hz htz hc
  have hi := charge_stream (hp i) B.hu (hp i) (B.left a) (.inl rfl) hn mi ha
  have hv := charge_stream (hp j) B.hu hb (B.right z) (.inr ⟨hj,B.ht.le,htz⟩) hn mj hz
  have hc' := pow_le_pow_left₀ (moment_pos (hp l) _).le (moment_order hl hc) n
  have ep : 0 ≤ moment (p j) (B.t*m/(n+g j)+z)^n * moment (p j) (B.t*m/(n+g j))^(g j) :=
    mul_nonneg (pow_nonneg (moment_pos (hp j) _).le _) (pow_nonneg (moment_pos (hp j) _).le _)
  have ea := mul_nonneg (pow_nonneg (moment_pos (hp i) (-B.t)).le m)
    (pow_nonneg (moment_pos B.hu a).le n)
  have eb := mul_nonneg (pow_nonneg (moment_pos hb B.t).le m)
    (pow_nonneg (moment_pos B.hu z).le n)
  have comb := mul_le_mul (mul_le_mul hi hv ep ea) hc'
    (pow_nonneg (moment_pos (hp l) _).le _) (mul_nonneg ea eb)
  rw [compareMoment, mgf_three ij il jl _ _ _ _ _, mgf_three ij il jl _ _ _ _ _,
    moment_zero _, one_pow, ← B.cost, mul_pow, mul_pow, mul_pow]
  refine le_trans (b :=
    (moment (p i) (-B.t*m/(n+g i)+a)^n * moment (p i) (-B.t*m/(n+g i))^(g i)) *
    (moment (p j) (B.t*m/(n+g j)+z)^n * moment (p j) (B.t*m/(n+g j))^(g j)) *
    moment (p l) c^n) (le_of_eq (by ring)) (comb.trans (le_of_eq (by ring)))

def markov_mixed_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n T : ℕ} {p : ι → ℝ},
    (∀ i, interior (p i)) → ∀ (f g : ι → ℕ), (∀ i, f i ≤ n) → (∀ i, g i ≤ T) →
    ∀ (u v : ι → ℝ) (z : ℝ),
    (∑ x : Counts ι n, ∑ y : Counts ι T, law p f x * law p g y *
       Real.exp (score u x + score v y - z)) = mgf p f u * mgf p g v * Real.exp (-z)
theorem markov_mixed : markov_mixed_stmt := by
  classical
  intro ι _ _ n T p _ f g hf hg u v z
  rw [mgf, mgf, ← law_moment p u f hf, ← law_moment p v g hg, sum_mul_sum, sum_mul]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro y _
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ring

/-! A certificate of failure specifies the competitor, a third label, one
member of the compared pair, a Boolean branch, and the realized transfer.
The two branches correspond to (12) and the test in §3.3 respectively. -/

abbrev Tag (ι : Type) (n : ℕ) := ι × ι × ι × Bool × Fin (n+1)

def short {ι : Type} (k l : ι) (cut : Bool) := if cut then k else l

def valid {ι : Type} (i j l k : ι) (n d s : ℕ) : Prop :=
  i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (k=i ∨ k=j) ∧ d*s ≤ n

def evidence {ι : Type} {n : ℕ} (x : Counts ι n) (k l : ι) (cut : Bool) (d s : ℕ) :=
  if cut then (x k).val ≤ (x l).val ∧ 4*d*s ≤ (x l).val
  else (x k).val < 4*d*(s+1)

def witness {ι : Type} [DecidableEq ι] {n T : ℕ} (i : ι) (d : ℕ)
    (x : Counts ι n) (y : Counts ι T) (c : Tag ι n) : Prop :=
  let (j,l,k,cut,s) := c
  let f := estimate d s.val (short k l cut) x y
  valid i j l k n d s.val ∧ evidence x k l cut d s.val ∧ f i ≤ f j

def piece {ι : Type} [Fintype ι] [DecidableEq ι] {n T : ℕ}
    (p : ι → ℝ) (i : ι) (d : ℕ) (x : Counts ι n) (y : Counts ι T)
    (c : Tag ι n) := by
  classical
  let (_,l,k,cut,s) := c
  exact if witness i d x y c then
    law p (fun _ => n) x * law p (extra n d s.val (short k l cut)) y else 0

def piece_pos_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n T : ℕ}
    {p : ι → ℝ}, (∀ k, interior (p k)) →
    ∀ (i : ι) (d : ℕ) (x : Counts ι n) (y : Counts ι T) (c : Tag ι n),
    0 ≤ piece p i d x y c
theorem piece_pos : piece_pos_stmt := by
  intro ι _ _ n T p hp i d x y c
  rcases c with ⟨j,l,k,b,s⟩
  simp only [piece]
  split
  · exact mul_nonneg (law_pos hp _ _) (law_pos hp _ _)
  exact le_rfl

def select_evidence_stmt : Prop := ∀ {ι : Type} [Fintype ι] {n d : ℕ},
    3 ≤ Fintype.card ι → 0 < d → ∀ (x : Counts ι n) {i j h : ι},
    i ≠ j → small x h →
    ∃ (k l : ι) (b : Bool), short k l b = h ∧
      valid i j l k n d (shift d (second x)) ∧ evidence x k l b d (shift d (second x))
theorem select_evidence : select_evidence_stmt := by
  intro ι _ n d hk hd x i j h e hs
  have u := second_bounds x
  obtain ⟨a,b,c,_⟩ := shift_bounds hd u.1
  by_cases hi : i = h
  · subst h
    obtain ⟨l,il,jl,hl⟩ := outside hk x i j hs
    exact ⟨i,l,true,rfl,⟨e,il,jl,.inl rfl,c⟩,hs l,a.trans hl⟩
  by_cases hj : j = h
  · subst h
    obtain ⟨l,jl,il,hl⟩ := outside hk x j i hs
    exact ⟨j,l,true,rfl,⟨e,il,jl,.inr rfl,c⟩,hs l,a.trans hl⟩
  rcases le_total (x i).val (x j).val with f|f
  · have q := u.2 i j e
    rw [min_eq_left f] at q
    exact ⟨i,h,false,rfl,⟨e,hi,hj,.inl rfl,c⟩,q.trans_lt b⟩
  have q := u.2 i j e
  rw [min_eq_right f] at q
  exact ⟨j,h,false,rfl,⟨e,hi,hj,.inr rfl,c⟩,q.trans_lt b⟩

def cover_cell_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n d T : ℕ} {p : ι → ℝ}, (∀ k, interior (p k)) → 3 ≤ Fintype.card ι →
    0 < d → ∀ (i : ι) (x : Counts ι n) (y : Counts ι T),
    errorCell p i d x y ≤ ∑ c : Tag ι n, piece p i d x y c
theorem cover_cell : cover_cell_stmt := by
  classical
  intro ι _ _ _ n d T p hp hk hd i x y
  let s : Fin (n+1) := ⟨shift d (second x),Nat.lt_succ_of_le
    (shift_bounds hd (second_bounds x).1).2.2.2⟩
  let h := chooseLow x
  let f := estimate d s.val h x y
  let j := top f
  have z (c) (_ : c ∈ (univ : Finset (Tag ι n))) := piece_pos hp i d x y c
  change (if j=i then (0:ℝ) else law p (fun _ => n) x * law p (extra n d s.val h) y) ≤ _
  split
  · exact sum_nonneg z
  next e =>
    obtain ⟨k,l,b,eq,hv,he⟩ := select_evidence hk hd x (Ne.symm e) (low x)
    let c : Tag ι n := (j,l,k,b,s)
    have hw : witness i d x y c := by
      simp only [witness, c, eq]
      exact ⟨hv,he,top_le f i⟩
    apply le_trans _ (single_le_sum z (mem_univ c))
    change _ ≤ if witness i d x y c then
      law p (fun _ => n) x * law p (extra n d s.val (short k l b)) y else 0
    rw [if_pos hw,eq]

def modifier {a b : ℝ} (B : Balance a b) (cut : Bool) (d : ℕ) :=
  if cut then -(B.t/2) else -(B.J/(4*d))

def supportCoeff {a b : ℝ} (B : Balance a b) (cut : Bool) :=
  if cut then B.t/2+B.J/4 else 0

def barrier {a b : ℝ} (B : Balance a b) (cut : Bool) (d s : ℕ) :=
  if cut then B.J*d*s else -B.J*(s+1)

def minCount (n d s : ℕ) (cut : Bool) := if cut then 2*n-d*s else 2*n+s

def modifier_bound_stmt : Prop := ∀ {a b : ℝ} (B : Balance a b) (cut : Bool)
    {d : ℕ}, 0 < d → 0 ≤ B.t + modifier B cut d ∧ 0 ≤ supportCoeff B cut
theorem modifier_bound : modifier_bound_stmt := by
  intro a b B cut d hd
  have ht := B.ht
  have hj := B.hJ
  cases cut
  · have h : (1:ℝ) ≤ d := by exact_mod_cast hd
    have l : B.J/(4*d) ≤ B.t := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [B.comp]
    simp only [modifier,supportCoeff,Bool.false_eq_true,↓reduceIte]
    exact ⟨by linarith,le_rfl⟩
  simp only [modifier,supportCoeff,↓reduceIte]
  exact ⟨by linarith,by positivity⟩

def evidence_cost_stmt : Prop := ∀ {ι : Type} {a b : ℝ} (B : Balance a b)
    {n d s : ℕ} {x : Counts ι n} {k l : ι} {cut : Bool}, 0 < d →
    evidence x k l cut d s →
    barrier B cut d s ≤ modifier B cut d * (x k).val + supportCoeff B cut * (x l).val
theorem evidence_cost : evidence_cost_stmt := by
  intro ι a b B n d s x k l cut hd e
  have ht := B.ht
  have hj := B.hJ
  cases cut
  · have f : ((x k).val:ℝ) < 4*d*((s:ℝ)+1) := by
      exact_mod_cast (show (x k).val < 4*d*(s+1) from e)
    have g := mul_le_mul_of_nonneg_left f.le (show 0 ≤ B.J/(4*d:ℝ) by positivity)
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at g
    simp only [barrier,modifier,supportCoeff,Bool.false_eq_true,↓reduceIte]
    linarith
  have h : (x k).val ≤ (x l).val ∧ 4*d*s ≤ (x l).val := e
  have f : ((x k).val:ℝ) ≤ (x l).val := by exact_mod_cast h.1
  have g : (4:ℝ)*d*s ≤ (x l).val := by exact_mod_cast h.2
  simp only [barrier,modifier,supportCoeff,↓reduceIte]
  linarith [mul_le_mul_of_nonneg_left f ht.le,mul_le_mul_of_nonneg_left g hj.le]

def exact_payment_stmt : Prop := ∀ {a b : ℝ} (B : Balance a b) {n d s : ℕ},
    d*s ≤ n → ∀ cut,
    Real.exp (-B.J)^minCount n d s cut * Real.exp (-barrier B cut d s) ≤
    Real.exp (-B.J)^(2*n) * Real.exp B.J
theorem exact_payment : exact_payment_stmt := by
  intro a b B n d s hs cut
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  cases cut
  · simp only [minCount,barrier,Bool.false_eq_true,↓reduceIte,Nat.cast_add]
    linarith
  simp only [minCount,barrier,↓reduceIte,Nat.cast_sub (show d*s ≤ 2*n by omega),
    Nat.cast_mul]
  linarith [B.hJ]

def min_counts_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {n d s : ℕ} {i j l k : ι}, Fintype.card ι = d+1 → valid i j l k n d s →
    ∀ cut,
    let m := minCount n d s cut
    let g := extra n d s (short k l cut)
    m ≤ n+g i ∧ m ≤ n+g j ∧ m = n+g k
theorem min_counts : min_counts_stmt := by
  intro ι _ _ n d s i j l k hk e cut
  obtain ⟨_,il,jl,kk,hs⟩ := e
  have eq := (counts_ok hk hs (short k l cut)).2.1
  dsimp only
  rw [eq i, eq j, eq k]
  cases cut
  · rcases kk with rfl|rfl <;> simp [minCount,short,total,il,jl]
  by_cases ei : i=k <;> by_cases ej : j=k <;>
    simp [minCount,total,short,ei,ej] <;> omega

def factor_cost_stmt : Prop := ∀ {a b : ℝ} (B : Balance a b) (cut : Bool) (d : ℕ),
    moment B.u (modifier B cut d) * moment b (supportCoeff B cut) ≤ gain B d
theorem factor_cost : factor_cost_stmt := by
  intro a b B cut d
  cases cut
  · simp only [modifier,supportCoeff,Bool.false_eq_true,↓reduceIte,moment_zero _,mul_one]
    exact le_max_right _ _
  exact le_max_left _ _

def direct {ι : Type} [DecidableEq ι] (i k : ι) (q : ℝ) := if k=i then q else 0

def baseCoef {ι : Type} (n m : ℕ) (g : ι → ℕ) (i : ι) (t : ℝ) := t*m/(n+g i)

def direct_sum_stmt : Prop := ∀ {ι : Type} [DecidableEq ι] {i j k : ι},
    i ≠ j → k=i ∨ k=j → ∀ (x : ι → ℝ) q,
    direct i k q * x i + direct j k q * x j = q*x k
theorem direct_sum : direct_sum_stmt := by
  intro ι _ i j k e hk x q
  rcases hk with rfl|rfl <;> simp [direct,e,Ne.symm e]

def joint_cost_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {n d s : ℕ} {i j l k : ι} {p : ι → ℝ} {b : ℝ} (B : Balance (p i) b),
    (∀ v, interior (p v)) → interior b → p j ≤ b → p l ≤ b →
    Fintype.card ι = d+1 → 0 < d → 0 < n → valid i j l k n d s →
    ∀ cut,
    let m := minCount n d s cut
    let g := extra n d s (short k l cut)
    let q := modifier B cut d
    compareMoment p i j l n g (baseCoef n m g i (-B.t)) (baseCoef n m g j B.t)
      (direct i k q) (direct j k q) (supportCoeff B cut) ≤
      Real.exp (-B.J)^m * gain B d ^ n
theorem joint_cost : joint_cost_stmt := by
  intro ι _ _ n d s i j l k p b B hp hb hj hl hK hd hn hv cut
  let m := minCount n d s cut
  let g := extra n d s (short k l cut)
  let q := modifier B cut d
  obtain ⟨mi,mj,eq⟩ := min_counts hK hv cut
  have full (v : ι) : direct v k q = 0 ∨ m=n+g v := by
    by_cases e : k=v
    · rw [← e]; exact .inr eq
    exact .inl (if_neg e)
  have z := modifier_bound B cut hd
  have rate : 0 ≤ B.t*m/(n+g j)+direct j k q := by
    by_cases e : k=j
    · have f : m=n+g j := e ▸ eq
      have c : 0 < (n:ℝ)+g j := by positivity
      rw [direct,if_pos e,f,Nat.cast_add,mul_div_cancel_right₀ _ c.ne']
      exact z.1
    rw [direct,if_neg e,add_zero]
    have ht := B.ht
    positivity
  obtain ⟨ij,il,jl,hk,_⟩ := hv
  have w : moment B.u (direct i k q) * moment B.u (direct j k q) = moment B.u q := by
    rcases hk with rfl|rfl <;> simp [direct,ij,Ne.symm ij,moment]
  apply le_trans (charge_all B g (direct i k q) (direct j k q) _ hp hb hj hl ij il jl hn
    mi mj (full i) (full j) rate z.2)
  rw [w]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (moment_pos B.hu _).le (moment_pos hb _).le)
    (factor_cost B cut d) n) (pow_nonneg (Real.exp_pos _).le _)

def combined_score_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {n T : ℕ} (x : Counts ι n) (y : Counts ι T) {i j k : ι} (l : ι),
    i ≠ j → k=i ∨ k=j → ∀ t v q c,
    score (three i j l (t+direct i k q) (v+direct j k q) c) x +
    score (three i j l t v 0) y =
    (t*((x i).val+(y i).val:ℝ) + v*((x j).val+(y j).val:ℝ)) +
    (q*(x k).val+c*(x l).val)
theorem combined_score : combined_score_stmt := by
  intro ι _ _ n T x y i j k l ij hk t v q c
  rw [score_three _ _ _ _ _ _ _,score_three _ _ _ _ _ _ _]
  have e := direct_sum ij hk (fun r => ((x r).val:ℝ)) q
  rw [← e]
  ring

def estimate_score_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {n d s T : ℕ} {i j h : ι} {x : Counts ι n} {y : Counts ι T},
    Fintype.card ι = d+1 → d*s ≤ n → estimate d s h x y i ≤ estimate d s h x y j →
    ∀ {t : ℝ}, 0 ≤ t → ∀ m,
    let g := extra n d s h
    0 ≤ baseCoef n m g i (-t)*((x i).val+(y i).val:ℝ) +
        baseCoef n m g j t*((x j).val+(y j).val:ℝ)
theorem estimate_score : estimate_score_stmt := by
  intro ι _ _ n d s T i j h x y hK hs e t ht m
  have ok := (counts_ok hK hs h).2.1
  unfold estimate at e
  rw [← ok i, ← ok j,Nat.cast_add,Nat.cast_add] at e
  have w := mul_le_mul_of_nonneg_left e (show 0 ≤ t*(m:ℝ) by positivity)
  dsimp only [baseCoef]
  exact (sub_nonneg.mpr w).trans (le_of_eq (by ring))

def pilotVector {ι : Type} [DecidableEq ι] (i j l k : ι) (t v q c : ℝ) :=
  three i j l (t+direct i k q) (v+direct j k q) c

def pointwise_bound_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {n T d : ℕ} {i : ι} {p : ι → ℝ} {b : ℝ} (B : Balance (p i) b),
    (∀ v, interior (p v)) → Fintype.card ι = d+1 → 0 < d →
    ∀ (j l k : ι) (cut : Bool) (s : Fin (n+1)) (x : Counts ι n) (y : Counts ι T),
    let m := minCount n d s.val cut
    let g := extra n d s.val (short k l cut)
    let t := baseCoef n m g i (-B.t)
    let v := baseCoef n m g j B.t
    let u := pilotVector i j l k t v (modifier B cut d) (supportCoeff B cut)
    piece p i d x y (j,l,k,cut,s) ≤
      law p (fun _ => n) x * law p g y *
      Real.exp (score u x + score (three i j l t v 0) y - barrier B cut d s.val)
theorem pointwise_bound : pointwise_bound_stmt := by
  classical
  intro ι _ _ n T d i p b B hp hk hd j l k cut s x y
  let g := extra n d s.val (short k l cut)
  have w := mul_nonneg (law_pos hp (fun _ => n) x) (law_pos hp g y)
  simp only [piece]
  split
  next hw =>
    obtain ⟨hv,e,err⟩ := hw
    obtain ⟨ij,_,_,hpair,hs⟩ := hv
    apply le_mul_of_one_le_right w
    rw [Real.one_le_exp_iff,sub_nonneg,pilotVector,combined_score x y l ij hpair]
    have upper := estimate_score hk hs err B.ht.le (minCount n d s.val cut)
    exact le_add_of_nonneg_of_le upper (evidence_cost B hd e)
  exact mul_nonneg w (Real.exp_pos _).le

def cost {a b : ℝ} (B : Balance a b) (n d : ℕ) :=
  Real.exp (-B.J)^(2*n) * Real.exp B.J * gain B d ^ n

def cost_pos_stmt : Prop := ∀ {a b : ℝ} (B : Balance a b) (n d : ℕ),
    interior b → 0 < d → 0 < cost B n d
theorem cost_pos : cost_pos_stmt := by
  intro a b B n d hb hd
  have q := (gain_open hb B hd).1
  unfold cost
  positivity

def piece_bound_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {n T d : ℕ} {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)),
    winnerPair p i r → Fintype.card ι = d+1 → 0 < d → 0 < n → 2*n*(d+1) ≤ T →
    ∀ c : Tag ι n, (∑ x : Counts ι n, ∑ y : Counts ι T, piece p i d x y c) ≤ cost B n d
theorem piece_bound : piece_bound_stmt := by
  classical
  intro ι _ _ n T d i r p B pr hk hd hn ht c
  obtain ⟨hp,_,_,worst⟩ := pr
  rcases c with ⟨j,l,k,cut,s⟩
  by_cases h : valid i j l k n d s.val
  · let m := minCount n d s.val cut
    let g := extra n d s.val (short k l cut)
    let t := baseCoef n m g i (-B.t)
    let v := baseCoef n m g j B.t
    let u := pilotVector i j l k t v (modifier B cut d) (supportCoeff B cut)
    let z := barrier B cut d s.val
    have hg (a : ι) : g a ≤ T := (total_bound hk h.2.2.2.2 ht (short k l cut) a).1
    have e := markov_mixed hp (fun _ => n) g (fun _ => le_refl n) hg u (three i j l t v 0) z
    refine le_trans (b := ∑ x : Counts ι n, ∑ y : Counts ι T,
      law p (fun _ => n) x * law p g y *
      Real.exp (score u x + score (three i j l t v 0) y - z)) ?_ ?_
    · exact sum_le_sum (fun x _ => sum_le_sum
        (fun y _ => pointwise_bound B hp hk hd j l k cut s x y))
    rw [e]
    have h₁ := joint_cost B hp (hp r) (worst j h.1) (worst l h.2.1) hk hd hn h cut
    have h₂ := exact_payment B h.2.2.2.2 cut
    have q := (gain_open (hp r) B hd).1
    apply le_trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-z)).le)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₂ (pow_nonneg q.le _)
  have w (x : Counts ι n) (y : Counts ι T) : piece p i d x y (j,l,k,cut,s) = 0 := by
    simp [piece,witness,h]
  simp only [w,sum_const_zero]
  exact (cost_pos B n d (hp r) hd).le

def finite_pilot_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n T d : ℕ} {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)),
    winnerPair p i r → 3 ≤ Fintype.card ι → Fintype.card ι = d+1 →
    0 < n → 2*n*(d+1) ≤ T →
    pilotRisk p i d n T ≤ 2*(Fintype.card ι:ℝ)^3*(n+1)*cost B n d
theorem finite_pilot : finite_pilot_stmt := by
  classical
  intro ι _ _ _ n T d i r p B pr hK hk hn ht
  have hd : 0 < d := by omega
  unfold pilotRisk
  refine le_trans (sum_le_sum (fun x _ => sum_le_sum
    (fun y _ => cover_cell pr.1 hK hd i x y))) ?_
  simp only [show ∀ x : Counts ι n, ∑ y : Counts ι T, ∑ c, piece p i d x y c =
    ∑ c, ∑ y : Counts ι T, piece p i d x y c from fun _ => sum_comm]
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun c _ => piece_bound B pr hk hd hn ht c)) ?_
  rw [sum_const,card_univ, nsmul_eq_mul]
  simp only [Tag,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

/-! Lower bound for the comparator. A strict reversal avoids any need to
control how maximizers are selected. We construct one from a most likely
count under the common tilted law and two further observations. -/

def bin_one_stmt : Prop := ∀ {n T : ℕ}, n ≤ T → ∀ p, ∑ k : Fin (T+1), bin p n k.val = 1
theorem bin_one : bin_one_stmt := by
  intro n T h p
  simpa [moment] using bin_moment p 0 n T h

def bin_peak_stmt : Prop := ∀ (p : ℝ) (n : ℕ),
    ∃ k, k ≤ n ∧ 1 / (n+1:ℝ) ≤ bin p n k
theorem bin_peak : bin_peak_stmt := by
  intro p n
  obtain ⟨k,_,h⟩ := exists_max_image univ (fun j : Fin (n+1) => bin p n j.val) univ_nonempty
  refine ⟨k.val,Nat.le_of_lt_succ k.isLt,?_⟩
  have f := sum_le_sum h
  rw [bin_one (le_refl n) p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at f
  apply (div_le_iff₀ (by positivity)).mpr
  rwa [mul_comm]

def tilt_id_stmt : Prop := ∀ {p u t : ℝ},
    (∀ z, moment p (t+z) = moment p t * moment u z) →
    p * Real.exp t = moment p t * u ∧ 1-p = moment p t * (1-u)
theorem tilt_id : tilt_id_stmt := by
  intro p u t e
  have h := e (Real.log 2)
  unfold moment at h ⊢
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  constructor <;> linarith

def tilt_bin_stmt : Prop := ∀ {p u t : ℝ} {n k : ℕ}, k ≤ n →
    (∀ z, moment p (t+z) = moment p t * moment u z) →
    bin p n k * Real.exp t ^ k = moment p t ^ n * bin u n k
theorem tilt_bin : tilt_bin_stmt := by
  intro p u t n k hk e
  obtain ⟨a,b⟩ := tilt_id e
  calc
    _ = (n.choose k:ℝ)*(p*Real.exp t)^k*(1-p)^(n-k) := by rw [mul_pow]; unfold bin; ring
    _ = moment p t ^ (k+(n-k)) * bin u n k := by
      rw [a,b,mul_pow,mul_pow,pow_add]
      unfold bin
      ring
    _ = _ := by rw [Nat.add_sub_of_le hk]

def diagonal_stmt : Prop := ∀ {a b : ℝ} (B : Balance a b) {n k : ℕ}, k ≤ n →
    bin a n k * bin b n k = Real.exp (-B.J) ^ n * bin B.u n k ^ 2
theorem diagonal : diagonal_stmt := by
  intro a b B n k hk
  have f := congrArg₂ (· * ·) (tilt_bin hk B.left) (tilt_bin hk B.right)
  dsimp only at f
  rw [mul_mul_mul_comm,← mul_pow,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    one_pow,mul_one] at f
  rw [f,mul_mul_mul_comm,← mul_pow,B.cost,sq]

def bin_keep_stmt : Prop := ∀ {p : ℝ}, interior p → ∀ n k,
    (1-p)*bin p n k ≤ bin p (n+1) k
theorem bin_keep : bin_keep_stmt := by
  intro p hp n k
  by_cases h : k ≤ n
  · have c : (n.choose k:ℝ) ≤ (n+1).choose k := by
      exact_mod_cast Nat.choose_le_choose k (Nat.le_succ n)
    have ap := hp.1
    have aq : 0 < 1-p := sub_pos.mpr hp.2
    unfold bin
    rw [show n+1-k=n-k+1 by omega, pow_succ]
    refine le_trans (le_of_eq (by ring : (1-p)*((n.choose k:ℝ)*p^k*(1-p)^(n-k)) =
      (n.choose k:ℝ)*p^k*((1-p)^(n-k)*(1-p)))) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity))
      (by positivity)
  have z : bin p n k = 0 := by simp [bin,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  rw [z,mul_zero]
  exact bin_pos hp _ _

def bin_rise_stmt : Prop := ∀ {p : ℝ}, interior p → ∀ n k,
    p*bin p n k ≤ bin p (n+1) (k+1)
theorem bin_rise : bin_rise_stmt := by
  intro p hp n k
  have c : (n.choose k:ℝ) ≤ (n+1).choose (k+1) := by
    rw [Nat.choose_succ_succ,Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  have ap := hp.1
  have aq : 0 < 1-p := sub_pos.mpr hp.2
  unfold bin
  rw [Nat.succ_sub_succ_eq_sub,pow_succ]
  refine le_trans (le_of_eq (by ring : p*((n.choose k:ℝ)*p^k*(1-p)^(n-k)) =
    (n.choose k:ℝ)*(p^k*p)*(1-p)^(n-k))) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity))
    (by positivity)

def strict_reversal_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b →
    ∀ (B : Balance a b) (n : ℕ), ∃ k : ℕ, k ≤ n ∧
    (1-a)*b*Real.exp (-B.J)^n*(1/(n+1:ℝ))^2 ≤ bin a (n+1) k * bin b (n+1) (k+1)
theorem strict_reversal : strict_reversal_stmt := by
  intro a b ha hb B n
  obtain ⟨k,hk,h⟩ := bin_peak B.u n
  have pa := sub_pos.mpr ha.2
  have pb := hb.1
  refine ⟨k,hk,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity)) ?_
  have e := mul_le_mul (bin_keep ha n k) (bin_rise hb n k)
    (mul_nonneg hb.1.le (bin_pos hb _ _)) (bin_pos ha _ _)
  refine le_trans (le_of_eq ?_) e
  rw [mul_mul_mul_comm (1-a),diagonal B hk]
  ring

/-! The uniform comparator can round in any way and use any selector
of a largest empirical mean. The cost lower bound uses divisible budgets. -/

def evenSplit {ι : Type} [Fintype ι] (N : ℕ → ι → ℕ) : Prop :=
  ∀ T, (∑ j, N T j) = T ∧
    ∀ j, T / Fintype.card ι ≤ N T j ∧ N T j ≤ T / Fintype.card ι + 1

def maxima {ι : Type} (choose : (ι → ℝ) → ι) : Prop :=
  ∀ (f : ι → ℝ) i, f i ≤ f (choose f)

def split_exists_stmt : Prop := ∀ {ι : Type} [Fintype ι] [Nonempty ι],
    ∃ N : ℕ → ι → ℕ, evenSplit N
theorem split_exists : split_exists_stmt := by
  classical
  intro ι _ _
  have w (T : ℕ) : ∃ s : Finset ι, s.card = T % Fintype.card ι := by
    obtain ⟨s,_,e⟩ := Finset.exists_subset_card_eq
      (s := (univ : Finset ι)) (n := T % Fintype.card ι)
      (by rw [card_univ]; exact (Nat.mod_lt T Fintype.card_pos).le)
    exact ⟨s,e⟩
  let s (T) := Classical.choose (w T)
  let m (T) := T/Fintype.card ι
  refine ⟨fun T i => m T + if i ∈ s T then 1 else 0,?_⟩
  intro T
  constructor
  · rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_filter]
    have h : univ.filter (fun i => i ∈ s T) = s T := by ext; simp
    rw [h,sum_const,smul_eq_mul,Nat.mul_one,
      show (s T).card=T % Fintype.card ι from Classical.choose_spec (w T),add_comm]
    exact Nat.mod_add_div _ _
  intro j
  dsimp only [m]
  split <;> omega

def split_fixed_stmt : Prop := ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    {N : ℕ → ι → ℕ}, evenSplit N → ∀ n i, N (Fintype.card ι*n) i = n
theorem split_fixed : split_fixed_stmt := by
  classical
  intro ι _ _ N hN n i
  let T := Fintype.card ι*n
  have w (k : ι) : n ≤ N T k := by
    have g := ((hN T).2 k).1
    rwa [show T/Fintype.card ι = n from Nat.mul_div_cancel_left _ Fintype.card_pos] at g
  by_contra ne
  have e : ∑ k : ι, n < ∑ k, N T k := by
    exact sum_lt_sum (fun k _ => w k) ⟨i,mem_univ _,lt_of_le_of_ne (w i) (Ne.symm ne)⟩
  rw [sum_const,card_univ,smul_eq_mul,(hN T).1] at e
  exact lt_irrefl _ e

def split_upper_stmt : Prop := ∀ {ι : Type} [Fintype ι] {N : ℕ → ι → ℕ},
    evenSplit N → ∀ T k, N T k ≤ T
theorem split_upper : split_upper_stmt := by
  intro ι _ N h T k
  exact le_trans (single_le_sum (f := N T) (fun _ _ => Nat.zero_le _) (mem_univ k))
    (h T).1.le

def observed {ι : Type} {T : ℕ} (f : ι → ℕ) (x : Counts ι T) (i : ι) :=
  ((x i).val:ℝ) / f i

def fixedCell {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ} (p : ι → ℝ)
    (i : ι) (N : ι → ℕ) (choose : (ι → ℝ) → ι) (x : Counts ι T) :=
  if choose (observed N x) = i then (0:ℝ) else law p N x

def fixedRisk {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (i : ι) (N : ℕ → ι → ℕ) (choose : (ι → ℝ) → ι) (T : ℕ) :=
  ∑ x : Counts ι T, fixedCell p i (N T) choose x

def restrictArm {ι : Type} [DecidableEq ι] {T : ℕ} (i j : ι) (k l : Fin (T+1))
    (v : ι) (z : Fin (T+1)) : ℝ :=
  if v=i then (if z=k then 1 else 0)
  else if v=j then (if z=l then 1 else 0) else 1

def restrict_pair_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (p : ι → ℝ) (N : ι → ℕ) (x : Counts ι T) {i j : ι}, i ≠ j →
    ∀ k l : Fin (T+1),
    ∏ v, bin (p v) (N v) (x v).val * restrictArm i j k l v (x v) =
      if x i=k ∧ x j=l then law p N x else 0
theorem restrict_pair : restrict_pair_stmt := by
  intro ι _ _ T p N x i j e k l
  rw [prod_mul_distrib]
  by_cases h : x i=k ∧ x j=l
  · have u (v : ι) : restrictArm i j k l v (x v) = 1 := by
      unfold restrictArm
      split
      next eq => rw [eq,h.1,if_pos rfl]
      split
      next eq => rw [eq,h.2,if_pos rfl]
      rfl
    rw [if_pos h]
    simp only [u,prod_const_one,mul_one,law]
  rw [if_neg h]
  have z : (∏ v, restrictArm i j k l v (x v)) = 0 := by
    by_cases hi : x i=k
    · have hj : x j ≠ l := fun el => h ⟨hi,el⟩
      exact prod_eq_zero (mem_univ j) (by simp [restrictArm,Ne.symm e,hj])
    exact prod_eq_zero (mem_univ i) (by simp [restrictArm,hi])
  rw [z,mul_zero]

def pair_mass_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (p : ι → ℝ) (N : ι → ℕ) {i j : ι}, i ≠ j → (∀ v, N v ≤ T) →
    ∀ k l : Fin (T+1),
    (∑ x : Counts ι T, if x i=k ∧ x j=l then law p N x else 0) =
    bin (p i) (N i) k.val * bin (p j) (N j) l.val
theorem pair_mass : pair_mass_stmt := by
  intro ι _ _ T p N i j e h k l
  let w (v : ι) (z : Fin (T+1)) := bin (p v) (N v) z.val * restrictArm i j k l v z
  have q := Fintype.prod_sum (κ := fun _ : ι => Fin (T+1)) w
  refine Eq.trans ?_ (q.symm.trans ?_)
  · exact sum_congr rfl (fun x _ => (restrict_pair p N x e k l).symm)
  let f (v : ι) := bin (p v) (N v) k.val
  let g (v : ι) := bin (p v) (N v) l.val
  refine Eq.trans ?_ (congrArg₂ (· * ·) (Fintype.prod_ite_eq' i f) (Fintype.prod_ite_eq' j g))
  dsimp only
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro v _
  by_cases ei : v=i
  · subst v
    simp [w,restrictArm,e,f,mul_ite]
  by_cases ej : v=j
  · subst v
    simp [w,restrictArm,ei,g,mul_ite]
  simpa [w,restrictArm,ei,ej] using bin_one (h v) (p v)

def uniform_lower_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)), winnerPair p i r →
    ∀ {N : ℕ → ι → ℕ} {choose : (ι → ℝ) → ι}, evenSplit N → maxima choose →
    ∀ n : ℕ, (1-p i)*p r*Real.exp (-B.J)^n*(1/(n+1:ℝ))^2 ≤
      fixedRisk p i N choose (Fintype.card ι * (n+1))
theorem uniform_lower : uniform_lower_stmt := by
  intro ι _ _ _ i r p B h N choose hu hc n
  let T := Fintype.card ι * (n+1)
  have full (a : ι) : N T a=n+1 := split_fixed hu (n+1) a
  have hn : n+1 ≤ T := Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨k,hk,lower⟩ := strict_reversal (h.1 i) (h.1 r) B n
  let a : Fin (T+1) := ⟨k,by omega⟩
  let b : Fin (T+1) := ⟨k+1,by omega⟩
  have q := pair_mass p (N T) h.2.1 (split_upper hu T) a b
  rw [full i,full r] at q
  refine le_trans (lower.trans q.symm.le) (sum_le_sum ?_)
  intro x _
  by_cases e : x i=a ∧ x r=b
  · have w := hc (observed (N T) x) r
    have bad : choose (observed (N T) x) ≠ i := by
      intro eq
      rw [eq] at w
      simp only [observed,e.1,e.2,a,b,full,Nat.cast_add,Nat.cast_one] at w
      linarith [(div_le_div_iff_of_pos_right (show 0 < (n:ℝ)+1 by positivity)).mp w]
    rw [if_pos e,fixedCell,if_neg bad]
  rw [if_neg e,fixedCell]
  split
  · exact le_rfl
  exact law_pos h.1 _ _

def tiltPair {ι : Type} [DecidableEq ι] (N : ι → ℕ) (i j : ι) (t : ℝ) (m : ℕ) :=
  atArm i (-t*m/N i) + atArm j (t*m/N j)

def tilt_compare_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {x : Counts ι T} {N : ι → ℕ} {i j : ι}, observed N x i ≤ observed N x j →
    ∀ {t : ℝ}, 0 < t → ∀ m, 0 ≤ score (tiltPair N i j t m) x
theorem tilt_compare : tilt_compare_stmt := by
  intro ι _ _ T x N i j e t ht m
  have q := mul_le_mul_of_nonneg_left e (show 0 ≤ t*(m:ℝ) by positivity)
  rw [tiltPair,score_add _ _ _,single_score _ _ _,single_score _ _ _]
  unfold observed at q
  exact (sub_nonneg.mpr q).trans (le_of_eq (by ring))


def mgf_pair_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι}, i ≠ j → ∀ p n a b, mgf p n (atArm i a + atArm j b) =
    moment (p i) a ^ n i * moment (p j) b ^ n j
theorem mgf_pair : mgf_pair_stmt := by
  intro ι _ _ i j ij p n a b
  have pf (r : ι) (t : ℝ) :
      (∏ k, if k=r then moment (p k) t ^ n k else 1) = moment (p r) t ^ n r :=
    Fintype.prod_ite_eq' r (fun k => moment (p k) t ^ n k)
  refine Eq.trans ?_ (congrArg₂ (· * ·) (pf i a) (pf j b))
  dsimp only
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro k _
  by_cases ei : k=i
  · subst k
    simp [atArm,ij]
  by_cases ej : k=j
  · subst k
    simp [atArm,ei]
  simp [atArm,ei,ej,moment]

def tilt_general_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)), winnerPair p i r →
    i ≠ j → ∀ {N : ι → ℕ} {m : ℕ}, 0 < m → (∀ k, m ≤ N k) →
    mgf p N (tiltPair N i j B.t m) ≤ Real.exp (-B.J)^m
theorem tilt_general : tilt_general_stmt := by
  intro ι _ _ i j r p B h e N m hm hw
  rw [tiltPair,mgf_pair e _ _ _ _,← B.cost,mul_pow]
  have f := paid_count (h.1 i) (hm.trans_le (hw i)) (hw i) (-B.t)
  have g := paid_count (h.1 r) (hm.trans_le (hw j)) (hw j) B.t
  have ht := B.ht
  have u := moment_order (h.2.2.2 j e) (show 0 ≤ B.t*m/N j by positivity)
  exact mul_le_mul f ((pow_le_pow_left₀ (moment_pos (h.1 j) _).le u _).trans g)
    (pow_nonneg (moment_pos (h.1 j) _).le _) (pow_nonneg (moment_pos (h.1 i) _).le _)


def fixedPiece {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (p : ι → ℝ) (i j : ι) (N : ι → ℕ) (t : ℝ) (m : ℕ) (x : Counts ι T) :=
  if i=j then 0 else law p N x * Real.exp (score (tiltPair N i j t m) x)

def uniform_upper_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)), winnerPair p i r →
    2 ≤ Fintype.card ι → ∀ {N : ℕ → ι → ℕ} {choose : (ι → ℝ) → ι},
    evenSplit N → maxima choose → ∀ T, Fintype.card ι ≤ T →
    fixedRisk p i N choose T ≤ (Fintype.card ι:ℝ) * Real.exp (-B.J)^(T / Fintype.card ι)
theorem uniform_upper : uniform_upper_stmt := by
  intro ι _ _ i r p B h hk N choose hN hc T ht
  let m := T / Fintype.card ι
  have hm : 0 < m := Nat.div_pos ht (by omega)
  let q := fixedPiece (T := T) p i
  have pos (x : Counts ι T) (j : ι) (_ : j ∈ univ) : 0 ≤ q j (N T) B.t m x := by
    unfold q fixedPiece
    split
    · exact le_rfl
    exact mul_nonneg (law_pos h.1 _ _) (Real.exp_pos _).le
  have cover (x : Counts ι T) : fixedCell p i (N T) choose x ≤ ∑ j, q j (N T) B.t m x := by
    unfold fixedCell
    split
    · exact sum_nonneg (pos x)
    next e =>
      let j := choose (observed (N T) x)
      apply le_trans _ (single_le_sum (pos x) (mem_univ j))
      unfold q fixedPiece
      rw [if_neg (Ne.symm e)]
      exact le_mul_of_one_le_right (law_pos h.1 _ _)
        (Real.one_le_exp_iff.mpr (tilt_compare (hc _ i) B.ht m))
  refine le_trans (sum_le_sum (fun x _ => cover x)) ?_
  rw [sum_comm]
  have bound (j : ι) : (∑ x : Counts ι T, q j (N T) B.t m x) ≤ Real.exp (-B.J)^m := by
    by_cases e : i=j
    · simp only [q,fixedPiece,if_pos e,sum_const_zero]
      positivity
    simp only [q,fixedPiece,if_neg e]
    rw [law_moment p _ _ (split_upper hN T)]
    exact tilt_general B h e hm (fun k => ((hN T).2 k).1)
  refine le_trans (sum_le_sum (fun j _ => bound j)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

/-! Exponents and the effect of rounding. The sandwich below is a definition
by open tests, so no logarithm of a zero risk is ever taken. -/

def eventuallyBeats (p : ℕ → ℝ) (r : ℝ) :=
  ∀ᶠ T : ℕ in atTop, p T ≤ Real.exp (-(r*T))

def achieves (p : ℕ → ℝ) (R : ℝ) := ∀ r < R, eventuallyBeats p r
def exactRate (p : ℕ → ℝ) (R : ℝ) :=
  achieves p R ∧ ∀ r, R < r → ¬ eventuallyBeats p r

def fraction_floor_stmt : Prop := ∀ {K : ℕ}, 0 < K → ∀ {D : ℝ}, 0 < D → ∀ T : ℕ,
    (D/K)*T ≤ D*((T/K:ℕ):ℝ)+D
theorem fraction_floor : fraction_floor_stmt := by
  intro K hk D hd T
  have k : (0:ℝ)<K := by positivity
  have h : T ≤ K*(T/K)+K := by
    have u := Nat.mod_add_div T K
    have v := Nat.mod_lt T hk
    omega
  have z : (T:ℝ) ≤ K*((T/K:ℕ):ℝ)+K := by exact_mod_cast h
  rw [div_mul_eq_mul_div,div_le_iff₀ k]
  linarith [mul_le_mul_of_nonneg_left z hd.le]

def floor_exponent_stmt : Prop := ∀ {K : ℕ}, 0 < K → ∀ {D M : ℝ}, 0 < D → 0 ≤ M →
    ∀ (p : ℕ → ℝ), (∀ T : ℕ, K ≤ T →
      p T ≤ M*((T:ℝ)+1)*Real.exp (-D)^(T/K)) → achieves p (D/K)
theorem floor_exponent : floor_exponent_stmt := by
  intro K hk D M hd hm p bound r hr
  let e := D/K-r
  have he : 0 < e := sub_pos.mpr hr
  have hx := Real.exp_lt_one_iff.mpr (neg_neg_of_pos he)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (Real.exp_pos _).le hx).const_mul (M*2*Real.exp D)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop K,ht.eventually_le_const (by norm_num : (0:ℝ)<1)]
    with T hT h
  change M*2*Real.exp D*((T:ℝ)^1*Real.exp (-e)^T) ≤ 1 at h
  rw [pow_one,← Real.exp_nat_mul] at h
  have q : 1 ≤ (T:ℝ) := by exact_mod_cast (hk.trans_le hT)
  have first : M*((T:ℝ)+1) ≤ M*2*T := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hm
  refine (bound T hT).trans ?_
  calc
    _ ≤ M*2*T * Real.exp (D + (T:ℝ)*(-e) + -(r*T)) := by
      apply mul_le_mul first _ (by positivity) (by positivity)
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      unfold e
      linarith [fraction_floor hk hd T]
    _ = M*2*Real.exp D*((T:ℝ)*Real.exp ((T:ℝ)*(-e))) * Real.exp (-(r*T)) := by
      rw [Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le h

def subsequence_obstruction_stmt : Prop := ∀ {K : ℕ}, 0 < K → ∀ {D c : ℝ},
    0 < D → 0 < c → ∀ (p : ℕ → ℝ),
    (∀ n : ℕ, c*Real.exp (-D)^n*(1/(n+1:ℝ))^2 ≤ p (K*(n+1))) →
    ∀ r, D/K < r → ¬ eventuallyBeats p r
theorem subsequence_obstruction : subsequence_obstruction_stmt := by
  intro K hk D c hd hc p lower r hr fast
  have k : (0:ℝ) < K := by positivity
  have rp : 0 < r := lt_trans (by positivity : 0 < D/K) hr
  let e := r*K-D
  have he : 0 < e := sub_pos.mpr ((div_lt_iff₀ k).mp hr)
  have hx := Real.exp_lt_one_iff.mpr (neg_neg_of_pos he)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (Real.exp_pos _).le hx).const_mul 4
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 fast
  obtain ⟨n,h₀,h₁⟩ := ((eventually_gt_atTop N).and (ht.eventually (gt_mem_nhds hc))).exists
  change 4*((n:ℝ)^2*Real.exp (-e)^n) < c at h₁
  rw [← Real.exp_nat_mul] at h₁
  have hh := (lower n).trans (hN (K*(n+1))
    (le_trans (by omega : N ≤ n+1) (Nat.le_mul_of_pos_left _ hk)))
  have pos : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have q : c * Real.exp ((n:ℝ)*(-D)) ≤
      (n+1:ℝ)^2 * Real.exp (-(r*(K:ℝ)*(n+1))) := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← Real.exp_nat_mul,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc r] at hh
    exact hh.trans (mul_comm _ _).le
  have z : c ≤ 4*((n:ℝ)^2 * Real.exp ((n:ℝ)*(-e))) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos ((n:ℝ)*(-D)))
    refine q.trans ?_
    rw [← mul_assoc, mul_assoc (4*(n:ℝ)^2),← Real.exp_add]
    exact mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (by
      unfold e
      nlinarith [mul_pos rp k])) (Real.exp_pos _).le (by positivity)
  exact (not_lt_of_ge z) h₁

def pilotLength (K T : ℕ) := T/(2*K)

def ownSplit {ι : Type} [Fintype ι] [Nonempty ι] : ℕ → ι → ℕ :=
  Classical.choose split_exists

def adaptiveRisk {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℝ) (i : ι) (T : ℕ) :=
  let K := Fintype.card ι
  let n := pilotLength K T
  if n=0 then fixedRisk p i ownSplit top T else pilotRisk p i (K-1) n T

def batchTwo {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} (x : Counts ι n) :=
  let d := Fintype.card ι - 1
  extra n d (shift d (second x)) (chooseLow x)

def padding (K T : ℕ) := T % (2*K)

def legal_schedule_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    3 ≤ Fintype.card ι → ∀ T (x : Counts ι (pilotLength (Fintype.card ι) T)),
    let K := Fintype.card ι
    let n := pilotLength K T
    let f := batchTwo x
    ((∑ j, (n+f j))+padding K T = T) ∧ (∀ j, 7*n ≤ 4*(n+f j) ∧ n+f j ≤ T)
theorem legal_schedule : legal_schedule_stmt := by
  intro ι _ _ _ hk T x
  let K := Fintype.card ι
  let d := K-1
  let n := pilotLength K T
  let s := shift d (second x)
  let h := chooseLow x
  have hK : Fintype.card ι = d+1 := by unfold d K; omega
  have hd : 0 < d := by omega
  obtain ⟨a,_,e,_⟩ := shift_bounds hd (second_bounds x).1
  have t : 4*(d*s) ≤ n := by
    rw [← Nat.mul_assoc]
    exact a.trans (second_bounds x).1
  have sums : 2*n*(d+1)+padding K T = T := by
    rw [← hK, show 2*n*Fintype.card ι = 2*K*n by unfold K; ring,add_comm]
    exact Nat.mod_add_div T _
  have r (j) : n+batchTwo x j = total n d s h j := (counts_ok hK e h).2.1 j
  change (∑ j, (n+batchTwo x j))+padding K T=T ∧ ∀ j,
    7*n ≤ 4*(n+batchTwo x j) ∧ n+batchTwo x j ≤ T
  simp only [r]
  refine ⟨?_,?_⟩
  · rw [(counts_ok hK e h).2.2]
    exact sums
  intro j
  refine ⟨?_,(total_bound hK e (show 2*n*(d+1) ≤ T by omega) h j).2⟩
  unfold total
  split <;> omega

def adaptive_mass_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    3 ≤ Fintype.card ι → ∀ (p : ι → ℝ) (T : ℕ),
    let n := pilotLength (Fintype.card ι) T
    (∑ x : Counts ι n, ∑ y : Counts ι T,
      law p (fun _ => n) x * law p (batchTwo x) y) = 1
theorem adaptive_mass : adaptive_mass_stmt := by
  intro ι _ _ _ hk p T
  let n := pilotLength (Fintype.card ι) T
  refine Eq.trans ?_ (mass_one (T := n) p (fun _ => n) (fun _ => le_refl _))
  refine sum_congr rfl ?_
  intro x _
  have bound (j : ι) : batchTwo x j ≤ T := by
    have := ((legal_schedule hk T x).2 j).2
    omega
  rw [← mul_sum,mass_one p _ bound,mul_one]

def fixed_range_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {N : ℕ → ι → ℕ}, evenSplit N → ∀ {p : ι → ℝ}, (∀ j, interior (p j)) →
    ∀ i choose T, 0 ≤ fixedRisk p i N choose T ∧ fixedRisk p i N choose T ≤ 1
theorem fixed_range : fixed_range_stmt := by
  intro ι _ _ N hn p hp i choose T
  constructor
  · exact sum_nonneg (fun x _ => by
      unfold fixedCell
      split
      · exact le_rfl
      exact law_pos hp _ _)
  refine le_trans ?_ (mass_one p (N T) (split_upper hn T)).le
  refine sum_le_sum ?_
  intro x _
  unfold fixedCell
  split
  · exact law_pos hp _ _
  exact le_rfl

def adaptive_range_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    3 ≤ Fintype.card ι → ∀ {p : ι → ℝ}, (∀ j, interior (p j)) →
    ∀ i T, 0 ≤ adaptiveRisk p i T ∧ adaptiveRisk p i T ≤ 1
theorem adaptive_range : adaptive_range_stmt := by
  intro ι _ _ _ hk p hp i T
  simp only [adaptiveRisk]
  split
  · exact fixed_range (Classical.choose_spec split_exists) hp _ _ _
  constructor
  · refine sum_nonneg (fun x _ => sum_nonneg (fun y _ => ?_))
    simp only [errorCell]
    split
    · exact le_rfl
    exact mul_nonneg (law_pos hp _ _) (law_pos hp _ _)
  refine le_trans ?_ (adaptive_mass hk p T).le
  refine sum_le_sum (fun x _ => sum_le_sum (fun y _ => ?_))
  simp only [errorCell]
  split
  · exact mul_nonneg (law_pos hp _ _) (law_pos hp _ _)
  exact le_rfl

def uniform_exact_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)), winnerPair p i r →
    2 ≤ Fintype.card ι → ∀ {N : ℕ → ι → ℕ} {choose : (ι → ℝ) → ι},
    evenSplit N → maxima choose → exactRate (fixedRisk p i N choose) (B.J / Fintype.card ι)
theorem uniform_exact : uniform_exact_stmt := by
  intro ι _ _ _ i r p B h hk N choose hN hc
  constructor
  · refine floor_exponent Fintype.card_pos B.hJ (M := (Fintype.card ι:ℝ))
      (by positivity) _ ?_
    intro T ht
    refine (uniform_upper B h hk hN hc T ht).trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by simp)) (by positivity)
  exact subsequence_obstruction Fintype.card_pos B.hJ
    (mul_pos (sub_pos.mpr (h.1 i).2) (h.1 r).1) _ (uniform_lower B h hN hc)

def exponentFactor {a b : ℝ} (B : Balance a b) (d : ℕ) := 2*B.J - Real.log (gain B d)

def factor_strict_stmt : Prop := ∀ {a b : ℝ}, interior b → ∀ (B : Balance a b) {d : ℕ},
    0 < d → 2*B.J < exponentFactor B d
theorem factor_strict : factor_strict_stmt := by
  intro a b hb B d hd
  have q := gain_open hb B hd
  unfold exponentFactor
  linarith [Real.log_neg q.1 q.2]

def cost_identity_stmt : Prop := ∀ {a b : ℝ}, interior b → ∀ (B : Balance a b) {d : ℕ},
    0 < d → ∀ n, cost B n d = Real.exp B.J * Real.exp (-exponentFactor B d)^n
theorem cost_identity : cost_identity_stmt := by
  intro a b hb B d hd n
  unfold cost exponentFactor
  rw [neg_sub,Real.exp_sub,Real.exp_log (gain_open hb B hd).1,
    div_eq_mul_inv, ← Real.exp_neg, mul_pow, pow_mul, ← Real.exp_nat_mul]
  norm_num
  ring

def adaptive_bound_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)), winnerPair p i r →
    3 ≤ Fintype.card ι → ∀ T, 2*Fintype.card ι ≤ T →
    let K := Fintype.card ι
    adaptiveRisk p i T ≤ (2*(K:ℝ)^3*Real.exp B.J)*((T:ℝ)+1)*
      Real.exp (-exponentFactor B (K-1))^(T/(2*K))
theorem adaptive_bound : adaptive_bound_stmt := by
  intro ι _ _ _ i r p B h hK T ht
  let K := Fintype.card ι
  let n := pilotLength K T
  let d := K-1
  have hk : Fintype.card ι = d+1 := by unfold d K; omega
  have hd : 0 < d := by omega
  have hn : 0 < n := Nat.div_pos ht (by positivity)
  have hnt : 2*n*(d+1) ≤ T := by
    rw [← hk,show 2*n*Fintype.card ι = 2*K*n by unfold K; ring]
    exact Nat.mul_div_le T _
  have smalln : (n:ℝ) ≤ T := by exact_mod_cast Nat.div_le_self T (2*K)
  simp only [adaptiveRisk]
  rw [if_neg hn.ne']
  refine (finite_pilot B h hK hk hn hnt).trans ?_
  rw [cost_identity (h.1 r) B hd n]
  have up : 2*(K:ℝ)^3*(n+1)*(Real.exp B.J * Real.exp (-exponentFactor B d)^n) ≤
      2*(K:ℝ)^3*(T+1)*(Real.exp B.J * Real.exp (-exponentFactor B d)^n) := by
    gcongr
  exact up.trans (le_of_eq (by dsimp only [K,d,n,pilotLength]; ring))

def adaptive_exponent_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)), winnerPair p i r →
    3 ≤ Fintype.card ι →
    let K := Fintype.card ι
    B.J/K < exponentFactor B (K-1)/(2*K) ∧
    achieves (adaptiveRisk p i) (exponentFactor B (K-1)/(2*K))
theorem adaptive_exponent : adaptive_exponent_stmt := by
  intro ι _ _ _ i r p B h hK
  have k : (0:ℝ) < Fintype.card ι := by positivity
  have q := factor_strict (h.1 r) B (show 0 < Fintype.card ι-1 by omega)
  dsimp only
  constructor
  · rw [div_lt_div_iff₀ k (by positivity)]
    linarith [mul_lt_mul_of_pos_right q k]
  have z := floor_exponent (show 0 < 2*Fintype.card ι by positivity)
    (D := exponentFactor B (Fintype.card ι-1)) (by linarith [B.hJ])
    (M := 2*(Fintype.card ι:ℝ)^3*Real.exp B.J) (by positivity)
    _ (adaptive_bound B h hK)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using z

/-- The same two batches work on every instance. Both the comparator and
the adaptive rule are defined by finite sums over actual reward counts.
The selector and allocation of the comparator may vary arbitrarily
subject to rounding and empirical maximization. -/
def strict_gain_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    3 ≤ Fintype.card ι → ∀ p : ι → ℝ, (∀ k, interior (p k)) →
    ∀ i, (∀ k, k ≠ i → p k < p i) → ∃ U A : ℝ, 0 < U ∧ U < A ∧
      achieves (adaptiveRisk p i) A ∧
      ∀ (N : ℕ → ι → ℕ) (choose : (ι → ℝ) → ι), evenSplit N → maxima choose →
        exactRate (fixedRisk p i N choose) U
theorem strict_gain : strict_gain_stmt := by
  intro ι _ _ _ hk p hp i hi
  obtain ⟨r,h⟩ := rivals (by omega : 2 ≤ Fintype.card ι) p hp i hi
  obtain ⟨B⟩ := balance_exists (hp i) (hp r) h.2.2.1
  obtain ⟨w,a⟩ := adaptive_exponent B h hk
  exact ⟨B.J/Fintype.card ι,_,div_pos B.hJ (by positivity),w,a,
    fun _ _ hn hc => uniform_exact B h (by omega) hn hc⟩

/-! A second comparison, against arbitrary adaptive policies (Theorem 3).

On binary reward tapes the policy's private randomization induces a kernel
to a recommendation and terminal counts. Its weight on a particular output
uses only the prefixes consumed by that output. This follows path by path:
if the prefixes agree, the same seed generates the same sequence until
termination. Only this necessary property, budget feasibility and
normalization are used. There is no assumption about convergence of counts,
the number of batches, or the decision rule. -/

abbrev Index (ι : Type) (T : ℕ) := ι × Fin T
abbrev Tape (ι : Type) (T : ℕ) := Index ι T → Bool
abbrev Output (ι : Type) (T : ℕ) := ι × Counts ι T
abbrev Means (ι : Type) (T : ℕ) := Index ι T → ℝ

def seen {ι : Type} {T : ℕ} (o : Output ι T) (v : Index ι T) :=
  v.2.val < (o.2 v.1).val

structure Rule (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) where
  weight : Tape ι T → Output ι T → ℝ
  nonneg : ∀ x o, 0 ≤ weight x o
  total : ∀ x, (∑ o, weight x o) = 1
  budget : ∀ x o, (∑ i, (o.2 i).val) ≠ T → weight x o = 0
  causal : ∀ x y o, (∀ v, seen o v → x v = y v) → weight x o = weight y o

def stationary {ι : Type} {T : ℕ} (p : ι → ℝ) : Means ι T := fun v => p v.1

def prob (a : ℝ) (x : Bool) := if x then a else 1-a

def tapeMass {ι : Type} [Fintype ι] {T : ℕ} (p : Means ι T) (x : Tape ι T) :=
  ∏ v, prob (p v) (x v)

def outMass {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ} (A : Rule ι T)
    (p : Means ι T) (o : Output ι T) := ∑ x, tapeMass p x * A.weight x o

def errorMass {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ} (A : Rule ι T)
    (p : ι → ℝ) (i : ι) (o : Output ι T) :=
  if o.1=i then 0 else outMass A (stationary p) o

def failure {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ} (A : Rule ι T)
    (p : ι → ℝ) (i : ι) := ∑ o, errorMass A p i o

def prob_nonneg_stmt : Prop := ∀ {a : ℝ}, interior a → ∀ z, 0 ≤ prob a z
theorem prob_nonneg : prob_nonneg_stmt := by
  intro a h z
  cases z
  · exact sub_nonneg.mpr h.2.le
  exact h.1.le

def tape_normalized_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (p : Means ι T), (∑ x, tapeMass p x) = 1
theorem tape_normalized : tape_normalized_stmt := by
  intro ι _ _ T p
  have e := Fintype.prod_sum (κ := fun _ : Index ι T => Bool) (fun v z => prob (p v) z)
  refine e.symm.trans ?_
  exact prod_eq_one (fun v _ => by simp [prob])

def out_nonnegative_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {p : Means ι T}, (∀ v, interior (p v)) →
    ∀ o, 0 ≤ outMass A p o
theorem out_nonnegative : out_nonnegative_stmt := by
  intro ι _ _ T A p hp o
  exact sum_nonneg (fun x _ => mul_nonneg
    (prod_nonneg (fun v _ => prob_nonneg (hp v) _)) (A.nonneg x o))

def out_normalized_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) (p : Means ι T), (∑ o, outMass A p o) = 1
theorem out_normalized : out_normalized_stmt := by
  intro ι _ _ T A p
  unfold outMass
  rw [sum_comm]
  simp only [← mul_sum,A.total,mul_one,tape_normalized p]

def out_feasible_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) (p : Means ι T) (o : Output ι T),
    (∑ i, (o.2 i).val) ≠ T → outMass A p o = 0
theorem out_feasible : out_feasible_stmt := by
  intro ι _ _ T A p o h
  exact sum_eq_zero (fun x _ => by rw [A.budget x o h,mul_zero])

def error_nonnegative_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {p : ι → ℝ}, (∀ i, interior (p i)) →
    ∀ i o, 0 ≤ errorMass A p i o
theorem error_nonnegative : error_nonnegative_stmt := by
  intro ι _ _ T A p hp i o
  unfold errorMass
  split
  · exact le_rfl
  exact out_nonnegative A (fun v => hp v.1) o

def failure_nonnegative_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {p : ι → ℝ}, (∀ i, interior (p i)) →
    ∀ i, 0 ≤ failure A p i
theorem failure_nonnegative : failure_nonnegative_stmt := by
  intro ι _ _ T A p hp i
  exact sum_nonneg (fun o _ => error_nonnegative A hp i o)

/-- Exchange the seen parts of two independent tapes. -/
def splice {ι : Type} {T : ℕ} (o : Output ι T) (x y : Tape ι T) : Tape ι T :=
  fun v => if v.2.val < (o.2 v.1).val then x v else y v

def exchange {ι : Type} {T : ℕ} (o : Output ι T) (z : Tape ι T × Tape ι T) :=
  (splice o z.2 z.1,splice o z.1 z.2)

def exchange_twice_stmt : Prop := ∀ {ι : Type} {T : ℕ} (o : Output ι T),
    Function.Involutive (exchange o)
theorem exchange_twice : exchange_twice_stmt := by
  intro ι T o z
  apply Prod.ext <;> funext v <;> simp only [exchange,splice] <;> split <;> rfl

def same_seen_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {p q : Means ι T} (o : Output ι T),
    (∀ v, seen o v → p v = q v) → outMass A p o = outMass A q o
theorem same_seen : same_seen_stmt := by
  intro ι _ _ T A p q o h
  let f (z : Tape ι T × Tape ι T) := tapeMass p z.1 * tapeMass q z.2 * A.weight z.1 o
  let g (z : Tape ι T × Tape ι T) := tapeMass p z.1 * tapeMass q z.2 * A.weight z.2 o
  have s (z : Tape ι T × Tape ι T) : f z = g (exchange o z) := by
    have w : tapeMass p z.1 * tapeMass q z.2 =
        tapeMass p (splice o z.2 z.1) * tapeMass q (splice o z.1 z.2) := by
      unfold tapeMass
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro v _
      simp only [splice]
      split
      next e => rw [h v e,mul_comm]
      rfl
    have t : A.weight z.1 o = A.weight (splice o z.1 z.2) o :=
      A.causal _ _ _ (fun v e => (if_pos e).symm)
    exact congrArg₂ (· * ·) w t
  have a : ∑ z, f z = ∑ z, g z :=
    Fintype.sum_equiv (exchange_twice o).toPerm f g s
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at a
  simp only [f,g,← sum_mul,← mul_sum,tape_normalized q,mul_one] at a
  unfold outMass
  refine a.trans ?_
  rw [sum_comm]
  simp only [← sum_mul,tape_normalized p,one_mul]

def bump {ι : Type} [DecidableEq ι] (p : ι → ℝ) (i : ι) (b : ℝ) (j : ι) :=
  if j=i then b else p j

def capLift {ι : Type} [DecidableEq ι] {T : ℕ} (p : ι → ℝ) (i : ι) (b : ℝ)
    (n : ℕ) : Means ι T :=
  fun v => if v.1=i ∧ v.2.val<n then b else p v.1

def densityCost (a b : ℝ) := Real.log ((1-a)/(1-b))

def bump_open_stmt : Prop := ∀ {ι : Type} [DecidableEq ι] {p : ι → ℝ} {b : ℝ},
    (∀ v, interior (p v)) → interior b → ∀ i v, interior (bump p i b v)
theorem bump_open : bump_open_stmt := by
  intro ι _ p b hp hb i v
  unfold bump
  split
  · exact hb
  exact hp v

def cap_open_stmt : Prop := ∀ {ι : Type} [DecidableEq ι] {T : ℕ}
    {p : ι → ℝ} {b : ℝ}, (∀ v, interior (p v)) → interior b → ∀ i n v,
    interior (capLift (T := T) p i b n v)
theorem cap_open : cap_open_stmt := by
  intro ι _ T p b hp hb i n v
  unfold capLift
  split
  · exact hb
  exact hp _

def ratio_cost_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b → a ≤ b →
    0 ≤ densityCost a b ∧ ∀ z, prob a z ≤ Real.exp (densityCost a b) * prob b z
theorem ratio_cost : ratio_cost_stmt := by
  intro a b ha hb e
  have pa := sub_pos.mpr ha.2
  have pb := sub_pos.mpr hb.2
  have hm : 1 ≤ (1-a)/(1-b) := (one_le_div pb).mpr (by linarith)
  unfold densityCost
  refine ⟨Real.log_nonneg hm,?_⟩
  intro z
  rw [Real.exp_log (by positivity)]
  cases z
  · exact (div_mul_cancel₀ (1-a) pb.ne').symm.le
  exact e.trans (le_mul_of_one_le_left hb.1.le hm)

def prefix_size_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (i : ι) (n : ℕ), ((univ : Finset (Index ι T)).filter
      (fun v => v.1=i ∧ v.2.val<n)).card ≤ n
theorem prefix_size : prefix_size_stmt := by
  intro ι _ _ T i n
  refine le_trans ?_ (card_range n).le
  apply card_le_card_of_injOn (fun v : Index ι T => v.2.val)
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2.2
  intro v hv w hw e
  exact Prod.ext ((mem_filter.mp hv).2.1.trans (mem_filter.mp hw).2.1.symm)
    (Fin.ext e)

def cap_ratio_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {p : ι → ℝ} {b : ℝ} {i : ι}, (∀ v, interior (p v)) →
    interior b → p i ≤ b → ∀ (n : ℕ) (x : Tape ι T),
    tapeMass (stationary p) x ≤
    Real.exp (densityCost (p i) b * n) * tapeMass (capLift p i b n) x
theorem cap_ratio : cap_ratio_stmt := by
  intro ι _ _ T p b i hp hb e n x
  let c := densityCost (p i) b
  let w (v : Index ι T) := if v.1=i ∧ v.2.val<n then Real.exp c else 1
  have z := ratio_cost (hp i) hb e
  have w₁ : ∏ v, w v ≤ Real.exp (c*n) := by
    unfold w
    rw [← prod_filter,prod_const,← Real.exp_nat_mul,Real.exp_le_exp,mul_comm c]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast prefix_size (T := T) i n) z.1
  have h : ∀ v, interior (capLift (T := T) p i b n v) := cap_open hp hb i n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w₁
    (prod_nonneg (fun v _ => prob_nonneg (h v) (x v))))
  unfold tapeMass
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun v _ => prob_nonneg (hp v.1) _) ?_
  intro v _
  by_cases g : v.1=i ∧ v.2.val<n
  · simp only [stationary,w,capLift,if_pos g]
    rw [g.1]
    exact z.2 _
  simp only [stationary,w,capLift,if_neg g,one_mul]
  exact le_rfl

def cap_mass_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {p : ι → ℝ} {b : ℝ} {i : ι}, (∀ v, interior (p v)) →
    interior b → p i ≤ b → ∀ (n : ℕ) o, outMass A (stationary p) o ≤
      Real.exp (densityCost (p i) b * n)*outMass A (capLift p i b n) o
theorem cap_mass : cap_mass_stmt := by
  intro ι _ _ T A p b i hp hb e n o
  unfold outMass
  rw [mul_sum]
  exact sum_le_sum (fun x _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cap_ratio hp hb e n x) (A.nonneg _ _))

def cap_agrees_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) (p : ι → ℝ) (b : ℝ) (i : ι) (n : ℕ)
    (o : Output ι T), (o.2 i).val ≤ n →
    outMass A (capLift p i b n) o = outMass A (stationary (bump p i b)) o
theorem cap_agrees : cap_agrees_stmt := by
  intro ι _ _ T A p b i n o e
  apply same_seen A o
  intro v h
  by_cases g : v.1=i
  · have f : v.2.val < n := by
      unfold seen at h
      rw [g] at h
      omega
    simp [capLift,stationary,bump,g,f]
  simp [capLift,stationary,bump,g]

def share (K T : ℕ) := T/K + if T%K = 0 then 0 else 1

def hits {ι : Type} [Fintype ι] {T : ℕ} (o : Output ι T) (i : ι) :=
  share (Fintype.card ι) T ≤ (o.2 i).val

def threshold_stmt : Prop := ∀ {K : ℕ}, 0 < K → ∀ T : ℕ,
    share K T = T/K ∧ T=K*(T/K) ∨ share K T=T/K+1 ∧ K*(T/K)<T ∧ T<K*(T/K+1)
theorem threshold : threshold_stmt := by
  intro K hk T
  have u := Nat.mod_add_div T K
  have v := Nat.mod_lt T hk
  by_cases h : T%K=0
  · exact .inl ⟨by simp [share,h],by omega⟩
  exact .inr ⟨by simp [share,h],by omega,by rw [Nat.mul_add,Nat.mul_one]; omega⟩

def hit_exists_stmt : Prop := ∀ {ι : Type} [Fintype ι] [Nonempty ι] {T : ℕ}
    (o : Output ι T), (∑ i, (o.2 i).val) = T → ∃ i, hits o i
theorem hit_exists : hit_exists_stmt := by
  intro ι _ _ T o budget
  by_contra! h
  have e : ∑ i, (o.2 i).val < ∑ _i : ι, share (Fintype.card ι) T :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => lt_of_not_ge (h i))
  rw [budget,sum_const,card_univ,smul_eq_mul] at e
  rcases threshold (show 0 < Fintype.card ι from Fintype.card_pos) T with ⟨r,u⟩|⟨r,u,_⟩
  · rw [r] at e
    omega
  have s : ∑ i, (o.2 i).val ≤ ∑ _i : ι, T / Fintype.card ι := by
    refine sum_le_sum ?_
    intro j _
    have z := h j
    unfold hits at z
    omega
  rw [budget,sum_const,card_univ,smul_eq_mul] at s
  omega

def other_small_stmt : Prop := ∀ {ι : Type} [Fintype ι] {T : ℕ},
    2 ≤ Fintype.card ι → ∀ (o : Output ι T) (i : ι), (∑ j, (o.2 j).val) = T →
    hits o i → ∃ j, i ≠ j ∧ (o.2 j).val ≤ T/Fintype.card ι
theorem other_small : other_small_stmt := by
  classical
  intro ι _ T hk o i budget hi
  by_contra! h
  have all : ∀ j, i ≠ j → T/Fintype.card ι < (o.2 j).val := h
  unfold hits at hi
  rcases threshold (by omega : 0 < Fintype.card ι) T with ⟨r,u⟩|⟨r,_,v⟩
  · obtain ⟨j,_,e⟩ := exists_mem_ne (s := (univ : Finset ι)) (by rwa [card_univ]) i
    have e' : ∑ _j : ι, T/Fintype.card ι < ∑ j, (o.2 j).val := by
      refine sum_lt_sum ?_ ⟨j,mem_univ _,all j (Ne.symm e)⟩
      intro k _
      by_cases eq : i=k
      · subst k; omega
      exact (all _ eq).le
    rw [sum_const,card_univ,smul_eq_mul,budget] at e'
    omega
  have e' : (∑ _j : ι, (T/Fintype.card ι+1)) ≤ ∑ j, (o.2 j).val := by
    refine sum_le_sum ?_
    intro k _
    by_cases e : i=k
    · subst k; omega
    exact all _ e
  rw [sum_const,card_univ,smul_eq_mul,budget] at e'
  omega

def reach {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ} (A : Rule ι T)
    (p : Means ι T) (i : ι) := by
  classical
  exact ∑ o, if hits o i then outMass A p o else 0

def reach_switch_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) (p : ι → ℝ) (i : ι) (b : ℝ),
    reach A (capLift p i b (share (Fintype.card ι) T)) i = reach A (stationary (bump p i b)) i
theorem reach_switch : reach_switch_stmt := by
  classical
  intro ι _ _ T A p i b
  have r (q : Means ι T) : reach A q i = 1 - ∑ o, if hits o i then 0 else outMass A q o := by
    apply eq_sub_iff_add_eq.mpr
    unfold reach
    rw [← sum_add_distrib,← out_normalized A q]
    apply sum_congr rfl
    intro o _
    split <;> simp
  rw [r,r]
  apply congrArg (fun x : ℝ => 1-x)
  refine sum_congr rfl ?_
  intro o _
  split
  · rfl
  next h => exact cap_agrees A _ _ _ _ o (lt_of_not_ge h).le

def reach_transfer_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {p : ι → ℝ} {b : ℝ} {i : ι}, (∀ v, interior (p v)) →
    interior b → p i ≤ b →
    reach A (stationary p) i ≤ Real.exp (densityCost (p i) b * share (Fintype.card ι) T)
      *reach A (stationary (bump p i b)) i
theorem reach_transfer : reach_transfer_stmt := by
  intro ι _ _ T A p b i hp hb e
  rw [← reach_switch A p i b]
  unfold reach
  rw [mul_sum]
  apply sum_le_sum
  intro o _
  split
  · exact cap_mass A hp hb e _ o
  simp

def some_reach_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ℕ} (A : Rule ι T) {p : ι → ℝ}, (∀ v, interior (p v)) →
    1 ≤ ∑ i, reach A (stationary p) i
theorem some_reach : some_reach_stmt := by
  classical
  intro ι _ _ _ T A p hp
  unfold reach
  rw [sum_comm,← out_normalized A (stationary p)]
  apply sum_le_sum
  intro o _
  have w := out_nonnegative A (p := stationary p) (fun v => hp v.1) o
  have z (i : ι) (_ : i ∈ univ) : 0 ≤ if hits o i then outMass A (stationary p) o else 0 :=
    by split <;> first | exact w | exact le_rfl
  by_cases h : (∑ j, (o.2 j).val) = T
  · obtain ⟨i,g⟩ := hit_exists o h
    exact le_trans (if_pos g).symm.le (single_le_sum z (mem_univ i))
  exact (out_feasible A _ o h).le.trans (sum_nonneg z)

def firstModel {ι : Type} [DecidableEq ι] (a b : ℝ) (i : ι) := bump (fun _ => a) i b

def alternative {ι : Type} [DecidableEq ι] (a b c : ℝ) (i j : ι) :=
  if i=j then firstModel a b i else bump (firstModel a b i) j c

def fee {ι : Type} [Fintype ι] [DecidableEq ι] (T : ℕ) (a c : ℝ) (i j : ι) : ℝ :=
  if i=j then 0 else densityCost a c * ((T/Fintype.card ι:ℕ):ℝ)

def bill {ι : Type} [Fintype ι] [DecidableEq ι] (T : ℕ) (a b c : ℝ) (i j : ι) :=
  densityCost a b * share (Fintype.card ι) T + fee T a c i j

def alt_open_stmt : Prop := ∀ {ι : Type} [DecidableEq ι] {a b c : ℝ},
    interior a → interior b → interior c → ∀ i j v : ι, interior (alternative a b c i j v)
theorem alt_open : alt_open_stmt := by
  intro ι _ a b c ha hb hc i j v
  unfold alternative
  split
  · exact bump_open (fun _ => ha) hb i v
  exact bump_open (bump_open (fun _ => ha) hb i) hc j v

def cover_reach_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {a b c : ℝ}, 2 ≤ Fintype.card ι →
    interior a → interior b → interior c → a ≤ c → ∀ (i : ι) (o : Output ι T),
    hits o i → outMass A (stationary (firstModel a b i)) o ≤
    ∑ j, Real.exp (fee T a c i j) * errorMass A (alternative a b c i j) j o
theorem cover_reach : cover_reach_stmt := by
  intro ι _ _ T A a b c hk ha hb hc e i o h
  have f (j : ι) (_ : j ∈ univ) :
      0 ≤ Real.exp (fee T a c i j) * errorMass A (alternative a b c i j) j o :=
    mul_nonneg (Real.exp_pos _).le (error_nonnegative A (alt_open ha hb hc i j) j o)
  by_cases r : o.1=i
  · by_cases w : (∑ j, (o.2 j).val) = T
    · obtain ⟨j,ne,hj⟩ := other_small hk o i w h
      apply le_trans _ (single_le_sum f (mem_univ j))
      rw [fee,if_neg ne,alternative,if_neg ne,errorMass,if_neg (r ▸ ne : o.1 ≠ j)]
      have eq : firstModel a b i j=a := if_neg (Ne.symm ne)
      have hp := bump_open (ι := ι) (fun _ => ha) hb i
      have q := cap_mass A (p := firstModel a b i) hp hc (eq.le.trans e)
        (T/Fintype.card ι) o
      rw [eq,cap_agrees A _ _ j _ o hj] at q
      exact q
    exact (out_feasible A _ o w).le.trans (sum_nonneg f)
  apply le_trans _ (single_le_sum f (mem_univ i))
  simp [fee,alternative,errorMass,r]

def reach_bound_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {a b c : ℝ}, 2 ≤ Fintype.card ι →
    interior a → interior b → interior c → a ≤ b → a ≤ c → ∀ i : ι,
    reach A (stationary (fun _ => a)) i ≤
    ∑ j, Real.exp (bill T a b c i j) * failure A (alternative a b c i j) j
theorem reach_bound : reach_bound_stmt := by
  classical
  intro ι _ _ T A a b c hk ha hb hc e g i
  refine le_trans (reach_transfer A (p := fun _ => a) (fun _ => ha) hb e) ?_
  simp only [bill, Real.exp_add, mul_assoc, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simp only [failure,mul_sum]
  rw [sum_comm]
  unfold reach
  refine sum_le_sum ?_
  intro o _
  split
  next h => exact cover_reach A hk ha hb hc g i o h
  exact sum_nonneg (fun j _ => mul_nonneg (Real.exp_pos _).le
    (error_nonnegative A (alt_open ha hb hc i j) j o))

def switch_sum_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {a b c : ℝ}, 2 ≤ Fintype.card ι →
    interior a → interior b → interior c → a < b → b < c →
    1 ≤ ∑ i : ι, ∑ j : ι, Real.exp (bill T a b c i j) * failure A (alternative a b c i j) j
theorem switch_sum : switch_sum_stmt := by
  intro ι _ _ T A a b c hk ha hb hc ab bc
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact le_trans (some_reach A (p := fun _ => a) (fun _ => ha))
    (sum_le_sum (fun i _ => reach_bound A hk ha hb hc ab.le (ab.trans bc).le i))

def switch_price_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (A : Rule ι T) {a b c : ℝ}, 2 ≤ Fintype.card ι →
    interior a → interior b → interior c → a < b → b < c →
    ∃ i j : ι, Real.exp (-bill T a b c i j)/(Fintype.card ι:ℝ)^2 ≤
      failure A (alternative a b c i j) j
theorem switch_price : switch_price_stmt := by
  intro ι _ _ T A a b c hk ha hb hc ab bc
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h := switch_sum A hk ha hb hc ab bc
  by_contra! g
  have k : (0:ℝ) < Fintype.card ι := by positivity
  have f (i j : ι) : Real.exp (bill T a b c i j) * failure A (alternative a b c i j) j <
      1/(Fintype.card ι:ℝ)^2 := by
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (g i j) (Real.exp_pos _)) ?_
    rw [← mul_div_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have z := h.trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
    sum_lt_sum_of_nonempty univ_nonempty (fun j _ => f i j)))
  simp only [sum_const,card_univ,nsmul_eq_mul] at z
  field_simp at z
  linarith

abbrev SequenceRule (ι : Type) [Fintype ι] [DecidableEq ι] := ∀ T : ℕ, Rule ι T

def ruleRisk {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : SequenceRule ι) (p : ι → ℝ) (i : ι) (T : ℕ) := failure (A T) p i

def priceTerm {ι : Type} [DecidableEq ι] (a b c : ℝ) (i j : ι) :=
  densityCost a b + if i=j then 0 else densityCost a c

def bill_multiple_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (a b c : ℝ) (i j : ι), bill (Fintype.card ι*n) a b c i j =
    priceTerm a b c i j*n
theorem bill_multiple : bill_multiple_stmt := by
  intro ι _ _ _ n a b c i j
  by_cases e : i=j <;>
    simp [bill,share,fee,priceTerm,e,Nat.mul_div_cancel_left _ Fintype.card_pos,
      Nat.mul_mod_right,add_mul]

def price_fails_stmt : Prop := ∀ {K : ℕ}, 0 < K → ∀ {p : ℕ → ℝ} {r D : ℝ},
    eventuallyBeats p r → D/K < r →
    ∀ᶠ n : ℕ in atTop, p (K*n) < Real.exp (-(D*n))/(K:ℝ)^2
theorem price_fails : price_fails_stmt := by
  intro K hk p r D fast hr
  have k : (0:ℝ) < K := by positivity
  have e : D-r*K < 0 := sub_neg.mpr ((div_lt_iff₀ k).mp hr)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr e)
  obtain ⟨N,g⟩ := eventually_atTop.1 fast
  filter_upwards [eventually_ge_atTop N,
    h.eventually (gt_mem_nhds (show 0 < 1/(K:ℝ)^2 by positivity))] with n ne z
  have w := g (K*n) (ne.trans (Nat.le_mul_of_pos_left _ hk))
  rw [Nat.cast_mul] at w
  change Real.exp (D-r*K)^n < _ at z
  rw [← Real.exp_nat_mul] at z
  refine w.trans_lt ?_
  have eq : -(r*(K*n:ℝ)) = -(D*n)+(n:ℝ)*(D-r*K) := by ring
  rw [eq,Real.exp_add,div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left z (Real.exp_pos _)

def fixed_obstruction_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : SequenceRule ι) {a b c : ℝ}, 2 ≤ Fintype.card ι →
    interior a → interior b → interior c → a < b → b < c →
    ∃ i j : ι, ∀ r : ℝ, priceTerm a b c i j / Fintype.card ι < r →
      ¬ eventuallyBeats (ruleRisk A (alternative a b c i j) j) r
theorem fixed_obstruction : fixed_obstruction_stmt := by
  classical
  intro ι _ _ A a b c hk ha hb hc ab bc
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_contra! h
  have low : ∀ᶠ n : ℕ in atTop, ∀ i j : ι,
      ruleRisk A (alternative a b c i j) j (Fintype.card ι*n) <
      Real.exp (-(priceTerm a b c i j*n))/(Fintype.card ι:ℝ)^2 := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    obtain ⟨r,hr,fast⟩ := h i j
    exact price_fails Fintype.card_pos fast hr
  obtain ⟨n,w⟩ := low.exists
  obtain ⟨i,j,g⟩ := switch_price (A (Fintype.card ι*n)) hk ha hb hc ab bc
  rw [bill_multiple _ _ _ _ _ _] at g
  exact (not_lt_of_ge g) (w i j)

/-! A variational definition of the static comparator. It is convenient
to compare against every achievable floor rather than introducing a
supremum and then proving attainment. Their supremum is (6). -/

def binaryKL (x p : ℝ) := x*(Real.log x - Real.log p) +
  (1-x)*(Real.log (1-x)-Real.log (1-p))

def staticFloor {ι : Type} [Fintype ι] (p : ι → ℝ) (i : ι) (G : ℝ) :=
  ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
    ∀ j, i ≠ j → ∀ x, interior x →
    G ≤ w i*binaryKL x (p i) + w j*binaryKL x (p j)

def log_tangent_stmt : Prop := ∀ {x p : ℝ}, 0 < x → 0 < p →
    x-p ≤ x*(Real.log x - Real.log p)
theorem log_tangent : log_tangent_stmt := by
  intro x p hx hp
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hx)) hx.le
  rw [Real.log_div hp.ne' hx.ne',mul_sub x (p/x),mul_div_cancel₀ _ hx.ne'] at h
  linarith

def kl_nonnegative_stmt : Prop := ∀ {x p : ℝ}, interior x → interior p → 0 ≤ binaryKL x p
theorem kl_nonnegative : kl_nonnegative_stmt := by
  intro x p hx hp
  unfold binaryKL
  linarith [log_tangent hx.1 hp.1, log_tangent (sub_pos.mpr hx.2) (sub_pos.mpr hp.2)]

def change_kl_stmt : Prop := ∀ {x p u t : ℝ}, interior p → interior u →
    p * Real.exp t = moment p t * u → 1-p = moment p t * (1-u) →
    binaryKL x p = binaryKL x u + x*t - Real.log (moment p t)
theorem change_kl : change_kl_stmt := by
  intro x p u t hp hu e f
  have a := congrArg Real.log e
  have b := congrArg Real.log f
  have m := moment_pos hp t
  rw [Real.log_mul hp.1.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_mul m.ne' hu.1.ne'] at a
  rw [Real.log_mul m.ne' (sub_pos.mpr hu.2).ne'] at b
  unfold binaryKL
  linear_combination x * (-a) + (1-x) * (-b)

def variational_kl_stmt : Prop := ∀ {x p : ℝ}, interior x → interior p →
    ∀ t : ℝ, x*t-Real.log (moment p t) ≤ binaryKL x p
theorem variational_kl : variational_kl_stmt := by
  intro x p hx hp t
  let u := p * Real.exp t / moment p t
  have h := moment_pos hp t
  have a : 0 < p * Real.exp t := mul_pos hp.1 (Real.exp_pos _)
  have hu : interior u := ⟨div_pos a h,(div_lt_one h).mpr (by unfold moment; linarith [hp.2])⟩
  have e : p*Real.exp t = moment p t * u := (mul_div_cancel₀ _ h.ne').symm
  have b : 1-p = moment p t * (1-u) := by
    rw [mul_sub,← e,mul_one]
    unfold moment
    ring
  rw [change_kl (x := x) hp hu e b]
  linarith [kl_nonnegative hx hu]

def meeting_cost_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b →
    ∀ B : Balance a b, binaryKL B.u a + binaryKL B.u b = B.J
theorem meeting_cost : meeting_cost_stmt := by
  intro a b ha hb B
  have e := tilt_id B.left
  have f := tilt_id B.right
  rw [change_kl ha B.hu e.1 e.2,change_kl hb B.hu f.1 f.2]
  have h := congrArg Real.log B.cost
  rw [Real.log_mul (moment_pos ha _).ne' (moment_pos hb _).ne',Real.log_exp] at h
  have z : binaryKL B.u B.u = 0 := by simp [binaryKL]
  linarith

def static_ceiling_stmt : Prop := ∀ {ι : Type} [Fintype ι] {p : ι → ℝ} {i r : ι}
    (B : Balance (p i) (p r)), winnerPair p i r → ∀ {G}, staticFloor p i G → G ≤ B.J
theorem static_ceiling : static_ceiling_stmt := by
  intro ι _ p i r B h G g
  obtain ⟨w,hw,s,m⟩ := g
  have u (j) : w j ≤ 1 :=
    (single_le_sum (f := w) (fun k _ => hw k) (mem_univ j)).trans s.le
  have f (j) := mul_le_of_le_one_left (kl_nonnegative B.hu (h.1 j)) (u j)
  exact (m r h.2.1 B.u B.hu).trans ((add_le_add (f i) (f r)).trans
    (meeting_cost (h.1 i) (h.1 r) B).le)

def endpoint (p : ℝ) := -Real.log (1-p)
def arch (b a w v t : ℝ) := -w*Real.log (moment b (-t))-v*Real.log (moment a (w*t/v))

def cost_le_endpoint_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b →
    densityCost a b ≤ endpoint b
theorem cost_le_endpoint : cost_le_endpoint_stmt := by
  intro a b ha hb
  unfold densityCost endpoint
  rw [Real.log_div (sub_pos.mpr ha.2).ne' (sub_pos.mpr hb.2).ne']
  linarith [Real.log_neg (sub_pos.mpr ha.2) (show 1-a < 1 by linarith [ha.1])]

def arch_floor_stmt : Prop := ∀ {ι : Type} [Fintype ι] {p : ι → ℝ} {i : ι}
    {a w v t : ℝ}, (∀ k, interior (p k)) → interior a → (∀ j, i ≠ j → p j ≤ a) →
    0 < w → 0 < v → 0 < t → w+((Fintype.card ι-1:ℕ):ℝ)*v=1 →
    staticFloor p i (arch (p i) a w v t)
theorem arch_floor : arch_floor_stmt := by
  classical
  intro ι _ p i a w v t hp ha h hw hv ht hs
  let f (j : ι) := if j=i then w else v
  refine ⟨f,fun j => by unfold f; split <;> positivity,?_,?_⟩
  · rw [← add_sum_erase _ _ (mem_univ i)]
    have eq : (∑ j ∈ univ.erase i, f j) = ∑ _j ∈ univ.erase i, v := by
      exact sum_congr rfl (fun _ hj => if_neg (mem_erase.mp hj).1)
    rw [eq,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ]
    simpa [f] using hs
  intro j e x hx
  simp only [f,↓reduceIte,if_neg (Ne.symm e)]
  have u := variational_kl hx (hp i) (-t)
  have z := variational_kl hx (hp j) (w*t/v)
  have m := Real.log_le_log (moment_pos (hp j) _)
    (moment_order (h j e) (show 0 ≤ w*t/v by positivity))
  have first := mul_le_mul_of_nonneg_left u hw.le
  have second := mul_le_mul_of_nonneg_left (le_trans
    (sub_le_sub_left m (x*(w*t/v))) z) hv.le
  have id : v*(x*(w*t/v)) = x*w*t := by field_simp
  unfold arch
  linarith

def small_point_stmt : Prop := ∀ {f : ℝ → ℝ} {d b : ℝ}, ContinuousAt f 0 →
    d < f 0 → 0 < b → ∃ a, 0 < a ∧ a < b ∧ d < f a
theorem small_point : small_point_stmt := by
  intro f d b h e hb
  have near : ∀ᶠ x in 𝓝 (0:ℝ), d < f x := h.eventually (lt_mem_nhds e)
  obtain ⟨δ,hδ,r⟩ := Metric.eventually_nhds_iff.mp near
  let a := min δ b/2
  have pos : 0 < a := by unfold a; positivity
  refine ⟨a,pos,by unfold a; linarith [min_le_right δ b],r ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos pos]
  unfold a
  linarith [min_le_left δ b]

def first_tilt_stmt : Prop := ∀ {b w α : ℝ}, interior b → 1 < α*w →
    ∃ t, 0 < t ∧ endpoint b < α*(-w*Real.log (moment b (-t)))
theorem first_tilt : first_tilt_stmt := by
  intro b w α hb h
  let f (s : ℝ) := α*(-w*Real.log (1-b+b*s))
  have g : ContinuousAt f 0 := by
    have z : ContinuousAt (fun s : ℝ => 1-b+b*s) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact continuousAt_const.mul (continuousAt_const.mul (z.log (by
      simpa using (sub_pos.mpr hb.2).ne')))
  have q : 0 < endpoint b :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hb.2) (by linarith [hb.1]))
  have r : endpoint b < f 0 := by
    have := mul_lt_mul_of_pos_right h q
    unfold f
    simp only [mul_zero,add_zero]
    unfold endpoint at *
    linarith
  obtain ⟨s,hs,hs',e⟩ := small_point g r zero_lt_one
  refine ⟨-Real.log s,neg_pos.mpr (Real.log_neg hs hs'),?_⟩
  rw [neg_neg,moment,Real.exp_log hs]
  exact e

def boundary_point_stmt : Prop := ∀ {b α : ℝ}, interior b → 1 < α → ∀ d : ℕ, 0 < d →
    ∃ a w v t : ℝ, interior a ∧ a < b ∧ 0 < w ∧ 0 < v ∧ 0 < t ∧ w+d*v=1 ∧
      endpoint a+endpoint b < α * arch b a w v t
theorem boundary_point : boundary_point_stmt := by
  intro b α hb h d hd
  have αp : 0 < α := by linarith
  obtain ⟨w,hw,h₁⟩ := exists_between ((div_lt_one αp).mpr h)
  have wp : 0 < w := (div_pos zero_lt_one αp).trans hw
  let v := (1-w)/d
  have vp : 0 < v := div_pos (sub_pos.mpr h₁) (by positivity)
  have vq : w+d*v=1 := by
    rw [show (d:ℝ)*v=1-w from mul_div_cancel₀ _ (by positivity)]
    ring
  have aw : 1 < α*w := by rw [mul_comm]; exact (div_lt_iff₀ αp).mp hw
  obtain ⟨t,ht,e⟩ := first_tilt hb aw
  let f (a : ℝ) := α*arch b a w v t - endpoint a
  have fc : ContinuousAt f 0 := by
    have z : ContinuousAt (fun a => moment a (w*t/v)) 0 :=
      (continuousAt_const.sub continuousAt_id).add (continuousAt_id.mul continuousAt_const)
    have u : ContinuousAt (fun a : ℝ => 1-a) 0 := continuousAt_const.sub continuousAt_id
    exact (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul
      (z.log (by simp [moment]))))).sub (u.log (by simp)).neg
  have f₀ : endpoint b < f 0 := by simpa [f,arch,endpoint,moment] using e
  obtain ⟨a,ha,hab,q⟩ := small_point fc f₀ hb.1
  exact ⟨a,w,v,t,⟨ha,hab.trans hb.2⟩,hab,wp,vp,ht,vq,by unfold f at q; linarith⟩

def best {ι : Type} (p : ι → ℝ) (i : ι) :=
  (∀ k, interior (p k)) ∧ ∀ k, i ≠ k → p k < p i

def endpoint_pos_stmt : Prop := ∀ {p}, interior p → 0 < endpoint p
theorem endpoint_pos : endpoint_pos_stmt := by
  intro p hp
  exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hp.2) (by linarith [hp.1]))

def nested_static_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
    2 ≤ Fintype.card ι → ∀ {α : ℝ}, 1 < α →
    ∃ a b c : ℝ, interior a ∧ interior b ∧ interior c ∧ a < b ∧ b < c ∧
      ∀ i j : ι, best (alternative a b c i j) j ∧
      ∃ G : ℝ, 0 < G ∧ staticFloor (alternative a b c i j) j G ∧ priceTerm a b c i j < α*G
theorem nested_static : nested_static_stmt := by
  intro ι _ _ hk α hα
  have d : 0 < Fintype.card ι-1 := by omega
  let c : ℝ := 1/2
  have hc : interior c := by norm_num [c,interior]
  obtain ⟨b,w,v,t,hb,bc,hw,hv,ht,hs,r⟩ := boundary_point hc hα _ d
  obtain ⟨a,y,z,u,ha,ab,hy,hz,hu,hf,q⟩ := boundary_point hb hα _ d
  have αp : 0 < α := by linarith
  have ep := endpoint_pos ha
  have eq := endpoint_pos hb
  have er := endpoint_pos hc
  refine ⟨a,b,c,ha,hb,hc,ab,bc,?_⟩
  intro i j
  let p := alternative a b c i j
  have hp : ∀ k, interior (p k) := alt_open ha hb hc i j
  by_cases e : i=j
  · have pj : p j=b := by simp [p,alternative,e,firstModel,bump]
    have other (l) (g : j ≠ l) : p l=a := by simp [p,alternative,e,firstModel,bump,Ne.symm g]
    have h := arch_floor (i := j) hp ha (fun l g => (other l g).le) hy hz hu hf
    rw [pj] at h
    refine ⟨⟨hp,fun l g => by change p l < p j; rw [pj,other l g]; exact ab⟩,
      arch b a y z u,pos_of_mul_pos_right (by linarith : 0 < α*arch b a y z u) αp.le,h,?_⟩
    rw [priceTerm,if_pos e]
    linarith [cost_le_endpoint ha hb]
  have pj : p j=c := by simp [p,alternative,e,bump]
  have other (l) (g : j ≠ l) : p l ≤ b := by
    by_cases r : l=i
    · simp [p,alternative,e,firstModel,bump,r]
    simp [p,alternative,e,firstModel,bump,Ne.symm g,r,ab.le]
  have h := arch_floor (i := j) hp hb other hw hv ht hs
  rw [pj] at h
  refine ⟨⟨hp,fun l g => by change p l < p j; rw [pj]; exact (other l g).trans_lt bc⟩,
    arch c b w v t,pos_of_mul_pos_right (by linarith : 0 < α*arch c b w v t) αp.le,h,?_⟩
  rw [priceTerm,if_neg e]
  exact (add_le_add (cost_le_endpoint ha hb) (cost_le_endpoint ha hc)).trans_lt r

def price_lower_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
    2 ≤ Fintype.card ι → ∀ (A : SequenceRule ι) (β : ℝ), 1/(Fintype.card ι:ℝ) < β →
    ∃ (p : ι → ℝ) (i : ι) (G : ℝ), best p i ∧ 0 < G ∧ staticFloor p i G ∧
      ¬ achieves (ruleRisk A p i) (β*G)
theorem price_lower : price_lower_stmt := by
  intro ι _ _ hk A β hβ
  have k : (0:ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  obtain ⟨a,b,c,ha,hb,hc,e,g,w⟩ := nested_static hk ((div_lt_iff₀ k).mp hβ)
  obtain ⟨i,j,f⟩ := fixed_obstruction A hk ha hb hc e g
  obtain ⟨u,G,hG,s,q⟩ := w i j
  have t : priceTerm a b c i j / Fintype.card ι < β*G := (div_lt_iff₀ k).mpr
    (q.trans_eq (by ring))
  obtain ⟨r,hr,hr'⟩ := exists_between t
  exact ⟨_,j,G,u,hG,s,fun h => f r hr (h r hr')⟩

/-! Attainment in the same class of rules, including the case K=2. We
realize a rounded equal allocation on complete tapes and integrate its
exponential loss directly, without a large-deviation hypothesis. -/

def bits {ι : Type} {T : ℕ} (N : ι → ℕ) (x : Tape ι T) (i : ι) :=
  ∑ j : Fin T, if j.val < N i then (if x (i,j) then (1:ℝ) else 0) else 0

def tapeAvg {ι : Type} {T : ℕ} (N : ι → ℕ) (x : Tape ι T) (i : ι) :=
  bits N x i / N i

def readUniform {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ → ι → ℕ} (h : evenSplit N)
    {T : ℕ} (x : Tape ι T) : Output ι T :=
  (top (tapeAvg (N T) x),fun i => ⟨N T i,Nat.lt_succ_of_le (split_upper h T i)⟩)

def read_causal_stmt : Prop := ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    {N : ℕ → ι → ℕ} (h : evenSplit N) {T : ℕ} (x y : Tape ι T) (o : Output ι T),
    (∀ v, seen o v → x v=y v) → o=readUniform h x → o=readUniform h y
theorem read_causal : read_causal_stmt := by
  intro ι _ _ N h T x y o e r
  subst o
  have eq : tapeAvg (N T) x = tapeAvg (N T) y := by
    funext i
    unfold tapeAvg bits
    congr 1
    refine sum_congr rfl ?_
    intro j _
    by_cases g : j.val < N T i
    · rw [e (i,j) g]
    rw [if_neg g,if_neg g]
  simp only [readUniform,eq]

def equalRule {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N : ℕ → ι → ℕ} (h : evenSplit N) (T : ℕ) : Rule ι T where
  weight x o := if o=readUniform h x then 1 else 0
  nonneg _ _ := by split <;> norm_num
  total _ := by simp
  budget x o bad := by
    apply if_neg
    intro eq
    apply bad
    subst o
    exact (h T).1
  causal x y o e := by
    have w : o=readUniform h x ↔ o=readUniform h y :=
      ⟨read_causal h x y o e,read_causal h y x o (fun v hv => (e v hv).symm)⟩
    simp only [w]

def failure_equal_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N : ℕ → ι → ℕ} (h : evenSplit N) (T : ℕ) (p : ι → ℝ) (i : ι),
    failure (equalRule h T) p i =
    ∑ x : Tape ι T, if top (tapeAvg (N T) x)=i then 0 else tapeMass (stationary p) x
theorem failure_equal : failure_equal_stmt := by
  intro ι _ _ _ N h T p i
  let c (o : Output ι T) : ℝ := if o.1=i then 0 else 1
  have eq (o : Output ι T) : errorMass (equalRule h T) p i o =
      ∑ x, c o * (tapeMass (stationary p) x * (equalRule h T).weight x o) := by
    rw [← mul_sum]
    unfold errorMass outMass c
    split <;> simp
  simp only [failure,eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [equalRule,c,mul_ite,readUniform]

def linearScore {ι : Type} [Fintype ι] {T : ℕ} (N : ι → ℕ)
    (r : ι → ℝ) (x : Tape ι T) := ∑ i, r i * bits N x i

def tapeTerm {ι : Type} {T : ℕ} (N : ι → ℕ) (r : ι → ℝ) (v : Index ι T) (z : Bool) :=
  r v.1 * if v.2.val < N v.1 then (if z then (1:ℝ) else 0) else 0

def tape_factor_stmt : Prop := ∀ {ι : Type} {T : ℕ} (N : ι → ℕ) (p r : ι → ℝ)
    (v : Index ι T), (∑ z : Bool, prob (p v.1) z * Real.exp (tapeTerm N r v z)) =
      if v.2.val < N v.1 then moment (p v.1) (r v.1) else 1
theorem tape_factor : tape_factor_stmt := by
  intro ι T N p r v
  by_cases h : v.2.val < N v.1 <;> simp [prob,tapeTerm,h,moment]
  ring

def product_prefix_stmt : Prop := ∀ {n T : ℕ}, n ≤ T → ∀ a : ℝ,
    (∏ j : Fin T, if j.val<n then a else 1) = a^n
theorem product_prefix : product_prefix_stmt := by
  intro n T h a
  rw [← Finset.prod_range (fun j => if j<n then a else 1)]
  refine (prod_subset (range_mono h) ?_).symm.trans ?_
  · intro j _ g
    exact if_neg (fun e => g (mem_range.mpr e))
  refine Eq.trans (prod_congr rfl (g := fun _ => a) ?_) ?_
  · exact fun j hj => if_pos (mem_range.mp hj)
  rw [prod_const,card_range]

def tape_mgf_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    {N : ι → ℕ}, (∀ i, N i ≤ T) → ∀ p r,
    (∑ x : Tape ι T, tapeMass (stationary p) x * Real.exp (linearScore N r x)) =
    mgf p N r
theorem tape_mgf : tape_mgf_stmt := by
  intro ι _ _ T N h p r
  have e := Fintype.prod_sum (κ := fun _ : Index ι T => Bool)
    (fun v z => prob (p v.1) z * Real.exp (tapeTerm N r v z))
  refine Eq.trans ?_ (e.symm.trans ?_)
  · apply sum_congr rfl
    intro x _
    have w : linearScore N r x = ∑ v, tapeTerm N r v (x v) := by
      rw [Fintype.sum_prod_type]
      simp only [linearScore,bits,mul_sum,tapeTerm]
    rw [w,Real.exp_sum,prod_mul_distrib]
    rfl
  simp only [tape_factor N p r]
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl (fun i _ => product_prefix (h i) (moment (p i) (r i)))

def test_tape_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    {x : Tape ι T} {N : ι → ℕ} {i j : ι}, tapeAvg N x i ≤ tapeAvg N x j →
    ∀ {t : ℝ}, 0 < t → ∀ m, 0 ≤ linearScore N (tiltPair N i j t m) x
theorem test_tape : test_tape_stmt := by
  intro ι _ _ T x N i j e t ht m
  have q := mul_le_mul_of_nonneg_left e (show 0 ≤ t*(m:ℝ) by positivity)
  have eq : linearScore N (tiltPair N i j t m) x =
      (-t*m/N i)*bits N x i+(t*m/N j)*bits N x j := by
    simp [linearScore,tiltPair,atArm,add_mul,sum_add_distrib,ite_mul]
  rw [eq]
  unfold tapeAvg at q
  exact (sub_nonneg.mpr q).trans (le_of_eq (by ring))

def tapePiece {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (p : ι → ℝ) (i j : ι) (N : ι → ℕ) (t : ℝ) (m : ℕ) (x : Tape ι T) :=
  if i=j then 0 else tapeMass (stationary p) x * Real.exp (linearScore N (tiltPair N i j t m) x)

def tape_upper_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)), winnerPair p i r →
    ∀ {N : ℕ → ι → ℕ} (hN : evenSplit N) (T : ℕ), Fintype.card ι ≤ T →
    failure (equalRule hN T) p i ≤ (Fintype.card ι:ℝ) * Real.exp (-B.J)^(T / Fintype.card ι)
theorem tape_upper : tape_upper_stmt := by
  intro ι _ _ _ i r p B h N hN T ht
  let m := T / Fintype.card ι
  have hm : 0 < m := Nat.div_pos ht Fintype.card_pos
  let q := tapePiece (T := T) p i
  have w (x : Tape ι T) : 0 ≤ tapeMass (stationary p) x :=
    prod_nonneg (fun v _ => prob_nonneg (h.1 v.1) _)
  have pos (x : Tape ι T) (j : ι) (_ : j ∈ univ) : 0 ≤ q j (N T) B.t m x := by
    unfold q tapePiece
    split
    · exact le_rfl
    exact mul_nonneg (w x) (Real.exp_pos _).le
  have cover (x : Tape ι T) :
      (if top (tapeAvg (N T) x)=i then 0 else tapeMass (stationary p) x) ≤
      ∑ j, q j (N T) B.t m x := by
    split
    · exact sum_nonneg (pos x)
    next e =>
      let j := top (tapeAvg (N T) x)
      apply le_trans _ (single_le_sum (pos x) (mem_univ j))
      unfold q tapePiece
      rw [if_neg (Ne.symm e)]
      exact le_mul_of_one_le_right (w x)
        (Real.one_le_exp_iff.mpr (test_tape (top_le (tapeAvg (N T) x) i) B.ht m))
  rw [failure_equal hN T p i]
  refine le_trans (sum_le_sum (fun x _ => cover x)) ?_
  rw [sum_comm]
  have bound (j : ι) : (∑ x : Tape ι T, q j (N T) B.t m x) ≤ Real.exp (-B.J)^m := by
    by_cases e : i=j
    · simp only [q,tapePiece,if_pos e,sum_const_zero]
      positivity
    simp only [q,tapePiece,if_neg e]
    rw [tape_mgf (split_upper hN T) _ _]
    exact tilt_general B h e hm (fun k => ((hN T).2 k).1)
  refine le_trans (sum_le_sum (fun j _ => bound j)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

def rivals_general_stmt : Prop := ∀ {ι : Type} [Fintype ι], 2 ≤ Fintype.card ι →
    ∀ {p : ι → ℝ} {i}, best p i → ∃ j, winnerPair p i j
theorem rivals_general : rivals_general_stmt := by
  intro ι _ hK p i h
  exact rivals hK p h.1 i (fun k e => h.2 k (Ne.symm e))

def consistent {ι : Type} [Fintype ι] [DecidableEq ι] (A : SequenceRule ι) :=
  ∀ p i, best p i → Tendsto (ruleRisk A p i) atTop (𝓝 0)

def competes {ι : Type} [Fintype ι] [DecidableEq ι] (A : SequenceRule ι) (β : ℝ) :=
  ∀ p i, best p i → ∀ G, 0 < G → staticFloor p i G → achieves (ruleRisk A p i) (β*G)

def rate_mono_stmt : Prop := ∀ {p : ℕ → ℝ} {a b : ℝ}, a ≤ b →
    achieves p b → achieves p a
theorem rate_mono : rate_mono_stmt := by
  intro p a b e h r hr
  exact h r (hr.trans_le e)

def consistent_of_rate_stmt : Prop := ∀ {p : ℕ → ℝ} {d : ℝ}, 0 < d → (∀ T, 0 ≤ p T) →
    achieves p d → Tendsto p atTop (𝓝 0)
theorem consistent_of_rate : consistent_of_rate_stmt := by
  intro p d hd hp h
  obtain ⟨r,a,b⟩ := exists_between hd
  have hx := Real.exp_lt_one_iff.mpr (neg_neg_of_pos a)
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hx
  refine squeeze_zero' (Eventually.of_forall hp) ?_ q
  filter_upwards [h r b] with T e
  rw [← Real.exp_nat_mul,mul_neg,mul_comm (T:ℝ)]
  exact e

def equal_rate_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {i r : ι} {p : ι → ℝ} (B : Balance (p i) (p r)), winnerPair p i r →
    ∀ {N : ℕ → ι → ℕ} (hN : evenSplit N),
    achieves (ruleRisk (equalRule hN) p i) (B.J / Fintype.card ι)
theorem equal_rate : equal_rate_stmt := by
  intro ι _ _ _ i r p B h N hN
  refine floor_exponent Fintype.card_pos B.hJ (M := (Fintype.card ι:ℝ))
    (by positivity) _ ?_
  intro T ht
  refine (tape_upper B h hN T ht).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (by simp)) (by positivity)

def equal_competes_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    2 ≤ Fintype.card ι → ∀ {N : ℕ → ι → ℕ} (hN : evenSplit N),
    consistent (equalRule hN) ∧ competes (equalRule hN) (1/(Fintype.card ι:ℝ))
theorem equal_competes : equal_competes_stmt := by
  intro ι _ _ _ hk N hN
  constructor
  · intro p i h
    obtain ⟨r,w⟩ := rivals_general hk h
    obtain ⟨B⟩ := balance_exists (h.1 i) (h.1 r) w.2.2.1
    exact consistent_of_rate (div_pos B.hJ (by positivity))
      (fun T => failure_nonnegative (equalRule hN T) h.1 i) (equal_rate B w hN)
  intro p i h G _ s
  obtain ⟨r,w⟩ := rivals_general hk h
  obtain ⟨B⟩ := balance_exists (h.1 i) (h.1 r) w.2.2.1
  apply rate_mono _ (equal_rate B w hN)
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (static_ceiling B w s) (by positivity)

/-- The largest achievable simultaneous fraction of the optimal static
exponent is exactly 1/K, i.e. the reciprocal price is K. -/
def sharp_oracle_price_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
    2 ≤ Fintype.card ι → ∀ β : ℝ,
    (∃ A : SequenceRule ι, consistent A ∧ competes A β) ↔ β ≤ 1/(Fintype.card ι:ℝ)
theorem sharp_oracle_price : sharp_oracle_price_stmt := by
  intro ι _ _ hk β
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨A,_,h⟩
    by_contra! e
    obtain ⟨p,i,G,v,hG,s,f⟩ := price_lower hk A β e
    exact f (h p i v G hG s)
  intro e
  obtain ⟨N,hN⟩ := split_exists (ι := ι)
  obtain ⟨c,r⟩ := equal_competes hk hN
  exact ⟨_,c,fun p i v G hG s =>
    rate_mono (mul_le_mul_of_nonneg_right e hG.le) (r p i v G hG s)⟩

def no_fixed_gain_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    2 ≤ Fintype.card ι → ∀ (A : SequenceRule ι) (α : ℝ), 1 < α →
    ∃ (p : ι → ℝ) (i : ι) (U : ℝ), best p i ∧ 0 < U ∧
      (∀ (N : ℕ → ι → ℕ) (choose : (ι → ℝ) → ι), evenSplit N → maxima choose →
        exactRate (fixedRisk p i N choose) U) ∧ ¬ achieves (ruleRisk A p i) (α*U)
theorem no_fixed_gain : no_fixed_gain_stmt := by
  intro ι _ _ _ hk A α h
  have k : (0:ℝ) < Fintype.card ι := by positivity
  obtain ⟨p,i,G,v,_,s,f⟩ := price_lower hk A
    (α/Fintype.card ι) ((div_lt_div_iff_of_pos_right k).mpr h)
  obtain ⟨r,w⟩ := rivals_general hk v
  obtain ⟨B⟩ := balance_exists (v.1 i) (v.1 r) w.2.2.1
  refine ⟨p,i,B.J/Fintype.card ι,v,div_pos B.hJ k,
    fun _ _ hn hc => uniform_exact B w hk hn hc,?_⟩
  intro z
  apply f
  refine rate_mono ?_ z
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (static_ceiling B w s) (by linarith)) k.le

/-! Quantitative compact guarantee. This part proves (12a), including
an explicit allowance when the winner and the runner-up are arbitrarily
close. The bound on the interval is relative to the exact rate of U. -/

def reserve (x y : ℝ) := (x+1)^2/(4*x^2*(1+y))
def smaller (x y : ℝ) := (x-1)^2/(x+y)*(1-reserve x y)
def liftRatio (x y : ℝ) := y*(x^2-1)^2/(x^2*(1+y)^2)

def reserve_open_stmt : Prop := ∀ {x y : ℝ}, 1 < x → 0 < y →
    0 < reserve x y ∧ reserve x y < 1 ∧ 0 < smaller x y
theorem reserve_open : reserve_open_stmt := by
  intro x y hx hy
  have xp : 0 < x := by linarith
  have h : reserve x y < 1 := by
    unfold reserve
    rw [div_lt_one (by positivity)]
    have h₁ : (x+1)^2 < (2*x)^2 := pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    linarith [mul_pos (sq_pos_of_pos xp) hy]
  have s := sub_pos.mpr h
  have v : 0 < x-1 := by linarith
  exact ⟨by unfold reserve; positivity,h,by unfold smaller; positivity⟩

def refined_polynomial_stmt : Prop := ∀ {x y : ℝ}, 1 < x → 0 < y →
    liftRatio x y < 4*smaller x y + smaller x y ^ 2
theorem refined_polynomial : refined_polynomial_stmt := by
  intro x y hx hy
  have xp : 0 < x := by linarith
  have ha : 0 < 3*x-1 := by linarith
  have hb : 0 < x-1 := by linarith
  let P := (x+1)^3*(3*x-1)*(3*x+1) + 8*y*x^2*(x^3+3*x^2+9*x+3)
    + 16*y^2*x^2*(x^3+x^2+5*x+1)+16*y^3*x^2*(3*x+1)
  let denom := 16*x^4*(x+y)^2*(1+y)^2
  have hp : 0 < P := by unfold P; positivity
  have hd : 0 < denom := by unfold denom; positivity
  have e : (4*smaller x y + smaller x y ^ 2-liftRatio x y)*denom=(x-1)^3*P := by
    unfold smaller reserve liftRatio denom P
    field_simp
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ hd.le
  rw [e]
  positivity

def refined_coupon_stmt : Prop := ∀ {x y J : ℝ}, 1 < x → 0 < y →
    Real.exp J=1+liftRatio x y → Real.exp (J/4) < 1+smaller x y
theorem refined_coupon : refined_coupon_stmt := by
  intro x y J hx hy e
  have h := (reserve_open hx hy).2.2
  by_contra! g
  have f := pow_le_pow_left₀ (by positivity) g 4
  rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(J/4)=J by norm_num; ring,e] at f
  linarith [refined_polynomial hx hy,pow_pos h 2,pow_pos h 3,pow_pos h 4]

def quantitative_third_stmt : Prop := ∀ {x y J t : ℝ}, 1 < x → 0 < y →
    Real.exp (t/2)=x → Real.exp J=1+liftRatio x y →
    liftRatio x y / (4*(x^2+y)) <
      1-moment (logistic y) (-(t/2))*moment (logistic (y/x^2)) (t/2+J/4)
theorem quantitative_third : quantitative_third_stmt := by
  intro x y J t hx hy e h
  have xp : 0 < x := by linarith
  let b := y/x^2
  have bp : 0 < b := by unfold b; positivity
  have z := refined_coupon hx hy h
  rw [logistic_moment hy,logistic_moment bp,Real.exp_neg,Real.exp_add,e]
  have w : (1+y*x⁻¹)/(1+y)*((1+b*(x*Real.exp (J/4)))/(1+b)) <
      (1+y*x⁻¹)/(1+y)*((1+b*(x*(1+smaller x y)))/(1+b)) := by
    gcongr
  apply lt_of_eq_of_lt _ (sub_lt_sub_left w 1)
  unfold b smaller reserve liftRatio
  field_simp
  ring

def endpoint_factor_stmt : Prop := ∀ {x y : ℝ}, 1 < x → 0 < y →
    min (logistic (y/x^2)) (1-logistic (y*x^2)) ≤ 1/(x^2+y)
theorem endpoint_factor : endpoint_factor_stmt := by
  intro x y hx hy
  have xp : 0 < x := by linarith
  rcases le_total y 1 with h|h
  · refine (min_le_left _ _).trans ?_
    rw [show logistic (y/x^2) = y/(x^2+y) by unfold logistic; field_simp]
    exact div_le_div_of_nonneg_right h (by positivity)
  refine (min_le_right _ _).trans ?_
  rw [show 1-logistic (y*x^2) = 1/(1+y*x^2) by unfold logistic; field_simp; ring]
  exact one_div_le_one_div_of_le (by positivity) (by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x^2-1 by nlinarith)])

def odds_from_tilt_stmt : Prop := ∀ {p u t : ℝ}, interior u →
    (∀ z, moment p (t+z) = moment p t * moment u z) →
    p = logistic ((u/(1-u))/Real.exp t)
theorem odds_from_tilt : odds_from_tilt_stmt := by
  intro p u t hu h
  obtain ⟨e,f⟩ := tilt_id h
  have q := sub_pos.mpr hu.2
  have r := hu.1
  have hp := Real.exp_pos t
  have w : p*(Real.exp t)*(1-u) = (1-p)*u := by rw [e,f]; ring
  unfold logistic
  field_simp
  linarith

def balanced_odds_stmt : Prop := ∀ {a b : ℝ} (B : Balance a b),
    ∃ x y : ℝ, 1 < x ∧ 0 < y ∧ Real.exp (B.t/2)=x ∧
      a=logistic (y*x^2) ∧ b=logistic (y/x^2) ∧ B.u=logistic y ∧
      Real.exp B.J=1+liftRatio x y
theorem balanced_odds : balanced_odds_stmt := by
  intro a b B
  let x := Real.exp (B.t/2)
  let y := B.u/(1-B.u)
  have ht := B.ht
  have hx : 1 < x := Real.one_lt_exp_iff.mpr (by positivity)
  have xp := Real.exp_pos (B.t/2)
  have hy : 0 < y := div_pos B.hu.1 (sub_pos.mpr B.hu.2)
  have ex : Real.exp B.t = x^2 := by
    rw [show B.t=B.t/2+B.t/2 by ring,Real.exp_add]
    exact (sq _).symm
  have e : a=logistic (y*x^2) := by
    have w := odds_from_tilt B.hu B.left
    rw [Real.exp_neg,ex,div_inv_eq_mul] at w
    exact w
  have f : b=logistic (y/x^2) := by
    have w := odds_from_tilt B.hu B.right
    rw [ex] at w
    exact w
  refine ⟨x,y,hx,hy,rfl,e,f,?_,?_⟩
  · have q := sub_pos.mpr B.hu.2
    have h := B.hu.1
    unfold logistic y
    field_simp
    ring
  have g := B.cost
  have x0 : 0 < x := xp
  have e₁ : moment a (-B.t) = moment (logistic (y*x^2)) (-B.t) :=
    congrArg (fun m => moment m (-B.t)) e
  have e₂ : moment b B.t = moment (logistic (y/x^2)) B.t :=
    congrArg (fun m => moment m B.t) f
  rw [e₁,e₂,logistic_moment (by positivity),logistic_moment (by positivity),
      Real.exp_neg,ex,Real.exp_neg] at g
  have z : Real.exp (-B.J) = (1+liftRatio x y)⁻¹ := by
    rw [Real.exp_neg,← g]
    have p : 0 < 1+liftRatio x y := by
      have s : 0 ≤ liftRatio x y := by unfold liftRatio; positivity
      linarith
    rw [← one_div (1+liftRatio x y),eq_div_iff p.ne']
    unfold liftRatio
    field_simp
    ring
  rw [Real.exp_neg] at z
  exact inv_injective z

def first_margin_stmt : Prop := ∀ {a b : ℝ} (B : Balance a b),
    B.J/4 * min b (1-a) ≤ 1-moment B.u (-(B.t/2))*moment b (B.t/2+B.J/4)
theorem first_margin : first_margin_stmt := by
  intro a b B
  obtain ⟨x,y,hx,hy,ex,e,f,u,g⟩ := balanced_odds B
  have q := quantitative_third hx hy ex g
  rw [← u,← f] at q
  have z := endpoint_factor hx hy
  rw [← e,← f] at z
  have cost : B.J ≤ liftRatio x y := by linarith [Real.add_one_le_exp B.J]
  have J := B.hJ
  refine (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ B.J/4)).trans ?_
  rw [show B.J/4*(1/(x^2+y))=B.J/(4*(x^2+y)) by field_simp]
  exact (div_le_div_of_nonneg_right cost (by positivity)).trans q.le

def arm_margin_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b → ∀ (B : Balance a b),
    b * Real.exp B.J ≤ B.u
theorem arm_margin : arm_margin_stmt := by
  intro a b ha hb B
  have e := (tilt_id B.right).1
  have h : b*Real.exp (-B.J)*Real.exp B.t =
      moment b B.t*(b*(moment a (-B.t)*Real.exp B.t)) := by
    rw [← B.cost]
    ring
  have t := Real.one_le_exp_iff.mpr B.ht.le
  have w : 1 ≤ moment a (-B.t)*Real.exp B.t := by
    rw [moment,add_mul,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero]
    nlinarith [ha.2]
  have q := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hb.1.le w)
    (moment_pos hb B.t).le
  have v : b ≤ Real.exp (-B.J)*B.u := by
    apply le_of_mul_le_mul_right _ (moment_pos hb B.t)
    rw [← h] at q
    linarith [congrArg (Real.exp (-B.J) * ·) e]
  rw [Real.exp_neg,inv_mul_eq_div] at v
  exact (le_div_iff₀ (Real.exp_pos _)).mp v

def second_margin_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b → ∀ (B : Balance a b)
    {d : ℕ}, 0 < d → B.J/4*(b/d) ≤ 1-moment B.u (-(B.J/(4*d)))
theorem second_margin : second_margin_stmt := by
  intro a b ha hb B d hd
  let s := B.J/(4*d)
  have J := B.hJ
  have ds : (1:ℝ) ≤ d := by exact_mod_cast hd
  have sj : s ≤ B.J := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have su : b*Real.exp s ≤ B.u :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr sj) hb.1.le).trans (arm_margin ha hb B)
  have ns : 0 ≤ s := by unfold s; positivity
  have p : 0 ≤ 1-Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have f := mul_le_mul_of_nonneg_right su p
  rw [mul_sub,mul_one,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at f
  rw [show B.J/4*(b/d) = b*s by unfold s; ring]
  change b*s ≤ 1-moment B.u (-s)
  unfold moment
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hb.1.le]

def compact_margin_stmt : Prop := ∀ {a b : ℝ}, interior a → interior b →
    ∀ (B : Balance a b) {d : ℕ}, 0 < d →
    B.J/4 * min (1-a) (b/d) ≤ -Real.log (gain B d)
theorem compact_margin : compact_margin_stmt := by
  intro a b ha hb B d hd
  have hj := B.hJ
  have e : b/(d:ℝ) ≤ b := div_le_self hb.1.le (by exact_mod_cast hd)
  have m : min (1-a) (b/d) ≤ min b (1-a) :=
    le_min ((min_le_right _ _).trans e) (min_le_left _ _)
  have w : B.J/4 * min (1-a) (b/d) ≤ 1-gain B d := by
    have u := mul_le_mul_of_nonneg_left m (show 0 ≤ B.J/4 by positivity)
    have v := mul_le_mul_of_nonneg_left (min_le_right (1-a) (b/d))
      (show 0 ≤ B.J/4 by positivity)
    unfold gain
    exact le_sub_comm.mpr (max_le
      (le_sub_comm.mp (u.trans (first_margin B)))
      (le_sub_comm.mp (v.trans (second_margin ha hb B hd))))
  linarith [Real.log_le_sub_one_of_pos (gain_open hb B hd).1]

def compact_relative_stmt : Prop := ∀ {a b δ : ℝ}, interior a → interior b → 0 < δ →
    δ ≤ b → a ≤ 1-δ → ∀ (B : Balance a b) {d : ℕ}, 0 < d →
    (1+δ/(8*d))*(2*B.J) ≤ exponentFactor B d
theorem compact_relative : compact_relative_stmt := by
  intro a b δ ha hb hδ h₁ h₂ B d hd
  have k : (1:ℝ) ≤ d := by exact_mod_cast hd
  have z : δ/(d:ℝ) ≤ min (1-a) (b/d) :=
    le_min ((div_le_self hδ.le k).trans (by linarith))
      (div_le_div_of_nonneg_right h₁ (by positivity))
  have hj := B.hJ
  have w := (mul_le_mul_of_nonneg_left z (show 0 ≤ B.J/4 by positivity)).trans
    (compact_margin ha hb B hd)
  rw [show (1+δ/(8*d))*(2*B.J) = 2*B.J + B.J/4*(δ/d) by ring]
  unfold exponentFactor
  linarith

def compact_gain_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    3 ≤ Fintype.card ι → ∀ {δ : ℝ}, 0 < δ → ∀ (p : ι → ℝ) (i : ι), best p i →
    (∀ j, δ ≤ p j ∧ p j ≤ 1-δ) →
    ∃ U : ℝ, 0 < U ∧
    achieves (adaptiveRisk p i) ((1+δ/(8*((Fintype.card ι-1:ℕ):ℝ)))*U) ∧
    ∀ (N : ℕ → ι → ℕ) (choose : (ι → ℝ) → ι), evenSplit N → maxima choose →
      exactRate (fixedRisk p i N choose) U
theorem compact_gain : compact_gain_stmt := by
  intro ι _ _ _ hk δ hδ p i h range_p
  obtain ⟨r,w⟩ := rivals_general (by omega : 2 ≤ Fintype.card ι) h
  obtain ⟨B⟩ := balance_exists (h.1 i) (h.1 r) w.2.2.1
  refine ⟨B.J/Fintype.card ι,div_pos B.hJ (by positivity),?_,
    fun _ _ hn hc => uniform_exact B w (by omega) hn hc⟩
  apply rate_mono _ (adaptive_exponent B w hk).2
  have z := compact_relative (h.1 i) (h.1 r) hδ (range_p r).1 (range_p i).2 B
    (show 0 < Fintype.card ι-1 by omega)
  rw [← mul_div_assoc]
  have q : (0:ℝ) < Fintype.card ι := by positivity
  rw [div_le_div_iff₀ q (by positivity)]
  linarith [mul_le_mul_of_nonneg_right z q.le]

end

end EqualPilot

-- Public statement comparisons and dependency reports.
example : EqualPilot.bin_pos_stmt := EqualPilot.bin_pos
#print axioms EqualPilot.bin_pos
example : EqualPilot.law_pos_stmt := EqualPilot.law_pos
#print axioms EqualPilot.law_pos
example : EqualPilot.moment_pos_stmt := EqualPilot.moment_pos
#print axioms EqualPilot.moment_pos
example : EqualPilot.moment_zero_stmt := EqualPilot.moment_zero
#print axioms EqualPilot.moment_zero
example : EqualPilot.bin_moment_stmt := EqualPilot.bin_moment
#print axioms EqualPilot.bin_moment
example : EqualPilot.law_moment_stmt := EqualPilot.law_moment
#print axioms EqualPilot.law_moment
example : EqualPilot.mass_one_stmt := EqualPilot.mass_one
#print axioms EqualPilot.mass_one
example : EqualPilot.score_add_stmt := EqualPilot.score_add
#print axioms EqualPilot.score_add
example : EqualPilot.single_score_stmt := EqualPilot.single_score
#print axioms EqualPilot.single_score
example : EqualPilot.score_three_stmt := EqualPilot.score_three
#print axioms EqualPilot.score_three
example : EqualPilot.mgf_three_stmt := EqualPilot.mgf_three
#print axioms EqualPilot.mgf_three
example : EqualPilot.logistic_open_stmt := EqualPilot.logistic_open
#print axioms EqualPilot.logistic_open
example : EqualPilot.logistic_moment_stmt := EqualPilot.logistic_moment
#print axioms EqualPilot.logistic_moment
example : EqualPilot.logistic_tilt_stmt := EqualPilot.logistic_tilt
#print axioms EqualPilot.logistic_tilt
example : EqualPilot.odds_cover_stmt := EqualPilot.odds_cover
#print axioms EqualPilot.odds_cover
example : EqualPilot.positive_polynomial_stmt := EqualPilot.positive_polynomial
#print axioms EqualPilot.positive_polynomial
example : EqualPilot.coupon_stmt := EqualPilot.coupon
#print axioms EqualPilot.coupon
example : EqualPilot.third_moment_stmt := EqualPilot.third_moment
#print axioms EqualPilot.third_moment
example : EqualPilot.balance_exists_stmt := EqualPilot.balance_exists
#print axioms EqualPilot.balance_exists
example : EqualPilot.moment_order_stmt := EqualPilot.moment_order
#print axioms EqualPilot.moment_order
example : EqualPilot.scaled_exp_stmt := EqualPilot.scaled_exp
#print axioms EqualPilot.scaled_exp
example : EqualPilot.scaled_moment_stmt := EqualPilot.scaled_moment
#print axioms EqualPilot.scaled_moment
example : EqualPilot.paid_count_stmt := EqualPilot.paid_count
#print axioms EqualPilot.paid_count
example : EqualPilot.gain_open_stmt := EqualPilot.gain_open
#print axioms EqualPilot.gain_open
example : EqualPilot.room_stmt := EqualPilot.room
#print axioms EqualPilot.room
example : EqualPilot.rivals_stmt := EqualPilot.rivals
#print axioms EqualPilot.rivals
example : EqualPilot.second_bounds_stmt := EqualPilot.second_bounds
#print axioms EqualPilot.second_bounds
example : EqualPilot.low_stmt := EqualPilot.low
#print axioms EqualPilot.low
example : EqualPilot.outside_stmt := EqualPilot.outside
#print axioms EqualPilot.outside
example : EqualPilot.shift_bounds_stmt := EqualPilot.shift_bounds
#print axioms EqualPilot.shift_bounds
example : EqualPilot.counts_ok_stmt := EqualPilot.counts_ok
#print axioms EqualPilot.counts_ok
example : EqualPilot.total_bound_stmt := EqualPilot.total_bound
#print axioms EqualPilot.total_bound
example : EqualPilot.top_le_stmt := EqualPilot.top_le
#print axioms EqualPilot.top_le
example : EqualPilot.charge_stream_stmt := EqualPilot.charge_stream
#print axioms EqualPilot.charge_stream
example : EqualPilot.charge_all_stmt := EqualPilot.charge_all
#print axioms EqualPilot.charge_all
example : EqualPilot.markov_mixed_stmt := EqualPilot.markov_mixed
#print axioms EqualPilot.markov_mixed
example : EqualPilot.piece_pos_stmt := EqualPilot.piece_pos
#print axioms EqualPilot.piece_pos
example : EqualPilot.select_evidence_stmt := EqualPilot.select_evidence
#print axioms EqualPilot.select_evidence
example : EqualPilot.cover_cell_stmt := EqualPilot.cover_cell
#print axioms EqualPilot.cover_cell
example : EqualPilot.modifier_bound_stmt := EqualPilot.modifier_bound
#print axioms EqualPilot.modifier_bound
example : EqualPilot.evidence_cost_stmt := EqualPilot.evidence_cost
#print axioms EqualPilot.evidence_cost
example : EqualPilot.exact_payment_stmt := EqualPilot.exact_payment
#print axioms EqualPilot.exact_payment
example : EqualPilot.min_counts_stmt := EqualPilot.min_counts
#print axioms EqualPilot.min_counts
example : EqualPilot.factor_cost_stmt := EqualPilot.factor_cost
#print axioms EqualPilot.factor_cost
example : EqualPilot.direct_sum_stmt := EqualPilot.direct_sum
#print axioms EqualPilot.direct_sum
example : EqualPilot.joint_cost_stmt := EqualPilot.joint_cost
#print axioms EqualPilot.joint_cost
example : EqualPilot.combined_score_stmt := EqualPilot.combined_score
#print axioms EqualPilot.combined_score
example : EqualPilot.estimate_score_stmt := EqualPilot.estimate_score
#print axioms EqualPilot.estimate_score
example : EqualPilot.pointwise_bound_stmt := EqualPilot.pointwise_bound
#print axioms EqualPilot.pointwise_bound
example : EqualPilot.cost_pos_stmt := EqualPilot.cost_pos
#print axioms EqualPilot.cost_pos
example : EqualPilot.piece_bound_stmt := EqualPilot.piece_bound
#print axioms EqualPilot.piece_bound
example : EqualPilot.finite_pilot_stmt := EqualPilot.finite_pilot
#print axioms EqualPilot.finite_pilot
example : EqualPilot.bin_one_stmt := EqualPilot.bin_one
#print axioms EqualPilot.bin_one
example : EqualPilot.bin_peak_stmt := EqualPilot.bin_peak
#print axioms EqualPilot.bin_peak
example : EqualPilot.tilt_id_stmt := EqualPilot.tilt_id
#print axioms EqualPilot.tilt_id
example : EqualPilot.tilt_bin_stmt := EqualPilot.tilt_bin
#print axioms EqualPilot.tilt_bin
example : EqualPilot.diagonal_stmt := EqualPilot.diagonal
#print axioms EqualPilot.diagonal
example : EqualPilot.bin_keep_stmt := EqualPilot.bin_keep
#print axioms EqualPilot.bin_keep
example : EqualPilot.bin_rise_stmt := EqualPilot.bin_rise
#print axioms EqualPilot.bin_rise
example : EqualPilot.strict_reversal_stmt := EqualPilot.strict_reversal
#print axioms EqualPilot.strict_reversal
example : EqualPilot.split_exists_stmt := EqualPilot.split_exists
#print axioms EqualPilot.split_exists
example : EqualPilot.split_fixed_stmt := EqualPilot.split_fixed
#print axioms EqualPilot.split_fixed
example : EqualPilot.split_upper_stmt := EqualPilot.split_upper
#print axioms EqualPilot.split_upper
example : EqualPilot.restrict_pair_stmt := EqualPilot.restrict_pair
#print axioms EqualPilot.restrict_pair
example : EqualPilot.pair_mass_stmt := EqualPilot.pair_mass
#print axioms EqualPilot.pair_mass
example : EqualPilot.uniform_lower_stmt := EqualPilot.uniform_lower
#print axioms EqualPilot.uniform_lower
example : EqualPilot.tilt_compare_stmt := EqualPilot.tilt_compare
#print axioms EqualPilot.tilt_compare
example : EqualPilot.mgf_pair_stmt := EqualPilot.mgf_pair
#print axioms EqualPilot.mgf_pair
example : EqualPilot.tilt_general_stmt := EqualPilot.tilt_general
#print axioms EqualPilot.tilt_general
example : EqualPilot.uniform_upper_stmt := EqualPilot.uniform_upper
#print axioms EqualPilot.uniform_upper
example : EqualPilot.fraction_floor_stmt := EqualPilot.fraction_floor
#print axioms EqualPilot.fraction_floor
example : EqualPilot.floor_exponent_stmt := EqualPilot.floor_exponent
#print axioms EqualPilot.floor_exponent
example : EqualPilot.subsequence_obstruction_stmt := EqualPilot.subsequence_obstruction
#print axioms EqualPilot.subsequence_obstruction
example : EqualPilot.legal_schedule_stmt := EqualPilot.legal_schedule
#print axioms EqualPilot.legal_schedule
example : EqualPilot.adaptive_mass_stmt := EqualPilot.adaptive_mass
#print axioms EqualPilot.adaptive_mass
example : EqualPilot.fixed_range_stmt := EqualPilot.fixed_range
#print axioms EqualPilot.fixed_range
example : EqualPilot.adaptive_range_stmt := EqualPilot.adaptive_range
#print axioms EqualPilot.adaptive_range
example : EqualPilot.uniform_exact_stmt := EqualPilot.uniform_exact
#print axioms EqualPilot.uniform_exact
example : EqualPilot.factor_strict_stmt := EqualPilot.factor_strict
#print axioms EqualPilot.factor_strict
example : EqualPilot.cost_identity_stmt := EqualPilot.cost_identity
#print axioms EqualPilot.cost_identity
example : EqualPilot.adaptive_bound_stmt := EqualPilot.adaptive_bound
#print axioms EqualPilot.adaptive_bound
example : EqualPilot.adaptive_exponent_stmt := EqualPilot.adaptive_exponent
#print axioms EqualPilot.adaptive_exponent
example : EqualPilot.strict_gain_stmt := EqualPilot.strict_gain
#print axioms EqualPilot.strict_gain
example : EqualPilot.prob_nonneg_stmt := EqualPilot.prob_nonneg
#print axioms EqualPilot.prob_nonneg
example : EqualPilot.tape_normalized_stmt := EqualPilot.tape_normalized
#print axioms EqualPilot.tape_normalized
example : EqualPilot.out_nonnegative_stmt := EqualPilot.out_nonnegative
#print axioms EqualPilot.out_nonnegative
example : EqualPilot.out_normalized_stmt := EqualPilot.out_normalized
#print axioms EqualPilot.out_normalized
example : EqualPilot.out_feasible_stmt := EqualPilot.out_feasible
#print axioms EqualPilot.out_feasible
example : EqualPilot.error_nonnegative_stmt := EqualPilot.error_nonnegative
#print axioms EqualPilot.error_nonnegative
example : EqualPilot.failure_nonnegative_stmt := EqualPilot.failure_nonnegative
#print axioms EqualPilot.failure_nonnegative
example : EqualPilot.exchange_twice_stmt := EqualPilot.exchange_twice
#print axioms EqualPilot.exchange_twice
example : EqualPilot.same_seen_stmt := EqualPilot.same_seen
#print axioms EqualPilot.same_seen
example : EqualPilot.bump_open_stmt := EqualPilot.bump_open
#print axioms EqualPilot.bump_open
example : EqualPilot.cap_open_stmt := EqualPilot.cap_open
#print axioms EqualPilot.cap_open
example : EqualPilot.ratio_cost_stmt := EqualPilot.ratio_cost
#print axioms EqualPilot.ratio_cost
example : EqualPilot.prefix_size_stmt := EqualPilot.prefix_size
#print axioms EqualPilot.prefix_size
example : EqualPilot.cap_ratio_stmt := EqualPilot.cap_ratio
#print axioms EqualPilot.cap_ratio
example : EqualPilot.cap_mass_stmt := EqualPilot.cap_mass
#print axioms EqualPilot.cap_mass
example : EqualPilot.cap_agrees_stmt := EqualPilot.cap_agrees
#print axioms EqualPilot.cap_agrees
example : EqualPilot.threshold_stmt := EqualPilot.threshold
#print axioms EqualPilot.threshold
example : EqualPilot.hit_exists_stmt := EqualPilot.hit_exists
#print axioms EqualPilot.hit_exists
example : EqualPilot.other_small_stmt := EqualPilot.other_small
#print axioms EqualPilot.other_small
example : EqualPilot.reach_switch_stmt := EqualPilot.reach_switch
#print axioms EqualPilot.reach_switch
example : EqualPilot.reach_transfer_stmt := EqualPilot.reach_transfer
#print axioms EqualPilot.reach_transfer
example : EqualPilot.some_reach_stmt := EqualPilot.some_reach
#print axioms EqualPilot.some_reach
example : EqualPilot.alt_open_stmt := EqualPilot.alt_open
#print axioms EqualPilot.alt_open
example : EqualPilot.cover_reach_stmt := EqualPilot.cover_reach
#print axioms EqualPilot.cover_reach
example : EqualPilot.reach_bound_stmt := EqualPilot.reach_bound
#print axioms EqualPilot.reach_bound
example : EqualPilot.switch_sum_stmt := EqualPilot.switch_sum
#print axioms EqualPilot.switch_sum
example : EqualPilot.switch_price_stmt := EqualPilot.switch_price
#print axioms EqualPilot.switch_price
example : EqualPilot.bill_multiple_stmt := EqualPilot.bill_multiple
#print axioms EqualPilot.bill_multiple
example : EqualPilot.price_fails_stmt := EqualPilot.price_fails
#print axioms EqualPilot.price_fails
example : EqualPilot.fixed_obstruction_stmt := EqualPilot.fixed_obstruction
#print axioms EqualPilot.fixed_obstruction
example : EqualPilot.log_tangent_stmt := EqualPilot.log_tangent
#print axioms EqualPilot.log_tangent
example : EqualPilot.kl_nonnegative_stmt := EqualPilot.kl_nonnegative
#print axioms EqualPilot.kl_nonnegative
example : EqualPilot.change_kl_stmt := EqualPilot.change_kl
#print axioms EqualPilot.change_kl
example : EqualPilot.variational_kl_stmt := EqualPilot.variational_kl
#print axioms EqualPilot.variational_kl
example : EqualPilot.meeting_cost_stmt := EqualPilot.meeting_cost
#print axioms EqualPilot.meeting_cost
example : EqualPilot.static_ceiling_stmt := EqualPilot.static_ceiling
#print axioms EqualPilot.static_ceiling
example : EqualPilot.cost_le_endpoint_stmt := EqualPilot.cost_le_endpoint
#print axioms EqualPilot.cost_le_endpoint
example : EqualPilot.arch_floor_stmt := EqualPilot.arch_floor
#print axioms EqualPilot.arch_floor
example : EqualPilot.small_point_stmt := EqualPilot.small_point
#print axioms EqualPilot.small_point
example : EqualPilot.first_tilt_stmt := EqualPilot.first_tilt
#print axioms EqualPilot.first_tilt
example : EqualPilot.boundary_point_stmt := EqualPilot.boundary_point
#print axioms EqualPilot.boundary_point
example : EqualPilot.endpoint_pos_stmt := EqualPilot.endpoint_pos
#print axioms EqualPilot.endpoint_pos
example : EqualPilot.nested_static_stmt := EqualPilot.nested_static
#print axioms EqualPilot.nested_static
example : EqualPilot.price_lower_stmt := EqualPilot.price_lower
#print axioms EqualPilot.price_lower
example : EqualPilot.read_causal_stmt := EqualPilot.read_causal
#print axioms EqualPilot.read_causal
example : EqualPilot.failure_equal_stmt := EqualPilot.failure_equal
#print axioms EqualPilot.failure_equal
example : EqualPilot.tape_factor_stmt := EqualPilot.tape_factor
#print axioms EqualPilot.tape_factor
example : EqualPilot.product_prefix_stmt := EqualPilot.product_prefix
#print axioms EqualPilot.product_prefix
example : EqualPilot.tape_mgf_stmt := EqualPilot.tape_mgf
#print axioms EqualPilot.tape_mgf
example : EqualPilot.test_tape_stmt := EqualPilot.test_tape
#print axioms EqualPilot.test_tape
example : EqualPilot.tape_upper_stmt := EqualPilot.tape_upper
#print axioms EqualPilot.tape_upper
example : EqualPilot.rivals_general_stmt := EqualPilot.rivals_general
#print axioms EqualPilot.rivals_general
example : EqualPilot.rate_mono_stmt := EqualPilot.rate_mono
#print axioms EqualPilot.rate_mono
example : EqualPilot.consistent_of_rate_stmt := EqualPilot.consistent_of_rate
#print axioms EqualPilot.consistent_of_rate
example : EqualPilot.equal_rate_stmt := EqualPilot.equal_rate
#print axioms EqualPilot.equal_rate
example : EqualPilot.equal_competes_stmt := EqualPilot.equal_competes
#print axioms EqualPilot.equal_competes
example : EqualPilot.sharp_oracle_price_stmt := EqualPilot.sharp_oracle_price
#print axioms EqualPilot.sharp_oracle_price
example : EqualPilot.no_fixed_gain_stmt := EqualPilot.no_fixed_gain
#print axioms EqualPilot.no_fixed_gain
example : EqualPilot.reserve_open_stmt := EqualPilot.reserve_open
#print axioms EqualPilot.reserve_open
example : EqualPilot.refined_polynomial_stmt := EqualPilot.refined_polynomial
#print axioms EqualPilot.refined_polynomial
example : EqualPilot.refined_coupon_stmt := EqualPilot.refined_coupon
#print axioms EqualPilot.refined_coupon
example : EqualPilot.quantitative_third_stmt := EqualPilot.quantitative_third
#print axioms EqualPilot.quantitative_third
example : EqualPilot.endpoint_factor_stmt := EqualPilot.endpoint_factor
#print axioms EqualPilot.endpoint_factor
example : EqualPilot.odds_from_tilt_stmt := EqualPilot.odds_from_tilt
#print axioms EqualPilot.odds_from_tilt
example : EqualPilot.balanced_odds_stmt := EqualPilot.balanced_odds
#print axioms EqualPilot.balanced_odds
example : EqualPilot.first_margin_stmt := EqualPilot.first_margin
#print axioms EqualPilot.first_margin
example : EqualPilot.arm_margin_stmt := EqualPilot.arm_margin
#print axioms EqualPilot.arm_margin
example : EqualPilot.second_margin_stmt := EqualPilot.second_margin
#print axioms EqualPilot.second_margin
example : EqualPilot.compact_margin_stmt := EqualPilot.compact_margin
#print axioms EqualPilot.compact_margin
example : EqualPilot.compact_relative_stmt := EqualPilot.compact_relative
#print axioms EqualPilot.compact_relative
example : EqualPilot.compact_gain_stmt := EqualPilot.compact_gain
#print axioms EqualPilot.compact_gain

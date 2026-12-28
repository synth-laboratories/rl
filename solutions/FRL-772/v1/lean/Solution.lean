import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Equivalence
open Set
noncomputable section

/- A one-step source whose optimal reproductions all conceal the signal.
   epsOdds is the odds of the less likely symbol in the optimal channel. -/

def epsOdds : ℝ := 1/16777216
def offset : ℝ := 1/64
def tipped (p : ℝ) := (p-epsOdds*(1+(1-p)*offset))/(p+epsOdds)
def sideSq (b : ℝ) := (1+offset+b)^2-4*b
def temp (b : ℝ) := (6 * Real.log 2)/b

theorem centerBounds (p : ℝ) (hlo : 1/2 ≤ p) (hhi : p ≤ 3/5) :
    99999/100000 < tipped p ∧ tipped p < 1 := by
  unfold tipped epsOdds offset
  have D : 0 < p+1/16777216 := by linarith
  exact ⟨(lt_div_iff₀ D).mpr (by linarith), (div_lt_iff₀ D).mpr (by linarith)⟩

theorem centered (p : ℝ) (hp : 1/2 ≤ p) :
    p*(1-tipped p) = epsOdds*(1+tipped p+(1-p)*offset) := by
  have d : 0 < p+epsOdds := by unfold epsOdds; linarith
  unfold tipped
  field_simp
  ring

theorem maskedRange (b : ℝ) (h : 99999/100000 < b) (h' : b < 1) :
    1/16 < sideSq b ∧ sideSq b < (13/50)^2 := by
  unfold sideSq offset
  constructor
  · nlinarith [sq_nonneg (1-b)]
  · nlinarith

theorem tempRange (b : ℝ) (h : 99999/100000 < b) (h' : b < 1) :
    4 < temp b ∧ temp b < 5 := by
  have pos : 0 < b := by linarith
  unfold temp
  exact ⟨(lt_div_iff₀ pos).mpr (by linarith [Real.log_two_gt_d9]),
    (div_lt_iff₀ pos).mpr (by linarith [Real.log_two_lt_d9])⟩

theorem oddsIdentity (b : ℝ) (h : 0 < b) :
    Real.exp (-(4*b)*temp b) = epsOdds := by
  have eq : -(4*b)*temp b = -Real.log ((2:ℝ)^24) := by
    rw [Real.log_pow,temp]
    push_cast
    field_simp
    ring
  rw [eq,Real.exp_neg,Real.exp_log (by norm_num : 0 < (2:ℝ)^24)]
  norm_num [epsOdds]

theorem oneStepScale (p b : ℝ) (hp : 1/2 ≤ p) (hp' : p ≤ 3/5) (hb : 0 < b)
    (hc : 1/16 ≤ sideSq b) :
    1/40 ≤ p*(1-b)^2+(1-p)*sideSq b+4*b*(epsOdds/(1+epsOdds)) := by
  have u : 0 < epsOdds := by unfold epsOdds; norm_num
  have hr : 0 ≤ 4*b*(epsOdds/(1+epsOdds)) := by positivity
  have ht : 0 ≤ p*(1-b)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

theorem fixedDistortion (D : ℝ) (h : 1/40 ≤ D) :
    let s := 1/(64*Real.sqrt D)
    0 < s ∧ s ≤ 1/8 ∧ s^2 * D = 1/4096 := by
  dsimp only
  have hd : 0 < D := by linarith
  have ht : 0 < Real.sqrt D := Real.sqrt_pos.mpr hd
  have he := Real.sq_sqrt hd.le
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 64*Real.sqrt D)).mpr ?_,?_⟩
  · nlinarith
  · field_simp
    linarith

theorem pairedGaussian (c x L : ℝ) (hl : 0 < L) (hc : 2*L*c^2 < 1) :
    Real.exp (-L*(x-c)^2) + Real.exp (-L*(x+c)^2) ≤ 2*Real.exp (-L*c^2) ∧
    (x ≠ 0 → Real.exp (-L*(x-c)^2) + Real.exp (-L*(x+c)^2) < 2*Real.exp (-L*c^2)) := by
  have a : Real.exp (-L*(x-c)^2) + Real.exp (-L*(x+c)^2) ≤
      2*Real.exp (-L*(x^2+c^2)+(2*L*c*x)^2/2) := by
    have du := Real.cosh_le_exp_half_sq (2*L*c*x)
    rw [Real.cosh_eq] at du
    rw [show -L*(x-c)^2 = -L*(x^2+c^2) + 2*L*c*x by ring,
      show -L*(x+c)^2 = -L*(x^2+c^2) + -(2*L*c*x) by ring,
      Real.exp_add,Real.exp_add,Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left du (Real.exp_pos (-L*(x^2+c^2))).le]
  have b (h : x ≠ 0) : Real.exp (-L*(x-c)^2) + Real.exp (-L*(x+c)^2) <
      2*Real.exp (-L*c^2) := by
    refine a.trans_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num))
    have d := mul_pos (mul_pos hl (sq_pos_of_ne_zero h)) (sub_pos.mpr hc)
    linarith
  refine ⟨?_,b⟩
  by_cases h : x = 0
  · subst x
    simp [two_mul]
  · exact (b h).le

theorem expUpper (x M : ℝ) (hm : 1 ≤ M) (hx : Real.exp x ≤ M) :
    Real.exp x ≤ 1+x+M*x^2 := by
  have a : Real.exp x - 1 ≤ x*Real.exp x := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    linarith
  rcases le_total x 0 with h|h
  · have l := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) h
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg x)]
  · have l := mul_le_mul_of_nonneg_left a h
    linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

theorem nearEstimate (x t : ℝ) (hx : |x| ≤ 11/10*|t|) (ht : |t| ≤ 1/5) :
    Real.exp x ≤ 1+x+3*t^2 := by
  have hh : x ≤ 1/2 := by linarith [le_abs_self x]
  have m : Real.exp x ≤ 2 :=
    (Real.exp_le_exp.mpr hh).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).trans (by norm_num))
  have a := (sq_le_sq₀ (abs_nonneg _) (show (0:ℝ) ≤ 11/10*|t| by positivity)).mpr hx
  rw [sq_abs,mul_pow,sq_abs] at a
  linarith [expUpper x 2 (by norm_num) m, sq_nonneg t]

theorem farEstimate (x t : ℝ) (hx : |x| ≤ 23*|t|) (ht : |t| ≤ 1/5) :
    Real.exp x ≤ 1+x+130000*t^2 := by
  have hh : x ≤ (↑(5:ℕ):ℝ) := by push_cast; linarith [le_abs_self x]
  have m : Real.exp x ≤ 243 := by
    refine (Real.exp_le_exp.mpr hh).trans ?_
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9] :
      Real.exp 1 ≤ 3) 5).trans (by norm_num)
  have a := (sq_le_sq₀ (abs_nonneg _) (show (0:ℝ) ≤ 23*|t| by positivity)).mpr hx
  rw [sq_abs,mul_pow,sq_abs] at a
  linarith [expUpper x 243 (by norm_num) m, sq_nonneg t]

def bellShape (p b L z : ℝ) :=
  p*Real.exp (L*((1-b)^2-(z-1)^2)) +
    p*Real.exp (L*((1-b)^2-(z+1)^2)) +
    (1-p)*Real.exp (L*(sideSq b-(z+1+offset)^2))

theorem profileExpansion (p b L t : ℝ) (ho : Real.exp (-(4*b)*L) = epsOdds) :
    bellShape p b L (b+t) =
    p*Real.exp (L*t*(2*(1-b)-t)) +
    epsOdds*(p*Real.exp (L*t*(-2*(1+b)-t))
      +(1-p)*Real.exp (L*t*(-2*(1+b+offset)-t))) := by
  unfold bellShape sideSq
  rw [show L*((1-b)^2-(b+t-1)^2) = L*t*(2*(1-b)-t) by ring,
    show L*((1-b)^2-(b+t+1)^2) = -(4*b)*L+L*t*(-2*(1+b)-t) by ring,
    show L*((1+offset+b)^2-4*b-(b+t+1+offset)^2) =
      -(4*b)*L+L*t*(-2*(1+b+offset)-t) by ring,Real.exp_add,Real.exp_add,ho]
  ring

theorem peakValue (p b L : ℝ) (ho : Real.exp (-(4*b)*L) = epsOdds) :
    bellShape p b L b = p+epsOdds := by
  have h := profileExpansion p b L 0 ho
  simp only [add_zero,mul_zero,zero_mul,Real.exp_zero] at h
  rw [h]
  ring

theorem exponentWindow (L t a m : ℝ) (hl : 0 ≤ L) (hl' : L ≤ 5)
    (ha : |a| ≤ m) : |L*t*a| ≤ (5*m)*|t| := by
  have hx := mul_le_mul hl' ha (abs_nonneg _) (by norm_num)
  rw [abs_mul,abs_mul,abs_of_nonneg hl]
  linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg t)]

theorem strictWindow (p b L t : ℝ)
    (hp : 1/2 ≤ p) (hp' : p ≤ 3/5)
    (hb : 99999/100000 < b) (hb' : b < 1)
    (hl : 4 < L) (hl' : L < 5)
    (ho : Real.exp (-(4*b)*L) = epsOdds)
    (hcen : p*(1-b) = epsOdds*(1+b+(1-p)*offset))
    (ht : |t| ≤ 1/5) (hn : t ≠ 0) :
    bellShape p b L (b+t) < p + epsOdds := by
  have pos : 0 < epsOdds := by norm_num [epsOdds]
  have p0 : 0 ≤ p := by linarith
  have p1 : 0 ≤ 1-p := by linarith
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  have box := exponentWindow L t (hl := by linarith) (hl' := hl'.le)
  have a := nearEstimate (L*t*(2*(1-b)-t)) t
    ((box (2*(1-b)-t) (11/50) (by rw [abs_le]; constructor <;> linarith)).trans
      (by norm_num)) ht
  have f (x : ℝ) (h : |x| ≤ 23/5) := farEstimate (L*t*x) t
    ((box x (23/5) h).trans (by norm_num)) ht
  have v := f (-2*(1+b)-t) (by rw [abs_le]; constructor <;> linarith)
  have w := f (-2*(1+b+offset)-t) (by unfold offset; rw [abs_le]; constructor <;> linarith)
  rw [profileExpansion p b L t ho]
  have m := add_le_add (mul_le_mul_of_nonneg_left a p0)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left v p0)
      (mul_le_mul_of_nonneg_left w p1)) pos.le)
  have coef : 0 < p*(L-3)+epsOdds*(L-130000) := by
    unfold epsOdds
    nlinarith
  have cancel := congrArg (fun r => 2*L*t*r) hcen
  dsimp only at cancel
  linarith [mul_pos coef (sq_pos_of_ne_zero hn)]

theorem remoteExp (x : ℝ) (h : x ≤ -3) : Real.exp x ≤ 1/19 := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  have a : (19:ℝ) ≤ Real.exp 3 := by
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (show (27:ℝ)/10 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 3
    rw [Real.exp_one_pow] at q
    push_cast at q
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) a

theorem outsideWindow (p b L z : ℝ)
    (hp : 1/2 ≤ p) (hp' : p ≤ 3/5)
    (hb : 99999/100000 < b) (hb' : b < 1)
    (hl : 4 < L) (hz : 0 ≤ z) (hz' : z ≤ 4/5) :
    bellShape p b L z < p + epsOdds := by
  have bd : (1-b)^2 ≤ 1/1000 := by nlinarith
  have side := (maskedRange b hb hb').2
  have a : Real.exp (L*((1-b)^2-(z-1)^2)) ≤ 20/23 := by
    have c : L*((1-b)^2-(z-1)^2) ≤ -(3/20) := by
      have d : (z-1)^2-(1-b)^2 ≥ 39/1000 := by nlinarith
      nlinarith
    refine (Real.exp_le_exp.mpr c).trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3/20+1)
      (Real.add_one_le_exp (3/20))).trans (by norm_num)
  have v : Real.exp (L*((1-b)^2-(z+1)^2)) ≤ 1/19 := by
    have d : (z+1)^2-(1-b)^2 ≥ 999/1000 := by nlinarith
    exact remoteExp _ (by nlinarith)
  have w : Real.exp (L*(sideSq b-(z+1+offset)^2)) ≤ 1/19 := by
    have d : (z+1+offset)^2-sideSq b ≥ 9/10 := by unfold offset; nlinarith
    exact remoteExp _ (by nlinarith)
  have p0 : 0 ≤ p := by linarith
  unfold bellShape epsOdds
  linarith [mul_le_mul_of_nonneg_left a p0, mul_le_mul_of_nonneg_left v p0,
    mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ 1-p)]

theorem beyondPeak (p b L z : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 ≤ L)
    (hz : 1 ≤ z) : bellShape p b L z ≤ bellShape p b L 1 := by
  have inc (x y v : ℝ) (h : v^2 ≤ y^2) :
      Real.exp (L*(x-y^2)) ≤ Real.exp (L*(x-v^2)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hl)
  unfold bellShape
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (inc _ _ _ ?_) hp)
      (mul_le_mul_of_nonneg_left (inc _ _ _ ?_) hp))
      (mul_le_mul_of_nonneg_left (inc _ _ _ ?_) (sub_nonneg.mpr hp'))
  · nlinarith [sq_nonneg (z-1)]
  · nlinarith
  · unfold offset
    nlinarith

theorem uniquePeak (p z : ℝ) (hp : 1/2 ≤ p) (hp' : p ≤ 3/5)
    (hz : 0 ≤ z) (hne : z ≠ tipped p) :
    bellShape p (tipped p) (temp (tipped p)) z < p+epsOdds := by
  obtain ⟨l,u⟩ := centerBounds p hp hp'
  obtain ⟨a,b⟩ := tempRange _ l u
  have h := strictWindow p (tipped p) (temp (tipped p))
  have high (y : ℝ) (hy : 4/5 ≤ y) (hy' : y ≤ 1) (hny : y ≠ tipped p) :
      bellShape p (tipped p) (temp (tipped p)) y < p+epsOdds := by
    have clos : |y-tipped p| ≤ 1/5 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hh := h (y-tipped p) hp hp' l u a b (oddsIdentity _ (by linarith))
      (centered p hp) clos (sub_ne_zero.mpr hny)
    rwa [add_sub_cancel] at hh
  rcases le_total z (4/5) with lo|lo
  · exact outsideWindow p _ _ z hp hp' l u a hz lo
  rcases le_total z 1 with hi|hi
  · exact high z lo hi hne
  · exact (beyondPeak _ _ _ _ (by linarith : 0 ≤ p) (by linarith)
      (by linarith : 0 ≤ temp (tipped p)) hi).trans_lt
      (high 1 (by norm_num) le_rfl u.ne')

theorem exposedChoice (x y b : ℝ) (hb : 99999/100000 < b) (hx : |x| ≤ 1-b)
    (hy : |y-1/16| ≤ 1-b) : 3/50 < y-x := by
  linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]

def slackKL (a b : ℝ) := a * Real.log (a/b) - a + b

theorem positiveSlack (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (ne : a ≠ b) :
    0 < slackKL a b := by
  rcases eq_or_lt_of_le ha with he|he
  · subst a
    simpa [slackKL] using hb
  have n : b/a ≠ 1 := by
    intro z
    exact ne (((div_eq_iff he.ne').mp z).trans (one_mul a)).symm
  have t := Real.log_lt_sub_one_of_pos (div_pos hb he) n
  rw [Real.log_div hb.ne' he.ne'] at t
  have h := mul_lt_mul_of_pos_right t he
  rw [sub_mul (b/a),div_mul_cancel₀ _ he.ne'] at h
  unfold slackKL
  rw [Real.log_div he.ne' hb.ne']
  linarith

theorem divergenceRigidity {I : Type} [Fintype I] (w q : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 < q i)
    (hn : ∑ i, w i = 1) (hf : ∑ i, q i ≤ 1)
    (h : ∑ i, w i * Real.log (w i / q i) ≤ 0) :
    w = q := by
  have nn (i : I) : 0 ≤ slackKL (w i) (q i) := by
    by_cases eq : w i = q i
    · simp [slackKL,eq,div_self (hq i).ne']
    exact (positiveSlack _ _ (hw i) (hq i) eq).le
  have s : ∑ i, slackKL (w i) (q i) ≤ 0 := by
    simp only [slackKL, Finset.sum_add_distrib,Finset.sum_sub_distrib,hn]
    linarith
  funext i
  by_contra ne
  have k := Finset.single_le_sum (f := fun i => slackKL (w i) (q i))
    (fun j _ => nn j) (Finset.mem_univ i)
  exact (positiveSlack _ _ (hw i) (hq i) ne).not_ge (k.trans s)

def flipProb := epsOdds/(1+epsOdds)
def scrambled (p : ℝ) := flipProb + (1-2*flipProb)*(1-p)
def forcedGain (p : ℝ) := (Real.log 2 - Real.binEntropy (scrambled p))/2
def rawBudget (p : ℝ) := p*(1-tipped p)^2 + (1-p)*sideSq (tipped p) + 4*tipped p*flipProb
def rewardScale (p : ℝ) := 1/(64*Real.sqrt (rawBudget p))

theorem flipSmall : 0 < flipProb ∧ flipProb < 1/2 := by
  norm_num [flipProb, epsOdds]

theorem dualPrice (e : ℝ) (h : 0 < e) (h' : e < 1) :
    Real.log (2*(1-e)) + e*Real.log (e/(1-e)) = Real.log 2 - Real.binEntropy e := by
  have g : 0 < 1-e := sub_pos.mpr h'
  rw [Real.log_mul (by norm_num) g.ne', Real.log_div h.ne' g.ne', Real.binEntropy,
    Real.log_inv,Real.log_inv]
  ring

theorem posteriorSum (s : ℝ) (h : s*(1-flipProb)+(1-s)*flipProb = 1/2) :
    s = 1/2 := by
  have v : 0 < 1-2*flipProb := by linarith [flipSmall.2]
  exact mul_right_cancel₀ v.ne' (show s*(1-2*flipProb) = (1/2)*(1-2*flipProb) by linarith)

theorem observedSign (p : ℝ) :
    (1-flipProb)*(1-p) + flipProb*p = scrambled p := by
  unfold scrambled
  ring

theorem priceUpper (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Real.log 2 - Real.binEntropy q ≤ 4*(q-1/2)^2 := by
  have hq1 : 0 < 1-q := sub_pos.mpr hq'
  have a := Real.log_le_sub_one_of_pos (by positivity : 0 < 2*q)
  have b := Real.log_le_sub_one_of_pos (by positivity : 0 < 2*(1-q))
  rw [Real.log_mul (by norm_num) hq.ne'] at a
  rw [Real.log_mul (by norm_num) hq1.ne'] at b
  rw [Real.binEntropy,Real.log_inv,Real.log_inv]
  linarith [mul_le_mul_of_nonneg_left a hq.le,mul_le_mul_of_nonneg_left b hq1.le]

theorem positiveGain (p : ℝ) (h : 1/2 < p) (h' : p ≤ 3/5) :
    0 < forcedGain p ∧ forcedGain p ≤ 2*(p-1/2)^2 := by
  obtain ⟨l,u⟩ := flipSmall
  have tight : 1-p ≤ scrambled p ∧ scrambled p < 1/2 := by
    unfold scrambled
    constructor <;> nlinarith
  have hh := Real.binEntropy_lt_log_two.mpr (show scrambled p ≠ 2⁻¹ by linarith)
  have bound := priceUpper (scrambled p) (by linarith) (by linarith)
  unfold forcedGain
  exact ⟨by linarith, by nlinarith [tight.1,tight.2]⟩

theorem limitGain : forcedGain (1/2) = 0 := by
  have h : scrambled (1/2) = 2⁻¹ := by unfold scrambled; ring
  rw [forcedGain,h,Real.binEntropy_two_inv,sub_self,zero_div]

theorem scaleWindow (p : ℝ) (h : 1/2 ≤ p) (h' : p ≤ 3/5) :
    5/64 < rewardScale p ∧ rewardScale p ≤ 1/8 ∧ (rewardScale p)^2*rawBudget p = 1/4096 := by
  obtain ⟨l,u⟩ := centerBounds p h h'
  obtain ⟨a,b⟩ := maskedRange _ l u
  have lo : 1/40 ≤ rawBudget p := oneStepScale p _ h h' (by linarith) a.le
  have bd : (1-tipped p)^2 < 1/100000 := by nlinarith
  have hp : 0 ≤ p := by linarith
  have he : 0 ≤ 1-p := by linarith
  have up : rawBudget p < 1/25 := by
    unfold rawBudget flipProb epsOdds
    linarith [mul_le_mul_of_nonneg_left bd.le hp, mul_le_mul_of_nonneg_left b.le he]
  have sp : 0 < Real.sqrt (rawBudget p) := Real.sqrt_pos.mpr (by linarith)
  have eq := Real.sq_sqrt (show 0 ≤ rawBudget p by linarith)
  refine ⟨?_, (fixedDistortion _ lo).2⟩
  unfold rewardScale
  rw [lt_div_iff₀ (by positivity : 0 < 64*Real.sqrt (rawBudget p))]
  nlinarith

theorem everyCompressor (G : ℝ) (hG : 0 ≤ G) :
    ∃ p : ℝ, 1/2 < p ∧ p ≤ 3/5 ∧
    (rewardScale p)^2*rawBudget p = 1/4096 ∧ 0 < forcedGain p ∧
    ∀ loss : ℝ, 3*rewardScale p/100 ≤ loss → G < loss^2 / forcedGain p := by
  let t := (1:ℝ)/(1000000*(G+1))
  have ht : 0 < t := by unfold t; positivity
  have id : 1000000*(G+1)*t = 1 := by
    unfold t
    field_simp
  have small : t ≤ 1/1000000 := by nlinarith
  let p := 1/2+t
  have hi : p ≤ 3/5 := by unfold p; linarith
  have lo : 1/2 < p := by unfold p; linarith
  obtain ⟨low,_,scale⟩ := scaleWindow p lo.le hi
  obtain ⟨pos,ub⟩ := positiveGain p lo hi
  refine ⟨p, lo, hi, scale, pos, ?_⟩
  intro loss h
  apply (lt_div_iff₀ pos).mpr
  have w : G*t < 1/1000000 := by linarith
  have u : forcedGain p ≤ 2*t^2 := by simpa [p] using ub
  have s : G*forcedGain p ≤ 1/100000000 := by
    nlinarith [mul_le_mul_of_nonneg_left u hG, mul_lt_mul_of_pos_right w ht]
  have a : 1/500 < loss := by linarith
  nlinarith

/- A binary source under squared error. Entropy is bounded above by
   the affine support in posterior variance, including at the endpoints. -/

def odds (x : ℝ) := Real.log (1-x) - Real.log x
def num (x : ℝ) := 1-2*x-2*x*(1-x)*odds x
def slope (x : ℝ) := odds x / (1-2*x)
def tangent (e x : ℝ) := Real.binEntropy x - slope e * (x*(1-x))

theorem oddsDerivative (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt odds (-1 / (1-x) - x⁻¹) x := by
  have ha : (1:ℝ) - x ≠ 0 := by linarith
  have h := (((hasDerivAt_id' x).const_sub (1:ℝ)).log ha).sub
    (Real.hasDerivAt_log hx.ne')
  exact h

theorem numDerivative (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt num (-2*(1-2*x)*odds x) x := by
  have a := (hasDerivAt_id' x).const_mul (2:ℝ)
  have b := (hasDerivAt_id' x).const_sub (1:ℝ)
  have c := oddsDerivative x hx hx'
  have hx1 : (1:ℝ)-x ≠ 0 := by linarith
  convert (a.const_sub (1:ℝ)).sub ((a.fun_mul b).fun_mul c) using 1
  field_simp
  ring

theorem oddsNonneg (x : ℝ) (hx : 0 < x) (hh : x ≤ 1/2) :
    0 ≤ odds x := by
  exact sub_nonneg.mpr (Real.log_le_log hx (by linarith))

theorem numNonneg (x : ℝ) (hx : 0 < x) (hh : x ≤ 1/2) :
    0 ≤ num x := by
  have cont : ContinuousOn num (Icc x (1/2)) := by
    intro y hy
    exact (numDerivative y (lt_of_lt_of_le hx hy.1)
      (by linarith [hy.2])).continuousAt.continuousWithinAt
  have der : ∀ y ∈ interior (Icc x (1/2)),
      HasDerivWithinAt num (-2*(1-2*y)*odds y) (interior (Icc x (1/2))) y := by
    intro y hy
    rw [interior_Icc] at hy
    exact (numDerivative y (lt_trans hx hy.1) (by linarith [hy.2])).hasDerivWithinAt
  have anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x (1/2))
    cont (f' := fun y => -2*(1-2*y)*odds y) der (by
      intro y hy
      rw [interior_Icc] at hy
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hy.2])
        (oddsNonneg y (lt_trans hx hy.1) hy.2.le))
  have val : num (1/2) = 0 := by norm_num [num, odds]
  rw [← val]
  exact anti (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh

theorem slopeDerivative (x : ℝ) (hx : 0 < x) (hh : x < 1/2) :
    HasDerivAt slope (-num x / (x*(1-x)*(1-2*x)^2)) x := by
  have h : 1-2*x ≠ 0 := by linarith
  have h' : 1-x ≠ 0 := by linarith
  have b := ((hasDerivAt_id' x).const_mul (2:ℝ)).const_sub (1:ℝ)
  have a := oddsDerivative x hx (by linarith)
  convert a.div b h using 1
  unfold num
  field_simp
  ring

theorem slopeAntitone : AntitoneOn slope (Ioo 0 (1/2)) := by
  have d : ∀ y ∈ Ioo (0:ℝ) (1/2), HasDerivAt slope
      (-num y / (y*(1-y)*(1-2*y)^2)) y :=
    fun y hy => slopeDerivative y hy.1 hy.2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
    (fun y hy => (d y hy).continuousAt.continuousWithinAt)
    (f' := fun y => -num y / (y*(1-y)*(1-2*y)^2)) ?_ ?_
  · intro y hy
    exact (d y (interior_subset hy)).hasDerivWithinAt
  · intro y hy
    have m : y ∈ Ioo (0:ℝ) (1/2) := interior_subset hy
    have yy : 0 < 1-y := by linarith [m.2]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (numNonneg y m.1 m.2.le))
      (mul_nonneg (mul_nonneg m.1.le yy.le) (sq_nonneg _))

theorem tangentDerivative (e x : ℝ) (hx : 0 < x) (hh : x < 1/2) :
    HasDerivAt (tangent e) ((slope x - slope e)*(1-2*x)) x := by
  have a := (Real.differentiableAt_binEntropy hx.ne' (by linarith : x ≠ 1)).hasDerivAt
  have b := (hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub (1:ℝ))
  have h : 1-2*x ≠ 0 := by linarith
  convert a.sub (b.const_mul (slope e)) using 1
  rw [Real.deriv_binEntropy]
  rw [sub_mul, show slope x * (1-2*x) = odds x from div_mul_cancel₀ _ h]
  unfold odds
  ring

theorem lowerHalfTangent (e x : ℝ) (he : 0 < e) (he' : e < 1/2)
    (hx : 0 ≤ x) (hh : x ≤ 1/2) : tangent e x ≤ tangent e e := by
  have cont : Continuous (tangent e) :=
    Real.binEntropy_continuous.sub (continuous_const.mul
      (continuous_id'.mul (continuous_const.sub continuous_id')))
  have me : e ∈ Ioo (0:ℝ) (1/2) := ⟨he,he'⟩
  rcases le_total x e with h|h
  · have mono : MonotoneOn (tangent e) (Icc 0 e) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cont.continuousOn
        (f' := fun y => (slope y - slope e)*(1-2*y))
      · intro y hy
        rw [interior_Icc] at hy
        exact (tangentDerivative e y hy.1 (lt_trans hy.2 he')).hasDerivWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact mul_nonneg (sub_nonneg.mpr
          (slopeAntitone ⟨hy.1,lt_trans hy.2 he'⟩ me hy.2.le)) (by linarith [hy.2])
    exact mono ⟨hx,h⟩ ⟨he.le,le_rfl⟩ h
  · have anti : AntitoneOn (tangent e) (Icc e (1/2)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cont.continuousOn
        (f' := fun y => (slope y - slope e)*(1-2*y))
      · intro y hy
        rw [interior_Icc] at hy
        exact (tangentDerivative e y (lt_trans he hy.1) hy.2).hasDerivWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (slopeAntitone me ⟨lt_trans he hy.1,hy.2⟩ hy.1.le)) (by linarith [hy.2])
    exact anti ⟨le_rfl,he'.le⟩ ⟨h,hh⟩ h

theorem entropySupport (e x : ℝ) (he : 0 < e) (he' : e < 1/2)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.binEntropy x ≤ Real.binEntropy e + slope e * (x*(1-x)-e*(1-e)) := by
  rcases le_total x (1/2) with h|h
  · have s := lowerHalfTangent e x he he' hx h
    unfold tangent at s
    linarith
  · have s := lowerHalfTangent e (1-x) he he' (by linarith) (by linarith)
    unfold tangent at s
    rw [Real.binEntropy_one_sub] at s
    linarith

def mse (x y : ℝ) := x*(1-y)^2 + (1-x)*y^2

theorem mseResidual (x y : ℝ) :
    mse x y = x*(1-x) + (x-y)^2 := by
  unfold mse
  ring

theorem conditionalEntropy (e x y : ℝ) (he : 0 < e) (he' : e < 1/2)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.binEntropy x ≤ Real.binEntropy e + slope e * (mse x y - e*(1-e)) := by
  have h : 0 ≤ slope e := div_nonneg (oddsNonneg e he he'.le) (by linarith)
  exact (entropySupport e x he he' hx hx').trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (show x*(1-x) ≤ mse x y by rw [mseResidual]; exact le_add_of_nonneg_right (sq_nonneg _))
      _) h) _)

theorem rateMinimum {I : Type} [Fintype I] (w x y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (e : ℝ) (he : 0 < e) (he' : e < 1/2)
    (hd : ∑ i, w i * mse (x i) (y i) ≤ e*(1-e)) :
    Real.log 2 - Real.binEntropy e ≤ Real.log 2 - ∑ i, w i * Real.binEntropy (x i) := by
  have h : 0 ≤ slope e := div_nonneg (oddsNonneg e he he'.le) (by linarith)
  have est : ∑ i, w i * Real.binEntropy (x i) ≤
      ∑ i, (w i * Real.binEntropy e + slope e * (w i*mse (x i) (y i) - w i*(e*(1-e)))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have m := conditionalEntropy e (x i) (y i) he he' (hx i) (hx' i)
    calc
      _ ≤ w i * (Real.binEntropy e + slope e*(mse (x i) (y i)-e*(1-e))) :=
        mul_le_mul_of_nonneg_left m (hw i)
      _ = _ := by ring
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hw', one_mul, one_mul] at est
  exact sub_le_sub_left (est.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hd)))) _

theorem reverseChannel (e : ℝ) :
    (mse e e + mse (1-e) (1-e))/2 = e*(1-e) ∧
    (Real.binEntropy e + Real.binEntropy (1-e))/2 = Real.binEntropy e := by
  rw [Real.binEntropy_one_sub]
  unfold mse
  constructor <;> ring

theorem fairRatePositive (e : ℝ) (he : e < 1/2) :
    0 < Real.log 2 - Real.binEntropy e := by
  apply sub_pos.mpr
  exact Real.binEntropy_lt_log_two.mpr (by linarith)

/- Two states. The first stage starts at false. Every transition has
   probability x of reaching true. In true the bit c is the better arm. -/

def pay (x e : ℝ) (c s a : Bool) : ℝ :=
  if s then (if a = c then (1-e)/2 else e/2) else (1+e*x/(1-x))/2

def cont (x e : ℝ) (c : Bool) :=
  (1-x)*pay x e c false c + x*pay x e c true c

def optimalQ (x e : ℝ) (c early s a : Bool) :=
  pay x e c s a + if early then cont x e c else 0

def twoReturn (x e : ℝ) (c a : Bool) :=
  pay x e c false c + (1-x)*pay x e c false a + x*pay x e c true a

theorem adjusted (x e : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (he : 0 ≤ e) :
    0 ≤ e*x/(1-x) ∧ e*x/(1-x) ≤ e := by
  have h : 0 < 1-x := by linarith
  exact ⟨div_nonneg (mul_nonneg he hx) h.le,
    (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left (by linarith) he)⟩

theorem admissible (x e : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (he : 0 ≤ e)
    (he' : e < 1/2) (c s a : Bool) :
    0 ≤ pay x e c s a ∧ pay x e c s a ≤ 1 := by
  have h := adjusted x e hx hx' he
  unfold pay
  split_ifs <;> constructor <;> linarith [h.1,h.2]

theorem greedyAtVisit (x e : ℝ) (he : e < 1/2) (c a : Bool) (ha : a ≠ c) :
    pay x e c true a < pay x e c true c := by
  simp only [pay, if_true, if_neg ha]
  linarith

theorem continuation (x e : ℝ) (hx : x < 1) (c : Bool) :
    cont x e c = 1/2 := by
  have hx' : 1-x ≠ 0 := by linarith
  simp only [cont, pay, if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

theorem exactTables (p x : ℝ) (b : Bool) :
    optimalQ p 0 b = optimalQ x 0 b := by
  funext h s a
  simp only [optimalQ, cont, pay, zero_mul, zero_div, if_true,
    Bool.false_eq_true, if_false]
  split_ifs <;> ring

theorem bitNecessary (p x : ℝ) (b c : Bool)
    (h : optimalQ p 0 b = optimalQ x 0 c) : b = c := by
  by_contra ne
  have h' := congrFun (congrFun (congrFun h false) true) b
  norm_num [optimalQ,pay,ne] at h'

theorem visitError (p x e : ℝ) (hp : p < 1) (hx : x < 1)
    (b c h a : Bool) :
    (optimalQ p 0 b h true a - optimalQ x e c h true a)^2 =
    if b = c then (e/2)^2 else ((1-e)/2)^2 := by
  simp only [optimalQ,continuation p 0 hp,continuation x e hx]
  cases b <;> cases c <;> cases a <;> simp [pay] <;> ring

theorem startError (p x e : ℝ) (hp : p < 1) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (he : 0 ≤ e) (b c h a : Bool) :
    (optimalQ p 0 b h false a - optimalQ x e c h false a)^2 ≤ (e/2)^2 := by
  have d := adjusted x e hx hx' he
  simp only [optimalQ,continuation p 0 hp,continuation x e (by linarith : x < 1),
    pay, Bool.false_eq_true, if_false, zero_mul, zero_div]
  nlinarith [mul_nonneg (sub_nonneg.mpr d.2) (add_nonneg he d.1)]

theorem expectedDistortion (e : ℝ) :
    (1-e)*(e/2)^2+e*((1-e)/2)^2 = e*(1-e)/4 := by
  ring

theorem lossAtVisit (x e : ℝ) (c a : Bool) :
    twoReturn x e c c - twoReturn x e c a =
      if a = c then 0 else x*(1-2*e)/2 := by
  by_cases h : a = c
  · simp [h]
  simp only [twoReturn, pay, Bool.false_eq_true, if_false, if_true, if_neg h]
  ring

def risk (x e : ℝ) := x*(1-2*e)/4
def rate (e : ℝ) := Real.log 2 - Real.binEntropy e
def gain (q e : ℝ) := q * rate e
def reach (t : ℝ) := (1-t)*t+t*(1/2)

theorem independentRisk (x e : ℝ) (c : Bool) :
    ((twoReturn x e c c - twoReturn x e c false)
    + (twoReturn x e c c - twoReturn x e c true))/2 = risk x e := by
  rw [lossAtVisit,lossAtVisit]
  cases c <;> simp [risk] <;> ring

theorem trueRisk (t : ℝ) : (1-t)*risk t 0 + t*risk (1/2) 0 = reach t / 4 := by
  unfold risk reach
  ring

theorem revealingVisit (a b : Bool) :
    pay (1/2) 0 b true a = 1/2 ↔ b = a := by
  cases a <;> cases b <;> norm_num [pay]

theorem conditionalGain (q e : ℝ) :
    Real.log 2 - ((1-q)*Real.log 2 +
      q*((Real.binEntropy e+Real.binEntropy (1-e))/2)) = gain q e := by
  rw [Real.binEntropy_one_sub]
  unfold gain rate
  ring

theorem positiveReach (t : ℝ) (ht : 0 < t) (ht' : t < 1/2) :
    t < reach t ∧ reach t < 2*t ∧ reach t < 1/2 := by
  unfold reach
  constructor
  · nlinarith [mul_pos ht (sub_pos.mpr ht')]
  constructor
  · nlinarith [sq_nonneg t]
  · nlinarith [mul_pos (show 0 < 1-t by linarith) (sub_pos.mpr ht')]

theorem smallerRepresentative (t : ℝ) (ht : 0 < t) (ht' : t < 1/2) :
    risk t 0 < (1-t)*risk t 0 + t*risk (1/2) 0 := by
  rw [trueRisk]
  unfold risk
  linarith [(positiveReach t ht ht').1]

theorem noUniformRatio (e G : ℝ) (he : e < 1/2) (hG : 0 ≤ G) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧
      0 < gain (reach t) e ∧ G * gain (reach t) e < (risk (1/2) e)^2 := by
  have hr : 0 < rate e := fairRatePositive _ he
  have hv : 0 < risk (1/2) e := by unfold risk; linarith
  have hs := pow_pos hv 2
  have hd : 0 < (2*G*rate e+1) := by positivity
  have hl : 0 < min (1/2) ((risk (1/2) e)^2 / (2*G*rate e+1)) :=
    lt_min (by norm_num) (div_pos hs hd)
  obtain ⟨t,ht,tu⟩ := exists_between hl
  obtain ⟨ht',td⟩ := lt_min_iff.mp tu
  have z := positiveReach t ht ht'
  refine ⟨t,ht,ht',mul_pos (ht.trans z.1) hr,?_⟩
  have h := (lt_div_iff₀ hd).mp td
  unfold gain
  nlinarith [mul_le_mul_of_nonneg_left z.2.1.le (mul_nonneg hG hr.le)]

theorem zeroDistortionAcquisition (q : ℝ) :
    gain q 0 = q * Real.log 2 := by
  simp [gain,rate]

theorem positiveBudgetFailure :
    let e := (1:ℝ)/1024
    let q := (1:ℝ)/2
    let x := (1:ℝ)/64
    let d := e*(1-e)/4
    let G := (risk x e)^2 / gain q e
    0 < gain q e ∧ 0 < G ∧ (risk x e)^2 = G * gain q e ∧
      Real.sqrt (G * rate e) + 6*Real.sqrt d < risk q 0 ∧
      risk x e + 6*Real.sqrt d < risk q 0 := by
  dsimp only
  have hr : 0 < rate (1/1024) := fairRatePositive _ (by norm_num)
  have hg : 0 < gain (1/2) (1/1024) := mul_pos (by norm_num) hr
  have hs : 0 < risk (1/64) (1/1024) := by norm_num [risk]
  refine ⟨hg,div_pos (pow_pos hs 2) hg,(div_mul_cancel₀ _ hg.ne').symm,?_⟩
  have a : Real.sqrt ((risk (1/64) (1/1024))^2/gain (1/2) (1/1024) * rate (1/1024))
      ≤ 1/128 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    unfold gain risk
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 1/2*rate (1/1024))).mpr
    linarith
  have b : Real.sqrt ((1:ℝ)/1024 * (1-1/1024)/4) ≤ 1/64 := by
    rw [Real.sqrt_le_iff]
    norm_num
  unfold risk at *
  constructor <;> linarith

theorem exAnteFeasible :
    1/2 * (0:ℝ) + 1/2 * max ((1-3/4 : ℝ)^2) ((1-1/2 : ℝ)^2) = 1/8 := by
  norm_num

theorem branchInfeasible (y : ℝ) : 1/8 < mse (1/2) y := by
  rw [mseResidual]
  linarith [sq_nonneg ((1:ℝ)/2-y)]

/- The trace calculation uses the subspace spanned by weighted column
   vectors. There is no symmetry assumption on the residual matrix. -/

theorem sqCoordinates {I : Type} [Fintype I] (x : EuclideanSpace ℝ I) :
    ∑ i, (x i)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

theorem traceExpansion {I J : Type} [Fintype I] [Fintype J]
    (V : Submodule ℝ (EuclideanSpace ℝ I)) (b : OrthonormalBasis J ℝ V)
    (x : V) (i : I) :
    ∑ j, b.repr x j * (b j).val i = x.val i := by
  let eval : V →ₗ[ℝ] ℝ :=
    (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : I => ℝ) i).comp V.subtype
  have h := congrArg eval (b.sum_repr x)
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  exact h

theorem traceCauchy {I J : Type} [Fintype I] [Fintype J]
    (V : Submodule ℝ (EuclideanSpace ℝ I)) (b : OrthonormalBasis J ℝ V)
    (x : I → V) :
    (∑ i, (x i).val i)^2 ≤ (Fintype.card J : ℝ) * ∑ i, ∑ k, ((x i).val k)^2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × J))
    (fun z => b.repr (x z.1) z.2)
    (fun z => (b z.2).val z.1)
  have col : ∑ i, ∑ j, ((b j).val i)^2 = (Fintype.card J : ℝ) := by
    rw [Finset.sum_comm]
    have one (j : J) : ∑ i, ((b j).val i)^2 = 1 := by
      rw [sqCoordinates, ← Submodule.coe_norm, b.norm_eq_one, one_pow]
    simp [one]
  have val (i : I) : ∑ j, (b.repr (x i) j)^2 = ∑ k, ((x i).val k)^2 := by
    rw [sqCoordinates, sqCoordinates, b.repr.norm_map, Submodule.coe_norm]
  simp only [Fintype.sum_prod_type, traceExpansion, col,val] at cs
  rwa [mul_comm] at cs

theorem traceDimension {I : Type} [Fintype I]
    (V : Submodule ℝ (EuclideanSpace ℝ I)) (x : I → EuclideanSpace ℝ I)
    (hx : ∀ i, x i ∈ V) :
    (∑ i, x i i)^2 ≤ (Module.finrank ℝ V : ℝ) * ∑ i, ∑ k, (x i k)^2 := by
  have h := traceCauchy V (stdOrthonormalBasis ℝ V) (fun i => ⟨x i,hx i⟩)
  simpa only [Fintype.card_fin] using h

theorem traceWeighted {I : Type} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (M : I → I → ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ I))
    (hv : ∀ j, WithLp.toLp 2 (fun i => Real.sqrt (w i) * M i j) ∈ V) :
    (∑ i, w i * M i i)^2 ≤ (Module.finrank ℝ V : ℝ) *
      ∑ j, ∑ i, w j * w i * (M i j)^2 := by
  let x (j : I) := Real.sqrt (w j) •
    (WithLp.toLp 2 (fun i => Real.sqrt (w i) * M i j) : EuclideanSpace ℝ I)
  have h := traceDimension V x fun j => V.smul_mem _ (hv j)
  have di (i : I) : x i i = w i * M i i := by
    simp only [x,PiLp.smul_apply,PiLp.toLp_apply, smul_eq_mul]
    rw [← mul_assoc,← pow_two, Real.sq_sqrt (hw i)]
  have sq (j i : I) : (x j i)^2 = w j * w i * (M i j)^2 := by
    simp only [x,PiLp.smul_apply,PiLp.toLp_apply,smul_eq_mul, mul_pow,
      Real.sq_sqrt (hw j), Real.sq_sqrt (hw i), mul_assoc]
  simp_rw [di,sq] at h
  exact h

/- Bound a finite expectation contrast by the divergence. A Hellinger
   estimate gives a factor of two in squared loss versus sharp Pinsker. -/

def klTerm (x y : ℝ) := x * Real.log (x / y)

theorem rootContrast (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hab : 0 < x → 0 < y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ klTerm x y + y - x := by
  rcases eq_or_lt_of_le hx with he|hp
  · subst x
    simp [klTerm,Real.sq_sqrt hy]
  have hq := hab hp
  have a : 0 < Real.sqrt x := Real.sqrt_pos.2 hp
  have b : 0 < Real.sqrt y := Real.sqrt_pos.2 hq
  have l := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne',Real.log_sqrt hq.le,Real.log_sqrt hp.le] at l
  have p : x * (Real.sqrt y / Real.sqrt x) = Real.sqrt x * Real.sqrt y := by
    conv_lhs => lhs; rw [← Real.sq_sqrt hp.le]
    field_simp
  have est := mul_le_mul_of_nonneg_left l hp.le
  rw [mul_sub x (Real.sqrt y / Real.sqrt x),p,mul_one] at est
  rw [klTerm, Real.log_div hp.ne' hq.ne']
  nlinarith [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]

theorem rootSum (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x + Real.sqrt y)^2 ≤ 2*(x+y) := by
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx,Real.sq_sqrt hy]

theorem rootBound {I : Type} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h : ∀ i, 0 < p i → 0 < q i)
    (hp' : ∑ i, p i = 1) (hq' : ∑ i, q i = 1) :
    ∑ i, (Real.sqrt (p i)-Real.sqrt (q i))^2 ≤ ∑ i, klTerm (p i) (q i) := by
  have est := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => rootContrast (p i) (q i) (hp i) (hq i) (h i)
  rwa [Finset.sum_sub_distrib,Finset.sum_add_distrib,hp',hq',add_sub_cancel_right] at est

theorem rootMoment {I : Type} [Fintype I] (p q f : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp' : ∑ i, p i = 1) (hq' : ∑ i, q i = 1)
    (B : ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ B) :
    ∑ i, ((Real.sqrt (p i)+Real.sqrt (q i))*(f i-B/2))^2 ≤ B^2 := by
  calc
    _ ≤ ∑ i, 2 * (p i+q i) * (B/2)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow]
      have fsq : (f i-B/2)^2 ≤ (B/2)^2 := by
        nlinarith [mul_nonneg (hf i).1 (sub_nonneg.mpr (hf i).2)]
      exact mul_le_mul (rootSum _ _ (hp i) (hq i)) fsq (sq_nonneg _)
        (by linarith [hp i,hq i])
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum, Finset.sum_add_distrib,hp',hq']
      ring

theorem expectationContrast {I : Type} [Fintype I] (p q f : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h : ∀ i, 0 < p i → 0 < q i)
    (hp' : ∑ i, p i = 1) (hq' : ∑ i, q i = 1)
    (B : ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ B) :
    (∑ i, p i * f i - ∑ i, q i * f i)^2 ≤ (∑ i, klTerm (p i) (q i)) * B^2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i) - Real.sqrt (q i))
    (fun i => (Real.sqrt (p i)+Real.sqrt (q i))*(f i-B/2))
  have z (i : I) :
      (Real.sqrt (p i)-Real.sqrt (q i))*((Real.sqrt (p i)+Real.sqrt (q i))*(f i-B/2)) =
      p i*f i - q i*f i - (p i*(B/2)-q i*(B/2)) := by
    rw [← mul_assoc, mul_comm (_-_) (_+_), ← sq_sub_sq,Real.sq_sqrt (hp i),Real.sq_sqrt (hq i)]
    ring
  simp only [z,Finset.sum_sub_distrib,← Finset.sum_mul,hp',hq',sub_self,sub_zero] at cs
  have bound := rootBound p q hp hq h hp' hq'
  exact cs.trans (mul_le_mul bound (rootMoment p q f hp hq hp' hq' B hf)
    (Finset.sum_nonneg fun i _ => sq_nonneg _) ((Finset.sum_nonneg fun i _ => sq_nonneg _).trans bound))

theorem labelRatio {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M D : I → I → ℝ) (B : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ I))
    (hv : ∀ j, WithLp.toLp 2 (fun i => Real.sqrt (w i) * M i j) ∈ V)
    (h : ∀ i j, (M i j)^2 ≤ D i j * B^2) :
    (∑ i, w i * M i i)^2 ≤ (Module.finrank ℝ V : ℝ) *
      (∑ j, ∑ i, w j * w i * D i j) * B^2 := by
  refine (traceWeighted w hw M V hv).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_assoc (w j * w i)]
    exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hw j) (hw i))

theorem anchorCorrection (r v G trueV loss x y H : ℝ)
    (he : trueV-v ≤ x) (hg : G ≤ 2*H*(x+y)) (hl : loss = v-r-G) :
    trueV-r ≤ loss + (2*H+1)*x + 2*H*y := by
  linarith

theorem missedGreedyGap (bestU chosenU bestM chosenM error : ℝ)
    (hs : chosenM = bestM) (ha : |bestM - bestU| ≤ error)
    (hb : |chosenU - chosenM| ≤ error) : bestU-chosenU ≤ 2*error := by
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).1]

theorem featureDimension {I J : Type} [Fintype I] [Fintype J]
    (x : J → EuclideanSpace ℝ I) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range x)) ≤ Fintype.card J := by
  classical
  have h := finrank_span_le_card (R := ℝ) (Set.range x)
  refine h.trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le x

theorem featureFactor {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (x : J → I → ℝ) (y : J → I → ℝ) (j : I) :
    WithLp.toLp 2 (fun i => Real.sqrt (w i) * ∑ k, x k i * y k j) ∈
      Submodule.span ℝ (Set.range (fun k => (WithLp.toLp 2
        (fun i => Real.sqrt (w i)*x k i) : EuclideanSpace ℝ I))) := by
  let F (k : J) := (WithLp.toLp 2 (fun i => Real.sqrt (w i)*x k i) : EuclideanSpace ℝ I)
  have eq : WithLp.toLp 2 (fun i => Real.sqrt (w i) * ∑ k, x k i * y k j) =
      ∑ k, y k j • F k := by
    ext i
    let π := PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : I => ℝ) i
    change Real.sqrt (w i) * ∑ k, x k i * y k j = π (∑ k, y k j • F k)
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    change _ = y k j * (Real.sqrt (w i) * x k i)
    ring
  rw [eq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, rfl⟩)

theorem finiteInformationRatio {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : I → I → L → ℝ) (q : I → L → ℝ) (f : I → L → ℝ)
    (hp : ∀ i j l, 0 ≤ p i j l) (hq : ∀ j l, 0 ≤ q j l)
    (h : ∀ i j l, 0 < p i j l → 0 < q j l)
    (hp' : ∀ i j, ∑ l, p i j l = 1) (hq' : ∀ j, ∑ l, q j l = 1)
    (B : ℝ) (hf : ∀ i l, 0 ≤ f i l ∧ f i l ≤ B)
    (x y : J → I → ℝ)
    (hrep : ∀ i j, (∑ k, x k i * y k j) =
      (∑ l, p i j l * f i l) - ∑ l, q j l * f i l) :
    (∑ i, w i * ∑ k, x k i * y k i)^2 ≤ (Fintype.card J : ℝ) *
      (∑ j, ∑ i, w j * w i * ∑ l, klTerm (p i j l) (q j l)) * B^2 := by
  let D (i j : I) := ∑ l, klTerm (p i j l) (q j l)
  let X (k : J) := (WithLp.toLp 2 (fun i => Real.sqrt (w i)*x k i) : EuclideanSpace ℝ I)
  let V := Submodule.span ℝ (Set.range X)
  have e (i j : I) : (∑ k, x k i*y k j)^2 ≤ D i j * B^2 := by
    rw [hrep]
    exact expectationContrast (p i j) (q j) (f i) (hp i j) (hq j)
      (h i j) (hp' i j) (hq' j) B (hf i)
  have m (i j : I) : 0 ≤ D i j :=
    (Finset.sum_nonneg fun l _ => sq_nonneg _).trans
      (rootBound (p i j) (q j) (hp i j) (hq j) (h i j) (hp' i j) (hq' j))
  have d : (Module.finrank ℝ V : ℝ) ≤ (Fintype.card J : ℝ) :=
    Nat.cast_le.mpr (featureDimension X)
  refine (labelRatio w hw (fun i j => ∑ k, x k i*y k j) D B V
    (featureFactor w x y) e).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hw j) (hw i)) (m i j))) (sq_nonneg _)

/- A fixed reference can be updated while the acting channel is reoptimized.
   The carried potential is information about the reference, never the
   optimum of a fresh distortion-constrained problem. -/

theorem occupancyAlgebra {T : Type} [Fintype T] (realV proxyV expectedReturn : ℝ)
    (valueError : ℝ) (gap occupancy : T → ℝ) (m : ℝ)
    (hs : realV - proxyV ≤ valueError)
    (h : ∀ t, gap t ≤ m) (ho : ∀ t, 0 ≤ occupancy t) :
    realV - expectedReturn ≤
      (proxyV - expectedReturn - ∑ t, gap t*occupancy t)
        + valueError + m*(∑ t, occupancy t) := by
  have le : ∑ t, gap t*occupancy t ≤ m*(∑ t, occupancy t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (h t) (ho t)
  linarith

theorem gapPerturbation (v v' q q' d : ℝ)
    (hv : |v-v'| ≤ d) (hq : |q-q'| ≤ d) :
    |(v-q)-(v'-q')| ≤ 2*d := by
  obtain ⟨a,b⟩ := abs_le.mp hv
  obtain ⟨c,f⟩ := abs_le.mp hq
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem initialCancellation (v v' q q' r : ℝ) (h : |q-q'| ≤ r) :
    |(v - (v-q)) - (v' - (v'-q'))| ≤ r := by
  simpa only [sub_sub_cancel] using h

theorem weightedSquare {I : Type} [Fintype I] (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1) :
    (∑ i, w i*x i)^2 ≤ ∑ i, w i*(x i)^2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i)*x i)
  have m (i : I) : Real.sqrt (w i)*(Real.sqrt (w i)*x i) = w i*x i := by
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (hw i)]
  simp only [m,mul_pow,Real.sq_sqrt (hw _),hw',one_mul] at cs
  exact cs

theorem triangleSquare {I : Type} [Fintype I] (x y : I → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∑ i, (x i)^2 ≤ a^2) (hy : ∑ i, (y i)^2 ≤ b^2) :
    ∑ i, (x i + y i)^2 ≤ (a+b)^2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have q := cs.trans (mul_le_mul hx hy (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg a))
  rw [← mul_pow] at q
  have qp : ∑ i, x i * y i ≤ a*b :=
    (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb)).mp (by simpa using q))
  have g (i : I) : (x i+y i)^2 = (x i)^2 + 2*(x i*y i) + (y i)^2 := by ring
  simp only [g,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith

theorem unweightedBudget {I : Type} [Fintype I] (x : I → ℝ) (m : ℝ)
    (h : ∑ i, (x i)^2 ≤ m) :
    (∑ i, x i)^2 ≤ Fintype.card I * m := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ)) x
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem informationBudget (n : ℕ) (V gained : ℕ → ℝ)
    (h : ∀ k < n, gained k = V k - V (k+1)) (hn : 0 ≤ V n) :
    ∑ k ∈ Finset.range n, gained k ≤ V 0 := by
  rw [Finset.sum_congr rfl (fun k hk => h k (Finset.mem_range.mp hk)),
    Finset.sum_range_sub']
  exact sub_le_self _ hn

theorem adaptiveBudget {I : Type} [Fintype I]
    (reg info first second : I → ℝ) (X Y Z r d f : ℝ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (b : ∀ i, reg i ≤ X * info i + Y * first i + Z * second i)
    (hi : ∑ i, (info i)^2 ≤ r) (hf : ∑ i, (first i)^2 ≤ d)
    (hs : ∑ i, (second i)^2 ≤ f) :
    ∑ i, reg i ≤ X * Real.sqrt (Fintype.card I * r)
      + Y * Real.sqrt (Fintype.card I * d) + Z * Real.sqrt (Fintype.card I * f) := by
  have relation (a : I → ℝ) (u : ℝ) (ha : ∑ i, (a i)^2 ≤ u) :
      ∑ i, a i ≤ Real.sqrt (Fintype.card I * u) :=
    Real.le_sqrt_of_sq_le (unweightedBudget a u ha)
  have u := Finset.sum_le_sum (s := Finset.univ) fun i _ => b i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at u
  exact u.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (relation info r hi) hx)
    (mul_le_mul_of_nonneg_left (relation first d hf) hy))
    (mul_le_mul_of_nonneg_left (relation second f hs) hz))

/- Probability rows and the Bellman cap. -/

structure Row (S : Type) [Fintype S] where
  w : S → ℝ
  nonneg : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1

def avg {S : Type} [Fintype S] (P : Row S) (v : S → ℝ) :=
  ∑ i, P.w i * v i

theorem avgUpper {S : Type} [Fintype S] (P : Row S) (v : S → ℝ)
    (c : ℝ) (h : ∀ i, v i ≤ c) : avg P v ≤ c := by
  calc
    _ ≤ ∑ i, P.w i * c := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (P.nonneg i)
    _ = c := by rw [← Finset.sum_mul, P.one, one_mul]

theorem avgLower {S : Type} [Fintype S] (P : Row S) (v : S → ℝ)
    (c : ℝ) (h : ∀ i, c ≤ v i) : c ≤ avg P v := by
  calc
    c = ∑ i, P.w i * c := by rw [← Finset.sum_mul, P.one, one_mul]
    _ ≤ avg P v := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

theorem avgSub {S : Type} [Fintype S] (P : Row S) (v u : S → ℝ) :
    avg P (fun i => v i - u i) = avg P v - avg P u := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avgApprox {S : Type} [Fintype S] (P : Row S) (v u : S → ℝ)
    (r : ℝ) (h : ∀ i, |v i - u i| ≤ r) : |avg P v - avg P u| ≤ r := by
  rw [← avgSub]
  exact abs_le.mpr ⟨avgLower _ _ _ fun i => (abs_le.mp (h i)).1,
    avgUpper _ _ _ fun i => (abs_le.mp (h i)).2⟩

theorem truncatedLipschitz (c x y r : ℝ) (h : |x-y| ≤ r) :
    |min c x - min c y| ≤ r := by
  obtain ⟨l,u⟩ := abs_le.mp h
  rcases le_total c x with a|a <;> rcases le_total c y with b|b
  · rw [min_eq_left a,min_eq_left b, sub_self,abs_zero]
    exact (abs_nonneg _).trans h
  · rw [min_eq_left a,min_eq_right b,abs_of_nonneg (sub_nonneg.mpr b)]
    linarith
  · rw [min_eq_right a,min_eq_left b,abs_of_nonpos (sub_nonpos.mpr a)]
    linarith
  · rwa [min_eq_right a,min_eq_right b]

def cap {S : Type} [Fintype S] (P : S → Row S) (g : S → ℝ) (r c : ℝ)
    (v : S → ℝ) (s : S) := min c (g s + r * avg (P s) v)

theorem capContract {S : Type} [Fintype S] (P : S → Row S) (g : S → ℝ) (r c : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) : ContractingWith ⟨r,hr⟩ (cap P g r c) := by
  refine ⟨hr', LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist _ _ ≤ r * dist x y
  refine (dist_pi_le_iff (mul_nonneg hr dist_nonneg)).mpr fun s => ?_
  rw [Real.dist_eq]
  apply truncatedLipschitz
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_left _ hr
  exact avgApprox _ x y _ fun i => by rw [← Real.dist_eq]; exact dist_le_pi_dist x y i

theorem capSolution {S : Type} [Fintype S] (P : S → Row S) (g : S → ℝ) (r c : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 < c) (hg : ∀ s, 0 ≤ g s) :
    ∃ d : S → ℝ, (∀ s, d s = min c (g s + r * avg (P s) d)) ∧
      ∀ s, 0 ≤ d s ∧ d s ≤ c := by
  have contr := capContract P g r c hr hr'
  let d := ContractingWith.fixedPoint _ contr
  have eqn (s : S) : d s = min c (g s + r * avg (P s) d) :=
    congrFun (ContractingWith.fixedPoint_isFixedPt contr).symm s
  refine ⟨d,eqn,fun s => ⟨?_,by rw [eqn s]; exact min_le_left _ _⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d ⟨s,Finset.mem_univ _⟩
  have u := avgLower (P i) d (d i) fun j => hi j (Finset.mem_univ j)
  have l : 0 ≤ d i := by
    by_contra! hneg
    have hcap := eqn i
    rcases le_total c (g i+r*avg (P i) d) with h|h
    · rw [min_eq_left h] at hcap
      linarith
    rw [min_eq_right h] at hcap
    nlinarith [mul_le_mul_of_nonneg_left u hr, hg i, mul_neg_of_pos_of_neg
      (sub_pos.mpr hr') hneg]
  exact l.trans (hi s (Finset.mem_univ _))

def blend (p a b : ℝ) := p*a + (1-p)*b

theorem chooseWeight (g a b c d : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb' : b < c) (hd : d = min c (g+a)) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ d = blend p (g+a) b ∧
      p*g ≤ c ∧ (p = 1 ∨ d = c) := by
  rcases le_total (g+a) c with h|h
  · rw [min_eq_right h] at hd
    refine ⟨1,one_pos,le_rfl,?_,?_,Or.inl rfl⟩
    · simpa [blend] using hd
    · linarith
  rw [min_eq_left h] at hd
  have H : 0 < g+a-b := by linarith
  let p := (c-b)/(g+a-b)
  have hp : 0 < p := div_pos (sub_pos.mpr hb') H
  have hp' : p ≤ 1 := (div_le_iff₀ H).mpr (by linarith)
  have hx : p*(g+a-b) = c-b := div_mul_cancel₀ _ H.ne'
  refine ⟨p,hp,hp',?_,?_, Or.inr hd⟩
  · unfold blend
    linarith
  · linarith [mul_nonneg hp.le ha, mul_nonneg (sub_nonneg.mpr hp') hb]

theorem columnPolicy {S : Type} [Fintype S] (P B : S → Row S) (g : S → ℝ)
    (r c : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 < c) (hg : ∀ s, 0 ≤ g s) :
    ∃ d p : S → ℝ, ∀ s, 0 ≤ d s ∧ d s ≤ c ∧ 0 < p s ∧ p s ≤ 1 ∧
      d s = blend (p s) (g s + r * avg (P s) d) (r * avg (B s) d) ∧
      p s * g s ≤ c ∧ (p s = 1 ∨ d s = c) := by
  obtain ⟨d,hd,bd⟩ := capSolution P g r c hr hr' hc hg
  have nn (R : Row S) : 0 ≤ r * avg R d :=
    mul_nonneg hr (avgLower R d 0 fun i => (bd i).1)
  have lt (s : S) : r * avg (B s) d < c :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (avgUpper _ _ _ fun i => (bd i).2) hr) (by nlinarith)
  choose p hp using fun s => chooseWeight (g s) (r*avg (P s) d) (r*avg (B s) d)
    c (d s) (nn _) (nn _) (lt s) (hd s)
  exact ⟨d,p,fun s => ⟨(bd s).1,(bd s).2,hp s⟩⟩

theorem mixTranslation (p V b a q u r : ℝ) :
    V - blend p (a+r*q) (b+r*u) =
    blend p (V-a) (V-b) - r * blend p q u := by
  unfold blend
  ring

def bell {S : Type} [Fintype S] (P : Row S) (reward r : ℝ) (v : S → ℝ) :=
  reward + r * avg P v

theorem lossIdentity {S : Type} [Fintype S] (P : Row S) (reward r : ℝ)
    (v d : S → ℝ) :
    bell P reward r (fun i => v i - d i) = bell P reward r v - r * avg P d := by
  unfold bell
  rw [avgSub]
  ring

theorem perturbedValue {S : Type} [Fintype S] (P : Row S) (reward r η : ℝ)
    (v d u : S → ℝ) (s : S) (hr : 0 ≤ r) (hu : u s = bell P reward r u)
    (hd : ∀ i, |v i - d i - u i| ≤ η) :
    |v s - bell P reward r v - (d s - r * avg P d)| ≤ (1+r)*η := by
  have av := avgApprox P (fun i => v i-d i) u η hd
  rw [avgSub] at av
  have a := mul_le_mul_of_nonneg_left (abs_le.mp av).1 hr
  have b := mul_le_mul_of_nonneg_left (abs_le.mp av).2 hr
  unfold bell at *
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hd s)).1],
    by linarith [(abs_le.mp (hd s)).2]⟩

theorem capSeparation (p g d u a b c r E : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hr : 0 ≤ r) (hr' : r < 1)
    (hc : 0 < c) (he : 0 ≤ E) (hscale : 4*E ≤ (1-r)*c) (hd : 0 ≤ d)
    (hu : u ≤ c) (hpay : p*g ≤ c) (hor : p = 1 ∨ d = c)
    (hb : b ≤ E) (ht : |blend p a b - (d-r*u)| ≤ E) :
    -(r*c+E) ≤ a ∧ (g ≤ c ∨ (1-r)*g/2 ≤ a) := by
  have l := (abs_le.mp ht).1
  have h := mul_le_mul_of_nonneg_left hu hr
  unfold blend at l
  rcases hor with hpure|hcap
  · subst p
    constructor
    · linarith
    · exact Or.inl (by linarith)
  have h0 : (1-p)*b ≤ E := by
    have m := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp')
    linarith [mul_nonneg hp.le he]
  have x : (1-r)*c/2 ≤ p*a := by linarith
  have bound : (1-r)*g/2 ≤ a :=
    (mul_le_mul_iff_right₀ hp).mp (by
      linarith [mul_le_mul_of_nonneg_left hpay (sub_nonneg.mpr hr'.le)])
  refine ⟨?_, Or.inr bound⟩
  linarith [mul_nonneg (sub_nonneg.mpr hr'.le) hg, mul_nonneg hr hc.le]

theorem selectedGap (g a r η c B : ℝ) (hr : r < 1)
    (hsep : g ≤ c ∨ (1-r)*g/2 ≤ a) (hgreedy : a ≤ η+r*B) :
    g ≤ max c (2*(η+r*B)/(1-r)) := by
  rcases hsep with h|h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((le_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith))

theorem displacementUpper {S : Type} [Fintype S] (v : S → ℝ)
    (P : S → Row S) (r C : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ s, v s ≤ C+r*avg (P s) v) (s : S) :
    v s ≤ C/(1-r) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v ⟨s,Finset.mem_univ _⟩
  have m := avgUpper (P i) v (v i) fun j => hi j (Finset.mem_univ _)
  exact (hi s (Finset.mem_univ _)).trans ((le_div_iff₀ (sub_pos.mpr hr')).mpr
    (by linarith [h i, mul_le_mul_of_nonneg_left m hr]))

theorem menuTransfer {S : Type} [Fintype S] (g a e u : S → ℝ) (P Q : S → Row S)
    (r c E η : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hsep : ∀ i, -(r*c+E) ≤ a i ∧ (g i ≤ c ∨ (1-r)*g i/2 ≤ a i))
    (hbase : ∀ i, -η ≤ e i)
    (hsur : ∀ i, e i = -a i + r*avg (P i) e)
    (htrue : ∀ i, u i = g i + r*avg (Q i) u) (s : S) :
    u s ≤ max c (2*(η+r*((r*c+E)/(1-r)))/(1-r))/(1-r) := by
  have bound := displacementUpper e P r (r*c+E) hr hr'
    (fun i => by linarith [hsur i, (hsep i).1])
  apply displacementUpper u Q r _ hr hr' _ s
  intro i
  have hg : a i ≤ η + r*((r*c+E)/(1-r)) := by
    have h := avgUpper (P i) e _ bound
    linarith [hbase i, hsur i, mul_le_mul_of_nonneg_left h hr]
  rw [htrue i]
  exact add_le_add_right (selectedGap _ _ _ _ _ _ hr' (hsep i).2 hg) _

/- A universal obstruction to using fewer than one test per action. -/

def evaluations {A J : Type} [Fintype A] (T : J → Row A) : (A → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun v j := avg (T j) v
  map_add' x y := by
    funext j
    simp [avg,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp [avg,Finset.mul_sum,mul_left_comm]

theorem testKernel {A J : Type} [Fintype A] [Fintype J] (T : J → Row A)
    (h : Fintype.card J < Fintype.card A) :
    ∃ f : A → ℝ, (∀ j, avg (T j) f = 0) ∧ f ≠ 0 := by
  have gap : Module.finrank ℝ (J → ℝ) < Module.finrank ℝ (A → ℝ) := by
    simpa only [Module.finrank_pi] using h
  have ne := LinearMap.ker_ne_bot_of_finrank_lt (f := evaluations T) gap
  obtain ⟨v,hv,nz⟩ := (Submodule.ne_bot_iff _).mp ne
  exact ⟨v,fun j => congrFun (LinearMap.mem_ker.mp hv) j,nz⟩

theorem oscillation {A J : Type} [Fintype A] (T : J → Row A) (j : J)
    (v : A → ℝ) (hn : avg (T j) v = 0) (x y z : A)
    (hx : ∀ a, v x ≤ v a) (hy : ∀ a, v a ≤ v y) :
    0 ≤ v y ∧ v x ≤ 0 ∧ |v z| ≤ v y-v x := by
  have lo : v x ≤ 0 := (avgLower _ _ _ hx).trans hn.le
  have hi : 0 ≤ v y := hn.ge.trans (avgUpper _ _ _ hy)
  exact ⟨hi,lo,abs_le.mpr ⟨by linarith [hx z], by linarith [hy z]⟩⟩

theorem signedDirection {A J : Type} [Fintype A] (T : J → Row A)
    (v : A → ℝ) (h : ∀ j, avg (T j) v = 0) (a : A)
    (hm : ∀ i, |v i| ≤ 1) (b c : A) (hosc : 1 ≤ v c - v b) :
    ∃ f : A → ℝ, (∀ j, avg (T j) f = 0) ∧
      (∀ i, |f i| ≤ 1) ∧ ∃ i, 1/2 ≤ f i - f a := by
  rcases le_total (1/2) (v c - v a) with g|g
  · exact ⟨v,h,hm,c,g⟩
  refine ⟨fun i => -v i,?_,fun i => (abs_neg _).trans_le (hm i), b, ?_⟩
  · intro j
    simp only [avg,mul_neg,Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (h j)
  · linarith

theorem hiddenDirection {A J : Type} [Fintype A] [Fintype J] (T : J → Row A)
    (j : J) (a : A) (h : Fintype.card J < Fintype.card A) :
    ∃ f : A → ℝ, (∀ k, avg (T k) f = 0) ∧
      (∀ i, |f i| ≤ 1) ∧ ∃ i, 1/2 ≤ f i - f a := by
  obtain ⟨v,hv,nz⟩ := testKernel T h
  have ha : Finset.Nonempty (Finset.univ : Finset A) := ⟨a,Finset.mem_univ _⟩
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image _ v ha
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image _ v ha
  have bd (i : A) := (oscillation T j v (hv j) b c i
    (fun l => hb l (Finset.mem_univ _)) (fun l => hc l (Finset.mem_univ _))).2.2
  have hp : 0 < v c - v b := by
    by_contra! hn
    apply nz
    funext i
    exact abs_nonpos_iff.mp ((bd i).trans hn)
  refine signedDirection T (fun i => v i/(v c-v b)) ?_ a ?_ b c ?_
  · intro k
    simp only [avg, ← mul_div_assoc, ← Finset.sum_div]
    rw [show ∑ i, (T k).w i * v i = 0 from hv k,zero_div]
  · intro i
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp, one_mul]
    exact bd i
  · rw [← sub_div, div_self hp.ne']

theorem hiddenReversal {A J : Type} [Fintype A] [Fintype J] (T : J → Row A)
    (j : J) (a : A) (h : Fintype.card J < Fintype.card A)
    (b : A → ℝ) (hb : ∀ i, 1/2 ≤ b i ∧ b i ≤ 3/5) :
    ∃ u : A → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ (∀ k, avg (T k) u = avg (T k) b) ∧
      ∃ i, 1/10 ≤ u i - u a := by
  obtain ⟨f,hf,bd,i,hi⟩ := hiddenDirection T j a h
  refine ⟨fun k => b k + (2/5)*f k, ?_, ?_, i, ?_⟩
  · intro l
    obtain ⟨x,y⟩ := abs_le.mp (bd l)
    constructor <;> linarith [(hb l).1,(hb l).2]
  · intro k
    have z : avg (T k) (fun i => b i + (2/5)*f i) =
        avg (T k) b + (2/5) * avg (T k) f := by
      simp only [avg,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [z,hf k,mul_zero,add_zero]
  · linarith [(hb i).1,(hb a).2]

/- The word is the action sequence on an acyclic chain. Each randomized
   test puts unit total mass on the possible successful words. -/

def wordMass {A I : Type} [Fintype A] [Fintype I] (T : I → Row A) (w : I → A) :=
  ∏ i, (T i).w (w i)

theorem wordNormalization {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (T : I → Row A) : ∑ w : I → A, wordMass T w = 1 := by
  unfold wordMass
  rw [← Fintype.prod_sum (fun i a => (T i).w a)]
  simp only [Row.one, Finset.prod_const_one]

theorem missedWord {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [Nonempty A] [DecidableEq I] (T : J → I → Row A) (V η : ℝ) (hv : 0 ≤ V)
    (h : V * Fintype.card J ≤ η * Fintype.card A ^ Fintype.card I) :
    ∃ w : I → A, ∀ j, V * wordMass (T j) w ≤ η := by
  have total : ∑ w : I → A, ∑ j, V * wordMass (T j) w ≤ ∑ _w : I → A, η := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,wordNormalization]
    simpa [Fintype.card_fun, mul_comm] using h
  obtain ⟨w,_,hw⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total
  refine ⟨w,fun j => le_trans ?_ hw⟩
  exact Finset.single_le_sum (f := fun k => V * wordMass (T k) w)
    (fun k _ => mul_nonneg hv (Finset.prod_nonneg fun i _ => (T k i).nonneg _))
    (Finset.mem_univ j)

theorem absentPlan {A I J : Type} [Fintype A] [Fintype I] [DecidableEq I] [Fintype J]
    (T : J → (I → A)) (h : Fintype.card J < Fintype.card A ^ Fintype.card I) :
    ∃ w : I → A, ∀ j, T j ≠ w := by
  by_contra! hall
  have m := Fintype.card_le_of_surjective T hall
  rw [Fintype.card_fun] at m
  exact h.not_ge m

theorem singleChange (adv x r p : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : x = adv + r*p*x) :
    (0 < x ↔ 0 < adv) ∧ (1-r)*|x| ≤ |adv| ∧ |adv| ≤ |x| := by
  have prod : 0 ≤ r*p := mul_nonneg hr hp
  have lr : r*p ≤ r := by nlinarith
  have pos : 0 < 1-r*p := by linarith
  rw [show adv = (1-r*p)*x by linarith,abs_mul,abs_of_pos pos]
  exact ⟨(mul_pos_iff_of_pos_left pos).symm, mul_le_mul_of_nonneg_right
    (by linarith) (abs_nonneg _), mul_le_of_le_one_left (abs_nonneg _) (by linarith)⟩

theorem residualFromDeviations (gain ρ u r η : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (he : 0 ≤ η) (hs : 0 ≤ ρ) (hs' : ρ ≤ 1)
    (hest : u ≤ η) (h : gain = (1-r*ρ)*u) : gain ≤ η := by
  have hl : 0 < 1-r*ρ := by nlinarith
  rw [h]
  exact (mul_le_mul_of_nonneg_left hest hl.le).trans
    (mul_le_of_le_one_left he (by nlinarith))

theorem geometricDecrease (F step r errors n : ℝ) (hn : 0 < n)
    (hstep : (1-r)*F ≤ n*step+n*errors) :
    F - step ≤ (1-(1-r)/n)*F+errors := by
  rw [sub_mul,one_mul,div_mul_eq_mul_div]
  have u : (1-r)*F/n ≤ step+errors := (div_le_iff₀ hn).mpr (by linarith)
  linarith

/- A self-loop witness at every tolerance, independent of the menu. -/
theorem precisionThreshold (γ η x : ℝ) (hγ : γ < 1) (hη : 0 ≤ η)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let d := min (2*(1-γ)*η) 1
    0 ≤ d ∧ d ≤ 1 ∧ |(d*x-d/2)/(1-γ)| ≤ η ∧
      d/(1-γ) = min (2*η) (1/(1-γ)) := by
  have l : 0 < 1-γ := sub_pos.mpr hγ
  let d := min (2*(1-γ)*η) 1
  have dl : 0 ≤ d := le_min (by positivity) (by norm_num)
  have du : d ≤ 2*(1-γ)*η := min_le_left _ _
  refine ⟨dl, min_le_right _ _, ?_, ?_⟩
  · change |(d*x-d/2)/(1-γ)| ≤ η
    rw [abs_div,abs_of_pos l,div_le_iff₀ l,abs_le]
    constructor <;> nlinarith
  · dsimp only
    rcases le_total (2*(1-γ)*η) 1 with h|h
    · rw [min_eq_left h,min_eq_left (show 2*η ≤ 1/(1-γ) by
        apply (le_div_iff₀ l).mpr
        linarith)]
      field_simp
    · rw [min_eq_right h,min_eq_right (show 1/(1-γ) ≤ 2*η by
        apply (div_le_iff₀ l).mpr
        linarith)]

end

-- Target comparisons and dependency checks.
example : ∀ (p : ℝ) (_hlo : 1/2 ≤ p) (_hhi : p ≤ 3/5), 99999/100000 < tipped p ∧ tipped p < 1 := FrontierRL.Equivalence.centerBounds
#print axioms FrontierRL.Equivalence.centerBounds
example : ∀ (p : ℝ) (_hp : 1/2 ≤ p), p*(1-tipped p) = epsOdds*(1+tipped p+(1-p)*offset) := FrontierRL.Equivalence.centered
#print axioms FrontierRL.Equivalence.centered
example : ∀ (b : ℝ) (_h : 99999/100000 < b) (_h' : b < 1), 1/16 < sideSq b ∧ sideSq b < (13/50)^2 := FrontierRL.Equivalence.maskedRange
#print axioms FrontierRL.Equivalence.maskedRange
example : ∀ (b : ℝ) (_h : 99999/100000 < b) (_h' : b < 1), 4 < temp b ∧ temp b < 5 := FrontierRL.Equivalence.tempRange
#print axioms FrontierRL.Equivalence.tempRange
example : ∀ (b : ℝ) (_h : 0 < b), Real.exp (-(4*b)*temp b) = epsOdds := FrontierRL.Equivalence.oddsIdentity
#print axioms FrontierRL.Equivalence.oddsIdentity
example : ∀ (p b : ℝ) (_hp : 1/2 ≤ p) (_hp' : p ≤ 3/5) (_hb : 0 < b) (_hc : 1/16 ≤ sideSq b), 1/40 ≤ p*(1-b)^2+(1-p)*sideSq b+4*b*(epsOdds/(1+epsOdds)) := FrontierRL.Equivalence.oneStepScale
#print axioms FrontierRL.Equivalence.oneStepScale
example : ∀ (D : ℝ) (_h : 1/40 ≤ D), let s := 1/(64*Real.sqrt D); 0 < s ∧ s ≤ 1/8 ∧ s^2 * D = 1/4096 := FrontierRL.Equivalence.fixedDistortion
#print axioms FrontierRL.Equivalence.fixedDistortion
example : ∀ (c x L : ℝ) (_hl : 0 < L) (_hc : 2*L*c^2 < 1), Real.exp (-L*(x-c)^2) + Real.exp (-L*(x+c)^2) ≤ 2*Real.exp (-L*c^2) ∧ (x ≠ 0 → Real.exp (-L*(x-c)^2) + Real.exp (-L*(x+c)^2) < 2*Real.exp (-L*c^2)) := FrontierRL.Equivalence.pairedGaussian
#print axioms FrontierRL.Equivalence.pairedGaussian
example : ∀ (x M : ℝ) (_hm : 1 ≤ M) (_hx : Real.exp x ≤ M), Real.exp x ≤ 1+x+M*x^2 := FrontierRL.Equivalence.expUpper
#print axioms FrontierRL.Equivalence.expUpper
example : ∀ (x t : ℝ) (_hx : |x| ≤ 11/10*|t|) (_ht : |t| ≤ 1/5), Real.exp x ≤ 1+x+3*t^2 := FrontierRL.Equivalence.nearEstimate
#print axioms FrontierRL.Equivalence.nearEstimate
example : ∀ (x t : ℝ) (_hx : |x| ≤ 23*|t|) (_ht : |t| ≤ 1/5), Real.exp x ≤ 1+x+130000*t^2 := FrontierRL.Equivalence.farEstimate
#print axioms FrontierRL.Equivalence.farEstimate
example : ∀ (p b L t : ℝ) (_ho : Real.exp (-(4*b)*L) = epsOdds), bellShape p b L (b+t) = p*Real.exp (L*t*(2*(1-b)-t)) + epsOdds*(p*Real.exp (L*t*(-2*(1+b)-t)) +(1-p)*Real.exp (L*t*(-2*(1+b+offset)-t))) := FrontierRL.Equivalence.profileExpansion
#print axioms FrontierRL.Equivalence.profileExpansion
example : ∀ (p b L : ℝ) (_ho : Real.exp (-(4*b)*L) = epsOdds), bellShape p b L b = p+epsOdds := FrontierRL.Equivalence.peakValue
#print axioms FrontierRL.Equivalence.peakValue
example : ∀ (L t a m : ℝ) (_hl : 0 ≤ L) (_hl' : L ≤ 5) (_ha : |a| ≤ m), |L*t*a| ≤ (5*m)*|t| := FrontierRL.Equivalence.exponentWindow
#print axioms FrontierRL.Equivalence.exponentWindow
example : ∀ (p b L t : ℝ) (_hp : 1/2 ≤ p) (_hp' : p ≤ 3/5) (_hb : 99999/100000 < b) (_hb' : b < 1) (_hl : 4 < L) (_hl' : L < 5) (_ho : Real.exp (-(4*b)*L) = epsOdds) (_hcen : p*(1-b) = epsOdds*(1+b+(1-p)*offset)) (_ht : |t| ≤ 1/5) (_hn : t ≠ 0), bellShape p b L (b+t) < p + epsOdds := FrontierRL.Equivalence.strictWindow
#print axioms FrontierRL.Equivalence.strictWindow
example : ∀ (x : ℝ) (_h : x ≤ -3), Real.exp x ≤ 1/19 := FrontierRL.Equivalence.remoteExp
#print axioms FrontierRL.Equivalence.remoteExp
example : ∀ (p b L z : ℝ) (_hp : 1/2 ≤ p) (_hp' : p ≤ 3/5) (_hb : 99999/100000 < b) (_hb' : b < 1) (_hl : 4 < L) (_hz : 0 ≤ z) (_hz' : z ≤ 4/5), bellShape p b L z < p + epsOdds := FrontierRL.Equivalence.outsideWindow
#print axioms FrontierRL.Equivalence.outsideWindow
example : ∀ (p b L z : ℝ) (_hp : 0 ≤ p) (_hp' : p ≤ 1) (_hl : 0 ≤ L) (_hz : 1 ≤ z), bellShape p b L z ≤ bellShape p b L 1 := FrontierRL.Equivalence.beyondPeak
#print axioms FrontierRL.Equivalence.beyondPeak
example : ∀ (p z : ℝ) (_hp : 1/2 ≤ p) (_hp' : p ≤ 3/5) (_hz : 0 ≤ z) (_hne : z ≠ tipped p), bellShape p (tipped p) (temp (tipped p)) z < p+epsOdds := FrontierRL.Equivalence.uniquePeak
#print axioms FrontierRL.Equivalence.uniquePeak
example : ∀ (x y b : ℝ) (_hb : 99999/100000 < b) (_hx : |x| ≤ 1-b) (_hy : |y-1/16| ≤ 1-b), 3/50 < y-x := FrontierRL.Equivalence.exposedChoice
#print axioms FrontierRL.Equivalence.exposedChoice
example : ∀ (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 < b) (_ne : a ≠ b), 0 < slackKL a b := FrontierRL.Equivalence.positiveSlack
#print axioms FrontierRL.Equivalence.positiveSlack
example : ∀ {I : Type} [Fintype I] (w q : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (_hq : ∀ i, 0 < q i) (_hn : ∑ i, w i = 1) (_hf : ∑ i, q i ≤ 1) (_h : ∑ i, w i * Real.log (w i / q i) ≤ 0), w = q := FrontierRL.Equivalence.divergenceRigidity
#print axioms FrontierRL.Equivalence.divergenceRigidity
example : 0 < flipProb ∧ flipProb < 1/2 := FrontierRL.Equivalence.flipSmall
#print axioms FrontierRL.Equivalence.flipSmall
example : ∀ (e : ℝ) (_h : 0 < e) (_h' : e < 1), Real.log (2*(1-e)) + e*Real.log (e/(1-e)) = Real.log 2 - Real.binEntropy e := FrontierRL.Equivalence.dualPrice
#print axioms FrontierRL.Equivalence.dualPrice
example : ∀ (s : ℝ) (_h : s*(1-flipProb)+(1-s)*flipProb = 1/2), s = 1/2 := FrontierRL.Equivalence.posteriorSum
#print axioms FrontierRL.Equivalence.posteriorSum
example : ∀ (p : ℝ), (1-flipProb)*(1-p) + flipProb*p = scrambled p := FrontierRL.Equivalence.observedSign
#print axioms FrontierRL.Equivalence.observedSign
example : ∀ (q : ℝ) (_hq : 0 < q) (_hq' : q < 1), Real.log 2 - Real.binEntropy q ≤ 4*(q-1/2)^2 := FrontierRL.Equivalence.priceUpper
#print axioms FrontierRL.Equivalence.priceUpper
example : ∀ (p : ℝ) (_h : 1/2 < p) (_h' : p ≤ 3/5), 0 < forcedGain p ∧ forcedGain p ≤ 2*(p-1/2)^2 := FrontierRL.Equivalence.positiveGain
#print axioms FrontierRL.Equivalence.positiveGain
example : forcedGain (1/2) = 0 := FrontierRL.Equivalence.limitGain
#print axioms FrontierRL.Equivalence.limitGain
example : ∀ (p : ℝ) (_h : 1/2 ≤ p) (_h' : p ≤ 3/5), 5/64 < rewardScale p ∧ rewardScale p ≤ 1/8 ∧ (rewardScale p)^2*rawBudget p = 1/4096 := FrontierRL.Equivalence.scaleWindow
#print axioms FrontierRL.Equivalence.scaleWindow
example : ∀ (G : ℝ) (_hG : 0 ≤ G), ∃ p : ℝ, 1/2 < p ∧ p ≤ 3/5 ∧ (rewardScale p)^2*rawBudget p = 1/4096 ∧ 0 < forcedGain p ∧ ∀ loss : ℝ, 3*rewardScale p/100 ≤ loss → G < loss^2 / forcedGain p := FrontierRL.Equivalence.everyCompressor
#print axioms FrontierRL.Equivalence.everyCompressor
example : ∀ (x : ℝ) (_hx : 0 < x) (_hx' : x < 1), HasDerivAt odds (-1 / (1-x) - x⁻¹) x := FrontierRL.Equivalence.oddsDerivative
#print axioms FrontierRL.Equivalence.oddsDerivative
example : ∀ (x : ℝ) (_hx : 0 < x) (_hx' : x < 1), HasDerivAt num (-2*(1-2*x)*odds x) x := FrontierRL.Equivalence.numDerivative
#print axioms FrontierRL.Equivalence.numDerivative
example : ∀ (x : ℝ) (_hx : 0 < x) (_hh : x ≤ 1/2), 0 ≤ odds x := FrontierRL.Equivalence.oddsNonneg
#print axioms FrontierRL.Equivalence.oddsNonneg
example : ∀ (x : ℝ) (_hx : 0 < x) (_hh : x ≤ 1/2), 0 ≤ num x := FrontierRL.Equivalence.numNonneg
#print axioms FrontierRL.Equivalence.numNonneg
example : ∀ (x : ℝ) (_hx : 0 < x) (_hh : x < 1/2), HasDerivAt slope (-num x / (x*(1-x)*(1-2*x)^2)) x := FrontierRL.Equivalence.slopeDerivative
#print axioms FrontierRL.Equivalence.slopeDerivative
example : AntitoneOn slope (Ioo 0 (1/2)) := FrontierRL.Equivalence.slopeAntitone
#print axioms FrontierRL.Equivalence.slopeAntitone
example : ∀ (e x : ℝ) (_hx : 0 < x) (_hh : x < 1/2), HasDerivAt (tangent e) ((slope x - slope e)*(1-2*x)) x := FrontierRL.Equivalence.tangentDerivative
#print axioms FrontierRL.Equivalence.tangentDerivative
example : ∀ (e x : ℝ) (_he : 0 < e) (_he' : e < 1/2) (_hx : 0 ≤ x) (_hh : x ≤ 1/2), tangent e x ≤ tangent e e := FrontierRL.Equivalence.lowerHalfTangent
#print axioms FrontierRL.Equivalence.lowerHalfTangent
example : ∀ (e x : ℝ) (_he : 0 < e) (_he' : e < 1/2) (_hx : 0 ≤ x) (_hx' : x ≤ 1), Real.binEntropy x ≤ Real.binEntropy e + slope e * (x*(1-x)-e*(1-e)) := FrontierRL.Equivalence.entropySupport
#print axioms FrontierRL.Equivalence.entropySupport
example : ∀ (x y : ℝ), mse x y = x*(1-x) + (x-y)^2 := FrontierRL.Equivalence.mseResidual
#print axioms FrontierRL.Equivalence.mseResidual
example : ∀ (e x y : ℝ) (_he : 0 < e) (_he' : e < 1/2) (_hx : 0 ≤ x) (_hx' : x ≤ 1), Real.binEntropy x ≤ Real.binEntropy e + slope e * (mse x y - e*(1-e)) := FrontierRL.Equivalence.conditionalEntropy
#print axioms FrontierRL.Equivalence.conditionalEntropy
example : ∀ {I : Type} [Fintype I] (w x y : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (_hw' : ∑ i, w i = 1) (_hx : ∀ i, 0 ≤ x i) (_hx' : ∀ i, x i ≤ 1) (e : ℝ) (_he : 0 < e) (_he' : e < 1/2) (_hd : ∑ i, w i * mse (x i) (y i) ≤ e*(1-e)), Real.log 2 - Real.binEntropy e ≤ Real.log 2 - ∑ i, w i * Real.binEntropy (x i) := FrontierRL.Equivalence.rateMinimum
#print axioms FrontierRL.Equivalence.rateMinimum
example : ∀ (e : ℝ), (mse e e + mse (1-e) (1-e))/2 = e*(1-e) ∧ (Real.binEntropy e + Real.binEntropy (1-e))/2 = Real.binEntropy e := FrontierRL.Equivalence.reverseChannel
#print axioms FrontierRL.Equivalence.reverseChannel
example : ∀ (e : ℝ) (_he : e < 1/2), 0 < Real.log 2 - Real.binEntropy e := FrontierRL.Equivalence.fairRatePositive
#print axioms FrontierRL.Equivalence.fairRatePositive
example : ∀ (x e : ℝ) (_hx : 0 ≤ x) (_hx' : x ≤ 1/2) (_he : 0 ≤ e), 0 ≤ e*x/(1-x) ∧ e*x/(1-x) ≤ e := FrontierRL.Equivalence.adjusted
#print axioms FrontierRL.Equivalence.adjusted
example : ∀ (x e : ℝ) (_hx : 0 ≤ x) (_hx' : x ≤ 1/2) (_he : 0 ≤ e) (_he' : e < 1/2) (c s a : Bool), 0 ≤ pay x e c s a ∧ pay x e c s a ≤ 1 := FrontierRL.Equivalence.admissible
#print axioms FrontierRL.Equivalence.admissible
example : ∀ (x e : ℝ) (_he : e < 1/2) (c a : Bool) (_ha : a ≠ c), pay x e c true a < pay x e c true c := FrontierRL.Equivalence.greedyAtVisit
#print axioms FrontierRL.Equivalence.greedyAtVisit
example : ∀ (x e : ℝ) (_hx : x < 1) (c : Bool), cont x e c = 1/2 := FrontierRL.Equivalence.continuation
#print axioms FrontierRL.Equivalence.continuation
example : ∀ (p x : ℝ) (b : Bool), optimalQ p 0 b = optimalQ x 0 b := FrontierRL.Equivalence.exactTables
#print axioms FrontierRL.Equivalence.exactTables
example : ∀ (p x : ℝ) (b c : Bool) (_h : optimalQ p 0 b = optimalQ x 0 c), b = c := FrontierRL.Equivalence.bitNecessary
#print axioms FrontierRL.Equivalence.bitNecessary
example : ∀ (p x e : ℝ) (_hp : p < 1) (_hx : x < 1) (b c h a : Bool), (optimalQ p 0 b h true a - optimalQ x e c h true a)^2 = if b = c then (e/2)^2 else ((1-e)/2)^2 := FrontierRL.Equivalence.visitError
#print axioms FrontierRL.Equivalence.visitError
example : ∀ (p x e : ℝ) (_hp : p < 1) (_hx : 0 ≤ x) (_hx' : x ≤ 1/2) (_he : 0 ≤ e) (b c h a : Bool), (optimalQ p 0 b h false a - optimalQ x e c h false a)^2 ≤ (e/2)^2 := FrontierRL.Equivalence.startError
#print axioms FrontierRL.Equivalence.startError
example : ∀ (e : ℝ), (1-e)*(e/2)^2+e*((1-e)/2)^2 = e*(1-e)/4 := FrontierRL.Equivalence.expectedDistortion
#print axioms FrontierRL.Equivalence.expectedDistortion
example : ∀ (x e : ℝ) (c a : Bool), twoReturn x e c c - twoReturn x e c a = if a = c then 0 else x*(1-2*e)/2 := FrontierRL.Equivalence.lossAtVisit
#print axioms FrontierRL.Equivalence.lossAtVisit
example : ∀ (x e : ℝ) (c : Bool), ((twoReturn x e c c - twoReturn x e c false) + (twoReturn x e c c - twoReturn x e c true))/2 = risk x e := FrontierRL.Equivalence.independentRisk
#print axioms FrontierRL.Equivalence.independentRisk
example : ∀ (t : ℝ), (1-t)*risk t 0 + t*risk (1/2) 0 = reach t / 4 := FrontierRL.Equivalence.trueRisk
#print axioms FrontierRL.Equivalence.trueRisk
example : ∀ (a b : Bool), pay (1/2) 0 b true a = 1/2 ↔ b = a := FrontierRL.Equivalence.revealingVisit
#print axioms FrontierRL.Equivalence.revealingVisit
example : ∀ (q e : ℝ), Real.log 2 - ((1-q)*Real.log 2 + q*((Real.binEntropy e+Real.binEntropy (1-e))/2)) = gain q e := FrontierRL.Equivalence.conditionalGain
#print axioms FrontierRL.Equivalence.conditionalGain
example : ∀ (t : ℝ) (_ht : 0 < t) (_ht' : t < 1/2), t < reach t ∧ reach t < 2*t ∧ reach t < 1/2 := FrontierRL.Equivalence.positiveReach
#print axioms FrontierRL.Equivalence.positiveReach
example : ∀ (t : ℝ) (_ht : 0 < t) (_ht' : t < 1/2), risk t 0 < (1-t)*risk t 0 + t*risk (1/2) 0 := FrontierRL.Equivalence.smallerRepresentative
#print axioms FrontierRL.Equivalence.smallerRepresentative
example : ∀ (e G : ℝ) (_he : e < 1/2) (_hG : 0 ≤ G), ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ 0 < gain (reach t) e ∧ G * gain (reach t) e < (risk (1/2) e)^2 := FrontierRL.Equivalence.noUniformRatio
#print axioms FrontierRL.Equivalence.noUniformRatio
example : ∀ (q : ℝ), gain q 0 = q * Real.log 2 := FrontierRL.Equivalence.zeroDistortionAcquisition
#print axioms FrontierRL.Equivalence.zeroDistortionAcquisition
example : let e := (1:ℝ)/1024; let q := (1:ℝ)/2; let x := (1:ℝ)/64; let d := e*(1-e)/4; let G := (risk x e)^2 / gain q e; 0 < gain q e ∧ 0 < G ∧ (risk x e)^2 = G * gain q e ∧ Real.sqrt (G * rate e) + 6*Real.sqrt d < risk q 0 ∧ risk x e + 6*Real.sqrt d < risk q 0 := FrontierRL.Equivalence.positiveBudgetFailure
#print axioms FrontierRL.Equivalence.positiveBudgetFailure
example : 1/2 * (0:ℝ) + 1/2 * max ((1-3/4 : ℝ)^2) ((1-1/2 : ℝ)^2) = 1/8 := FrontierRL.Equivalence.exAnteFeasible
#print axioms FrontierRL.Equivalence.exAnteFeasible
example : ∀ (y : ℝ), 1/8 < mse (1/2) y := FrontierRL.Equivalence.branchInfeasible
#print axioms FrontierRL.Equivalence.branchInfeasible
example : ∀ {I : Type} [Fintype I] (x : EuclideanSpace ℝ I), ∑ i, (x i)^2 = ‖x‖^2 := FrontierRL.Equivalence.sqCoordinates
#print axioms FrontierRL.Equivalence.sqCoordinates
example : ∀ {I J : Type} [Fintype I] [Fintype J] (V : Submodule ℝ (EuclideanSpace ℝ I)) (b : OrthonormalBasis J ℝ V) (x : V) (i : I), ∑ j, b.repr x j * (b j).val i = x.val i := FrontierRL.Equivalence.traceExpansion
#print axioms FrontierRL.Equivalence.traceExpansion
example : ∀ {I J : Type} [Fintype I] [Fintype J] (V : Submodule ℝ (EuclideanSpace ℝ I)) (_b : OrthonormalBasis J ℝ V) (x : I → V), (∑ i, (x i).val i)^2 ≤ (Fintype.card J : ℝ) * ∑ i, ∑ k, ((x i).val k)^2 := FrontierRL.Equivalence.traceCauchy
#print axioms FrontierRL.Equivalence.traceCauchy
example : ∀ {I : Type} [Fintype I] (V : Submodule ℝ (EuclideanSpace ℝ I)) (x : I → EuclideanSpace ℝ I) (_hx : ∀ i, x i ∈ V), (∑ i, x i i)^2 ≤ (Module.finrank ℝ V : ℝ) * ∑ i, ∑ k, (x i k)^2 := FrontierRL.Equivalence.traceDimension
#print axioms FrontierRL.Equivalence.traceDimension
example : ∀ {I : Type} [Fintype I] (w : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (M : I → I → ℝ) (V : Submodule ℝ (EuclideanSpace ℝ I)) (_hv : ∀ j, WithLp.toLp 2 (fun i => Real.sqrt (w i) * M i j) ∈ V), (∑ i, w i * M i i)^2 ≤ (Module.finrank ℝ V : ℝ) * ∑ j, ∑ i, w j * w i * (M i j)^2 := FrontierRL.Equivalence.traceWeighted
#print axioms FrontierRL.Equivalence.traceWeighted
example : ∀ (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_hab : 0 < x → 0 < y), (Real.sqrt x - Real.sqrt y)^2 ≤ klTerm x y + y - x := FrontierRL.Equivalence.rootContrast
#print axioms FrontierRL.Equivalence.rootContrast
example : ∀ (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y), (Real.sqrt x + Real.sqrt y)^2 ≤ 2*(x+y) := FrontierRL.Equivalence.rootSum
#print axioms FrontierRL.Equivalence.rootSum
example : ∀ {I : Type} [Fintype I] (p q : I → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i) (_h : ∀ i, 0 < p i → 0 < q i) (_hp' : ∑ i, p i = 1) (_hq' : ∑ i, q i = 1), ∑ i, (Real.sqrt (p i)-Real.sqrt (q i))^2 ≤ ∑ i, klTerm (p i) (q i) := FrontierRL.Equivalence.rootBound
#print axioms FrontierRL.Equivalence.rootBound
example : ∀ {I : Type} [Fintype I] (p q f : I → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i) (_hp' : ∑ i, p i = 1) (_hq' : ∑ i, q i = 1) (B : ℝ) (_hf : ∀ i, 0 ≤ f i ∧ f i ≤ B), ∑ i, ((Real.sqrt (p i)+Real.sqrt (q i))*(f i-B/2))^2 ≤ B^2 := FrontierRL.Equivalence.rootMoment
#print axioms FrontierRL.Equivalence.rootMoment
example : ∀ {I : Type} [Fintype I] (p q f : I → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i) (_h : ∀ i, 0 < p i → 0 < q i) (_hp' : ∑ i, p i = 1) (_hq' : ∑ i, q i = 1) (B : ℝ) (_hf : ∀ i, 0 ≤ f i ∧ f i ≤ B), (∑ i, p i * f i - ∑ i, q i * f i)^2 ≤ (∑ i, klTerm (p i) (q i)) * B^2 := FrontierRL.Equivalence.expectationContrast
#print axioms FrontierRL.Equivalence.expectationContrast
example : ∀ {I : Type} [Fintype I] (w : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (M D : I → I → ℝ) (B : ℝ) (V : Submodule ℝ (EuclideanSpace ℝ I)) (_hv : ∀ j, WithLp.toLp 2 (fun i => Real.sqrt (w i) * M i j) ∈ V) (_h : ∀ i j, (M i j)^2 ≤ D i j * B^2), (∑ i, w i * M i i)^2 ≤ (Module.finrank ℝ V : ℝ) * (∑ j, ∑ i, w j * w i * D i j) * B^2 := FrontierRL.Equivalence.labelRatio
#print axioms FrontierRL.Equivalence.labelRatio
example : ∀ (r v G trueV loss x y H : ℝ) (_he : trueV-v ≤ x) (_hg : G ≤ 2*H*(x+y)) (_hl : loss = v-r-G), trueV-r ≤ loss + (2*H+1)*x + 2*H*y := FrontierRL.Equivalence.anchorCorrection
#print axioms FrontierRL.Equivalence.anchorCorrection
example : ∀ (bestU chosenU bestM chosenM error : ℝ) (_hs : chosenM = bestM) (_ha : |bestM - bestU| ≤ error) (_hb : |chosenU - chosenM| ≤ error), bestU-chosenU ≤ 2*error := FrontierRL.Equivalence.missedGreedyGap
#print axioms FrontierRL.Equivalence.missedGreedyGap
example : ∀ {I J : Type} [Fintype I] [Fintype J] (x : J → EuclideanSpace ℝ I), Module.finrank ℝ (Submodule.span ℝ (Set.range x)) ≤ Fintype.card J := FrontierRL.Equivalence.featureDimension
#print axioms FrontierRL.Equivalence.featureDimension
example : ∀ {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (x : J → I → ℝ) (y : J → I → ℝ) (j : I), WithLp.toLp 2 (fun i => Real.sqrt (w i) * ∑ k, x k i * y k j) ∈ Submodule.span ℝ (Set.range (fun k => (WithLp.toLp 2 (fun i => Real.sqrt (w i)*x k i) : EuclideanSpace ℝ I))) := FrontierRL.Equivalence.featureFactor
#print axioms FrontierRL.Equivalence.featureFactor
example : ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (w : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (p : I → I → L → ℝ) (q : I → L → ℝ) (f : I → L → ℝ) (_hp : ∀ i j l, 0 ≤ p i j l) (_hq : ∀ j l, 0 ≤ q j l) (_h : ∀ i j l, 0 < p i j l → 0 < q j l) (_hp' : ∀ i j, ∑ l, p i j l = 1) (_hq' : ∀ j, ∑ l, q j l = 1) (B : ℝ) (_hf : ∀ i l, 0 ≤ f i l ∧ f i l ≤ B) (x y : J → I → ℝ) (_hrep : ∀ i j, (∑ k, x k i * y k j) = (∑ l, p i j l * f i l) - ∑ l, q j l * f i l), (∑ i, w i * ∑ k, x k i * y k i)^2 ≤ (Fintype.card J : ℝ) * (∑ j, ∑ i, w j * w i * ∑ l, klTerm (p i j l) (q j l)) * B^2 := FrontierRL.Equivalence.finiteInformationRatio
#print axioms FrontierRL.Equivalence.finiteInformationRatio
example : ∀ {T : Type} [Fintype T] (realV proxyV expectedReturn : ℝ) (valueError : ℝ) (gap occupancy : T → ℝ) (m : ℝ) (_hs : realV - proxyV ≤ valueError) (_h : ∀ t, gap t ≤ m) (_ho : ∀ t, 0 ≤ occupancy t), realV - expectedReturn ≤ (proxyV - expectedReturn - ∑ t, gap t*occupancy t) + valueError + m*(∑ t, occupancy t) := FrontierRL.Equivalence.occupancyAlgebra
#print axioms FrontierRL.Equivalence.occupancyAlgebra
example : ∀ (v v' q q' d : ℝ) (_hv : |v-v'| ≤ d) (_hq : |q-q'| ≤ d), |(v-q)-(v'-q')| ≤ 2*d := FrontierRL.Equivalence.gapPerturbation
#print axioms FrontierRL.Equivalence.gapPerturbation
example : ∀ (v v' q q' r : ℝ) (_h : |q-q'| ≤ r), |(v - (v-q)) - (v' - (v'-q'))| ≤ r := FrontierRL.Equivalence.initialCancellation
#print axioms FrontierRL.Equivalence.initialCancellation
example : ∀ {I : Type} [Fintype I] (w x : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (_hw' : ∑ i, w i = 1), (∑ i, w i*x i)^2 ≤ ∑ i, w i*(x i)^2 := FrontierRL.Equivalence.weightedSquare
#print axioms FrontierRL.Equivalence.weightedSquare
example : ∀ {I : Type} [Fintype I] (x y : I → ℝ) (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hx : ∑ i, (x i)^2 ≤ a^2) (_hy : ∑ i, (y i)^2 ≤ b^2), ∑ i, (x i + y i)^2 ≤ (a+b)^2 := FrontierRL.Equivalence.triangleSquare
#print axioms FrontierRL.Equivalence.triangleSquare
example : ∀ {I : Type} [Fintype I] (x : I → ℝ) (m : ℝ) (_h : ∑ i, (x i)^2 ≤ m), (∑ i, x i)^2 ≤ Fintype.card I * m := FrontierRL.Equivalence.unweightedBudget
#print axioms FrontierRL.Equivalence.unweightedBudget
example : ∀ (n : ℕ) (V gained : ℕ → ℝ) (_h : ∀ k < n, gained k = V k - V (k+1)) (_hn : 0 ≤ V n), ∑ k ∈ Finset.range n, gained k ≤ V 0 := FrontierRL.Equivalence.informationBudget
#print axioms FrontierRL.Equivalence.informationBudget
example : ∀ {I : Type} [Fintype I] (reg info first second : I → ℝ) (X Y Z r d f : ℝ) (_hx : 0 ≤ X) (_hy : 0 ≤ Y) (_hz : 0 ≤ Z) (_b : ∀ i, reg i ≤ X * info i + Y * first i + Z * second i) (_hi : ∑ i, (info i)^2 ≤ r) (_hf : ∑ i, (first i)^2 ≤ d) (_hs : ∑ i, (second i)^2 ≤ f), ∑ i, reg i ≤ X * Real.sqrt (Fintype.card I * r) + Y * Real.sqrt (Fintype.card I * d) + Z * Real.sqrt (Fintype.card I * f) := FrontierRL.Equivalence.adaptiveBudget
#print axioms FrontierRL.Equivalence.adaptiveBudget
example : ∀ {S : Type} [Fintype S] (P : Row S) (v : S → ℝ) (c : ℝ) (_h : ∀ i, v i ≤ c), avg P v ≤ c := FrontierRL.Equivalence.avgUpper
#print axioms FrontierRL.Equivalence.avgUpper
example : ∀ {S : Type} [Fintype S] (P : Row S) (v : S → ℝ) (c : ℝ) (_h : ∀ i, c ≤ v i), c ≤ avg P v := FrontierRL.Equivalence.avgLower
#print axioms FrontierRL.Equivalence.avgLower
example : ∀ {S : Type} [Fintype S] (P : Row S) (v u : S → ℝ), avg P (fun i => v i - u i) = avg P v - avg P u := FrontierRL.Equivalence.avgSub
#print axioms FrontierRL.Equivalence.avgSub
example : ∀ {S : Type} [Fintype S] (P : Row S) (v u : S → ℝ) (r : ℝ) (_h : ∀ i, |v i - u i| ≤ r), |avg P v - avg P u| ≤ r := FrontierRL.Equivalence.avgApprox
#print axioms FrontierRL.Equivalence.avgApprox
example : ∀ (c x y r : ℝ) (_h : |x-y| ≤ r), |min c x - min c y| ≤ r := FrontierRL.Equivalence.truncatedLipschitz
#print axioms FrontierRL.Equivalence.truncatedLipschitz
example : ∀ {S : Type} [Fintype S] (P : S → Row S) (g : S → ℝ) (r c : ℝ) (hr : 0 ≤ r) (_hr' : r < 1), ContractingWith ⟨r,hr⟩ (cap P g r c) := FrontierRL.Equivalence.capContract
#print axioms FrontierRL.Equivalence.capContract
example : ∀ {S : Type} [Fintype S] (P : S → Row S) (g : S → ℝ) (r c : ℝ) (_hr : 0 ≤ r) (_hr' : r < 1) (_hc : 0 < c) (_hg : ∀ s, 0 ≤ g s), ∃ d : S → ℝ, (∀ s, d s = min c (g s + r * avg (P s) d)) ∧ ∀ s, 0 ≤ d s ∧ d s ≤ c := FrontierRL.Equivalence.capSolution
#print axioms FrontierRL.Equivalence.capSolution
example : ∀ (g a b c d : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hb' : b < c) (_hd : d = min c (g+a)), ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ d = blend p (g+a) b ∧ p*g ≤ c ∧ (p = 1 ∨ d = c) := FrontierRL.Equivalence.chooseWeight
#print axioms FrontierRL.Equivalence.chooseWeight
example : ∀ {S : Type} [Fintype S] (P B : S → Row S) (g : S → ℝ) (r c : ℝ) (_hr : 0 ≤ r) (_hr' : r < 1) (_hc : 0 < c) (_hg : ∀ s, 0 ≤ g s), ∃ d p : S → ℝ, ∀ s, 0 ≤ d s ∧ d s ≤ c ∧ 0 < p s ∧ p s ≤ 1 ∧ d s = blend (p s) (g s + r * avg (P s) d) (r * avg (B s) d) ∧ p s * g s ≤ c ∧ (p s = 1 ∨ d s = c) := FrontierRL.Equivalence.columnPolicy
#print axioms FrontierRL.Equivalence.columnPolicy
example : ∀ (p V b a q u r : ℝ), V - blend p (a+r*q) (b+r*u) = blend p (V-a) (V-b) - r * blend p q u := FrontierRL.Equivalence.mixTranslation
#print axioms FrontierRL.Equivalence.mixTranslation
example : ∀ {S : Type} [Fintype S] (P : Row S) (reward r : ℝ) (v d : S → ℝ), bell P reward r (fun i => v i - d i) = bell P reward r v - r * avg P d := FrontierRL.Equivalence.lossIdentity
#print axioms FrontierRL.Equivalence.lossIdentity
example : ∀ {S : Type} [Fintype S] (P : Row S) (reward r η : ℝ) (v d u : S → ℝ) (s : S) (_hr : 0 ≤ r) (_hu : u s = bell P reward r u) (_hd : ∀ i, |v i - d i - u i| ≤ η), |v s - bell P reward r v - (d s - r * avg P d)| ≤ (1+r)*η := FrontierRL.Equivalence.perturbedValue
#print axioms FrontierRL.Equivalence.perturbedValue
example : ∀ (p g d u a b c r E : ℝ) (_hp : 0 < p) (_hp' : p ≤ 1) (_hg : 0 ≤ g) (_hr : 0 ≤ r) (_hr' : r < 1) (_hc : 0 < c) (_he : 0 ≤ E) (_hscale : 4*E ≤ (1-r)*c) (_hd : 0 ≤ d) (_hu : u ≤ c) (_hpay : p*g ≤ c) (_hor : p = 1 ∨ d = c) (_hb : b ≤ E) (_ht : |blend p a b - (d-r*u)| ≤ E), -(r*c+E) ≤ a ∧ (g ≤ c ∨ (1-r)*g/2 ≤ a) := FrontierRL.Equivalence.capSeparation
#print axioms FrontierRL.Equivalence.capSeparation
example : ∀ (g a r η c B : ℝ) (_hr : r < 1) (_hsep : g ≤ c ∨ (1-r)*g/2 ≤ a) (_hgreedy : a ≤ η+r*B), g ≤ max c (2*(η+r*B)/(1-r)) := FrontierRL.Equivalence.selectedGap
#print axioms FrontierRL.Equivalence.selectedGap
example : ∀ {S : Type} [Fintype S] (v : S → ℝ) (P : S → Row S) (r C : ℝ) (_hr : 0 ≤ r) (_hr' : r < 1) (_h : ∀ s, v s ≤ C+r*avg (P s) v) (s : S), v s ≤ C/(1-r) := FrontierRL.Equivalence.displacementUpper
#print axioms FrontierRL.Equivalence.displacementUpper
example : ∀ {S : Type} [Fintype S] (g a e u : S → ℝ) (P Q : S → Row S) (r c E η : ℝ) (_hr : 0 ≤ r) (_hr' : r < 1) (_hsep : ∀ i, -(r*c+E) ≤ a i ∧ (g i ≤ c ∨ (1-r)*g i/2 ≤ a i)) (_hbase : ∀ i, -η ≤ e i) (_hsur : ∀ i, e i = -a i + r*avg (P i) e) (_htrue : ∀ i, u i = g i + r*avg (Q i) u) (s : S), u s ≤ max c (2*(η+r*((r*c+E)/(1-r)))/(1-r))/(1-r) := FrontierRL.Equivalence.menuTransfer
#print axioms FrontierRL.Equivalence.menuTransfer
example : ∀ {A J : Type} [Fintype A] [Fintype J] (T : J → Row A) (_h : Fintype.card J < Fintype.card A), ∃ f : A → ℝ, (∀ j, avg (T j) f = 0) ∧ f ≠ 0 := FrontierRL.Equivalence.testKernel
#print axioms FrontierRL.Equivalence.testKernel
example : ∀ {A J : Type} [Fintype A] (T : J → Row A) (j : J) (v : A → ℝ) (_hn : avg (T j) v = 0) (x y z : A) (_hx : ∀ a, v x ≤ v a) (_hy : ∀ a, v a ≤ v y), 0 ≤ v y ∧ v x ≤ 0 ∧ |v z| ≤ v y-v x := FrontierRL.Equivalence.oscillation
#print axioms FrontierRL.Equivalence.oscillation
example : ∀ {A J : Type} [Fintype A] (T : J → Row A) (v : A → ℝ) (_h : ∀ j, avg (T j) v = 0) (a : A) (_hm : ∀ i, |v i| ≤ 1) (b c : A) (_hosc : 1 ≤ v c - v b), ∃ f : A → ℝ, (∀ j, avg (T j) f = 0) ∧ (∀ i, |f i| ≤ 1) ∧ ∃ i, 1/2 ≤ f i - f a := FrontierRL.Equivalence.signedDirection
#print axioms FrontierRL.Equivalence.signedDirection
example : ∀ {A J : Type} [Fintype A] [Fintype J] (T : J → Row A) (_j : J) (a : A) (_h : Fintype.card J < Fintype.card A), ∃ f : A → ℝ, (∀ k, avg (T k) f = 0) ∧ (∀ i, |f i| ≤ 1) ∧ ∃ i, 1/2 ≤ f i - f a := FrontierRL.Equivalence.hiddenDirection
#print axioms FrontierRL.Equivalence.hiddenDirection
example : ∀ {A J : Type} [Fintype A] [Fintype J] (T : J → Row A) (_j : J) (a : A) (_h : Fintype.card J < Fintype.card A) (b : A → ℝ) (_hb : ∀ i, 1/2 ≤ b i ∧ b i ≤ 3/5), ∃ u : A → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ (∀ k, avg (T k) u = avg (T k) b) ∧ ∃ i, 1/10 ≤ u i - u a := FrontierRL.Equivalence.hiddenReversal
#print axioms FrontierRL.Equivalence.hiddenReversal
example : ∀ {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] (T : I → Row A), ∑ w : I → A, wordMass T w = 1 := FrontierRL.Equivalence.wordNormalization
#print axioms FrontierRL.Equivalence.wordNormalization
example : ∀ {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [Nonempty A] [DecidableEq I] (T : J → I → Row A) (V η : ℝ) (_hv : 0 ≤ V) (_h : V * Fintype.card J ≤ η * Fintype.card A ^ Fintype.card I), ∃ w : I → A, ∀ j, V * wordMass (T j) w ≤ η := FrontierRL.Equivalence.missedWord
#print axioms FrontierRL.Equivalence.missedWord
example : ∀ {A I J : Type} [Fintype A] [Fintype I] [DecidableEq I] [Fintype J] (T : J → (I → A)) (_h : Fintype.card J < Fintype.card A ^ Fintype.card I), ∃ w : I → A, ∀ j, T j ≠ w := FrontierRL.Equivalence.absentPlan
#print axioms FrontierRL.Equivalence.absentPlan
example : ∀ (adv x r p : ℝ) (_hr : 0 ≤ r) (_hr' : r < 1) (_hp : 0 ≤ p) (_hp' : p ≤ 1) (_h : x = adv + r*p*x), (0 < x ↔ 0 < adv) ∧ (1-r)*|x| ≤ |adv| ∧ |adv| ≤ |x| := FrontierRL.Equivalence.singleChange
#print axioms FrontierRL.Equivalence.singleChange
example : ∀ (gain ρ u r η : ℝ) (_hr : 0 ≤ r) (_hr' : r < 1) (_he : 0 ≤ η) (_hs : 0 ≤ ρ) (_hs' : ρ ≤ 1) (_hest : u ≤ η) (_h : gain = (1-r*ρ)*u), gain ≤ η := FrontierRL.Equivalence.residualFromDeviations
#print axioms FrontierRL.Equivalence.residualFromDeviations
example : ∀ (F step r errors n : ℝ) (_hn : 0 < n) (_hstep : (1-r)*F ≤ n*step+n*errors), F - step ≤ (1-(1-r)/n)*F+errors := FrontierRL.Equivalence.geometricDecrease
#print axioms FrontierRL.Equivalence.geometricDecrease
example : ∀ (γ η x : ℝ) (_hγ : γ < 1) (_hη : 0 ≤ η) (_hx : 0 ≤ x) (_hx' : x ≤ 1), let d := min (2*(1-γ)*η) 1; 0 ≤ d ∧ d ≤ 1 ∧ |(d*x-d/2)/(1-γ)| ≤ η ∧ d/(1-γ) = min (2*η) (1/(1-γ)) := FrontierRL.Equivalence.precisionThreshold
#print axioms FrontierRL.Equivalence.precisionThreshold

end FrontierRL.Equivalence

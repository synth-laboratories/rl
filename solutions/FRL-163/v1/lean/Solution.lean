import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Proper
noncomputable section

/- A proper policy from noisy action labels. All sums in this file are
   finite. The labels can be whole vectors, one per trajectory. -/

def defect {X : Type} [Fintype X] (p q : X → ℝ) :=
  (∑ x, (Real.sqrt (p x) - Real.sqrt (q x))^2) / 2

def loss {X : Type} [Fintype X] (p f : X → ℝ) := ∑ x, p x * f x

theorem rootRatio (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * Real.sqrt (q/p) = Real.sqrt p * Real.sqrt q := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    simp
  rw [Real.sqrt_div hq]
  have a : 0 < Real.sqrt p := Real.sqrt_pos.mpr h
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

theorem rootAffinity {Y : Type} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp' : ∑ i, p i = 1) (hq' : ∑ i, q i = 1) :
    ∑ i, p i * Real.sqrt (q i / p i) = 1 - defect p q := by
  have one (i : Y) : (Real.sqrt (p i) - Real.sqrt (q i))^2 =
      p i + q i - 2*(p i * Real.sqrt (q i / p i)) := by
    rw [rootRatio _ _ (hp i) (hq i),sub_sq,Real.sq_sqrt (hp i),Real.sq_sqrt (hq i)]
    ring
  unfold defect
  simp_rw [one]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hp',hq']
  ring

theorem rootRound {X Y : Type} [Fintype X] [Fintype Y]
    (u : X → ℝ) (p q : X → Y → ℝ) (hu : ∑ x, u x = 1)
    (hp : ∀ x i, 0 ≤ p x i) (hq : ∀ x i, 0 ≤ q x i)
    (hp' : ∀ x, ∑ i, p x i = 1) (hq' : ∀ x, ∑ i, q x i = 1) :
    ∑ x, u x * (∑ i, p x i * Real.sqrt (q x i / p x i)) =
      1 - loss u (fun x => defect (p x) (q x)) := by
  have h (x : X) := rootAffinity _ _ (hp x) (hq x) (hp' x) (hq' x)
  simp_rw [h,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,hu]
  rfl

theorem penalizedStep (g : ℝ) : Real.exp g * (1-g) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-g)) (Real.exp_pos g).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith

theorem capitalUpdate {Y : Type} [Fintype Y] (p r : Y → ℝ)
    (g M : ℝ) (hM : 0 ≤ M) (hg : ∑ i, p i * r i = 1-g) :
    ∑ i, p i * (M * r i * Real.exp g) ≤ M := by
  have h (i : Y) : p i * (M * r i * Real.exp g) =
      (M * Real.exp g)*(p i*r i) := by ring
  simp_rw [h]
  rw [← Finset.mul_sum,hg,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (penalizedStep g) hM).trans (by simp)

theorem posteriorStep {I Y : Type} [Fintype I] [Fintype Y] (p : Y → ℝ)
    (r : I → Y → ℝ) (w g : I → ℝ) (hw : ∑ i, w i = 1)
    (hg : ∀ i, ∑ y, p y * r i y = 1-g i) :
    ∑ y, p y * (∑ i, w i * r i y) = 1 - loss w g := by
  simp_rw [Finset.mul_sum, show ∀ i y, p y * (w i * r i y) = w i * (p y * r i y)
    from fun i y => by ring]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hg,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,hw]
  rfl

/- A finite maximal inequality. Condition only on histories before a crossing. -/
def retained (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) : Prop := ∀ j ≤ t, z j < limit

def stopped (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) : ℝ := by
  classical
  exact if retained limit z t then z t else limit

def live (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) (v : ℝ) : ℝ := by
  classical
  exact if retained limit z t then v else 0

theorem stepOnPath (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) :
    stopped limit z (t+1) - stopped limit z t ≤
    live limit z t (z (t+1)) - live limit z t (z t) := by
  classical
  by_cases ht : retained limit z t
  · by_cases h : retained limit z (t+1)
    · simp [live, stopped, ht, h]
    have ge : limit ≤ z (t+1) := by
      by_contra! lo
      apply h
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with he|h'
      · rwa [he]
      exact ht j (Nat.le_of_lt_succ h')
    simp [live, stopped, ht, h, ge]
  · have h : ¬retained limit z (t+1) :=
      fun hn => ht fun j hj => hn j (hj.trans (Nat.le_succ _))
    simp [live, stopped, ht, h]

theorem stepInMean {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (limit : ℝ) (z : Ω → ℕ → ℝ) (t : ℕ)
    (h : (∑ a, p a * live limit (z a) t (z a (t+1))) ≤
      ∑ a, p a * live limit (z a) t (z a t)) :
    (∑ a, p a * stopped limit (z a) (t+1)) ≤ ∑ a, p a * stopped limit (z a) t := by
  have s := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (stepOnPath limit (z i) t) (hp i))
  simp only [mul_sub,Finset.sum_sub_distrib] at s
  linarith

theorem stoppedBound {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (limit : ℝ) (z : Ω → ℕ → ℝ)
    (hinit : ∀ a, z a 0 = 1)
    (h : ∀ t, (∑ a, p a * live limit (z a) t (z a (t+1))) ≤
      ∑ a, p a * live limit (z a) t (z a t)) (n : ℕ) :
    ∑ a, p a * stopped limit (z a) n ≤ 1 := by
  classical
  induction n with
  | zero =>
    conv_rhs => rw [← hn]
    apply Finset.sum_le_sum
    intro a _
    have a1 : stopped limit (z a) 0 ≤ 1 := by
      by_cases h1 : 1 < limit
      · have he : retained limit (z a) 0 := by simp [retained, hinit,h1]
        simp [stopped,he,hinit]
      · have he : ¬retained limit (z a) 0 := fun hg => h1 (by simpa [hinit] using hg 0 le_rfl)
        simpa [stopped,he] using le_of_not_gt h1
    exact (mul_le_mul_of_nonneg_left a1 (hp a)).trans (by simp)
  | succ n ih => exact (stepInMean p hp limit z n (h n)).trans ih

def crossed (limit : ℝ) (z : ℕ → ℝ) (t : ℕ) : ℝ := by
  classical
  exact if retained limit z t then 0 else 1

theorem crossingProbability {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hn : ∑ a, p a = 1) (limit : ℝ) (hl : 0 < limit) (z : Ω → ℕ → ℝ)
    (hz : ∀ a t, 0 ≤ z a t) (hinit : ∀ a, z a 0 = 1)
    (h : ∀ t, (∑ a, p a * live limit (z a) t (z a (t+1))) ≤
      ∑ a, p a * live limit (z a) t (z a t)) (n : ℕ) :
    ∑ a, p a * crossed limit (z a) n ≤ 1 / limit := by
  classical
  rw [le_div_iff₀ hl, Finset.sum_mul]
  refine le_trans ?_ (stoppedBound p hp hn limit z hinit h n)
  apply Finset.sum_le_sum
  intro a _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp a)
  by_cases e : retained limit (z a) n <;> simp [crossed, stopped, e, hz]

/- Conversion of evidence on learner paths to evidence on expert paths.
   Young's inequality with ratio 22 is close to the best scalar choice. -/
theorem changeDensity (p q f : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : 0 ≤ f) (hf' : f ≤ 1) :
    p*f ≤ 23*(q*f)+(23/22)*(Real.sqrt p - Real.sqrt q)^2 := by
  have d : p ≤ 23*q + (23/22)*(Real.sqrt p - Real.sqrt q)^2 := by
    nlinarith [sq_nonneg (Real.sqrt p - 23*Real.sqrt q),Real.sq_sqrt hp,Real.sq_sqrt hq]
  have h := mul_le_mul_of_nonneg_right d hf
  have g := mul_le_mul_of_nonneg_left hf' (sq_nonneg (Real.sqrt p-Real.sqrt q))
  linarith

theorem changePaths {X : Type} [Fintype X] (p q f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) :
    loss p f ≤ 23*loss q f + (23/11)*defect p q := by
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => changeDensity _ _ _ (hp i) (hq i) (hf i) (hf' i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at bound
  unfold loss defect
  linarith

theorem likelihoodConversion {X : Type} [Fintype X] (p q f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1)
    (risk R cost : ℝ) (hR : 0 ≤ R)
    (hExpert : risk ≤ (9/2)*loss p f)
    (hFreq : defect p q ≤ 240*R) (hLabels : loss q f ≤ R + cost) :
    risk ≤ 2362*R + (207/2)*cost := by
  linarith [changePaths p q f hp hq hf hf']

theorem splitEstimate {X I : Type} [Fintype X] [Fintype I]
    (p : X → ℝ) (q : I → X → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hq : ∀ i x, 0 ≤ q i x) (x : X) :
    (Real.sqrt (p x) - Real.sqrt (∑ i, w i * q i x))^2 ≤
      ∑ i, w i * (Real.sqrt (p x) - Real.sqrt (q i x))^2 := by
  let a := ∑ i, w i * Real.sqrt (q i x)
  let b := ∑ i, w i * q i x
  have b0 : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hq i x)
  have total : a^2 ≤ b := by
    have one (i : I) : w i * (Real.sqrt (q i x) - a)^2 =
        w i*q i x - (w i*Real.sqrt (q i x))*(2*a) + w i*a^2 := by
      rw [sub_sq,Real.sq_sqrt (hq i x)]
      ring
    have s := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => mul_nonneg (hw i) (sq_nonneg (Real.sqrt (q i x)-a)))
    simp_rw [one] at s
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.sum_mul,hn] at s
    change 0 ≤ b-a*(2*a)+1*a^2 at s
    linarith
  have a1 : a ≤ Real.sqrt b := by nlinarith [Real.sq_sqrt b0,Real.sqrt_nonneg b]
  have two (i : I) : w i * (Real.sqrt (p x) - Real.sqrt (q i x))^2 =
      w i*(Real.sqrt (p x))^2 - (w i*Real.sqrt (q i x))*(2*Real.sqrt (p x))
        + w i*q i x := by
    rw [sub_sq,Real.sq_sqrt (hq i x)]
    ring
  simp_rw [two]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hn,← Finset.sum_mul]
  change (Real.sqrt (p x)-Real.sqrt b)^2 ≤ 1*Real.sqrt (p x)^2-a*(2*Real.sqrt (p x))+b
  nlinarith [Real.sq_sqrt b0,mul_le_mul_of_nonneg_right a1 (Real.sqrt_nonneg (p x))]

theorem mixtureRisk {X I : Type} [Fintype X] [Fintype I]
    (p : X → ℝ) (q : I → X → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hq : ∀ i x, 0 ≤ q i x) :
    defect p (fun x => ∑ i, w i * q i x) ≤ ∑ i, w i * defect p (q i) := by
  have s := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => splitEstimate p q w hw hn hq x)
  rw [Finset.sum_comm (f := fun x i => w i * (Real.sqrt (p x) - Real.sqrt (q i x))^2)] at s
  simp_rw [← Finset.mul_sum] at s
  unfold defect
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right s (by norm_num)

/- Two supermartingales. The first controls the rollout law. The second
   controls every final mode and the mass of the remaining poor choices. -/
def normalizer {I : Type} [Fintype I] (r : I → ℝ) := ∑ i, r i

def tempered {I : Type} [Fintype I] (r : I → ℝ) (i : I) := r i / normalizer r

def account {I : Type} [Fintype I] (r g : I → ℝ) := ∑ i, r i * Real.exp (g i)

theorem unitMass {I : Type} [Fintype I] (r : I → ℝ)
    (h : 0 < normalizer r) : ∑ i, tempered r i = 1 := by
  unfold tempered
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ h.ne'

theorem accumulated {I : Type} [Fintype I] (r d : I → ℝ)
    (h : 0 < normalizer r) :
    normalizer (fun i => r i * d i) = normalizer r * loss (tempered r) d := by
  unfold loss
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold tempered
  field_simp

theorem individualBound {I : Type} [Fintype I] (r g : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (m : I) : r m * Real.exp (g m) ≤ account r g := by
  exact Finset.single_le_sum (f := fun i => r i * Real.exp (g i))
    (fun i _ => mul_nonneg (hr i) (Real.exp_pos _).le) (Finset.mem_univ m)

theorem recoverLog (p H A x : ℝ) (hp : 0 < p)
    (h1 : p ≤ H) (h2 : H*Real.exp x ≤ A) : x ≤ Real.log (A/p) := by
  have e : Real.exp x ≤ A/p := (le_div_iff₀ hp).mpr (by
    linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le])
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le e)).mpr e

theorem jointBudget {I : Type} [Fintype I] (r g : I → ℝ)
    (star m : I) (p A F : ℝ) (hp : 0 < p)
    (hr : ∀ i, 0 ≤ r i) (hs : r star = p) (hm : ∀ i, r i ≤ r m)
    (ha : account r g ≤ A) (hb : normalizer r * Real.exp F ≤ A) :
    g m ≤ Real.log (A/p) ∧ F ≤ Real.log (A/p) := by
  have hp' : p ≤ normalizer r := hs ▸
    Finset.single_le_sum (f := r) (fun i _ => hr i) (Finset.mem_univ star)
  exact ⟨recoverLog p _ _ _ hp (hs ▸ hm star)
    ((individualBound _ _ hr m).trans ha),recoverLog _ _ _ _ hp hp' hb⟩

theorem lastMass {I : Type} [Fintype I] (r g : I → ℝ)
    (hs : 0 < normalizer r) (hr : ∀ i, 0 ≤ r i) (p A x : ℝ) (hp : 0 < p)
    (ht : p ≤ normalizer r) (ha : account r g ≤ A) (bad : Finset I)
    (hb : ∀ i ∈ bad, x ≤ g i) :
    ∑ i ∈ bad, tempered r i ≤ A/(p*Real.exp x) := by
  have e : 0 < p*Real.exp x := mul_pos hp (Real.exp_pos _)
  rw [le_div_iff₀ e,Finset.sum_mul]
  refine le_trans ?_ ha
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
    (f := fun i => r i * Real.exp (g i)) (fun i _ _ => mul_nonneg (hr i) (Real.exp_pos _).le))
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← mul_assoc]
  have h : tempered r i * p ≤ r i := by
    have a := mul_le_mul_of_nonneg_left ht (div_nonneg (hr i) hs.le)
    rwa [div_mul_cancel₀ _ hs.ne'] at a
  exact mul_le_mul h (Real.exp_le_exp.mpr (hb i hi)) (Real.exp_pos _).le (hr i)

theorem nearMode {I : Type} [Fintype I] (r g : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (m : I) (p A b : ℝ) (hp : 0 < p)
    (h : p ≤ r m * Real.exp b) (ha : account r g ≤ A) :
    g m ≤ Real.log (A/p) + b := by
  have s : (r m * Real.exp b)*Real.exp (g m-b) ≤ A := by
    rw [mul_assoc,← Real.exp_add,add_sub_cancel]
    exact (individualBound _ _ hr m).trans ha
  exact sub_le_iff_le_add.mp (recoverLog _ _ _ _ hp h s)

theorem deployMode {I X : Type} [Fintype I] [Fintype X]
    (r g : I → ℝ) (star m : I) (mass A F n L : ℝ)
    (hmass : 0 < mass) (hn : 0 < n) (hL : 0 ≤ L)
    (hr : ∀ i, 0 ≤ r i) (hs : r star = mass) (hm : ∀ i, r i ≤ r m)
    (ha : account r g ≤ A) (hb : normalizer r * Real.exp F ≤ A)
    (p q f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1)
    (risk : ℝ) (hExpert : risk ≤ (9/2)*loss p f)
    (hFreq : defect p q ≤ 240*(L*(F/n))) (hLabels : loss q f ≤ L*(g m/n)) :
    risk ≤ 2362*(L*(Real.log (A/mass)/n)) := by
  obtain ⟨c,d⟩ := jointBudget r g star m mass A F hmass hr hs hm ha hb
  let R := L*(Real.log (A/mass)/n)
  have h1 : loss q f ≤ R := hLabels.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right c hn.le) hL)
  have hR : 0 ≤ R := le_trans (show 0 ≤ loss q f from Finset.sum_nonneg
    (fun x _ => mul_nonneg (hq x) (hf x))) h1
  have h2 : defect p q ≤ 240*R := hFreq.trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right d hn.le) hL)
      (by norm_num))
  simpa [R] using likelihoodConversion p q f hp hq hf hf' risk R 0 hR hExpert h2
    (by simpa using h1 : loss q f ≤ R + 0)

theorem liftNonlinear (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ y) :
    a*x+b*Real.sqrt x ≤ a*y+b*Real.sqrt y := by
  exact add_le_add (mul_le_mul_of_nonneg_left h ha)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hb)

theorem sumCross {I : Type} [Fintype I] (w l : I → ℝ) (e : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (cross : ∀ i j, l i ≤ 120 * (e i j + e j i)) :
    (∑ i, w i*l i) ≤ 240*∑ i, ∑ j, w i*w j*e i j := by
  have h (i j : I) :
      w i*l i*w j ≤ 120*(w i*w j*e i j + w j*w i*e j i) := by
    linarith [mul_le_mul_of_nonneg_left (cross i j) (mul_nonneg (hw i) (hw j))]
  have g := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j))
  have sw : (∑ i, ∑ j, w j*w i*e j i) = ∑ i, ∑ j, w i*w j*e i j :=
    Finset.sum_comm
  simp_rw [← Finset.mul_sum, hn,mul_one,Finset.sum_add_distrib] at g
  linarith

end

-- Target comparisons and dependency checks.
example : ∀ (p q : ℝ) (_hp : 0 ≤ p) (_hq : 0 ≤ q), p * Real.sqrt (q/p) = Real.sqrt p * Real.sqrt q := FrontierRL.Proper.rootRatio
#print axioms FrontierRL.Proper.rootRatio
example : ∀ {Y : Type} [Fintype Y] (p q : Y → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hq : ∀ i, 0 ≤ q i) (_hp' : ∑ i, p i = 1) (_hq' : ∑ i, q i = 1), ∑ i, p i * Real.sqrt (q i / p i) = 1 - defect p q := FrontierRL.Proper.rootAffinity
#print axioms FrontierRL.Proper.rootAffinity
example : ∀ {X Y : Type} [Fintype X] [Fintype Y] (u : X → ℝ) (p q : X → Y → ℝ) (_hu : ∑ x, u x = 1) (_hp : ∀ x i, 0 ≤ p x i) (_hq : ∀ x i, 0 ≤ q x i) (_hp' : ∀ x, ∑ i, p x i = 1) (_hq' : ∀ x, ∑ i, q x i = 1), ∑ x, u x * (∑ i, p x i * Real.sqrt (q x i / p x i)) = 1 - loss u (fun x => defect (p x) (q x)) := FrontierRL.Proper.rootRound
#print axioms FrontierRL.Proper.rootRound
example : ∀ (g : ℝ), Real.exp g * (1-g) ≤ 1 := FrontierRL.Proper.penalizedStep
#print axioms FrontierRL.Proper.penalizedStep
example : ∀ {Y : Type} [Fintype Y] (p r : Y → ℝ) (g M : ℝ) (_hM : 0 ≤ M) (_hg : ∑ i, p i * r i = 1-g), ∑ i, p i * (M * r i * Real.exp g) ≤ M := FrontierRL.Proper.capitalUpdate
#print axioms FrontierRL.Proper.capitalUpdate
example : ∀ {I Y : Type} [Fintype I] [Fintype Y] (p : Y → ℝ) (r : I → Y → ℝ) (w g : I → ℝ) (_hw : ∑ i, w i = 1) (_hg : ∀ i, ∑ y, p y * r i y = 1-g i), ∑ y, p y * (∑ i, w i * r i y) = 1 - loss w g := FrontierRL.Proper.posteriorStep
#print axioms FrontierRL.Proper.posteriorStep
example : ∀ (limit : ℝ) (z : ℕ → ℝ) (t : ℕ), stopped limit z (t+1) - stopped limit z t ≤ live limit z t (z (t+1)) - live limit z t (z t) := FrontierRL.Proper.stepOnPath
#print axioms FrontierRL.Proper.stepOnPath
example : ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (_hp : ∀ a, 0 ≤ p a) (limit : ℝ) (z : Ω → ℕ → ℝ) (t : ℕ) (_h : (∑ a, p a * live limit (z a) t (z a (t+1))) ≤ ∑ a, p a * live limit (z a) t (z a t)), (∑ a, p a * stopped limit (z a) (t+1)) ≤ ∑ a, p a * stopped limit (z a) t := FrontierRL.Proper.stepInMean
#print axioms FrontierRL.Proper.stepInMean
example : ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (_hp : ∀ a, 0 ≤ p a) (_hn : ∑ a, p a = 1) (limit : ℝ) (z : Ω → ℕ → ℝ) (_hinit : ∀ a, z a 0 = 1) (_h : ∀ t, (∑ a, p a * live limit (z a) t (z a (t+1))) ≤ ∑ a, p a * live limit (z a) t (z a t)) (n : ℕ), ∑ a, p a * stopped limit (z a) n ≤ 1 := FrontierRL.Proper.stoppedBound
#print axioms FrontierRL.Proper.stoppedBound
example : ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (_hp : ∀ a, 0 ≤ p a) (_hn : ∑ a, p a = 1) (limit : ℝ) (_hl : 0 < limit) (z : Ω → ℕ → ℝ) (_hz : ∀ a t, 0 ≤ z a t) (_hinit : ∀ a, z a 0 = 1) (_h : ∀ t, (∑ a, p a * live limit (z a) t (z a (t+1))) ≤ ∑ a, p a * live limit (z a) t (z a t)) (n : ℕ), ∑ a, p a * crossed limit (z a) n ≤ 1 / limit := FrontierRL.Proper.crossingProbability
#print axioms FrontierRL.Proper.crossingProbability
example : ∀ (p q f : ℝ) (_hp : 0 ≤ p) (_hq : 0 ≤ q) (_hf : 0 ≤ f) (_hf' : f ≤ 1), p*f ≤ 23*(q*f)+(23/22)*(Real.sqrt p - Real.sqrt q)^2 := FrontierRL.Proper.changeDensity
#print axioms FrontierRL.Proper.changeDensity
example : ∀ {X : Type} [Fintype X] (p q f : X → ℝ) (_hp : ∀ x, 0 ≤ p x) (_hq : ∀ x, 0 ≤ q x) (_hf : ∀ x, 0 ≤ f x) (_hf' : ∀ x, f x ≤ 1), loss p f ≤ 23*loss q f + (23/11)*defect p q := FrontierRL.Proper.changePaths
#print axioms FrontierRL.Proper.changePaths
example : ∀ {X : Type} [Fintype X] (p q f : X → ℝ) (_hp : ∀ x, 0 ≤ p x) (_hq : ∀ x, 0 ≤ q x) (_hf : ∀ x, 0 ≤ f x) (_hf' : ∀ x, f x ≤ 1) (risk R cost : ℝ) (_hR : 0 ≤ R) (_hExpert : risk ≤ (9/2)*loss p f) (_hFreq : defect p q ≤ 240*R) (_hLabels : loss q f ≤ R + cost), risk ≤ 2362*R + (207/2)*cost := FrontierRL.Proper.likelihoodConversion
#print axioms FrontierRL.Proper.likelihoodConversion
example : ∀ {X I : Type} [Fintype X] [Fintype I] (p : X → ℝ) (q : I → X → ℝ) (w : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (_hn : ∑ i, w i = 1) (_hq : ∀ i x, 0 ≤ q i x) (x : X), (Real.sqrt (p x) - Real.sqrt (∑ i, w i * q i x))^2 ≤ ∑ i, w i * (Real.sqrt (p x) - Real.sqrt (q i x))^2 := FrontierRL.Proper.splitEstimate
#print axioms FrontierRL.Proper.splitEstimate
example : ∀ {X I : Type} [Fintype X] [Fintype I] (p : X → ℝ) (q : I → X → ℝ) (w : I → ℝ) (_hw : ∀ i, 0 ≤ w i) (_hn : ∑ i, w i = 1) (_hq : ∀ i x, 0 ≤ q i x), defect p (fun x => ∑ i, w i * q i x) ≤ ∑ i, w i * defect p (q i) := FrontierRL.Proper.mixtureRisk
#print axioms FrontierRL.Proper.mixtureRisk
example : ∀ {I : Type} [Fintype I] (r : I → ℝ) (_h : 0 < normalizer r), ∑ i, tempered r i = 1 := FrontierRL.Proper.unitMass
#print axioms FrontierRL.Proper.unitMass
example : ∀ {I : Type} [Fintype I] (r d : I → ℝ) (_h : 0 < normalizer r), normalizer (fun i => r i * d i) = normalizer r * loss (tempered r) d := FrontierRL.Proper.accumulated
#print axioms FrontierRL.Proper.accumulated
example : ∀ {I : Type} [Fintype I] (r g : I → ℝ) (_hr : ∀ i, 0 ≤ r i) (m : I), r m * Real.exp (g m) ≤ account r g := FrontierRL.Proper.individualBound
#print axioms FrontierRL.Proper.individualBound
example : ∀ (p H A x : ℝ) (_hp : 0 < p) (_h1 : p ≤ H) (_h2 : H*Real.exp x ≤ A), x ≤ Real.log (A/p) := FrontierRL.Proper.recoverLog
#print axioms FrontierRL.Proper.recoverLog
example : ∀ {I : Type} [Fintype I] (r g : I → ℝ) (star m : I) (p A F : ℝ) (_hp : 0 < p) (_hr : ∀ i, 0 ≤ r i) (_hs : r star = p) (_hm : ∀ i, r i ≤ r m) (_ha : account r g ≤ A) (_hb : normalizer r * Real.exp F ≤ A), g m ≤ Real.log (A/p) ∧ F ≤ Real.log (A/p) := FrontierRL.Proper.jointBudget
#print axioms FrontierRL.Proper.jointBudget
example : ∀ {I : Type} [Fintype I] (r g : I → ℝ) (_hs : 0 < normalizer r) (_hr : ∀ i, 0 ≤ r i) (p A x : ℝ) (_hp : 0 < p) (_ht : p ≤ normalizer r) (_ha : account r g ≤ A) (bad : Finset I) (_hb : ∀ i ∈ bad, x ≤ g i), ∑ i ∈ bad, tempered r i ≤ A/(p*Real.exp x) := FrontierRL.Proper.lastMass
#print axioms FrontierRL.Proper.lastMass
example : ∀ {I : Type} [Fintype I] (r g : I → ℝ) (_hr : ∀ i, 0 ≤ r i) (m : I) (p A b : ℝ) (_hp : 0 < p) (_h : p ≤ r m * Real.exp b) (_ha : account r g ≤ A), g m ≤ Real.log (A/p) + b := FrontierRL.Proper.nearMode
#print axioms FrontierRL.Proper.nearMode
example : ∀ {I X : Type} [Fintype I] [Fintype X] (r g : I → ℝ) (star m : I) (mass A F n L : ℝ) (_hmass : 0 < mass) (_hn : 0 < n) (_hL : 0 ≤ L) (_hr : ∀ i, 0 ≤ r i) (_hs : r star = mass) (_hm : ∀ i, r i ≤ r m) (_ha : account r g ≤ A) (_hb : normalizer r * Real.exp F ≤ A) (p q f : X → ℝ) (_hp : ∀ x, 0 ≤ p x) (_hq : ∀ x, 0 ≤ q x) (_hf : ∀ x, 0 ≤ f x) (_hf' : ∀ x, f x ≤ 1) (risk : ℝ) (_hExpert : risk ≤ (9/2)*loss p f) (_hFreq : defect p q ≤ 240*(L*(F/n))) (_hLabels : loss q f ≤ L*(g m/n)), risk ≤ 2362*(L*(Real.log (A/mass)/n)) := FrontierRL.Proper.deployMode
#print axioms FrontierRL.Proper.deployMode
example : ∀ (a b x y : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_h : x ≤ y), a*x+b*Real.sqrt x ≤ a*y+b*Real.sqrt y := FrontierRL.Proper.liftNonlinear
#print axioms FrontierRL.Proper.liftNonlinear
example : ∀ {I : Type} [Fintype I] (w l : I → ℝ) (e : I → I → ℝ) (_hw : ∀ i, 0 ≤ w i) (_hn : ∑ i, w i = 1) (_cross : ∀ i j, l i ≤ 120 * (e i j + e j i)), (∑ i, w i*l i) ≤ 240*∑ i, ∑ j, w i*w j*e i j := FrontierRL.Proper.sumCross
#print axioms FrontierRL.Proper.sumCross

end FrontierRL.Proper

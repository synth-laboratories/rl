import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

set_option autoImplicit false

namespace FrontierRL.MCE
open Finset Filter Topology

abbrev State (n : ℕ) := Fin (n + 1)
abbrev Act (m : ℕ) := Fin (m + 2)
abbrev Value (n : ℕ) := State n → ℝ
abbrev Policy (n m : ℕ) := State n → Act m → ℝ

structure MDP (n m : ℕ) where
  reward : State n → Act m → ℝ
  transition : State n → Act m → State n → ℝ

def legalModel {n m : ℕ} (model : MDP n m) : Prop :=
  ∀ s a, (∀ s', 0 ≤ model.transition s a s') ∧
    (∑ s', model.transition s a s') = 1

def legalPolicy {n m : ℕ} (p : Policy n m) : Prop :=
  ∀ s, (∀ a, 0 ≤ p s a) ∧ (∑ a, p s a) = 1

noncomputable def qValue {n m : ℕ} (model : MDP n m)
    (discount : ℝ) (v : Value n) (s : State n) (a : Act m) : ℝ :=
  model.reward s a + discount * ∑ s', model.transition s a s' * v s'

noncomputable def evaluate {n m : ℕ} (model : MDP n m)
    (discount : ℝ) (p : Policy n m) (v : Value n) (s : State n) : ℝ :=
  ∑ a, p s a * qValue model discount v s a

noncomputable def softmax {m : ℕ} (z : Act m → ℝ) (a : Act m) : ℝ :=
  Real.exp (z a) / ∑ b, Real.exp (z b)

def optimal {n m : ℕ} (model : MDP n m) (discount : ℝ) (v : Value n) : Prop :=
  ∀ s, (∀ a, qValue model discount v s a ≤ v s) ∧
    ∃ a, qValue model discount v s a = v s

-- All transition probabilities and weights are real. The reward table and each
-- logit vector are finite. Two or more actions, and a nonempty finite state space.
-- The exact discounted evaluation equation holds at every iteration, including 0.
-- The greedy choice may change arbitrarily between equal maximizers.
def sufficiency : Prop :=
  ∀ (n m : ℕ) (model : MDP n m) (discount : ℝ),
    legalModel model → 0 ≤ discount → discount < 1 →
    ∀ (z : ℕ → Policy n m) (v : ℕ → Value n)
      (weight : ℕ → State n → ℝ) (greedy : ℕ → State n → Act m),
      (∀ t s, 0 ≤ weight t s) →
      (∀ s B, ∃ N, B ≤ ∑ t ∈ range N, weight t s) →
      (∀ t s, v t s = evaluate model discount (fun s' => softmax (z t s')) (v t) s) →
      (∀ t s a, qValue model discount (v t) s a ≤
        qValue model discount (v t) s (greedy t s)) →
      (∀ t s a, z (t+1) s a = z t s a +
        (if a = greedy t s then weight t s * (1 - softmax (z t s) (greedy t s))
         else -(weight t s * (1 - softmax (z t s) (greedy t s)) / (m + 1 : ℝ)))) →
      ∃ star : Value n,
        optimal model discount star ∧
        (∀ other : Value n, optimal model discount other → other = star) ∧
        (∀ p : Policy n m, legalPolicy p → ∀ u : Value n,
          (∀ s, u s = evaluate model discount p u s) → ∀ s, u s ≤ star s) ∧
        (∀ s, Tendsto (fun t => v t s) atTop (𝓝 (star s))) ∧
        ∀ s a, Tendsto (fun t => qValue model discount (v t) s a) atTop
          (𝓝 (qValue model discount star s a))

end FrontierRL.MCE
namespace FrontierRL.MCE
open Finset Filter Topology

theorem averageBound {ι : Type} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (C : ℝ)
    (h : ∀ i, f i ≤ C) : ∑ i, p i * f i ≤ C := by
  calc
    ∑ i, p i * f i ≤ ∑ i, p i * C :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = C := by rw [← Finset.sum_mul, hsum, one_mul]

theorem averageShift {ι : Type} [Fintype ι] (p f g : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (C : ℝ)
    (h : ∀ i, f i ≤ g i + C) :
    ∑ i, p i * f i ≤ (∑ i, p i * g i) + C := by
  calc
    ∑ i, p i * f i ≤ ∑ i, p i * (g i + C) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = (∑ i, p i * g i) + C := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hsum, one_mul]

theorem qShift {n m : ℕ} (model : MDP n m) {discount : ℝ}
    (hmodel : legalModel model) (hd : 0 ≤ discount)
    (u v : Value n) (C : ℝ) (h : ∀ s, u s ≤ v s + C)
    (s : State n) (a : Act m) :
    qValue model discount u s a ≤ qValue model discount v s a + discount * C := by
  have hsum := averageShift (model.transition s a) u v
    (hmodel s a).1 (hmodel s a).2 C h
  have hm := mul_le_mul_of_nonneg_left hsum hd
  unfold qValue
  linarith

theorem evaluationShift {n m : ℕ} (model : MDP n m) {discount : ℝ}
    (hmodel : legalModel model) (hd : 0 ≤ discount) (p : Policy n m)
    (hp : legalPolicy p) (u v : Value n) (C : ℝ) (h : ∀ s, u s ≤ v s + C)
    (s : State n) :
    evaluate model discount p u s ≤ evaluate model discount p v s + discount * C := by
  exact averageShift (p s) (qValue model discount u s) (qValue model discount v s)
    (hp s).1 (hp s).2 (discount * C)
    (fun a => qShift model hmodel hd u v C h s a)

theorem comparison {n m : ℕ} (model : MDP n m) {discount : ℝ}
    (hmodel : legalModel model) (hd : 0 ≤ discount) (hd1 : discount < 1)
    (p : Policy n m) (hp : legalPolicy p) (u v : Value n)
    (hu : ∀ s, u s ≤ evaluate model discount p u s)
    (hv : ∀ s, evaluate model discount p v s ≤ v s) :
    ∀ s, u s ≤ v s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun s : State n => u s - v s) Finset.univ_nonempty
  let C := u i - v i
  have hdiff : ∀ s, u s ≤ v s + C := by
    intro s
    have := hi s (Finset.mem_univ s)
    dsimp [C]
    linarith
  have hstep := evaluationShift model hmodel hd p hp u v C hdiff i
  have hc : C ≤ discount * C := by
    dsimp [C] at *
    linarith [hu i, hv i]
  have hnon : C ≤ 0 := by nlinarith
  intro s
  linarith [hdiff s]

theorem denominatorPositive {m : ℕ} (z : Act m → ℝ) :
    0 < ∑ b, Real.exp (z b) := by
  apply Finset.sum_pos
  · intro i _
    exact Real.exp_pos _
  · exact Finset.univ_nonempty

theorem softmaxPositive {m : ℕ} (z : Act m → ℝ) (a : Act m) :
    0 < softmax z a := by
  exact div_pos (Real.exp_pos _) (denominatorPositive z)

theorem softmaxSum {m : ℕ} (z : Act m → ℝ) : ∑ a, softmax z a = 1 := by
  unfold softmax
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ (denominatorPositive z).ne']

theorem softmaxLeOne {m : ℕ} (z : Act m → ℝ) (a : Act m) :
    softmax z a ≤ 1 := by
  rw [← softmaxSum z]
  exact Finset.single_le_sum (fun i _ => (softmaxPositive z i).le) (Finset.mem_univ a)

theorem softmaxLegal {n m : ℕ} (z : Policy n m) :
    legalPolicy (fun s => softmax (z s)) := by
  intro s
  exact ⟨fun a => (softmaxPositive (z s) a).le, softmaxSum (z s)⟩

theorem softmaxShift {m : ℕ} (z : Act m → ℝ) (C : ℝ) (a : Act m) :
    softmax (fun b => z b + C) a = softmax z a := by
  unfold softmax
  simp_rw [Real.exp_add]
  rw [← Finset.sum_mul]
  field_simp [(Real.exp_pos C).ne']

theorem softmaxNonchosen {m : ℕ} (z z' : Act m → ℝ)
    (g : Act m) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ a, z' a = z a + if a = g then b else 0)
    (a : Act m) (ha : a ≠ g) : softmax z' a ≤ softmax z a := by
  have hmono : ∀ i, z i ≤ z' i := by
    intro i
    rw [h]
    split <;> linarith
  have hsum : (∑ i, Real.exp (z i)) ≤ ∑ i, Real.exp (z' i) :=
    Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (hmono i)
  have heq : z' a = z a := by simp [h, ha]
  unfold softmax
  rw [heq]
  exact (div_le_div_iff_of_pos_left (Real.exp_pos _) (denominatorPositive z')
    (denominatorPositive z)).2 hsum

theorem greedyImprovement {m : ℕ} (z z' q : Act m → ℝ)
    (g : Act m) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ a, z' a = z a + if a = g then b else 0)
    (hg : ∀ a, q a ≤ q g) :
    ∑ i, softmax z i * q i ≤ ∑ i, softmax z' i * q i := by
  have identity (x : Act m → ℝ) :
      (∑ i, softmax x i * (q g - q i)) = q g - ∑ i, softmax x i * q i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [softmaxSum, one_mul]
  have hmean : (∑ i, softmax z' i * (q g - q i)) ≤
      ∑ i, softmax z i * (q g - q i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = g
    · subst i
      simp
    · exact mul_le_mul_of_nonneg_right
        (softmaxNonchosen z z' g b hb h i hi) (sub_nonneg.mpr (hg i))
  rw [identity, identity] at hmean
  linarith

noncomputable def amount {m : ℕ} (z : ℕ → Act m → ℝ)
    (w : ℕ → ℝ) (g : ℕ → Act m) (t : ℕ) : ℝ :=
  w t * (1 - softmax (z t) (g t))

noncomputable def recentered {m : ℕ} (z : ℕ → Act m → ℝ)
    (w : ℕ → ℝ) (g : ℕ → Act m) (t : ℕ) (a : Act m) : ℝ :=
  z t a + ∑ i ∈ range t, amount z w g i / (m+1 : ℝ)

noncomputable def increase {m : ℕ} (z : ℕ → Act m → ℝ)
    (w : ℕ → ℝ) (g : ℕ → Act m) (t : ℕ) : ℝ :=
  amount z w g t + amount z w g t / (m+1 : ℝ)

theorem recenteredPolicy {m : ℕ} (z : ℕ → Act m → ℝ)
    (w : ℕ → ℝ) (g : ℕ → Act m) (t : ℕ) (a : Act m) :
    softmax (recentered z w g t) a = softmax (z t) a :=
  softmaxShift (z t) _ a

theorem recenteredStep {m : ℕ} (z : ℕ → Act m → ℝ)
    (w : ℕ → ℝ) (g : ℕ → Act m)
    (h : ∀ t a, z (t+1) a = z t a +
      (if a = g t then amount z w g t else -(amount z w g t / (m+1 : ℝ))))
    (t : ℕ) (a : Act m) :
    recentered z w g (t+1) a =
      recentered z w g t a + if a = g t then increase z w g t else 0 := by
  unfold recentered increase
  rw [Finset.sum_range_succ, h]
  split <;> ring

theorem increaseNonneg {m : ℕ} (z : ℕ → Act m → ℝ)
    (w : ℕ → ℝ) (g : ℕ → Act m) (hw : ∀ t, 0 ≤ w t) (t : ℕ) :
    0 ≤ increase z w g t := by
  have ha : 0 ≤ amount z w g t :=
    mul_nonneg (hw t) (sub_nonneg.mpr (softmaxLeOne (z t) (g t)))
  unfold increase
  positivity

end FrontierRL.MCE

namespace FrontierRL.MCE
open Finset Filter Topology

theorem softmaxPair {m : ℕ} (z : Act m → ℝ) (a g : Act m)
    (hne : a ≠ g) : softmax z a ≤ 1 - softmax z g := by
  have ha : a ∈ (Finset.univ : Finset (Act m)).erase g :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
  have hle := Finset.single_le_sum
    (fun i _ => (softmaxPositive z i).le) ha
  have hs := Finset.add_sum_erase (Finset.univ : Finset (Act m))
    (softmax z) (Finset.mem_univ g)
  rw [softmaxSum] at hs
  linarith

theorem vanishedAction {m : ℕ} (z : ℕ → Act m → ℝ)
    (w : ℕ → ℝ) (g : ℕ → Act m)
    (hw : ∀ t, 0 ≤ w t)
    (hdiv : ∀ B, ∃ N, B ≤ ∑ i ∈ range N, w i)
    (h : ∀ t a, z (t+1) a = z t a +
      (if a = g t then amount z w g t else -(amount z w g t / (m+1 : ℝ))))
    (a : Act m) (N : ℕ) (hnever : ∀ t ≥ N, a ≠ g t) :
    Tendsto (fun t => softmax (z t) a) atTop (𝓝 0) := by
  let y := recentered z w g
  let inc := increase z w g
  let D (t : ℕ) := ∑ i, Real.exp (y t i)
  let S (t : ℕ) := ∑ i, y t i
  let W (t : ℕ) := ∑ i ∈ range t, w i
  have hstep (t : ℕ) (b : Act m) :
      y (t+1) b = y t b + if b = g t then inc t else 0 :=
    recenteredStep z w g h t b
  have hpolicy (t : ℕ) (b : Act m) : softmax (y t) b = softmax (z t) b :=
    recenteredPolicy z w g t b
  have hmono (b : Act m) : Monotone (fun t => y t b) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [hstep]
    have hi : 0 ≤ inc t := increaseNonneg z w g hw t
    split <;> linarith
  have hdmono : Monotone D := by
    intro i j hij
    exact Finset.sum_le_sum fun b _ => Real.exp_le_exp.mpr (hmono b hij)
  have hwmono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro t
    dsimp [W]
    rw [Finset.sum_range_succ]
    linarith [hw t]
  have hssucc (t : ℕ) : S (t+1) = S t + inc t := by
    dsimp [S]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hfix (t : ℕ) (ht : N ≤ t) : y t a = y N a := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [hstep, if_neg (hnever i hi), add_zero, ih]
  have hpmono (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
      softmax (y j) a ≤ softmax (y i) a := by
    unfold softmax
    rw [hfix j (hi.trans hij), hfix i hi]
    exact (div_le_div_iff_of_pos_left (Real.exp_pos _)
      (denominatorPositive (y j)) (denominatorPositive (y i))).2 (hdmono hij)
  refine Metric.tendsto_atTop.mpr ?_
  intro eps heps
  let U : ℝ := ∑ _b : Act m, Real.exp (y N a) / eps
  obtain ⟨J, hJ⟩ := hdiv (W N + (U - S N + 1) / eps)
  refine ⟨max N J, ?_⟩
  intro t ht
  have htN : N ≤ t := (le_max_left N J).trans ht
  have htJ : J ≤ t := (le_max_right N J).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (softmaxPositive (z t) a).le, ← hpolicy]
  by_contra! hbad
  have hinc (i : ℕ) (hi : N ≤ i) (hit : i ≤ t) : eps * w i ≤ inc i := by
    have hpa : eps ≤ softmax (z i) a := by
      rw [← hpolicy]
      exact hbad.trans (hpmono i t hi hit)
    have hp := softmaxPair (z i) a (g i) (hnever i hi)
    have hmul := mul_le_mul_of_nonneg_right (hpa.trans hp) (hw i)
    have ham : 0 ≤ amount z w g i :=
      mul_nonneg (hw i) (sub_nonneg.mpr (softmaxLeOne (z i) (g i)))
    have hdec : 0 ≤ amount z w g i / (m+1 : ℝ) := by positivity
    unfold inc increase amount
    dsimp [amount] at hdec
    nlinarith only [hmul, hdec]
  have hlower (i : ℕ) (hi : N ≤ i) : i ≤ t → S N + eps * (W i - W N) ≤ S i := by
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      simp
    | succ j hj ih =>
      intro hjt
      have hjt' : j ≤ t := (Nat.le_succ j).trans hjt
      have hprev := ih hjt'
      have hnext := hinc j hj hjt'
      rw [hssucc]
      have hW : W (j+1) = W j + w j := Finset.sum_range_succ _ _
      rw [hW]
      linarith
  have hden : D t ≤ Real.exp (y N a) / eps := by
    have hpos : 0 < D t := denominatorPositive (y t)
    have hh : eps ≤ Real.exp (y N a) / D t := by
      simpa [softmax, D, hfix t htN] using hbad
    have hm := (le_div_iff₀ hpos).1 hh
    exact (le_div_iff₀ heps).2 (by linarith only [hm])
  have hupper : S t ≤ U := by
    apply Finset.sum_le_sum
    intro b _
    have hb : Real.exp (y t b) ≤ D t :=
      Finset.single_le_sum (fun i _ => (Real.exp_pos (y t i)).le) (Finset.mem_univ b)
    linarith [Real.add_one_le_exp (y t b)]
  have hJ' : W N + (U - S N + 1) / eps ≤ W t :=
    hJ.trans (hwmono htJ)
  have hprod := mul_le_mul_of_nonneg_left hJ' heps.le
  have hcancel : eps * ((U - S N + 1) / eps) = U - S N + 1 := by
    field_simp
  nlinarith only [hprod, hcancel, hlower t htN le_rfl, hupper]

end FrontierRL.MCE

namespace FrontierRL.MCE
open Finset Filter Topology

theorem optimalComparison {n m : ℕ} (model : MDP n m) {discount : ℝ}
    (hmodel : legalModel model) (hd : 0 ≤ discount) (hd1 : discount < 1)
    (u v : Value n) (hu : optimal model discount u) (hv : optimal model discount v) :
    ∀ s, u s ≤ v s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun s : State n => u s - v s) Finset.univ_nonempty
  let C := u i - v i
  have hdiff : ∀ s, u s ≤ v s + C := by
    intro s
    have := hi s (Finset.mem_univ s)
    dsimp [C]
    linarith
  obtain ⟨a, ha⟩ := (hu i).2
  have hstep := qShift model hmodel hd u v C hdiff i a
  have hc : C ≤ discount * C := by
    dsimp [C] at *
    linarith [ha, (hv i).1 a]
  have hnon : C ≤ 0 := by nlinarith
  intro s
  linarith [hdiff s]

theorem valueUpperBound {n m : ℕ} (model : MDP n m) {discount : ℝ}
    (hmodel : legalModel model) (hd : 0 ≤ discount) (hd1 : discount < 1) :
    ∃ C : ℝ, ∀ (p : Policy n m), legalPolicy p → ∀ (v : Value n),
      (∀ s, v s = evaluate model discount p v s) → ∀ s, v s ≤ C := by
  obtain ⟨pair, _, hpair⟩ := Finset.exists_max_image Finset.univ
    (fun p : State n × Act m => model.reward p.1 p.2) Finset.univ_nonempty
  let R := model.reward pair.1 pair.2
  let C := R / (1 - discount)
  let upper : Value n := fun _ => C
  have hpos : 0 < 1 - discount := sub_pos.mpr hd1
  have hC : C * (1 - discount) = R := div_mul_cancel₀ _ hpos.ne'
  refine ⟨C, ?_⟩
  intro p hp v heval
  have hupper : ∀ s, evaluate model discount p upper s ≤ upper s := by
    intro s
    apply averageBound (p s) (qValue model discount upper s) (hp s).1 (hp s).2
    intro a
    have hR : model.reward s a ≤ R := hpair (s,a) (Finset.mem_univ _)
    unfold qValue upper
    rw [← Finset.sum_mul, (hmodel s a).2, one_mul]
    nlinarith only [hR, hC]
  exact comparison model hmodel hd hd1 p hp v upper
    (fun s => (heval s).le) hupper

theorem qLimit {n m : ℕ} (model : MDP n m) (discount : ℝ)
    (v : ℕ → Value n) (star : Value n)
    (hv : ∀ s, Tendsto (fun t => v t s) atTop (𝓝 (star s)))
    (s : State n) (a : Act m) :
    Tendsto (fun t => qValue model discount (v t) s a) atTop
      (𝓝 (qValue model discount star s a)) := by
  have hs := tendsto_finset_sum (Finset.univ : Finset (State n))
    (fun s' _ => (hv s').const_mul (model.transition s a s'))
  exact (hs.const_mul discount).const_add (model.reward s a)

theorem checkedSufficiency : sufficiency := by
  intro n m model discount hmodel hd hd1 z v weight greedy hw hdiv heval hgreedy hupdate
  let p (t : ℕ) : Policy n m := fun s => softmax (z t s)
  have hp (t : ℕ) : legalPolicy (p t) := softmaxLegal (z t)
  have hmce (s : State n) :
      ∀ t a, z (t+1) s a = z t s a +
        (if a = greedy t s then
          amount (fun i => z i s) (fun i => weight i s) (fun i => greedy i s) t
         else -(amount (fun i => z i s) (fun i => weight i s)
            (fun i => greedy i s) t / (m+1 : ℝ))) := by
    intro t a
    exact hupdate t s a
  have himprove (t : ℕ) (s : State n) :
      v t s ≤ evaluate model discount (p (t+1)) (v t) s := by
    let zs := fun i => z i s
    let ws := fun i => weight i s
    let gs := fun i => greedy i s
    let y := recentered zs ws gs
    let inc := increase zs ws gs
    have hi : 0 ≤ inc t := increaseNonneg zs ws gs (fun i => hw i s) t
    have hstep (a : Act m) : y (t+1) a = y t a + if a = gs t then inc t else 0 :=
      recenteredStep zs ws gs (hmce s) t a
    have hmean := greedyImprovement (y t) (y (t+1)) (qValue model discount (v t) s)
      (gs t) (inc t) hi hstep (fun a => hgreedy t s a)
    have hpol (i : ℕ) (a : Act m) : softmax (y i) a = p i s a :=
      recenteredPolicy zs ws gs i a
    simp_rw [hpol] at hmean
    rw [heval t s]
    exact hmean
  have hmono (s : State n) : Monotone (fun t => v t s) := by
    apply monotone_nat_of_le_succ
    intro t
    exact comparison model hmodel hd hd1 (p (t+1)) (hp (t+1)) (v t) (v (t+1))
      (himprove t) (fun j => (heval (t+1) j).ge) s
  obtain ⟨C, hC⟩ := valueUpperBound model hmodel hd hd1
  let star : Value n := fun s => ⨆ t, v t s
  have hlim (s : State n) : Tendsto (fun t => v t s) atTop (𝓝 (star s)) := by
    apply tendsto_atTop_ciSup (hmono s)
    refine ⟨C, ?_⟩
    rintro x ⟨t, rfl⟩
    exact hC (p t) (hp t) (v t) (heval t) s
  have hqlim := qLimit model discount v star hlim
  have hopt : optimal model discount star := by
    intro s
    obtain ⟨a0, _, ha0⟩ := Finset.exists_max_image Finset.univ
      (qValue model discount star s) Finset.univ_nonempty
    let L := qValue model discount star s a0
    have hmax (a : Act m) : qValue model discount star s a ≤ L :=
      ha0 a (Finset.mem_univ a)
    have hvanish (a : Act m) (ha : qValue model discount star s a < L) :
        Tendsto (fun t => p t s a) atTop (𝓝 0) := by
      have hlt := (hqlim s a).eventually_lt (hqlim s a0) ha
      obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
      have hnever (t : ℕ) (ht : N ≤ t) : a ≠ greedy t s := by
        intro heq
        have hgre := hgreedy t s a0
        rw [← heq] at hgre
        exact (not_lt_of_ge hgre) (hN t ht)
      exact vanishedAction (fun t => z t s) (fun t => weight t s)
        (fun t => greedy t s) (fun t => hw t s) (hdiv s) (hmce s) a N hnever
    have hterm (a : Act m) :
        Tendsto (fun t => p t s a * (qValue model discount (v t) s a - L))
          atTop (𝓝 0) := by
      by_cases ha : qValue model discount star s a = L
      · have hl : Tendsto (fun t => qValue model discount (v t) s a) atTop (𝓝 L) := by
          rw [← ha]
          exact hqlim s a
        refine Metric.tendsto_atTop.mpr ?_
        intro eps heps
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl eps heps
        refine ⟨N, ?_⟩
        intro t ht
        have hdev := hN t ht
        rw [Real.dist_eq] at hdev
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ((hp t s).1 a)]
        have hle : p t s a * |qValue model discount (v t) s a - L| ≤
            1 * |qValue model discount (v t) s a - L| :=
          mul_le_mul_of_nonneg_right (softmaxLeOne (z t s) a) (abs_nonneg _)
        linarith
      · have hsmall := hvanish a (lt_of_le_of_ne (hmax a) ha)
        have hdiff := (hqlim s a).sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L))
        simpa only [zero_mul] using hsmall.mul hdiff
    have hsum := tendsto_finset_sum (Finset.univ : Finset (Act m))
      (fun a _ => hterm a)
    rw [Finset.sum_const_zero] at hsum
    have hdiff : Tendsto (fun t => v t s - L) atTop (𝓝 0) := by
      apply hsum.congr'
      apply Filter.Eventually.of_forall
      intro t
      change (∑ a, p t s a * (qValue model discount (v t) s a - L)) = v t s - L
      rw [heval t s]
      unfold evaluate
      change (∑ a, p t s a * (qValue model discount (v t) s a - L)) =
        (∑ a, p t s a * qValue model discount (v t) s a) - L
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [(hp t s).2, one_mul]
    have hlimdiff := (hlim s).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L))
    have hstar : star s = L := sub_eq_zero.mp (tendsto_nhds_unique hlimdiff hdiff)
    exact ⟨fun a => (hmax a).trans hstar.ge, ⟨a0, hstar.symm⟩⟩
  refine ⟨star, hopt, ?_, ?_, hlim, hqlim⟩
  · intro other hother
    funext s
    exact le_antisymm (optimalComparison model hmodel hd hd1 other star hother hopt s)
      (optimalComparison model hmodel hd hd1 star other hopt hother s)
  · intro policy hpolicy u hu
    have hupper (s : State n) : evaluate model discount policy star s ≤ star s :=
      averageBound (policy s) (qValue model discount star s)
        (hpolicy s).1 (hpolicy s).2 (star s) (hopt s).1
    exact comparison model hmodel hd hd1 policy hpolicy u star (fun s => (hu s).le) hupper

end FrontierRL.MCE

-- Public target comparisons and axiom reports.
example : FrontierRL.MCE.sufficiency := FrontierRL.MCE.checkedSufficiency
#print axioms FrontierRL.MCE.checkedSufficiency

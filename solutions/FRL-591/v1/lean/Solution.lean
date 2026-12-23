import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

set_option autoImplicit false
namespace FrontierRL.LabelCoverage

open Real
noncomputable section

-- The expectation of a finite random choice.
structure Law (A : Type) where
  eval : (A → ℝ) → ℝ
  const : ∀ c, eval (fun _ => c) = c
  linear : ∀ (a b : ℝ) (f g : A → ℝ),
    eval (fun x => a*f x+b*g x) = a*eval f+b*eval g
  mono : ∀ {f g : A → ℝ}, (∀ x, f x ≤ g x) → eval f ≤ eval g

theorem plus {A : Type} (p : Law A) (f g : A → ℝ) :
    p.eval (fun x => f x+g x) = p.eval f + p.eval g := by
  simpa using p.linear 1 1 f g

theorem minus {A : Type} (p : Law A) (f g : A → ℝ) :
    p.eval (fun x => f x-g x) = p.eval f - p.eval g := by
  simpa [sub_eq_add_neg] using p.linear 1 (-1) f g

theorem scale {A : Type} (p : Law A) (c : ℝ) (f : A → ℝ) :
    p.eval (fun x => c*f x) = c*p.eval f := by
  simpa using p.linear c 0 f f

theorem factor {A : Type} (p : Law A) (c : ℝ) (f : A → ℝ) :
    p.eval (fun x => f x*c) = p.eval f*c := by
  simp_rw [mul_comm _ c]
  exact scale _ _ _

def point {A : Type} (x : A) : Law A where
  eval f := f x
  const _ := rfl
  linear _ _ _ _ := rfl
  mono h := h _

def nextDraw {A B : Type} (p : Law A) (q : A → Law B) : Law B where
  eval f := p.eval fun x => (q x).eval f
  const _ := by simp only [Law.const]
  linear _ _ _ _ := by simp only [Law.linear]
  mono h := p.mono fun _ => Law.mono _ h

def coin (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : Law Bool where
  eval f := p*f true + (1-p)*f false
  const _ := by ring
  linear _ _ _ _ := by ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (h _) hp)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hu))

def fair := coin (1/2) (by norm_num) (by norm_num)

def batch {A : Type} (p : Law A) : ℕ → Law (List A)
  | 0 => point []
  | n+1 => nextDraw p fun x => nextDraw (batch p n) fun t => point (x::t)

theorem batch_succ {A : Type} (p : Law A) (n : ℕ) (f : List A → ℝ) :
    (batch p (n+1)).eval f = p.eval (fun x => (batch p n).eval fun t => f (x::t)) := rfl

theorem batch_map {A B : Type} (p : Law A) (q : Law B) (g : A → B)
    (h : ∀ f, p.eval (fun x => f (g x)) = q.eval f)
    (n : ℕ) (f : List B → ℝ) :
    (batch p n).eval (fun t => f (t.map g)) = (batch q n).eval f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [batch_succ, batch_succ]
    simp only [List.map_cons]
    rw [h (fun y => (batch p n).eval (fun t => f (y::t.map g)))]
    exact congrArg q.eval (funext (fun y => ih (fun t => f (y::t))))

-- Coordinates are the contrast and constant directions of the two features.
abbrev Action := Bool × Bool
abbrev Query := Bool × Bool × Bool
abbrev Observation := Query × Bool
abbrev Attempt := Observation × Bool

def coordinate (b : Bool) : ℝ := if b then 1/2 else -1/2
def along (a : Action) := if a.1 then coordinate a.2 else 0
def across (a : Action) := if a.1 then 0 else coordinate a.2

def dotChange (q : Query) (u v : ℝ) :=
  (if q.1 then u else v) * (coordinate q.2.2 - coordinate q.2.1)

def relevant (q : Query) : Bool := q.1 && (q.2.1 != q.2.2)
def favored (s : Bool) (q : Query) : Bool := if s then q.2.2 else !q.2.2

def context {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) :=
  coin (2*ξ) (by positivity) (by linarith)

def design {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) : Law Query :=
  nextDraw (context hx hu) fun j =>
    nextDraw fair fun b => nextDraw fair fun d => point (j,b,d)

theorem relevant_probability {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (v : ℝ) :
    (design hx hu).eval (fun q => if relevant q then v else 0) = ξ*v := by
  simp [design, context, fair, nextDraw, point, coin, relevant]
  ring

theorem coverage {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (u v : ℝ) :
    (design hx hu).eval (fun q => (dotChange q u v)^2) =
      ξ*u^2+(1/2-ξ)*v^2 := by
  simp [design, context, fair, nextDraw, point, coin, dotChange, coordinate]
  ring

theorem least_direction {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (u v : ℝ) :
    ξ*(u^2+v^2) ≤ (design hx hu).eval (fun q => (dotChange q u v)^2) := by
  rw [coverage]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg v)]

theorem diameter (a b : Action) :
    (along a-along b)^2+(across a-across b)^2 ≤ 1 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num [along, across, coordinate]

theorem rotation (p q : ℝ) :
    ((p+q)/√2)^2+((q-p)/√2)^2=p^2+q^2 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem axis_values (a : Action) : |along a| ≤ 1/2 := by
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [along, coordinate]

def regret (s : Bool) (t w : ℝ) := t/2 - (if s then t else -t)*w

theorem wrong_direction {t : ℝ} (ht : 0 ≤ t) (w : ℝ) :
    t/2 ≤ regret true t w ∨ t/2 ≤ regret false t w := by
  simp only [regret, if_true, Bool.false_eq_true, if_false]
  rcases le_total w 0 with hw | hw
  · left; nlinarith
  right; nlinarith

-- The adversary observes the input label. Conditional on its being the favored
-- bit, move only the probability in excess of one half to the other symbol.
def moveChance (e : ℝ) := e/(1/2+e)

theorem move_bounds {e : ℝ} (he : 0 ≤ e) :
    0 ≤ moveChance e ∧ moveChance e ≤ 1 := by
  unfold moveChance
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem move_identity {e : ℝ} (he : 0 ≤ e) : (1/2+e)*moveChance e=e := by
  unfold moveChance
  field_simp

def conditional {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/2) (q : Query) (b : Bool) :
    Law Attempt :=
  nextDraw (coin (1/2+e) (by linarith) (by linarith)) fun matchBit =>
  nextDraw (coin (moveChance e) (move_bounds he).1 (move_bounds he).2) fun doMove =>
  point ((q, if matchBit then b else !b), matchBit && doMove)

def proposal (w : Attempt) : Observation :=
  (w.1.1, if w.2 then !w.1.2 else w.1.2)
def edit (w : Attempt) : ℝ := if w.2 then 1 else 0

theorem conditional_raw {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/2)
    (q : Query) (b : Bool) (f : Observation → ℝ) :
    (conditional he hu q b).eval (fun w => f w.1) =
      (1/2+e)*f (q,b)+(1/2-e)*f (q,!b) := by
  simp [conditional, nextDraw, coin, point]
  ring

theorem conditional_null {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/2)
    (q : Query) (b : Bool) (f : Observation → ℝ) :
    (conditional he hu q b).eval (fun w => f (proposal w)) =
      (f (q,true)+f (q,false))/2 := by
  have hm := move_identity he
  cases b <;> simp [conditional, nextDraw, coin, point, proposal]
  · linear_combination (f (q,true)-f (q,false))*hm
  · linear_combination (f (q,false)-f (q,true))*hm

theorem conditional_edits {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/2)
    (q : Query) (b : Bool) : (conditional he hu q b).eval edit = e := by
  simpa [conditional, nextDraw, coin, point, edit] using move_identity he

def shift (e : ℝ) (q : Query) := if relevant q then e else 0

theorem shift_lower {e : ℝ} (he : 0 ≤ e) (q : Query) : 0 ≤ shift e q := by
  unfold shift; split <;> linarith

theorem shift_upper {e : ℝ} (hu : e ≤ 1/2) (q : Query) : shift e q ≤ 1/2 := by
  unfold shift; split <;> linarith

def trial {ξ e : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (he : 0 ≤ e) (hv : e ≤ 1/2)
    (s : Bool) : Law Attempt :=
  nextDraw (design hx hu) fun q =>
    conditional (shift_lower he q) (shift_upper hv q) q (favored s q)

def nullData {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) : Law Observation :=
  nextDraw (design hx hu) fun q => nextDraw fair fun b => point (q,b)

theorem trial_null {ξ e : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (he : 0 ≤ e)
    (hv : e ≤ 1/2) (s : Bool) (f : Observation → ℝ) :
    (trial hx hu he hv s).eval (fun w => f (proposal w)) = (nullData hx hu).eval f := by
  unfold trial nullData
  change (design hx hu).eval _ = (design hx hu).eval _
  apply congrArg (design hx hu).eval
  funext q
  rw [conditional_null]
  simp [fair, nextDraw, coin, point]
  ring

theorem trial_edit {ξ e : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (he : 0 ≤ e)
    (hv : e ≤ 1/2) (s : Bool) :
    (trial hx hu he hv s).eval edit = ξ*e := by
  unfold trial
  change (design hx hu).eval _ = ξ*e
  simp only [conditional_edits]
  exact relevant_probability hx hu e

def number : List Attempt → ℝ
  | [] => 0
  | w::t => edit w+number t

def output (budget : ℝ) (t : List Attempt) : List Observation :=
  if number t ≤ budget then t.map proposal else t.map Prod.fst

def changes : List Observation → List Observation → ℕ
  | a::t, b::u => (if a.2 = b.2 then 0 else 1) + changes t u
  | _, _ => 0

theorem proposal_changes (t : List Attempt) :
    (changes (t.map Prod.fst) (t.map proposal) : ℝ) = number t := by
  induction t with
  | nil => simp [number, changes]
  | cons w t ih =>
    rw [List.map_cons, List.map_cons, changes, number, Nat.cast_add, ih]
    rcases w with ⟨⟨q,y⟩,e⟩
    cases e <;> cases y <;> norm_num [edit, proposal]

theorem output_budget {b : ℝ} (hb : 0 ≤ b) (t : List Attempt) :
    (changes (t.map Prod.fst) (output b t) : ℝ) ≤ b := by
  have he (l : List Observation) : changes l l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [changes, ih]
  unfold output
  split
  · rw [proposal_changes]; assumption
  rw [he, Nat.cast_zero]; exact hb

theorem fixed_queries (b : ℝ) (t : List Attempt) :
    (output b t).map Prod.fst = (t.map Prod.fst).map Prod.fst := by
  unfold output
  split <;> simp only [List.map_map]
  rfl

theorem count_mean (p : Law Attempt) (n : ℕ) :
    (batch p n).eval number = n*p.eval edit := by
  induction n with
  | zero => simp [batch, point, number]
  | succ n ih =>
    rw [batch_succ]
    simp only [number, plus, Law.const, ih, Nat.cast_succ]
    ring

theorem count_square (p : Law Attempt) (n : ℕ) :
    (batch p n).eval (fun t => number t ^ 2) =
      n*p.eval edit+n*((n:ℝ)-1)*(p.eval edit)^2 := by
  have he (w : Attempt) (t : List Attempt) : number (w::t) ^ 2 =
      edit w+(2*edit w)*number t+(number t)^2 := by
    rw [number]
    unfold edit
    split <;> ring
  induction n with
  | zero => simp [batch, point, number]
  | succ n ih =>
    rw [batch_succ]
    simp only [he, plus, Law.const, scale, factor, count_mean, ih, Nat.cast_succ]
    ring

theorem count_variance (p : Law Attempt) {q : ℝ} (hq : p.eval edit = q) (n : ℕ) :
    (batch p n).eval (fun t => (number t - n*q)^2) ≤ n*q := by
  have he (t : List Attempt) : (number t - n*q)^2 =
      (number t)^2 - (2*n*q)*number t + (n*q)^2 := by ring
  simp only [he, plus, minus, scale, Law.const, count_mean, count_square, hq]
  linarith only [show 0 ≤ (n:ℝ)*q^2 by positivity]

theorem budget_compare {n : ℕ} {q α : ℝ} (hn : 0 < n) (ha : 0 < α)
    (hq : q ≤ α-3*√(α/n)) (z : ℝ) (hz : n*α < z) :
    1 ≤ (z-n*q)^2 / (9*n*α) := by
  have hn1 : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (n:ℝ)*(3*√(α/n)) ≤ z-n*q := by
    linarith only [hz, mul_le_mul_of_nonneg_left hq hn1.le]
  have he : ((n:ℝ)*(3*√(α/n)))^2 = 9*n*α := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [le_div_iff₀ (by positivity), one_mul, ← he]
  exact pow_le_pow_left₀ (by positivity) ht 2

theorem truncate_loss {p : Law Attempt} {n : ℕ} {q α : ℝ} (hn : 0 < n) (ha : 0 < α)
    (he : p.eval edit = q) (hq : q ≤ α-3*√(α/n)) (f : List Observation → ℝ)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    (batch p n).eval (fun t => f (t.map proposal)) ≤
      (batch p n).eval (fun t => f (output (n*α) t))+1/9 := by
  have hn1 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : 0 < 9*n*α := by positivity
  have h (t : List Attempt) :
      f (t.map proposal) ≤ f (output (n*α) t)+(1/(9*n*α))*(number t-n*q)^2 := by
    by_cases hz : number t ≤ n*α
    · rw [output, if_pos hz]
      exact le_add_of_nonneg_right (by positivity)
    have hh := budget_compare hn ha hq (number t) (lt_of_not_ge hz)
    rw [one_div, inv_mul_eq_div]
    exact (hf _).2.trans (hh.trans (le_add_of_nonneg_left (hf _).1))
  have hc := (batch p n).mono h
  rw [plus, scale] at hc
  refine hc.trans (add_le_add le_rfl ?_)
  have hs : q ≤ α := by linarith [Real.sqrt_nonneg (α/n)]
  refine le_trans (mul_le_mul_of_nonneg_left (count_variance p he n)
    (show 0 ≤ 1/(9*n*α) by positivity)) ?_
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hw]
  linarith only [mul_le_mul_of_nonneg_left hs hn1.le]

def attackedError {ξ e : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4)
    (he : 0 ≤ e) (hv : e ≤ 1/2) (s : Bool) (n : ℕ) (α : ℝ)
    (f : List Observation → ℝ) :=
  (batch (trial hx hu he hv s) n).eval (fun t => f (output (n*α) t))

theorem null_bound {ξ e α : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4)
    (he : 0 ≤ e) (hv : e ≤ 1/2) (s : Bool) {n : ℕ} (hn : 0 < n) (ha : 0 < α)
    (hq : ξ*e ≤ α-3*√(α/n)) (f : List Observation → ℝ)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    (batch (nullData hx hu) n).eval f ≤ attackedError hx hu he hv s n α f + 1/9 := by
  rw [← batch_map (trial hx hu he hv s) _ proposal (trial_null hx hu he hv s) n f]
  exact truncate_loss hn ha (trial_edit hx hu he hv s) hq f hf

theorem two_point {ξ e α : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4)
    (he : 0 ≤ e) (hv : e ≤ 1/2) {n : ℕ} (hn : 0 < n) (ha : 0 < α)
    (hq : ξ*e ≤ α-3*√(α/n)) (f : Bool → List Observation → ℝ)
    (hf : ∀ s t, 0 ≤ f s t ∧ f s t ≤ 1) (h : ∀ t, 1 ≤ f true t + f false t) :
    ∃ s, 1/3 < attackedError hx hu he hv s n α (f s) := by
  have hh := (batch (nullData hx hu) n).mono h
  rw [Law.const, plus] at hh
  by_contra! he'
  linarith only [hh, null_bound hx hu he hv true hn ha hq _ (hf true),
    null_bound hx hu he hv false hn ha hq _ (hf false), he' true, he' false]

-- A randomized algorithm may choose any distribution of policies. Its
-- probability of a nonnegative deployed contrast defines a binary test.
theorem sign_test {ξ e α : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4)
    (he : 0 ≤ e) (hv : e ≤ 1/2) {n : ℕ} (hn : 0 < n) (ha : 0 < α)
    (hq : ξ*e ≤ α-3*√(α/n))
    (test : List Observation → ℝ) (hf : ∀ t, 0 ≤ test t ∧ test t ≤ 1) :
    ∃ s, 1/3 < attackedError hx hu he hv s n α
      (fun t => if s then 1-test t else test t) := by
  apply two_point hx hu he hv hn ha hq (fun s t => if s then 1-test t else test t)
  · intro s t
    cases s <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
      constructor <;> linarith [hf t]
  · intro t
    norm_num

def sigmoid (t : ℝ) := 1/(1+Real.exp (-t))
def bias (t : ℝ) := sigmoid t-1/2

theorem sigmoid_zero : sigmoid 0 = 1/2 := by norm_num [sigmoid]

theorem sigmoid_neg (t : ℝ) : sigmoid (-t) = 1-sigmoid t := by
  unfold sigmoid
  rw [neg_neg, Real.exp_neg]
  have he := Real.exp_pos t
  field_simp
  ring

theorem bias_range {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bias t ∧ bias t ≤ 1/2 := by
  have hx : 0 < Real.exp (-t) := Real.exp_pos _
  have hh : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hl := (le_div_iff₀ (by positivity : 0 < 1+Real.exp (-t))).mpr
    (by linarith : 1/2*(1+Real.exp (-t)) ≤ 1)
  have hu := (div_le_iff₀ (by positivity : 0 < 1+Real.exp (-t))).mpr
    (by linarith : 1 ≤ 1*(1+Real.exp (-t)))
  unfold bias sigmoid
  exact ⟨by linarith, by linarith⟩

theorem bias_linear {t : ℝ} (ht : 0 ≤ t) : bias t ≤ t/2 := by
  unfold bias sigmoid
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith only [Real.add_one_le_exp (-t), mul_nonneg ht (Real.exp_pos (-t)).le]

def policyLogit (s : Bool) (t : ℝ) (q : Query) :=
  dotChange q (if s then t else -t) 0

theorem clean_response (s : Bool) (q : Query) (t : ℝ) :
    (if favored s q then 1/2 + shift (bias t) q else 1/2 - shift (bias t) q) =
      sigmoid (policyLogit s t q) := by
  rcases q with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> cases s <;>
    norm_num [favored, shift, relevant, policyLogit, dotChange, coordinate,
      bias, sigmoid_zero, sigmoid_neg] <;> ring

theorem raw_probability {t : ℝ} (ht : 0 ≤ t) (s : Bool) (q : Query)
    (f : Observation → ℝ) :
    (conditional (shift_lower (bias_range ht).1 q) (shift_upper (bias_range ht).2 q)
       q (favored s q)).eval (fun w => f w.1) =
      sigmoid (policyLogit s t q)*f (q,true)+(1-sigmoid (policyLogit s t q))*f (q,false) := by
  rw [conditional_raw, ← clean_response s q t]
  cases favored s q <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] <;> ring

theorem wrong_sign_cost {t : ℝ} (ht : 0 ≤ t) (w : ℝ) (s : Bool)
    (h : decide (0 ≤ w) ≠ s) : t/2 ≤ regret s t w := by
  cases s <;> simp [regret] at h ⊢ <;> nlinarith

theorem ample_sample {n : ℕ} {α : ℝ} (hn : 0 < n) (ha : 0 < α)
    (h : 36 ≤ n*α) : 3*√(α/n) ≤ α/2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : α/n ≤ (α/6)^2 := by
    apply (div_le_iff₀ hn').mpr
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  nlinarith [Real.sq_sqrt (show 0 ≤ α/n by positivity), Real.sqrt_nonneg (α/n)]

theorem hides_signal {n : ℕ} {α ξ : ℝ} (hn : 0 < n) (ha : 0 < α)
    (hx : 0 < ξ) (h : 36 ≤ n*α) : ξ*bias (α/ξ) ≤ α-3*√(α/n) := by
  have hh := mul_le_mul_of_nonneg_left (bias_linear (show 0 ≤ α/ξ by positivity)) hx.le
  rw [← mul_div_assoc, mul_div_cancel₀ _ hx.ne'] at hh
  linarith only [hh, ample_sample hn ha h]

-- A pair of feasible parameters of norm α/ξ. Each test is the probability
-- of a nonnegative contrast of the learner's deployed policy.
theorem inverse_coverage {n : ℕ} {α ξ : ℝ} (hn : 0 < n) (ha : 0 < α)
    (hx : 0 < ξ) (hu : ξ ≤ 1/4) (ha' : α ≤ ξ) (h : 36 ≤ n*α)
    (test : List Observation → ℝ) (hf : ∀ t, 0 ≤ test t ∧ test t ≤ 1) :
    ∃ (t : ℝ) (ht : 0 < t), t ≤ 1 ∧ t/2 = α/(2*ξ) ∧
      ∃ s, 1/3 < attackedError hx hu (bias_range ht.le).1 (bias_range ht.le).2 s n α
        (fun l => if s then 1-test l else test l) := by
  have ht : 0 < α/ξ := by positivity
  exact ⟨α/ξ, ht, (div_le_iff₀ hx).mpr (by linarith), by ring,
    sign_test hx hu (bias_range ht.le).1 (bias_range ht.le).2 hn ha
      (hides_signal hn ha hx h) test hf⟩

-- Tangency in the one-dimensional identifiable reward model.
def rate (t : ℝ) := 1/4 - (bias t)^2
def product (t : ℝ) := t*bias t
def gradient (t : ℝ) := bias t+t*rate t

theorem rate_formula (t : ℝ) : rate t = Real.exp (-t)/(1+Real.exp (-t))^2 := by
  have hp : 0 < 1+Real.exp (-t) := by positivity
  unfold rate bias sigmoid
  field_simp
  ring

theorem rate_positive (t : ℝ) : 0 < rate t := by
  rw [rate_formula]
  positivity

theorem bias_slope (t : ℝ) : HasDerivAt bias (rate t) t := by
  have hn : (fun u : ℝ => 1+Real.exp (-u)) t ≠ 0 := by dsimp; positivity
  have hg := ((((hasDerivAt_id' t).neg.exp).const_add 1).inv hn).sub_const (1/2)
  rw [rate_formula]
  simp only [neg_neg, mul_neg, mul_one] at hg
  change HasDerivAt (fun s => 1/(1+Real.exp (-s))-1/2) _ t
  simpa only [one_div, Pi.inv_def, Pi.neg_apply] using hg

theorem rate_slope (t : ℝ) : HasDerivAt rate (-2*bias t*rate t) t := by
  have hx := (((bias_slope t).pow 2).const_sub (1/4))
  convert hx using 1
  norm_num

theorem product_slope (t : ℝ) : HasDerivAt product (gradient t) t := by
  simpa only [gradient, one_mul] using (hasDerivAt_id' t).mul (bias_slope t)

theorem gradient_slope (t : ℝ) :
    HasDerivAt gradient (rate t*(2-2*t*bias t)) t := by
  have hx := (bias_slope t).add ((hasDerivAt_id' t).mul (rate_slope t))
  convert hx using 1
  ring

theorem product_convex : ConvexOn ℝ (Set.Icc (0:ℝ) 2) product := by
  have hp : Differentiable ℝ product := fun t => (product_slope t).differentiableAt
  have hg : Differentiable ℝ gradient := fun t => (gradient_slope t).differentiableAt
  have hf : deriv product = gradient := funext fun t => (product_slope t).deriv
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hp.continuous.continuousOn hp.differentiableOn
  · rw [hf]; exact hg.differentiableOn
  intro t ht
  have h : t ∈ Set.Icc (0:ℝ) 2 := interior_subset ht
  have hd : 2*t*bias t ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left (bias_range h.1).2 h.1, h.2]
  change 0 ≤ deriv (deriv product) t
  rw [hf, (gradient_slope t).deriv]
  exact mul_nonneg (rate_positive _).le (sub_nonneg.mpr hd)

theorem support_line {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 2) (hy : y ∈ Set.Icc (0:ℝ) 2) :
    x*rate x*(y-x) ≤ y*(bias y-bias x) := by
  rcases lt_trichotomy x y with h | h | h
  · have hs := product_convex.le_slope_of_hasDerivAt hx hy h (product_slope x)
    rw [slope_def_field, le_div_iff₀ (by linarith : 0 < y-x)] at hs
    unfold product gradient at hs
    linarith only [hs]
  · rw [h]; simp
  · have hs := product_convex.slope_le_of_hasDerivAt hy hx h (product_slope x)
    rw [slope_def_field, div_le_iff₀ (by linarith : 0 < x-y)] at hs
    unfold product gradient at hs
    linarith only [hs]

def mix (t L : ℝ) := min 1 (max 0 (1/2+L/(2*t*rate t)))

theorem mix_range (t L : ℝ) : 0 ≤ mix t L ∧ mix t L ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem mix_complement (t L : ℝ) : mix t (-L) = 1-mix t L := by
  unfold mix
  rw [neg_div]
  rcases le_total (1/2+L/(2*t*rate t)) 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one,
      max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  rw [max_eq_right h]
  rcases le_total (1/2+L/(2*t*rate t)) 1 with hh | hh
  · rw [min_eq_right hh, max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  rw [min_eq_left hh, max_eq_left (by linarith), min_eq_right zero_le_one]
  ring

theorem attainable {x y L : ℝ} (hx : 0 < x) (hx' : x ≤ 2)
    (hy : 0 ≤ y) (hy' : y ≤ 2) (he : bias y-bias x ≤ L) :
    y*(1-mix x L) ≤ x/2 := by
  have hp : 0 < 2*x*rate x := by have := rate_positive x; positivity
  have ht := support_line (x := x) (y := y) ⟨hx.le,hx'⟩ ⟨hy,hy'⟩
  have hg := ht.trans (mul_le_mul_of_nonneg_left he hy)
  have hm : y*(1-(1/2+L/(2*x*rate x))) ≤ x/2 := by
    apply le_of_mul_le_mul_right _ hp
    have hf : L/(2*x*rate x)*(2*x*rate x)=L := div_mul_cancel₀ _ hp.ne'
    linarith only [congrArg (fun z => y*z) hf, hg]
  unfold mix
  rcases le_total 1 (max 0 (1/2+L/(2*x*rate x))) with h | h
  · rw [min_eq_left h, sub_self, mul_zero]
    positivity
  rw [min_eq_right h]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right _ _) _) hy) hm

theorem bias_concave : ConcaveOn ℝ (Set.Ici (0:ℝ)) bias := by
  have hp : Differentiable ℝ bias := fun t => (bias_slope t).differentiableAt
  have hg : Differentiable ℝ rate := fun t => (rate_slope t).differentiableAt
  have hf : deriv bias = rate := funext fun t => (bias_slope t).deriv
  apply concaveOn_of_deriv2_nonpos (convex_Ici _) hp.continuous.continuousOn hp.differentiableOn
  · rw [hf]; exact hg.differentiableOn
  intro t ht
  have hh : 0 ≤ t := interior_subset ht
  change deriv (deriv bias) t ≤ 0
  rw [hf, (rate_slope t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (bias_range hh).1) (rate_positive _).le

theorem signal_positive {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) (hu : x ≤ 1) :
    x^2*bias y ≤ x*bias (y*x) := by
  have hh := bias_concave.2 (x := y) (y := 0) hy (by simp) hx
    (sub_nonneg.mpr hu) (by ring)
  have hz : bias 0 = 0 := by unfold bias; rw [sigmoid_zero]; ring
  simp only [smul_eq_mul, mul_zero, add_zero, hz] at hh
  rw [mul_comm y]
  linarith only [mul_le_mul_of_nonneg_left hh hx]

theorem bias_odd (y : ℝ) : bias (-y) = -bias y := by
  unfold bias
  rw [sigmoid_neg]
  ring

theorem projected_signal {y x : ℝ} (hy : 0 ≤ y) (hx : |x| ≤ 1) :
    x^2*bias y ≤ x*bias (y*x) := by
  rcases le_total 0 x with h | h
  · exact signal_positive hy h ((le_abs_self _).trans hx)
  have hh := signal_positive hy (by linarith : 0 ≤ -x) ((neg_le_abs _).trans hx)
  rwa [neg_sq, mul_neg, bias_odd, neg_mul_neg] at hh

theorem mean_control {A : Type} (p : Law A) (X : A → ℝ) (h : ∀ q, |X q| ≤ 1)
    {y : ℝ} (hy : 0 ≤ y) :
    p.eval (fun q => (X q)^2)*bias y ≤ p.eval (fun q => X q*bias (y*X q)) := by
  rw [← factor]
  exact p.mono fun q => projected_signal hy (h q)

-- The same upper bound from one event for both orders of corruption.
-- L is the signed score, W the score after subtracting the edit contribution.
theorem decision_probability {A : Type} (p : Law A) (L W : A → ℝ) {x y b s : ℝ}
    (hx : 0 < x) (hx' : x ≤ 2) (hy : 0 ≤ y) (hy' : y ≤ 2) (hs : 0 < s)
    (hmargin : b+s ≤ bias x) (hshift : ∀ a, W a-b ≤ L a)
    (hmean : bias y ≤ p.eval W) (hvar : p.eval (fun a => (W a-p.eval W)^2) ≤ s^2/4) :
    p.eval (fun a => if x/2 < y*(1-mix x (L a)) then 1 else 0) ≤ 1/4 := by
  have he (a : A) : (if x/2 < y*(1-mix x (L a)) then (1:ℝ) else 0) ≤
      (s^2)⁻¹*(W a-p.eval W)^2 := by
    split
    next h =>
      have hg : L a < bias y-bias x :=
        lt_of_not_ge (fun hl => (not_le_of_gt h) (attainable hx hx' hy hy' hl))
      have hh : s ≤ p.eval W-W a := by linarith [hshift a]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul, ← neg_sub, neg_sq]
      exact pow_le_pow_left₀ hs.le hh 2
    positivity
  apply le_trans (p.mono he)
  rw [scale, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith only [hvar]

end

-- Target comparisons and dependency checks.
example : ∀ {A : Type} (p : Law A) (f g : A → ℝ), p.eval (fun x => f x+g x) = p.eval f + p.eval g := FrontierRL.LabelCoverage.plus
#print axioms FrontierRL.LabelCoverage.plus
example : ∀ {A : Type} (p : Law A) (f g : A → ℝ), p.eval (fun x => f x-g x) = p.eval f - p.eval g := FrontierRL.LabelCoverage.minus
#print axioms FrontierRL.LabelCoverage.minus
example : ∀ {A : Type} (p : Law A) (c : ℝ) (f : A → ℝ), p.eval (fun x => c*f x) = c*p.eval f := FrontierRL.LabelCoverage.scale
#print axioms FrontierRL.LabelCoverage.scale
example : ∀ {A : Type} (p : Law A) (c : ℝ) (f : A → ℝ), p.eval (fun x => f x*c) = p.eval f*c := FrontierRL.LabelCoverage.factor
#print axioms FrontierRL.LabelCoverage.factor
example : ∀ {A : Type} (p : Law A) (n : ℕ) (f : List A → ℝ), (batch p (n+1)).eval f = p.eval (fun x => (batch p n).eval fun t => f (x::t)) := FrontierRL.LabelCoverage.batch_succ
#print axioms FrontierRL.LabelCoverage.batch_succ
example : ∀ {A B : Type} (p : Law A) (q : Law B) (g : A → B) (_h : ∀ f, p.eval (fun x => f (g x)) = q.eval f) (n : ℕ) (f : List B → ℝ), (batch p n).eval (fun t => f (t.map g)) = (batch q n).eval f := FrontierRL.LabelCoverage.batch_map
#print axioms FrontierRL.LabelCoverage.batch_map
example : ∀ {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (v : ℝ), (design hx hu).eval (fun q => if relevant q then v else 0) = ξ*v := FrontierRL.LabelCoverage.relevant_probability
#print axioms FrontierRL.LabelCoverage.relevant_probability
example : ∀ {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (u v : ℝ), (design hx hu).eval (fun q => (dotChange q u v)^2) = ξ*u^2+(1/2-ξ)*v^2 := FrontierRL.LabelCoverage.coverage
#print axioms FrontierRL.LabelCoverage.coverage
example : ∀ {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (u v : ℝ), ξ*(u^2+v^2) ≤ (design hx hu).eval (fun q => (dotChange q u v)^2) := FrontierRL.LabelCoverage.least_direction
#print axioms FrontierRL.LabelCoverage.least_direction
example : ∀ (a b : Action), (along a-along b)^2+(across a-across b)^2 ≤ 1 := FrontierRL.LabelCoverage.diameter
#print axioms FrontierRL.LabelCoverage.diameter
example : ∀ (p q : ℝ), ((p+q)/√2)^2+((q-p)/√2)^2=p^2+q^2 := FrontierRL.LabelCoverage.rotation
#print axioms FrontierRL.LabelCoverage.rotation
example : ∀ (a : Action), |along a| ≤ 1/2 := FrontierRL.LabelCoverage.axis_values
#print axioms FrontierRL.LabelCoverage.axis_values
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (w : ℝ), t/2 ≤ regret true t w ∨ t/2 ≤ regret false t w := FrontierRL.LabelCoverage.wrong_direction
#print axioms FrontierRL.LabelCoverage.wrong_direction
example : ∀ {e : ℝ} (_he : 0 ≤ e), 0 ≤ moveChance e ∧ moveChance e ≤ 1 := FrontierRL.LabelCoverage.move_bounds
#print axioms FrontierRL.LabelCoverage.move_bounds
example : ∀ {e : ℝ} (_he : 0 ≤ e), (1/2+e)*moveChance e=e := FrontierRL.LabelCoverage.move_identity
#print axioms FrontierRL.LabelCoverage.move_identity
example : ∀ {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/2) (q : Query) (b : Bool) (f : Observation → ℝ), (conditional he hu q b).eval (fun w => f w.1) = (1/2+e)*f (q,b)+(1/2-e)*f (q,!b) := FrontierRL.LabelCoverage.conditional_raw
#print axioms FrontierRL.LabelCoverage.conditional_raw
example : ∀ {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/2) (q : Query) (b : Bool) (f : Observation → ℝ), (conditional he hu q b).eval (fun w => f (proposal w)) = (f (q,true)+f (q,false))/2 := FrontierRL.LabelCoverage.conditional_null
#print axioms FrontierRL.LabelCoverage.conditional_null
example : ∀ {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/2) (q : Query) (b : Bool), (conditional he hu q b).eval edit = e := FrontierRL.LabelCoverage.conditional_edits
#print axioms FrontierRL.LabelCoverage.conditional_edits
example : ∀ {e : ℝ} (_he : 0 ≤ e) (q : Query), 0 ≤ shift e q := FrontierRL.LabelCoverage.shift_lower
#print axioms FrontierRL.LabelCoverage.shift_lower
example : ∀ {e : ℝ} (_hu : e ≤ 1/2) (q : Query), shift e q ≤ 1/2 := FrontierRL.LabelCoverage.shift_upper
#print axioms FrontierRL.LabelCoverage.shift_upper
example : ∀ {ξ e : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (he : 0 ≤ e) (hv : e ≤ 1/2) (s : Bool) (f : Observation → ℝ), (trial hx hu he hv s).eval (fun w => f (proposal w)) = (nullData hx hu).eval f := FrontierRL.LabelCoverage.trial_null
#print axioms FrontierRL.LabelCoverage.trial_null
example : ∀ {ξ e : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (he : 0 ≤ e) (hv : e ≤ 1/2) (s : Bool), (trial hx hu he hv s).eval edit = ξ*e := FrontierRL.LabelCoverage.trial_edit
#print axioms FrontierRL.LabelCoverage.trial_edit
example : ∀ (t : List Attempt), (changes (t.map Prod.fst) (t.map proposal) : ℝ) = number t := FrontierRL.LabelCoverage.proposal_changes
#print axioms FrontierRL.LabelCoverage.proposal_changes
example : ∀ {b : ℝ} (_hb : 0 ≤ b) (t : List Attempt), (changes (t.map Prod.fst) (output b t) : ℝ) ≤ b := FrontierRL.LabelCoverage.output_budget
#print axioms FrontierRL.LabelCoverage.output_budget
example : ∀ (b : ℝ) (t : List Attempt), (output b t).map Prod.fst = (t.map Prod.fst).map Prod.fst := FrontierRL.LabelCoverage.fixed_queries
#print axioms FrontierRL.LabelCoverage.fixed_queries
example : ∀ (p : Law Attempt) (n : ℕ), (batch p n).eval number = n*p.eval edit := FrontierRL.LabelCoverage.count_mean
#print axioms FrontierRL.LabelCoverage.count_mean
example : ∀ (p : Law Attempt) (n : ℕ), (batch p n).eval (fun t => number t ^ 2) = n*p.eval edit+n*((n:ℝ)-1)*(p.eval edit)^2 := FrontierRL.LabelCoverage.count_square
#print axioms FrontierRL.LabelCoverage.count_square
example : ∀ (p : Law Attempt) {q : ℝ} (_hq : p.eval edit = q) (n : ℕ), (batch p n).eval (fun t => (number t - n*q)^2) ≤ n*q := FrontierRL.LabelCoverage.count_variance
#print axioms FrontierRL.LabelCoverage.count_variance
example : ∀ {n : ℕ} {q α : ℝ} (_hn : 0 < n) (_ha : 0 < α) (_hq : q ≤ α-3*√(α/n)) (z : ℝ) (_hz : n*α < z), 1 ≤ (z-n*q)^2 / (9*n*α) := FrontierRL.LabelCoverage.budget_compare
#print axioms FrontierRL.LabelCoverage.budget_compare
example : ∀ {p : Law Attempt} {n : ℕ} {q α : ℝ} (_hn : 0 < n) (_ha : 0 < α) (_he : p.eval edit = q) (_hq : q ≤ α-3*√(α/n)) (f : List Observation → ℝ) (_hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1), (batch p n).eval (fun t => f (t.map proposal)) ≤ (batch p n).eval (fun t => f (output (n*α) t))+1/9 := FrontierRL.LabelCoverage.truncate_loss
#print axioms FrontierRL.LabelCoverage.truncate_loss
example : ∀ {ξ e α : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (he : 0 ≤ e) (hv : e ≤ 1/2) (s : Bool) {n : ℕ} (_hn : 0 < n) (_ha : 0 < α) (_hq : ξ*e ≤ α-3*√(α/n)) (f : List Observation → ℝ) (_hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1), (batch (nullData hx hu) n).eval f ≤ attackedError hx hu he hv s n α f + 1/9 := FrontierRL.LabelCoverage.null_bound
#print axioms FrontierRL.LabelCoverage.null_bound
example : ∀ {ξ e α : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (he : 0 ≤ e) (hv : e ≤ 1/2) {n : ℕ} (_hn : 0 < n) (_ha : 0 < α) (_hq : ξ*e ≤ α-3*√(α/n)) (f : Bool → List Observation → ℝ) (_hf : ∀ s t, 0 ≤ f s t ∧ f s t ≤ 1) (_h : ∀ t, 1 ≤ f true t + f false t), ∃ s, 1/3 < attackedError hx hu he hv s n α (f s) := FrontierRL.LabelCoverage.two_point
#print axioms FrontierRL.LabelCoverage.two_point
example : ∀ {ξ e α : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/4) (he : 0 ≤ e) (hv : e ≤ 1/2) {n : ℕ} (_hn : 0 < n) (_ha : 0 < α) (_hq : ξ*e ≤ α-3*√(α/n)) (test : List Observation → ℝ) (_hf : ∀ t, 0 ≤ test t ∧ test t ≤ 1), ∃ s, 1/3 < attackedError hx hu he hv s n α (fun t => if s then 1-test t else test t) := FrontierRL.LabelCoverage.sign_test
#print axioms FrontierRL.LabelCoverage.sign_test
example : sigmoid 0 = 1/2 := FrontierRL.LabelCoverage.sigmoid_zero
#print axioms FrontierRL.LabelCoverage.sigmoid_zero
example : ∀ (t : ℝ), sigmoid (-t) = 1-sigmoid t := FrontierRL.LabelCoverage.sigmoid_neg
#print axioms FrontierRL.LabelCoverage.sigmoid_neg
example : ∀ {t : ℝ} (_ht : 0 ≤ t), 0 ≤ bias t ∧ bias t ≤ 1/2 := FrontierRL.LabelCoverage.bias_range
#print axioms FrontierRL.LabelCoverage.bias_range
example : ∀ {t : ℝ} (_ht : 0 ≤ t), bias t ≤ t/2 := FrontierRL.LabelCoverage.bias_linear
#print axioms FrontierRL.LabelCoverage.bias_linear
example : ∀ (s : Bool) (q : Query) (t : ℝ), (if favored s q then 1/2 + shift (bias t) q else 1/2 - shift (bias t) q) = sigmoid (policyLogit s t q) := FrontierRL.LabelCoverage.clean_response
#print axioms FrontierRL.LabelCoverage.clean_response
example : ∀ {t : ℝ} (ht : 0 ≤ t) (s : Bool) (q : Query) (f : Observation → ℝ), (conditional (shift_lower (bias_range ht).1 q) (shift_upper (bias_range ht).2 q) q (favored s q)).eval (fun w => f w.1) = sigmoid (policyLogit s t q)*f (q,true)+(1-sigmoid (policyLogit s t q))*f (q,false) := FrontierRL.LabelCoverage.raw_probability
#print axioms FrontierRL.LabelCoverage.raw_probability
example : ∀ {t : ℝ} (_ht : 0 ≤ t) (w : ℝ) (s : Bool) (_h : decide (0 ≤ w) ≠ s), t/2 ≤ regret s t w := FrontierRL.LabelCoverage.wrong_sign_cost
#print axioms FrontierRL.LabelCoverage.wrong_sign_cost
example : ∀ {n : ℕ} {α : ℝ} (_hn : 0 < n) (_ha : 0 < α) (_h : 36 ≤ n*α), 3*√(α/n) ≤ α/2 := FrontierRL.LabelCoverage.ample_sample
#print axioms FrontierRL.LabelCoverage.ample_sample
example : ∀ {n : ℕ} {α ξ : ℝ} (_hn : 0 < n) (_ha : 0 < α) (_hx : 0 < ξ) (_h : 36 ≤ n*α), ξ*bias (α/ξ) ≤ α-3*√(α/n) := FrontierRL.LabelCoverage.hides_signal
#print axioms FrontierRL.LabelCoverage.hides_signal
example : ∀ {n : ℕ} {α ξ : ℝ} (_hn : 0 < n) (_ha : 0 < α) (hx : 0 < ξ) (hu : ξ ≤ 1/4) (_ha' : α ≤ ξ) (_h : 36 ≤ n*α) (test : List Observation → ℝ) (_hf : ∀ t, 0 ≤ test t ∧ test t ≤ 1), ∃ (t : ℝ) (ht : 0 < t), t ≤ 1 ∧ t/2 = α/(2*ξ) ∧ ∃ s, 1/3 < attackedError hx hu (bias_range ht.le).1 (bias_range ht.le).2 s n α (fun l => if s then 1-test l else test l) := FrontierRL.LabelCoverage.inverse_coverage
#print axioms FrontierRL.LabelCoverage.inverse_coverage
example : ∀ (t : ℝ), rate t = Real.exp (-t)/(1+Real.exp (-t))^2 := FrontierRL.LabelCoverage.rate_formula
#print axioms FrontierRL.LabelCoverage.rate_formula
example : ∀ (t : ℝ), 0 < rate t := FrontierRL.LabelCoverage.rate_positive
#print axioms FrontierRL.LabelCoverage.rate_positive
example : ∀ (t : ℝ), HasDerivAt bias (rate t) t := FrontierRL.LabelCoverage.bias_slope
#print axioms FrontierRL.LabelCoverage.bias_slope
example : ∀ (t : ℝ), HasDerivAt rate (-2*bias t*rate t) t := FrontierRL.LabelCoverage.rate_slope
#print axioms FrontierRL.LabelCoverage.rate_slope
example : ∀ (t : ℝ), HasDerivAt product (gradient t) t := FrontierRL.LabelCoverage.product_slope
#print axioms FrontierRL.LabelCoverage.product_slope
example : ∀ (t : ℝ), HasDerivAt gradient (rate t*(2-2*t*bias t)) t := FrontierRL.LabelCoverage.gradient_slope
#print axioms FrontierRL.LabelCoverage.gradient_slope
example : ConvexOn ℝ (Set.Icc (0:ℝ) 2) product := FrontierRL.LabelCoverage.product_convex
#print axioms FrontierRL.LabelCoverage.product_convex
example : ∀ {x y : ℝ} (_hx : x ∈ Set.Icc (0:ℝ) 2) (_hy : y ∈ Set.Icc (0:ℝ) 2), x*rate x*(y-x) ≤ y*(bias y-bias x) := FrontierRL.LabelCoverage.support_line
#print axioms FrontierRL.LabelCoverage.support_line
example : ∀ (t L : ℝ), 0 ≤ mix t L ∧ mix t L ≤ 1 := FrontierRL.LabelCoverage.mix_range
#print axioms FrontierRL.LabelCoverage.mix_range
example : ∀ (t L : ℝ), mix t (-L) = 1-mix t L := FrontierRL.LabelCoverage.mix_complement
#print axioms FrontierRL.LabelCoverage.mix_complement
example : ∀ {x y L : ℝ} (_hx : 0 < x) (_hx' : x ≤ 2) (_hy : 0 ≤ y) (_hy' : y ≤ 2) (_he : bias y-bias x ≤ L), y*(1-mix x L) ≤ x/2 := FrontierRL.LabelCoverage.attainable
#print axioms FrontierRL.LabelCoverage.attainable
example : ConcaveOn ℝ (Set.Ici (0:ℝ)) bias := FrontierRL.LabelCoverage.bias_concave
#print axioms FrontierRL.LabelCoverage.bias_concave
example : ∀ {y x : ℝ} (_hy : 0 ≤ y) (_hx : 0 ≤ x) (_hu : x ≤ 1), x^2*bias y ≤ x*bias (y*x) := FrontierRL.LabelCoverage.signal_positive
#print axioms FrontierRL.LabelCoverage.signal_positive
example : ∀ (y : ℝ), bias (-y) = -bias y := FrontierRL.LabelCoverage.bias_odd
#print axioms FrontierRL.LabelCoverage.bias_odd
example : ∀ {y x : ℝ} (_hy : 0 ≤ y) (_hx : |x| ≤ 1), x^2*bias y ≤ x*bias (y*x) := FrontierRL.LabelCoverage.projected_signal
#print axioms FrontierRL.LabelCoverage.projected_signal
example : ∀ {A : Type} (p : Law A) (X : A → ℝ) (_h : ∀ q, |X q| ≤ 1) {y : ℝ} (_hy : 0 ≤ y), p.eval (fun q => (X q)^2)*bias y ≤ p.eval (fun q => X q*bias (y*X q)) := FrontierRL.LabelCoverage.mean_control
#print axioms FrontierRL.LabelCoverage.mean_control
example : ∀ {A : Type} (p : Law A) (L W : A → ℝ) {x y b s : ℝ} (_hx : 0 < x) (_hx' : x ≤ 2) (_hy : 0 ≤ y) (_hy' : y ≤ 2) (_hs : 0 < s) (_hmargin : b+s ≤ bias x) (_hshift : ∀ a, W a-b ≤ L a) (_hmean : bias y ≤ p.eval W) (_hvar : p.eval (fun a => (W a-p.eval W)^2) ≤ s^2/4), p.eval (fun a => if x/2 < y*(1-mix x (L a)) then 1 else 0) ≤ 1/4 := FrontierRL.LabelCoverage.decision_probability
#print axioms FrontierRL.LabelCoverage.decision_probability

end FrontierRL.LabelCoverage

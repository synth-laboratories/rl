import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

set_option autoImplicit false
namespace FrontierRL.Cycles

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

def batch {A : Type} (p : Law A) : ℕ → Law (List A)
  | 0 => point []
  | n+1 => nextDraw p fun x => nextDraw (batch p n) fun t => point (x::t)

theorem batch_succ {A : Type} (p : Law A) (n : ℕ) (f : List A → ℝ) :
    (batch p (n+1)).eval f = p.eval (fun x => (batch p n).eval fun t => f (x::t)) := rfl

variable {A : Type}

theorem expect_le (p : Law A) (c : ℝ) (f : A → ℝ) (h : ∀ x, f x ≤ c) :
    p.eval f ≤ c := le_trans (p.mono (g := fun _ => c) h) (p.const c).le

theorem expect_pos (p : Law A) (f : A → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ p.eval f := le_trans (p.const 0).ge (p.mono (f := fun _ => 0) h)

-- Budget is measured in transitions. Include the next draw even at zero budget.
def full (L C : A → ℝ) (r : ℝ) : List A → ℝ
  | [] => 0
  | x::xs => if 0 ≤ r then C x + full L C (r-L x) xs else 0

def record (L : A → ℝ) (r : ℝ) : List A → List A
  | [] => []
  | x::xs => if L x ≤ r then x::record L (r-L x) xs else []

def total (g : A → ℝ) : List A → ℝ
  | [] => 0
  | x::xs => g x + total g xs

def flag (P : Prop) [Decidable P] : ℝ := if P then 1 else 0
theorem flag_pos (P : Prop) [Decidable P] : 0 ≤ flag P := by
  unfold flag
  split <;> norm_num

theorem full_neg (L C : A → ℝ) {r : ℝ} (hr : r < 0) (xs : List A) :
    full L C r xs = 0 := by
  cases xs <;> simp [full, hr.not_ge]

theorem full_pos (L C : A → ℝ) (h : ∀ x, 0 ≤ C x) (r : ℝ) (xs : List A) :
    0 ≤ full L C r xs := by
  induction xs generalizing r with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [full]
    split
    · exact add_nonneg (h _) (ih _)
    exact le_rfl

section
variable {B : Type}

theorem full_mean (p : Law B) (L C : B → ℝ) (hc : p.eval C = 0)
    (k : ℕ) (r : ℝ) : (batch p k).eval (full L C r) = 0 := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [batch_succ]
    by_cases h : 0 ≤ r
    · simp only [full, if_pos h, plus, Law.const, ih, add_zero, hc]
    simp only [full, if_neg h, Law.const]

theorem full_sq (p : Law B) (L C : B → ℝ) (hc : p.eval C = 0)
    (k : ℕ) (r : ℝ) :
    (batch p k).eval (fun t => full L C r t ^ 2) =
    (batch p k).eval (full L (fun x => C x ^ 2) r) := by
  induction k generalizing r with
  | zero => exact zero_pow (by decide : (2:ℕ) ≠ 0)
  | succ k ih =>
    rw [batch_succ, batch_succ]
    by_cases h : 0 ≤ r
    · simp only [full, if_pos h, add_sq, plus, Law.const, scale,
        full_mean p L C hc, mul_zero, add_zero, ih]
    simp only [full, if_neg h, zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem full_bound (p : Law B) (L G : B → ℝ) {v : ℝ}
    (hv : p.eval G ≤ v*p.eval L) (k : ℕ) (r : ℝ) :
    (batch p k).eval (full L G r) ≤ v*(batch p k).eval (full L L r) := by
  induction k generalizing r with
  | zero => exact (mul_zero v).ge
  | succ k ih =>
    rw [batch_succ, batch_succ]
    by_cases h : 0 ≤ r
    · simp only [full, if_pos h, plus, Law.const, mul_add]
      exact add_le_add hv (by rw [← scale]; exact p.mono (fun _ => ih _))
    simp only [full, if_neg h, Law.const, mul_zero, le_refl]
end

section
variable {B : Type}

def excess (L : B → ℝ) (r H : ℝ) (x : B) := if r < L x then L x-r-H else 0

-- Residual life bound. Compression of cycles longer than n preserves this inequality.
theorem mean_span (p : Law B) (L : B → ℝ) {n H : ℝ} (hH : 0 ≤ H)
    (hl : ∀ x, 1 ≤ L x) (he : ∀ r, 0 ≤ r → r ≤ n → p.eval (excess L r H) ≤ 0)
    (k : ℕ) (r : ℝ) (hr : r ≤ n) :
    (batch p k).eval (full L L r) ≤ max r 0 + H := by
  induction k generalizing r with
  | zero => exact add_nonneg (le_max_right r 0) hH
  | succ k ih =>
    by_cases hu : 0 ≤ r
    · rw [batch_succ, max_eq_left hu]
      refine le_trans (b := p.eval fun x => (r+H)+excess L r H x) (p.mono ?_) ?_
      · intro x
        simp only [full, if_pos hu, plus, Law.const, excess]
        split
        next h =>
          have h' : r-L x < 0 := sub_neg.mpr h
          have hz : full L L (r-L x) = fun _ => 0 := funext (full_neg L L h')
          rw [hz, Law.const]
          linarith
        next h =>
          have hb := ih (r-L x) (by linarith [hl x])
          rw [max_eq_left (sub_nonneg.mpr (le_of_not_gt h))] at hb
          linarith
      rw [plus, Law.const]
      exact add_le_of_nonpos_right (he _ hu hr)
    have hz : full L L r = fun _ => 0 := funext (full_neg L L (lt_of_not_ge hu))
    rw [hz, Law.const]
    exact add_nonneg (le_max_right _ _) hH
end

section
variable {B : Type}

theorem full_gap (L C : B → ℝ) (hl : ∀ x, 1 ≤ L x) (r : ℝ) (xs : List B) :
    (full L C r xs - total C (record L r xs))^2 ≤ full L (fun x => C x^2) r xs := by
  induction xs generalizing r with
  | nil => simp [full, record, total]
  | cons x xs ih =>
    rw [full, full, record]
    by_cases h : L x ≤ r
    · have hr : 0 ≤ r := by linarith [hl x]
      rw [if_pos hr, if_pos hr, if_pos h, total, add_sub_add_left_eq_sub]
      exact le_trans (ih _) (le_add_of_nonneg_left (sq_nonneg _))
    rw [if_neg h, total]
    by_cases hr : 0 ≤ r
    · rw [if_pos hr, if_pos hr, full_neg _ _ (sub_neg.mpr (lt_of_not_ge h))]
      simp only [add_zero, sub_zero]
      exact le_add_of_nonneg_right (full_pos _ _ (fun _ => sq_nonneg _) _ _)
    simp [hr]

theorem drop_last (p : Law B) (L C : B → ℝ) (hl : ∀ x, 1 ≤ L x)
    {v : ℝ} (hc : p.eval C = 0) (hv : p.eval (fun x => C x^2) ≤ v*p.eval L)
    (k : ℕ) (r : ℝ) :
    (batch p k).eval (fun t => total C (record L r t)^2) ≤
      4*v*(batch p k).eval (full L L r) := by
  have hp (t : List B) : total C (record L r t)^2 ≤
      2*full L C r t ^ 2 + 2*full L (fun x => C x^2) r t := by
    linarith only [full_gap L C hl r t, sq_nonneg (2*full L C r t-total C (record L r t))]
  refine le_trans ((batch p k).mono hp) ?_
  rw [plus, scale, scale, full_sq p L C hc]
  linarith only [full_bound p L _ hv k r]
end

section
variable {B : Type}

theorem total_pos (L : B → ℝ) (hl : ∀ x, 1 ≤ L x) (t : List B) :
    0 ≤ total L t := by
  induction t with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (by linarith [hl x] : 0 ≤ L x) ih

def tailCost (L : B → ℝ) (r a q : ℝ) (x : B) := flag (r < L x)-q*flag (r-a < L x)

theorem miss (p : Law B) (L : B → ℝ) (hl : ∀ x, 1 ≤ L x)
    {n a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hc : ∀ r, a < r → r ≤ n → p.eval (tailCost L r a q) ≤ 0)
    (k : ℕ) (r : ℝ) (hr : r ≤ n) (hk : r ≤ k) :
    (batch p k).eval (fun t => flag (total L (record L r t) < r-a)) ≤ q := by
  induction k generalizing r with
  | zero =>
    have hr' : r ≤ 0 := by simpa using hk
    change flag ((0:ℝ) < r-a) ≤ q
    rwa [flag, if_neg (by linarith : ¬ (0:ℝ) < r-a)]
  | succ k ih =>
    by_cases h : a < r
    · rw [batch_succ]
      refine le_trans (b := p.eval fun x => q+tailCost L r a q x) (p.mono ?_) ?_
      · intro x
        by_cases hj : r < L x
        · have hh : r-a < L x := by linarith
          simp only [record, if_neg hj.not_ge, total, tailCost, flag, if_pos hj, if_pos hh,
            if_pos (sub_pos.mpr h), Law.const]
          linarith
        have hj' := le_of_not_gt hj
        simp only [record, if_pos hj', total, tailCost]
        by_cases hi : r-a < L x
        · have hn (t : List B) : ¬ L x + total L (record L (r-L x) t) < r-a := by
            linarith [total_pos L hl (record L (r-L x) t)]
          simp only [flag, if_neg (hn _), Law.const, if_neg hj, if_pos hi]
          linarith
        have hd : r-L x ≤ k := by
          push_cast at hk
          linarith [hl x]
        have hi' (t : List B) : (L x + total L (record L (r-L x) t) < r-a) ↔
            (total L (record L (r-L x) t) < r-L x-a) := by constructor <;> intro h0 <;> linarith
        simpa only [flag, hi', if_neg hj, if_neg hi, mul_zero, sub_zero, add_zero]
          using ih (r-L x) (by linarith [hl x]) hd
      rw [plus, Law.const]
      exact add_le_of_nonpos_right (hc r h hr)
    apply expect_le
    intro t
    have ht : ¬ total L (record L r t) < r-a := by linarith [total_pos L hl (record L r t)]
    rwa [flag, if_neg ht]
end

section
variable {B : Type}

def gap (L Y : B → ℝ) (b : ℝ) (x : B) := Y x-b*L x

def powerAt (L Y : B → ℝ) (b : ℝ) (t : List B) :=
  total (fun x => gap L Y b x ^ 2) t

def avg (L Y : B → ℝ) (t : List B) := total Y t / total L t

-- Division by zero in ℝ gives the prescribed empty-record convention.
def statistic (L Y : B → ℝ) (t : List B) := powerAt L Y (avg L Y t) t / total L t

theorem span_le (L : B → ℝ) (hl : ∀ x, 1 ≤ L x)
    {n r : ℝ} (hn : 0 ≤ n) (hr : r ≤ n) (t : List B) :
    total L (record L r t) ≤ n ∧ (∀ x ∈ record L r t, L x ≤ n) := by
  induction t generalizing r n with
  | nil => exact ⟨hn, fun _ h => by simp [record] at h⟩
  | cons x xs ih =>
    rw [record]
    split
    next h =>
      obtain ⟨ha,hb⟩ := ih (n := n-L x) (r := r-L x) (by linarith) (by linarith)
      rw [total]
      refine ⟨by linarith, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hi
      · linarith
      linarith [hb z hi, hl x]
    exact ⟨hn, fun _ h => by simp at h⟩

theorem estimate_mean (L Y : B → ℝ) (t : List B) (hl : ∀ x, 1 ≤ L x)
    (hy : ∀ x, |Y x| ≤ L x) : |avg L Y t| ≤ 1 := by
  have h : |total Y t| ≤ total L t := by
    induction t with
    | nil => simp [total]
    | cons x xs ih =>
      rw [total, total]
      exact le_trans (abs_add_le _ _) (add_le_add (hy x) ih)
  unfold avg
  rw [abs_div, abs_of_nonneg (total_pos L hl _)]
  rcases (total_pos L hl t).eq_or_lt with hz|hp
  · simp [← hz]
  rwa [div_le_iff₀ hp, one_mul]

theorem gap_le (L Y : B → ℝ) (hl : ∀ x, 1 ≤ L x)
    (hy : ∀ x, |Y x| ≤ L x) {b : ℝ} (hb : |b| ≤ 1) (x : B) :
    |gap L Y b x| ≤ 2*L x := by
  have hx : 0 ≤ L x := by linarith [hl x]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul, abs_of_nonneg hx]
  linarith [hy x, mul_le_mul_of_nonneg_right hb hx]

theorem estimate_le (L Y : B → ℝ) (t : List B) (hl : ∀ x, 1 ≤ L x)
    (hy : ∀ x, |Y x| ≤ L x) {n : ℝ} (hn : 0 ≤ n) (h : ∀ x ∈ t, L x ≤ n) :
    0 ≤ statistic L Y t ∧ statistic L Y t ≤ 4*n := by
  have aux (b : ℝ) (hb : |b| ≤ 1) : 0 ≤ powerAt L Y b t ∧ powerAt L Y b t ≤ 4*n*total L t := by
    unfold powerAt
    induction t with
    | nil => simp [total]
    | cons x xs ih =>
      obtain ⟨hm,ht⟩ := ih (fun y h' => h _ (List.mem_cons_of_mem _ h'))
      rw [total, total, mul_add]
      refine ⟨add_nonneg (sq_nonneg _) hm, add_le_add ?_ ht⟩
      have hs := pow_le_pow_left₀ (abs_nonneg _) (gap_le L Y hl hy hb x) 2
      rw [sq_abs] at hs
      nlinarith [mul_le_mul_of_nonneg_right (h x List.mem_cons_self) (show 0 ≤ L x by linarith [hl x])]
  obtain ⟨h0,h1⟩ := aux _ (estimate_mean L Y t hl hy)
  unfold statistic
  refine ⟨div_nonneg h0 (total_pos L hl _), ?_⟩
  rcases (total_pos L hl t).eq_or_lt with hz|hp
  · rw [← hz, div_zero]
    positivity
  exact (div_le_iff₀ hp).mpr h1
end

section
variable {B : Type}

theorem total_congr (f g L : B → ℝ) (t : List B) (z : ℝ)
    (h : ∀ x ∈ t, f x = g x-z*L x) :
    total f t = total g t-z*total L t := by
  induction t with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, total, total, h x List.mem_cons_self,
      ih (fun y h' => h _ (List.mem_cons_of_mem _ h'))]
    ring

theorem power_diff (L Y : B → ℝ) (t : List B) (hl : ∀ x, 1 ≤ L x)
    (hy : ∀ x, |Y x| ≤ L x) {b c : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |powerAt L Y b t - powerAt L Y c t| ≤ 4*|b-c| * total (fun x => L x^2) t := by
  unfold powerAt
  induction t with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, total, total, mul_add, add_sub_add_comm]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ih)
    have hsub : gap L Y b x - gap L Y c x = -(b-c)*L x := by unfold gap; ring
    have hsum : |gap L Y b x + gap L Y c x| ≤ 4*L x := by
      linarith [abs_add_le (gap L Y b x) (gap L Y c x), gap_le L Y hl hy hb x, gap_le L Y hl hy hc x]
    rw [sq_sub_sq, abs_mul, hsub, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ L x by linarith [hl x])]
    convert mul_le_mul_of_nonneg_right hsum
      (mul_nonneg (abs_nonneg (b-c)) (show 0 ≤ L x by linarith [hl x])) using 1
    ring

structure Centers (L Y D F G : B → ℝ) (n μ κ ρ : ℝ) : Prop where
  len : ∀ x, 1 ≤ L x
  reward : ∀ x, |Y x| ≤ L x
  mean : |μ| ≤ 1
  first : ∀ x, L x ≤ n → D x = Y x-μ*L x
  second : ∀ x, L x ≤ n → F x = gap L Y μ x^2-κ*L x
  spread : ∀ x, L x ≤ n → G x = L x^2-ρ*L x

theorem centered (L Y D F G : B → ℝ) {n μ κ ρ H : ℝ}
    (hc : Centers L Y D F G n μ κ ρ) (hρ : ρ ≤ 2*H)
    (t : List B) (h : ∀ x ∈ t, L x ≤ n) (hw : 0 < total L t) :
    total L t * |statistic L Y t - κ| ≤
      |total F t| + 8 * |total G t| + 8*H*|total D t| := by
  have hD : total D t = (avg L Y t-μ)*total L t := by
    rw [total_congr D Y L _ μ (fun x hx => hc.first _ (h x hx)), sub_mul, avg, div_mul_cancel₀ _ hw.ne']
  have hF : total F t = powerAt L Y μ t-κ*total L t :=
    total_congr _ _ _ _ _ (fun x hx => hc.second _ (h x hx))
  have hG : total G t = total (fun x => L x^2) t-ρ*total L t :=
    total_congr _ _ _ _ _ (fun x hx => hc.spread _ (h x hx))
  have hm := estimate_mean L Y t hc.len hc.reward
  have hz : |avg L Y t-μ| ≤ 2 := by linarith [abs_sub (avg L Y t) μ, hc.mean]
  have hr := mul_le_mul_of_nonneg_left
    (show total (fun x => L x^2) t ≤ |total G t|+2*H*total L t by
      linarith [le_abs_self (total G t),mul_le_mul_of_nonneg_right hρ hw.le])
    (show 0 ≤ 4*|avg L Y t-μ| by positivity)
  have hu := mul_le_mul_of_nonneg_right hz (abs_nonneg (total G t))
  have he : total L t * |statistic L Y t - κ| =
      |powerAt L Y (avg L Y t) t-powerAt L Y μ t+total F t| := by
    rw [← abs_of_pos hw, ← abs_mul, hF, statistic, mul_sub, mul_div_cancel₀ _ hw.ne']
    congr 1
    ring
  rw [he, hD, abs_mul, abs_of_pos hw]
  linarith only [abs_add_le (powerAt L Y (avg L Y t) t-powerAt L Y μ t) (total F t),
    power_diff L Y t hc.len hc.reward hm hc.mean, hr, hu]
end

section
variable {B : Type}

theorem three_sq (a b c H : ℝ) :
    (|a|+8*|b|+8*H*|c|)^2 ≤ 3*a^2+192*b^2+192*H^2*c^2 := by
  have aux (x y z : ℝ) : (x+y+z)^2 ≤ 3*x^2+3*y^2+3*z^2 := by
    linarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  simpa only [mul_pow, sq_abs] using
    (show (|a|+8*|b|+8*H*|c|)^2 ≤ 3*|a|^2+192*|b|^2+192*H^2*|c|^2 by
      linarith only [aux |a| (8*|b|) (8*H*|c|)])

theorem crude (L Y : B → ℝ) (t : List B) {n H κ : ℝ} (hn : 0 ≤ n) (hnH : n ≤ H)
    (hl : ∀ x, 1 ≤ L x) (hy : ∀ x, |Y x| ≤ L x) (h : ∀ x ∈ t, L x ≤ n)
    (hk : 0 ≤ κ) (hkH : κ ≤ 8*H) : (statistic L Y t-κ)^2 ≤ 64*H^2 := by
  obtain ⟨h0,h1⟩ := estimate_le L Y t hl hy hn h
  have hb : |statistic L Y t-κ| ≤ 8*H := abs_le.mpr ⟨by linarith,by linarith⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hs
  linarith

theorem pathwise (L Y D F G : B → ℝ) {n μ κ ρ H d : ℝ}
    (hc : Centers L Y D F G n μ κ ρ) (hρ : ρ ≤ 2*H)
    (hn : 0 < n) (hh : H ≤ n) (hk : 0 ≤ κ) (hkH : κ ≤ 8*H)
    (t : List B) (h : ∀ x ∈ t, L x ≤ n) :
    n^2 * (statistic L Y t-κ)^2 ≤
      12*(total F t)^2 + 768*(total G t)^2 + (768*H^2)*(total D t)^2 +
      (64*n^4)*(flag (n/4 < d) + flag (total L t < n-d-n/4)) := by
  by_cases hw : n/2 ≤ total L t
  · have hp : 0 < total L t := by linarith
    have h1 := le_trans
      (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) (centered _ _ _ _ _ hc hρ t h hp)
    have h2 := le_trans (pow_le_pow_left₀ (by positivity) h1 2) (three_sq _ _ _ _)
    rw [mul_pow, sq_abs] at h2
    have h3 := mul_nonneg (show 0 ≤ 64*n^4 by positivity)
      (add_nonneg (flag_pos (n/4 < d)) (flag_pos (total L t < n-d-n/4)))
    linarith only [h2,h3]
  have h3 := crude L Y t hn.le le_rfl hc.len hc.reward h hk (by linarith)
  have hf : 1 ≤ flag (n/4 < d) + flag (total L t < n-d-n/4) := by
    unfold flag
    split <;> split <;> linarith
  refine le_trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) ?_
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ 64*n^4 by positivity)]
end

section
variable {B : Type}
def tailThird (L : B → ℝ) (u H : ℝ) (x : B) :=
  if u < L x then (L x-u)^3-6*H^3 else 0
def qMiss (n H : ℝ) := 384*H^3/n^3

theorem q_scale {n H : ℝ} (hn : 0 < n) :
    (n/4)^3 * qMiss n H = 6*H^3 := by
  unfold qMiss
  field_simp
  ring

theorem residual (p : Law B) (L : B → ℝ) {n H : ℝ} (hn : 0 < n)
    (h : ∀ u, 0 ≤ u → u ≤ n → p.eval (tailThird L u H) ≤ 0)
    (r : ℝ) (hr : n/4 < r) (hrn : r ≤ n) :
    p.eval (tailCost L r (n/4) (qMiss n H)) ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (show 0 < (n/4)^3 by positivity)
  rw [← scale]
  refine le_trans (p.mono (g := tailThird L (r-n/4) H) ?_) (h _ (by linarith) (by linarith))
  intro x
  unfold tailCost tailThird flag
  by_cases hx : r < L x
  · have h1 : r-n/4 < L x := by linarith
    rw [if_pos hx, if_pos h1, if_pos h1, mul_sub, mul_one, mul_one, q_scale hn]
    linarith only [pow_le_pow_left₀ (by positivity) (by linarith : n/4 ≤ L x-(r-n/4)) 3]
  rw [if_neg hx]
  split
  next h1 =>
    rw [mul_one, mul_sub, mul_zero, q_scale hn]
    linarith [pow_nonneg (sub_nonneg.mpr h1.le) 3]
  simp

theorem initial (p : Law B) (d : B → ℝ) (hd : ∀ x, 0 ≤ d x)
    {n H : ℝ} (hn : 0 < n) (h : p.eval (fun x => d x^3) ≤ 6*H^3) :
    p.eval (fun x => flag (n/4 < d x)) ≤ qMiss n H := by
  apply le_of_mul_le_mul_left _ (show 0 < (n/4)^3 by positivity)
  rw [← scale, q_scale hn]
  refine le_trans (p.mono ?_) h
  intro x
  rw [flag]
  split
  next h1 =>
    rw [mul_one]
    exact pow_le_pow_left₀ (by positivity) h1.le 3
  rw [mul_zero]
  exact pow_nonneg (hd _) _

theorem spend (p : Law B) (L C : B → ℝ) {n H v : ℝ} (hn : 0 < n) (hH : 0 ≤ H) (hh : H ≤ n)
    (hl : ∀ x, 1 ≤ L x) (he : ∀ r, 0 ≤ r → r ≤ n → p.eval (excess L r H) ≤ 0)
    (hv : 0 ≤ v) (hc : p.eval C = 0) (hv' : p.eval (fun x => C x^2) ≤ v*p.eval L)
    (k : ℕ) {r : ℝ} (hr : r ≤ n) :
    (batch p k).eval (fun t => total C (record L r t)^2) ≤ 8*v*n := by
  have hm := mean_span p L hH hl he k r hr
  refine le_trans (drop_last p L C hl hc hv' k r) ?_
  have h0 : (batch p k).eval (full L L r) ≤ 2*n := by
    linarith only [hm, max_le hr hn.le, hh]
  linarith only [mul_le_mul_of_nonneg_left h0 hv]
end

section
variable {B Z : Type}

structure Assumptions (p : Law B) (L Y D F G : B → ℝ) (n H μ κ ρ : ℝ) : Prop extends
    Centers L Y D F G n μ κ ρ where
  duration : ρ ≤ 2*H
  var_lo : 0 ≤ κ
  var_hi : κ ≤ 8*H
  residual_one : ∀ r, 0 ≤ r → r ≤ n → p.eval (excess L r H) ≤ 0
  residual_three : ∀ u, 0 ≤ u → u ≤ n → p.eval (tailThird L u H) ≤ 0
  d_mean : p.eval D = 0
  f_mean : p.eval F = 0
  g_mean : p.eval G = 0
  d_sq : p.eval (fun x => D x^2) ≤ 8*H*p.eval L
  f_sq : p.eval (fun x => F x^2) ≤ 512*H^3*p.eval L
  g_sq : p.eval (fun x => G x^2) ≤ 32*H^3*p.eval L

def conditional (p : Law B) (L Y : B → ℝ) (k : ℕ) (n κ d : ℝ) :=
  (batch p k).eval (fun t => (statistic L Y (record L (n-d) t)-κ)^2)

theorem conditional_mse (p : Law B) (L Y D F G : B → ℝ) {n H μ κ ρ d : ℝ}
    (a : Assumptions p L Y D F G n H μ κ ρ) (hn : 0 < n) (hH : 0 ≤ H) (hh : H ≤ n)
    (k : ℕ) (hk : n ≤ k) (hd : 0 ≤ d) :
    n^2 * conditional p L Y k n κ d ≤
      294912*H^3*n + (64*n^4)*(flag (n/4 < d)+qMiss n H) := by
  have hr : n-d ≤ n := by linarith
  have hD := spend p L D hn hH hh a.len a.residual_one (by positivity) a.d_mean a.d_sq k hr
  have hF := spend p L F hn hH hh a.len a.residual_one (by positivity) a.f_mean a.f_sq k hr
  have hG := spend p L G hn hH hh a.len a.residual_one (by positivity) a.g_mean a.g_sq k hr
  have hW := miss p L a.len (by positivity : 0 ≤ n/4) (by unfold qMiss; positivity)
    (residual p L hn a.residual_three) k (n-d) hr (hr.trans hk)
  have hpath (xs : List B) := pathwise (d := d) L Y D F G a.toCenters
    a.duration hn hh a.var_lo a.var_hi (record L (n-d) xs) (span_le L a.len hn.le hr xs).2
  unfold conditional
  rw [← scale]
  refine le_trans ((batch p k).mono hpath) ?_
  simp only [plus, scale, Law.const]
  linarith only [hF,hG,mul_le_mul_of_nonneg_left hD (sq_nonneg H),
    mul_le_mul_of_nonneg_left hW (show 0 ≤ n^4 by positivity)]

-- k independent draws suffice when there are at most k trials that can complete.
theorem fixed_record_mse (p : Law B) (L Y D F G : B → ℝ) {n H μ κ ρ : ℝ}
    (a : Assumptions p L Y D F G n H μ κ ρ) (hn : 0 < n) (hH : 0 ≤ H)
    (k : ℕ) (hk : n ≤ k) (delay : Law Z) (d : Z → ℝ) (hd : ∀ z, 0 ≤ d z)
    (h3 : delay.eval (fun z => d z^3) ≤ 6*H^3) :
    delay.eval (fun z => conditional p L Y k n κ (d z)) ≤ 2^19*H^2*min 1 (H/n) := by
  by_cases hh : H ≤ n
  · rw [min_eq_right ((div_le_one hn).mpr hh)]
    apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    rw [← scale]
    have h1 := initial delay d hd hn h3
    refine le_trans (delay.mono (fun z => conditional_mse p L Y D F G a hn hH hh k hk (hd z))) ?_
    rw [plus, delay.const, scale, plus, delay.const]
    have he : n^2*(2^19*H^2*(H/n)) = 524288*H^3*n := by field_simp; ring
    have hq := q_scale (H := H) hn
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ n^4 by positivity),
      congrArg (fun x => x*n) hq, show 0 ≤ H^3*n by positivity]
  rw [min_eq_left ((one_le_div hn).mpr (le_of_not_ge hh)), mul_one]
  apply expect_le
  intro z
  apply expect_le
  intro t
  have hm := (span_le L a.len hn.le (show n-d z ≤ n by linarith [hd z]) t).2
  have hb := crude _ _ _ hn.le (le_of_not_ge hh) a.len a.reward hm a.var_lo a.var_hi
  linarith only [hb,sq_nonneg H]
end
def coin (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : Law Bool where
  eval f := p*f true + (1-p)*f false
  const _ := by ring
  linear _ _ _ _ := by ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (h _) hp)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hu))

-- Change measure on the Bernoulli flip record without logarithms.
section
variable {B : Type}

def density (z : B → ℝ) : List B → ℝ
  | [] => 1
  | x::xs => z x * density z xs

theorem change_batch (p q : Law B) (z : B → ℝ)
    (hz : ∀ f, p.eval (fun x => z x*f x) = q.eval f)
    (k : ℕ) (f : List B → ℝ) :
    (batch p k).eval (fun t => density z t*f t) = (batch q k).eval f := by
  induction k generalizing f with
  | zero => exact one_mul _
  | succ k ih =>
    rw [batch_succ, batch_succ]
    simp only [density, mul_assoc, scale, ih, hz]

theorem density_sq (p : Law B) (z : B → ℝ) (k : ℕ) :
    (batch p k).eval (fun t => density z t ^ 2) = (p.eval (fun x => z x ^ 2))^k := by
  induction k with
  | zero => exact (one_pow _).trans (pow_zero _).symm
  | succ k ih =>
    rw [batch_succ]
    rw [pow_succ']
    simp only [density, mul_pow, scale, ih, factor]

theorem risk_change (p q : Law B) (z : B → ℝ)
    (hz : ∀ f, p.eval (fun x => z x*f x) = q.eval f)
    (h2 : p.eval (fun x => z x^2) ≤ 2) (u v : ℝ) (f : B → ℝ) :
    (u-v)^2 ≤ 3 * (p.eval (fun x => (f x-u)^2) + q.eval (fun x => (f x-v)^2)) := by
  have hx (x : B) : (2*(u-v))*(z x*(u-f x)) ≤
      3*(f x-u)^2+((u-v)^2/3)*(z x)^2 := by
    linarith only [sq_nonneg (3*(f x-u)+(u-v)*z x)]
  have hy (x : B) : (2*(u-v))*(f x-v) ≤ 3*(f x-v)^2+(u-v)^2/3 := by
    linarith only [sq_nonneg (3*(f x-v)-(u-v))]
  have hx' := p.mono hx
  have hy' := q.mono hy
  rw [scale, hz, minus, q.const, plus, scale, scale] at hx'
  rw [scale, minus, q.const, plus, scale, q.const] at hy'
  linarith only [hx',hy',mul_le_mul_of_nonneg_left h2 (sq_nonneg (u-v))]
end

theorem second_product (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k*x ≤ 1/2) :
    (1+x)^k ≤ 2 := by
  have aux (j : ℕ) : (1+x)^j * (1-j*x) ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      push_cast
      have hs : (1+x)*(1-((j:ℝ)+1)*x) ≤ 1-j*x := by
        linarith only [show 0 ≤ ((j:ℝ)+1)*x^2 by positivity]
      exact le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ih
  linarith only [aux k, mul_le_mul_of_nonneg_left hk (show 0 ≤ (1+x)^k by positivity)]

def alternative (h δ : ℝ) (b : Bool) := if b then 1+δ else 1-δ/(h-1)

theorem tilt {h δ : ℝ} (hh : 2 ≤ h) (hp : 0 ≤ 1/h) (hp' : 1/h ≤ 1)
    (hq : 0 ≤ (1+δ)/h) (hq' : (1+δ)/h ≤ 1) (f : Bool → ℝ) :
    (coin (1/h) hp hp').eval (fun x => alternative h δ x*f x) =
    (coin ((1+δ)/h) hq hq').eval f := by
  have h1 : 0 < h-1 := by linarith
  have h0 : 0 < h := by linarith
  simp [coin,alternative]
  field_simp
  ring

theorem tilt_moment {h δ : ℝ} (hh : 2 ≤ h) (hp : 0 ≤ 1/h) (hp' : 1/h ≤ 1) :
    (coin (1/h) hp hp').eval (fun x => alternative h δ x ^ 2) = 1+δ^2/(h-1) := by
  have h1 : 0 < h-1 := by linarith
  have h0 : 0 < h := by linarith
  simp [coin,alternative]
  field_simp
  ring

def flipRisk (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) (f : List Bool → ℝ) :=
  (batch (coin q hq hq') n).eval (fun t => (f t-(1-q)/q)^2)

theorem two_records (h : ℝ) (hh : 2 ≤ h) (n : ℕ) (hn : 0 < (n:ℝ)) :
    ∃ p q : ℝ, ∃ (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1),
    1/h ≤ p ∧ p ≤ q ∧ q ≤ 3/4 ∧ ∀ f : List Bool → ℝ,
    h^2/27 * min 1 (h/n) ≤ flipRisk p hp hp' n f + flipRisk q hq hq' n f := by
  let δ := √(min 1 (h/n))/2
  have h1 : 0 < h-1 := by linarith
  have h0 : 0 < h := by linarith
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd2 : δ^2 = min 1 (h/n)/4 := by
    unfold δ
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hd' : δ ≤ 1/2 := by nlinarith only [hd2,min_le_left (1:ℝ) (h/n)]
  have ht : n*(δ^2/(h-1)) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ h1, hd2]
    linarith only [hh, (le_div_iff₀ hn).mp (min_le_right (1:ℝ) (h/n))]
  have hp : 0 ≤ 1/h := by positivity
  have hp' : 1/h ≤ 1 := (div_le_one h0).mpr (by linarith)
  have hq : 0 ≤ (1+δ)/h := by positivity
  have hq3 : (1+δ)/h ≤ 3/4 := (div_le_iff₀ h0).mpr (by linarith)
  have hq' : (1+δ)/h ≤ 1 := by linarith
  have he : (1-1/h)/(1/h) - (1-(1+δ)/h)/((1+δ)/h) = h*δ/(1+δ) := by
    field_simp
    ring
  have hg : h*δ/((3:ℝ)/2) ≤ h*δ/(1+δ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine ⟨1/h,(1+δ)/h,hp,hp',hq,hq',le_rfl, div_le_div_of_nonneg_right (by linarith) h0.le,hq3,?_⟩
  intro f
  have hv : (batch (coin (1/h) hp hp') n).eval (fun t => density (alternative h δ) t ^ 2) ≤ 2 := by
    rw [density_sq, tilt_moment hh]
    exact second_product _ (by positivity) n ht
  have hb := risk_change _ _ _ (change_batch _ _ _ (tilt hh hp hp' hq hq') n) hv
    ((1-1/h)/(1/h)) ((1-(1+δ)/h)/((1+δ)/h)) f
  rw [he] at hb
  unfold flipRisk
  have hg2 := pow_le_pow_left₀ (by positivity) hg 2
  rw [div_pow, mul_pow, hd2] at hg2
  have hl := le_trans hg2 hb
  rw [div_le_iff₀ (by norm_num : 0 < ((3:ℝ)/2)^2)] at hl
  linarith only [hl]

end

-- Target comparisons and dependency checks.
example : ∀ {A : Type} (p : Law A) (f g : A → ℝ), p.eval (fun x => f x+g x) = p.eval f + p.eval g := FrontierRL.Cycles.plus
#print axioms FrontierRL.Cycles.plus
example : ∀ {A : Type} (p : Law A) (f g : A → ℝ), p.eval (fun x => f x-g x) = p.eval f - p.eval g := FrontierRL.Cycles.minus
#print axioms FrontierRL.Cycles.minus
example : ∀ {A : Type} (p : Law A) (c : ℝ) (f : A → ℝ), p.eval (fun x => c*f x) = c*p.eval f := FrontierRL.Cycles.scale
#print axioms FrontierRL.Cycles.scale
example : ∀ {A : Type} (p : Law A) (c : ℝ) (f : A → ℝ), p.eval (fun x => f x*c) = p.eval f*c := FrontierRL.Cycles.factor
#print axioms FrontierRL.Cycles.factor
example : ∀ {A : Type} (p : Law A) (n : ℕ) (f : List A → ℝ), (batch p (n+1)).eval f = p.eval (fun x => (batch p n).eval fun t => f (x::t)) := FrontierRL.Cycles.batch_succ
#print axioms FrontierRL.Cycles.batch_succ
example : ∀ {A : Type}, ∀ (p : Law A) (c : ℝ) (f : A → ℝ) (_h : ∀ x, f x ≤ c), p.eval f ≤ c := FrontierRL.Cycles.expect_le
#print axioms FrontierRL.Cycles.expect_le
example : ∀ {A : Type}, ∀ (p : Law A) (f : A → ℝ) (_h : ∀ x, 0 ≤ f x), 0 ≤ p.eval f := FrontierRL.Cycles.expect_pos
#print axioms FrontierRL.Cycles.expect_pos
example : ∀ (P : Prop) [Decidable P], 0 ≤ flag P := FrontierRL.Cycles.flag_pos
#print axioms FrontierRL.Cycles.flag_pos
example : ∀ {A : Type}, ∀ (L C : A → ℝ) {r : ℝ} (_hr : r < 0) (xs : List A), full L C r xs = 0 := FrontierRL.Cycles.full_neg
#print axioms FrontierRL.Cycles.full_neg
example : ∀ {A : Type}, ∀ (L C : A → ℝ) (_h : ∀ x, 0 ≤ C x) (r : ℝ) (xs : List A), 0 ≤ full L C r xs := FrontierRL.Cycles.full_pos
#print axioms FrontierRL.Cycles.full_pos
example : ∀ {B : Type}, ∀ (p : Law B) (L C : B → ℝ) (_hc : p.eval C = 0) (k : ℕ) (r : ℝ), (batch p k).eval (full L C r) = 0 := FrontierRL.Cycles.full_mean
#print axioms FrontierRL.Cycles.full_mean
example : ∀ {B : Type}, ∀ (p : Law B) (L C : B → ℝ) (_hc : p.eval C = 0) (k : ℕ) (r : ℝ), (batch p k).eval (fun t => full L C r t ^ 2) = (batch p k).eval (full L (fun x => C x ^ 2) r) := FrontierRL.Cycles.full_sq
#print axioms FrontierRL.Cycles.full_sq
example : ∀ {B : Type}, ∀ (p : Law B) (L G : B → ℝ) {v : ℝ} (_hv : p.eval G ≤ v*p.eval L) (k : ℕ) (r : ℝ), (batch p k).eval (full L G r) ≤ v*(batch p k).eval (full L L r) := FrontierRL.Cycles.full_bound
#print axioms FrontierRL.Cycles.full_bound
example : ∀ {B : Type}, ∀ (p : Law B) (L : B → ℝ) {n H : ℝ} (_hH : 0 ≤ H) (_hl : ∀ x, 1 ≤ L x) (_he : ∀ r, 0 ≤ r → r ≤ n → p.eval (excess L r H) ≤ 0) (k : ℕ) (r : ℝ) (_hr : r ≤ n), (batch p k).eval (full L L r) ≤ max r 0 + H := FrontierRL.Cycles.mean_span
#print axioms FrontierRL.Cycles.mean_span
example : ∀ {B : Type}, ∀ (L C : B → ℝ) (_hl : ∀ x, 1 ≤ L x) (r : ℝ) (xs : List B), (full L C r xs - total C (record L r xs))^2 ≤ full L (fun x => C x^2) r xs := FrontierRL.Cycles.full_gap
#print axioms FrontierRL.Cycles.full_gap
example : ∀ {B : Type}, ∀ (p : Law B) (L C : B → ℝ) (_hl : ∀ x, 1 ≤ L x) {v : ℝ} (_hc : p.eval C = 0) (_hv : p.eval (fun x => C x^2) ≤ v*p.eval L) (k : ℕ) (r : ℝ), (batch p k).eval (fun t => total C (record L r t)^2) ≤ 4*v*(batch p k).eval (full L L r) := FrontierRL.Cycles.drop_last
#print axioms FrontierRL.Cycles.drop_last
example : ∀ {B : Type}, ∀ (L : B → ℝ) (_hl : ∀ x, 1 ≤ L x) (t : List B), 0 ≤ total L t := FrontierRL.Cycles.total_pos
#print axioms FrontierRL.Cycles.total_pos
example : ∀ {B : Type}, ∀ (p : Law B) (L : B → ℝ) (_hl : ∀ x, 1 ≤ L x) {n a q : ℝ} (_ha : 0 ≤ a) (_hq : 0 ≤ q) (_hc : ∀ r, a < r → r ≤ n → p.eval (tailCost L r a q) ≤ 0) (k : ℕ) (r : ℝ) (_hr : r ≤ n) (_hk : r ≤ k), (batch p k).eval (fun t => flag (total L (record L r t) < r-a)) ≤ q := FrontierRL.Cycles.miss
#print axioms FrontierRL.Cycles.miss
example : ∀ {B : Type}, ∀ (L : B → ℝ) (_hl : ∀ x, 1 ≤ L x) {n r : ℝ} (_hn : 0 ≤ n) (_hr : r ≤ n) (t : List B), total L (record L r t) ≤ n ∧ (∀ x ∈ record L r t, L x ≤ n) := FrontierRL.Cycles.span_le
#print axioms FrontierRL.Cycles.span_le
example : ∀ {B : Type}, ∀ (L Y : B → ℝ) (t : List B) (_hl : ∀ x, 1 ≤ L x) (_hy : ∀ x, |Y x| ≤ L x), |avg L Y t| ≤ 1 := FrontierRL.Cycles.estimate_mean
#print axioms FrontierRL.Cycles.estimate_mean
example : ∀ {B : Type}, ∀ (L Y : B → ℝ) (_hl : ∀ x, 1 ≤ L x) (_hy : ∀ x, |Y x| ≤ L x) {b : ℝ} (_hb : |b| ≤ 1) (x : B), |gap L Y b x| ≤ 2*L x := FrontierRL.Cycles.gap_le
#print axioms FrontierRL.Cycles.gap_le
example : ∀ {B : Type}, ∀ (L Y : B → ℝ) (t : List B) (_hl : ∀ x, 1 ≤ L x) (_hy : ∀ x, |Y x| ≤ L x) {n : ℝ} (_hn : 0 ≤ n) (_h : ∀ x ∈ t, L x ≤ n), 0 ≤ statistic L Y t ∧ statistic L Y t ≤ 4*n := FrontierRL.Cycles.estimate_le
#print axioms FrontierRL.Cycles.estimate_le
example : ∀ {B : Type}, ∀ (f g L : B → ℝ) (t : List B) (z : ℝ) (_h : ∀ x ∈ t, f x = g x-z*L x), total f t = total g t-z*total L t := FrontierRL.Cycles.total_congr
#print axioms FrontierRL.Cycles.total_congr
example : ∀ {B : Type}, ∀ (L Y : B → ℝ) (t : List B) (_hl : ∀ x, 1 ≤ L x) (_hy : ∀ x, |Y x| ≤ L x) {b c : ℝ} (_hb : |b| ≤ 1) (_hc : |c| ≤ 1), |powerAt L Y b t - powerAt L Y c t| ≤ 4*|b-c| * total (fun x => L x^2) t := FrontierRL.Cycles.power_diff
#print axioms FrontierRL.Cycles.power_diff
example : ∀ {B : Type}, ∀ (L Y D F G : B → ℝ) {n μ κ ρ H : ℝ} (_hc : Centers L Y D F G n μ κ ρ) (_hρ : ρ ≤ 2*H) (t : List B) (_h : ∀ x ∈ t, L x ≤ n) (_hw : 0 < total L t), total L t * |statistic L Y t - κ| ≤ |total F t| + 8 * |total G t| + 8*H*|total D t| := FrontierRL.Cycles.centered
#print axioms FrontierRL.Cycles.centered
example : ∀ (a b c H : ℝ), (|a|+8*|b|+8*H*|c|)^2 ≤ 3*a^2+192*b^2+192*H^2*c^2 := FrontierRL.Cycles.three_sq
#print axioms FrontierRL.Cycles.three_sq
example : ∀ {B : Type}, ∀ (L Y : B → ℝ) (t : List B) {n H κ : ℝ} (_hn : 0 ≤ n) (_hnH : n ≤ H) (_hl : ∀ x, 1 ≤ L x) (_hy : ∀ x, |Y x| ≤ L x) (_h : ∀ x ∈ t, L x ≤ n) (_hk : 0 ≤ κ) (_hkH : κ ≤ 8*H), (statistic L Y t-κ)^2 ≤ 64*H^2 := FrontierRL.Cycles.crude
#print axioms FrontierRL.Cycles.crude
example : ∀ {B : Type}, ∀ (L Y D F G : B → ℝ) {n μ κ ρ H d : ℝ} (_hc : Centers L Y D F G n μ κ ρ) (_hρ : ρ ≤ 2*H) (_hn : 0 < n) (_hh : H ≤ n) (_hk : 0 ≤ κ) (_hkH : κ ≤ 8*H) (t : List B) (_h : ∀ x ∈ t, L x ≤ n), n^2 * (statistic L Y t-κ)^2 ≤ 12*(total F t)^2 + 768*(total G t)^2 + (768*H^2)*(total D t)^2 + (64*n^4)*(flag (n/4 < d) + flag (total L t < n-d-n/4)) := FrontierRL.Cycles.pathwise
#print axioms FrontierRL.Cycles.pathwise
example : ∀ {n H : ℝ} (_hn : 0 < n), (n/4)^3 * qMiss n H = 6*H^3 := FrontierRL.Cycles.q_scale
#print axioms FrontierRL.Cycles.q_scale
example : ∀ {B : Type}, ∀ (p : Law B) (L : B → ℝ) {n H : ℝ} (_hn : 0 < n) (_h : ∀ u, 0 ≤ u → u ≤ n → p.eval (tailThird L u H) ≤ 0) (r : ℝ) (_hr : n/4 < r) (_hrn : r ≤ n), p.eval (tailCost L r (n/4) (qMiss n H)) ≤ 0 := FrontierRL.Cycles.residual
#print axioms FrontierRL.Cycles.residual
example : ∀ {B : Type}, ∀ (p : Law B) (d : B → ℝ) (_hd : ∀ x, 0 ≤ d x) {n H : ℝ} (_hn : 0 < n) (_h : p.eval (fun x => d x^3) ≤ 6*H^3), p.eval (fun x => flag (n/4 < d x)) ≤ qMiss n H := FrontierRL.Cycles.initial
#print axioms FrontierRL.Cycles.initial
example : ∀ {B : Type}, ∀ (p : Law B) (L C : B → ℝ) {n H v : ℝ} (_hn : 0 < n) (_hH : 0 ≤ H) (_hh : H ≤ n) (_hl : ∀ x, 1 ≤ L x) (_he : ∀ r, 0 ≤ r → r ≤ n → p.eval (excess L r H) ≤ 0) (_hv : 0 ≤ v) (_hc : p.eval C = 0) (_hv' : p.eval (fun x => C x^2) ≤ v*p.eval L) (k : ℕ) {r : ℝ} (_hr : r ≤ n), (batch p k).eval (fun t => total C (record L r t)^2) ≤ 8*v*n := FrontierRL.Cycles.spend
#print axioms FrontierRL.Cycles.spend
example : ∀ {B : Type}, ∀ (p : Law B) (L Y D F G : B → ℝ) {n H μ κ ρ d : ℝ} (_a : Assumptions p L Y D F G n H μ κ ρ) (_hn : 0 < n) (_hH : 0 ≤ H) (_hh : H ≤ n) (k : ℕ) (_hk : n ≤ k) (_hd : 0 ≤ d), n^2 * conditional p L Y k n κ d ≤ 294912*H^3*n + (64*n^4)*(flag (n/4 < d)+qMiss n H) := FrontierRL.Cycles.conditional_mse
#print axioms FrontierRL.Cycles.conditional_mse
example : ∀ {B Z : Type}, ∀ (p : Law B) (L Y D F G : B → ℝ) {n H μ κ ρ : ℝ} (_a : Assumptions p L Y D F G n H μ κ ρ) (_hn : 0 < n) (_hH : 0 ≤ H) (k : ℕ) (_hk : n ≤ k) (delay : Law Z) (d : Z → ℝ) (_hd : ∀ z, 0 ≤ d z) (_h3 : delay.eval (fun z => d z^3) ≤ 6*H^3), delay.eval (fun z => conditional p L Y k n κ (d z)) ≤ 2^19*H^2*min 1 (H/n) := FrontierRL.Cycles.fixed_record_mse
#print axioms FrontierRL.Cycles.fixed_record_mse
example : ∀ {B : Type}, ∀ (p q : Law B) (z : B → ℝ) (_hz : ∀ f, p.eval (fun x => z x*f x) = q.eval f) (k : ℕ) (f : List B → ℝ), (batch p k).eval (fun t => density z t*f t) = (batch q k).eval f := FrontierRL.Cycles.change_batch
#print axioms FrontierRL.Cycles.change_batch
example : ∀ {B : Type}, ∀ (p : Law B) (z : B → ℝ) (k : ℕ), (batch p k).eval (fun t => density z t ^ 2) = (p.eval (fun x => z x ^ 2))^k := FrontierRL.Cycles.density_sq
#print axioms FrontierRL.Cycles.density_sq
example : ∀ {B : Type}, ∀ (p q : Law B) (z : B → ℝ) (_hz : ∀ f, p.eval (fun x => z x*f x) = q.eval f) (_h2 : p.eval (fun x => z x^2) ≤ 2) (u v : ℝ) (f : B → ℝ), (u-v)^2 ≤ 3 * (p.eval (fun x => (f x-u)^2) + q.eval (fun x => (f x-v)^2)) := FrontierRL.Cycles.risk_change
#print axioms FrontierRL.Cycles.risk_change
example : ∀ (x : ℝ) (_hx : 0 ≤ x) (k : ℕ) (_hk : k*x ≤ 1/2), (1+x)^k ≤ 2 := FrontierRL.Cycles.second_product
#print axioms FrontierRL.Cycles.second_product
example : ∀ {h δ : ℝ} (_hh : 2 ≤ h) (hp : 0 ≤ 1/h) (hp' : 1/h ≤ 1) (hq : 0 ≤ (1+δ)/h) (hq' : (1+δ)/h ≤ 1) (f : Bool → ℝ), (coin (1/h) hp hp').eval (fun x => alternative h δ x*f x) = (coin ((1+δ)/h) hq hq').eval f := FrontierRL.Cycles.tilt
#print axioms FrontierRL.Cycles.tilt
example : ∀ {h δ : ℝ} (_hh : 2 ≤ h) (hp : 0 ≤ 1/h) (hp' : 1/h ≤ 1), (coin (1/h) hp hp').eval (fun x => alternative h δ x ^ 2) = 1+δ^2/(h-1) := FrontierRL.Cycles.tilt_moment
#print axioms FrontierRL.Cycles.tilt_moment
example : ∀ (h : ℝ) (_hh : 2 ≤ h) (n : ℕ) (_hn : 0 < (n:ℝ)), ∃ p q : ℝ, ∃ (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1), 1/h ≤ p ∧ p ≤ q ∧ q ≤ 3/4 ∧ ∀ f : List Bool → ℝ, h^2/27 * min 1 (h/n) ≤ flipRisk p hp hp' n f + flipRisk q hq hq' n f := FrontierRL.Cycles.two_records
#print axioms FrontierRL.Cycles.two_records

end FrontierRL.Cycles

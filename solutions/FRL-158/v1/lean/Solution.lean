import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Broom158
noncomputable section

-- Inclusion-exclusion over k remote leaves, retaining the empty term.
def alt : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | k+1, f => alt k f - alt k (fun j => f (j+1))

lemma alt_const (k : ℕ) (c : ℝ) : alt (k+1) (fun _ => c) = 0 := by
  rw [alt, sub_self]

lemma alt_sub (k : ℕ) (f g : ℕ → ℝ) :
    alt k (fun j => f j - g j) = alt k f - alt k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [alt, ih, ih (fun j => f (j+1)) (fun j => g (j+1)), alt, alt]; ring

lemma alt_add (k : ℕ) (f g : ℕ → ℝ) :
    alt k (fun j => f j + g j) = alt k f + alt k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [alt, ih, ih (fun j => f (j+1)) (fun j => g (j+1)), alt, alt]; ring

lemma alt_mul (k : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    alt k (fun j => c * f j) = c * alt k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [alt, ih, ih (fun j => f (j+1)), alt]; ring

def R (k : ℕ) (a c : ℝ) := alt k (fun j => 1/(a+c*(j:ℝ)))

lemma recursion (k : ℕ) (a c : ℝ) :
    R (k+1) a c = R k a c - R k (a+c) c := by
  rw [R, alt]
  unfold R
  congr 1
  apply congrArg (alt k)
  funext j
  push_cast
  ring

lemma shift (k : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    R k (a+c) c = a / (a+((k:ℝ)+1)*c) * R k a c := by
  induction k generalizing a with
  | zero =>
    simp only [R, alt, Nat.cast_zero, mul_zero, add_zero, zero_add, one_mul]
    field_simp
  | succ k ih =>
    rw [recursion, recursion, ih (add_pos ha hc), ih ha]
    push_cast
    field_simp
    ring

lemma recur (k : ℕ) {c : ℝ} (hc : 0 < c) :
    R (k+1) 1 c = R k 1 c * (1 - 1/(1+((k:ℝ)+1)*c)) := by
  rw [recursion, shift k one_pos hc]
  ring

lemma harmonic_term (k : ℕ) : R k 1 1 = 1 / ((k:ℝ)+1) := by
  induction k with
  | zero => norm_num [R, alt]
  | succ k ih =>
    rw [recur k one_pos, ih]
    push_cast
    field_simp
    ring

def harmonic : ℕ → ℝ
  | 0 => 0
  | k+1 => harmonic k + 1/((k:ℝ)+1)

lemma interval (k : ℕ) {c : ℝ} (hc : 0 < c) : 0 ≤ R k 1 c ∧ R k 1 c ≤ 1 := by
  induction k with
  | zero => norm_num [R,alt]
  | succ k ih =>
    rw [recur k hc]
    have h : 0 ≤ 1-1/(1+((k:ℝ)+1)*c) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    exact ⟨mul_nonneg ih.1 h, mul_le_one₀ ih.2 h (by
      linarith [show 0 < 1/(1+((k:ℝ)+1)*c) by positivity])⟩

lemma lower (k : ℕ) {c : ℝ} (hc : 0 < c) :
    1 - harmonic k / c ≤ R k 1 c := by
  induction k with
  | zero => norm_num [R,alt,harmonic]
  | succ k ih =>
    rw [recur k hc, harmonic, add_div]
    have h := (interval k hc).2
    have hu : R k 1 c * (1/(1+((k:ℝ)+1)*c)) ≤ 1/((k:ℝ)+1)/c := by
      rw [show 1/((k:ℝ)+1)/c = 1/(((k:ℝ)+1)*c) by field_simp, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((k:ℝ)+1)*c)]
    linarith

lemma increasing (k : ℕ) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    R k 1 a ≤ R k 1 c := by
  have hc : 0 < c := ha.trans_le hac
  induction k with
  | zero => simp [R,alt]
  | succ k ih =>
    rw [recur k ha, recur k hc]
    apply mul_le_mul ih _ _ (interval k hc).1
    · rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    · rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]

-- Excursion along the stem of n edges with k leaves, j of them targeted.
def success (n : ℝ) (j : ℕ) : ℝ := j / (1 + n*j)
def duration (n k : ℝ) (j : ℕ) : ℝ := n + (2*k+n-j)/(1+n*j)
def missing (n : ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else 2 / success n j
def oneLeaf (n k w : ℝ) (j : ℕ) := (5 + duration n k j)/(w + success n j)

-- For one marked target the competing local rate changes from 1 to 3/2.
-- With two marked targets there is no change.
def delta (n : ℝ) (k : ℕ) : ℝ :=
  -alt k (fun j => missing n j + 2 * (oneLeaf n k 1 j - oneLeaf n k (3/2) j))

lemma empty_local (k : ℕ) (n : ℝ) :
    alt (k+1) (missing n) = -2*(n+harmonic (k+1)) := by
  have ht (j : ℕ) : missing n (j+1) = 2*n + 2*(1/(1+1*(j:ℝ))) := by
    simp only [missing, Nat.succ_ne_zero, if_false, success, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  induction k with
  | zero =>
    rw [alt, alt, alt, ht]
    norm_num [missing, harmonic]
    ring
  | succ k ih =>
    rw [alt, ih]
    simp_rw [ht]
    rw [alt_add, alt_const, alt_mul,
      show alt (k+1) (fun j => 1/(1+1*(j:ℝ))) = 1/(((k+1:ℕ):ℝ)+1) from harmonic_term _,
      show harmonic (k+1+1) = harmonic (k+1) + 1 / (((k+1:ℕ):ℝ)+1) from rfl]
    ring

def C (n k : ℝ) := 2*n + 2*k + 5
def V (n : ℝ) := n^2 + 5*n - 1
def coeff (n k w : ℝ) := (C n k - V n/(n+1/w))/w

lemma split (n k w : ℝ) (hn : 0 < n) (hw : 0 < w) (j : ℕ) :
    oneLeaf n k w j = V n/((n+1/w)*w) + coeff n k w * (1/(1+(n+1/w)*j)) := by
  unfold oneLeaf success duration coeff V C
  field_simp
  ring

lemma single (k : ℕ) {n w : ℝ} (hn : 0 < n) (hw : 0 < w) :
    alt (k+1) (oneLeaf n (k+1:ℕ) w) =
    coeff n (k+1:ℕ) w * R (k+1) 1 (n+1/w) := by
  conv_lhs =>
    arg 2
    rw [funext (split n (k+1:ℕ) w hn hw)]
  rw [alt_add, alt_const, zero_add, alt_mul]
  rfl

theorem formula {n : ℝ} (hn : 0 < n) {k : ℕ} (hk : 0 < k) :
    delta n k = 2*(n+harmonic k) - 2 * (coeff n k 1 * R k 1 (n+1) -
      coeff n k (3/2) * R k 1 (n+2/3)) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [delta, alt_add, empty_local k n, alt_mul, alt_sub, single k hn one_pos,
      single k hn (by norm_num : (0:ℝ)<3/2), show (1:ℝ)/(3/2)=2/3 by norm_num,
      one_div_one]
    ring


lemma harmonic_simple (k : ℕ) : harmonic k ≤ (k:ℝ) := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    rw [harmonic]
    push_cast
    have h : 1 / ((k:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      linarith [Nat.cast_nonneg (α:=ℝ) k])
    linarith

lemma harmonic_bound (k : ℕ) : harmonic k ≤ 16+(k:ℝ)/16 := by
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
    by_cases h : (k:ℝ) ≤ 15
    · have hs := harmonic_simple (k+1)
      push_cast at *
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    rw [harmonic]
    push_cast
    have h1 : 1 / ((k:ℝ)+1) ≤ 1/16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

theorem broom {n : ℕ} (hn : 64 ≤ n) : delta n (4*n) < 0 := by
  have hn' : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 0 < (n:ℝ) := by linarith
  have h1 : 0 < (n:ℝ)+1 := by positivity
  have h2 : 0 < (n:ℝ)+2/3 := by positivity
  have hh : harmonic (4*n) ≤ (n:ℝ)/2 := by
    have u := harmonic_bound (4*n)
    push_cast at u
    linarith
  have ha : 1/2 ≤ R (4*n) 1 (n+1) := by
    have u := lower (4*n) h1
    have hy : harmonic (4*n) / ((n:ℝ)+1) ≤ 1/2 := (div_le_iff₀ h1).mpr (by linarith)
    linarith
  have hb := increasing (4*n) h2 (by linarith : (n:ℝ)+2/3 ≤ n+1)
  have hc : 9*(n:ℝ) < coeff n (4*n:ℕ) 1 := by
    unfold coeff C V
    push_cast
    field_simp
    linarith
  have hd : coeff n (4*n:ℕ) (3/2) ≤ 2/3 * coeff n (4*n:ℕ) 1 := by
    have v : 0 ≤ V n := by unfold V; nlinarith
    have u : V n / ((n:ℝ)+1) ≤ V n / ((n:ℝ)+2/3) :=
      div_le_div₀ v le_rfl h2 (by linarith)
    unfold coeff
    rw [show (1:ℝ)/(3/2)=2/3 by norm_num, one_div_one]
    linarith
  have he := mul_le_mul_of_nonneg_right hd (interval (4*n) h2).1
  have hf := mul_le_mul_of_nonneg_left hb (show 0 ≤ (2:ℝ)/3 * coeff n (4*n:ℕ) 1 by linarith)
  have hg := mul_lt_mul_of_pos_right hc (show 0 < R (4*n) 1 (n+1) by linarith)
  rw [formula h (by omega)]
  linarith [mul_le_mul_of_nonneg_left ha h.le]

theorem path {n : ℝ} (hn : 5 ≤ n) : 0 < delta n 1 := by
  have ht : 0 < n := by linarith
  have hu : oneLeaf n 1 (3/2) 1 ≤ oneLeaf n 1 1 1 := by
    have hy : 0 ≤ 5 + duration n 1 1 := by
      unfold duration
      rw [Nat.cast_one]
      have hr : 0 < 2 * 1 + n - 1 := by linarith
      exact add_nonneg (by norm_num) (add_nonneg ht.le (div_nonneg hr.le (by positivity)))
    have hz : 0 < 1 + success n 1 := by unfold success; positivity
    unfold oneLeaf
    exact div_le_div₀ hy le_rfl hz (by linarith)
  have he : 2/success n 1 = 2*(n+1) := by
    unfold success
    norm_num
    ring
  have h0 : oneLeaf n 1 1 0 = 2*n+7 := by norm_num [oneLeaf, duration, success]; ring
  have h3 : oneLeaf n 1 (3/2) 0 = (2*n+7)*2/3 := by
    norm_num [oneLeaf, duration, success]
    ring
  simp only [delta, alt, Nat.cast_one, missing, if_true, Nat.one_ne_zero,
    if_false, Nat.zero_add, h0, h3, he]
  linarith

theorem equal_size (r : ℕ) :
    ∃ n m k : ℕ, r ≤ n ∧ r ≤ m ∧ 0 < k ∧ n+k = m+1 ∧
      delta n k < 0 ∧ 0 < delta m 1 := by
  refine ⟨r+64, 5*r+319, 4*(r+64), by omega, by omega, by omega, by omega, broom (by omega), ?_⟩
  apply path
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) r]


-- On a stem the hitting and length potentials are affine and quadratic.
def hit (n j i : ℝ) := i*j/(1+n*j)
def time (n k j i : ℝ) := i*(n-i) + i*(n+2*k-j)/(1+n*j)

theorem bellman {n k j : ℝ} (hn : 0 < n) (hj : 0 ≤ j) :
    (∀ i, 2*hit n j i = hit n j (i-1) + hit n j (i+1)) ∧
    (∀ i, 2*time n k j i = 2 + time n k j (i-1) + time n k j (i+1)) ∧
    (j+1)*hit n j n = hit n j (n-1) + j ∧
    (j+1)*time n k j n = time n k j (n-1) + 2*k+1-j := by
  have hu : 0 < 1+n*j := by positivity
  unfold hit time
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · ring
  · ring
  · field_simp
    ring
  · field_simp
    ring

theorem first {n k : ℝ} (j : ℕ) :
    hit n j 1 = success n j ∧ 1 + time n k j 1 = duration n k j := by
  unfold hit time success duration
  constructor <;> ring

end

example : ∀ {n k j : ℝ}, 0 < n → 0 ≤ j → (∀ i, 2*hit n j i = hit n j (i-1) + hit n j (i+1)) ∧ (∀ i, 2*time n k j i = 2 + time n k j (i-1) + time n k j (i+1)) ∧ (j+1)*hit n j n = hit n j (n-1) + j ∧ (j+1)*time n k j n = time n k j (n-1) + 2*k+1-j := FrontierRL.Broom158.bellman
#print axioms FrontierRL.Broom158.bellman
example : ∀ {n k : ℝ} (j : ℕ), hit n j 1 = success n j ∧ 1 + time n k j 1 = duration n k j := FrontierRL.Broom158.first
#print axioms FrontierRL.Broom158.first
example : ∀ {n : ℝ}, 0 < n → ∀ {k : ℕ}, 0 < k → delta n k = 2*(n+harmonic k) - 2 * (coeff n k 1 * R k 1 (n+1) - coeff n k (3/2) * R k 1 (n+2/3)) := FrontierRL.Broom158.formula
#print axioms FrontierRL.Broom158.formula
example : ∀ {n : ℕ}, 64 ≤ n → delta n (4*n) < 0 := FrontierRL.Broom158.broom
#print axioms FrontierRL.Broom158.broom
example : ∀ {n : ℝ}, 5 ≤ n → 0 < delta n 1 := FrontierRL.Broom158.path
#print axioms FrontierRL.Broom158.path
example : ∀ r : ℕ, ∃ n m k : ℕ, r ≤ n ∧ r ≤ m ∧ 0 < k ∧ n+k = m+1 ∧ delta n k < 0 ∧ 0 < delta m 1 := FrontierRL.Broom158.equal_size
#print axioms FrontierRL.Broom158.equal_size

end FrontierRL.Broom158

namespace FrontierRL.Broom158
open MeasureTheory

noncomputable section
variable {A Ω : Type}

-- Inclusion-exclusion over the actual indexed targets. This recursion includes
-- the empty sublist with positive sign. Give it a first-hit value of zero.
def signed : List A → (List A → ℝ) → ℝ
  | [], f => f []
  | x::xs, f => signed xs f - signed xs (fun s => f (x::s))

def peak (v : A → ℝ) : List A → ℝ
  | [] => 0
  | a::s => max (v a) (peak v s)

def capped (v : A → ℝ) : List A → ℝ → ℝ
  | [], c => c
  | a::s, c => capped v s (min c (v a))

def earliest (v : A → ℝ) : List A → ℝ
  | [] => 0
  | a::s => capped v s (v a)

lemma cancel_min (a b c : ℝ) :
    (c - min c b) - (min c a - min (min c a) b) = c - min c (max a b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_left ((min_le_right c a).trans h)]
    ring
  rw [max_eq_left h,min_assoc,min_eq_right h]
  ring

lemma capped_sum (v : A → ℝ) (hv : ∀ i, 0 ≤ v i) (s : List A) {c : ℝ} (hc : 0 ≤ c) :
    signed s (fun xs => capped v xs c) = c - min c (peak v s) := by
  induction s generalizing c with
  | nil => simp [peak,capped,signed,min_eq_right hc]
  | cons a s ih =>
    rw [signed,ih hc,peak]
    simp only [capped]
    rw [ih (le_min hc (hv a)), cancel_min]

theorem inclusion (v : A → ℝ) (hv : ∀ i, 0 ≤ v i) (s : List A) :
    signed s (earliest v) = -peak v s := by
  induction s with
  | nil => simp [signed,earliest,peak]
  | cons a s ih =>
    rw [signed,ih,peak]
    simp only [earliest]
    rw [capped_sum v hv s (hv a)]
    rcases le_total (v a) (peak v s) with h|h
    · rw [min_eq_left h,max_eq_right h]
      ring
    rw [min_eq_right h,max_eq_left h]
    ring

lemma signed_sub (s : List A) (f g : List A → ℝ) :
    signed s (fun x => f x - g x) = signed s f - signed s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih =>
    rw [signed,ih,ih (fun t => f (a::t)) (fun t => g (a::t)),signed,signed]
    ring

lemma by_count (s : List A) (f : List A → ℝ) (g : ℕ → ℝ)
    (hf : ∀ t, t.Sublist s → f t = g t.length) :
    signed s f = alt s.length g := by
  induction s generalizing f g with
  | nil => exact hf [] (List.Sublist.refl _)
  | cons a s ih =>
    rw [signed,List.length_cons,alt,
      ih f g (fun t ht => hf _ (ht.cons _)),
      ih (fun t => f (a::t)) (fun j => g (j+1)) (fun t ht => hf _ (ht.cons₂ _))]

variable [MeasurableSpace Ω] (μ : Measure Ω)

lemma signed_integral (s : List A) (f : Ω → List A → ℝ)
    (hf : ∀ t, t.Sublist s → Integrable (fun w => f w t) μ) :
    Integrable (fun w => signed s (f w)) μ ∧
    (∫ w, signed s (f w) ∂μ) = signed s (fun t => ∫ w, f w t ∂μ) := by
  induction s generalizing f with
  | nil => exact ⟨hf [] (List.Sublist.refl _),rfl⟩
  | cons a s ih =>
    obtain ⟨h1,h2⟩ := ih f (fun t ht => hf _ (ht.cons _))
    obtain ⟨h3,h4⟩ := ih (fun w t => f w (a::t)) (fun t ht => hf _ (ht.cons₂ _))
    simp only [signed]
    exact ⟨h1.sub h3, by rw [integral_sub h1 h3,h2,h4]⟩

def meanHit (v : Ω → A → ℝ) (s : List A) := ∫ w, earliest (v w) s ∂μ
def meanPeak (v : Ω → A → ℝ) (s : List A) := ∫ w, peak (v w) s ∂μ

theorem expected_cover (s : List A) (v : Ω → A → ℝ) (hv : ∀ w i, 0 ≤ v w i)
    (hf : ∀ t, t.Sublist s → Integrable (fun w => earliest (v w) t) μ) :
    signed s (meanHit μ v) = -meanPeak μ v s := by
  have h := (signed_integral μ s (fun w => earliest (v w)) hf).2
  simp_rw [fun w => inclusion _ (hv w), integral_neg] at h
  exact h.symm

-- The four subfamilies in the hitting-time table. The empty local set
-- includes all remote subsets. Both local targets give zero change.
def rateChange (n k : ℝ) (j : ℕ) := oneLeaf n k (3/2) j - oneLeaf n k 1 j

def table (n : ℝ) (s : List A) (u v : A) (f : List A → ℝ) :=
  ∀ t, t.Sublist s →
  f t = missing n t.length ∧
  f (u::t) = rateChange n s.length t.length ∧
  f (v::t) = rateChange n s.length t.length ∧
  f (u::v::t) = 0

theorem table_change (n : ℝ) (s : List A) (u v : A) (f : List A → ℝ)
    (h : table n s u v f) :
    signed (u::v::s) f = -delta n s.length := by
  have ht := by_count s f (missing n) (fun t ht => (h t ht).1)
  have hu := by_count s (fun t => f (u::t)) (rateChange n s.length) (fun t ht => (h t ht).2.1)
  have hv := by_count s (fun t => f (v::t)) (rateChange n s.length) (fun t ht => (h t ht).2.2.1)
  have he : signed s (fun t => f (u::v::t)) = 0 := by
    rw [by_count s _ (fun _ => (0:ℝ)) (fun t ht => (h t ht).2.2.2)]
    cases s.length with
    | zero => rfl
    | succ k => exact alt_const _ _
  rw [signed,signed,signed,ht,hu,hv,he]
  unfold delta rateChange
  rw [alt_add, alt_mul, alt_sub,alt_sub]
  ring

theorem expected_delta (n : ℝ) (s : List A) (u v : A) (x y : Ω → A → ℝ)
    (hx : ∀ w i, 0 ≤ x w i) (hy : ∀ w i, 0 ≤ y w i)
    (hf : ∀ t, t.Sublist (u::v::s) → Integrable (fun w => earliest (x w) t) μ)
    (hg : ∀ t, t.Sublist (u::v::s) → Integrable (fun w => earliest (y w) t) μ)
    (h : table n s u v (fun t => meanHit μ y t - meanHit μ x t)) :
    meanPeak μ y (u::v::s) - meanPeak μ x (u::v::s) = delta n s.length := by
  have ht := table_change n s u v _ h
  rw [signed_sub, expected_cover μ _ _ hy hg, expected_cover μ _ _ hx hf] at ht
  linarith


-- A second proof gives bounded degree and the same degree sequence. The
-- distributional inputs below are estimated by the excursions in the text.
def splitGain (k : ℕ) : ℝ := (1/2:ℝ)^k - (2/5:ℝ)^k
def terminalGain (k : ℕ) : ℝ := (1/2:ℝ)^k - (2/3:ℝ)*(2/5:ℝ)^k
def avgGain (n : ℝ) := n / ((n+1)*(3*n+2))
def cost (n K : ℝ) (k : ℕ) (D : ℝ) :=
  (5+2*(n+K))*terminalGain k + D*splitGain k

lemma gains (k : ℕ) :
    0 ≤ splitGain k ∧ 0 ≤ terminalGain k ∧ terminalGain k ≤ (1/2:ℝ)^k := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/5) (show (2:ℝ)/5 ≤ 1/2 by norm_num) k
  have hp : 0 ≤ (2/5:ℝ)^k := by positivity
  unfold splitGain terminalGain
  exact ⟨by linarith,by linarith,by linarith⟩

theorem decreasing {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : splitGain j ≤ splitGain i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply le_trans _ ih
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hi.trans hj)
    rw [hk]
    unfold splitGain
    rw [pow_succ, pow_succ, pow_add,pow_add]
    norm_num
    have h := (gains k).1
    unfold splitGain at h
    linarith [show 0 ≤ (1/2:ℝ)^k by positivity,show 0 ≤ (2/5:ℝ)^k by positivity]

-- G is geometric with success probability 1/n. Solve the two pgf recurrences.
theorem geometric {n x y : ℝ} (hn : 0 < n)
    (hx : 2*n*x = 1 + (n-1)*x) (hy : 5*n*y = 2 + 2*(n-1)*y) :
    x = 1/(n+1) ∧ x-y = avgGain n := by
  have h1 : x = 1/(n+1) := by rw [eq_div_iff (by positivity)]; linarith
  have h2 : y = 2/(3*n+2) := by rw [eq_div_iff (by positivity)]; linarith
  refine ⟨h1,?_⟩
  rw [h1,h2,avgGain]
  field_simp
  ring

lemma coupon_step (a b : ℕ) (hab : b ≤ a) :
    (a:ℝ) - b ≤ (a:ℝ) * (harmonic a - harmonic b) := by
  induction a, hab using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have hp : 0 ≤ harmonic a - harmonic b := by
      by_cases hx : a = 0
      · have hb : b = 0 := by omega
        rw [hx,hb,sub_self]
      have h : 0 < (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
      exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (by exact_mod_cast ha :
        (b:ℝ) ≤ a)).trans ih) h
    have he : ((a:ℝ)+1) * (1/((a:ℝ)+1)) = 1 := by field_simp
    rw [harmonic]
    push_cast
    linarith

theorem area64 : harmonic 64 ≤ 5 := by norm_num [harmonic]

def response (n K : ℝ) (N : Ω → ℕ) (D : Ω → ℝ) :=
  2*((∫ w, (N w:ℝ) ∂μ) - ∫ w, cost n K (N w) (D w) ∂μ)

-- B is the event that the first successful crossing covers the whole crown
-- before a return to c. On B the departure count N equals the first crossing G.
theorem negative {n : ℝ} (hn : 512 ≤ n) (G N : Ω → ℕ) (D : Ω → ℝ)
    (hc : Integrable (fun w => cost n (126+4*n) (N w) (D w)) μ)
    (hd : ∀ w, 9*n^2 ≤ D w) (hm : (∫ w, (N w:ℝ) ∂μ) ≤ n + (6+n/16)*harmonic 64)
    (B : Set Ω) (he : ∀ w ∈ B, N w = G w)
    (hb : (5/8) * avgGain n ≤ (∫ w, B.indicator (fun x => splitGain (G x)) w ∂μ)) :
    response μ n (126+4*n) N D ≤ -n/16 := by
  have hp : 0 < n := by linarith
  have hl : 1/(4*n) ≤ avgGain n := by
    rw [avgGain,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h' (w : Ω) : 9*n^2 * B.indicator (fun x => splitGain (G x)) w ≤
      cost n (126+4*n) (N w) (D w) := by
    have h1 := mul_nonneg (by positivity : 0 ≤ 5 + 2*(n+(126+4*n))) (gains (N w)).2.1
    have h2 := mul_le_mul_of_nonneg_right (hd w) (gains (N w)).1
    unfold cost
    by_cases hw : w ∈ B
    · rw [Set.indicator_of_mem hw, ← he w hw]
      linarith
    rw [Set.indicator_of_notMem hw]
    linarith [mul_nonneg (sq_nonneg n) (gains (N w)).1]
  have hpos (w : Ω) : 0 ≤ 9*n^2 * B.indicator (fun x => splitGain (G x)) w :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun x _ => (gains _).1) _)
  have hu := integral_mono_of_nonneg (Filter.Eventually.of_forall hpos) hc
    (Filter.Eventually.of_forall h')
  rw [integral_const_mul] at hu
  have he' : 9*n^2*(5/8*(1/(4*n))) = 45*n/32 := by field_simp; ring
  have hf := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 5/8)).trans hb)
    (show 0 ≤ 9*n^2 by positivity)
  unfold response
  linarith [mul_le_mul_of_nonneg_left area64 (show 0 ≤ 6+n/16 by positivity)]

theorem positive {m : ℝ} (hm : 2560 ≤ m) (G N : Ω → ℕ) (D : Ω → ℝ)
    (hg : ∀ w, 1 ≤ G w ∧ G w ≤ N w) (hd : ∀ w, D w ≤ m^2 + 252*m + 1512)
    (hn : m ≤ ∫ w, (N w:ℝ) ∂μ)
    (hi : Integrable (fun w => cost m 126 (N w) (D w)) μ)
    (ha : Integrable (fun w => (1/2:ℝ)^(G w)) μ)
    (hb : Integrable (fun w => splitGain (G w)) μ)
    (ha' : (∫ w, (1/2:ℝ)^(G w) ∂μ) = 1/(m+1))
    (hb' : (∫ w, splitGain (G w) ∂μ) = avgGain m) :
    0 < response μ m 126 N D := by
  have hp : 0 < m := by linarith
  have hc (w : Ω) : cost m 126 (N w) (D w) ≤
      3*m*(1/2:ℝ)^(G w) + (3/2*m^2)*splitGain (G w) := by
    unfold cost
    obtain ⟨h1,h2,h3⟩ := gains (N w)
    have h4 := h3.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hg w).2)
    refine add_le_add (mul_le_mul (by linarith) h4 h2 (by positivity)) ?_
    exact mul_le_mul (by nlinarith [hd w]) (decreasing (hg w).1 (hg w).2) h1 (by positivity)
  have hu := integral_mono hi ((ha.const_mul (3*m)).add (hb.const_mul (3/2*m^2))) hc
  simp only [Pi.add_apply] at hu
  rw [integral_add (ha.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul,
    ha',hb'] at hu
  have h1 : 3*m*(1/(m+1)) ≤ 3 := by field_simp; linarith
  have h2 : 3/2*m^2*avgGain m ≤ m/2 := by unfold avgGain; field_simp; nlinarith
  unfold response
  linarith

theorem subdivision (r : ℕ) :
    ∃ n m k : ℕ, r ≤ n ∧ 512 ≤ n ∧ m = 5*n ∧ n = 16*k ∧
    n + (126+64*k) = m + 126 ∧ 4 + m + 126 ≤ 5*r + 2765 := by
  refine ⟨16*((r+15)/16+32),80*((r+15)/16+32),(r+15)/16+32,?_⟩
  omega


lemma marked_parameters (r : ℕ) : 512 ≤ (16*((r+15)/16+32):ℕ) := by omega

theorem crown_budget {n M : ℝ} (hn : 512 ≤ n) (h : M ≤ (6+n/16)*harmonic 64) :
    M ≤ 3*n/8 ∧ 5/8 ≤ 1-M/n := by
  have ht : M ≤ 3*n/8 := by
    linarith [mul_le_mul_of_nonneg_left area64 (by linarith : 0 ≤ 6+n/16)]
  refine ⟨ht,?_⟩
  rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < n)]
  linarith

end


example : ∀ {A : Type} (v : A → ℝ), (∀ i, 0 ≤ v i) → ∀ s : List A, signed s (earliest v) = -peak v s := FrontierRL.Broom158.inclusion
#print axioms FrontierRL.Broom158.inclusion
example : ∀ {A Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℝ) (s : List A) (u v : A) (x y : Ω → A → ℝ), (∀ w i, 0 ≤ x w i) → (∀ w i, 0 ≤ y w i) → (∀ t, t.Sublist (u::v::s) → Integrable (fun w => earliest (x w) t) μ) → (∀ t, t.Sublist (u::v::s) → Integrable (fun w => earliest (y w) t) μ) → table n s u v (fun t => meanHit μ y t - meanHit μ x t) → meanPeak μ y (u::v::s) - meanPeak μ x (u::v::s) = delta n s.length := FrontierRL.Broom158.expected_delta
#print axioms FrontierRL.Broom158.expected_delta
example : ∀ {n x y : ℝ}, 0 < n → 2*n*x = 1 + (n-1)*x → 5*n*y = 2 + 2*(n-1)*y → x = 1/(n+1) ∧ x-y = avgGain n := FrontierRL.Broom158.geometric
#print axioms FrontierRL.Broom158.geometric
example : ∀ a b : ℕ, b ≤ a → (a:ℝ) - b ≤ (a:ℝ) * (harmonic a - harmonic b) := FrontierRL.Broom158.coupon_step
#print axioms FrontierRL.Broom158.coupon_step
example : ∀ {n M : ℝ}, 512 ≤ n → M ≤ (6+n/16)*harmonic 64 → M ≤ 3*n/8 ∧ 5/8 ≤ 1-M/n := FrontierRL.Broom158.crown_budget
#print axioms FrontierRL.Broom158.crown_budget
example : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℝ}, 512 ≤ n → ∀ (G N : Ω → ℕ) (D : Ω → ℝ), Integrable (fun w => cost n (126+4*n) (N w) (D w)) μ → (∀ w, 9*n^2 ≤ D w) → (∫ w, (N w:ℝ) ∂μ) ≤ n + (6+n/16)*harmonic 64 → ∀ B : Set Ω, (∀ w ∈ B, N w = G w) → (5/8) * avgGain n ≤ (∫ w, B.indicator (fun x => splitGain (G x)) w ∂μ) → response μ n (126+4*n) N D ≤ -n/16 := FrontierRL.Broom158.negative
#print axioms FrontierRL.Broom158.negative
example : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℝ}, 2560 ≤ m → ∀ (G N : Ω → ℕ) (D : Ω → ℝ), (∀ w, 1 ≤ G w ∧ G w ≤ N w) → (∀ w, D w ≤ m^2 + 252*m + 1512) → (m ≤ ∫ w, (N w:ℝ) ∂μ) → Integrable (fun w => cost m 126 (N w) (D w)) μ → Integrable (fun w => (1/2:ℝ)^(G w)) μ → Integrable (fun w => splitGain (G w)) μ → (∫ w, (1/2:ℝ)^(G w) ∂μ) = 1/(m+1) → (∫ w, splitGain (G w) ∂μ) = avgGain m → 0 < response μ m 126 N D := FrontierRL.Broom158.positive
#print axioms FrontierRL.Broom158.positive
example : ∀ r : ℕ, ∃ n m k : ℕ, r ≤ n ∧ 512 ≤ n ∧ m = 5*n ∧ n = 16*k ∧ n + (126+64*k) = m + 126 ∧ 4 + m + 126 ≤ 5*r + 2765 := FrontierRL.Broom158.subdivision
#print axioms FrontierRL.Broom158.subdivision

end FrontierRL.Broom158

namespace FrontierRL.Broom158
open MeasureTheory
noncomputable section

-- In the regime K ≤ n the shortcut hurts for every attached tree. Split
-- by height ≥ 2, a star with at least two leaves, and the single edge.
def regimes (n K a U : ℝ) : Prop :=
  (2 ≤ a ∧ U = 3*n^2+2*a*n) ∨
  (2 ≤ K ∧ a = 3/2 ∧ U = 3*n^2+1) ∨
  (K = 1 ∧ a = 1 ∧ U = (n+1)^2)

theorem terminal_mono {i j : ℕ} (hij : i ≤ j) : terminalGain j ≤ terminalGain i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply le_trans _ ih
    have h := (gains j).1
    unfold terminalGain
    unfold splitGain at h
    rw [pow_succ,pow_succ]
    linarith [show 0 ≤ (1/2:ℝ)^j by positivity]

theorem smallest : delta 1 1 = 1/3 := by
  norm_num [delta,alt,missing,oneLeaf,success,duration]

theorem scale_pos {n K a U : ℝ} (hn : 2 ≤ n) (hk : K ≤ n) (hr : regimes n K a U) :
    0 < U ∧ (5+2*(n+K)) * ((5*n+2)/(3*(n+1)*(3*n+2))) + U * avgGain n < n+a := by
  have hp : 0 < n := by linarith
  refine ⟨?_,?_⟩
  · rcases hr with ⟨ha,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · have : 0 < a := by linarith
      positivity
    · positivity
    · positivity
  unfold avgGain
  field_simp
  have h := mul_nonneg (sub_nonneg.mpr hk) (by positivity : 0 ≤ 5*n+2)
  rcases hr with ⟨ha,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · linarith [sq_nonneg n, mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ 3*n^2+15*n+6 by positivity)]
  · linarith [mul_pos (show 0 < n-1 by linarith)
      (show 0 < 17*n+2 by positivity)]
  · have ht : 0 ≤ n-2 := by linarith
    linarith [show 0 ≤ (n-2)^3 by positivity, sq_nonneg (n-2)]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

theorem threshold {n K a U : ℝ} (hn : 2 ≤ n) (hk : 0 ≤ K) (hkn : K ≤ n)
    (hr : regimes n K a U) (G N : Ω → ℕ) (D : Ω → ℝ)
    (hg : ∀ w, 1 ≤ G w ∧ G w ≤ N w) (hd : ∀ w, D w ≤ U)
    (hm : n+a ≤ ∫ w, (N w:ℝ) ∂μ)
    (hi : Integrable (fun w => cost n K (N w) (D w)) μ)
    (ha : Integrable (fun w => terminalGain (G w)) μ)
    (hb : Integrable (fun w => splitGain (G w)) μ)
    (ha' : (∫ w, terminalGain (G w) ∂μ) = (5*n+2)/(3*(n+1)*(3*n+2)))
    (hb' : (∫ w, splitGain (G w) ∂μ) = avgGain n) :
    0 < response μ n K N D := by
  obtain ⟨hu,h⟩ := scale_pos hn hkn hr
  have hp : 0 < n := by linarith
  have hc (w : Ω) : cost n K (N w) (D w) ≤
      (5+2*(n+K))*terminalGain (G w) + U*splitGain (G w) := by
    unfold cost
    refine add_le_add (mul_le_mul_of_nonneg_left (terminal_mono (hg w).2) (by positivity)) ?_
    exact mul_le_mul (hd w) (decreasing (hg w).1 (hg w).2) (gains _).1 hu.le
  have hv := integral_mono hi ((ha.const_mul (5+2*(n+K))).add (hb.const_mul U)) hc
  simp only [Pi.add_apply] at hv
  rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul, integral_const_mul,
    ha',hb'] at hv
  unfold response
  linarith

end


example : delta 1 1 = 1/3 := FrontierRL.Broom158.smallest
#print axioms FrontierRL.Broom158.smallest
example : ∀ {n K a U : ℝ}, 2 ≤ n → K ≤ n → regimes n K a U → 0 < U ∧ (5+2*(n+K)) * ((5*n+2)/(3*(n+1)*(3*n+2))) + U * avgGain n < n+a := FrontierRL.Broom158.scale_pos
#print axioms FrontierRL.Broom158.scale_pos
example : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n K a U : ℝ}, 2 ≤ n → 0 ≤ K → K ≤ n → regimes n K a U → ∀ (G N : Ω → ℕ) (D : Ω → ℝ), (∀ w, 1 ≤ G w ∧ G w ≤ N w) → (∀ w, D w ≤ U) → (n+a ≤ ∫ w, (N w:ℝ) ∂μ) → Integrable (fun w => cost n K (N w) (D w)) μ → Integrable (fun w => terminalGain (G w)) μ → Integrable (fun w => splitGain (G w)) μ → (∫ w, terminalGain (G w) ∂μ) = (5*n+2)/(3*(n+1)*(3*n+2)) → (∫ w, splitGain (G w) ∂μ) = avgGain n → 0 < response μ n K N D := FrontierRL.Broom158.threshold
#print axioms FrontierRL.Broom158.threshold

end FrontierRL.Broom158

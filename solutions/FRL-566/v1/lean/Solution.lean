import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace FrontierRL.Batches566

open Finset Real
noncomputable section

def UnitP (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def mix (p x y : ℝ) : ℝ := p * x + (1 - p) * y

def aff (x y : ℝ) : ℝ := √x * √y + √(1-x) * √(1-y)

theorem mix_unit {p x y : ℝ} (hp : UnitP p) (hx : UnitP x) (hy : UnitP y) :
    UnitP (mix p x y) := by
  unfold mix
  constructor
  · exact add_nonneg (mul_nonneg hp.1 hx.1) (mul_nonneg (sub_nonneg.mpr hp.2) hy.1)
  · nlinarith only [mul_nonneg hp.1 (sub_nonneg.mpr hx.2),
      mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hy.2)]

theorem mix_comp (p x y : ℝ) : 1 - mix p x y = mix p (1-x) (1-y) := by
  unfold mix
  ring

theorem sqrt_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a * √c + √b * √d ≤ √(a+b) * √(c+d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (add_nonneg ha hb), Real.sq_sqrt (add_nonneg hc hd)]
  have hid : (√a*√c+√b*√d)^2 + (√a*√d-√b*√c)^2 =
      ((√a)^2+(√b)^2)*((√c)^2+(√d)^2) := by ring
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd] at hid
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hid.le

theorem aff_mix {p q x y z t : ℝ} (hp : UnitP p) (hq : UnitP q)
    (hx : UnitP x) (hy : UnitP y) (hz : UnitP z) (ht : UnitP t) :
    √p*√q*aff x z + √(1-p)*√(1-q)*aff y t ≤ aff (mix p x y) (mix q z t) := by
  have a := sub_nonneg.mpr hp.2
  have b := sub_nonneg.mpr hq.2
  have h₁ := sqrt_pair (mul_nonneg hp.1 hx.1) (mul_nonneg a hy.1)
    (mul_nonneg hq.1 hz.1) (mul_nonneg b ht.1)
  have h₂ := sqrt_pair (mul_nonneg hp.1 (sub_nonneg.mpr hx.2))
    (mul_nonneg a (sub_nonneg.mpr hy.2)) (mul_nonneg hq.1 (sub_nonneg.mpr hz.2))
    (mul_nonneg b (sub_nonneg.mpr ht.2))
  unfold aff
  rw [mix_comp, mix_comp]
  unfold mix
  rw [Real.sqrt_mul hp.1, Real.sqrt_mul hq.1, Real.sqrt_mul a, Real.sqrt_mul b] at h₁ h₂
  linarith only [h₁, h₂]

theorem aff_self {p : ℝ} (hp : UnitP p) : aff p p = 1 := by
  unfold aff
  rw [← sq, ← sq (√(1-p)), Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]
  ring

theorem aff_le_one {p q : ℝ} (hp : UnitP p) (hq : UnitP q) : aff p q ≤ 1 := by
  have h := sqrt_pair hp.1 (sub_nonneg.mpr hp.2) hq.1 (sub_nonneg.mpr hq.2)
  simpa only [show p + (1-p) = 1 by ring, show q + (1-q) = 1 by ring, Real.sqrt_one, one_mul] using h

theorem aff_cost {x y : ℝ} (hx : UnitP x) (hy : UnitP y) :
    (√x-√y)^2 + (√(1-x)-√(1-y))^2 = 2*(1-aff x y) := by
  unfold aff
  rw [sub_sq, sub_sq, Real.sq_sqrt hx.1, Real.sq_sqrt hy.1,
    Real.sq_sqrt (sub_nonneg.mpr hx.2), Real.sq_sqrt (sub_nonneg.mpr hy.2)]
  ring

theorem root_bound {x y : ℝ} (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) :
    (√x-√y)^2 ≤ (x-y)^2 := by
  have px : 0 ≤ x := by linarith
  have py : 0 ≤ y := by linarith
  have ax : 1/2 ≤ √x := (Real.le_sqrt (by norm_num) px).mpr (by linarith)
  have ay : 1/2 ≤ √y := (Real.le_sqrt (by norm_num) py).mpr (by linarith)
  have h : (x-y)^2 = (√x-√y)^2 * (√x+√y)^2 := by
    rw [← mul_pow, show (√x-√y)*(√x+√y)=x-y by
      nlinarith only [Real.sq_sqrt px, Real.sq_sqrt py]]
  rw [h]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith))

theorem aff_small {x y d : ℝ} (hx : 1/4 ≤ x ∧ x ≤ 3/4)
    (hy : 1/4 ≤ y ∧ y ≤ 3/4) (hd : |x-y| ≤ d) : 1-aff x y ≤ d^2 := by
  have px : UnitP x := by unfold UnitP; constructor <;> linarith [hx.1,hx.2]
  have py : UnitP y := by unfold UnitP; constructor <;> linarith [hy.1,hy.2]
  have h := root_bound (x := 1-x) (y := 1-y) (by linarith [hx.2]) (by linarith [hy.2])
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hsq
  nlinarith only [aff_cost px py,h, root_bound hx.1 hy.1,hsq]

theorem reverse_root {x y : ℝ} (hx : UnitP x) (hy : UnitP y) :
    (x-y)^2 ≤ 4*(√x-√y)^2 := by
  have ax : √x ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by simpa using hx.2)
  have ay : √y ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by simpa using hy.2)
  have h : (x-y)^2 = (√x+√y)^2 * (√x-√y)^2 := by
    rw [← mul_pow, show (√x+√y)*(√x-√y)=x-y by
      nlinarith only [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]]
  rw [h]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have H := pow_le_pow_left₀ (show 0 ≤ √x+√y by positivity) (show √x+√y ≤ 2 by linarith) 2
  norm_num at H
  exact H

theorem reverse_aff {x y : ℝ} (hx : UnitP x) (hy : UnitP y) :
    (x-y)^2 ≤ 4*(1-aff x y) := by
  have H := reverse_root (x := 1-x) (y := 1-y)
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩ ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
  nlinarith only [aff_cost hx hy, reverse_root hx hy, H]

/-- A binary decision tree with at most n draws from the coin that differs
between the experiments. Common random splits consume no draw. -/
inductive Paired (p q : ℝ) : ℕ → ℝ → ℝ → Prop where
  | leaf {n : ℕ} {x : ℝ} : UnitP x → Paired p q n x x
  | coin {n : ℕ} {x y z t : ℝ} : Paired p q n x z → Paired p q n y t →
      Paired p q (n+1) (mix p x y) (mix q z t)
  | shared {n : ℕ} {x y z t s : ℝ} : UnitP s → Paired p q n x z → Paired p q n y t →
      Paired p q n (mix s x y) (mix s z t)

theorem one_step {p q x y z t r : ℝ}
    (hp : UnitP p) (hq : UnitP q) (hr : 0 ≤ r)
    (hx : UnitP x) (hy : UnitP y) (hz : UnitP z) (ht : UnitP t)
    (h : 1-aff x z ≤ r) (g : 1-aff y t ≤ r) :
    1-aff (mix p x y) (mix q z t) ≤ r + (1-aff p q) := by
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ √p*√q by positivity)
  have h₂ := mul_le_mul_of_nonneg_left g (show 0 ≤ √(1-p)*√(1-q) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (aff_le_one hp hq) hr
  have H := aff_mix hp hq hx hy hz ht
  unfold aff at *
  linarith only [h₁,h₂,h₃,H]

theorem Paired.cost {p q x y : ℝ} {n : ℕ} (test : Paired p q n x y)
    (hp : UnitP p) (hq : UnitP q) :
    UnitP x ∧ UnitP y ∧ 1-aff x y ≤ n * (1-aff p q) := by
  have h₀ := sub_nonneg.mpr (aff_le_one hp hq)
  induction test with
  | leaf h => exact ⟨h, h, by rw [aff_self h, sub_self]; positivity⟩
  | @coin m x y z t _ _ a b =>
    refine ⟨mix_unit hp a.1 b.1, mix_unit hq a.2.1 b.2.1, ?_⟩
    have H := one_step hp hq (by positivity) a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2
    push_cast
    linarith only [H]
  | shared hs _ _ a b =>
    refine ⟨mix_unit hs a.1 b.1, mix_unit hs a.2.1 b.2.1, ?_⟩
    have H := one_step hs hs (by positivity) a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2
    simpa only [aff_self hs, sub_self, add_zero] using H

theorem Paired.transfer {p q x y d r e : ℝ} {n : ℕ} (test : Paired p q n x y)
    (hp : 1/4 ≤ p ∧ p ≤ 3/4) (hq : 1/4 ≤ q ∧ q ≤ 3/4)
    (hd : |p-q| ≤ d) (hn : (n : ℝ) ≤ r) (he : 0 ≤ e)
    (budget : 4 * r * d^2 ≤ e^2) : x - y ≤ e := by
  have h := test.cost (by unfold UnitP; constructor <;> linarith [hp.1,hp.2])
    (by unfold UnitP; constructor <;> linarith [hq.1,hq.2])
  apply le_of_sq_le_sq _ he
  have hl := h.2.2.trans (mul_le_mul_of_nonneg_left (aff_small hp hq hd) (Nat.cast_nonneg n))
  have hu := hl.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  linarith only [reverse_aff h.1 h.2.1, hu, budget]

def eps : ℝ := 1 / 16777216
def wt (k i : ℕ) : ℝ := 2^i / 2^k
def root (a : ℝ) (i : ℕ) : ℝ := a ^ ((1/2:ℝ)^i)
def gap (a : ℝ) (k i : ℕ) : ℝ := eps * wt k i ^ 4 * a / (a^i * root a i)
def size (a : ℝ) (k i : ℕ) : ℝ := a^k * wt k i * gap a k i
def count (a : ℝ) (k i : ℕ) : ℝ := ↑⌊size a k i⌋₊
def groups (k : ℕ) : Finset ℕ := range (k+1)
def arms (a : ℝ) (k : ℕ) : ℝ := 1 + ∑ i ∈ groups k, count a k i
def complexity (a : ℝ) (k : ℕ) : ℝ := ∑ i ∈ groups k, count a k i / gap a k i
def large (a : ℝ) : Prop := 2^60 ≤ a

theorem eps_pos : 0 < eps := by unfold eps; norm_num

theorem large.one {a : ℝ} (ha : large a) : 1 ≤ a := by
  unfold large at ha
  linarith

theorem large.pos {a : ℝ} (ha : large a) : 0 < a := lt_of_lt_of_le zero_lt_one ha.one

theorem wt_pos (k i : ℕ) : 0 < wt k i := by unfold wt; positivity

theorem wt_last (k : ℕ) : wt k k = 1 := by unfold wt; exact div_self (by positivity)

theorem wt_step (k i : ℕ) : wt k (i+1) = 2 * wt k i := by
  unfold wt
  rw [pow_succ]
  ring

theorem wt_le {i k : ℕ} (h : i ≤ k) : wt k i ≤ 1 := by
  unfold wt
  exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)

theorem weight_sum (k : ℕ) : ∑ i ∈ groups k, wt k i ≤ 2 := by
  have aux (n : ℕ) : ∑ i ∈ range n, wt k i = wt k n - wt k 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, wt_step]; ring
  unfold groups
  rw [aux, wt_step, wt_last]
  linarith [wt_pos k 0]

theorem root_pos {a : ℝ} (ha : large a) (i : ℕ) : 0 < root a i :=
  Real.rpow_pos_of_pos ha.pos _

theorem root_zero (a : ℝ) : root a 0 = a := by simp [root]

theorem root_step {a : ℝ} (ha : large a) (i : ℕ) : root a (i+1)^2 = root a i := by
  unfold root
  rw [← Real.rpow_mul_natCast ha.pos.le, pow_succ]
  push_cast
  congr 1
  ring

theorem root_succ {a : ℝ} (ha : large a) (i : ℕ) : root a (i+1) ≤ √a := by
  rw [Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le ha.one
  exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)

theorem root_scale {a : ℝ} (ha : large a) (i : ℕ) :
    1073741824 * root a (i+1) ≤ a := by
  have h : (1073741824:ℝ) ≤ √a := (Real.le_sqrt (by norm_num) ha.pos.le).mpr
    (by unfold large at ha; linarith)
  exact (mul_le_mul h (root_succ ha i) (root_pos ha _).le (Real.sqrt_nonneg _)).trans
    (Real.mul_self_sqrt ha.pos.le).le

theorem gap_pos {a : ℝ} (ha : large a) (k i : ℕ) : 0 < gap a k i :=
  div_pos (mul_pos (mul_pos eps_pos (pow_pos (wt_pos k i) _)) ha.pos)
    (mul_pos (pow_pos ha.pos _) (root_pos ha _))

theorem gap_step {a : ℝ} (ha : large a) (k i : ℕ) :
    a * gap a k (i+1) = 16 * root a (i+1) * gap a k i := by
  have ha' := ha.pos
  have hr := root_pos ha (i+1)
  unfold gap
  rw [wt_step, pow_succ a, ← root_step ha i]
  field_simp
  ring

theorem gap_half {a : ℝ} (ha : large a) (k i : ℕ) :
    2 * gap a k (i+1) ≤ gap a k i := by
  apply le_of_mul_le_mul_left _ ha.pos
  rw [mul_left_comm, gap_step ha k i]
  have h : 32 * root a (i+1) ≤ a := by linarith [root_scale ha i, root_pos ha (i+1)]
  linarith only [mul_le_mul_of_nonneg_right h (gap_pos ha k i).le]

theorem gap_anti {a : ℝ} (ha : large a) (k : ℕ) : Antitone (gap a k) := by
  apply antitone_nat_of_succ_le
  intro i
  linarith [gap_half ha k i, gap_pos ha k (i+1)]

theorem gap_initial {a : ℝ} (ha : large a) (k : ℕ) : gap a k 0 = eps * wt k 0 ^ 4 := by
  have h := ha.pos
  unfold gap
  rw [root_zero, pow_zero, one_mul, mul_div_cancel_right₀ _ h.ne']

theorem gap_small {a : ℝ} (ha : large a) (k i : ℕ) : gap a k i ≤ eps := by
  apply (gap_anti ha k (Nat.zero_le i)).trans
  rw [gap_initial ha]
  exact mul_le_of_le_one_right eps_pos.le
    (pow_le_one₀ (wt_pos k 0).le (wt_le (Nat.zero_le k)))

theorem gap_last {a : ℝ} (ha : large a) (k : ℕ) :
    a^k * gap a k k = eps * a / root a k := by
  have hp := ha.pos
  have hr := root_pos ha k
  unfold gap
  rw [wt_last]
  field_simp

theorem size_anti {a : ℝ} (ha : large a) (k : ℕ) : Antitone (size a k) := by
  apply antitone_nat_of_succ_le
  intro i
  unfold size
  rw [wt_step, show a^k * (2 * wt k i) * gap a k (i+1) =
    a^k * wt k i * (2 * gap a k (i+1)) by ring]
  exact mul_le_mul_of_nonneg_left (gap_half ha _ _) (mul_pos (pow_pos ha.pos _) (wt_pos _ _)).le

theorem size_min {a : ℝ} {k i : ℕ} (ha : large a) (hk : 1 ≤ k) (hi : i ≤ k) :
    64 ≤ size a k i := by
  apply le_trans _ (size_anti ha k hi)
  unfold size
  rw [wt_last, mul_one, gap_last ha]
  apply (le_div_iff₀ (root_pos ha k)).mpr
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  unfold eps
  linarith only [root_scale ha j]

theorem count_bounds {a : ℝ} {k i : ℕ} (ha : large a) (hk : 1 ≤ k) (hi : i ≤ k) :
    64 ≤ count a k i ∧ size a k i ≤ 2 * count a k i ∧ count a k i ≤ size a k i := by
  have h := size_min ha hk hi
  have l : (64:ℕ) ≤ ⌊size a k i⌋₊ := Nat.le_floor (by simpa using h)
  have g : (64:ℝ) ≤ count a k i := by unfold count; exact_mod_cast l
  refine ⟨g, ?_, Nat.floor_le (by linarith)⟩
  unfold count at *
  linarith only [Nat.lt_floor_add_one (size a k i), g]

theorem complexity_bound {a : ℝ} {k : ℕ} (ha : large a) (hk : 1 ≤ k) :
    complexity a k ≤ 2 * a^k := by
  calc
    _ ≤ ∑ i ∈ groups k, a^k * wt k i := by
      apply sum_le_sum
      intro i hi
      apply (div_le_iff₀ (gap_pos ha _ _)).mpr
      exact (count_bounds ha hk (Nat.le_of_lt_succ (mem_range.mp hi))).2.2
    _ = a^k * ∑ i ∈ groups k, wt k i := (mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (weight_sum k) (pow_pos ha.pos _).le

theorem arms_bounds {a : ℝ} {k : ℕ} (ha : large a) (hk : 1 ≤ k) :
    2 ≤ arms a k ∧ arms a k ≤ a^k := by
  have hq : 2 ≤ a^k := calc
    _ ≤ a := by unfold large at ha; linarith
    _ = a^1 := (pow_one a).symm
    _ ≤ _ := pow_le_pow_right₀ ha.one hk
  unfold arms
  constructor
  · have hs : count a k k ≤ ∑ i ∈ groups k, count a k i :=
      single_le_sum (f := fun i => count a k i)
        (fun i _ => Nat.cast_nonneg _) (by simp [groups])
    linarith [(count_bounds ha hk (le_refl k)).1]
  · have hs : ∑ i ∈ groups k, count a k i ≤ eps * complexity a k := by
      unfold complexity
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_right (gap_small ha k i)
        (div_nonneg (show 0 ≤ count a k i from Nat.cast_nonneg _) (gap_pos ha k i).le)
      rwa [mul_div_cancel₀ _ (gap_pos ha k i).ne'] at h
    have ht := mul_le_mul_of_nonneg_left (complexity_bound ha hk) eps_pos.le
    unfold eps at hs ht
    linarith

def threshold (a : ℝ) (k i : ℕ) : ℝ :=
  32 * a^k * a^i / (wt k (i-1) * count a k (i-1))

theorem threshold_pos {a : ℝ} {k i : ℕ} (ha : large a) (hk : 1 ≤ k)
    (hi : i ≤ k+1) : 0 < threshold a k i := by
  have hc : 64 ≤ count a k (i-1) := (count_bounds ha hk (by omega)).1
  exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos ha.pos _)) (pow_pos ha.pos _))
    (mul_pos (wt_pos _ _) (by linarith))

theorem last_threshold {a : ℝ} {k : ℕ} (ha : large a) (hk : 1 ≤ k) :
    threshold a k (k+1) ≤ a^(2*k+1)/2 := by
  unfold threshold
  rw [Nat.add_sub_cancel, wt_last, one_mul]
  have h := (count_bounds ha hk (le_refl k)).1
  apply (div_le_iff₀ (by linarith : 0 < count a k k)).mpr
  rw [show 2*k+1 = k+(k+1) by omega, pow_add a k (k+1)]
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos (pow_pos ha.pos k)
    (pow_pos ha.pos (k+1))).le]

theorem gap_recurrence {a : ℝ} (ha : large a) (k i : ℕ) :
    a^(i+1) * gap a k (i+1)^2 = 256 * eps * wt k i ^ 4 * gap a k i := by
  have hp := ha.pos
  have hr := root_pos ha (i+1)
  unfold gap
  rw [wt_step, pow_succ a i, ← root_step ha i]
  field_simp
  ring

theorem transfer_ratio {a : ℝ} (ha : large a) (k i : ℕ) :
    256 * a^i * gap a k i^2 ≤ (wt k i / 32)^2 * wt k (i-1)^2 * gap a k (i-1) := by
  cases i with
  | zero =>
    rw [Nat.zero_sub, gap_initial ha, pow_zero]
    unfold eps
    have h : 0 ≤ wt k 0 ^ 8 := by positivity
    linarith only [h]
  | succ i =>
    rw [mul_assoc, gap_recurrence ha, Nat.add_sub_cancel, wt_step]
    unfold eps
    exact (show _ = _ by ring).le

theorem transfer_budget {a : ℝ} {k i : ℕ} (ha : large a) (hk : 1 ≤ k)
    (hi : i ≤ k) : 4 * threshold a k i * gap a k i^2 ≤ (wt k i / 32)^2 := by
  have hc := (count_bounds ha hk (show i-1 ≤ k by omega))
  have hn : 0 < count a k (i-1) := by linarith [hc.1]
  have hw := wt_pos k (i-1)
  unfold threshold
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos hw hn)).mpr
  have h₁ := mul_le_mul_of_nonneg_left (transfer_ratio ha k i) (pow_pos ha.pos k).le
  have h₂ := mul_le_mul_of_nonneg_left hc.2.1 (mul_nonneg (sq_nonneg (wt k i / 32)) hw.le)
  unfold size at h₂
  linarith only [h₁,h₂]

/-- The reference experiment has at most the indicated population of pulls
in expectation. The left side counts the cost of exceeding the cap. -/
theorem cut_bound {a : ℝ} {k i : ℕ} {p q : ℝ} (ha : large a) (hk : 1 ≤ k)
    (hi : i ≤ k+1)
    (h : (p-q)*threshold a k i * count a k (i-1) ≤ 2 * a^k * a^i) :
    p - q ≤ wt k (i-1)/16 := by
  have hc := (count_bounds ha hk (show i-1 ≤ k by omega)).1
  have hn : 0 < count a k (i-1) := by linarith
  have hw := wt_pos k (i-1)
  apply le_of_mul_le_mul_right _ (mul_pos (threshold_pos ha hk hi) hn)
  rw [← mul_assoc, ← mul_assoc]
  apply h.trans
  unfold threshold
  field_simp
  exact (show _ = _ by ring).le

/-- The hidden mark is uniform over m+1 labels. Each row fixes the
unmarked experiment and all occupations before choosing that mark. -/
def Cut (p q r total : ℝ) (m : ℕ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (use : Fin n → Fin (m+1) → ℝ)
    (lost : Fin n → Fin (m+1) → Bool),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i j, 0 ≤ use i j) ∧
    (∀ i, ∑ j, use i j ≤ total) ∧ (∀ i j, lost i j = true → r ≤ use i j) ∧
    p - q = (∑ i, w i * ∑ j, (if lost i j then (1:ℝ) else 0)) / ((m:ℝ)+1)

theorem Cut.bound {p q r total : ℝ} {m : ℕ} (h : Cut p q r total m)
    (hr : 0 ≤ r) : (p-q) * r * (m:ℝ) ≤ total := by
  obtain ⟨n,w,use,lost,hw,h1,hu,ht,hl,hpq⟩ := h
  let bad := fun i j => if lost i j then (1:ℝ) else 0
  have hb (i : Fin n) : (∑ j, bad i j) * r ≤ total := by
    apply le_trans _ (ht i)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro j _
    dsimp [bad]
    split
    · rw [one_mul]
      apply hl
      assumption
    · simpa only [zero_mul] using hu i j
  have hsum : (∑ i, w i * ∑ j, bad i j) * r ≤ total := by
    calc
      _ = ∑ i, w i * ((∑ j, bad i j) * r) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)
      _ ≤ ∑ i, w i * total := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hw i)
      _ = total := by rw [← Finset.sum_mul, h1, one_mul]
  have hn : 0 ≤ p-q := by
    rw [hpq]
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    apply sum_nonneg
    intro j _
    split <;> norm_num
  apply le_trans (mul_le_mul_of_nonneg_left
    (show (m:ℝ) ≤ (m:ℝ)+1 by linarith) (mul_nonneg hn hr))
  rw [mul_right_comm, hpq, div_mul_cancel₀ _ (by positivity)]
  exact hsum

def meanAt (a : ℝ) (k i : ℕ) : ℝ := 1/2 - if i ≤ k then gap a k i else 0

theorem mean_range {a : ℝ} (ha : large a) (k i : ℕ) :
    1/4 ≤ meanAt a k i ∧ meanAt a k i ≤ 3/4 := by
  unfold meanAt
  split
  · have h := gap_small ha k i
    unfold eps at h
    constructor <;> linarith [gap_pos ha k i]
  · norm_num

theorem mean_diff {a : ℝ} {k i : ℕ} (ha : large a) (hi : i ≤ k) :
    |meanAt a k i - meanAt a k (i+1)| ≤ gap a k i := by
  unfold meanAt
  rw [if_pos hi]
  split
  · rw [abs_le]
    constructor <;> linarith [gap_half ha k i, gap_pos ha k (i+1)]
  · rw [abs_le]
    constructor <;> linarith [gap_pos ha k i]

def Limited (a : ℝ) (k i : ℕ) (p q : ℝ) : Prop :=
  Cut p q (threshold a k i) (2 * a^k * a^i) ⌊size a k (i-1)⌋₊

/-- e i is the probability of meeting the first i+1 caps in experiment i.
At step i, the same new event is viewed in two experiments that differ
only on a limited number of draws from the marked arm. -/
structure Comparisons (a : ℝ) (k : ℕ) (e : ℕ → ℝ) : Prop where
  initial : Limited a k 0 1 (e 0)
  compare : ∀ i ≤ k, ∃ q, Limited a k (i+1) (e i) q ∧
    Paired (meanAt a k i) (meanAt a k (i+1)) ⌊threshold a k i⌋₊ q (e (i+1))

theorem Comparisons.survival {a : ℝ} {k : ℕ} {e : ℕ → ℝ} (ha : large a)
    (hk : 1 ≤ k) (h : Comparisons a k e) : 3/4 ≤ e (k+1) := by
  have start := cut_bound ha hk (Nat.zero_le (k+1))
    (Cut.bound h.initial (threshold_pos ha hk (Nat.zero_le (k+1))).le)
  have step (i : ℕ) (hi : i ∈ groups k) : e i - e (i+1) ≤ 3/32 * wt k i := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨q,hq,ht⟩ := h.compare i hle
    have hp := threshold_pos ha hk (Nat.succ_le_succ hle)
    have drop := cut_bound ha hk (Nat.succ_le_succ hle) (Cut.bound hq hp.le)
    simp only [Nat.succ_sub_one] at drop
    have tail := ht.transfer (mean_range ha k i) (mean_range ha k (i+1))
      (mean_diff ha hle) (Nat.floor_le (threshold_pos ha hk (by omega : i ≤ k+1)).le)
      (div_nonneg (wt_pos k i).le (by norm_num)) (transfer_budget ha hk hle)
    linarith only [drop, tail]
  have net : ∑ i ∈ groups k, (e i - e (i+1)) ≤ ∑ i ∈ groups k, 3/32 * wt k i :=
    sum_le_sum step
  rw [← Finset.mul_sum] at net
  have tel (n : ℕ) : ∑ i ∈ range n, (e i - e (i+1)) = e 0 - e n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have heq : ∑ i ∈ groups k, (e i - e (i+1)) = e 0 - e (k+1) := tel _
  rw [heq] at net
  rw [Nat.zero_sub] at start
  linarith only [net,start,weight_sum k,wt_le (Nat.zero_le k)]

/-- Finite outcomes under the true prior. The last batch contributes a
nonnegative number of plays u t i from each ordinary group. -/
def Last (a : ℝ) (k : ℕ) (s R : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → ℕ → ℝ)
    (best : Fin n → ℝ) (ok : Fin n → Bool),
    (∀ t, 0 ≤ w t) ∧ (∀ t i, 0 ≤ u t i) ∧
    (∀ t, best t + ∑ i ∈ groups k, u t i = a^(2*k+1)) ∧
    (∀ t, ok t = true → best t ≤ threshold a k (k+1)) ∧
    s = (∑ t, w t * (if ok t then 1 else 0)) ∧
    (∑ t, w t * ∑ i ∈ groups k, u t i * gap a k i) ≤ R

theorem Last.charge {a s R : ℝ} {k : ℕ} (ha : large a) (hk : 1 ≤ k)
    (h : Last a k s R) : s * (a^(2*k+1)/2 * gap a k k) ≤ R := by
  obtain ⟨n,w,u,b,ok,hw,hu,hb,hc,rfl,hr⟩ := h
  apply le_trans _ hr
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro t _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw _)
  split
  · rename_i ht
    rw [one_mul]
    calc
      _ ≤ (∑ i ∈ groups k, u t i) * gap a k k := by
        apply mul_le_mul_of_nonneg_right _ (gap_pos ha _ _).le
        linarith only [hb t, (hc t ht).trans (last_threshold ha hk)]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (gap_anti ha k (Nat.le_of_lt_succ (mem_range.mp hi)))
          (hu t i)
  · rw [zero_mul]
    exact sum_nonneg fun i _ => mul_nonneg (hu _ i) (gap_pos ha k i).le

theorem batch_price {a R : ℝ} {k : ℕ} {e : ℕ → ℝ}
    (ha : large a) (hk : 1 ≤ k) (h : Comparisons a k e) (last : Last a k (e (k+1)) R) :
    2 ≤ arms a k ∧ arms a k ≤ a^k ∧
    3 * eps / 16 * (a^2 / root a k) * complexity a k ≤ R := by
  obtain ⟨hlo,hhi⟩ := arms_bounds ha hk
  refine ⟨hlo,hhi,?_⟩
  have p := ha.pos
  have r := root_pos ha k
  have c := eps_pos
  calc
    _ ≤ 3 * eps / 16 * (a^2 / root a k) * (2 * a^k) :=
      mul_le_mul_of_nonneg_left (complexity_bound ha hk) (by positivity)
    _ = 3/4 * (a^(2*k+1)/2 * gap a k k) := by
      rw [show 2*k+1 = k+(k+1) by omega, pow_add a k (k+1), pow_succ a k]
      rw [show gap a k k = eps * a / root a k / a^k from
        (eq_div_iff (pow_pos p k).ne').mpr (by rw [mul_comm, gap_last ha])]
      field_simp
      ring
    _ ≤ e (k+1) * (a^(2*k+1)/2 * gap a k k) :=
      mul_le_mul_of_nonneg_right (h.survival ha hk)
        (mul_nonneg (by positivity) (gap_pos ha _ _).le)
    _ ≤ R := last.charge ha hk

theorem five_batches {a R : ℝ} {e : ℕ → ℝ} (ha : large a)
    (h : Comparisons a 2 e) (last : Last a 2 (e 3) R) :
    2 ≤ arms a 2 ∧ arms a 2 ≤ a^2 ∧
    3 * eps / 16 * a^(7/4:ℝ) * complexity a 2 ≤ R := by
  have ht : a^(7/4:ℝ) = a^2 / root a 2 := by
    rw [show (7/4:ℝ) = 2 - (1/2:ℝ)^2 by norm_num, Real.rpow_sub ha.pos, Real.rpow_two]
    rfl
  rw [ht]
  exact batch_price ha (by norm_num) h last

theorem root_limit {a : ℝ} {k : ℕ} (ha : large a) (hs : a ≤ 2^((2:ℝ)^k)) :
    root a k ≤ 2 := by
  unfold root
  apply (Real.rpow_le_rpow ha.pos.le hs (by positivity : 0 ≤ (1/2:ℝ)^k)).trans
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_pow]
  norm_num

theorem quadratic_batches {a R : ℝ} {k : ℕ} {e : ℕ → ℝ}
    (ha : large a) (hk : 1 ≤ k) (hs : a ≤ 2^((2:ℝ)^k))
    (h : Comparisons a k e) (last : Last a k (e (k+1)) R) :
    3 * eps / 32 * a^2 * complexity a k ≤ R := by
  apply le_trans _ (batch_price ha hk h last).2.2
  have hx : 0 ≤ complexity a k := by
    exact sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (gap_pos ha _ _).le
  apply mul_le_mul_of_nonneg_right _ hx
  have d := div_le_div_of_nonneg_left (sq_nonneg a) (root_pos ha k) (root_limit ha hs)
  linarith only [mul_le_mul_of_nonneg_left d eps_pos.le]

theorem prefix_size {a : ℝ} (ha : large a) (n : ℕ) :
    (∑ j ∈ range n, a^(j+1)) ≤ 2*a^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ≤ a := by unfold large at ha; linarith
    rw [sum_range_succ, pow_succ a n]
    linarith only [ih, mul_le_mul_of_nonneg_left h (pow_pos ha.pos n).le]

theorem prefix_ratio {a : ℝ} (ha : large a) (n : ℕ) :
    a^(n+2) ≤ a*(∑ j ∈ range (n+1), a^(j+1)) := by
  have h : a^(n+1) ≤ ∑ j ∈ range (n+1), a^(j+1) :=
    single_le_sum (f := fun j => a^(j+1)) (fun _ _ => (pow_pos ha.pos _).le)
      (mem_range.mpr (Nat.lt_succ_self n))
  rw [pow_succ' a (n+1)]
  exact mul_le_mul_of_nonneg_left h ha.pos.le

theorem hard_label {n : ℕ} (hn : 0 < n) (risk : Fin n → ℝ) (L : ℝ)
    (h : L*(n:ℝ) ≤ ∑ i, risk i) : ∃ i, L ≤ risk i := by
  by_contra! bad
  have g := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin n)))
    ⟨⟨0, hn⟩, mem_univ _⟩ (f := risk) (g := fun _ => L) (fun i _ => bad i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at g
  exact (not_lt.mpr h) g

end

-- Target comparisons and dependency checks.
example : ∀ {p q x y z t : ℝ} (_hp : UnitP p) (_hq : UnitP q) (_hx : UnitP x) (_hy : UnitP y) (_hz : UnitP z) (_ht : UnitP t), √p*√q*aff x z + √(1-p)*√(1-q)*aff y t ≤ aff (mix p x y) (mix q z t) := FrontierRL.Batches566.aff_mix
#print axioms FrontierRL.Batches566.aff_mix
example : ∀ {x y : ℝ} (_hx : UnitP x) (_hy : UnitP y), (√x-√y)^2 + (√(1-x)-√(1-y))^2 = 2*(1-aff x y) := FrontierRL.Batches566.aff_cost
#print axioms FrontierRL.Batches566.aff_cost
example : ∀ {x y d : ℝ} (_hx : 1/4 ≤ x ∧ x ≤ 3/4) (_hy : 1/4 ≤ y ∧ y ≤ 3/4) (_hd : |x-y| ≤ d), 1-aff x y ≤ d^2 := FrontierRL.Batches566.aff_small
#print axioms FrontierRL.Batches566.aff_small
example : ∀ {x y : ℝ} (_hx : UnitP x) (_hy : UnitP y), (x-y)^2 ≤ 4*(1-aff x y) := FrontierRL.Batches566.reverse_aff
#print axioms FrontierRL.Batches566.reverse_aff
example : ∀ {p q x y z t r : ℝ} (_hp : UnitP p) (_hq : UnitP q) (_hr : 0 ≤ r) (_hx : UnitP x) (_hy : UnitP y) (_hz : UnitP z) (_ht : UnitP t) (_h : 1-aff x z ≤ r) (_g : 1-aff y t ≤ r), 1-aff (mix p x y) (mix q z t) ≤ r + (1-aff p q) := FrontierRL.Batches566.one_step
#print axioms FrontierRL.Batches566.one_step
example : ∀ {p q x y : ℝ} {n : ℕ} (_test : Paired p q n x y) (_hp : UnitP p) (_hq : UnitP q), UnitP x ∧ UnitP y ∧ 1-aff x y ≤ n * (1-aff p q) := FrontierRL.Batches566.Paired.cost
#print axioms FrontierRL.Batches566.Paired.cost
example : ∀ {p q x y d r e : ℝ} {n : ℕ} (_test : Paired p q n x y) (_hp : 1/4 ≤ p ∧ p ≤ 3/4) (_hq : 1/4 ≤ q ∧ q ≤ 3/4) (_hd : |p-q| ≤ d) (_hn : (n : ℝ) ≤ r) (_he : 0 ≤ e) (_budget : 4 * r * d^2 ≤ e^2), x - y ≤ e := FrontierRL.Batches566.Paired.transfer
#print axioms FrontierRL.Batches566.Paired.transfer
example : ∀ (k : ℕ), wt k k = 1 := FrontierRL.Batches566.wt_last
#print axioms FrontierRL.Batches566.wt_last
example : ∀ (k i : ℕ), wt k (i+1) = 2 * wt k i := FrontierRL.Batches566.wt_step
#print axioms FrontierRL.Batches566.wt_step
example : ∀ (k : ℕ), ∑ i ∈ groups k, wt k i ≤ 2 := FrontierRL.Batches566.weight_sum
#print axioms FrontierRL.Batches566.weight_sum
example : ∀ {a : ℝ} (_ha : large a) (i : ℕ), 1073741824 * root a (i+1) ≤ a := FrontierRL.Batches566.root_scale
#print axioms FrontierRL.Batches566.root_scale
example : ∀ {a : ℝ} (_ha : large a) (k i : ℕ), 2 * gap a k (i+1) ≤ gap a k i := FrontierRL.Batches566.gap_half
#print axioms FrontierRL.Batches566.gap_half
example : ∀ {a : ℝ} (_ha : large a) (k : ℕ), Antitone (gap a k) := FrontierRL.Batches566.gap_anti
#print axioms FrontierRL.Batches566.gap_anti
example : ∀ {a : ℝ} (_ha : large a) (k : ℕ), gap a k 0 = eps * wt k 0 ^ 4 := FrontierRL.Batches566.gap_initial
#print axioms FrontierRL.Batches566.gap_initial
example : ∀ {a : ℝ} (_ha : large a) (k i : ℕ), gap a k i ≤ eps := FrontierRL.Batches566.gap_small
#print axioms FrontierRL.Batches566.gap_small
example : ∀ {a : ℝ} (_ha : large a) (k : ℕ), a^k * gap a k k = eps * a / root a k := FrontierRL.Batches566.gap_last
#print axioms FrontierRL.Batches566.gap_last
example : ∀ {a : ℝ} {k i : ℕ} (_ha : large a) (_hk : 1 ≤ k) (_hi : i ≤ k), 64 ≤ size a k i := FrontierRL.Batches566.size_min
#print axioms FrontierRL.Batches566.size_min
example : ∀ {a : ℝ} {k i : ℕ} (_ha : large a) (_hk : 1 ≤ k) (_hi : i ≤ k), 64 ≤ count a k i ∧ size a k i ≤ 2 * count a k i ∧ count a k i ≤ size a k i := FrontierRL.Batches566.count_bounds
#print axioms FrontierRL.Batches566.count_bounds
example : ∀ {a : ℝ} {k : ℕ} (_ha : large a) (_hk : 1 ≤ k), complexity a k ≤ 2 * a^k := FrontierRL.Batches566.complexity_bound
#print axioms FrontierRL.Batches566.complexity_bound
example : ∀ {a : ℝ} {k : ℕ} (_ha : large a) (_hk : 1 ≤ k), 2 ≤ arms a k ∧ arms a k ≤ a^k := FrontierRL.Batches566.arms_bounds
#print axioms FrontierRL.Batches566.arms_bounds
example : ∀ {a : ℝ} {k : ℕ} (_ha : large a) (_hk : 1 ≤ k), threshold a k (k+1) ≤ a^(2*k+1)/2 := FrontierRL.Batches566.last_threshold
#print axioms FrontierRL.Batches566.last_threshold
example : ∀ {a : ℝ} (_ha : large a) (k i : ℕ), a^(i+1) * gap a k (i+1)^2 = 256 * eps * wt k i ^ 4 * gap a k i := FrontierRL.Batches566.gap_recurrence
#print axioms FrontierRL.Batches566.gap_recurrence
example : ∀ {a : ℝ} (_ha : large a) (k i : ℕ), 256 * a^i * gap a k i^2 ≤ (wt k i / 32)^2 * wt k (i-1)^2 * gap a k (i-1) := FrontierRL.Batches566.transfer_ratio
#print axioms FrontierRL.Batches566.transfer_ratio
example : ∀ {a : ℝ} {k i : ℕ} (_ha : large a) (_hk : 1 ≤ k) (_hi : i ≤ k), 4 * threshold a k i * gap a k i^2 ≤ (wt k i / 32)^2 := FrontierRL.Batches566.transfer_budget
#print axioms FrontierRL.Batches566.transfer_budget
example : ∀ {a : ℝ} {k i : ℕ} {p q : ℝ} (_ha : large a) (_hk : 1 ≤ k) (_hi : i ≤ k+1) (_h : (p-q)*threshold a k i * count a k (i-1) ≤ 2 * a^k * a^i), p - q ≤ wt k (i-1)/16 := FrontierRL.Batches566.cut_bound
#print axioms FrontierRL.Batches566.cut_bound
example : ∀ {p q r total : ℝ} {m : ℕ} (_h : Cut p q r total m) (_hr : 0 ≤ r), (p-q) * r * (m:ℝ) ≤ total := FrontierRL.Batches566.Cut.bound
#print axioms FrontierRL.Batches566.Cut.bound
example : ∀ {a : ℝ} (_ha : large a) (k i : ℕ), 1/4 ≤ meanAt a k i ∧ meanAt a k i ≤ 3/4 := FrontierRL.Batches566.mean_range
#print axioms FrontierRL.Batches566.mean_range
example : ∀ {a : ℝ} {k i : ℕ} (_ha : large a) (_hi : i ≤ k), |meanAt a k i - meanAt a k (i+1)| ≤ gap a k i := FrontierRL.Batches566.mean_diff
#print axioms FrontierRL.Batches566.mean_diff
example : ∀ {a : ℝ} {k : ℕ} {e : ℕ → ℝ} (_ha : large a) (_hk : 1 ≤ k) (_h : Comparisons a k e), 3/4 ≤ e (k+1) := FrontierRL.Batches566.Comparisons.survival
#print axioms FrontierRL.Batches566.Comparisons.survival
example : ∀ {a s R : ℝ} {k : ℕ} (_ha : large a) (_hk : 1 ≤ k) (_h : Last a k s R), s * (a^(2*k+1)/2 * gap a k k) ≤ R := FrontierRL.Batches566.Last.charge
#print axioms FrontierRL.Batches566.Last.charge
example : ∀ {a R : ℝ} {k : ℕ} {e : ℕ → ℝ} (_ha : large a) (_hk : 1 ≤ k) (_h : Comparisons a k e) (_last : Last a k (e (k+1)) R), 2 ≤ arms a k ∧ arms a k ≤ a^k ∧ 3 * eps / 16 * (a^2 / root a k) * complexity a k ≤ R := FrontierRL.Batches566.batch_price
#print axioms FrontierRL.Batches566.batch_price
example : ∀ {a R : ℝ} {e : ℕ → ℝ} (_ha : large a) (_h : Comparisons a 2 e) (_last : Last a 2 (e 3) R), 2 ≤ arms a 2 ∧ arms a 2 ≤ a^2 ∧ 3 * eps / 16 * a^(7/4:ℝ) * complexity a 2 ≤ R := FrontierRL.Batches566.five_batches
#print axioms FrontierRL.Batches566.five_batches
example : ∀ {a : ℝ} {k : ℕ} (_ha : large a) (_hs : a ≤ 2^((2:ℝ)^k)), root a k ≤ 2 := FrontierRL.Batches566.root_limit
#print axioms FrontierRL.Batches566.root_limit
example : ∀ {a R : ℝ} {k : ℕ} {e : ℕ → ℝ} (_ha : large a) (_hk : 1 ≤ k) (_hs : a ≤ 2^((2:ℝ)^k)) (_h : Comparisons a k e) (_last : Last a k (e (k+1)) R), 3 * eps / 32 * a^2 * complexity a k ≤ R := FrontierRL.Batches566.quadratic_batches
#print axioms FrontierRL.Batches566.quadratic_batches
example : ∀ {a : ℝ} (_ha : large a) (n : ℕ), (∑ j ∈ range n, a^(j+1)) ≤ 2*a^n := FrontierRL.Batches566.prefix_size
#print axioms FrontierRL.Batches566.prefix_size
example : ∀ {a : ℝ} (_ha : large a) (n : ℕ), a^(n+2) ≤ a*(∑ j ∈ range (n+1), a^(j+1)) := FrontierRL.Batches566.prefix_ratio
#print axioms FrontierRL.Batches566.prefix_ratio
example : ∀ {n : ℕ} (_hn : 0 < n) (risk : Fin n → ℝ) (L : ℝ) (_h : L*(n:ℝ) ≤ ∑ i, risk i), ∃ i, L ≤ risk i := FrontierRL.Batches566.hard_label
#print axioms FrontierRL.Batches566.hard_label

end FrontierRL.Batches566

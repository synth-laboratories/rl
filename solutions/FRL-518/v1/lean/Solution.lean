import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace FrontierRL.Judges518
open Finset Real
noncomputable section

-- Non-strict stochastic monotonicity of a single judge in rank coordinates.
-- Extend a finite list to natural indices by repeating the last row and column.
def Rows (P : ℕ → ℕ → ℝ) :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i j, P i j + P j i = 1) ∧
  ∀ i j, i ≤ j → ∀ k, P j k ≤ P i k

def inside (e i : ℕ) := i = e ∨ i = e+1
instance (e i : ℕ) : Decidable (inside e i) := by unfold inside; infer_instance

def merge (e : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if inside e i then (f e + f (e+1))/2 else f i

def pool (P : ℕ → ℕ → ℝ) (e i j : ℕ) : ℝ :=
  merge e (fun k => merge e (fun l => P l k) i) j

lemma merge_anti {f : ℕ → ℝ} (hf : Antitone f) (e : ℕ) : Antitone (merge e f) := by
  intro i j hij
  unfold merge
  by_cases hi : inside e i <;> by_cases hj : inside e j
  · rw [if_pos hi, if_pos hj]
  · rw [if_pos hi, if_neg hj]
    unfold inside at hi hj
    linarith [hf (show e ≤ j by omega), hf (show e+1 ≤ j by omega)]
  · rw [if_neg hi, if_pos hj]
    unfold inside at hi hj
    linarith [hf (show i ≤ e by omega), hf (show i ≤ e+1 by omega)]
  · rw [if_neg hi, if_neg hj]
    exact hf hij

lemma merge_comp {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) (e i : ℕ) :
    merge e f i ≤ merge e g i := by
  unfold merge
  split
  · linarith [h e, h (e+1)]
  · apply h

lemma merge_pos {f : ℕ → ℝ} (h : ∀ j, 0 ≤ f j) (e i : ℕ) : 0 ≤ merge e f i := by
  unfold merge
  split
  · linarith [h e, h (e+1)]
  · apply h

theorem pooled_rows {P : ℕ → ℕ → ℝ} (hp : Rows P) (e : ℕ) :
    Rows (pool P e) ∧ ∀ j, pool P e e j = pool P e (e+1) j := by
  obtain ⟨hn,hc,ha⟩ := hp
  constructor
  · refine ⟨fun i j => merge_pos (fun k => merge_pos (fun l => hn l k) e i) e j, ?_, ?_⟩
    · intro i j
      by_cases hi : inside e i <;> by_cases hj : inside e j
      · simp only [pool, merge, if_pos hi, if_pos hj]
        linarith [hc e e, hc e (e+1), hc (e+1) (e+1)]
      · simp only [pool, merge, if_pos hi, if_neg hj]
        linarith [hc e j, hc (e+1) j]
      · simp only [pool, merge, if_neg hi, if_pos hj]
        linarith [hc i e, hc i (e+1)]
      · simp only [pool, merge, if_neg hi, if_neg hj]
        apply hc
    · intro i j hij k
      apply merge_comp
      intro l
      exact merge_anti (f:=fun t => P t l) (fun _ _ hab => ha _ _ hab l) e hij
  intro j
  simp [pool, merge, inside]

-- Scalar relative entropy costs. Zero times log zero is interpreted as zero.
def term (x u : ℝ) := x * log (x/u)
def kl (x u : ℝ) := term x u + term (1-x) (1-u)

lemma tangent {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    term x u ≤ x-u+(x-u)^2/u := by
  have ht : term x u ≤ x*(x/u-1) := by
    rcases hx.eq_or_lt with h|h
    · rw [← h]; simp [term]
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hu)) hx
  apply ht.trans
  exact le_of_eq (by field_simp; ring)

lemma bit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    term x ((x+y)/2) ≤ x-(x+y)/2 + (√x-√y)^2 := by
  rcases (add_nonneg hx hy).eq_or_lt with hz | hz
  · have hx' : x=0 := by linarith
    have hy' : y=0 := by linarith
    simp [hx', hy', term]
  have hp : 0 < (x+y)/2 := by linarith
  apply (tangent hx hp).trans
  apply add_le_add_left
  rw [div_le_iff₀ hp]
  have aux : 0 ≤ (√x-√y)^4 := by positivity
  generalize ha : √x = a at *
  generalize hb : √y = b at *
  have h1 : a^2=x := by rw [← ha, sq_sqrt hx]
  have h2 : b^2=y := by rw [← hb, sq_sqrt hy]
  rw [← h1, ← h2]
  linarith

theorem external {x y D : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : |√x-√y| ≤ D) (h' : |√(1-x)-√(1-y)| ≤ D) :
    kl x ((x+y)/2) ≤ 2*D^2 := by
  have hs := bit (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')
  rw [show (1-x+(1-y))/2 = 1-(x+y)/2 by ring] at hs
  rw [kl]
  linarith [bit hx hy, sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
    sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2]

theorem direct {x D : ℝ} (h1 : 1/2 ≤ x) (h2 : x ≤ 1)
    (h : |√(1-x)-√(1/2)| ≤ D) : kl x (1/2) ≤ 8*D^2 := by
  have hn : 0 ≤ 1-x := by linarith
  have h3 := tangent (by linarith : 0 ≤ x) (by norm_num : (0:ℝ)<1/2)
  have h4 := tangent hn (by norm_num : (0:ℝ)<1/2)
  have ha : (√(1-x)+√(1/2))^2 ≤ (2:ℝ) := by
    nlinarith [sq_sqrt hn, sq_sqrt (by norm_num : (0:ℝ)≤1/2),
      sq_nonneg (√(1-x)-√(1/2))]
  have hb : (x-1/2)^2 ≤ 2*D^2 := by
    have hm := mul_le_mul ha (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2)
      (sq_nonneg _) (by norm_num)
    rw [← mul_pow, show (√(1-x)+√(1/2))*(√(1-x)-√(1/2)) = 1/2-x by
      nlinarith [sq_sqrt hn,sq_sqrt (by norm_num : (0:ℝ)≤1/2)]] at hm
    linarith
  rw [kl, show (1:ℝ)-1/2=1/2 by norm_num]
  linarith

-- A comparison of items x and y can be incident to at most four rank cuts.
def support (x y : ℕ) : Finset ℕ := {x, x-1, y, y-1}

lemma support_card (x y : ℕ) : (support x y).card ≤ 4 := by
  have h1 := card_insert_le x ({x-1, y, y-1} : Finset ℕ)
  have h2 := card_insert_le (x-1) ({y, y-1} : Finset ℕ)
  have h3 := card_insert_le y ({y-1} : Finset ℕ)
  rw [card_singleton] at h3
  unfold support
  omega

def charged (e x y : ℕ) (n : ℝ) := if e ∈ support x y then n else 0

lemma single_cost (E : Finset ℕ) (x y : ℕ) {n : ℝ} (hn : 0 ≤ n) :
    ∑ e ∈ E, charged e x y n ≤ 4*n := by
  simp only [charged, ← sum_filter, sum_const, nsmul_eq_mul]
  have h := le_trans (card_le_card (show E.filter (· ∈ support x y) ⊆ support x y from
    fun _ h => (mem_filter.mp h).2)) (support_card x y)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hn

theorem packing {ι : Type} (E : Finset ℕ) (queries : Finset ι)
    (x y : ι → ℕ) (n : ι → ℝ) (D : ℕ → ℝ) (b : ℝ)
    (hn : ∀ q ∈ queries, 0 ≤ n q) (hd : ∀ e ∈ E, 0 < D e)
    (ht : ∀ e ∈ E, b ≤ 8 * (D e)^2 *
      ∑ q ∈ queries, charged e (x q) (y q) (n q)) :
    b * (∑ e ∈ E, 1/(D e)^2) ≤ 32 * ∑ q ∈ queries, n q := by
  rw [mul_sum]
  calc
    _ ≤ ∑ e ∈ E, 8 * ∑ q ∈ queries, charged e (x q) (y q) (n q) := by
      apply sum_le_sum
      intro e he
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (sq_pos_of_pos (hd e he))]
      linarith [ht e he]
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      have h := sum_le_sum (s:=queries) (fun q hq => single_cost E (x q) (y q) (hn q hq))
      rw [← mul_sum] at h
      linarith

-- For any two adjacent positions i, j, the witness can be an outsider.
-- Ordered triples of scalar gaps give monotonicity across a spanning cut.
def compressed (g : ℝ) := √(1/2-g)

theorem within_cut {x y g : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : x ≤ g) (h2 : y ≤ g) :
    |compressed x-compressed y| ≤ compressed 0-compressed g := by
  unfold compressed
  have h3 := sqrt_le_sqrt (show 1/2-g ≤ 1/2-x by linarith)
  have h4 := sqrt_le_sqrt (show 1/2-g ≤ 1/2-y by linarith)
  have h5 := sqrt_le_sqrt (show 1/2-x ≤ 1/2-(0:ℝ) by linarith)
  have h6 := sqrt_le_sqrt (show 1/2-y ≤ 1/2-(0:ℝ) by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- The two Bernoulli coordinates have unequal slopes on the favored side.
theorem smaller_bit {x y : ℝ} (hx : 1/2 ≤ x) (hy : x ≤ y) (hh : y ≤ 1) :
    |√x-√y| ≤ |√(1-x)-√(1-y)| := by
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have hu := sqrt_le_sqrt hy
  have hl := sqrt_le_sqrt (show 1-y ≤ 1-x by linarith)
  have h1 := sqrt_le_sqrt (show 1-x ≤ x by linarith)
  have h2 := sqrt_le_sqrt (show 1-y ≤ y by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonneg (sub_nonneg.mpr hl)]
  by_contra! h
  have ha : 0 < √x+√y := by linarith [sqrt_nonneg x, sqrt_nonneg y]
  have hb := mul_lt_mul_of_pos_right h ha
  have hc := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sub_nonneg.mpr hl)
  linarith [sq_sqrt hx', sq_sqrt hy', sq_sqrt (show 0 ≤ 1-x by linarith),
    sq_sqrt (show 0 ≤ 1-y by linarith)]

-- The simultaneous square-root error event certifies a candidate order.
theorem certificate {x y u v b : ℝ} (h1 : |u-x| < b/4)
    (h2 : |v-y| < b/4) : (b ≤ x-y → b/2 < u-v) ∧ (x ≤ y → u-v < b/2) := by
  obtain ⟨ha,hc⟩ := abs_lt.mp h1
  obtain ⟨hd,he⟩ := abs_lt.mp h2
  constructor <;> intro <;> linarith

end

example : ∀ {P : ℕ → ℕ → ℝ}, Rows P → ∀ e : ℕ, Rows (pool P e) ∧ ∀ j, pool P e e j = pool P e (e+1) j := FrontierRL.Judges518.pooled_rows
#print axioms FrontierRL.Judges518.pooled_rows
example : ∀ {x y D : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |√x-√y| ≤ D → |√(1-x)-√(1-y)| ≤ D → kl x ((x+y)/2) ≤ 2*D^2 := FrontierRL.Judges518.external
#print axioms FrontierRL.Judges518.external
example : ∀ {x D : ℝ}, 1/2 ≤ x → x ≤ 1 → |√(1-x)-√(1/2)| ≤ D → kl x (1/2) ≤ 8*D^2 := FrontierRL.Judges518.direct
#print axioms FrontierRL.Judges518.direct
example : ∀ {ι : Type} (E : Finset ℕ) (queries : Finset ι) (x y : ι → ℕ) (n : ι → ℝ) (D : ℕ → ℝ) (b : ℝ), (∀ q ∈ queries, 0 ≤ n q) → (∀ e ∈ E, 0 < D e) → (∀ e ∈ E, b ≤ 8 * (D e)^2 * ∑ q ∈ queries, charged e (x q) (y q) (n q)) → b * (∑ e ∈ E, 1/(D e)^2) ≤ 32 * ∑ q ∈ queries, n q := FrontierRL.Judges518.packing
#print axioms FrontierRL.Judges518.packing
example : ∀ {x y g : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ g → y ≤ g → |compressed x-compressed y| ≤ compressed 0-compressed g := FrontierRL.Judges518.within_cut
#print axioms FrontierRL.Judges518.within_cut
example : ∀ {x y : ℝ}, 1/2 ≤ x → x ≤ y → y ≤ 1 → |√x-√y| ≤ |√(1-x)-√(1-y)| := FrontierRL.Judges518.smaller_bit
#print axioms FrontierRL.Judges518.smaller_bit
example : ∀ {x y u v b : ℝ}, |u-x| < b/4 → |v-y| < b/4 → (b ≤ x-y → b/2 < u-v) ∧ (x ≤ y → u-v < b/2) := FrontierRL.Judges518.certificate
#print axioms FrontierRL.Judges518.certificate

end FrontierRL.Judges518

namespace FrontierRL.Judges518
open Finset Real
noncomputable section

-- Recover the cut weights using only unsigned input gaps.
variable {P : ℕ → ℕ → ℝ}

def root (x : ℝ) := compressed |x-1/2|
def distance (P : ℕ → ℕ → ℝ) (i j k : ℕ) := |root (P i k)-root (P j k)|

lemma diag (h : Rows P) (i : ℕ) : P i i = 1/2 := by linarith [h.2.1 i i]
lemma upper (h : Rows P) (i j : ℕ) : P i j ≤ 1 := by linarith [h.1 j i,h.2.1 i j]
lemma left_of (h : Rows P) {i j : ℕ} (he : i ≤ j) : P j i ≤ 1/2 :=
  (h.2.2 i j he i).trans_eq (diag h i)
lemma right_of (h : Rows P) {i j : ℕ} (he : i ≤ j) : 1/2 ≤ P i j :=
  (diag h j).symm.le.trans (h.2.2 i j he j)

lemma root_low {x : ℝ} (h : x ≤ 1/2) : root x = √x := by
  unfold root compressed
  rw [abs_of_nonpos (by linarith)]
  ring_nf
lemma root_high {x : ℝ} (h : 1/2 ≤ x) : root x = √(1-x) := by
  unfold root compressed
  rw [abs_of_nonneg (by linarith)]
  ring_nf

lemma interval (h : Rows P) {i j k l : ℕ} (h1 : i ≤ k) (h2 : k ≤ j)
    (h3 : i ≤ l) (h4 : l ≤ j) : |P k l-1/2| ≤ P i j-1/2 := by
  rw [abs_le]
  constructor <;> linarith [h.2.2 i k h1 l,h.2.2 i l h3 k,h.2.2 k j h2 i,
    h.2.2 l j h4 i,h.2.1 i l,h.2.1 i k,h.2.1 i j,h.2.1 k l]

theorem cut (h : Rows P) {i e j : ℕ} (h1 : i ≤ e) (h2 : e < j) (k : ℕ) :
    distance P e (e+1) k ≤ distance P i j k ∨
    distance P e (e+1) k ≤ distance P i j j := by
  rcases lt_or_ge k i with hki|hik
  · left
    unfold distance
    rw [root_low (left_of h (by omega : k ≤ e)),root_low (left_of h (by omega : k ≤ e+1)),
      root_low (left_of h hki.le),root_low (left_of h (by omega : k ≤ j))]
    have hm := sqrt_le_sqrt (h.2.2 e (e+1) (by omega) k)
    rw [abs_of_nonneg (sub_nonneg.mpr hm)]
    exact le_trans (sub_le_sub (sqrt_le_sqrt (h.2.2 i e h1 k)) (sqrt_le_sqrt (h.2.2 _ _ h2 k)))
      (le_abs_self _)
  rcases lt_or_ge j k with hjk|hkj
  · left
    unfold distance
    rw [root_high (right_of h (by omega : e ≤ k)),root_high (right_of h (by omega : e+1 ≤ k)),
      root_high (right_of h hik),root_high (right_of h hjk.le)]
    have hm := sqrt_le_sqrt (sub_le_sub_left (h.2.2 e (e+1) (by omega) k) 1)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm),abs_sub_comm (√(1-P i k))]
    exact le_trans (sub_le_sub (sqrt_le_sqrt (sub_le_sub_left (h.2.2 _ _ h2 k) 1))
      (sqrt_le_sqrt (sub_le_sub_left (h.2.2 _ _ h1 k) 1))) (le_abs_self _)
  right
  have hh := within_cut (abs_nonneg _) (abs_nonneg _)
    (interval h h1 h2.le hik hkj) (interval h (by omega : i ≤ e+1) h2 hik hkj)
  unfold distance root
  rw [diag h j,sub_self,abs_zero,abs_of_nonneg (sub_nonneg.mpr (right_of h (by omega : i ≤ j)))]
  exact hh.trans (by rw [abs_sub_comm]; exact le_abs_self _)

theorem adjacent (h : Rows P) (e k : ℕ) :
    |√(P e k)-√(P (e+1) k)| ≤ distance P e (e+1) k ∧
    |√(1-P e k)-√(1-P (e+1) k)| ≤ distance P e (e+1) k := by
  have he := h.2.2 e (e+1) (by omega) k
  unfold distance
  rcases le_or_gt k e with hl|hl
  · rw [root_low (left_of h hl),root_low (left_of h (by omega : k ≤ e+1))]
    have hs := smaller_bit (show 1/2 ≤ 1-P e k by linarith [left_of h hl])
      (sub_le_sub_left he 1) (by linarith [h.1 (e+1) k])
    rw [sub_sub_cancel,sub_sub_cancel] at hs
    exact ⟨le_rfl,hs⟩
  · rw [root_high (right_of h hl.le),root_high (right_of h (show e+1 ≤ k from hl))]
    have hs := smaller_bit (right_of h (show e+1 ≤ k from hl)) he (upper h e k)
    rw [abs_sub_comm,abs_sub_comm (√(1-P (e+1) k))] at hs
    exact ⟨hs,le_rfl⟩


lemma turn (h : Rows P) {Q : ℕ → ℕ → ℝ} (h' : Rows Q) (i j : ℕ) :
    kl (P i j) (Q i j) = kl (P j i) (Q j i) := by
  have he : P j i = 1-P i j := by linarith [h.2.1 i j]
  have hu : Q j i = 1-Q i j := by linarith [h'.2.1 i j]
  rw [he,hu,kl,kl,sub_sub_cancel,sub_sub_cancel,add_comm]

lemma hit_row (h : Rows P) {D : ℝ} {e i j : ℕ}
    (hd : ∀ k, distance P e (e+1) k ≤ D) (hi : inside e i) (hij : i ≠ j) :
    kl (P i j) (pool P e i j) ≤ 8*D^2 := by
  by_cases hj : inside e j
  · have hr := pooled_rows h e
    have hm : pool P e e (e+1) = 1/2 :=
      (hr.2 (e+1)).trans (diag hr.1 (e+1))
    have hh : kl (P e (e+1)) (pool P e e (e+1)) ≤ 8*D^2 := by
      rw [hm]
      have hu := ((adjacent h e (e+1)).2.trans (hd _))
      rw [diag h (e+1),show (1:ℝ)-1/2=1/2 by norm_num] at hu
      exact direct (right_of h (by omega)) (upper h _ _) hu
    rcases hi with hh'|hh' <;> rcases hj with he|he <;> subst i j
    · contradiction
    · exact hh
    · rw [turn h hr.1]
      exact hh
    · contradiction
  have ht : pool P e i j = (P e j + P (e+1) j)/2 := by
    simp only [pool,merge,if_neg hj,if_pos hi]
  rw [ht]
  have h1 := (adjacent h e j).1.trans (hd j)
  have h2 := (adjacent h e j).2.trans (hd j)
  rcases hi with he|he <;> subst i
  · linarith [external (h.1 _ _) (upper h _ _) (h.1 _ _) (upper h _ _) h1 h2,sq_nonneg D]
  · rw [add_comm (P e j) (P (e+1) j)]
    rw [abs_sub_comm] at h1 h2
    linarith [external (h.1 _ _) (upper h _ _) (h.1 _ _) (upper h _ _) h1 h2,sq_nonneg D]

theorem query (h : Rows P) {D : ℝ} {e i j : ℕ} {n : ℝ} (hn : 0 ≤ n)
    (hd : ∀ k, distance P e (e+1) k ≤ D) (hij : i ≠ j) :
    n*kl (P i j) (pool P e i j) ≤ 8*D^2*charged e i j n := by
  have hc : inside e i ∨ inside e j → charged e i j n = n := by
    intro he
    have hm : e ∈ support i j := by simp [support]; unfold inside at he; omega
    simp [charged,hm]
  by_cases hi : inside e i
  · rw [hc (Or.inl hi),mul_comm n]
    exact mul_le_mul_of_nonneg_right (hit_row h hd hi hij) hn
  by_cases hj : inside e j
  · rw [hc (Or.inr hj),mul_comm n,turn h (pooled_rows h e).1]
    exact mul_le_mul_of_nonneg_right (hit_row h hd hj hij.symm) hn
  have hu : pool P e i j = P i j := by simp only [pool,merge,if_neg hi,if_neg hj]
  have he (v : ℝ) : term v v = 0 := by
    by_cases hz : v = 0
    · simp [term,hz]
    · simp [term,hz]
  have hm : 0 ≤ charged e i j n := by unfold charged; split <;> linarith
  rw [hu,kl,he,he,add_zero,mul_zero]
  positivity

theorem lower {ι : Type} (cuts : Finset ℕ) (queries : Finset ι)
    (P : ι → ℕ → ℕ → ℝ) (x y : ι → ℕ) (n : ι → ℝ) (D : ℕ → ℝ) (b : ℝ)
    (hr : ∀ q ∈ queries, Rows (P q)) (hp : ∀ q ∈ queries, x q ≠ y q)
    (hn : ∀ q ∈ queries, 0 ≤ n q) (hd : ∀ e ∈ cuts, 0 < D e)
    (hu : ∀ e ∈ cuts, ∀ q ∈ queries, ∀ k, distance (P q) e (e+1) k ≤ D e)
    (ht : ∀ e ∈ cuts, b ≤ ∑ q ∈ queries,
      n q*kl (P q (x q) (y q)) (pool (P q) e (x q) (y q))) :
    b * (∑ e ∈ cuts, 1/(D e)^2) ≤ 32 * ∑ q ∈ queries, n q := by
  apply packing cuts queries x y n D b hn hd
  intro e he
  rw [mul_sum]
  exact (ht e he).trans (sum_le_sum (fun q hq =>
    query (hr q hq) (hn q hq) (hu e he q hq) (hp q hq)))


-- The elementary rate-function inequality used on each binomial tail.
lemma affinity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    2*(x-√x*√y) ≤ term x y := by
  rcases hx.eq_or_lt with he|he
  · simp [← he,term]
  have hx' := sqrt_pos.mpr he
  have hh := log_le_sub_one_of_pos (show 0 < √y/√x by positivity)
  rw [log_div (by positivity) hx'.ne',log_sqrt hy.le,log_sqrt he.le] at hh
  have hj : x*(√y/√x) = √x*√y := by
    rw [← mul_div_assoc,div_eq_iff hx'.ne']
    linarith [congrArg (fun v => v*√y) (sq_sqrt he.le)]
  unfold term
  rw [log_div he.ne' hy.ne']
  linarith [mul_le_mul_of_nonneg_left hh he.le]

theorem square_tail {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1) :
    (√x-√y)^2 + (√(1-x)-√(1-y))^2 ≤ kl x y := by
  unfold kl
  linarith [affinity hx hy,affinity (sub_nonneg.mpr hx') (sub_pos.mpr hy'),
    sq_sqrt hx,sq_sqrt hy.le,sq_sqrt (sub_nonneg.mpr hx'),sq_sqrt (sub_nonneg.mpr hy'.le)]

-- Stage j has unconditional failure at most 4*N*exp(-2^j*L).
-- Summing the same bound with the next-stage multipliers controls cost.
def failure (N δ : ℝ) (j : ℕ) := 4*N*exp (-((2:ℝ)^j)*log (16*N/δ))

lemma failure_step {N δ : ℝ} (hn : 1 ≤ N) (hd : 0 < δ) (hu : δ ≤ 1) (j : ℕ) :
    (2:ℝ)^(j+1)*failure N δ j ≤ δ/2*((1:ℝ)/2)^j := by
  have hp : 0 < N := by linarith
  have h0 : 0 < 16*N/δ := by positivity
  have h1 : 1 ≤ 16*N/δ := by rw [le_div_iff₀ hd]; linarith
  have hs : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast Nat.lt_two_pow_self (n:=j)
  have he : exp (-((2:ℝ)^j)*log (16*N/δ)) ≤ (δ/(16*N))^(j+1) := by
    rw [show δ/(16*N) = (16*N/δ)⁻¹ by rw [inv_div],← exp_log h0,← exp_neg,
      ← exp_nat_mul,exp_le_exp,log_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hs (log_nonneg h1)]
  have hc : (2:ℝ)*(δ/(16*N)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  unfold failure
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 4*N by positivity)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc j)
    (show 0 ≤ δ/2 by positivity))
  rw [pow_succ,pow_succ,mul_pow]
  exact le_of_eq (by field_simp; ring)

theorem tail_cost {N δ : ℝ} (hn : 1 ≤ N) (hd : 0 < δ) (hu : δ ≤ 1) (n : ℕ) :
    (∑ j ∈ range n, (2:ℝ)^(j+1)*failure N δ j) ≤ δ ∧
    (∑ j ∈ range n, failure N δ j) ≤ δ/2 := by
  have hp : 0 < N := by linarith
  have ht : (∑ j ∈ range n, δ/2*((1:ℝ)/2)^j) = δ*(1-((1:ℝ)/2)^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  have h0 := sum_le_sum (s:=range n) (fun j _ => failure_step hn hd hu j)
  rw [ht] at h0
  have hf : δ*(1-((1:ℝ)/2)^n) ≤ δ :=
    mul_le_of_le_one_right hd.le (sub_le_self _ (by positivity))
  refine ⟨h0.trans hf,?_⟩
  have ha (j : ℕ) : 2*failure N δ j ≤ (2:ℝ)^(j+1)*failure N δ j := by
    apply mul_le_mul_of_nonneg_right _ (by unfold failure; positivity)
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ j+1 by omega))
  have hb := sum_le_sum (s:=range n) (fun j _ => ha j)
  rw [← mul_sum] at hb
  linarith


theorem stage_bound (E : Finset ℕ) (D b count : ℕ → ℝ) {a : ℝ} (ha : 1 ≤ a)
    (hb : ∀ e ∈ E, 0 < b e ∧ b e ≤ 1 ∧ D e/2 < b e ∧ b e ≤ D e)
    (hn : ∀ e ∈ E, count e ≤ 16*a/(b e)^2+1) :
    4 * ∑ e ∈ E, count e ≤ 272*a * ∑ e ∈ E, 1/(D e)^2 := by
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro e he
  obtain ⟨hp,hu,hl,hd⟩ := hb e he
  have h1 : (b e)^2 ≤ a := by nlinarith
  have h2 : (D e)^2 ≤ 4*(b e)^2 := by nlinarith
  have h3 : 0 < D e := hp.trans_le hd
  have hm : count e ≤ 17*a/(b e)^2 := by
    apply (hn _ he).trans
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ a)]

theorem expected_cost {N δ L W : ℝ} (hn : 1 ≤ N) (hd : 0 < δ) (hu : δ ≤ 1)
    (hl : 0 ≤ L) (hw : 0 ≤ W) (n : ℕ) :
    272*L*W + (∑ j ∈ range n, (272*(2:ℝ)^(j+1)*L*W)*failure N δ j) ≤ 544*L*W := by
  have hs := (tail_cost hn hd hu n).1.trans hu
  have he (j : ℕ) : (272*(2:ℝ)^(j+1)*L*W)*failure N δ j =
      272*L*W*((2:ℝ)^(j+1)*failure N δ j) := by ring
  simp only [he,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 272*L*W by positivity)]

end


example : ∀ {P : ℕ → ℕ → ℝ}, Rows P → ∀ {i e j : ℕ}, i ≤ e → e < j → ∀ k : ℕ, distance P e (e+1) k ≤ distance P i j k ∨ distance P e (e+1) k ≤ distance P i j j := FrontierRL.Judges518.cut
#print axioms FrontierRL.Judges518.cut
example : ∀ {P : ℕ → ℕ → ℝ}, Rows P → ∀ e k : ℕ, |√(P e k)-√(P (e+1) k)| ≤ distance P e (e+1) k ∧ |√(1-P e k)-√(1-P (e+1) k)| ≤ distance P e (e+1) k := FrontierRL.Judges518.adjacent
#print axioms FrontierRL.Judges518.adjacent
example : ∀ {P : ℕ → ℕ → ℝ}, Rows P → ∀ {D : ℝ} {e i j : ℕ} {n : ℝ}, 0 ≤ n → (∀ k, distance P e (e+1) k ≤ D) → i ≠ j → n*kl (P i j) (pool P e i j) ≤ 8*D^2*charged e i j n := FrontierRL.Judges518.query
#print axioms FrontierRL.Judges518.query
example : ∀ {ι : Type} (cuts : Finset ℕ) (queries : Finset ι) (P : ι → ℕ → ℕ → ℝ) (x y : ι → ℕ) (n : ι → ℝ) (D : ℕ → ℝ) (b : ℝ), (∀ q ∈ queries, Rows (P q)) → (∀ q ∈ queries, x q ≠ y q) → (∀ q ∈ queries, 0 ≤ n q) → (∀ e ∈ cuts, 0 < D e) → (∀ e ∈ cuts, ∀ q ∈ queries, ∀ k, distance (P q) e (e+1) k ≤ D e) → (∀ e ∈ cuts, b ≤ ∑ q ∈ queries, n q*kl (P q (x q) (y q)) (pool (P q) e (x q) (y q))) → b * (∑ e ∈ cuts, 1/(D e)^2) ≤ 32 * ∑ q ∈ queries, n q := FrontierRL.Judges518.lower
#print axioms FrontierRL.Judges518.lower
example : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 < y → y < 1 → (√x-√y)^2 + (√(1-x)-√(1-y))^2 ≤ kl x y := FrontierRL.Judges518.square_tail
#print axioms FrontierRL.Judges518.square_tail
example : ∀ (E : Finset ℕ) (D b count : ℕ → ℝ) {a : ℝ}, 1 ≤ a → (∀ e ∈ E, 0 < b e ∧ b e ≤ 1 ∧ D e/2 < b e ∧ b e ≤ D e) → (∀ e ∈ E, count e ≤ 16*a/(b e)^2+1) → 4 * ∑ e ∈ E, count e ≤ 272*a * ∑ e ∈ E, 1/(D e)^2 := FrontierRL.Judges518.stage_bound
#print axioms FrontierRL.Judges518.stage_bound
example : ∀ {N δ : ℝ}, 1 ≤ N → 0 < δ → δ ≤ 1 → ∀ n : ℕ, (∑ j ∈ range n, (2:ℝ)^(j+1)*failure N δ j) ≤ δ ∧ (∑ j ∈ range n, failure N δ j) ≤ δ/2 := FrontierRL.Judges518.tail_cost
#print axioms FrontierRL.Judges518.tail_cost
example : ∀ {N δ L W : ℝ}, 1 ≤ N → 0 < δ → δ ≤ 1 → 0 ≤ L → 0 ≤ W → ∀ n : ℕ, 272*L*W + (∑ j ∈ range n, (272*(2:ℝ)^(j+1)*L*W)*failure N δ j) ≤ 544*L*W := FrontierRL.Judges518.expected_cost
#print axioms FrontierRL.Judges518.expected_cost

end FrontierRL.Judges518

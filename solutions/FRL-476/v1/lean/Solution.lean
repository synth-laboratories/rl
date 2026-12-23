import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace FrontierRL.Slot476

open Finset Real
noncomputable section

abbrev Coins := ℕ → Bool
abbrev Expect := (Coins → ℝ) →ₗ[ℝ] ℝ

def pending (d : ℕ → ℕ) (t : ℕ) := (range t).filter (fun s => t ≤ s + d s)
def matchOn (S : Finset ℕ) (a b : Coins) := ∀ i ∈ S, b i = a i

instance (S : Finset ℕ) (a b : Coins) : Decidable (matchOn S a b) := by
  unfold matchOn
  infer_instance

def write (S : Finset ℕ) (a b : Coins) : Coins := fun i => if i ∈ S then a i else b i
def choose (t : ℕ) : Coins := fun i => decide (i = t)
def pins (d : ℕ → ℕ) (t : ℕ) := insert t (pending d t)
def accepted (d : ℕ → ℕ) (t : ℕ) (b : Coins) := matchOn (pins d t) (choose t) b
instance (d : ℕ → ℕ) (t : ℕ) (b : Coins) : Decidable (accepted d t b) := by
  unfold accepted
  infer_instance

def force (d : ℕ → ℕ) (t : ℕ) (b : Coins) := write (pins d t) (choose t) b
def pr (q : ℕ → ℝ) (a : Coins) (i : ℕ) := if a i then q i else 1-q i
def prop (q : ℕ → ℝ) (d : ℕ → ℕ) (t : ℕ) :=
  q t * ∏ i ∈ pending d t, (1-q i)

-- A finite product law, expressed by splitting one coordinate at a time.
-- Coordinates from N onwards can be fixed padding.
structure Independent (E : Expect) (q : ℕ → ℝ) (N : ℕ) : Prop where
  one : E (fun _ => 1) = 1
  mono : ∀ f g : Coins → ℝ, (∀ b, f b ≤ g b) → E f ≤ E g
  pin : ∀ (i : ℕ), i < N → ∀ (a : Coins) (f : Coins → ℝ),
    E (fun b => if b i = a i then f b else 0) =
    pr q a i * E (fun b => f (write {i} a b))

variable {E : Expect} {q : ℕ → ℝ} {N : ℕ} {d : ℕ → ℕ} {t s : ℕ}

lemma restriction (h : Independent E q N) (S : Finset ℕ) (hs : ∀ i ∈ S, i < N)
    (a : Coins) (f : Coins → ℝ) :
    E (fun b => if matchOn S a b then f b else 0) =
      (∏ i ∈ S, pr q a i) * E (fun b => f (write S a b)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hw (b : Coins) : write ∅ a b = b := by funext i; simp [write]
    simp [matchOn,hw]
  | @insert i S hi ih =>
    let g : Coins → ℝ := fun b => if matchOn S a b then f b else 0
    have h0 : (fun b => if matchOn (insert i S) a b then f b else 0) =
        (fun b => if b i = a i then g b else 0) := by
      funext b
      simp [matchOn, g, ite_and]
    rw [h0, h.pin i (hs i (mem_insert_self _ _)), prod_insert hi]
    have hm (b : Coins) : matchOn S a (write {i} a b) ↔ matchOn S a b := by
      have aux (j : ℕ) (hj : j ∈ S) : write {i} a b j = b j := by
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [write,hn]
      exact ⟨fun hx j hj => (aux j hj).symm.trans (hx j hj),
        fun hx j hj => (aux j hj).trans (hx j hj)⟩
    have h1 : (fun b => g (write {i} a b)) =
        (fun b => if matchOn S a b then f (write {i} a b) else 0) := by
      funext b
      simp only [g,hm]
    have h2 (b : Coins) : write {i} a (write S a b) = write (insert i S) a b := by
      funext j
      by_cases hj : j = i <;> simp [write,hj]
    rw [h1,ih (fun j hj => hs j (mem_insert_of_mem hj)) (fun b => f (write {i} a b))]
    simp only [h2,mul_assoc]

lemma earlier (hi : s ∈ pending d t) : s < t ∧ t ≤ s+d s :=
  ⟨mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

theorem selection (h : Independent E q N) (d : ℕ → ℕ) (ht : t < N) (f : Coins → ℝ) :
    E (fun b => if accepted d t b then f b else 0) =
      prop q d t * E (fun b => f (force d t b)) := by
  have hs : ∀ i ∈ pins d t, i < N := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hh
    · exact ht
    · exact (earlier hh).1.trans ht
  unfold accepted force
  rw [restriction h _ hs, prop, pins, prod_insert (by simp [pending])]
  have hu : ∏ i ∈ pending d t, pr q (choose t) i = ∏ i ∈ pending d t, (1-q i) := by
    apply prod_congr rfl
    intro i hi
    simp [pr,choose,(earlier hi).1.ne]
  rw [hu]
  simp [pr,choose]

lemma positive {b : Coins} (ha : accepted d t b) : b t = true := by
  have h := ha t (mem_insert_self _ _)
  simpa [choose] using h

theorem safe {b : Coins} (hs : accepted d s b) (ht : accepted d t b) (h : s < t) :
    s + d s < t := by
  by_contra! he
  have hi : s ∈ pending d t := mem_filter.mpr ⟨mem_range.mpr h,he⟩
  have hv := ht s (mem_insert_of_mem hi)
  rw [positive hs] at hv
  simp [choose,h.ne] at hv

theorem veto {b : Coins} (hs : s ∈ pending d t) (hb : b s = true)
    {i : ℕ} (hl : s < i) (hu : i ≤ t) : ¬accepted d i b := by
  intro ha
  have hh : s ∈ pending d i := mem_filter.mpr ⟨mem_range.mpr hl,hu.trans (earlier hs).2⟩
  have he := ha s (mem_insert_of_mem hh)
  simp [choose,hl.ne,hb] at he

theorem unchanged (d : ℕ → ℕ) {i t : ℕ} (hi : i+d i < t) (b : Coins) :
    force d t b i = b i := by
  have h : i < t := by omega
  simp [force,write,pins,pending,h.ne,not_le.mpr hi]

lemma prod_floor (q : ℕ → ℝ) (S : Finset ℕ) (hq : ∀ i ∈ S, q i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∑ i ∈ S, q i ≤ ∏ i ∈ S, (1-q i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have hs : ∀ j ∈ S, q j ∈ Set.Icc (0:ℝ) 1 := fun j hj => hq j (mem_insert_of_mem hj)
    have hv := hq i (mem_insert_self _ _)
    have hn := sum_nonneg (fun j hj => (hs j hj).1)
    linarith [mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hv.2),mul_nonneg hv.1 hn]

theorem lower_prop (t : ℕ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∑ i ∈ pending d t, q i ≤ 1/2) : q t / 2 ≤ prop q d t := by
  have h := prod_floor q (pending d t) (fun j _ => hq j)
  unfold prop
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ ∏ i ∈ pending d t, (1-q i) by
    linarith) (hq t).1]

lemma expect_sum (E : Expect) (S : Finset ℕ) (f : ℕ → Coins → ℝ) :
    E (fun b => ∑ i ∈ S, f i b) = ∑ i ∈ S, E (f i) := by
  rw [← map_sum]
  congr 1
  funext b
  simp [sum_apply]

lemma pair_moment (h : Independent E q N) {s i : ℕ} (hsi : s < i) (hi : i < N)
    (v : ℝ) : E (fun b => if b s = true ∧ b i = true then v else 0) = q s * q i * v := by
  let a : Coins := fun _ => true
  have hv : E (fun _ => v) = v := by
    have h1 : (fun _ : Coins => v) = v • (fun _ : Coins => (1:ℝ)) := by
      funext b; simp
    rw [h1, map_smul, h.one, smul_eq_mul, mul_one]
  have hh := restriction h {s,i} (by simp [hsi.trans hi,hi]) a (fun _ => v)
  simpa [matchOn,pr,a,hsi.ne,hv] using hh

-- Charging every pending proposal gives an upper bound even when the
-- earliest positive proposal was itself rejected.
def charge (d : ℕ → ℕ) (q : ℕ → ℝ) (t : ℕ) (B : ℝ) (b : Coins) :=
  ∑ s ∈ pending d t, ∑ i ∈ Ioo s t,
    if b s = true ∧ b i = true then B / prop q d i else 0

lemma expectation_charge (h : Independent E q N) (d : ℕ → ℕ) (ht : t < N)
    (hq : ∀ i, 0 < q i) (hr : ∀ i < t, q i/2 ≤ prop q d i)
    {B : ℝ} (hb : 0 ≤ B) :
    E (charge d q t B) ≤ 2*B * ∑ s ∈ pending d t, q s * ((t:ℝ)-s) := by
  unfold charge
  rw [expect_sum E (pending d t) (fun s b => ∑ i ∈ Ioo s t,
    if b s = true ∧ b i = true then B/prop q d i else 0), mul_sum]
  apply sum_le_sum
  intro s hs
  rw [expect_sum E (Ioo s t) (fun i b =>
    if b s = true ∧ b i = true then B/prop q d i else 0)]
  calc
    _ ≤ ∑ _i ∈ Ioo s t, 2*B*q s := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hsi,hit⟩ := mem_Ioo.mp hi
      rw [pair_moment h hsi (hit.trans ht), ← mul_div_assoc]
      have hp : 0 < prop q d i := by linarith [hq i,hr i hit]
      rw [div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left (hr i hit) (mul_nonneg hb (hq s).le)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioo]
      have hu : ((t-s-1:ℕ):ℝ) ≤ (t:ℝ)-s := by
        rw [le_sub_iff_add_le]
        exact_mod_cast (by have ht' := (earlier hs).1; omega : t-s-1+s ≤ t)
      linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*B*q s from
        mul_nonneg (by positivity) (hq s).le)]

-- A sufficient pathwise comparison: the excess over the selected path
-- is charged to possible intervening proposals after a pending one.
theorem bias (h : Independent E q N) (d : ℕ → ℕ) (ht : t < N)
    (hq : ∀ i, 0 < q i) (hr : ∀ i ≤ t, q i/2 ≤ prop q d i)
    {B : ℝ} (hb : 0 ≤ B) (f : Coins → ℝ)
    (hc : ∀ b, f b - f (force d t b) ≤ charge d q t B b) :
    E f - E (fun b => if accepted d t b then f b else 0)/prop q d t ≤
      2*B * ∑ s ∈ pending d t, q s * ((t:ℝ)-s) := by
  have hp : 0 < prop q d t := by linarith [hq t,hr t le_rfl]
  rw [selection h d ht,mul_div_cancel_left₀ _ hp.ne', ← map_sub]
  exact (h.mono _ _ hc).trans (expectation_charge h d ht hq (fun i hi => hr i hi.le) hb)

-- Sum the possible interactions of a single delay.
def proposal (L : ℝ) (d : ℕ → ℕ) (s : ℕ) := 1/(2*L*(d s+1:ℝ))

lemma distance_sum (s n : ℕ) :
    ∑ t ∈ Ico (s+1) (s+1+n), ((t:ℝ)-s) = (n:ℝ)*(n+1)/2 := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem row_budget (d : ℕ → ℕ) {L : ℝ} (hL : 0 < L) (F : Finset ℕ) (s : ℕ) :
    ∑ t ∈ F, (if s ∈ pending d t then proposal L d s * ((t:ℝ)-s) else 0) ≤
    (d s:ℝ)/(4*L) := by
  rw [← sum_filter,← mul_sum]
  have hs : F.filter (fun t => s ∈ pending d t) ⊆ Ico (s+1) (s+1+d s) := by
    intro i hi
    obtain ⟨hx,hy⟩ := earlier (mem_filter.mp hi).2
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hw := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => (i:ℝ)-s) hs
    (fun i hi _ => sub_nonneg.mpr (by exact_mod_cast
      (show s ≤ i by have a := (mem_Ico.mp hi).1; omega)))
  rw [distance_sum] at hw
  apply le_trans (mul_le_mul_of_nonneg_left hw (by unfold proposal; positivity))
  apply le_of_eq
  unfold proposal
  field_simp
  ring

theorem epoch_budget (d : ℕ → ℕ) {L : ℝ} (hL : 0 < L) (F : Finset ℕ)
    (n : ℕ) (hF : ∀ t ∈ F, t < n) :
    (∑ t ∈ F, ∑ s ∈ pending d t, proposal L d s * ((t:ℝ)-s)) ≤
    (∑ s ∈ range n, (d s:ℝ))/(4*L) := by
  have h (t : ℕ) (ht : t ∈ F) :
      ∑ s ∈ pending d t, proposal L d s * ((t:ℝ)-s) =
      ∑ s ∈ range n, (if s ∈ pending d t then proposal L d s * ((t:ℝ)-s) else 0) := by
    rw [← sum_filter]
    have he : (range n).filter (fun s => s ∈ pending d t) = pending d t := by
      ext s
      exact ⟨fun hs => (mem_filter.mp hs).2,
        fun hs => mem_filter.mpr ⟨mem_range.mpr ((earlier hs).1.trans (hF t ht)),hs⟩⟩
    rw [he]
  rw [sum_congr rfl h, sum_comm,div_eq_mul_inv,sum_mul]
  exact sum_le_sum (fun s _ => by rw [← div_eq_mul_inv]; exact row_budget d hL F s)


-- F contains exactly the indices in the current epoch that release strictly
-- before the test play. V integrates out actions, in order, on these indices.
def completed (d : ℕ → ℕ) (F : Finset ℕ) (b : Coins) :=
  F.filter (fun i => accepted d i b)

lemma zero_prior {i j : ℕ} {b : Coins}
    (h : accepted d i b) (hj : j ∈ pending d i) : b j = false := by
  have hv := h j (mem_insert_of_mem hj)
  simpa [choose,(earlier hj).1.ne] using hv

lemma allowed {i : ℕ} {b : Coins} (hi : b i = true)
    (hj : ∀ j ∈ pending d i, b j = false) : accepted d i b := by
  intro j hh
  rcases mem_insert.mp hh with rfl|hm
  · simp [hi,choose]
  · simp [hj j hm,choose,(earlier hm).1.ne]

theorem completed_prefix {F : Finset ℕ} (hf : ∀ i ∈ F, i+d i < t) (b : Coins) :
    completed d F b ⊆ completed d F (force d t b) ∧
      ∀ i ∈ completed d F (force d t b) \ completed d F b,
        b i = true ∧ ∃ s ∈ pending d t, b s = true ∧ s < i ∧
          ∀ j ∈ completed d F b, j ≤ s := by
  constructor
  · intro i hi
    obtain ⟨hm,ha⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hm,allowed ((unchanged d (hf i hm) b).trans (positive ha)) ?_⟩
    intro j hj
    have hji := (earlier hj).1
    have ht := hf i hm
    have hjt : j ≠ t := by omega
    simp [force,write,choose,hjt,zero_prior ha hj]
  intro i hi
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  obtain ⟨hm,had⟩ := mem_filter.mp ha
  have hfi := hf i hm
  have hit : i < t := by omega
  have hbi : b i = true := (unchanged d hfi b).symm.trans (positive had)
  refine ⟨hbi,?_⟩
  have hn : ¬∀ j ∈ pending d i, b j = false :=
    fun hx => hb (mem_filter.mpr ⟨hm,allowed hbi hx⟩)
  push_neg at hn
  obtain ⟨s,hs,hpos⟩ := hn
  have hsi := (earlier hs).1
  have hbt : b s = true := Bool.eq_true_of_not_eq_false hpos
  have hst : s ∈ pending d t := by
    by_contra hx
    have hh := zero_prior had hs
    simp [force,write,pins,hx,(hsi.trans hit).ne,hbt] at hh
  refine ⟨s,hst,hbt,hsi,?_⟩
  intro j hj
  obtain ⟨hmj,haj⟩ := mem_filter.mp hj
  have htj := hf j hmj
  exact le_of_not_gt (fun hsj => veto hst hbt hsj (by omega) haj)

-- Comparing two finite ordered update sequences. Arbitrary values of V on
-- unreachable sequences are harmless if its ordered one-step bound holds.
lemma telescope {S R : Finset ℕ} (h : S ⊆ R) (ht : ∀ i ∈ R, i < t)
    (ho : ∀ i ∈ R \ S, ∀ j ∈ S, j < i)
    (V : Finset ℕ → ℝ) (W : ℕ → ℝ)
    (hv : ∀ (P : Finset ℕ) (i : ℕ), i < t → (∀ j ∈ P, j < i) →
      V P - V (insert i P) ≤ W i) :
    V S - V R ≤ ∑ i ∈ R \ S, W i := by
  let seq (k : ℕ) := S ∪ ((R \ S).filter (· < k))
  have h0 : seq 0 = S := by simp [seq]
  have he : seq t = R := by
    ext i
    simp only [seq,mem_union,mem_filter,mem_sdiff]
    exact ⟨fun hi => hi.elim (fun a => h a) (fun a => a.1.1),
      fun hi => or_iff_not_imp_left.mpr (fun hn => ⟨⟨hi,hn⟩,ht i hi⟩)⟩
  have hh : (range t).filter (fun i => i ∈ R \ S) = R \ S := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2,fun hi =>
      mem_filter.mpr ⟨mem_range.mpr (ht i (mem_sdiff.mp hi).1),hi⟩⟩
  have hstep (i : ℕ) (hi : i ∈ range t) :
      V (seq i) - V (seq (i+1)) ≤ if i ∈ R \ S then W i else 0 := by
    by_cases hn : i ∈ R \ S
    · rw [if_pos hn]
      have hu : seq (i+1) = insert i (seq i) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [seq,hn]
        · have hx : j < i+1 ↔ j < i := by omega
          simp only [seq,mem_union,mem_filter,mem_insert,hx,hj,false_or]
      rw [hu]
      apply hv _ _ (mem_range.mp hi)
      intro j hj
      exact (mem_union.mp hj).elim (fun a => ho i hn j a) (fun a => (mem_filter.mp a).2)
    · rw [if_neg hn]
      have hu : seq (i+1) = seq i := by
        ext j
        by_cases hj : j = i
        · subst j; simp only [seq,mem_union,mem_filter,hn,false_and]
        · have hx : j < i+1 ↔ j < i := by omega
          simp only [seq,mem_union,mem_filter,hx]
      rw [hu,sub_self]
  have hw := sum_le_sum hstep
  rw [sum_range_sub',← sum_filter,hh,h0,he] at hw
  exact hw


theorem honest_bias (h : Independent E q N) (d : ℕ → ℕ) (ht : t < N)
    (hq : ∀ i, 0 < q i) (hr : ∀ i ≤ t, q i/2 ≤ prop q d i)
    {B : ℝ} (hb : 0 ≤ B) (F : Finset ℕ) (hf : ∀ i ∈ F, i+d i < t)
    (V : Finset ℕ → ℝ)
    (hv : ∀ (P : Finset ℕ) (i : ℕ), i < t → (∀ j ∈ P, j < i) →
      V P - V (insert i P) ≤ B / prop q d i) :
    E (fun b => V (completed d F b)) -
      E (fun b => if accepted d t b then V (completed d F b) else 0)/prop q d t ≤
      2*B * ∑ s ∈ pending d t, q s * ((t:ℝ)-s) := by
  apply bias h d ht hq hr hb (fun b => V (completed d F b))
  intro b
  let S := completed d F b
  let R := completed d F (force d t b)
  obtain ⟨hsub,hw⟩ := completed_prefix hf b
  have hu : ∀ i ∈ R, i < t := by
    intro i hi
    have hi' := hf i (mem_filter.mp hi).1
    omega
  have ho : ∀ i ∈ R \ S, ∀ j ∈ S, j < i := by
    intro i hi j hj
    obtain ⟨s,_,_,hsi,hh⟩ := (hw i hi).2
    exact (hh j hj).trans_lt hsi
  apply le_trans (telescope hsub hu ho V (fun i => B / prop q d i) hv)
  let row : ℕ → ℕ → ℝ := fun i s =>
    if i ∈ Ioo s t then (if b s = true ∧ b i = true then B / prop q d i else 0) else 0
  have hn (i : ℕ) (s : ℕ) : 0 ≤ row i s := by
    unfold row
    split
    next hi =>
      have hh : 0 ≤ prop q d i := by linarith [hq i,hr i (mem_Ioo.mp hi).2.le]
      split
      · exact div_nonneg hb hh
      · exact le_rfl
    · exact le_rfl
  calc
    _ ≤ ∑ i ∈ R \ S, ∑ s ∈ pending d t, row i s := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨hbi,s,hs,hbs,hsi,_⟩ := hw i hi
      have hit := hu i (mem_sdiff.mp hi).1
      have hval : row i s = B / prop q d i := by simp [row,hbi,hbs,hsi,hit]
      exact hval.ge.trans (single_le_sum (f:=row i) (fun s _ => hn i s) hs)
    _ ≤ charge d q t B b := by
      rw [sum_comm]
      unfold charge
      apply sum_le_sum
      intro s _
      unfold row
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
      intro i hi _
      simpa only [row,if_pos hi] using hn i s

-- A one-action tilt changes the mass of the selected arm from p to
-- p*exp(-ηx/(rp))/z, with z ≤ 1. Summing the upper bound cancels p.
theorem tilt {p r η x z : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hη : 0 ≤ η) (hx : x ≤ 1) (hz : 0 < z) (hm : z ≤ 1) :
    p * (p - p*exp (-(η*x/(r*p)))/z) ≤ p * (η/r) := by
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hl : p*exp (-(η*x/(r*p))) ≤ p*exp (-(η*x/(r*p)))/z := by
    rw [le_div_iff₀ hz]
    exact mul_le_of_le_one_right (by positivity) hm
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(η*x/(r*p)))) hp.le
  have hid : p*( -(η*x/(r*p)) + 1) = p-η*x/r := by field_simp; ring
  have hq := div_le_div_of_nonneg_right (mul_le_of_le_one_right hη hx) hr.le
  linarith


lemma log_step {x : ℝ} (h : 0 < x) :
    1/(x+1) ≤ log (x+1) - log x := by
  have he := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div h.ne' (by positivity)] at he
  have ha : 1/(x+1)+x/(x+1) = 1 := by field_simp; ring
  linarith

theorem crowd (d : ℕ → ℕ) {L : ℝ} (hL : 0 < L) (t : ℕ)
    (ht : log ((t:ℝ)+1) ≤ L) :
    ∑ i ∈ pending d t, proposal L d i ≤ 1/2 := by
  let f (i : ℕ) := log ((t:ℝ)+1-i)
  have hstep (i : ℕ) (hi : i ∈ range t) :
      0 ≤ f i - f (i+1) ∧
      (i ∈ pending d t → 2*L*proposal L d i ≤ f i - f (i+1)) := by
    have hit : (i:ℝ) < t := by exact_mod_cast mem_range.mp hi
    have hz := sub_pos.mpr hit
    have he : f i - f (i+1) = log ((t:ℝ)-i+1) - log ((t:ℝ)-i) := by
      unfold f
      push_cast
      rw [show (t:ℝ)+1-i=t-i+1 by ring, show (t:ℝ)+1-(i+1)=t-i by ring]
    rw [he]
    have hx := log_step hz
    refine ⟨le_trans (by positivity) hx,?_⟩
    intro hp
    have hu : (t:ℝ) ≤ (i:ℝ)+d i := by exact_mod_cast (earlier hp).2
    have hw : 2*L*proposal L d i = 1/((d i:ℝ)+1) := by
      unfold proposal
      field_simp
    rw [hw]
    exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hx
  rw [← mul_le_mul_iff_right₀ (show 0 < 2*L by positivity),mul_sum]
  calc
    _ ≤ ∑ i ∈ pending d t, (f i - f (i+1)) := by
      exact sum_le_sum (fun i hi => (hstep i (mem_filter.mp hi).1).2 hi)
    _ ≤ ∑ i ∈ range t, (f i - f (i+1)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => (hstep i hi).1)
    _ ≤ _ := by
      rw [sum_range_sub']
      have h0 : f 0 = log ((t:ℝ)+1) := by simp [f]
      have hend : f t = 0 := by simp [f]
      linarith

theorem floor_all (d : ℕ → ℕ) {L : ℝ} (hL : 1 ≤ L) (t : ℕ)
    (ht : log ((t:ℝ)+1) ≤ L) : proposal L d t / 2 ≤ prop (proposal L d) d t := by
  have hl : 0 < L := by linarith
  refine lower_prop t ?_ (crowd d hl t ht)
  intro i
  unfold proposal
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_nonneg hl.le (Nat.cast_nonneg (α:=ℝ) (d i))]


-- Strictly positive arm probabilities and the multiplicative update.
section Weights
variable {K : ℕ}

structure Weights (K : ℕ) where
  p : Fin K → ℝ
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1

def initial (hk : 0 < K) : Weights K where
  p := fun _ => 1/K
  pos := fun _ => by positivity
  total := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp

def stage (x : Fin K → ℝ) (w : Weights K) := ∑ i, w.p i * x i
def potential (a : Fin K) (w : Weights K) := -log (w.p a)

lemma pot_nonneg (a : Fin K) (w : Weights K) : 0 ≤ potential a w := by
  have hl : w.p a ≤ 1 := (single_le_sum (f:=w.p) (fun i _ => (w.pos i).le)
    (mem_univ a)).trans_eq w.total
  exact neg_nonneg.mpr (log_nonpos (w.pos a).le hl)

def fac (i j : Fin K) (v : ℝ) := if j = i then exp (-v) else 1
def norm (w : Weights K) (i : Fin K) (v : ℝ) := ∑ j, w.p j * fac i j v

lemma fac_pos (i j : Fin K) (v : ℝ) : 0 < fac i j v := by
  unfold fac
  split <;> positivity

lemma norm_pos (w : Weights K) (i : Fin K) (v : ℝ) : 0 < norm w i v := by
  apply sum_pos
  · intro j _
    exact mul_pos (w.pos j) (fac_pos _ _ _)
  · exact ⟨i,mem_univ i⟩

lemma norm_id (w : Weights K) (i : Fin K) (v : ℝ) :
    norm w i v = 1 + w.p i * (exp (-v) - 1) := by
  have he (j : Fin K) : w.p j * fac i j v =
      w.p j + (if j = i then w.p i * (exp (-v)-1) else 0) := by
    by_cases h : j = i
    · rw [h]; simp [fac]; ring
    · simp [fac,h]
  unfold norm
  simp only [he,sum_add_distrib,w.total,sum_ite_eq',mem_univ,ite_true]

lemma norm_le (w : Weights K) (i : Fin K) {v : ℝ} (hv : 0 ≤ v) :
    norm w i v ≤ 1 := by
  rw [norm_id]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (w.pos i).le
    (sub_nonpos.mpr (exp_le_one_iff.mpr (by linarith))))

def nextArm (w : Weights K) (i : Fin K) (v : ℝ) : Weights K where
  p := fun j => w.p j * fac i j v / norm w i v
  pos := fun j => div_pos (mul_pos (w.pos j) (fac_pos _ _ _)) (norm_pos _ _ _)
  total := by simp only [div_eq_mul_inv,← sum_mul]; rw [← div_eq_mul_inv]; exact div_self (norm_pos w i v).ne'

def unitLoss (x : Fin K → ℝ) := ∀ i, x i ∈ Set.Icc (0:ℝ) 1

lemma drift (x : Fin K → ℝ) (hx : unitLoss x) (w : Weights K)
    (i : Fin K) {v : ℝ} (hv : 0 ≤ v) :
    stage x w - stage x (nextArm w i v) ≤ w.p i - w.p i*exp (-v) := by
  have hh (j : Fin K) : (w.p j - (nextArm w i v).p j)*x j ≤
      if j = i then w.p i - w.p i*exp (-v) else 0 := by
    have hw : w.p j * fac i j v ≤ (nextArm w i v).p j := by
      change _ ≤ _ / norm w i v
      rw [le_div_iff₀ (norm_pos _ _ _)]
      exact mul_le_of_le_one_right (mul_pos (w.pos j) (fac_pos _ _ _)).le (norm_le _ _ hv)
    by_cases h : j = i
    · subst j
      simp only [fac,if_true] at hw ⊢
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hw _) (hx i).1)
      exact mul_le_of_le_one_right
        (sub_nonneg.mpr (mul_le_of_le_one_right (w.pos i).le
          (exp_le_one_iff.mpr (by linarith)))) (hx i).2
    · simp only [fac,if_neg h,mul_one] at hw ⊢
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (hx j).1
  unfold stage
  rw [← sum_sub_distrib]
  simpa only [sub_mul,sum_ite_eq',mem_univ,ite_true] using
    (sum_le_sum (s:=univ) (fun j _ => hh j))

lemma taylor {v : ℝ} (hv : 0 ≤ v) : exp (-v) ≤ 1-v+v^2/2 := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos v)]
  have h0 : 0 ≤ 1-v+v^2/2 := by linarith [sq_nonneg (v-1)]
  linarith [mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hv) h0,
    sq_nonneg (v^2)]

lemma pot_change (w : Weights K) (a i : Fin K) {v : ℝ} (hv : 0 ≤ v) :
    potential a (nextArm w i v) - potential a w ≤
      (if i = a then v else 0) + w.p i * (-v+v^2/2) := by
  have hlog := log_le_sub_one_of_pos (norm_pos w i v)
  rw [norm_id] at hlog
  have he : log (fac i a v) = -(if i = a then v else 0) := by
    by_cases ha : i = a
    · simp [ha,fac]
    · simp [fac,ha,Ne.symm ha]
  unfold potential
  change -log (w.p a * fac i a v / norm w i v) - _ ≤ _
  rw [log_div (mul_pos (w.pos a) (fac_pos _ _ _)).ne' (norm_pos _ _ _).ne',
    log_mul (w.pos a).ne' (fac_pos _ _ _).ne',he,norm_id]
  linarith [mul_le_mul_of_nonneg_left (taylor hv) (w.pos i).le]


def advance (α : ℝ) (x : Fin K → ℝ) (w : Weights K) (i : Fin K) :=
  nextArm w i (α*x i / w.p i)
def trans (α : ℝ) (x : Fin K → ℝ) (f : Weights K → ℝ) (w : Weights K) :=
  ∑ i, w.p i * f (advance α x w i)

theorem one_update {α : ℝ} (hα : 0 ≤ α) {x y : Fin K → ℝ} (hx : unitLoss x)
    (hy : unitLoss y) (w : Weights K) :
    stage y w - trans α x (stage y) w ≤ α := by
  have step (i : Fin K) : w.p i * (stage y w - stage y (advance α x w i)) ≤ w.p i*α := by
    have hp := w.pos i
    have hv := div_nonneg (mul_nonneg hα (hx i).1) hp.le
    apply mul_le_mul_of_nonneg_left _ hp.le
    refine (drift y hy w i hv).trans ?_
    have hn := mul_le_mul_of_nonneg_left (add_one_le_exp (-(α*x i/w.p i))) hp.le
    have he : w.p i*(-(α*x i/w.p i)+1) = -α*x i+w.p i := by field_simp
    linarith [mul_le_of_le_one_right hα (hx i).2]
  have hs := sum_le_sum (s:=univ) (fun i _ => step i)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,w.total,one_mul] at hs
  exact hs

theorem one_potential {α : ℝ} (hα : 0 ≤ α) {x : Fin K → ℝ} (hx : unitLoss x)
    (w : Weights K) (a : Fin K) :
    trans α x (potential a) w - potential a w ≤
      α*(x a-stage x w) + K*(α^2/2) := by
  have step (i : Fin K) :
      w.p i * (potential a (advance α x w i) - potential a w) ≤
      ((if i = a then α*x a else 0)-α*(w.p i*x i))+α^2/2 := by
    have hp := w.pos i
    have hv := div_nonneg (mul_nonneg hα (hx i).1) hp.le
    refine (mul_le_mul_of_nonneg_left (pot_change w a i hv) hp.le).trans ?_
    rw [mul_add]
    have he : w.p i*(if i = a then α*x i / w.p i else 0) =
        if i = a then α*x a else 0 := by
      by_cases hh : i = a
      · subst i; rw [if_pos rfl,if_pos rfl]; field_simp
      · simp [hh]
    have hj : w.p i*(w.p i*(-(α*x i/w.p i)+(α*x i/w.p i)^2/2)) =
        -α*(w.p i*x i)+α^2*x i^2/2 := by field_simp
    have hi : x i ^ 2 ≤ 1 := by nlinarith [(hx i).1,(hx i).2]
    rw [he,hj]
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg α)]
  have hs := sum_le_sum (s:=univ) (fun i _ => step i)
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,w.total,one_mul,
    sum_ite_eq',mem_univ,ite_true,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold trans stage
  linarith


-- Conditional on proposal coins, sum over action histories exactly.
-- The domain of a policy law is the set of all statistics of its weights.
abbrev Law (K : ℕ) := (Weights K → ℝ) →ₗ[ℝ] ℝ

def start (hk : 0 < K) : Law K where
  toFun f := f (initial hk)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evolve (μ : Law K) (α : ℝ) (x : Fin K → ℝ) : Law K where
  toFun f := μ (trans α x f)
  map_add' f g := by
    change μ (trans α x (f+g)) = μ _ + μ _
    rw [← map_add]
    congr 1
    funext w
    simp [trans,mul_add,sum_add_distrib]
  map_smul' c f := by
    change μ (trans α x (c • f)) = c • μ (trans α x f)
    rw [← map_smul]
    congr 1
    funext w
    simp only [trans,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

variable (hk : 0 < K) (α : ℕ → ℝ) (x : ℕ → Fin K → ℝ)

def play (S : Finset ℕ) : ℕ → Law K
  | 0 => start hk
  | n+1 =>
    let μ := play S n
    if n ∈ S then evolve μ (α n) (x n) else μ

lemma play_zero (S : Finset ℕ) (f : Weights K → ℝ) :
    play hk α x S 0 f = f (initial hk) := rfl

lemma play_fin (S : Finset ℕ) (n : ℕ) (f : Weights K → ℝ) :
    play hk α x S (n+1) f = if n ∈ S then play hk α x S n (trans (α n) (x n) f)
      else play hk α x S n f := by
  by_cases hn : n ∈ S <;> simp only [play,hn,ite_true,ite_false]
  rfl

lemma play_bound (S : Finset ℕ) (n : ℕ) (f : Weights K → ℝ) (b : ℝ)
    (hf : ∀ w, f w ≤ b) : play hk α x S n f ≤ b := by
  induction n generalizing f with
  | zero => exact hf _
  | succ n ih =>
    rw [play_fin]
    split
    · apply ih
      intro w
      unfold trans
      apply le_trans (sum_le_sum (s:=univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (hf (advance (α n) (x n) w i)) (w.pos i).le))
      rw [← sum_mul,w.total,one_mul]
    · exact ih f hf

lemma play_same {S R : Finset ℕ} (n : ℕ) (h : ∀ j < n, j ∈ S ↔ j ∈ R) :
    play hk α x S n = play hk α x R n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play,play,ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    simp only [h n (by omega)]

lemma play_pause (S : Finset ℕ) {m n : ℕ} (hm : m ≤ n)
    (h : ∀ j ∈ S, j < m) : play hk α x S n = play hk α x S m := by
  induction n,hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h0 : n ∉ S := fun he => (h n he).not_ge hn
    rw [play,if_neg h0,ih]


lemma play_drift {n i : ℕ} (hα : 0 ≤ α i) (hx : unitLoss (x i))
    (hy : unitLoss (x n)) (S : Finset ℕ) (hi : i < n) (hs : ∀ j ∈ S, j < i) :
    play hk α x S n (stage (x n)) -
      play hk α x (insert i S) n (stage (x n)) ≤ α i := by
  have h1 : ∀ j ∈ insert i S, j < i+1 := by
    intro j hj
    rcases mem_insert.mp hj with h|h
    · omega
    · exact Nat.lt_succ_of_lt (hs j h)
  have h2 : ∀ j < i, j ∈ insert i S ↔ j ∈ S := by
    intro j hj
    simp [hj.ne]
  rw [play_pause hk α x S hi.le hs,play_pause hk α x _ hi h1,
    play_fin,if_pos (mem_insert_self _ _),play_same hk α x i h2,← map_sub]
  exact play_bound hk α x S i _ _ (one_update hα hx hy)

def released (F : Finset ℕ) (d : ℕ → ℕ) (t : ℕ) :=
  F.filter (fun i => i+d i < t)
def rate (η : ℝ) (q : ℕ → ℝ) (d : ℕ → ℕ) (i : ℕ) := η / prop q d i
def played (η : ℝ) (q : ℕ → ℝ) (d : ℕ → ℕ) (F : Finset ℕ) (t : ℕ) (b : Coins) :=
  play hk (rate η q d) x (completed d (released F d t) b) t (stage (x t))

theorem play_bias (h : Independent E q N) (d : ℕ → ℕ) (ht : t < N)
    (hq : ∀ i, 0 < q i) (hr : ∀ i ≤ t, q i/2 ≤ prop q d i)
    {η : ℝ} (hη : 0 ≤ η) (F : Finset ℕ) (hx : ∀ i, unitLoss (x i)) :
    E (played hk x η q d F t) -
      E (fun b => if accepted d t b then played hk x η q d F t b else 0)/prop q d t ≤
      2*η * ∑ s ∈ pending d t, q s * ((t:ℝ)-s) := by
  refine honest_bias h d ht hq hr hη (released F d t) (fun _ hi => (mem_filter.mp hi).2)
    (fun S => play hk (rate η q d) x S t (stage (x t))) ?_
  intro S i hi hh
  have hp : 0 < prop q d i := by linarith [hq i,hr i hi.le]
  exact play_drift hk (rate η q d) x (div_nonneg hη hp.le) (hx i) (hx t) S hi hh


-- For the potential argument, append delayed updates at the end of their
-- epoch. On every round actually accepted, this account agrees with play.
def book (η : ℝ) (q : ℕ → ℝ) (d : ℕ → ℕ) (F : Finset ℕ) (a : Fin K)
    (t : ℕ) (b : Coins) :=
  play hk (rate η q d) x (completed d F b) t (potential a)

theorem current {b : Coins} (ha : accepted d t b) (F : Finset ℕ) :
    play hk α x (completed d F b) t =
    play hk α x (completed d (released F d t) b) t := by
  apply play_same
  intro i hi
  simp only [completed,released,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,safe h.2 ha hi⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

lemma book_step (F : Finset ℕ) (hf : t ∈ F) (b : Coins) (a : Fin K)
    {η : ℝ} (hη : 0 ≤ η) (hr : 0 < prop q d t) (hx : unitLoss (x t)) :
    book hk x η q d F a (t+1) b - book hk x η q d F a t b +
      (η/prop q d t) * (if accepted d t b then played hk x η q d F t b else 0) ≤
    if accepted d t b then (η/prop q d t)*x t a + K*((η/prop q d t)^2/2) else 0 := by
  unfold book
  rw [play_fin]
  by_cases ha : accepted d t b
  · have hh : t ∈ completed d F b := mem_filter.mpr ⟨hf,ha⟩
    rw [if_pos hh,if_pos ha,if_pos ha]
    unfold played
    rw [← current hk (rate η q d) x ha,← map_sub,← smul_eq_mul,← map_smul,← map_add]
    apply play_bound
    intro w
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,rate]
    linarith [one_potential (div_nonneg hη hr.le) hx w a]
  · have hh : t ∉ completed d F b := fun h => ha (mem_filter.mp h).2
    rw [if_neg hh,if_neg ha,if_neg ha,sub_self,mul_zero,add_zero]

lemma coin_const (h : Independent E q N) (c : ℝ) : E (fun _ => c) = c := by
  have hh : (fun _ : Coins => c) = c • (fun _ : Coins => (1:ℝ)) := by
    funext b; simp
  rw [hh,map_smul,h.one,smul_eq_mul,mul_one]

theorem round_bound (h : Independent E q N) (ht : t < N)
    (hq : ∀ i, 0 < q i) (hr : ∀ i ≤ t, q i/2 ≤ prop q d i)
    {η : ℝ} (hη : 0 ≤ η) (F : Finset ℕ) (hf : t ∈ F) (hx : ∀ i, unitLoss (x i))
    (a : Fin K) :
    E (book hk x η q d F a (t+1)) - E (book hk x η q d F a t) +
      η*(E (played hk x η q d F t) - x t a) ≤
    K * (η^2 / (2*prop q d t)) + 2*η^2 * ∑ s ∈ pending d t, q s * ((t:ℝ)-s) := by
  have hp : 0 < prop q d t := by linarith [hq t,hr t le_rfl]
  let c := η/prop q d t*x t a+K*((η/prop q d t)^2/2)
  have h0 := h.mono (book hk x η q d F a (t+1) - book hk x η q d F a t +
      (η/prop q d t) • (fun b => if accepted d t b then played hk x η q d F t b else 0))
    (fun b => if accepted d t b then c else 0)
    (fun b => book_step hk x F hf b a hη hp (hx t))
  rw [map_add,map_sub,map_smul,smul_eq_mul,selection h d ht (fun _ => c),coin_const h] at h0
  have hc : prop q d t*c = η*x t a+K*(η^2/(2*prop q d t)) := by
    unfold c
    field_simp
  rw [hc,div_mul_eq_mul_div, mul_div_assoc] at h0
  have hb := mul_le_mul_of_nonneg_left (play_bias hk x h d ht hq hr hη F hx) hη
  linarith


lemma total_book (h : Independent E q N) (F : Finset ℕ) {n : ℕ} (hf : ∀ j ∈ F, j < n)
    (a : Fin K) (η : ℝ) (d : ℕ → ℕ) :
    -(log K) ≤ ∑ i ∈ F, (E (book hk x η q d F a (i+1)) - E (book hk x η q d F a i)) := by
  let f := fun i => E (book hk x η q d F a i)
  have hh (i : ℕ) (_ : i ∈ range n) (hi : i ∉ F) : f (i+1)-f i = 0 := by
    have hu : book hk x η q d F a (i+1) = book hk x η q d F a i := by
      funext b
      have hx : i ∉ completed d F b := fun he => hi (mem_filter.mp he).1
      unfold book
      rw [play_fin,if_neg hx]
    unfold f
    rw [hu,sub_self]
  have h0 : f 0 = log K := by
    change E (fun _ => -log (1/(K:ℝ))) = _
    rw [coin_const h,one_div,log_inv,neg_neg]
  have hn : 0 ≤ f n := by
    have hb : ∀ b, 0 ≤ book hk x η q d F a n b := by
      intro b
      have hi := play_bound hk (rate η q d) x (completed d F b) n
        (-(potential a)) 0 (fun w => neg_nonpos.mpr (pot_nonneg a w))
      rw [map_neg] at hi
      exact neg_nonpos.mp hi
    exact (coin_const h 0).ge.trans (h.mono _ _ hb)
  change _ ≤ ∑ i ∈ F, (f (i+1)-f i)
  rw [sum_subset (show F ⊆ range n from fun i hi => mem_range.mpr (hf i hi)) hh,
    sum_range_sub,h0]
  linarith

def regret (E : Expect) (η : ℝ) (q : ℕ → ℝ) (d : ℕ → ℕ) (F : Finset ℕ)
    (a : Fin K) := ∑ t ∈ F, (E (played hk x η q d F t) - x t a)

lemma prefix_cost (d : ℕ → ℕ) {L : ℝ} (hL : 1 ≤ L)
    (ht : log N ≤ L) (i : ℕ) (hi : i < N) (η : ℝ) :
    η^2/(2 * prop (proposal L d) d i) ≤ 2*L*η^2*(1+(d i:ℝ)) := by
  have hl : 0 < L := by linarith
  have ht' : log ((i:ℝ)+1) ≤ L := by
    exact (log_le_log (by positivity) (by exact_mod_cast hi : (i:ℝ)+1 ≤ N)).trans ht
  have hq := floor_all d hL i ht'
  have hp : 0 < proposal L d i := by unfold proposal; positivity
  apply le_trans (div_le_div_of_nonneg_left (sq_nonneg η) hp
    (show proposal L d i ≤ 2*prop (proposal L d) d i by linarith))
  unfold proposal
  rw [one_div, div_inv_eq_mul]
  exact le_of_eq (by ring)

theorem epoch (d : ℕ → ℕ) {L : ℝ} (hL : 1 ≤ L) (ht : log N ≤ L)
    (h : Independent E (proposal L d) N) (F : Finset ℕ) {n : ℕ} (hn : n ≤ N)
    (hf : ∀ j ∈ F, j < n) {U : ℝ} (hu : (∑ i ∈ range n, (1+(d i:ℝ))) ≤ U)
    (hx : ∀ i, unitLoss (x i)) (a : Fin K) {η : ℝ} (hη : 0 ≤ η) :
    η * regret hk x E η (proposal L d) d F a ≤ log K + (2*L+1)*K*η^2*U := by
  have hl : 0 < L := by linarith
  have hq : ∀ i, 0 < proposal L d i := fun i => by unfold proposal; positivity
  have hr (i : ℕ) (hi : i < N) := floor_all d hL i
    ((log_le_log (by positivity) (by exact_mod_cast hi : (i:ℝ)+1 ≤ N)).trans ht)
  have hs := sum_le_sum (s:=F) (fun i hi =>
    round_bound hk x (d:=d) h ((hf i hi).trans_le hn) hq
      (fun j hj => hr j (hj.trans_lt ((hf i hi).trans_le hn))) hη F hi hx a)
  simp only [sum_add_distrib,← mul_sum] at hs
  have hf' : F ⊆ range n := fun i hi => mem_range.mpr (hf i hi)
  have hD : (∑ i ∈ range n, (d i:ℝ)) ≤ U :=
    le_trans (sum_le_sum (fun i _ => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))) hu
  have hU : 0 ≤ U := le_trans (sum_nonneg (fun i _ => Nat.cast_nonneg (d i))) hD
  have hv : (∑ i ∈ F, η^2/(2*prop (proposal L d) d i)) ≤ 2*L*η^2*U := by
    apply le_trans (sum_le_sum (s:=F) (fun i hi =>
      prefix_cost d hL ht i ((hf i hi).trans_le hn) η))
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_trans (sum_le_sum_of_subset_of_nonneg hf'
      (fun i _ _ => by positivity)) hu) (by positivity)
  have he := (epoch_budget d hl F n hf).trans (div_le_div_of_nonneg_right hD (by positivity))
  have he' : U/(4*L) ≤ K*U/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hK : 1 ≤ (K:ℝ) := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hK hL) hU]
  unfold regret
  linarith [total_book hk x h F hf a η d,mul_le_mul_of_nonneg_left hv
    (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_left (he.trans he') (show 0 ≤ 2*η^2 by positivity)]


-- Dyadic budgets depend only on delays revealed so far.
def cost (d : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, (1+(d i:ℝ))

lemma cap_exists (z : ℝ) : ∃ m : ℕ, z ≤ (2:ℝ)^m := by
  obtain ⟨m,hm⟩ := exists_nat_gt z
  exact ⟨m,hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le)⟩

def level (d : ℕ → ℕ) (n : ℕ) := Nat.find (cap_exists (cost d n))
def times (d : ℕ → ℕ) (N e : ℕ) :=
  (range N).filter (fun i => level d (i+1) = e)

lemma grow_cost (d : ℕ → ℕ) {n m : ℕ} (hn : n ≤ m) : cost d n ≤ cost d m :=
  sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => by positivity)

lemma upper_level (d : ℕ → ℕ) (n : ℕ) : cost d n ≤ 2^level d n := Nat.find_spec (cap_exists (cost d n))

lemma grow_level (d : ℕ → ℕ) {n m : ℕ} (hn : n ≤ m) : level d n ≤ level d m :=
  Nat.find_min' _ ((grow_cost d hn).trans (upper_level d m))

lemma last_level (d : ℕ → ℕ) (hn : 0 < N) :
    (2:ℝ)^level d N ≤ 2 * cost d N := by
  cases hh : level d N with
  | zero =>
    have hh' := grow_cost d (show 1 ≤ N by omega)
    have hmin : 1 ≤ cost d 1 := by simp [cost]
    rw [pow_zero]
    linarith
  | succ n =>
    have hlt : n < Nat.find (cap_exists (cost d N)) := by
      change n < level d N
      omega
    have hgt := not_le.mp (Nat.find_min (cap_exists (cost d N)) hlt)
    rw [pow_succ]
    linarith

def eta (L : ℝ) (K : ℕ) (e : ℕ) := √(log K/((2*L+1)*K*2^e))

lemma balance {A b y : ℝ} (ha : 0 < A) (hb : 0 < b)
    (h : √(b/A) * y ≤ b + A * (√(b/A))^2) :
    y ≤ 2*√(A*b) := by
  have hp : 0 < √(b/A) := by positivity
  rw [sq_sqrt (by positivity)] at h
  rw [← mul_le_mul_iff_right₀ hp]
  apply h.trans
  rw [show √(b/A)*(2*√(A*b)) = 2*(√(b/A)*√(A*b)) by ring,
    ← sqrt_mul (by positivity),show (b/A)*(A*b) = b*b by field_simp,
    sqrt_mul_self hb.le]
  apply le_of_eq
  field_simp
  ring

theorem single_epoch (d : ℕ → ℕ) {L : ℝ} (hL : 1 ≤ L) (ht : log N ≤ L)
    (h : Independent E (proposal L d) N) (hk' : 1 < K)
    (hx : ∀ i, unitLoss (x i)) (a : Fin K) (e : ℕ) :
    regret hk x E (eta L K e) (proposal L d) d (times d N e) a ≤
    2*√((2*L+1)*K*log K)*√((2:ℝ)^e) := by
  have hl : 0 < L := by linarith
  have hg : 0 < log K := log_pos (by exact_mod_cast hk')
  by_cases hs : (times d N e).Nonempty
  · let j := (times d N e).max' hs
    have hj : j ∈ times d N e := max'_mem _ _
    have hi : j < N := mem_range.mp (mem_filter.mp hj).1
    have hu := upper_level d (j+1)
    rw [(mem_filter.mp hj).2] at hu
    have hb := epoch hk x d hL ht h (times d N e) hi
      (fun i hmi => Nat.lt_succ_of_le (le_max' _ _ hmi)) hu hx a
      (show 0 ≤ eta L K e by unfold eta; positivity)
    have h0 : 0 < (2*L+1)*K*2^e := by positivity
    have he : 2*√(((2*L+1)*K*2^e)*log K) =
        2*√((2*L+1)*K*log K)*√((2:ℝ)^e) := by
      rw [mul_right_comm _ _ (log K),Real.sqrt_mul (by positivity),mul_assoc 2]
    rw [← he]
    refine balance h0 hg ?_
    unfold eta at hb
    rw [mul_right_comm _ ((√(log K / ((2*L+1)*K*2^e)))^2)] at hb
    exact hb
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp only [regret,sum_empty]
    positivity

lemma geometric (m : ℕ) :
    (∑ i ∈ range (m+1), √((2:ℝ)^i)) ≤ 7/2*√((2:ℝ)^m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,pow_succ,sqrt_mul (by positivity)]
    have h : 7/5 ≤ √(2:ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg ((2:ℝ)^m))]


def actual (N : ℕ) (d : ℕ → ℕ) (L : ℝ) (t : ℕ) : Coins → ℝ :=
  let e := level d (t+1)
  played hk x (eta L K e) (proposal L d) d (times d N e) t

lemma partition (E : Expect) (N : ℕ) (d : ℕ → ℕ) (L : ℝ) (a : Fin K) :
    (∑ i ∈ range N, E (actual hk x N d L i)) - ∑ i ∈ range N, x i a =
    ∑ e ∈ range (level d N + 1), regret hk x E (eta L K e) (proposal L d) d (times d N e) a := by
  unfold regret times
  simp only [sum_filter]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' : level d (i+1) ∈ range (level d N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (grow_level d (mem_range.mp hi)))
  rw [sum_ite_eq,if_pos hi']
  rfl

theorem horizon (d : ℕ → ℕ) {L : ℝ} (hL : 1 ≤ L) (ht : log N ≤ L)
    (h : Independent E (proposal L d) N) (hk' : 1 < K) (hn : 0 < N)
    (hx : ∀ i, unitLoss (x i)) (a : Fin K) :
    (∑ i ∈ range N, E (actual hk x N d L i)) - ∑ i ∈ range N, x i a ≤
    10*√((2*L+1)*K*log K*((N:ℝ)+∑ i ∈ range N, (d i:ℝ))) := by
  have hl : 0 < L := by linarith
  have hg : 0 < log K := log_pos (by exact_mod_cast hk')
  have hc : cost d N = (N:ℝ)+∑ i ∈ range N, (d i:ℝ) := by
    simp [cost,sum_add_distrib]
  rw [partition hk x E N d L a,← hc]
  have hz : 0 < cost d N := by rw [hc]; positivity
  apply le_trans (sum_le_sum (s:=range (level d N + 1)) (fun e _ =>
    single_epoch hk x d hL ht h hk' hx a e))
  rw [← mul_sum]
  have hu := (geometric (level d N)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (last_level d hn)) (by norm_num))
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hu
  apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have h2 : 7 * √(2:ℝ) ≤ 10 := by
    have hh : √(2:ℝ) < 10/7 := by
      rw [sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    linarith
  rw [sqrt_mul (show 0 ≤ (2*L+1)*K*log K by positivity)]
  linarith [mul_le_mul_of_nonneg_right h2
    (show 0 ≤ √((2*L+1)*K*log K)*√(cost d N) by positivity)]

end Weights


-- Realize the law on the first N coins with false padding after N.
def base : Expect where
  toFun f := f (fun _ => false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fixAt (n : ℕ) (u : Bool) (b : Coins) := write {n} (fun _ => u) b

def flipNext (E : Expect) (n : ℕ) (p : ℝ) : Expect where
  toFun f := p * E (fun b => f (fixAt n true b)) +
    (1-p) * E (fun b => f (fixAt n false b))
  map_add' f g := by
    have hh (u : Bool) : (fun b => (f+g) (fixAt n u b)) =
        (fun b => f (fixAt n u b)) + (fun b => g (fixAt n u b)) := rfl
    simp only [hh,map_add]
    ring
  map_smul' c f := by
    have hh (u : Bool) : (fun b => (c • f) (fixAt n u b)) =
        c • (fun b => f (fixAt n u b)) := rfl
    simp only [hh,map_smul,RingHom.id_apply,smul_eq_mul]
    ring

def schedule (q : ℕ → ℝ) : ℕ → Expect
  | 0 => base
  | n+1 => flipNext (schedule q n) n (q n)

lemma splitNext (q : ℕ → ℝ) (n : ℕ) (f : Coins → ℝ) :
    schedule q (n+1) f = q n * schedule q n (fun b => f (fixAt n true b)) +
    (1-q n) * schedule q n (fun b => f (fixAt n false b)) := rfl

lemma overwrite {n : ℕ} (a : Coins) (b : Coins) (u : Bool) :
    write {n} a (fixAt n u b) = fixAt n (a n) b := by
  funext j
  by_cases hj : j = n <;> simp [fixAt,write,hj]

lemma commute {n i : ℕ} (hi : i < n) (a : Coins) (b : Coins) (u : Bool) :
    write {i} a (fixAt n u b) = fixAt n u (write {i} a b) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [fixAt,write,hi.ne]
  · simp [fixAt,write,hj]

theorem product (q : ℕ → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Independent (schedule q n) q n := by
  induction n with
  | zero =>
    refine ⟨rfl,fun f g hf => hf _,?_⟩
    intro i hi
    omega
  | succ n ih =>
    constructor
    · rw [splitNext,ih.one]
      ring
    · intro f g hfg
      rw [splitNext,splitNext]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih.mono _ _ (fun b => hfg (fixAt n true b))) (hq n).1)
        (mul_le_mul_of_nonneg_left (ih.mono _ _ (fun b => hfg (fixAt n false b)))
          (sub_nonneg.mpr (hq n).2))
    intro i hi a f
    rw [splitNext,splitNext]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with he | hlt
    · subst i
      have he (u : Bool) (b : Coins) : fixAt n u b n = u := by simp [fixAt,write]
      have hz : schedule q n (fun _ => 0) = 0 := coin_const ih 0
      cases hn : a n <;> simp only [he,overwrite,hn,pr,Bool.false_eq_true,Bool.true_eq_false,
        if_true,if_false,hz] <;> ring
    · have he (u : Bool) (b : Coins) : fixAt n u b i = b i := by
        simp [fixAt,write,hlt.ne]
      simp only [he,commute hlt]
      rw [ih.pin i hlt a (fun b => f (fixAt n true b)),
        ih.pin i hlt a (fun b => f (fixAt n false b))]
      ring


def width (N : ℕ) := 1 + log N

theorem regret_one_slot {K : ℕ} (hk : 1 < K) (hn : 0 < N) (d : ℕ → ℕ)
    (x : ℕ → Fin K → ℝ) (hx : ∀ i, unitLoss (x i)) (a : Fin K) :
    (∑ i ∈ range N, schedule (proposal (width N) d) N
        (actual (Nat.zero_lt_of_lt hk) x N d (width N) i))
      - ∑ i ∈ range N, x i a ≤
    10*√((2*width N+1)*K*log K*((N:ℝ)+∑ i ∈ range N, (d i:ℝ))) := by
  have h1 : 1 ≤ width N :=
    le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N))
  have h2 : log N ≤ width N := le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
  have hu : ∀ i, proposal (width N) d i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    have hw : 0 < width N := by linarith
    unfold proposal
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hw.le (Nat.cast_nonneg (α:=ℝ) (d i))]
  exact horizon _ x d h1 h2 (product _ hu N) hk hn hx a


-- Operational check. Hold a separate virtual weight process for each epoch.
-- Its law only changes at the end of a round delivering its own feedback.
section Operational
variable {K : ℕ} (hk : 0 < K) (α : ℕ → ℝ) (x : ℕ → Fin K → ℝ)
variable (d : ℕ → ℕ) (F : Finset ℕ) (b : Coins)

def live (t : ℕ) := play hk α x (completed d (released F d t) b) t

lemma live_play (η : ℝ) (q : ℕ → ℝ) (t : ℕ) :
    played hk x η q d F t b =
      live hk (rate η q d) x d F b t (stage (x t)) := rfl

lemma until_release {i : ℕ} (hi : accepted d i b) (ht : i ≤ t) (hu : t ≤ i+d i) :
    live hk α x d F b t = live hk α x d F b i := by
  have he : completed d (released F d t) b = completed d (released F d i) b := by
    ext j
    simp only [completed,released,mem_filter]
    constructor
    · rintro ⟨⟨hf,hjt⟩,hj⟩
      have hji : j < i := by
        by_contra! h
        rcases eq_or_lt_of_le h with rfl|hl
        · omega
        · have hh := safe hi hj hl
          omega
      exact ⟨⟨hf,safe hj hi hji⟩,hj⟩
    · exact fun h => ⟨⟨h.1.1,h.1.2.trans_le ht⟩,h.2⟩
  unfold live
  rw [he]
  apply play_pause _ _ _ _ ht
  intro j hj
  have hr := (mem_filter.mp (mem_filter.mp hj).1).2
  omega

theorem no_release (hn : ∀ i ∈ F, accepted d i b → i+d i ≠ t) :
    live hk α x d F b (t+1) = live hk α x d F b t := by
  have he : completed d (released F d (t+1)) b = completed d (released F d t) b := by
    ext j
    simp only [completed,released,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1,lt_of_le_of_ne (Nat.le_of_lt_succ h.1.2) (hn j h.1.1 h.2)⟩,h.2⟩,
      fun h => ⟨⟨h.1.1,Nat.lt_succ_of_lt h.1.2⟩,h.2⟩⟩
  unfold live
  rw [he]
  apply play_pause _ _ _ _ (Nat.le_succ t)
  intro j hj
  have hr := (mem_filter.mp (mem_filter.mp hj).1).2
  omega

theorem on_release {i : ℕ} (hi : i ∈ F) (ha : accepted d i b) (he : i+d i = t) :
    live hk α x d F b (t+1) = evolve (live hk α x d F b t) (α i) (x i) ∧
    live hk α x d F b t = live hk α x d F b i := by
  have heq := until_release hk α x d F b ha (show i ≤ t by omega) he.ge
  refine ⟨?_,heq⟩
  rw [heq]
  let R := completed d (released F d (t+1)) b
  have hs : ∀ j ∈ R, j < i+1 := by
    intro j hj
    have h := (mem_filter.mp (mem_filter.mp hj).1).2
    by_contra! hn
    have hx := safe ha (mem_filter.mp hj).2 (by omega : i < j)
    omega
  have hm : i ∈ R := mem_filter.mpr ⟨mem_filter.mpr ⟨hi,by omega⟩,ha⟩
  have hh : play hk α x R i = live hk α x d F b i := by
    unfold live
    apply play_same
    intro j hj
    simp only [R,completed,released,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1,safe h.2 ha hj⟩,h.2⟩,fun h =>
      ⟨⟨h.1.1,by have hu := h.1.2; omega⟩,h.2⟩⟩
  change play hk α x R (t+1) = _
  rw [play_pause hk α x R (show i+1 ≤ t+1 by omega) hs, play, if_pos hm,hh]

theorem bandit_feedback (w : Weights K) (i : Fin K) (u v : Fin K → ℝ)
    (h : u i = v i) (a : ℝ) : advance a u w i = advance a v w i := by
  simp [advance,h]

end Operational


-- The final length of an epoch need not be known when a round is played.
lemma agree_pending {d' : ℕ → ℕ} (hd : ∀ i < t, d i = d' i) :
    pending d t = pending d' t := by
  ext i
  simp only [pending,mem_filter,mem_range]
  by_cases hi : i < t
  · rw [hd i hi]
  · simp [hi]

theorem online {d' : ℕ → ℕ} {b b' : Coins} (N : ℕ) (L : ℝ)
    (hd : ∀ i ≤ t, d i = d' i) (hb : ∀ i ≤ t, b i = b' i) :
    level d (t+1) = level d' (t+1) ∧
    prop (proposal L d) d t = prop (proposal L d') d' t ∧
    (accepted d t b ↔ accepted d' t b') ∧
    (∀ e, (t ∈ times d N e ↔ t ∈ times d' N e)) := by
  have hp := agree_pending (fun i (hi : i < t) => hd i hi.le)
  have hc : cost d (t+1) = cost d' (t+1) := by
    unfold cost
    exact sum_congr rfl (fun i hi => by rw [hd i (Nat.le_of_lt_succ (mem_range.mp hi))])
  have hl : level d (t+1) = level d' (t+1) := by unfold level; simp only [hc]
  refine ⟨hl,?_,?_,fun e => by simp only [times,mem_filter,hl]⟩
  · unfold prop
    rw [hp]
    have hq (i : ℕ) (hi : i ≤ t) : proposal L d i = proposal L d' i := by
      simp only [proposal,hd i hi]
    rw [hq t le_rfl]
    exact congrArg _ (prod_congr rfl (fun i hi => by rw [hq i (earlier hi).1.le]))
  · unfold accepted pins matchOn
    rw [hp]
    have hh (i : ℕ) (hi : i ∈ insert t (pending d' t)) : b i = b' i := by
      rcases mem_insert.mp hi with he|he
      · exact hb i he.le
      · exact hb i (earlier he).1.le
    exact ⟨fun hy i hi => (hh i hi).symm.trans (hy i hi),
      fun hy i hi => (hh i hi).trans (hy i hi)⟩

end


example : ∀ {t : ℕ} {d d' : ℕ → ℕ} {b b' : Coins} (N : ℕ) (L : ℝ), (∀ i ≤ t, d i = d' i) → (∀ i ≤ t, b i = b' i) → level d (t+1) = level d' (t+1) ∧ prop (proposal L d) d t = prop (proposal L d') d' t ∧ (accepted d t b ↔ accepted d' t b') ∧ (∀ e, (t ∈ times d N e ↔ t ∈ times d' N e)) := FrontierRL.Slot476.online
#print axioms FrontierRL.Slot476.online
example : ∀ {d : ℕ → ℕ} {t s : ℕ} {b : Coins}, accepted d s b → accepted d t b → s < t → s + d s < t := FrontierRL.Slot476.safe
#print axioms FrontierRL.Slot476.safe
example : ∀ {K : ℕ} (w : Weights K) (i : Fin K) (u v : Fin K → ℝ), u i = v i → ∀ a : ℝ, advance a u w i = advance a v w i := FrontierRL.Slot476.bandit_feedback
#print axioms FrontierRL.Slot476.bandit_feedback
example : ∀ {t K : ℕ} (hk : 0 < K) (α : ℕ → ℝ) (x : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (F : Finset ℕ) (b : Coins), (∀ i ∈ F, accepted d i b → i+d i ≠ t) → live hk α x d F b (t+1) = live hk α x d F b t := FrontierRL.Slot476.no_release
#print axioms FrontierRL.Slot476.no_release
example : ∀ {t K : ℕ} (hk : 0 < K) (α : ℕ → ℝ) (x : ℕ → Fin K → ℝ) (d : ℕ → ℕ) (F : Finset ℕ) (b : Coins) {i : ℕ}, i ∈ F → accepted d i b → i+d i = t → live hk α x d F b (t+1) = evolve (live hk α x d F b t) (α i) (x i) ∧ live hk α x d F b t = live hk α x d F b i := FrontierRL.Slot476.on_release
#print axioms FrontierRL.Slot476.on_release
example : ∀ {E : Expect} {q : ℕ → ℝ} {N t : ℕ}, Independent E q N → ∀ d : ℕ → ℕ, t < N → ∀ f : Coins → ℝ, E (fun b => if accepted d t b then f b else 0) = prop q d t * E (fun b => f (force d t b)) := FrontierRL.Slot476.selection
#print axioms FrontierRL.Slot476.selection
example : ∀ {d : ℕ → ℕ} {t : ℕ} {F : Finset ℕ}, (∀ i ∈ F, i+d i < t) → ∀ b : Coins, completed d F b ⊆ completed d F (force d t b) ∧ ∀ i ∈ completed d F (force d t b) \ completed d F b, b i = true ∧ ∃ s ∈ pending d t, b s = true ∧ s < i ∧ ∀ j ∈ completed d F b, j ≤ s := FrontierRL.Slot476.completed_prefix
#print axioms FrontierRL.Slot476.completed_prefix
example : ∀ {E : Expect} {q : ℕ → ℝ} {N t K : ℕ} (hk : 0 < K) (x : ℕ → Fin K → ℝ), Independent E q N → ∀ d : ℕ → ℕ, t < N → (∀ i, 0 < q i) → (∀ i ≤ t, q i/2 ≤ prop q d i) → ∀ {η : ℝ}, 0 ≤ η → ∀ F : Finset ℕ, (∀ i, unitLoss (x i)) → E (played hk x η q d F t) - E (fun b => if accepted d t b then played hk x η q d F t b else 0)/prop q d t ≤ 2*η * ∑ s ∈ pending d t, q s * ((t:ℝ)-s) := FrontierRL.Slot476.play_bias
#print axioms FrontierRL.Slot476.play_bias
example : ∀ {N K : ℕ} (hk : 1 < K), 0 < N → ∀ (d : ℕ → ℕ) (x : ℕ → Fin K → ℝ), (∀ i, unitLoss (x i)) → ∀ a : Fin K, (∑ i ∈ range N, schedule (proposal (width N) d) N (actual (Nat.zero_lt_of_lt hk) x N d (width N) i)) - ∑ i ∈ range N, x i a ≤ 10*√((2*width N+1)*K*log K*((N:ℝ)+∑ i ∈ range N, (d i:ℝ))) := FrontierRL.Slot476.regret_one_slot
#print axioms FrontierRL.Slot476.regret_one_slot

end FrontierRL.Slot476

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

-- Arbitrary capacity. Keep may discard a deterministic subset of starts.
structure Plan where
  C : ℕ
  cap : 0 < C
  d : ℕ → ℕ
  keep : ℕ → Bool

variable (P : Plan)
def span (t : ℕ) := P.d t / P.C + 1
def len (t : ℕ) : ℝ := span P t
def room (t : ℕ) := (pending P.d t).filter (fun s => P.keep s ∧ s % P.C = t % P.C)
def prior (t : ℕ) := (room P t).filter (fun s => span P t ≤ span P s)
def mass (s : ℕ) : ℝ := 1/len P s
def load (t : ℕ) := ∑ i ∈ prior P t, mass P i
def offer (t : ℕ) := 1/(2*len P t*(2+load P t)^2)
def prob (t : ℕ) := offer P t * ∏ s ∈ room P t, (1-offer P s)

lemma before {s t : ℕ} (hs : s ∈ room P t) : s < t ∧ t ≤ s+P.d s ∧
    P.keep s ∧ s % P.C = t % P.C := by
  have h := mem_filter.mp hs
  exact ⟨(earlier h.1).1,(earlier h.1).2,h.2⟩

lemma length (s : ℕ) : 1 ≤ len P s := by
  unfold len span
  exact_mod_cast Nat.succ_pos _

lemma lp (s : ℕ) : 0 < len P s := by linarith [length P s]
lemma mp (s : ℕ) : 0 < mass P s := one_div_pos.mpr (lp P s)
lemma nonneg (t : ℕ) : 0 ≤ load P t := sum_nonneg (fun i _ => (mp P i).le)
lemma positive (t : ℕ) : 0 < offer P t := by
  unfold offer
  have := nonneg P t
  have := lp P t
  positivity

lemma small (t : ℕ) : offer P t ≤ 1/(8*len P t) := by
  have hl := lp P t
  have hh := nonneg P t
  unfold offer
  apply one_div_le_one_div_of_le (by positivity)
  linarith [mul_le_mul_of_nonneg_left
    (show 4 ≤ (2+load P t)^2 by nlinarith) hl.le]

lemma unit (i : ℕ) : offer P i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(positive P i).le,(small P i).trans ?_⟩
  have hl := lp P i
  rw [div_le_iff₀ (by positivity)]
  linarith [length P i]

def positions (s : ℕ) := (range (span P s)).image (fun j => s + P.C*j)
lemma member {s t : ℕ} (h1 : s ≤ t) (h2 : t ≤ s+P.d s)
    (h3 : s % P.C = t % P.C) : t ∈ positions P s := by
  have h4 : s/P.C ≤ t/P.C := Nat.div_le_div_right h1
  have h5 : t = s + P.C*(t/P.C - s/P.C) := by
    rw [Nat.mul_sub]
    have h6 := Nat.mod_add_div t P.C
    have h7 := Nat.mod_add_div s P.C
    omega
  apply mem_image.mpr
  refine ⟨t/P.C-s/P.C,mem_range.mpr ?_,h5.symm⟩
  apply Nat.lt_succ_of_le
  rw [Nat.le_div_iff_mul_le P.cap,mul_comm]
  omega

lemma many (s : ℕ) : ((positions P s).card:ℝ) ≤ len P s := by
  unfold len
  exact_mod_cast card_image_le.trans (card_range _).le

lemma position_sum (s : ℕ) :
    ∑ t ∈ positions P s, ((t:ℝ)-s) =
      P.C*((P.d s/P.C:ℕ):ℝ)*len P s/2 := by
  have hinj : Function.Injective (fun j : ℕ => s+P.C*j) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left P.cap (Nat.add_left_cancel h)
  unfold positions
  rw [sum_image hinj.injOn]
  have ht (i : ℕ) : ((s + P.C*i:ℕ):ℝ) - s = (P.C:ℝ)*i := by push_cast; ring
  simp_rw [ht]
  rw [← mul_sum]
  have hsum (n : ℕ) : (∑ i ∈ range (n+1), (i:ℝ)) = n*(n+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  unfold len span
  rw [hsum]
  push_cast
  ring

-- Among intervals covering t, those at least as long as s contribute
-- at most H_s from earlier starts and one from the remaining starts.
theorem tail (t s : ℕ) (hs : s ∈ room P t) (U : Finset ℕ)
    (hu : ∀ i ∈ U, i ∈ room P t ∧ span P s ≤ span P i) :
    ∑ i ∈ U, mass P i ≤ 1 + load P s := by
  have h1 : U.filter (fun i => i < s) ⊆ prior P s := by
    intro i hi
    obtain ⟨hi',hlt⟩ := mem_filter.mp hi
    obtain ⟨ha,hb⟩ := hu i hi'
    obtain ⟨_,hc,hd,he⟩ := before P ha
    obtain ⟨hf,_,_,hg⟩ := before P hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hlt,hf.le.trans hc⟩,hd,he.trans hg.symm⟩,hb⟩
  have h2 : U.filter (fun i => ¬i < s) ⊆ positions P s := by
    intro i hi
    obtain ⟨hi',hlt⟩ := mem_filter.mp hi
    obtain ⟨hi'',_,_,he⟩ := before P (hu _ hi').1
    obtain ⟨_,hc,_,hf⟩ := before P hs
    exact member P (le_of_not_gt hlt) (hi''.le.trans hc) (hf.trans he.symm)
  have h3 := sum_le_sum_of_subset_of_nonneg (f:=mass P) h1 (fun i _ _ => (mp P i).le)
  have h4 := sum_le_sum (s:=U.filter (fun i => ¬i<s))
    (f:=mass P) (g:=fun _ => 1/len P s) (fun i hi =>
      one_div_le_one_div_of_le (lp P s) (show len P s ≤ len P i by
        unfold len
        exact_mod_cast (hu i (mem_filter.mp hi).1).2))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at h4
  have h5 : ((U.filter (fun i => ¬i<s)).card:ℝ) / len P s ≤ 1 := by
    rw [div_le_iff₀ (lp P s),one_mul]
    exact le_trans (by exact_mod_cast card_le_card h2) (many P s)
  unfold load
  rw [← sum_filter_add_sum_filter_not U (fun i => i < s) (mass P)]
  linarith

lemma step {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : x+a ≤ 1+y) :
    a/(2+y)^2 ≤ 1/(1+x)-1/(1+(x+a)) := by
  have ht : 0 < 2+y := by linarith
  have hp : 0 < 1+x := by positivity
  have hq : 0 < 1+(x+a) := by positivity
  have hs : (1+x)*(1+(x+a)) ≤ (2+y)^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) hq.le ht.le
  rw [div_sub_div _ _ hp.ne' hq.ne']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs ha]

lemma ordered (t : ℕ) (U : Finset ℕ) (hs : U ⊆ room P t) :
    2*(∑ s ∈ U, offer P s) ≤ 1 - 1/(1+∑ i ∈ U, mass P i) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨s,h1,h2⟩ := exists_min_image U (span P) h
      have h3 := tail P t s (hs h1) U (fun i hi => ⟨hs hi,h2 i hi⟩)
      have h4 := ih (U.erase s) (erase_ssubset h1) ((erase_subset _ _).trans hs)
      rw [← sum_erase_add _ _ h1] at h3
      have hc := step (mp P s).le (sum_nonneg (fun i _ => (mp P i).le)) h3
      have he : mass P s/(2+load P s)^2 = 2*offer P s := by
        have := lp P s
        have := nonneg P s
        unfold mass offer
        field_simp
      rw [he] at hc
      rw [← sum_erase_add U (offer P) h1,← sum_erase_add U (mass P) h1]
      linarith
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem congestion (t : ℕ) : ∑ i ∈ room P t, offer P i ≤ 1/2 ∧
    offer P t / 2 ≤ prob P t ∧ 0 < prob P t := by
  have h1 := ordered P t (room P t) (Subset.refl _)
  have hz : 0 ≤ ∑ i ∈ room P t, mass P i := sum_nonneg (fun i _ => (mp P i).le)
  have h2 : ∑ i ∈ room P t, offer P i ≤ 1/2 := by
    linarith [show 0 ≤ 1/(1+∑ i ∈ room P t, mass P i) by positivity]
  have hp := positive P t
  have hu := prod_floor (offer P) (room P t) (fun i _ => unit P i)
  have hq : 1/2 ≤ ∏ i ∈ room P t, (1-offer P i) := by linarith
  unfold prob
  exact ⟨h2, by linarith [mul_le_mul_of_nonneg_left hq hp.le],
    mul_pos hp (by linarith)⟩

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable (P : Plan) (U : Finset ℕ)

def Closed := ∀ t ∈ U, ∀ s < t, P.keep s → s ∈ U
def upto (P : Plan) (n : ℕ) := (range n).filter (fun t => P.keep t)
lemma upto_closed (n : ℕ) : Closed P (upto P n) := by
  intro t ht s hs h
  exact mem_filter.mpr ⟨mem_range.mpr (hs.trans (mem_range.mp (mem_filter.mp ht).1)), h⟩

lemma swap_cols (F : Finset ℕ) (R : ℕ → Finset ℕ) (hR : ∀ t ∈ F, R t ⊆ U)
    (f : ℕ → ℕ → ℝ) :
    ∑ t ∈ F, ∑ s ∈ R t, f t s =
    ∑ s ∈ U, ∑ t ∈ F.filter (fun t => s ∈ R t), f t s := by
  have he (t : ℕ) (ht : t ∈ F) : ∑ s ∈ R t, f t s =
      ∑ s ∈ U, if s ∈ R t then f t s else 0 := by
    rw [← sum_filter]
    have h : U.filter (fun s => s ∈ R t) = R t := by
      ext s
      exact ⟨fun hs => (mem_filter.mp hs).2,fun hs => mem_filter.mpr ⟨hR t ht hs,hs⟩⟩
    rw [h]
  rw [sum_congr rfl he, sum_comm]
  simp_rw [sum_filter]

lemma col (s : ℕ) (F : Finset ℕ) :
    F.filter (fun t => s ∈ room P t) ⊆ positions P s := by
  intro t ht
  obtain ⟨h1,h2,_,h3⟩ := before P (mem_filter.mp ht).2
  exact member P h1.le h2 h3

theorem weighted (hc : Closed P U) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ t ∈ U, len P t * (∑ s ∈ prior P t, mass P s * f s) ≤
    ∑ s ∈ U, len P s * f s := by
  have hs (t : ℕ) (ht : t ∈ U) : prior P t ⊆ U := by
    intro s hi
    obtain ⟨h1,_,h2,_⟩ := before P (mem_filter.mp hi).1
    exact hc t ht s h1 h2
  simp_rw [mul_sum]
  rw [swap_cols U U _ hs]
  apply sum_le_sum
  intro s _
  let V := U.filter (fun t => s ∈ prior P t)
  have hi : V ⊆ positions P s :=
    (show V ⊆ U.filter (fun t => s ∈ room P t) from fun i h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp (mem_filter.mp h).2).1⟩).trans (col P s U)
  have hh (t : ℕ) (ht : t ∈ V) : len P t * (mass P s * f s) ≤ f s := by
    have hx : len P t ≤ len P s := by
      unfold len
      exact_mod_cast (mem_filter.mp (mem_filter.mp ht).2).2
    apply le_trans (mul_le_mul_of_nonneg_right hx (mul_nonneg (mp P s).le (hf _)))
    have := lp P s
    unfold mass
    exact le_of_eq (by field_simp)
  have hh' := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right (le_trans
    (by exact_mod_cast card_le_card hi) (many P s)) (hf _))

theorem second (t : ℕ) : (load P t)^2 ≤
    2 * ∑ s ∈ prior P t, mass P s * (1+load P s) := by
  let S := prior P t
  let f := fun i j => if span P i ≤ span P j then mass P i * mass P j else 0
  have h1 (i j : ℕ) : mass P i * mass P j ≤ f i j + f j i := by
    have h0 : 0 ≤ mass P i * mass P j := mul_nonneg (mp P i).le (mp P j).le
    unfold f
    split_ifs <;> linarith
  have h2 (i : ℕ) (hi : i ∈ S) :
      ∑ j ∈ S, f i j ≤ mass P i * (1+load P i) := by
    unfold f
    rw [← sum_filter,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mp P i).le
    apply tail P t i (mem_filter.mp hi).1
    intro j hj
    exact ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
  have hs := sum_le_sum (s:=S) (fun i _ => sum_le_sum (s:=S) (fun j _ => h1 i j))
  simp only [← mul_sum,← sum_mul,sum_add_distrib] at hs
  have hm : ∑ i ∈ S, ∑ j ∈ S, f j i = ∑ i ∈ S, ∑ j ∈ S, f i j := sum_comm
  change (∑ i ∈ S, mass P i)^2 ≤ 2 * ∑ s ∈ S, mass P s * (1+load P s)
  rw [pow_two]
  linarith [sum_le_sum h2]

def work := ∑ s ∈ U, len P s
def delay := ∑ s ∈ U, (P.d s:ℝ)

theorem inverse (hc : Closed P U) :
    (∑ t ∈ U, 1/prob P t) ≤ 48 * work P U := by
  have ha := weighted P U hc (fun _ => 1) (fun _ => by norm_num)
  simp only [mul_one] at ha
  change (∑ t ∈ U, len P t * load P t) ≤ work P U at ha
  have hb := weighted P U hc (fun i => 1+load P i)
    (fun i => add_nonneg (by norm_num) (nonneg P i))
  have hh (t : ℕ) : len P t * load P t ^2 ≤
      2 * (len P t * (∑ i ∈ prior P t, mass P i * (1+load P i))) := by
    linarith [mul_le_mul_of_nonneg_left (second P t) (lp P t).le]
  have hu := sum_le_sum (s:=U) (fun t _ => hh t)
  rw [← mul_sum] at hu
  have he : ∑ s ∈ U, len P s * (1+load P s) =
      work P U + ∑ s ∈ U, len P s * load P s := by
    simp [mul_add,sum_add_distrib,work]
  rw [he] at hb
  have hs (t : ℕ) : 1/prob P t ≤ 16*len P t + 16*(len P t*load P t)
      + 4*(len P t*load P t^2) := by
    apply le_trans (one_div_le_one_div_of_le (half_pos (positive P t)) (congestion P t).2.1)
    unfold offer
    have := lp P t
    have := nonneg P t
    apply le_of_eq
    field_simp
    ring
  have h := sum_le_sum (s:=U) (fun t _ => hs t)
  simp only [sum_add_distrib,← mul_sum] at h
  unfold work at *
  linarith

theorem time_scale :
    work P U ≤ U.card + delay P U / (P.C:ℝ) := by
  have hp : 0 < (P.C:ℝ) := by exact_mod_cast P.cap
  have h1 (s : ℕ) : len P s ≤ 1+(P.d s:ℝ)/P.C := by
    have h0 : (↑(P.d s/P.C) : ℝ) ≤ (P.d s:ℝ)/P.C := by
      rw [le_div_iff₀ hp,mul_comm]
      exact_mod_cast Nat.mul_div_le _ _
    unfold len span
    push_cast
    linarith
  have hs := sum_le_sum (s:=U) (fun s _ => h1 s)
  simpa [work,delay,sum_add_distrib,div_eq_mul_inv,sum_mul] using hs

def price (t : ℕ) := ∑ s ∈ room P t, offer P s*((t:ℝ)-s)
lemma room_sub (hc : Closed P U) {t : ℕ} (ht : t ∈ U) : room P t ⊆ U := by
  intro s hs
  have h := before P hs
  exact hc t ht s h.1 h.2.2.1

theorem price_sum (hc : Closed P U) (F : Finset ℕ) (hf : F ⊆ U) :
    ∑ t ∈ F, price P t ≤ delay P U /16 := by
  unfold price delay
  rw [swap_cols U F _ (fun _ ht => room_sub P U hc (hf ht)),div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro s _
  rw [← mul_sum]
  have h0 := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (t:ℝ)-s)
    (col P s F) (fun t ht _ => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      push_cast
      exact sub_nonneg.mpr (le_add_of_nonneg_right (by positivity)))
  rw [position_sum] at h0
  have hc' : P.C*(↑(P.d s/P.C):ℝ) ≤ (P.d s:ℝ) := by exact_mod_cast Nat.mul_div_le _ _
  have hl := lp P s
  apply le_trans (mul_le_mul (small P s) h0 (by
    apply sum_nonneg
    intro t ht
    exact sub_nonneg.mpr (by exact_mod_cast (before P (mem_filter.mp ht).2).1.le)) (by positivity))
  field_simp
  linarith

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

-- Hybrid regularizer, with an explicit existence proof for the fitted law.
variable {K : ℕ}
structure Mix where
  A : ℝ
  B : ℝ
  a : 0 < A
  b : 0 < B

variable (M : Mix)
def slope (x : ℝ) := M.B*log x - M.A/√x
def curve (u : ℝ) := M.B*u - M.A*exp (-(u/2))

lemma exp_slope (u : ℝ) : slope M (exp u) = curve M u := by
  rw [slope,curve,log_exp,← exp_half,exp_neg,div_eq_mul_inv]

lemma curve_strict : StrictMono (curve M) := by
  intro u v huv
  unfold curve
  have hh : exp (-(v/2)) ≤ exp (-(u/2)) := exp_le_exp.mpr (by linarith)
  linarith [mul_lt_mul_of_pos_left huv M.b, mul_le_mul_of_nonneg_left hh M.a.le]

lemma curve_full : Function.Surjective (curve M) := by
  intro y
  have hb := M.b
  have ha := M.a
  let u := max 0 ((y+M.A)/M.B)
  have hl : curve M (y/M.B) ≤ y := by
    unfold curve
    rw [mul_div_cancel₀ _ hb.ne']
    exact sub_le_self _ (by positivity)
  have hr : y ≤ curve M u := by
    have h1 := (div_le_iff₀ hb).mp (le_max_right 0 ((y+M.A)/M.B))
    have h0 : 0 ≤ u := le_max_left _ _
    have h2 : exp (-(u/2)) ≤ 1 :=
      exp_le_one_iff.mpr (by linarith)
    unfold curve
    change y+M.A ≤ u*M.B at h1
    linarith [mul_le_of_le_one_right ha.le h2]
  have hc : Continuous (curve M) :=
    (continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_exp.comp (continuous_id.div_const _).neg))
  exact intermediate_value_univ _ _ hc ⟨hl,hr⟩

def inverseCurve : ℝ ≃o ℝ := ((curve_strict M).orderIsoOfSurjective _ (curve_full M)).symm
lemma curve_left (x : ℝ) : inverseCurve M (curve M x) = x :=
  (inverseCurve M).apply_symm_apply x
lemma curve_right (x : ℝ) : curve M (inverseCurve M x) = x :=
  (inverseCurve M).symm_apply_apply x

def fitted (p : Weights K) (L : Fin K → ℝ) :=
  ∃ z : ℝ, ∀ i, L i + slope M (p.p i) = z

theorem fit_exists (hk : 0 < K) (L : Fin K → ℝ) :
    ∃ p : Weights K, fitted M p L := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ L ⟨⟨0,hk⟩,mem_univ _⟩
  let R (t : ℝ) (i : Fin K) := exp (inverseCurve M (t-L i))
  let T (t : ℝ) := ∑ i, R t i
  have hc : Continuous T := by
    apply continuous_finset_sum
    intro i _
    exact continuous_exp.comp ((inverseCurve M).continuous.comp
      (continuous_id.sub continuous_const))
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  let x := log (1/K)
  have hl : T (L j+curve M x) ≤ 1 := by
    have hh (i : Fin K) : R (L j+curve M x) i ≤ 1/K := by
      have he : exp x = 1/K := exp_log (by positivity)
      unfold R
      rw [← he,exp_le_exp]
      exact ((inverseCurve M).monotone
        (show L j+curve M x - L i ≤ curve M x by linarith [hj i (mem_univ _)] )).trans_eq
          (curve_left M x)
    have hu := sum_le_sum (s:=univ) (fun i _ => hh i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    convert hu using 1
    field_simp
  have hr : 1 ≤ T (L j+curve M 0) := by
    have hh := single_le_sum (s:=univ) (f:=R (L j+curve M 0))
      (fun i _ => (exp_pos _).le) (mem_univ j)
    apply le_trans _ hh
    simp [R,curve_left]
  obtain ⟨z,hz⟩ := intermediate_value_univ _ _ hc ⟨hl,hr⟩
  refine ⟨⟨R z,fun i => exp_pos _,hz⟩,z,?_⟩
  intro i
  change L i + slope M (exp (inverseCurve M (z-L i))) = z
  rw [exp_slope,curve_right]
  ring

def fit (hk : 0 < K) (L : Fin K → ℝ) := Classical.choose (fit_exists M hk L)
lemma fit_spec (hk : 0 < K) (L : Fin K → ℝ) : fitted M (fit M hk L) L :=
  Classical.choose_spec (fit_exists M hk L)

lemma strict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x < y) :
    slope M x < slope M y := by
  rw [← exp_log hx,← exp_log hy, exp_slope,exp_slope]
  exact curve_strict M (Real.log_lt_log hx h)

lemma count_root (p : Weights K) : (∑ i, √(p.p i)) ≤ √K := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin K => (1:ℝ))
    (fun i => √(p.p i))
  simp only [one_mul,one_pow,fun i => sq_sqrt (p.pos i).le,p.total,mul_one,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact (le_sqrt (sum_nonneg (fun _ _ => sqrt_nonneg _)) (by positivity)).mpr hh

-- No calculus is needed for optimality, including at a pure comparator.
def penalty (x : ℝ) := -2*M.A*√x + M.B*(x*log x)

lemma low_entropy {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (log x + 1)*(y-x) ≤ y*log y-x*log x := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; linarith
  have ht := log_le_sub_one_of_pos (div_pos hx h)
  rw [log_div hx.ne' h.ne'] at ht
  have hs := mul_le_mul_of_nonneg_left ht h.le
  rw [mul_sub y (x/y), mul_div_cancel₀ _ h.ne'] at hs
  linarith

lemma low_root {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    -(1/√x)*(y-x) ≤ -2*√y+2*√x := by
  have hp := sqrt_pos_of_pos hx
  field_simp
  nlinarith [sq_sqrt hx.le,sq_sqrt hy,sq_nonneg (√y-√x)]

lemma convex {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (slope M x+M.B)*(y-x) ≤ penalty M y - penalty M x := by
  have h1 := mul_le_mul_of_nonneg_left (low_root hx hy) M.a.le
  have h2 := mul_le_mul_of_nonneg_left (low_entropy hx hy) M.b.le
  unfold slope penalty
  rw [div_eq_mul_inv] at h1 ⊢
  linarith

def obj (p L : Fin K → ℝ) := ∑ i, (p i*L i + penalty M (p i))

theorem minimum {p : Weights K} {L : Fin K → ℝ} (hp : fitted M p L)
    (q : Fin K → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
    obj M p.p L ≤ obj M q L := by
  obtain ⟨z,hz⟩ := hp
  have h (i : Fin K) : (p.p i*L i+penalty M (p.p i)) + (z+M.B)*(q i-p.p i) ≤
      q i*L i + penalty M (q i) := by
    rw [← hz i]
    linarith [convex M (p.pos i) (hq i)]
  have ht := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hs,p.total,sub_self,mul_zero,add_zero] at ht
  exact ht

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable {K : ℕ} (M : Mix)

def bill (hk : 0 < K) (L : Fin K → ℝ) := obj M (fit M hk L).p L
theorem minimum_change (hk : 0 < K) (L x : Fin K → ℝ) :
    stage x (fit M hk (L+x)) ≤ bill M hk (L+x)-bill M hk L := by
  let q := fit M hk (L+x)
  have h := minimum M (fit_spec M hk L) q.p (fun i => (q.pos i).le) q.total
  have he : bill M hk (L+x) = obj M q.p L + stage x q := by
    change obj M q.p (L+x) = _
    simp only [obj,stage, Pi.add_apply,mul_add,sum_add_distrib]
    ring
  rw [he]
  unfold bill at *
  linarith

theorem minimum_end (hk : 0 < K) (L : Fin K → ℝ) (a : Fin K) :
    bill M hk L ≤ L a := by
  let q := fun i : Fin K => if i = a then (1:ℝ) else 0
  have h := minimum M (fit_spec M hk L) q (fun i => by simp [q]; split <;> norm_num)
    (by simp [q])
  apply h.trans
  have he (i : Fin K) : q i*L i+penalty M (q i) =
      if i = a then L a-2*M.A else 0 := by
    by_cases hi : i = a
    · simp [hi,q,penalty]; ring
    · simp [hi,q,penalty]
  unfold obj
  simp_rw [he]
  simp
  linarith [M.a]

lemma entropy (hk : 0 < K) (p : Weights K) :
    -log K ≤ ∑ i, p.p i * log (p.p i) := by
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have ht := sum_le_sum (s:=univ) (fun i _ => low_entropy (x:=1/K)
    (by positivity) (p.pos i).le)
  rw [← mul_sum,sum_sub_distrib,p.total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [show (K:ℝ)*(1/(K:ℝ)) = 1 by field_simp,← mul_assoc,
    show (K:ℝ)*(1/(K:ℝ)) = 1 by field_simp,log_div one_ne_zero hk'.ne',log_one] at ht
  linarith

theorem minimum_start (hk : 0 < K) :
    -(2*M.A*√K+M.B*log K) ≤ bill M hk 0 := by
  let p := fit M hk (0:Fin K → ℝ)
  change _ ≤ obj M p.p 0
  simp only [obj,Pi.zero_apply,mul_zero,zero_add,penalty,sum_add_distrib,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (count_root p) M.a.le,
    mul_le_mul_of_nonneg_left (entropy hk p) M.b.le]

-- Scalar lower bounds on the change in slope. These follow directly
-- from a log inequality and an identity for the square root.
lemma curv_entropy {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ log x - log y := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  rw [sub_div,div_self hx.ne']
  linarith

lemma curv_root {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ x) :
    (x-y)/(2*x*√x) ≤ 1/√y-1/√x := by
  have hs := sqrt_pos_of_pos hx
  have ht := sqrt_pos_of_pos hy
  have hl := sqrt_le_sqrt h
  have hm : (√x-√y)*(√y*(√x+√y)) ≤ (√x-√y)*(2*x) := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hl)
    nlinarith [sq_sqrt hx.le,sq_sqrt hy.le]
  rw [show x-y = (√x-√y)*(√x+√y) by nlinarith [sq_sqrt hx.le,sq_sqrt hy.le]]
  field_simp
  linarith

lemma multiplier {p q : Weights K} {L R : Fin K → ℝ} {a b : ℝ}
    (hp : ∀ i, L i + slope M (p.p i) = a)
    (hq : ∀ i, L i+R i + slope M (q.p i) = b)
    (hr : ∀ i, 0 ≤ R i) : a ≤ b := by
  by_contra! h
  have he (i : Fin K) : q.p i < p.p i := by
    by_contra! hn
    have hh := curv_entropy (q.pos i) (p.pos i)
    have hs := curv_root (q.pos i) (p.pos i) hn
    have hl : 0 ≤ q.p i-p.p i := sub_nonneg.mpr hn
    have ht : 0 ≤ log (q.p i) - log (p.p i) :=
      le_trans (div_nonneg hl (q.pos i).le) hh
    have hf : 0 ≤ 1/√(p.p i)-1/√(q.p i) :=
      le_trans (div_nonneg hl (mul_nonneg (mul_nonneg (by norm_num) (q.pos i).le)
        (sqrt_nonneg _))) hs
    have hx := hp i
    have hy := hq i
    unfold slope at hx hy
    simp only [div_eq_mul_inv] at hx hy hf
    linarith [mul_nonneg M.b.le ht,mul_nonneg M.a.le hf,hr i]
  have hn : (univ:Finset (Fin K)).Nonempty := by
    by_contra h0
    have hp' := p.total
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty] at hp'
    norm_num at hp'
  obtain ⟨j,hj⟩ := hn
  have h1 := sum_lt_sum (s:=univ) (fun i _ => (he i).le) ⟨j,hj,he j⟩
  rw [p.total,q.total] at h1
  exact lt_irrefl _ h1

theorem sensitivity {p q : Weights K} {L R : Fin K → ℝ} (hp : fitted M p L)
    (hq : fitted M q (L+R)) (hr : ∀ i, 0 ≤ R i) (i : Fin K) :
    M.A*(p.p i-q.p i) ≤ 2*p.p i*√(p.p i)*R i ∧
    M.B*(p.p i-q.p i) ≤ p.p i*R i := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  simp only [Pi.add_apply] at hb
  have ht := multiplier M ha hb hr
  rcases le_total (p.p i) (q.p i) with h | h
  · have he := sub_nonpos.mpr h
    have hs := p.pos i
    have h0 := hr i
    exact ⟨(mul_nonpos_of_nonneg_of_nonpos M.a.le he).trans (by positivity),
      (mul_nonpos_of_nonneg_of_nonpos M.b.le he).trans (by positivity)⟩
  have hd := curv_entropy (p.pos i) (q.pos i)
  have he := curv_root (p.pos i) (q.pos i) h
  have hs : M.A*(1/√(q.p i)-1/√(p.p i)) + M.B*(log (p.p i)-log (q.p i)) ≤ R i := by
    have hx := ha i
    have hy := hb i
    unfold slope at hx hy
    simp only [div_eq_mul_inv] at hx hy ⊢
    linarith
  have hl := add_le_add (mul_le_mul_of_nonneg_left he M.a.le)
    (mul_le_mul_of_nonneg_left hd M.b.le)
  have hh := hl.trans hs
  have h1 := p.pos i
  have h2 := sub_nonneg.mpr h
  have hA := M.a
  have hB := M.b
  constructor
  · have h3 := le_trans (le_add_of_nonneg_right
      (show 0 ≤ M.B*((p.p i-q.p i)/p.p i) by positivity)) hh
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h3
    linarith
  · have h3 := le_trans (le_add_of_nonneg_left
      (show 0 ≤ M.A*((p.p i-q.p i)/(2*p.p i*√(p.p i))) by positivity)) hh
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h3
    linarith

lemma test_loss {p q : Weights K} {L R : Fin K → ℝ} (hp : fitted M p L)
    (hq : fitted M q (L+R)) (hr : ∀ i, 0 ≤ R i) {y : Fin K → ℝ} (hy : unitLoss y) :
    M.B*(stage y p-stage y q) ≤ stage R p := by
  have hi (i : Fin K) : M.B*(p.p i*y i-q.p i*y i) ≤ p.p i*R i := by
    have hs := mul_le_mul_of_nonneg_right (sensitivity M hp hq hr i).2 (hy i).1
    linarith [mul_le_of_le_one_right (mul_nonneg (p.pos i).le (hr i)) (hy i).2]
  unfold stage
  rw [← sum_sub_distrib,mul_sum]
  exact sum_le_sum (fun i _ => hi i)

theorem common {p q : Weights K} {L R : Fin K → ℝ} (hp : fitted M p L)
    (hq : fitted M q (L+R)) (hr : ∀ i, 0 ≤ R i) {y : Fin K → ℝ} (hy : unitLoss y) :
    M.B*|stage y p-stage y q| ≤ stage R p := by
  have hu := test_loss M hp hq hr hy
  have hv := test_loss M hp hq hr (y:=fun i => 1-y i)
    (fun i => ⟨by linarith [(hy i).2],by linarith [(hy i).1]⟩)
  have he (r : Weights K) : stage (fun i => 1-y i) r = 1-stage y r := by
    simp only [stage,mul_sub,mul_one,sum_sub_distrib,r.total]
  rw [he,he] at hv
  rcases le_total (stage y p) (stage y q) with h | h
  · rw [abs_of_nonpos (by linarith : stage y p-stage y q ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ stage y p-stage y q)]
    exact hu

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

-- Integrate a history of fresh arm draws in chronological order. No
-- assumption on a joint probability space for the pending actions is needed.
abbrev Acts (K : ℕ) := ℕ → Fin K
abbrev Kernel (K : ℕ) := ℕ → Acts K → Weights K
variable {K : ℕ}

def localTo {X Y : Type} (n : ℕ) (f : (ℕ → X) → Y) :=
  ∀ a b, (∀ i < n, a i = b i) → f a = f b

def blind {X Y : Type} (s : ℕ) (f : (ℕ → X) → Y) :=
  ∀ a b, (∀ i, i ≠ s → a i = b i) → f a = f b

def causal (k : Kernel K) := ∀ t, localTo t (k t)

variable (k : Kernel K)
def draw (t : ℕ) (f : Acts K → ℝ) (a : Acts K) :=
  ∑ i, (k t a).p i * f (Function.update a t i)

abbrev Op (K : ℕ) := (Acts K → ℝ) →ₗ[ℝ] ℝ
def extendOp (E : Op K) (t : ℕ) : Op K where
  toFun f := E (draw k t f)
  map_add' f g := by
    have he : draw k t (f+g) = draw k t f + draw k t g := by
      funext a
      simp [draw,mul_add,sum_add_distrib]
    rw [he,map_add]
  map_smul' x f := by
    have he : draw k t (x • f) = x • draw k t f := by
      funext a
      simp only [draw,Pi.smul_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he,map_smul]
    rfl

variable (hk : 0 < K)
def paths : ℕ → Op K
  | 0 => {
      toFun := fun f => f (fun _ => ⟨0,hk⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | t+1 => extendOp k (paths t) t

lemma next_draw (t : ℕ) (f : Acts K → ℝ) :
    paths k hk (t+1) f = paths k hk t (draw k t f) := by rw [paths]; rfl

lemma constant (n : ℕ) (x : ℝ) : paths k hk n (fun _ => x) = x := by
  induction n with
  | zero => rw [paths]; rfl
  | succ n ih =>
    have he : draw k n (fun _ => x) = fun _ => x := by
      funext a
      rw [draw,← sum_mul,(k n a).total,one_mul]
    rw [next_draw,he,ih]

lemma path_mono (n : ℕ) (f g : Acts K → ℝ) (h : ∀ a, f a ≤ g a) :
    paths k hk n f ≤ paths k hk n g := by
  induction n generalizing f g with
  | zero => rw [paths]; exact h _
  | succ n ih =>
    rw [next_draw,next_draw]
    exact ih _ _ (fun a => sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (h _) ((k n a).pos i).le))

lemma path_sum {ι : Type} (n : ℕ) (S : Finset ι) (f : ι → Acts K → ℝ) :
    paths k hk n (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, paths k hk n (f i) := by
  rw [← map_sum]
  congr 1
  funext a
  rw [sum_apply]

lemma path_scale (n : ℕ) (f : Acts K → ℝ) (c : ℝ) :
    paths k hk n (fun a => c*f a) = c*paths k hk n f :=
  map_smul (paths k hk n) c f

lemma past_same {Y : Type} {f : Acts K → Y} {s t : ℕ} (h : localTo s f) (hst : s ≤ t)
    (a : Acts K) (i : Fin K) : f (Function.update a t i) = f a := by
  apply h
  intro j hj
  rw [Function.update_of_ne (by omega : j ≠ t)]

lemma history {s n : ℕ} {f : Acts K → ℝ} (hle : s ≤ n) (h : localTo s f) :
    paths k hk n f = paths k hk s f := by
  induction n, hle using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have he : draw k n f = f := by
      funext a
      unfold draw
      simp_rw [past_same h hn,← sum_mul,(k n a).total, one_mul]
    rw [next_draw,he,ih]

lemma equivalent {k' : Kernel K} {n : ℕ} (h : ∀ i < n, k i = k' i) :
    paths k hk n = paths k' hk n := by
  induction n with
  | zero => rw [paths,paths]
  | succ n ih =>
    ext f
    rw [next_draw,next_draw,ih (fun i hi => h i (by omega))]
    congr 1
    unfold draw
    rw [h n (by omega)]

def ratio (s : ℕ) (i : Fin K) (a : Acts K) :=
  if a s = i then 1/(k s a).p i else 0

lemma ratio_pos (s : ℕ) (i : Fin K) (a : Acts K) : 0 ≤ ratio k s i a := by
  unfold ratio
  split
  · exact (one_div_pos.mpr ((k s a).pos i)).le
  · exact le_rfl

lemma ratio_early (h : causal k) {s n : ℕ} (hs : s < n) (i : Fin K) :
    localTo n (ratio k s i) := by
  intro a b ha
  unfold ratio
  rw [ha _ hs,h s a b (fun _ hi => ha _ (hi.trans hs))]

-- A conditional importance identity. A multiplier may depend on intervening
-- draws provided all those draws ignore the action awaiting feedback.
lemma cancel {n s : ℕ} (hs : s < n) (h : causal k)
    (hh : ∀ j, s < j → j < n → blind s (k j))
    (i : Fin K) {f : Acts K → ℝ} (hf : blind s f) :
    paths k hk n (fun a => f a * ratio k s i a) = paths k hk n f := by
  induction n, hs using Nat.le_induction generalizing f with
  | base =>
    have he : draw k s (fun a => f a * ratio k s i a) = f := by
      funext a
      have h0 (j : Fin K) : f (Function.update a s j) = f a :=
        hf _ _ (fun l hl => Function.update_of_ne hl _ _)
      simp only [draw,ratio,h0,Function.update_self,past_same (h s) le_rfl]
      rw [sum_eq_single i]
      · rw [if_pos rfl]
        have := (k s a).pos i
        field_simp
      · intro j _ hj
        simp [hj]
      · simp
    have ht : draw k s f = f := by
      funext a
      have h0 (j : Fin K) : f (Function.update a s j) = f a :=
        hf _ _ (fun l hl => Function.update_of_ne hl _ _)
      simp only [draw,h0,← sum_mul,(k s a).total,one_mul]
    rw [next_draw,next_draw,he,ht]
  | succ n hn ih =>
    have he : draw k n (fun a => f a * ratio k s i a) =
        fun a => draw k n f a * ratio k s i a := by
      funext a
      simp only [draw,past_same (ratio_early k h hn i) le_rfl,sum_mul,mul_assoc]
    have hb : blind s (draw k n f) := by
      intro a b ha
      unfold draw
      rw [hh n hn (by omega) a b ha]
      apply sum_congr rfl
      intro j _
      have hx : f (Function.update a n j) = f (Function.update b n j) := by
        apply hf
        intro l hl
        by_cases hm : l = n
        · rw [hm,Function.update_self,Function.update_self]
        rw [Function.update_of_ne hm,Function.update_of_ne hm,ha l hl]
      rw [hx]
    rw [next_draw,next_draw,he]
    exact ih (fun j hj hj' => hh _ hj (by omega)) hb

lemma one_draw {n s : ℕ} (hs : s < n) (h : causal k)
    (i : Fin K) {f : Acts K → ℝ} (hf : localTo s f) :
    paths k hk n (fun a => f a * ratio k s i a) = paths k hk n f := by
  have hl : localTo (s+1) (fun a => f a * ratio k s i a) := by
    intro a b he
    dsimp only
    rw [hf a b (fun _ hi => he _ (by omega)),ratio_early k h (Nat.lt_succ_self s) i a b he]
  rw [history k hk hs hl,cancel k hk (Nat.lt_succ_self s) h (by intros; omega) i,
    history k hk (s:=s+1) hs (f:=f)]
  · intro a b h0
    exact hf a b (fun j hj => h0 _ (by omega))
  · intro a b h0
    exact hf a b (fun j hj => h0 _ (by omega))

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable (P : Plan)

def pin (t : ℕ) := insert t (room P t)
def take (t : ℕ) (b : Coins) := matchOn (pin P t) (choose t) b
instance (t : ℕ) (b : Coins) : Decidable (take P t b) := by
  unfold take
  infer_instance
def selected (t : ℕ) (b : Coins) := write (pin P t) (choose t) b
def wt (t : ℕ) (b : Coins) := if take P t b then 1/prob P t else 0

lemma wt_nonneg (t : ℕ) (b : Coins) : 0 ≤ wt P t b := by
  unfold wt
  split
  · exact (one_div_pos.mpr (congestion P t).2.2).le
  · exact le_rfl

lemma wt_select {t : ℕ} {b : Coins} (h : take P t b) : b t = true := by
  simpa [choose] using h _ (mem_insert_self _ _)

theorem capacity (b : Coins) (t : ℕ) :
    ((insert t (pending P.d t)).filter (fun s => P.keep s ∧ take P s b)).card ≤ P.C := by
  let S := (insert t (pending P.d t)).filter (fun s => P.keep s ∧ take P s b)
  have h0 (s : ℕ) (hs : s ∈ S) : s ≤ t ∧ t ≤ s + P.d s := by
    rcases mem_insert.mp (mem_filter.mp hs).1 with rfl|h
    · exact ⟨le_rfl,Nat.le_add_right _ _⟩
    · exact ⟨(earlier h).1.le,(earlier h).2⟩
  have h1 (s i : ℕ) (hs : s ∈ S) (hi : i ∈ S) (hl : s < i) :
      s % P.C ≠ i % P.C := by
    intro heq
    have ha := (mem_filter.mp hs).2
    have hb := (mem_filter.mp hi).2.2
    have hh : s ∈ room P i := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hl,(h0 i hi).1.trans (h0 s hs).2⟩,ha.1,heq⟩
    have hn := hb _ (mem_insert_of_mem hh)
    rw [wt_select P ha.2] at hn
    simp [choose,hl.ne] at hn
  rw [← card_range P.C]
  apply card_le_card_of_injOn (fun i => i % P.C)
  · exact fun i _ => mem_range.mpr (Nat.mod_lt _ P.cap)
  · intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (h1 _ _ hi hj h he)
    · exact h
    · exact False.elim (h1 _ _ hj hi h he.symm)

lemma wt_local (t : ℕ) : localTo (t+1) (wt P t) := by
  intro a b h
  have he : take P t a ↔ take P t b := by
    unfold take matchOn
    have hl (i : ℕ) (hi : i ∈ pin P t) : a i = b i := by
      apply h
      rcases mem_insert.mp hi with rfl|hx
      · omega
      · exact Nat.lt_succ_of_lt (before P hx).1
    exact ⟨fun e i hi => (hl i hi).symm.trans (e i hi),
           fun e i hi => (hl i hi).trans (e i hi)⟩
  simp [wt,he]

variable {E : Expect} {N s t : ℕ}

lemma chosen (h : Independent E (offer P) N) (ht : t < N) (f : Coins → ℝ) :
    E (fun b => if take P t b then f b else 0) =
      prob P t * E (fun b => f (selected P t b)) := by
  have hs : ∀ i ∈ pin P t, i < N := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hh
    · exact ht
    · exact (before P hh).1.trans ht
  unfold take selected
  have hm : t ∉ room P t := fun hx => lt_irrefl _ (before P hx).1
  rw [restriction h _ hs, prob, pin, prod_insert hm]
  have hu : ∏ i ∈ room P t, pr (offer P) (choose t) i = ∏ i ∈ room P t, (1-offer P i) := by
    apply prod_congr rfl
    intro i hi
    simp [pr,choose,(before P hi).1.ne]
  rw [hu]
  simp [pr,choose]

lemma mean_scale (E : Expect) (f : Coins → ℝ) (c : ℝ) :
    E (fun a => c*f a) = c*E f := map_smul E c f

lemma trade (h : Independent E (offer P) N) (ht : t < N) (f : Coins → ℝ) :
    E (fun b => wt P t b * f b) = E (fun b => f (selected P t b)) := by
  have he (b : Coins) : wt P t b * f b = 1/prob P t*(if take P t b then f b else 0) := by
    simp [wt,ite_mul]
  simp_rw [he]
  rw [mean_scale,chosen P h ht]
  have := (congestion P t).2.2
  field_simp

lemma moments (h : Independent E (offer P) N) (ht : t < N) :
    E (wt P t) = 1 ∧ E (fun b => wt P t b ^ 2) = 1/prob P t := by
  have h1 := trade P h ht (fun _ => 1)
  simp only [mul_one,h.one] at h1
  refine ⟨h1,?_⟩
  have he (b : Coins) : wt P t b^2 = 1/prob P t * wt P t b := by
    unfold wt
    split <;> ring
  simp_rw [he]
  rw [mean_scale,h1,mul_one]

lemma overlap (h : Independent E (offer P) N) (hs : s < t) (ht : t < N) :
    E (fun b => wt P s b * wt P t b) ≤ 4 := by
  have hp := (congestion P s).2.2
  have hq := (congestion P t).2.2
  have he (b : Coins) : wt P s b * wt P t b ≤ if b s = true ∧ b t = true
      then 1/(prob P s*prob P t) else 0 := by
    by_cases hx : take P s b ∧ take P t b
    · simp [wt,hx.1,hx.2,wt_select P hx.1,wt_select P hx.2]
      field_simp
      exact le_rfl
    unfold wt
    split_ifs <;> first | tauto | positivity | (simp <;> positivity)
  apply le_trans (h.mono _ _ he)
  rw [pair_moment h hs ht, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hs' : offer P s ≤ 2*prob P s := by linarith [(congestion P s).2.1]
  have ht' : offer P t ≤ 2*prob P t := by linarith [(congestion P t).2.1]
  linarith [mul_le_mul hs' ht' (positive P t).le (by positivity)]

-- A bound for intervening proposals independent of the action process.
def suffixPrice (s t : ℕ) (b : Coins) :=
  ∑ i ∈ Ioo s t, if b i = true then 1/prob P i else 0
def allPrice (t : ℕ) (b : Coins) :=
  ∑ s ∈ room P t, if b s = true then suffixPrice P s t b else 0

lemma suffix_pos (s t : ℕ) (b : Coins) : 0 ≤ suffixPrice P s t b := by
  apply sum_nonneg
  intro i _
  have := (congestion P i).2.2
  split <;> positivity

theorem mean_price (h : Independent E (offer P) N) (ht : t < N) :
    E (allPrice P t) ≤ 2*price P t := by
  unfold allPrice price
  rw [expect_sum E _ (fun s b => if b s = true then suffixPrice P s t b else 0),mul_sum]
  apply sum_le_sum
  intro s hs
  have he (b : Coins) : (if b s = true then suffixPrice P s t b else 0) =
      ∑ i ∈ Ioo s t, if b s = true ∧ b i = true then 1/prob P i else 0 := by
    by_cases hx : b s = true <;> simp [hx,suffixPrice]
  simp_rw [he]
  rw [expect_sum]
  have hi : ((t-s-1 : ℕ):ℝ) ≤ (t:ℝ)-s := by
    have := (before P hs).1
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : t-s-1+s ≤ t)
  calc
    _ ≤ ∑ _i ∈ Ioo s t, 2*offer P s := by
      apply sum_le_sum
      intro i hi'
      obtain ⟨h1,h2⟩ := mem_Ioo.mp hi'
      rw [pair_moment h h1 (h2.trans ht),← mul_div_assoc, div_le_iff₀ (congestion P i).2.2]
      linarith [mul_le_mul_of_nonneg_left (congestion P i).2.1 (positive P s).le]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioo]
      linarith [mul_le_mul_of_nonneg_left hi (positive P s).le]

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable {K : ℕ}
structure Game (K : ℕ) where
  hk : 0 < K
  P : Plan
  M : Mix
  x : ℕ → Fin K → ℝ
  hx : ∀ t, unitLoss (x t)
  F : Finset ℕ

variable (G : Game K)

-- The policy for one epoch. Only the chosen action at an admitted
-- round and that arm's loss are used when it releases.
def raw (b : Coins) (t : ℕ) (p : Weights K) (j i : Fin K) :=
  wt G.P t b * G.x t i * (if j = i then 1/p.p i else 0)

def policy (b : Coins) (t : ℕ) (a : Acts K) : Weights K :=
  fit G.M G.hk (fun i => ∑ s ∈ G.F,
    if _h : s+G.P.d s < t then raw G b s (policy b s a) (a s) i else 0)
termination_by t
decreasing_by omega

def Y (b : Coins) (s : ℕ) (a : Acts K) (i : Fin K) :=
  wt G.P s b * G.x s i * ratio (policy G b) s i a

def sumY (b : Coins) (S : Finset ℕ) (a : Acts K) (i : Fin K) := ∑ s ∈ S, Y G b s a i
def past (t : ℕ) := G.F.filter (fun s => s + G.P.d s < t)
def seen (t : ℕ) := G.F.filter (fun s => s < t)
def unready (t : ℕ) := G.F.filter (fun s => s < t ∧ t ≤ s+G.P.d s)

lemma operation (b : Coins) (t : ℕ) (a : Acts K) :
    policy G b t a = fit G.M G.hk (sumY G b (past G t) a) := by
  rw [policy]
  congr 1
  funext i
  simp [past,sumY,sum_filter,Y,raw,ratio]

lemma causality (s : ℕ) (b b' : Coins) (a a' : Acts K)
    (hb : ∀ i < s, b i = b' i)
    (ha : ∀ i ∈ past G s, a i = a' i) :
    policy G b s a = policy G b' s a' := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rw [operation,operation]
    congr 1
    funext j
    apply sum_congr rfl
    intro i hi
    have hx := (mem_filter.mp hi).2
    have ht : i < s := by omega
    have hp : policy G b i a = policy G b' i a' := by
      apply ih _ ht (fun _ h => hb _ (by omega))
      intro l hl
      apply ha
      obtain ⟨hf,he⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hf, he.trans ht⟩
    have hw : wt G.P i b = wt G.P i b' :=
      wt_local G.P i b b' (fun _ h => hb _ (by omega))
    unfold Y ratio
    rw [hw,hp,ha i hi]

lemma regular (b : Coins) : causal (policy G b) := by
  intro t a a' h
  apply causality G _ _ _ _ _ (fun _ _ => rfl)
  intro i hi
  have hh := (mem_filter.mp hi).2
  exact h i (by omega)

lemma hidden {s t : ℕ} (b : Coins) (hs : t ≤ s+G.P.d s) :
    blind s (policy G b t) := by
  intro a a' h
  apply causality G _ _ _ _ _ (fun _ _ => rfl)
  intro i hi
  have hh := (mem_filter.mp hi).2
  exact h i (by rintro rfl; omega)

lemma nonnegative (b : Coins) (s : ℕ) (a : Acts K) (i : Fin K) :
    0 ≤ Y G b s a i :=
  mul_nonneg (mul_nonneg (wt_nonneg _ _ _) (G.hx s i).1) (ratio_pos _ _ _ _)

def run (b : Coins) (n : ℕ) := paths (policy G b) G.hk n
def mean (n t : ℕ) (b : Coins) :=
  run G b n (fun a => stage (G.x t) (policy G b t a))

theorem test {n s : ℕ} (b : Coins) (hs : s < n)
    (p : Acts K → Weights K) (hp : localTo s p) :
    run G b n (fun a => stage (Y G b s a) (p a)) =
    wt G.P s b * run G b n (fun a => stage (G.x s) (p a)) := by
  unfold run stage
  rw [path_sum _ _ _ _ (fun i a => (p a).p i * Y G b s a i),
    path_sum _ _ _ _ (fun i a => (p a).p i * G.x s i),mul_sum]
  apply sum_congr rfl
  intro i _
  let f := fun a => wt G.P s b * ((p a).p i*G.x s i)
  have hh : localTo s f := by
    intro a a' h
    unfold f
    rw [hp _ _ h]
  have he (a : Acts K) : (p a).p i * Y G b s a i =
      f a * ratio (policy G b) s i a := by unfold Y f; ring
  simp_rw [he]
  rw [one_draw _ G.hk hs (regular G b) _ hh]
  exact path_scale _ _ _ _ _

lemma stage_unit (p : Weights K) {y : Fin K → ℝ} (hy : unitLoss y) :
    stage y p ≤ 1 :=
  (sum_le_sum (s:=univ) (fun i _ =>
    mul_le_of_le_one_right (p.pos i).le (hy i).2)).trans_eq p.total

lemma test_bound {n s : ℕ} (b : Coins) (hs : s < n)
    (p : Acts K → Weights K) (hp : localTo s p) :
    run G b n (fun a => stage (Y G b s a) (p a)) ≤ wt G.P s b := by
  rw [test G b hs p hp]
  refine mul_le_of_le_one_right (wt_nonneg _ _ _) ?_
  exact (path_mono _ _ _ _ (fun _ => 1) (fun a => stage_unit (p a) (G.hx s))).trans_eq
    (constant _ _ _ _)

theorem comparator {n s : ℕ} (b : Coins) (hs : s < n) (i : Fin K) :
    run G b n (fun a => Y G b s a i) = wt G.P s b * G.x s i := by
  let f := fun _ : Acts K => wt G.P s b * G.x s i
  exact (one_draw _ G.hk hs (regular G b) i (f:=f) (fun _ _ _ => rfl)).trans
    (constant _ _ _ _)

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable {K : ℕ}
def quadratic (p : Weights K) (y : Fin K → ℝ) :=
  ∑ i, p.p i * √(p.p i) * y i ^ 2

def pair (p : Weights K) (y z : Fin K → ℝ) :=
  ∑ i, p.p i*y i*z i

variable (G : Game K) (b : Coins) {s t N : ℕ}

theorem current_moment (ht : t < N) :
    run G b N (fun a => quadratic (policy G b t a) (Y G b t a)) ≤
    √K * wt G.P t b ^ 2 := by
  let p := policy G b t
  let f (i : Fin K) (a : Acts K) := √((p a).p i) * (wt G.P t b*G.x t i)^2
  have he (i : Fin K) (a : Acts K) :
      (policy G b t a).p i * √((policy G b t a).p i) * Y G b t a i ^ 2 =
      f i a * ratio (policy G b) t i a := by
    have hp := (policy G b t a).pos i
    unfold Y f p ratio
    split
    · field_simp
    · ring
  have h1 (i : Fin K) :
      run G b N (fun a => f i a * ratio (policy G b) t i a) = run G b N (f i) := by
    apply one_draw _ _ ht (regular G b)
    intro a a' h
    unfold f p
    rw [regular G b t a a' h]
  have hl (a : Acts K) : ∑ i, f i a ≤ √K * wt G.P t b ^ 2 := by
    apply le_trans (b:=∑ i, √((p a).p i)*wt G.P t b^2)
    · apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      rw [mul_pow]
      apply mul_le_of_le_one_right (sq_nonneg _)
      nlinarith [(G.hx t i).1,(G.hx t i).2]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (count_root (p a)) (sq_nonneg _)
  unfold quadratic
  simp_rw [he]
  have h2 := path_sum (policy G b) G.hk N univ
    (fun i a => f i a * ratio (policy G b) t i a)
  change _ = ∑ i, run G b N (fun a => f i a * ratio (policy G b) t i a) at h2
  simp_rw [h1] at h2
  unfold run at *
  rw [h2,← path_sum]
  exact (path_mono _ _ _ _ _ hl).trans_eq (constant _ _ _ _)

-- If s is pending, the fitted distribution at t and all intervening
-- kernels ignore the action at s. Cancel each factor separately.
theorem missing_pair (hs : s < t) (hd : t ≤ s+G.P.d s) (ht : t < N)
    (i : Fin K) {f : Acts K → ℝ} (hf : localTo t f) (hb : blind s f) :
    run G b N (fun a => f a*ratio (policy G b) s i a*ratio (policy G b) t i a) =
    run G b N f := by
  have hh : localTo t (fun a => f a*ratio (policy G b) s i a) := by
    intro a a' h
    dsimp only
    rw [hf _ _ h,ratio_early _ (regular G b) hs i _ _ h]
  unfold run
  rw [one_draw _ _ ht (regular G b) _ hh,history _ _ ht.le hh,history _ _ ht.le hf]
  exact cancel _ _ hs (regular G b)
    (fun j _ hj => hidden G b (hj.le.trans hd)) _ hb

theorem cross_moment (hs : s < t) (hd : t ≤ s+G.P.d s) (ht : t < N) :
    run G b N (fun a => pair (policy G b t a) (Y G b s a) (Y G b t a)) ≤
    wt G.P s b * wt G.P t b := by
  let f (i : Fin K) (a : Acts K) :=
    (policy G b t a).p i * ((wt G.P s b*wt G.P t b)*(G.x s i*G.x t i))
  have h1 (i : Fin K) : run G b N (fun a =>
      (policy G b t a).p i*Y G b s a i*Y G b t a i) = run G b N (f i) := by
    have he (a : Acts K) :
        (policy G b t a).p i*Y G b s a i*Y G b t a i =
        f i a*ratio (policy G b) s i a*ratio (policy G b) t i a := by unfold f Y; ring
    simp_rw [he]
    apply missing_pair G b hs hd ht
    · intro a a' h
      unfold f
      rw [regular G b t a a' h]
    · intro a a' h
      unfold f
      rw [hidden G b hd _ _ h]
  have hn (a : Acts K) : ∑ i, f i a ≤ wt G.P s b * wt G.P t b := by
    apply le_trans (b:=∑ i, (policy G b t a).p i*(wt G.P s b*wt G.P t b))
    · apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ ((policy G b t a).pos i).le
      apply mul_le_of_le_one_right (mul_nonneg (wt_nonneg _ _ _) (wt_nonneg _ _ _))
      exact (mul_le_of_le_one_right (G.hx s i).1 (G.hx t i).2).trans (G.hx s i).2
    rw [← sum_mul,(policy G b t a).total,one_mul]
  have he := path_sum (policy G b) G.hk N univ
    (fun i a => (policy G b t a).p i*Y G b s a i*Y G b t a i)
  change run G b N (fun a => pair (policy G b t a) (Y G b s a) (Y G b t a)) =
    ∑ i, run G b N (fun a => (policy G b t a).p i*Y G b s a i*Y G b t a i) at he
  simp_rw [h1] at he
  rw [he]
  unfold run
  rw [← path_sum]
  exact (path_mono _ _ _ _ _ hn).trans_eq (constant _ _ _ _)

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable {K : ℕ}

theorem split_cost (M : Mix) (p q : Weights K) {L y z : Fin K → ℝ}
    (hp : fitted M p L) (hq : fitted M q (L+(y+z)))
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i) :
    stage y p - stage y q ≤ 2/M.A*quadratic p y + 1/M.B*pair p y z := by
  have hs (i : Fin K) : p.p i - q.p i ≤
      2/M.A * (p.p i*√(p.p i)*y i) + 1/M.B*(p.p i*z i) := by
    obtain ⟨h1,h2⟩ := sensitivity M hp hq (fun i => add_nonneg (hy i) (hz i)) i
    simp only [Pi.add_apply] at h1 h2
    have ha := M.a
    have hb := M.b
    rw [← mul_le_mul_iff_right₀ (mul_pos ha hb)]
    field_simp
    by_cases h : 2*√(p.p i)*M.B ≤ M.A
    · linarith [mul_le_mul_of_nonneg_right h (mul_nonneg (p.pos i).le (hz i)),
        mul_le_mul_of_nonneg_left h1 hb.le]
    · linarith [mul_le_mul_of_nonneg_right (le_of_not_ge h)
        (mul_nonneg (p.pos i).le (hy i)),mul_le_mul_of_nonneg_left h2 ha.le]
  unfold quadratic pair stage
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith [mul_le_mul_of_nonneg_right (hs i) (hy i)]

variable (G : Game K) (b : Coins)

def bookCost (a : Acts K) (t : ℕ) := bill G.M G.hk (sumY G b (seen G t) a)

lemma sum_join (a : Acts K) (t : ℕ) (ht : t ∈ G.F) :
    sumY G b (seen G (t+1)) a = sumY G b (seen G t) a + Y G b t a ∧
    sumY G b (seen G (t+1)) a =
      sumY G b (past G t) a + (Y G b t a + sumY G b (unready G t) a) := by
  have he : seen G (t+1) = insert t (seen G t) := by
    ext s
    simp only [seen,mem_filter,mem_insert]
    by_cases hs : s = t
    · simp [hs,ht]
    · simp [hs,show s < t+1 ↔ s<t by omega]
  have ht' : t ∉ seen G t := by simp [seen]
  have h1 : sumY G b (seen G (t+1)) a = sumY G b (seen G t) a + Y G b t a := by
    funext i
    rw [he]
    simp [sumY,sum_insert ht',add_comm]
  refine ⟨h1,?_⟩
  have hs : seen G t = past G t ∪ unready G t := by
    ext s
    simp only [seen,past,unready,mem_filter,mem_union]
    constructor
    · intro h
      by_cases he' : s + G.P.d s < t
      · exact Or.inl ⟨h.1,he'⟩
      · exact Or.inr ⟨h.1,h.2,le_of_not_gt he'⟩
    · rintro (⟨h,h'⟩ | ⟨h,h',_⟩) <;> exact ⟨h, by omega⟩
  have hd : Disjoint (past G t) (unready G t) :=
    disjoint_left.mpr (fun i hi hj =>
      (not_lt.mpr (mem_filter.mp hj).2.2) (mem_filter.mp hi).2)
  rw [h1,hs]
  funext i
  simp only [Pi.add_apply,sumY,sum_union hd]
  ring

lemma pair_add (a : Acts K) (t : ℕ) (p : Weights K) (y : Fin K → ℝ) :
    pair p y (sumY G b (unready G t) a) =
    ∑ s ∈ unready G t, pair p (Y G b s a) y := by
  simp only [pair,sumY,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def temp (t : ℕ) (a : Acts K) :=
  stage (Y G b t a) (policy G b t a)
    - (2/G.M.A)*quadratic (policy G b t a) (Y G b t a)
    - (1/G.M.B)*∑ s ∈ unready G t, pair (policy G b t a) (Y G b s a) (Y G b t a)

lemma path_step (a : Acts K) (t : ℕ) :
    (if t ∈ G.F then temp G b t a else 0) ≤ bookCost G b a (t+1)-bookCost G b a t := by
  by_cases ht : t ∈ G.F
  · rw [if_pos ht]
    let q := fit G.M G.hk (sumY G b (seen G (t+1)) a)
    have hq := fit_spec G.M G.hk (sumY G b (seen G (t+1)) a)
    change fitted G.M q _ at hq
    obtain ⟨he,hj⟩ := sum_join G b a t ht
    rw [hj] at hq
    have hp : fitted G.M (policy G b t a) (sumY G b (past G t) a) := by
      rw [operation]
      exact fit_spec _ _ _
    have hs := split_cost G.M _ _ hp hq (nonnegative G b t a)
      (fun i => sum_nonneg (fun j _ => nonnegative G b j a i))
    rw [pair_add] at hs
    have hu := minimum_change G.M G.hk (sumY G b (seen G t) a) (Y G b t a)
    rw [← he] at hu
    unfold temp bookCost
    unfold q at hs
    linarith
  · rw [if_neg ht]
    have h : seen G (t+1) = seen G t := by
      ext i
      by_cases hh : i = t
      · simp [hh,seen,ht]
      · simp [seen,show i < t+1 ↔ i<t by omega]
    simp [bookCost,h]

def overhead := 2*G.M.A*√K + G.M.B*log K

theorem deterministic (a : Acts K) (i : Fin K) (N : ℕ) (hf : G.F ⊆ range N) :
    ∑ t ∈ G.F, (temp G b t a - Y G b t a i) ≤ overhead G := by
  have h0 : sumY G b (seen G 0) a = 0 := by ext; simp [sumY,seen]
  have hn : seen G N = G.F := by
    ext t
    exact ⟨fun ht => (mem_filter.mp ht).1,
      fun ht => mem_filter.mpr ⟨ht,mem_range.mp (hf ht)⟩⟩
  have hu := sum_le_sum (s:=range N) (fun t _ => path_step G b a t)
  have he : (range N).filter (fun t => t ∈ G.F) = G.F := by
    ext t
    exact ⟨fun ht => (mem_filter.mp ht).2,fun ht => mem_filter.mpr ⟨hf ht,ht⟩⟩
  rw [← sum_filter,he,sum_range_sub] at hu
  unfold bookCost at hu
  rw [h0,hn] at hu
  rw [sum_sub_distrib]
  have hl := minimum_end G.M G.hk (sumY G b G.F a) i
  change _ ≤ ∑ t ∈ G.F, Y G b t a i at hl
  unfold overhead
  linarith [minimum_start G.M G.hk]

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable {K : ℕ} (G : Game K) {N t : ℕ}

def debt (t : ℕ) (b : Coins) := ∑ s ∈ unready G t, wt G.P s b*wt G.P t b
def due (N : ℕ) (i : Fin K) (t : ℕ) (b : Coins) :=
  wt G.P t b*mean G N t b - (2/G.M.A)*(√K*wt G.P t b^2)
   - (1/G.M.B)*debt G t b - wt G.P t b*G.x t i

lemma conditional_step (b : Coins) (i : Fin K) (ht : t < N) :
    due G N i t b ≤ run G b N (fun a => temp G b t a-Y G b t a i) := by
  have he := test G b ht (policy G b t) (regular G b t)
  have hm := current_moment G b ht
  have hc := path_sum (policy G b) G.hk N (unready G t)
    (fun s a => pair (policy G b t a) (Y G b s a) (Y G b t a))
  have hs (s : ℕ) (hh : s ∈ unready G t) :=
    cross_moment G b (mem_filter.mp hh).2.1 (mem_filter.mp hh).2.2 ht
  have hu := sum_le_sum hs
  unfold run at hu
  rw [← hc] at hu
  have ha := G.M.a
  have hb := G.M.b
  let op := run G b N
  let L (a : Acts K) := stage (Y G b t a) (policy G b t a)
  let R (a : Acts K) := quadratic (policy G b t a) (Y G b t a)
  let T (a : Acts K) := ∑ s ∈ unready G t, pair (policy G b t a) (Y G b s a) (Y G b t a)
  let X (a : Acts K) := Y G b t a i
  change due G N i t b ≤ op (L - (2/G.M.A) • R - (1/G.M.B) • T - X)
  rw [map_sub,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change op L = wt G.P t b*mean G N t b at he
  change op R ≤ _ at hm
  change op T ≤ debt G t b at hu
  have hx : op X = _ := comparator G b ht i
  unfold due
  rw [he,hx]
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2/G.M.A by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 1/G.M.B by positivity)]

theorem conditional (b : Coins) (i : Fin K) (hf : G.F ⊆ range N) :
    ∑ t ∈ G.F, due G N i t b ≤ overhead G := by
  have hs := sum_le_sum (s:=G.F) (fun t ht => conditional_step G b i (mem_range.mp (hf ht)))
  unfold run at hs
  rw [← path_sum] at hs
  exact hs.trans ((path_mono _ _ _ _ (fun _ => overhead G)
    (fun a => deterministic G b a i N hf)).trans_eq (constant _ _ _ _))

variable {E : Expect}

lemma debt_bound (h : Independent E (offer G.P) N) (ht : t < N) :
    E (debt G t) ≤ 4*(unready G t).card := by
  unfold debt
  rw [expect_sum]
  have hu := sum_le_sum (s:=unready G t) (fun s hs => overlap G.P h
    (mem_filter.mp hs).2.1 ht)
  simpa [sum_const,mul_comm] using hu

def selectedLoss (E : Expect) (N t : ℕ) :=
  E (fun b => mean G N t (selected G.P t b))

lemma estimate (h : Independent E (offer G.P) N) (ht : t < N) (i : Fin K) :
    selectedLoss G E N t - G.x t i ≤ E (due G N i t)
       + (2*√K/G.M.A)*(1/prob G.P t) + (4/G.M.B)*(unready G t).card := by
  have he : due G N i t =
      (fun b => wt G.P t b * mean G N t b) -
      (2/G.M.A*√K) • (fun b => wt G.P t b^2) -
      (1/G.M.B) • debt G t - G.x t i • wt G.P t := by
    funext b
    simp only [due,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hb := G.M.b
  unfold selectedLoss
  rw [he,map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,trade G.P h ht,(moments G.P h ht).1,(moments G.P h ht).2]
  have hu := mul_le_mul_of_nonneg_left (debt_bound G h ht)
    (show 0 ≤ 1/G.M.B by positivity)
  simp only [div_eq_mul_inv] at hu ⊢
  linarith

lemma count_pending :
    (∑ t ∈ G.F, ((unready G t).card:ℝ)) ≤ delay G.P G.F := by
  have h1 (t : ℕ) (_ht : t ∈ G.F) : unready G t ⊆ G.F := filter_subset _ _
  have he := swap_cols G.F G.F (unready G) h1 (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  apply sum_le_sum
  intro s _
  have hs : G.F.filter (fun t => s ∈ unready G t) ⊆ Ico (s+1) (s+1+G.P.d s) := by
    intro t ht
    obtain ⟨h2,h3⟩ := (mem_filter.mp (mem_filter.mp ht).2).2
    exact mem_Ico.mpr ⟨h2,by omega⟩
  have hu := card_le_card hs
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hu
  exact_mod_cast hu

theorem account (h : Independent E (offer G.P) N) (i : Fin K)
    (hN : G.F ⊆ range N) (U : Finset ℕ) (hf : G.F ⊆ U) (hc : Closed G.P U) :
    (∑ t ∈ G.F, (selectedLoss G E N t - G.x t i)) ≤
    overhead G + (96*√K/G.M.A)*(U.card+delay G.P U/(G.P.C:ℝ)) +
      (4/G.M.B)*delay G.P U := by
  have h1 := sum_le_sum (s:=G.F) (fun t ht => estimate G h (mem_range.mp (hN ht)) i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← expect_sum] at h1
  have h2 := h.mono _ (fun _ => overhead G) (fun b => conditional G b i hN)
  rw [coin_const h] at h2
  have h3 := sum_le_sum_of_subset_of_nonneg (f:=fun t => 1/prob G.P t) hf
    (fun t _ _ => (one_div_pos.mpr (congestion G.P t).2.2).le)
  have h4 := h3.trans ((inverse G.P U hc).trans (mul_le_mul_of_nonneg_left
    (time_scale G.P U) (by norm_num : (0:ℝ) ≤ 48)))
  have h5 : delay G.P G.F ≤ delay G.P U :=
    sum_le_sum_of_subset_of_nonneg hf (fun t _ _ => Nat.cast_nonneg _)
  have ha := G.M.a
  have hb := G.M.b
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*√K/G.M.A by positivity)
  have h7 := mul_le_mul_of_nonneg_left ((count_pending G).trans h5)
    (show 0 ≤ 4/G.M.B by positivity)
  simp only [div_eq_mul_inv] at h1 h6 h7 ⊢
  linarith

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable {K : ℕ} (G : Game K) {s t N : ℕ}

def beginSet (G : Game K) (s t : ℕ) := (past G t).filter (fun i => i < s)
def rest (G : Game K) (s t : ℕ) := (past G t).filter (fun i => s < i)
def initialScore (G : Game K) (s t : ℕ) (b : Coins) (a : Acts K) :=
  sumY G b (beginSet G s t) a
def reference (G : Game K) (s t : ℕ) (b : Coins) (a : Acts K) :=
  fit G.M G.hk (initialScore G s t b a)
def refCost (G : Game K) (N s t : ℕ) (b : Coins) :=
  run G b N (fun a => stage (G.x t) (reference G s t b a))

lemma ref_agree {a a' : Acts K} {b b' : Coins} (h1 : ∀ i < s, b i = b' i)
    (h2 : ∀ i < s, a i = a' i) :
    reference G s t b a = reference G s t b' a' := by
  unfold reference initialScore
  congr 1
  funext j
  apply sum_congr rfl
  intro i hi
  have h3 := (mem_filter.mp hi).2
  have h4 := wt_local G.P i b b' (fun _ h => h1 _ (by omega))
  have h5 : policy G b i a = policy G b' i a' := by
    apply causality G i _ _ _ _ (fun _ h => h1 _ (by omega))
    intro l hl
    have := (mem_filter.mp hl).2
    exact h2 l (by omega)
  unfold Y ratio
  rw [h4,h5,h2 i h3]

lemma ref_past (b : Coins) : localTo s (reference G s t b) := by
  intro a a' h
  exact ref_agree G (fun _ _ => rfl) h

lemma same_reference {b b' : Coins} (hn : s ≤ N) (h1 : ∀ i < s, b i = b' i) :
    refCost G N s t b = refCost G N s t b' := by
  let f (u : Coins) (a : Acts K) := stage (G.x t) (reference G s t u a)
  have hf (u : Coins) : localTo s (f u) := by
    intro a a' h
    unfold f
    rw [ref_past G u a a' h]
  have he : f b = f b' := by
    funext a
    unfold f
    rw [ref_agree G (a:=a) (a':=a) (t:=t) h1 (fun _ _ => rfl)]
  have hk : ∀ i < s, policy G b i = policy G b' i := by
    intro i hi
    funext a
    exact causality G _ _ _ _ _ (fun _ h => h1 _ (by omega)) (fun _ _ => rfl)
  change paths (policy G b) G.hk N (f b) = paths (policy G b') G.hk N (f b')
  rw [history _ _ hn (hf b),history _ _ hn (hf b'),equivalent _ G.hk hk,he]

lemma joined {s t : ℕ} (hs : t ≤ s+G.P.d s) (b : Coins) (a : Acts K) :
    sumY G b (past G t) a = initialScore G s t b a + sumY G b (rest G s t) a := by
  have he : past G t = beginSet G s t ∪ rest G s t := by
    ext i
    simp only [beginSet,rest,past,mem_filter,mem_union]
    by_cases hi : i = s
    · subst i
      simp [not_lt.mpr hs]
    rcases lt_or_gt_of_ne hi with h|h <;> simp [h,not_lt.mpr h.le]
  have hd : Disjoint (beginSet G s t) (rest G s t) :=
    disjoint_left.mpr (fun _ hi hj => (not_lt.mpr (mem_filter.mp hi).2.le) (mem_filter.mp hj).2)
  funext i
  rw [he]
  simp only [Pi.add_apply,initialScore,sumY,sum_union hd]

lemma test_rest (p : Weights K) (a : Acts K) (b : Coins) (S : Finset ℕ) :
    stage (sumY G b S a) p = ∑ i ∈ S, stage (Y G b i a) p := by
  unfold stage sumY
  simp_rw [mul_sum]
  rw [sum_comm]

lemma compare {b c : Coins} (hs : t ≤ s+G.P.d s) (ht : t < N)
    (hc : ∀ i ∈ past G t, b i = c i) :
    G.M.B*|refCost G N s t b - mean G N t b| ≤ suffixPrice G.P s t c := by
  let p := reference G s t b
  let f (a : Acts K) := stage (G.x t) (p a)
  let g (a : Acts K) := stage (G.x t) (policy G b t a)
  let u (a : Acts K) := ∑ i ∈ rest G s t, stage (Y G b i a) (p a)
  have h0 (a : Acts K) : G.M.B*|f a-g a| ≤ u a := by
    unfold f g p
    rw [operation,joined G hs]
    have hr (i : Fin K) : 0 ≤ sumY G b (rest G s t) a i :=
      sum_nonneg (fun j _ => nonnegative G b j a i)
    have he := common G.M (fit_spec G.M G.hk (initialScore G s t b a))
      (fit_spec G.M G.hk (initialScore G s t b a+sumY G b (rest G s t) a)) hr (G.hx t)
    rw [test_rest] at he
    exact he
  have hu : run G b N u ≤ suffixPrice G.P s t c := by
    unfold run u
    rw [path_sum]
    let w (i : ℕ) := if c i then 1/prob G.P i else 0
    have hs' : rest G s t ⊆ Ioo s t := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      have := (mem_filter.mp h1).2
      exact mem_Ioo.mpr ⟨h2,by omega⟩
    refine le_trans (b:=∑ i ∈ rest G s t, w i) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg hs' ?_)
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_Ioo.mp (hs' hi)
      apply (test_bound G b (h2.trans ht) p (fun a a' h => ref_past G _ _ _
        (fun _ hi' => h _ (hi'.trans h1)))).trans
      have hp := (congestion G.P i).2.2
      unfold w wt
      split
      · next ha => rw [← hc i (mem_filter.mp hi).1,wt_select G.P ha]; simp
      · split <;> positivity
    · intro i _ _
      have := (congestion G.P i).2.2
      unfold w
      split <;> positivity
  let op := run G b N
  have hb := G.M.b
  change G.M.B * |op f - op g| ≤ _
  have h1 : G.M.B*(op f-op g) ≤ op u := by
    rw [← map_sub,← smul_eq_mul,← map_smul]
    apply path_mono
    intro a
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le).trans (h0 a)
  have h2 : G.M.B*(op g-op f) ≤ op u := by
    rw [← map_sub,← smul_eq_mul,← map_smul]
    apply path_mono
    intro a
    change G.M.B*(g a-f a) ≤ _
    rw [show g a-f a = -(f a-g a) by ring]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hb.le).trans (h0 a)
  change op u ≤ _ at hu
  rcases le_total (op f) (op g) with h|h
  · rw [abs_of_nonpos (by linarith : op f-op g ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ op f-op g)]
    linarith

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable {K : ℕ} (G : Game K) {t N : ℕ}

lemma forced_past (b : Coins) {s : ℕ} (hs : s ∈ past G t) :
    selected G.P t b s = b s := by
  have h0 := (mem_filter.mp hs).2
  have hn : s ∉ pin G.P t := by
    intro h
    rcases mem_insert.mp h with rfl | h'
    · omega
    · exact (not_lt.mpr (before G.P h').2.1) h0
  exact if_neg hn

-- A comparison to the same pre-conflict score in both runs. All later
-- plays may differ. No suffix-order assertion is needed for many slots.
theorem couple (ht : t < N) (b : Coins) :
    G.M.B * (mean G N t b-mean G N t (selected G.P t b)) ≤ 2*allPrice G.P t b := by
  let c := selected G.P t b
  let S := (room G.P t).filter (fun s => b s = true)
  have hprev {i : ℕ} (hi : i < t) (hn : i ∉ S) : b i = c i := by
    unfold c selected write
    split
    · next h =>
      have h1 : i ∈ room G.P t := (mem_insert.mp h).resolve_left hi.ne
      have h2 : ¬ b i = true := fun hx => hn (mem_filter.mpr ⟨h1,hx⟩)
      simp [choose,hi.ne,h2]
    · rfl
  have hh (s : ℕ) (_hs : s ∈ room G.P t) :
      0 ≤ (if b s then suffixPrice G.P s t b else 0) := by
    split
    · exact suffix_pos _ _ _ _
    · exact le_rfl
  by_cases hn : S.Nonempty
  · obtain ⟨s,hs,hl⟩ := exists_min_image S id hn
    have hx := (mem_filter.mp hs).1
    obtain ⟨hi,h0,_⟩ := before G.P hx
    have h1 : ∀ i < s, b i = c i :=
      fun i h => hprev (h.trans hi) (fun hm => (not_le.mpr h) (hl i hm))
    have he := same_reference G (t:=t) (hi.trans ht).le h1
    have ha := compare G (b:=b) (c:=b) h0 ht (fun _ _ => rfl)
    have hb := compare G (b:=c) (c:=b) h0 ht (fun _ h => forced_past G b h)
    have hu := single_le_sum hh hx
    rw [if_pos (mem_filter.mp hs).2] at hu
    change suffixPrice G.P s t b ≤ allPrice G.P t b at hu
    rw [he] at ha
    have h2 := mul_le_mul_of_nonneg_left (neg_le_abs
      (refCost G N s t c-mean G N t b)) G.M.b.le
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self
      (refCost G N s t c-mean G N t c)) G.M.b.le
    change G.M.B*(mean G N t b-mean G N t c) ≤ _
    linarith
  have hu (i : ℕ) (hi : i < t) : b i = c i := hprev hi (fun h => hn ⟨i,h⟩)
  have h1 (i : ℕ) (hi : i ≤ t) : policy G b i = policy G c i := by
    funext a
    exact causality G _ _ _ _ _ (fun j hj => hu j (hj.trans_le hi)) (fun _ _ => rfl)
  have he (w : Coins) : localTo t (fun a => stage (G.x t) (policy G w t a)) := by
    intro a a' h
    dsimp only
    rw [regular G w t _ _ h]
  have h2 : mean G N t b = mean G N t c := by
    unfold mean run
    rw [history _ _ ht.le (he b),history _ _ ht.le (he c),
      equivalent _ _ (k':=policy G c) (fun i hi => h1 i hi.le),h1 t le_rfl]
  change G.M.B * (mean G N t b-mean G N t c) ≤ _
  rw [h2,sub_self,mul_zero]
  exact mul_nonneg (by norm_num) (sum_nonneg hh)

variable {E : Expect}

theorem actual_round (h : Independent E (offer G.P) N) (ht : t < N) :
    E (mean G N t) - selectedLoss G E N t ≤ 4/G.M.B * price G.P t := by
  let f := fun b => mean G N t b-mean G N t (selected G.P t b)
  have hh := h.mono _ _ (couple G ht)
  rw [mean_scale,mean_scale] at hh
  have he : E f = E (mean G N t) - selectedLoss G E N t :=
    map_sub E (mean G N t) (fun b => mean G N t (selected G.P t b))
  change G.M.B * E f ≤ 2*E (allPrice G.P t) at hh
  rw [he] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ G.M.b]
  linarith [mean_price G.P h ht]

def regretCost (E : Expect) (N : ℕ) (i : Fin K) :=
  ∑ t ∈ G.F, (E (mean G N t) - G.x t i)

theorem epoch_cost (h : Independent E (offer G.P) N) (i : Fin K)
    (hN : G.F ⊆ range N) (U : Finset ℕ) (hf : G.F ⊆ U) (hc : Closed G.P U) :
    regretCost G E N i ≤ overhead G +
      96*√K/G.M.A*(U.card + delay G.P U/G.P.C) + (17/4)/G.M.B * delay G.P U := by
  have hh := sum_le_sum (s:=G.F) (fun t ht => actual_round G h (mem_range.mp (hN ht)))
  rw [← mul_sum,sum_sub_distrib] at hh
  have ht := account G h i hN U hf hc
  rw [sum_sub_distrib] at ht
  have hb := G.M.b
  have hp := mul_le_mul_of_nonneg_left (price_sum G.P U hc G.F hf)
    (show 0 ≤ 4/G.M.B by positivity)
  unfold regretCost
  rw [sum_sub_distrib]
  simp only [div_eq_mul_inv] at hp hh ht ⊢
  linarith

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

variable {K : ℕ} (P : Plan)
def value (K : ℕ) (P : Plan) (U : Finset ℕ) :=
  K*((U.card:ℝ)+delay P U/P.C)+delay P U*log K
def band (K : ℕ) (P : Plan) (n : ℕ) := Nat.find (cap_exists (value K P (upto P n)))
def block (K : ℕ) (P : Plan) (N e : ℕ) :=
  (upto P N).filter (fun t => band K P (t+1) = e)
lemma within (K : ℕ) (n : ℕ) :
    value K P (upto P n) ≤ 2^band K P n := Nat.find_spec (cap_exists _)

def scale (hk : 1 < K) (e : ℕ) : Mix where
  A := 6*√((2:ℝ)^e)/√K
  B := √((2:ℝ)^e)/log K
  a := by have hk' := Nat.zero_lt_of_lt hk; positivity
  b := div_pos (by positivity) (log_pos (by exact_mod_cast hk))

lemma logK (hk : 1 < K) : 0 < log K := log_pos (by exact_mod_cast hk)
lemma delay_pos (U : Finset ℕ) : 0 ≤ delay P U := sum_nonneg (fun _ _ => Nat.cast_nonneg _)

variable (hk : 1 < K)
include hk in
lemma valid {S U : Finset ℕ} (h : S ⊆ U) : value K P S ≤ value K P U := by
  have hd : delay P S ≤ delay P U :=
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.cast_nonneg _)
  unfold value
  apply add_le_add _ (mul_le_mul_of_nonneg_right hd (logK hk).le)
  exact mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast card_le_card h)
    (div_le_div_of_nonneg_right hd (by positivity))) (by positivity)

include hk in
lemma increasing {n m : ℕ} (h : n ≤ m) : band K P n ≤ band K P m := by
  have hu : upto P n ⊆ upto P m := filter_subset_filter _ (range_mono h)
  exact Nat.find_min' _ ((valid P hk hu).trans (within P K m))

include hk in
lemma end_budget (n : ℕ) (h : (upto P n).Nonempty) :
    (2:ℝ)^band K P n ≤ 2*value K P (upto P n) := by
  cases hh : band K P n with
  | zero =>
    have hc : 1 ≤ ((upto P n).card:ℝ) := by exact_mod_cast card_pos.mpr h
    have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk.le
    have hd := delay_pos P (upto P n)
    have he := one_le_mul_of_one_le_of_one_le hk'
      (le_add_of_le_of_nonneg hc (show 0 ≤ delay P (upto P n)/(P.C:ℝ) by positivity))
    unfold value
    rw [pow_zero]
    linarith [mul_nonneg hd (logK hk).le]
  | succ m =>
    have hlt : m < Nat.find (cap_exists (value K P (upto P n))) := by
      change m < band K P n
      omega
    have hgt := not_le.mp (Nat.find_min (cap_exists (value K P (upto P n))) hlt)
    rw [pow_succ]
    linarith

lemma series (m : ℕ) :
    (∑ i ∈ range (m+1), √((2:ℝ)^i)) ≤ (2+√(2:ℝ))*√((2:ℝ)^m) := by
  induction m with
  | zero =>
    simp
    linarith [sqrt_nonneg (2:ℝ)]
  | succ m ih =>
    rw [sum_range_succ,pow_succ,sqrt_mul (by positivity)]
    linarith [congrArg (fun z => z * √((2:ℝ)^m)) (sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))]

lemma rate_bound (hk : 1 < K) (U : Finset ℕ) (e : ℕ) (he : value K P U ≤ (2:ℝ)^e) :
    2*(scale hk e).A*√K + (scale hk e).B*log K +
      96*√K/(scale hk e).A*(U.card + delay P U/P.C) +
      (17/4)/(scale hk e).B*delay P U ≤ 29 * √((2:ℝ)^e) := by
  have hp := logK hk
  have hn := Nat.zero_lt_of_lt hk
  have hv : 0 < √((2:ℝ)^e) := by positivity
  have ha : 2*(scale hk e).A*√K + (scale hk e).B*log K = 13*√((2:ℝ)^e) := by
    simp only [scale]
    field_simp
    ring
  have hb : 96*√K/(scale hk e).A = 16*K/√((2:ℝ)^e) := by
    simp only [scale]
    field_simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) K)]
  have hc : (17/4)/(scale hk e).B = 17/4*log K/√((2:ℝ)^e) := by
    simp only [scale]
    field_simp
  rw [ha,hb,hc]
  unfold value at he
  rw [← mul_le_mul_iff_right₀ hv]
  have hd := mul_nonneg (delay_pos P U) hp.le
  field_simp
  nlinarith [sq_sqrt (show 0 ≤ (2:ℝ)^e by positivity)]

variable (x : ℕ → Fin K → ℝ) (hx : ∀ t, unitLoss (x t))
def atLevel (hk : 1 < K) (P : Plan) (x : ℕ → Fin K → ℝ) (hx : ∀ t, unitLoss (x t))
    (N e : ℕ) : Game K :=
  ⟨Nat.zero_lt_of_lt hk,P,scale hk e,x,hx,block K P N e⟩

def incurred (hk : 1 < K) (P : Plan) (x : ℕ → Fin K → ℝ) (hx : ∀ t, unitLoss (x t))
    (N t : ℕ) := mean (atLevel hk P x hx N (band K P (t+1))) N t

variable {N : ℕ} {E : Expect}
theorem one_band (h : Independent E (offer P) N) (i : Fin K) (e : ℕ) :
    regretCost (atLevel hk P x hx N e) E N i ≤ 29*√((2:ℝ)^e) := by
  by_cases hs : (block K P N e).Nonempty
  · let t := (block K P N e).max' hs
    have ht : t ∈ block K P N e := max'_mem _ _
    have hu := within P K (t+1)
    rw [(mem_filter.mp ht).2] at hu
    have hf : block K P N e ⊆ upto P (t+1) := by
      intro s h'
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ h')),
        (mem_filter.mp (mem_filter.mp h').1).2⟩
    have hn : block K P N e ⊆ range N := (filter_subset _ _).trans (filter_subset _ _)
    exact (epoch_cost (atLevel hk P x hx N e) h i hn _ hf (upto_closed P (t+1))).trans
      (rate_bound P hk _ e hu)
  · unfold regretCost
    simp only [atLevel,not_nonempty_iff_eq_empty.mp hs,sum_empty]
    positivity

theorem divide (E : Expect) (N : ℕ) (i : Fin K) :
    (∑ t ∈ upto P N, (E (incurred hk P x hx N t) - x t i)) =
    ∑ e ∈ range (band K P N + 1), regretCost (atLevel hk P x hx N e) E N i := by
  unfold regretCost
  simp only [atLevel,block,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hi : band K P (t+1) ∈ range (band K P N+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (increasing P hk (mem_range.mp (mem_filter.mp ht).1)))
  rw [sum_ite_eq,if_pos hi]
  rfl

theorem retained (i : Fin K) (N : ℕ) :
    ∑ t ∈ upto P N, (schedule (offer P) N (incurred hk P x hx N t)-x t i)
      ≤ 141*√(value K P (upto P N)) := by
  by_cases hn : (upto P N).Nonempty
  · have h := product (offer P) (unit P) N
    rw [divide]
    apply le_trans (sum_le_sum (s:=range (band K P N+1)) (fun e _ => one_band P hk x hx h i e))
    rw [← mul_sum]
    have hu := (series (band K P N)).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (end_budget P hk N hn)) (by positivity))
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hu
    apply le_trans (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 29))
    have h2 : 29*(2+√(2:ℝ))*√(2:ℝ) ≤ 141 := by
      have h3 : √(2:ℝ) ≤ 10/7 := by
        rw [sqrt_le_iff]
        norm_num
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [mul_le_mul_of_nonneg_right h2 (sqrt_nonneg (value K P (upto P N)))]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

def always (C : ℕ) (hc : 0 < C) (d : ℕ → ℕ) : Plan := ⟨C,hc,d,fun _ => true⟩

theorem all_capacities (C : ℕ) (hc : 0 < C) (d : ℕ → ℕ) (i : Fin K) (N : ℕ) :
    (∑ t ∈ range N, schedule (offer (always C hc d)) N
      (incurred hk (always C hc d) x hx N t)) - (∑ t ∈ range N, x t i) ≤
    141*√(K*((N:ℝ)+(∑ t ∈ range N, (d t:ℝ))/C) + (∑ t ∈ range N, (d t:ℝ))*log K) := by
  have h := retained (always C hc d) hk x hx i N
  simpa [upto,always,sum_sub_distrib,value,delay] using h

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

-- A single chronological action law realizes all the epoch marginals.
variable {K : ℕ}
def readsOnly {X : Type} (S : Finset ℕ) (f : Acts K → X) :=
  ∀ a a', (∀ i ∈ S, a i = a' i) → f a = f a'

lemma marginal (k k' : Kernel K) (hk : 0 < K) (N : ℕ) (S : Finset ℕ)
    (he : ∀ t ∈ S, k t = k' t) (hr : ∀ t ∈ S, readsOnly S (k' t))
    {f : Acts K → ℝ} (hf : readsOnly S f) :
    paths k hk N f = paths k' hk N f := by
  induction N generalizing f with
  | zero => rw [paths,paths]
  | succ n ih =>
    rw [next_draw,next_draw]
    by_cases ht : n ∈ S
    · have hg : draw k n f = draw k' n f := by unfold draw; rw [he n ht]
      rw [hg]
      apply ih
      intro a b ha
      unfold draw
      rw [hr n ht _ _ ha]
      apply sum_congr rfl
      intro j _
      congr 1
      apply hf
      intro i hi
      by_cases h : i = n
      · rw [h,Function.update_self,Function.update_self]
      rw [Function.update_of_ne h, Function.update_of_ne h, ha i hi]
    have h1 (r : Kernel K) : draw r n f = f := by
      funext a
      have hh (j : Fin K) : f (Function.update a n j) = f a := by
        apply hf
        intro l hl
        exact Function.update_of_ne (show l ≠ n from fun h => ht (h ▸ hl)) _ _
      simp only [draw,hh,← sum_mul,(r n a).total,one_mul]
    rw [h1,h1]
    exact ih hf

lemma drawn (k : Kernel K) (hk : 0 < K) (h : causal k)
    {t N : ℕ} (ht : t < N) (x : Fin K → ℝ) :
    paths k hk N (fun a => x (a t)) = paths k hk N (fun a => stage x (k t a)) := by
  have h1 : localTo (t+1) (fun a : Acts K => x (a t)) :=
    fun _ _ he => congrArg x (he t (Nat.lt_succ_self t))
  have h2 : localTo t (fun a => stage x (k t a)) :=
    fun _ _ he => congrArg (stage x) (h _ _ _ he)
  have h3 : draw k t (fun a => x (a t)) = (fun a => stage x (k t a)) := by
    funext a
    simp [draw,stage]
  rw [history _ _ ht h1,next_draw,h3,history _ _ ht.le h2]

variable (hk : 1 < K) (P : Plan) (x : ℕ → Fin K → ℝ) (hx : ∀ i, unitLoss (x i))

def agent (b : Coins) : Kernel K := fun t =>
  policy (atLevel hk P x hx (t+1) (band K P (t+1))) b t

lemma kernel_causal (b : Coins) : causal (agent hk P x hx b) :=
  fun t => regular _ b t

lemma same_block (b : Coins) {N m e t : ℕ} (hn : t ≤ N) (hm : t ≤ m) :
    policy (atLevel hk P x hx N e) b t = policy (atLevel hk P x hx m e) b t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    let G := atLevel hk P x hx N e
    let G' := atLevel hk P x hx m e
    have he : past G t = past G' t := by
      ext j
      simp only [past,atLevel,G,G',block,upto,mem_filter,mem_range]
      by_cases h : j + P.d j < t
      · simp [h,show j<N by omega,show j<m by omega]
      · simp [h]
    have hs (a : Acts K) :
        sumY G b (past G t) a = sumY G' b (past G' t) a := by
      funext i
      unfold sumY
      rw [← he]
      apply sum_congr rfl
      intro j hj
      have h0 := (mem_filter.mp hj).2
      have hl := ih j (by omega) (by omega) (by omega)
      unfold Y ratio
      change wt P j b * x j i * (if a j = i then 1/(policy
        (atLevel hk P x hx N e) b j a).p i else 0) = _
      rw [hl]
      rfl
    funext a
    change policy G b t a = policy G' b t a
    rw [operation,operation,hs]
    rfl

def playedLoss (N t : ℕ) (b : Coins) :=
  paths (agent hk P x hx b) (Nat.zero_lt_of_lt hk) N (fun a => x t (a t))

lemma chronological (N : ℕ) {t : ℕ} (ht : t ∈ upto P N) :
    playedLoss hk P x hx N t = incurred hk P x hx N t := by
  funext b
  let e := band K P (t+1)
  let G := atLevel hk P x hx N e
  have hm := mem_range.mp (mem_filter.mp ht).1
  have h1 (i : ℕ) (hi : i ∈ G.F) : agent hk P x hx b i = policy G b i := by
    have he := (mem_filter.mp hi).2
    have hn := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    unfold agent
    rw [he]
    exact same_block hk P x hx b (Nat.le_succ _) hn.le
  have h2 (_i : ℕ) (_hi : _i ∈ G.F) : readsOnly G.F (policy G b _i) := by
    intro a a' ha
    exact causality _ _ _ _ _ _ (fun _ _ => rfl) (fun j hj => ha _ (mem_filter.mp hj).1)
  have h3 : readsOnly G.F (fun a : Acts K => x t (a t)) :=
    fun _ _ ha => congrArg (x t) (ha _ (mem_filter.mpr ⟨ht,rfl⟩))
  unfold playedLoss
  rw [marginal _ _ _ _ _ h1 h2 h3,drawn _ _ (regular G b) hm]
  rfl

def performance (N : ℕ) (i : Fin K) :=
  ∑ t ∈ range N, (schedule (offer P) N (playedLoss hk P x hx N t) - x t i)

theorem arbitrary_capacity (C : ℕ) (hc : 0 < C) (d : ℕ → ℕ) (i : Fin K) (N : ℕ) :
    performance hk (always C hc d) x hx N i ≤
    141*√(K*((N:ℝ)+(∑ t ∈ range N, (d t:ℝ))/C) + (∑ t ∈ range N, (d t:ℝ))*log K) := by
  have he (t : ℕ) (ht : t ∈ range N) :
      playedLoss hk (always C hc d) x hx N t = incurred hk (always C hc d) x hx N t :=
    chronological hk _ x hx N (mem_filter.mpr ⟨ht,rfl⟩)
  have h1 := all_capacities hk x hx C hc d i N
  unfold performance
  rw [sum_sub_distrib]
  convert h1 using 2
  apply sum_congr rfl
  intro t ht
  rw [he t ht]

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

-- Verify the information pattern without relying on informal pseudocode.
structure Same (P Q : Plan) (t : ℕ) : Prop where
  cap : P.C = Q.C
  delay : ∀ j ≤ t, P.d j = Q.d j
  keep : ∀ j ≤ t, P.keep j = Q.keep j

variable {P Q : Plan} {m t : ℕ}
namespace Same
variable (h : Same P Q t)
include h

lemma shorter (hm : m ≤ t) : Same P Q m :=
  ⟨h.cap,fun i hi => h.delay i (hi.trans hm),fun i hi => h.keep i (hi.trans hm)⟩

lemma spans : span P t = span Q t := by rw [span,span,h.cap,h.delay _ le_rfl]
lemma rooms : room P t = room Q t := by
  ext j
  by_cases hj : j < t
  · simp [room,pending,h.cap,h.delay j hj.le,h.keep j hj.le]
  · simp [room,pending,hj]
lemma priors : prior P t = prior Q t := by
  unfold prior
  rw [← h.rooms,← h.spans]
  apply filter_congr
  intro j hj
  rw [(h.shorter (before P hj).1.le).spans]

theorem probabilities : offer P t = offer Q t := by
  have he : load P t = load Q t := by
    unfold load
    rw [← h.priors]
    apply sum_congr rfl
    intro i hi
    unfold mass len
    rw [(h.shorter (before P (mem_filter.mp hi).1).1.le).spans]
  unfold offer len
  rw [he,h.spans]

theorem propensity : prob P t = prob Q t := by
  unfold prob
  rw [h.probabilities,← h.rooms]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [(h.shorter (before P hj).1.le).probabilities]

theorem admitted {b b' : Coins} (hb : ∀ i ≤ t, b i = b' i) :
    take P t b ↔ take Q t b' := by
  unfold take pin matchOn
  rw [← h.rooms]
  have hh (i : ℕ) (hi : i ∈ insert t (room P t)) : b i = b' i := by
    rcases mem_insert.mp hi with rfl | h1
    · exact hb _ le_rfl
    · exact hb i (before P h1).1.le
  exact ⟨fun h1 i hi => (hh i hi).symm.trans (h1 i hi),
    fun h1 i hi => (hh i hi).trans (h1 i hi)⟩

lemma weights {b b' : Coins} (hb : ∀ i ≤ t, b i = b' i) :
    wt P t b = wt Q t b' := by
  simp [wt,h.admitted hb,h.propensity]

lemma up : upto P (t+1) = upto Q (t+1) := by
  apply filter_congr
  intro i hi
  rw [h.keep i (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma bands (K : ℕ) : band K P (t+1) = band K Q (t+1) := by
  have he : Lanes.delay P (upto P (t+1)) = Lanes.delay Q (upto Q (t+1)) := by
    rw [← h.up]
    apply sum_congr rfl
    intro i hi
    rw [h.delay i (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))]
  have hv : value K P (upto P (t+1)) = value K Q (upto Q (t+1)) := by
    rw [value,value,he,h.up,h.cap]
  unfold band
  simp only [hv]

lemma blocks (K e : ℕ) : block K P (t+1) e = block K Q (t+1) e := by
  unfold block
  rw [← h.up]
  apply filter_congr
  intro i hi
  rw [(h.shorter (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))).bands]
end Same

variable {K : ℕ} (hk : 1 < K)
    (x x' : ℕ → Fin K → ℝ) (hx : ∀ i, unitLoss (x i)) (hx' : ∀ i, unitLoss (x' i))

theorem online_action (h : Same P Q t) {b b' : Coins} (hb : ∀ i < t, b i = b' i)
    (a a' : Acts K)
    (hy : ∀ s < t, P.keep s → take P s b → s+P.d s < t →
      a s = a' s ∧ x s (a s) = x' s (a' s)) :
    agent hk P x hx b t a = agent hk Q x' hx' b' t a' := by
  let e := band K P (t+1)
  let G := atLevel hk P x hx (t+1) e
  let G' := atLevel hk Q x' hx' (t+1) e
  have hf : G.F = G'.F := h.blocks K e
  have h1 (n : ℕ) (_hn : n ≤ t) : past G n = past G' n := by
    unfold past
    rw [← hf]
    apply filter_congr
    intro s hs
    change s + P.d s < n ↔ s + Q.d s < n
    rw [h.delay s (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1))]
  have he (n : ℕ) (hn : n ≤ t) : policy G b n a = policy G' b' n a' := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs : sumY G b (past G n) a = sumY G' b' (past G' n) a' := by
        funext j
        unfold sumY
        rw [← h1 n hn]
        apply sum_congr rfl
        intro s hi
        obtain ⟨hi',hu⟩ := mem_filter.mp hi
        change s+P.d s < n at hu
        have ht : s < t := by omega
        have hw := (h.shorter ht.le).weights (b:=b) (b':=b')
          (fun _ hj => hb _ (hj.trans_lt ht))
        have ha : P.keep s := (mem_filter.mp (mem_filter.mp hi').1).2
        unfold Y ratio
        change wt P s b * x s j * _ = wt Q s b' * x' s j * _
        rw [← hw]
        by_cases had : take P s b
        · obtain ⟨ha',hv⟩ := hy s ht ha had (hu.trans_le hn)
          rw [ih s (by omega) (by omega),ha']
          by_cases hj : a' s = j
          · rw [← hj,← hv,ha']
          · simp [hj]
        · simp [wt,had]
      rw [operation,operation,hs]
      rfl
  unfold agent
  rw [← h.bands K]
  exact he t le_rfl

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

-- Optional horizon-free removal of expensive observations.
variable (z : ℕ → ℝ)
def limit : ℕ → ℝ
  | 0 => 0
  | t+1 => √(limit t ^ 2 + min (z t) (1+2*limit t))

def allow (t : ℕ) := decide (z t ≤ 1+2*limit z t)

lemma limit_nn (t : ℕ) : 0 ≤ limit z t := by
  cases t
  · rw [limit]
  · rw [limit]; positivity

lemma limit_up (t : ℕ) : limit z (t+1) ≤ limit z t+1 := by
  have hp := limit_nn z t
  rw [limit,sqrt_le_iff]
  exact ⟨by positivity,by linarith [min_le_right (z t) (1+2*limit z t)]⟩

lemma limit_keep (t : ℕ) (h : allow z t) : limit z (t+1) = √(limit z t^2+z t) := by
  rw [limit,min_eq_left (of_decide_eq_true h)]

lemma limit_skip (t : ℕ) (h : ¬allow z t) : limit z (t+1) = limit z t + 1 := by
  have hx : ¬ z t ≤ 1+2*limit z t := fun hu => h (decide_eq_true hu)
  rw [limit,min_eq_right (le_of_not_ge hx),
    show limit z t^2 + (1+2*limit z t) = (limit z t+1)^2 by ring,
    sqrt_sq (by linarith [limit_nn z t])]

def skips (t : ℕ) := ∑ s ∈ range t, if allow z s then (0:ℝ) else 1
def kept (t : ℕ) := ∑ s ∈ range t, if allow z s then z s else 0

theorem work_limit (hz : ∀ t, 0 ≤ z t) (n : ℕ) :
    skips z n ≤ limit z n ∧ kept z n ≤ limit z n^2 := by
  induction n with
  | zero => simp [limit,skips,kept]
  | succ n ih =>
    have h0 := hz n
    have hp := limit_nn z n
    have h1 : skips z (n+1) = skips z n + if allow z n then 0 else 1 := sum_range_succ _ _
    have h2 : kept z (n+1) = kept z n + if allow z n then z n else 0 := sum_range_succ _ _
    by_cases h : allow z n
    · rw [h1,h2,if_pos h,if_pos h,add_zero,limit_keep z n h,sq_sqrt (by positivity)]
      exact ⟨ih.1.trans ((le_sqrt hp (by positivity)).mpr (by linarith)),by linarith [ih.2]⟩
    · rw [h1,h2,if_neg h,if_neg h,limit_skip z n h]
      exact ⟨by linarith [ih.1],by linarith [ih.2]⟩

def omissions (S : Finset ℕ) (n : ℕ) :=
  ∑ i ∈ range n, if i ∈ S then (1:ℝ) else 0
def other (S : Finset ℕ) (n : ℕ) :=
  ∑ i ∈ range n, if i ∈ S then 0 else z i

theorem oracle (hz : ∀ t, 0 ≤ z t) (S : Finset ℕ) (n : ℕ) :
    limit z n ≤ omissions S n + √(other z S n) := by
  induction n with
  | zero => simp [limit,omissions,other]
  | succ n ih =>
    have h1 : omissions S (n+1) = omissions S n + if n ∈ S then 1 else 0 := sum_range_succ _ _
    have h2 : other z S (n+1) = other z S n + if n ∈ S then 0 else z n := sum_range_succ _ _
    rw [h1,h2]
    by_cases hn : n ∈ S
    · rw [if_pos hn,if_pos hn,add_zero]
      linarith [limit_up z n]
    have hu : 0 ≤ omissions S n := sum_nonneg (fun _ _ => by split <;> norm_num)
    have hv : 0 ≤ other z S n :=
      sum_nonneg (fun i _ => by split; exact le_rfl; exact hz i)
    have hw := hz n
    rw [if_neg hn,if_neg hn,add_zero,limit,sqrt_le_iff]
    have hh := pow_le_pow_left₀ (limit_nn z n) ih 2
    have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show other z S n ≤
      other z S n + z n by linarith)) hu
    refine ⟨by positivity,?_⟩
    linarith [min_le_left (z n) (1+2*limit z n),
      sq_sqrt hv,sq_sqrt (add_nonneg hv hw),
      show (omissions S n + √(other z S n))^2 = omissions S n^2 +
        2*omissions S n*√(other z S n) + √(other z S n)^2 by ring,
      show (omissions S n + √(other z S n+z n))^2 = omissions S n^2 +
        2*omissions S n*√(other z S n+z n) + √(other z S n+z n)^2 by ring]

def item (K C : ℕ) (d : ℕ → ℕ) (t : ℕ) : ℝ :=
  K+((K:ℝ)/C+log K)*(d t:ℝ)
def trimmed (K C : ℕ) (hc : 0 < C) (d : ℕ → ℕ) : Plan :=
  ⟨C,hc,d,allow (item K C d)⟩

lemma kept_identity (K C : ℕ) (hc : 0 < C) (d : ℕ → ℕ) (n : ℕ) :
    value K (trimmed K C hc d) (upto (trimmed K C hc d) n) =
    kept (item K C d) n := by
  let P := trimmed K C hc d
  have ht : kept (item K C d) n = (∑ t ∈ upto P n, item K C d t) := by
    unfold upto
    rw [sum_filter]
    rfl
  rw [ht]
  unfold item
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  unfold value delay
  change _ = ((upto P n).card:ℝ)*K+(_+_)*(∑ t ∈ upto P n, (P.d t:ℝ))
  unfold P trimmed
  simp only [div_eq_mul_inv]
  ring

variable {K : ℕ} (hk : 1 < K) (x : ℕ → Fin K → ℝ) (hx : ∀ t, unitLoss (x t))

lemma per_round (P : Plan) {n t : ℕ} (i : Fin K) :
    schedule (offer P) n (playedLoss hk P x hx n t) - x t i ≤ 1 := by
  have h := product (offer P) (unit P) n
  have he (b : Coins) : playedLoss hk P x hx n t b ≤ 1 := by
    apply le_trans (b:=paths (agent hk P x hx b) (Nat.zero_lt_of_lt hk) n (fun _ => 1))
    · exact path_mono _ _ _ _ _ (fun a => (hx t (a t)).2)
    exact (constant _ _ _ _).le
  have hl := h.mono _ (fun _ => 1) he
  rw [h.one] at hl
  linarith [(hx t i).1]

theorem outliers (C : ℕ) (hc : 0 < C) (d : ℕ → ℕ) (i : Fin K) (N : ℕ)
    (S : Finset ℕ) :
    performance hk (trimmed K C hc d) x hx N i ≤
    142*(omissions S N + √(other (item K C d) S N)) := by
  let z := item K C d
  let P := trimmed K C hc d
  have hz (t : ℕ) : 0 ≤ z t := by
    have := logK hk
    unfold z item
    positivity
  have h0 := retained P hk x hx i N
  let f (t : ℕ) := schedule (offer P) N (playedLoss hk P x hx N t)-x t i
  have hu : ∑ t ∈ upto P N, f t ≤ 141*√(kept z N) := by
    rw [← kept_identity K C hc d N]
    convert h0 using 1
    apply sum_congr rfl
    intro t ht
    unfold f
    rw [chronological hk P x hx _ ht]
  have h1 : performance hk P x hx N i ≤ (∑ t ∈ upto P N, f t) + skips z N := by
    unfold skips upto
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    change f t ≤ (if allow z t then f t else 0) + (if allow z t then 0 else 1)
    split
    · simp
    · rw [zero_add]; exact per_round hk x hx P i
  obtain ⟨hs,hw⟩ := work_limit z hz N
  have h3 := sqrt_le_iff.mpr ⟨limit_nn z N,hw⟩
  have ht := oracle z hz S N
  change performance hk P x hx N i ≤ 142*(omissions S N + √(other z S N))
  linarith

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real
noncomputable section

lemma allowed_prefix {t : ℕ} {x y : ℕ → ℝ} (h : ∀ j ≤ t, x j = y j) :
    allow x t = allow y t := by
  have he (n : ℕ) (hn : n ≤ t) : limit x n = limit y n := by
    induction n with
    | zero => rw [limit,limit]
    | succ n ih =>
      have hu := ih (by omega)
      simp only [limit,hu,h n (by omega)]
  unfold allow
  rw [he t le_rfl,h t le_rfl]

theorem online_delays (K C : ℕ) (hc : 0 < C) {d d' : ℕ → ℕ} {t : ℕ}
    (h : ∀ j ≤ t, d j = d' j) :
    Same (always C hc d) (always C hc d') t ∧
    Same (trimmed K C hc d) (trimmed K C hc d') t := by
  refine ⟨⟨rfl,h,fun _ _ => rfl⟩, rfl,h,?_⟩
  intro i hi
  apply allowed_prefix
  intro j hj
  unfold item
  rw [h j (hj.trans hi)]

end
end FrontierRL.Slot476.Lanes

namespace FrontierRL.Slot476.Lanes
open Finset Real


example : ∀ (P : Plan) (t : ℕ), ∑ i ∈ room P t, offer P i ≤ 1/2 ∧ offer P t / 2 ≤ prob P t ∧ 0 < prob P t := FrontierRL.Slot476.Lanes.congestion
#print axioms FrontierRL.Slot476.Lanes.congestion
example : ∀ (P : Plan) (U : Finset ℕ), Closed P U → (∑ t ∈ U, 1/prob P t) ≤ 48 * work P U := FrontierRL.Slot476.Lanes.inverse
#print axioms FrontierRL.Slot476.Lanes.inverse
example : ∀ (P : Plan) (U : Finset ℕ), Closed P U → ∀ F : Finset ℕ, F ⊆ U → ∑ t ∈ F, price P t ≤ delay P U /16 := FrontierRL.Slot476.Lanes.price_sum
#print axioms FrontierRL.Slot476.Lanes.price_sum
example : ∀ (P : Plan) (b : Coins) (t : ℕ), ((insert t (pending P.d t)).filter (fun s => P.keep s ∧ take P s b)).card ≤ P.C := FrontierRL.Slot476.Lanes.capacity
#print axioms FrontierRL.Slot476.Lanes.capacity
example : ∀ {K : ℕ} (M : Mix), 0 < K → ∀ L : Fin K → ℝ, ∃ p : Weights K, fitted M p L := FrontierRL.Slot476.Lanes.fit_exists
#print axioms FrontierRL.Slot476.Lanes.fit_exists
example : ∀ {K : ℕ} (M : Mix) {p q : Weights K} {L R : Fin K → ℝ}, fitted M p L → fitted M q (L+R) → (∀ i, 0 ≤ R i) → ∀ i : Fin K, M.A*(p.p i-q.p i) ≤ 2*p.p i*√(p.p i)*R i ∧ M.B*(p.p i-q.p i) ≤ p.p i*R i := FrontierRL.Slot476.Lanes.sensitivity
#print axioms FrontierRL.Slot476.Lanes.sensitivity
example : ∀ {K : ℕ} (k : Kernel K) (hk : 0 < K) {n s : ℕ}, s < n → causal k → (∀ j, s < j → j < n → blind s (k j)) → ∀ (i : Fin K) {f : Acts K → ℝ}, blind s f → paths k hk n (fun a => f a * ratio k s i a) = paths k hk n f := FrontierRL.Slot476.Lanes.cancel
#print axioms FrontierRL.Slot476.Lanes.cancel
example : ∀ {K : ℕ} (G : Game K) (b : Coins) {s t N : ℕ}, s < t → t ≤ s+G.P.d s → t < N → run G b N (fun a => pair (policy G b t a) (Y G b s a) (Y G b t a)) ≤ wt G.P s b * wt G.P t b := FrontierRL.Slot476.Lanes.cross_moment
#print axioms FrontierRL.Slot476.Lanes.cross_moment
example : ∀ {K : ℕ} (G : Game K) {N : ℕ} {E : Expect}, Independent E (offer G.P) N → ∀ i : Fin K, G.F ⊆ range N → ∀ U : Finset ℕ, G.F ⊆ U → Closed G.P U → (∑ t ∈ G.F, (selectedLoss G E N t - G.x t i)) ≤ overhead G + (96*√K/G.M.A)*(U.card+delay G.P U/(G.P.C:ℝ)) + (4/G.M.B)*delay G.P U := FrontierRL.Slot476.Lanes.account
#print axioms FrontierRL.Slot476.Lanes.account
example : ∀ {K : ℕ} (G : Game K) {t N : ℕ}, t < N → ∀ b : Coins, G.M.B * (mean G N t b-mean G N t (selected G.P t b)) ≤ 2*allPrice G.P t b := FrontierRL.Slot476.Lanes.couple
#print axioms FrontierRL.Slot476.Lanes.couple
example : ∀ {K : ℕ} (G : Game K) {N : ℕ} {E : Expect}, Independent E (offer G.P) N → ∀ i : Fin K, G.F ⊆ range N → ∀ U : Finset ℕ, G.F ⊆ U → Closed G.P U → regretCost G E N i ≤ overhead G + 96*√K/G.M.A*(U.card + delay G.P U/G.P.C) + (17/4)/G.M.B * delay G.P U := FrontierRL.Slot476.Lanes.epoch_cost
#print axioms FrontierRL.Slot476.Lanes.epoch_cost
example : ∀ {K : ℕ} (hk : 1 < K) (P : Plan) (x : ℕ → Fin K → ℝ) (hx : ∀ i, unitLoss (x i)) (N : ℕ) {t : ℕ}, t ∈ upto P N → playedLoss hk P x hx N t = incurred hk P x hx N t := FrontierRL.Slot476.Lanes.chronological
#print axioms FrontierRL.Slot476.Lanes.chronological
example : ∀ {P Q : Plan} {t K : ℕ} (hk : 1 < K) (x x' : ℕ → Fin K → ℝ) (hx : ∀ i, unitLoss (x i)) (hx' : ∀ i, unitLoss (x' i)), Same P Q t → ∀ {b b' : Coins}, (∀ i < t, b i = b' i) → ∀ a a' : Acts K, (∀ s < t, P.keep s → take P s b → s+P.d s < t → a s = a' s ∧ x s (a s) = x' s (a' s)) → agent hk P x hx b t a = agent hk Q x' hx' b' t a' := FrontierRL.Slot476.Lanes.online_action
#print axioms FrontierRL.Slot476.Lanes.online_action
example : ∀ K C : ℕ, ∀ hc : 0 < C, ∀ {d d' : ℕ → ℕ} {t : ℕ}, (∀ j ≤ t, d j = d' j) → Same (always C hc d) (always C hc d') t ∧ Same (trimmed K C hc d) (trimmed K C hc d') t := FrontierRL.Slot476.Lanes.online_delays
#print axioms FrontierRL.Slot476.Lanes.online_delays
example : ∀ {P Q : Plan} {t : ℕ}, Same P Q t → offer P t = offer Q t := FrontierRL.Slot476.Lanes.Same.probabilities
#print axioms FrontierRL.Slot476.Lanes.Same.probabilities
example : ∀ {P Q : Plan} {t : ℕ}, Same P Q t → ∀ {b b' : Coins}, (∀ i ≤ t, b i = b' i) → (take P t b ↔ take Q t b') := FrontierRL.Slot476.Lanes.Same.admitted
#print axioms FrontierRL.Slot476.Lanes.Same.admitted
example : ∀ {P Q : Plan} {t : ℕ}, Same P Q t → prob P t = prob Q t := FrontierRL.Slot476.Lanes.Same.propensity
#print axioms FrontierRL.Slot476.Lanes.Same.propensity
example : ∀ {K : ℕ} (hk : 1 < K) (x : ℕ → Fin K → ℝ) (hx : ∀ i, unitLoss (x i)) (C : ℕ) (hc : 0 < C) (d : ℕ → ℕ) (i : Fin K) (N : ℕ), performance hk (always C hc d) x hx N i ≤ 141*√(K*((N:ℝ)+(∑ t ∈ range N, (d t:ℝ))/C) + (∑ t ∈ range N, (d t:ℝ))*log K) := FrontierRL.Slot476.Lanes.arbitrary_capacity
#print axioms FrontierRL.Slot476.Lanes.arbitrary_capacity
example : ∀ {K : ℕ} (hk : 1 < K) (x : ℕ → Fin K → ℝ) (hx : ∀ t, unitLoss (x t)) (C : ℕ) (hc : 0 < C) (d : ℕ → ℕ) (i : Fin K) (N : ℕ) (S : Finset ℕ), performance hk (trimmed K C hc d) x hx N i ≤ 142*(omissions S N + √(other (item K C d) S N)) := FrontierRL.Slot476.Lanes.outliers
#print axioms FrontierRL.Slot476.Lanes.outliers

end FrontierRL.Slot476.Lanes

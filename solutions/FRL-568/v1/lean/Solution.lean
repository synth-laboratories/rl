import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian

set_option autoImplicit false
namespace FrontierRL.Grid568

open Finset Real
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
variable {I : Type*}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def ratio (T B : ℕ) : ℝ := ((T:ℝ) / log T) ^ ((B:ℝ)⁻¹)
def target (T B j : ℕ) : ℕ := ⌈log T * ratio T B ^ j⌉₊

theorem log_floor {T : ℕ} (hT : 2 ≤ T) : 1/2 ≤ log T := by
  have h : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hl := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((2:ℝ)⁻¹))
  rw [Real.log_inv] at hl
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h]

theorem log_valid {T : ℕ} (hT : 2 ≤ T) : 0 < log T := by linarith [log_floor hT]

theorem ratio_gt {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B) : 1 < ratio T B := by
  have h : 0 < (T:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hT
  exact Real.one_lt_rpow ((one_lt_div (log_valid hT)).mpr
    (by linarith [Real.log_le_sub_one_of_pos h])) (by positivity)

theorem initial_scale {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B) :
    1/2 ≤ ratio T B * log T := by
  exact (log_floor hT).trans (le_mul_of_one_le_left (log_valid hT).le (ratio_gt hT hB).le)

theorem exhausts {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B) : target T B B = T := by
  have hp := log_valid hT
  unfold target ratio
  rw [Real.rpow_inv_natCast_pow (by positivity) hB.ne',mul_div_cancel₀ _ hp.ne',Nat.ceil_natCast]

theorem monotone_targets {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B) :
    Monotone (target T B) := by
  intro i j h
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ratio_gt hT hB).le h)
    (log_valid hT).le)

theorem positive_targets {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B) (j : ℕ) :
    0 < target T B j := by
  have hr := ratio_gt hT hB
  exact Nat.ceil_pos.mpr (mul_pos (log_valid hT) (pow_pos (by linarith) _))

theorem first_batch {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B) :
    (target T B 1:ℝ) ≤ ratio T B * log T + 1 := by
  have h := initial_scale hT hB
  unfold target
  rw [pow_one, mul_comm]
  exact (Nat.ceil_lt_add_one (by linarith)).le

theorem next_batch {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B) (j : ℕ) :
    (target T B (j+1):ℝ) ≤ ratio T B * target T B j + 1 := by
  have hp := log_valid hT
  have hr : 0 < ratio T B := by linarith [ratio_gt hT hB]
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ log T * ratio T B ^ (j+1))).le.trans
  unfold target
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (Nat.le_ceil (log T * ratio T B ^ j)) hr.le]

def radius (T n : ℕ) : ℝ := √(2*log T/n)

def target0 (T B j : ℕ) : ℕ := if j = 0 then 0 else target T B j

/-- The untruncated plan. Only the prefix through pull T is executed. -/
def active (T B : ℕ) (sample : I → ℕ → ℝ) : ℕ → I → Prop
  | 0, _ => True
  | j+1, i => active T B sample j i ∧
      ∀ l, active T B sample j l → sample l (target T B (j+1)) -
        sample i (target T B (j+1)) ≤ 2*radius T (target T B (j+1))

open Classical in
def planned (T B : ℕ) (sample : I → ℕ → ℝ) (i : I) : ℕ → ℕ
  | 0 => 0
  | j+1 => planned T B sample i j +
      if active T B sample j i then target T B (j+1) - target0 T B j else 0

theorem target0_le {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B) (j : ℕ) :
    target0 T B j ≤ target T B (j+1) := by
  unfold target0
  split
  · exact Nat.zero_le _
  · exact monotone_targets hT hB (Nat.le_succ _)

theorem active_count {T B j : ℕ} {s : I → ℕ → ℝ} {i : I} (hT : 2 ≤ T)
    (hB : 0 < B) (h : active T B s j i) : planned T B s i j = target0 T B j := by
  induction j with
  | zero => simp [planned,target0]
  | succ j ih =>
    rw [active] at h
    rw [planned, if_pos h.1, ih h.1, Nat.add_sub_of_le (target0_le hT hB j)]
    simp [target0]

theorem plan_le {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B)
    (s : I → ℕ → ℝ) (i : I) (j : ℕ) : planned T B s i (j+1) ≤ target T B (j+1) := by
  rw [planned]
  split
  · rename_i h
    rw [active_count hT hB h, Nat.add_sub_of_le (target0_le hT hB j)]
  · rename_i h
    rw [add_zero]
    induction j with
    | zero => simp [planned]
    | succ j ih =>
      rw [planned]
      split
      · rename_i hh
        rw [active_count hT hB hh,Nat.add_sub_of_le (target0_le hT hB j)]
        exact monotone_targets hT hB (Nat.le_succ _)
      · rename_i hh
        exact (ih hh).trans (monotone_targets hT hB (Nat.le_succ _))

def Accurate (T : ℕ) (μ : I → ℝ) (s : I → ℕ → ℝ) : Prop :=
  ∀ i n, 0 < n → n ≤ T → |s i n - μ i| ≤ radius T n

theorem target_ceiling {T B j : ℕ} (hT : 2 ≤ T) (hB : 0 < B) (hj : j ≤ B) :
    target T B j ≤ T := (monotone_targets hT hB hj).trans (exhausts hT hB).le

theorem keep_best {T B j : ℕ} {s : I → ℕ → ℝ} {μ : I → ℝ} {star : I}
    (hT : 2 ≤ T) (hB : 0 < B) (hj : j ≤ B)
    (best : ∀ i, μ i ≤ μ star) (ok : Accurate T μ s) :
    active T B s j star := by
  induction j with
  | zero => simp [active]
  | succ j ih =>
    rw [active]
    refine ⟨ih (by omega), ?_⟩
    intro i _
    have h (l : I) := abs_le.mp (ok l _ (positive_targets hT hB _) (target_ceiling hT hB hj))
    linarith only [(h star).1,(h i).2,best i]

theorem active_nonempty [Fintype I] [Nonempty I] (T B : ℕ) (s : I → ℕ → ℝ)
    (j : ℕ) : ∃ i, active T B s j i := by
  classical
  induction j with
  | zero =>
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨i,by simp [active]⟩
  | succ j ih =>
    obtain ⟨i,hi⟩ := ih
    let alive := univ.filter (active T B s j)
    have h : alive.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨l,hl,e⟩ := exists_max_image alive (fun u => s u (target T B (j+1))) h
    use l
    rw [active]
    refine ⟨(mem_filter.mp hl).2,?_⟩
    intro u hu
    have he := e u (mem_filter.mpr ⟨mem_univ _,hu⟩)
    exact le_trans (sub_nonpos.mpr he) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem plan_fills [Fintype I] [Nonempty I] {T B : ℕ} (hT : 2 ≤ T) (hB : 0 < B)
    (s : I → ℕ → ℝ) : T ≤ ∑ i, planned T B s i B := by
  obtain ⟨i,hi⟩ := active_nonempty T B s B
  have h := active_count hT hB hi
  rw [target0,if_neg hB.ne',exhausts hT hB] at h
  exact h.ge.trans (single_le_sum (f:=fun i => planned T B s i B)
    (fun _ _ => Nat.zero_le _) (mem_univ _))

theorem active_gap {T B j : ℕ} {s : I → ℕ → ℝ} {μ : I → ℝ} {i star : I}
    (hT : 2 ≤ T) (hB : 0 < B) (hj : j+1 ≤ B)
    (best : ∀ l, μ l ≤ μ star) (ok : Accurate T μ s)
    (hi : active T B s (j+1) i) :
    (target T B (j+1):ℝ) * (μ star - μ i)^2 ≤ 32*log T := by
  rw [active] at hi
  have hg := hi.2 star (keep_best hT hB (by omega) best ok)
  have h (l : I) := abs_le.mp (ok l _ (positive_targets hT hB _) (target_ceiling hT hB hj))
  have hr : μ star - μ i ≤ 4 * radius T (target T B (j+1)) := by
    linarith only [(h star).1,(h i).2,hg]
  have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr (best i)) hr 2
  have h₂ : 0 < (target T B (j+1):ℝ) := by exact_mod_cast positive_targets hT hB _
  have h₃ := log_valid hT
  unfold radius at h₁
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc] at h₁
  linarith only [(le_div_iff₀ h₂).mp h₁]

theorem plan_price {T B j : ℕ} {s : I → ℕ → ℝ} {μ : I → ℝ} {star : I}
    (hT : 2 ≤ T) (hB : 0 < B) (hj : j ≤ B) (best : ∀ l, μ l ≤ μ star)
    (ok : Accurate T μ s) (i : I) (hgap : μ star - μ i ≤ 1) :
    (planned T B s i j:ℝ) * (μ star - μ i)^2 ≤ 34*ratio T B*log T := by
  have h := initial_scale hT hB
  have g := pow_le_one₀ (sub_nonneg.mpr (best i)) hgap (n:=2)
  induction j with
  | zero => simp only [planned,Nat.cast_zero,zero_mul]; linarith
  | succ j ih =>
    by_cases live : active T B s j i
    · apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (plan_le hT hB s i j))
        (sq_nonneg (μ star - μ i))).trans
      cases j with
      | zero =>
        have a := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (target T B 1)) g
        linarith only [a,first_batch hT hB,h]
      | succ j =>
        have a := active_gap hT hB (by omega) best ok live
        have b := mul_le_mul_of_nonneg_left a (le_trans zero_le_one (ratio_gt hT hB).le)
        have c := mul_le_mul_of_nonneg_right (next_batch hT hB (j+1)) (sq_nonneg (μ star - μ i))
        linarith only [b,c,g,h]
    · rw [planned,if_neg live,add_zero]
      exact ih (by omega)

def gaps [Fintype I] (μ : I → ℝ) (star : I) : ℝ := ∑ i, (μ star - μ i)⁻¹

theorem gap_sum_nonneg [Fintype I] {μ : I → ℝ} {star : I}
    (best : ∀ l, μ l ≤ μ star) : 0 ≤ gaps μ star :=
  sum_nonneg fun i _ => inv_nonneg.mpr (sub_nonneg.mpr (best i))

theorem large_gap_sum [Fintype I] {μ : I → ℝ} {star : I}
    (best : ∀ l, μ l ≤ μ star) (hgap : ∀ i, μ star - μ i ≤ 1)
    (pos : ∃ i, μ i < μ star) : 1 ≤ gaps μ star := by
  obtain ⟨i,hi⟩ := pos
  exact (one_le_inv₀ (sub_pos.mpr hi) |>.mpr (hgap i)).trans
    (single_le_sum (f:=fun i => (μ star-μ i)⁻¹) (fun j _ =>
      inv_nonneg.mpr (sub_nonneg.mpr (best j))) (mem_univ i))

theorem partial_plan [Fintype I] {T B : ℕ} {s : I → ℕ → ℝ}
    {μ : I → ℝ} {star : I} (hT : 2 ≤ T) (hB : 0 < B)
    (best : ∀ i, μ i ≤ μ star) (hgap : ∀ i, μ star - μ i ≤ 1)
    (ok : Accurate T μ s) (actual : I → ℕ) (h : ∀ i, actual i ≤ planned T B s i B) :
    (∑ i, (actual i:ℝ)*(μ star-μ i)) ≤ 34*ratio T B*log T*gaps μ star := by
  unfold gaps
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rcases (sub_nonneg.mpr (best i)).eq_or_lt with he | he
  · rw [← he]
    simp
  · rw [← div_eq_mul_inv]
    apply (le_div_iff₀ he).mpr
    rw [mul_assoc, ← sq]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (sq_nonneg _)).trans
      (plan_price hT hB (Nat.le_refl B) best ok i (hgap i))

theorem no_optimum {T B : ℕ} {D : ℝ} (hT : 2 ≤ T) (hB : 0 < B)
    (many : (T:ℝ) ≤ D) : (T:ℝ) ≤ 36*ratio T B*log T*D := by
  have h : 1 ≤ 36*ratio T B*log T := by linarith [initial_scale hT hB]
  exact many.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans many) h)

/-- A pathwise certificate that some prefix violated its confidence radius.
The array hflags can be the indicators of the individual violations. -/
structure PrefixTails (P : Measure Ω) (T : ℕ) (μ : I → ℝ)
    (s : Ω → I → ℕ → ℝ) (flags : I → Fin T → Ω → ℝ) : Prop where
  measurable : ∀ i n, Integrable (flags i n) P
  positive : ∀ i n w, 0 ≤ flags i n w
  small : ∀ i n, (∫ w, flags i n w ∂P) ≤ 2/(T:ℝ)^4
  witness : ∀ w, ¬Accurate T μ (s w) → ∃ i n, 1 ≤ flags i n w

theorem prefix_mass [Fintype I] {T : ℕ} {μ : I → ℝ} {s : Ω → I → ℕ → ℝ}
    {flags : I → Fin T → Ω → ℝ} (h : PrefixTails P T μ s flags)
    (hT : 2 ≤ T) (hI : Fintype.card I ≤ T) :
    (∫ w, ∑ i, ∑ n, flags i n w ∂P) ≤ 2/(T:ℝ)^2 := by
  have hi (i : I) : Integrable (fun w => ∑ n, flags i n w) P :=
    integrable_finset_sum univ fun n _ => h.measurable i n
  rw [integral_finset_sum univ (fun i _ => hi i)]
  calc
    _ ≤ ∑ _i : I, ∑ _n : Fin T, 2/(T:ℝ)^4 := by
      apply sum_le_sum
      intro i _
      rw [integral_finset_sum univ (f:=fun j w => flags i j w)
        (fun n _ => h.measurable i n)]
      exact sum_le_sum fun n _ => h.small i n
    _ ≤ _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
      have ht : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by positivity)).trans
      field_simp
      exact le_rfl

theorem shortfall [Fintype I] {T : ℕ} {μ : I → ℝ} {star : I}
    (hgap : ∀ i, μ star - μ i ≤ 1) (actual : I → ℕ) (h : ∑ i, actual i = T) :
    (∑ i, (actual i:ℝ)*(μ star-μ i)) ≤ T := by
  calc
    _ ≤ ∑ i, (actual i:ℝ) :=
      sum_le_sum fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (hgap i)
    _ = T := by exact_mod_cast h

theorem absorbs {T B : ℕ} {D : ℝ} (hT : 2 ≤ T) (hB : 0 < B) (h : 1 ≤ D) :
    34*ratio T B*log T*D + T*(2/(T:ℝ)^2) ≤ 36*ratio T B*log T*D := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hp : (0:ℝ)<T := by linarith
  have b : (T:ℝ)*(2/(T:ℝ)^2) ≤ 1 := by
    field_simp
    exact ht
  have g := mul_le_mul (initial_scale hT hB) h zero_le_one
    (show 0 ≤ ratio T B * log T by linarith [initial_scale hT hB])
  linarith only [g,b]

theorem chosen_batches [Fintype I] [IsProbabilityMeasure P] {T B : ℕ} {μ : I → ℝ}
    {star : I} {s : Ω → I → ℕ → ℝ} {flags : I → Fin T → Ω → ℝ}
    (hT : 2 ≤ T) (hB : 0 < B) (hI : Fintype.card I ≤ T)
    (best : ∀ i, μ i ≤ μ star) (hgap : ∀ i, μ star - μ i ≤ 1)
    (tails : PrefixTails P T μ s flags)
    (actual : Ω → I → ℕ) (budget : ∀ w, ∑ i, actual w i = T)
    (executed : ∀ w i, actual w i ≤ planned T B (s w) i B)
    (hint : Integrable (fun w => ∑ i, (actual w i:ℝ)*(μ star-μ i)) P) :
    (∫ w, ∑ i, (actual w i:ℝ)*(μ star-μ i) ∂P) ≤ 36*ratio T B*log T*gaps μ star := by
  by_cases allGood : ∃ i, μ i < μ star
  · let H := 34*ratio T B*log T*gaps μ star
    let S := fun w => ∑ i, ∑ n, flags i n w
    have hS : Integrable S P := integrable_finset_sum univ fun i _ =>
      integrable_finset_sum univ fun n _ => tails.measurable i n
    have hH : 0 ≤ H := mul_nonneg
      (by linarith [initial_scale hT hB] : 0 ≤ 34*ratio T B*log T) (gap_sum_nonneg best)
    calc
      _ ≤ ∫ w, H + T * S w ∂P := by
        apply integral_mono hint ((integrable_const _).add (hS.const_mul _))
        intro w
        by_cases ok : Accurate T μ (s w)
        · have hn : 0 ≤ S w := sum_nonneg fun i _ => sum_nonneg fun n _ => tails.positive i n w
          exact (partial_plan hT hB best hgap ok (actual w) (executed w)).trans
            (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hn))
        · obtain ⟨i,n,fg⟩ := tails.witness w ok
          have h₁ : 1 ≤ S w := fg.trans ((single_le_sum (s:=univ)
            (f:=fun j => flags i j w) (fun j _ => tails.positive i j w)
            (mem_univ n)).trans (single_le_sum (s:=univ)
            (f:=fun l => ∑ z, flags l z w) (fun l _ => sum_nonneg fun z _ =>
              tails.positive l z w) (mem_univ i)))
          exact (shortfall hgap (actual w) (budget w)).trans
            ((le_mul_of_one_le_right (Nat.cast_nonneg T) h₁).trans (le_add_of_nonneg_left hH))
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (hS.const_mul _), integral_const_mul (T:ℝ) S,
          integral_const, show P.real Set.univ = 1 by simp [Measure.real],one_smul]
        apply le_trans _ (absorbs hT hB (large_gap_sum best hgap allGood))
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prefix_mass tails hT hI)
          (Nat.cast_nonneg _))
  · have h : ∀ i, μ i = μ star := fun i => le_antisymm (best i)
      (le_of_not_gt fun g => allGood ⟨i,g⟩)
    simp [h,gaps]

/-- Independent samples along each retained arm. The different arms need not
be independent of one another for the simultaneous prefix bound. -/
structure Tapes (P : Measure Ω) (μ : I → ℝ) (X : I → ℕ → Ω → ℝ) : Prop where
  ind : ∀ i, iIndepFun (X i) P
  obs : ∀ i j, Measurable (X i j)
  bound : ∀ i j, ∀ᵐ w ∂P, X i j w ∈ Set.Icc (0:ℝ) 1
  mean : ∀ i j, (∫ w, X i j w ∂P) = μ i

def sample (X : I → ℕ → Ω → ℝ) (w : Ω) (i : I) (n : ℕ) : ℝ :=
  (∑ j ∈ range n, X i j w) / n

def crosses (T n : ℕ) (Y : ℕ → Ω → ℝ) : Set Ω :=
  {w | n * radius T n ≤ ∑ j ∈ range n, Y j w}

theorem crossing_bound {T n : ℕ} {Y : ℕ → Ω → ℝ}
    (hT : 2 ≤ T) (hn : 0 < n) (ind : iIndepFun Y P)
    (sg : ∀ j, HasSubgaussianMGF (Y j) ((1:ℝ≥0)/4) P) :
    P.real (crosses T n Y) ≤ 1/(T:ℝ)^4 := by
  have hlog := log_valid hT
  have h : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    ind (n:=n) (fun i _ => sg i)
    (show 0 ≤ (n:ℝ)*radius T n by unfold radius; positivity)).trans
  have e : -((n:ℝ) * radius T n)^2 / (2 * n * ↑((1:ℝ≥0)/4)) =
      -((↑(4:ℕ):ℝ) * log T) := by
    unfold radius
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
    field_simp
  rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log h, one_div]

theorem centered [IsProbabilityMeasure P] {μ : I → ℝ} {X : I → ℕ → Ω → ℝ}
    (h : Tapes P μ X) (i : I) (j : ℕ) :
    HasSubgaussianMGF (fun w => X i j w - μ i) ((1:ℝ≥0)/4) P := by
  have z := hasSubgaussianMGF_of_mem_Icc (h.obs i j).aemeasurable (h.bound i j)
  rw [h.mean i j] at z
  norm_num at z
  convert z using 1

theorem measurable_crosses {T n : ℕ} {Y : ℕ → Ω → ℝ}
    (h : ∀ j, Measurable (Y j)) : MeasurableSet (crosses T n Y) := by
  exact measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun j _ => h j))

def excursions (T n : ℕ) (Y : ℕ → Ω → ℝ) : Set Ω :=
  crosses T n Y ∪ crosses T n (fun j => -Y j)

theorem tape_tails [IsProbabilityMeasure P] {μ : I → ℝ} {X : I → ℕ → Ω → ℝ}
    {T : ℕ} (hT : 2 ≤ T) (h : Tapes P μ X) :
    ∃ flags, PrefixTails P T μ (sample X) flags := by
  let Y : I → ℕ → Ω → ℝ := fun i j w => X i j w - μ i
  let A (i : I) (n : Fin T) := excursions T (n.val+1) (Y i)
  have m (i : I) (n : Fin T) : MeasurableSet (A i n) := by
    have hm (j : ℕ) : Measurable (Y i j) := (h.obs i j).sub measurable_const
    exact (measurable_crosses hm).union
      (measurable_crosses (Y:=fun j => -Y i j) (fun j => (hm j).neg))
  refine ⟨(fun i n => (A i n).indicator 1), ?_, ?_, ?_, ?_⟩
  · intro i n
    exact (integrable_const (1:ℝ)).indicator (m i n)
  · intro i n w
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · intro i n
    rw [integral_indicator_one (m i n)]
    have h₁ : iIndepFun (Y i) P := (h.ind i).comp
      (fun _ (z:ℝ) => z - μ i) (fun _ => measurable_id.sub measurable_const)
    have h₂ : iIndepFun (fun j => -Y i j) P := h₁.comp
      (fun _ (z:ℝ) => -z) (fun _ => measurable_id.neg)
    have p := Nat.succ_pos n.val
    apply (measureReal_union_le _ _).trans
    apply (add_le_add (crossing_bound hT p h₁ (centered h i))
      (crossing_bound hT p h₂ (fun j => (centered h i j).neg))).trans
    exact le_of_eq (by ring)
  · intro w fail
    unfold Accurate at fail
    push Not at fail
    obtain ⟨i,n,hn,cap,err⟩ := fail
    cases n with
    | zero => omega
    | succ n =>
      let k : Fin T := ⟨n,cap⟩
      refine ⟨i,k,?_⟩
      have eq : (∑ j ∈ range (n+1), Y i j w) =
          ((↑(n+1:ℕ):ℝ))*(sample X w i (n+1) - μ i) := by
        simp only [Y,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sample,mul_sub]
        rw [mul_div_cancel₀ _ (by positivity : (↑(n+1:ℕ):ℝ) ≠ 0)]
      have mem : w ∈ A i k := by
        rcases lt_abs.mp err with hh | hh
        · left
          change (↑(n+1:ℕ):ℝ)*radius T (n+1) ≤ ∑ j ∈ range (n+1), Y i j w
          rw [eq]
          exact mul_le_mul_of_nonneg_left hh.le (by positivity)
        · right
          change (↑(n+1:ℕ):ℝ)*radius T (n+1) ≤ ∑ j ∈ range (n+1), -Y i j w
          rw [sum_neg_distrib,eq,← mul_neg]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [Set.indicator_of_mem mem]
      exact le_rfl

theorem retained_gap_sum [Fintype I] {J : Type*} [Fintype J]
    {μ : J → ℝ} {star : J} (best : ∀ j, μ j ≤ μ star) (inc : I ↪ J) :
    (∑ i : I, (μ star-μ (inc i))⁻¹) ≤ gaps μ star := by
  classical
  let H := fun j => (μ star - μ j)⁻¹
  have e : ∑ j ∈ univ.image inc, H j = ∑ i, H (inc i) :=
    sum_image (fun _ _ _ _ h => inc.injective h)
  unfold gaps
  rw [show ∑ i, (μ star-μ (inc i))⁻¹ = ∑ j ∈ univ.image inc, H j from e.symm]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => inv_nonneg.mpr (sub_nonneg.mpr (best j)))

theorem adaptive_regret [Fintype I] [IsProbabilityMeasure P]
    {T B : ℕ} {J : Type*} [Fintype J] {μ : J → ℝ} {star : J} {X : I → ℕ → Ω → ℝ}
    (hT : 2 ≤ T) (hB : 0 < B) (hI : Fintype.card I ≤ T)
    (best : ∀ j, μ j ≤ μ star) (hgap : ∀ j, μ star - μ j ≤ 1)
    (inc : I ↪ J) (keep : T ≤ Fintype.card I ∨ Function.Surjective inc)
    (h : Tapes P (μ ∘ inc) X) (actual : Ω → I → ℕ)
    (budget : ∀ w, ∑ i, actual w i = T)
    (executed : ∀ w i, actual w i ≤ planned T B (sample X w) i B)
    (obs : ∀ i, Measurable fun w => actual w i) :
    (∫ w, ∑ i, (actual w i:ℝ)*(μ star-μ (inc i)) ∂P) ≤ 36*ratio T B*log T*gaps μ star := by
  have g (i : I) : μ star - μ (inc i) ≤ 1 := hgap _
  have cap (w : Ω) : (∑ i, (actual w i:ℝ)*(μ star-μ (inc i))) ≤ T := by
    calc
      _ ≤ ∑ i, (actual w i:ℝ) :=
        sum_le_sum fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (g i)
      _ = T := by exact_mod_cast budget w
  have hint : Integrable (fun w => ∑ i, (actual w i:ℝ)*(μ star-μ (inc i))) P := by
    refine Integrable.of_mem_Icc 0 (T:ℝ) ?_ (ae_of_all _ (fun w => ⟨?_,cap w⟩))
    · exact (Finset.measurable_fun_sum _ fun i _ =>
        ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (obs i)).mul measurable_const).aemeasurable
    · exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (best _))
  have sub := retained_gap_sum best inc
  by_cases he : ∃ i, μ (inc i) = μ star
  · obtain ⟨i,hi⟩ := he
    obtain ⟨flags,tails⟩ := tape_tails hT h
    have good : ∀ l, (μ ∘ inc) l ≤ (μ ∘ inc) i := fun l => (best (inc l)).trans hi.ge
    have cond : ∀ l, (μ ∘ inc) i - (μ ∘ inc) l ≤ 1 := fun l => by
      simpa only [Function.comp_apply,hi] using (g l)
    have hq : 0 ≤ 36*ratio T B*log T := by linarith [initial_scale hT hB]
    have c := chosen_batches hT hB hI good cond tails actual budget executed
      (by simpa only [Function.comp_apply,hi] using hint)
    unfold gaps at c
    simp only [Function.comp_apply,hi] at c
    exact c.trans (mul_le_mul_of_nonneg_left sub hq)
  · have n : T ≤ Fintype.card I := keep.resolve_right fun surj => by
      obtain ⟨i,eq⟩ := surj star
      exact he ⟨i,congrArg μ eq⟩
    have many : (T:ℝ) ≤ gaps μ star := calc
      _ ≤ ∑ _i : I, (1:ℝ) := by simpa using n
      _ ≤ _ := le_trans (sum_le_sum fun i _ => (one_le_inv₀
          (sub_pos.mpr (lt_of_le_of_ne (best (inc i)) (fun eq => he ⟨i,eq⟩)))).mpr (g i)) sub
    apply le_trans _ (no_optimum hT hB many)
    simpa [Measure.real] using integral_mono hint (integrable_const (T:ℝ)) cap

end

-- Target comparisons and dependency checks.
example : ∀ {T : ℕ} (_hT : 2 ≤ T), 1/2 ≤ log T := FrontierRL.Grid568.log_floor
#print axioms FrontierRL.Grid568.log_floor
example : ∀ {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B), 1 < ratio T B := FrontierRL.Grid568.ratio_gt
#print axioms FrontierRL.Grid568.ratio_gt
example : ∀ {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B), 1/2 ≤ ratio T B * log T := FrontierRL.Grid568.initial_scale
#print axioms FrontierRL.Grid568.initial_scale
example : ∀ {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B), target T B B = T := FrontierRL.Grid568.exhausts
#print axioms FrontierRL.Grid568.exhausts
example : ∀ {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B), Monotone (target T B) := FrontierRL.Grid568.monotone_targets
#print axioms FrontierRL.Grid568.monotone_targets
example : ∀ {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B) (j : ℕ), 0 < target T B j := FrontierRL.Grid568.positive_targets
#print axioms FrontierRL.Grid568.positive_targets
example : ∀ {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B), (target T B 1:ℝ) ≤ ratio T B * log T + 1 := FrontierRL.Grid568.first_batch
#print axioms FrontierRL.Grid568.first_batch
example : ∀ {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B) (j : ℕ), (target T B (j+1):ℝ) ≤ ratio T B * target T B j + 1 := FrontierRL.Grid568.next_batch
#print axioms FrontierRL.Grid568.next_batch
example : ∀ {I : Type*} {T B j : ℕ} {s : I → ℕ → ℝ} {i : I} (_hT : 2 ≤ T) (_hB : 0 < B) (_h : active T B s j i), planned T B s i j = target0 T B j := FrontierRL.Grid568.active_count
#print axioms FrontierRL.Grid568.active_count
example : ∀ {I : Type*} {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B) (s : I → ℕ → ℝ) (i : I) (j : ℕ), planned T B s i (j+1) ≤ target T B (j+1) := FrontierRL.Grid568.plan_le
#print axioms FrontierRL.Grid568.plan_le
example : ∀ {T B j : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B) (_hj : j ≤ B), target T B j ≤ T := FrontierRL.Grid568.target_ceiling
#print axioms FrontierRL.Grid568.target_ceiling
example : ∀ {I : Type*} {T B j : ℕ} {s : I → ℕ → ℝ} {μ : I → ℝ} {star : I} (_hT : 2 ≤ T) (_hB : 0 < B) (_hj : j ≤ B) (_best : ∀ i, μ i ≤ μ star) (_ok : Accurate T μ s), active T B s j star := FrontierRL.Grid568.keep_best
#print axioms FrontierRL.Grid568.keep_best
example : ∀ {I : Type*} [Fintype I] [Nonempty I] (T B : ℕ) (s : I → ℕ → ℝ) (j : ℕ), ∃ i, active T B s j i := FrontierRL.Grid568.active_nonempty
#print axioms FrontierRL.Grid568.active_nonempty
example : ∀ {I : Type*} [Fintype I] [Nonempty I] {T B : ℕ} (_hT : 2 ≤ T) (_hB : 0 < B) (s : I → ℕ → ℝ), T ≤ ∑ i, planned T B s i B := FrontierRL.Grid568.plan_fills
#print axioms FrontierRL.Grid568.plan_fills
example : ∀ {I : Type*} {T B j : ℕ} {s : I → ℕ → ℝ} {μ : I → ℝ} {i star : I} (_hT : 2 ≤ T) (_hB : 0 < B) (_hj : j+1 ≤ B) (_best : ∀ l, μ l ≤ μ star) (_ok : Accurate T μ s) (_hi : active T B s (j+1) i), (target T B (j+1):ℝ) * (μ star - μ i)^2 ≤ 32*log T := FrontierRL.Grid568.active_gap
#print axioms FrontierRL.Grid568.active_gap
example : ∀ {I : Type*} {T B j : ℕ} {s : I → ℕ → ℝ} {μ : I → ℝ} {star : I} (_hT : 2 ≤ T) (_hB : 0 < B) (_hj : j ≤ B) (_best : ∀ l, μ l ≤ μ star) (_ok : Accurate T μ s) (i : I) (_hgap : μ star - μ i ≤ 1), (planned T B s i j:ℝ) * (μ star - μ i)^2 ≤ 34*ratio T B*log T := FrontierRL.Grid568.plan_price
#print axioms FrontierRL.Grid568.plan_price
example : ∀ {I : Type*} [Fintype I] {μ : I → ℝ} {star : I} (_best : ∀ l, μ l ≤ μ star) (_hgap : ∀ i, μ star - μ i ≤ 1) (_pos : ∃ i, μ i < μ star), 1 ≤ gaps μ star := FrontierRL.Grid568.large_gap_sum
#print axioms FrontierRL.Grid568.large_gap_sum
example : ∀ {I : Type*} [Fintype I] {T B : ℕ} {s : I → ℕ → ℝ} {μ : I → ℝ} {star : I} (_hT : 2 ≤ T) (_hB : 0 < B) (_best : ∀ i, μ i ≤ μ star) (_hgap : ∀ i, μ star - μ i ≤ 1) (_ok : Accurate T μ s) (actual : I → ℕ) (_h : ∀ i, actual i ≤ planned T B s i B), (∑ i, (actual i:ℝ)*(μ star-μ i)) ≤ 34*ratio T B*log T*gaps μ star := FrontierRL.Grid568.partial_plan
#print axioms FrontierRL.Grid568.partial_plan
example : ∀ {I : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype I] {T : ℕ} {μ : I → ℝ} {s : Ω → I → ℕ → ℝ} {flags : I → Fin T → Ω → ℝ} (_h : PrefixTails P T μ s flags) (_hT : 2 ≤ T) (_hI : Fintype.card I ≤ T), (∫ w, ∑ i, ∑ n, flags i n w ∂P) ≤ 2/(T:ℝ)^2 := FrontierRL.Grid568.prefix_mass
#print axioms FrontierRL.Grid568.prefix_mass
example : ∀ {T B : ℕ} {D : ℝ} (_hT : 2 ≤ T) (_hB : 0 < B) (_h : 1 ≤ D), 34*ratio T B*log T*D + T*(2/(T:ℝ)^2) ≤ 36*ratio T B*log T*D := FrontierRL.Grid568.absorbs
#print axioms FrontierRL.Grid568.absorbs
example : ∀ {I : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype I] [IsProbabilityMeasure P] {T B : ℕ} {μ : I → ℝ} {star : I} {s : Ω → I → ℕ → ℝ} {flags : I → Fin T → Ω → ℝ} (_hT : 2 ≤ T) (_hB : 0 < B) (_hI : Fintype.card I ≤ T) (_best : ∀ i, μ i ≤ μ star) (_hgap : ∀ i, μ star - μ i ≤ 1) (_tails : PrefixTails P T μ s flags) (actual : Ω → I → ℕ) (_budget : ∀ w, ∑ i, actual w i = T) (_executed : ∀ w i, actual w i ≤ planned T B (s w) i B) (_hint : Integrable (fun w => ∑ i, (actual w i:ℝ)*(μ star-μ i)) P), (∫ w, ∑ i, (actual w i:ℝ)*(μ star-μ i) ∂P) ≤ 36*ratio T B*log T*gaps μ star := FrontierRL.Grid568.chosen_batches
#print axioms FrontierRL.Grid568.chosen_batches
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T n : ℕ} {Y : ℕ → Ω → ℝ} (_hT : 2 ≤ T) (_hn : 0 < n) (_ind : iIndepFun Y P) (_sg : ∀ j, HasSubgaussianMGF (Y j) ((1:ℝ≥0)/4) P), P.real (crosses T n Y) ≤ 1/(T:ℝ)^4 := FrontierRL.Grid568.crossing_bound
#print axioms FrontierRL.Grid568.crossing_bound
example : ∀ {I : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : I → ℝ} {X : I → ℕ → Ω → ℝ} (_h : Tapes P μ X) (i : I) (j : ℕ), HasSubgaussianMGF (fun w => X i j w - μ i) ((1:ℝ≥0)/4) P := FrontierRL.Grid568.centered
#print axioms FrontierRL.Grid568.centered
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {T n : ℕ} {Y : ℕ → Ω → ℝ} (_h : ∀ j, Measurable (Y j)), MeasurableSet (crosses T n Y) := FrontierRL.Grid568.measurable_crosses
#print axioms FrontierRL.Grid568.measurable_crosses
example : ∀ {I : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : I → ℝ} {X : I → ℕ → Ω → ℝ} {T : ℕ} (_hT : 2 ≤ T) (_h : Tapes P μ X), ∃ flags, PrefixTails P T μ (sample X) flags := FrontierRL.Grid568.tape_tails
#print axioms FrontierRL.Grid568.tape_tails
example : ∀ {I : Type*} [Fintype I] {J : Type*} [Fintype J] {μ : J → ℝ} {star : J} (_best : ∀ j, μ j ≤ μ star) (inc : I ↪ J), (∑ i : I, (μ star-μ (inc i))⁻¹) ≤ gaps μ star := FrontierRL.Grid568.retained_gap_sum
#print axioms FrontierRL.Grid568.retained_gap_sum
example : ∀ {I : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype I] [IsProbabilityMeasure P] {T B : ℕ} {J : Type*} [Fintype J] {μ : J → ℝ} {star : J} {X : I → ℕ → Ω → ℝ} (_hT : 2 ≤ T) (_hB : 0 < B) (_hI : Fintype.card I ≤ T) (_best : ∀ j, μ j ≤ μ star) (_hgap : ∀ j, μ star - μ j ≤ 1) (inc : I ↪ J) (_keep : T ≤ Fintype.card I ∨ Function.Surjective inc) (_h : Tapes P (μ ∘ inc) X) (actual : Ω → I → ℕ) (_budget : ∀ w, ∑ i, actual w i = T) (_executed : ∀ w i, actual w i ≤ planned T B (sample X w) i B) (_obs : ∀ i, Measurable fun w => actual w i), (∫ w, ∑ i, (actual w i:ℝ)*(μ star-μ (inc i)) ∂P) ≤ 36*ratio T B*log T*gaps μ star := FrontierRL.Grid568.adaptive_regret
#print axioms FrontierRL.Grid568.adaptive_regret

end FrontierRL.Grid568

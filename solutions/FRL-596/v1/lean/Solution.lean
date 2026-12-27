import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push


/-! Return clocks, occupation comparisons and menu tests for a finite game.
The action index in a transition table can enumerate all joint actions.
Each row omits the mass of terminal outcomes. -/

open Finset
open scoped Classical

namespace StrategicExcursions
noncomputable section

section Clock
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]

structure Table (S A : Type) [Fintype S] where
  p : S → A → S → ℝ
  nonneg : ∀ s a t, 0 ≤ p s a t
  mass : ∀ s a, ∑ t, p s a t ≤ 1

def Leaks (P : Table S A) (U : Finset S) : Prop :=
  ∃ s ∈ U, ∀ a, ∑ t ∈ U, P.p s a t < 1

def NoTrap (P : Table S A) : Prop :=
  ∀ U : Finset S, U.Nonempty → U ≠ univ → Leaks P U

def Transient (P : Table S A) : Prop :=
  ∀ U : Finset S, U.Nonempty → Leaks P U

def stopped (P : Table S A) (o : S) : Table S A where
  p s a t := if t = o then 0 else P.p s a t
  nonneg s a t := by split <;> simp [P.nonneg]
  mass s a := by
    apply le_trans _ (P.mass s a)
    apply sum_le_sum
    intro t _
    split <;> simp [P.nonneg]

def stop_transient_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] (P : Table S A) (o : S),
    NoTrap P → Transient (stopped P o)

theorem stop_transient : stop_transient_stmt := by
  intro S A _ P o h U hu
  by_cases e : U ≠ univ
  · obtain ⟨s, hs, hl⟩ := h U hu e
    refine ⟨s, hs, fun a => lt_of_le_of_lt ?_ (hl a)⟩
    apply sum_le_sum
    intro t _
    simp only [stopped]
    split <;> simp [P.nonneg]
  simp only [ne_eq, not_not] at e
  subst U
  let V : Finset S := univ.erase o
  have red : ∀ s a, ∑ t, (stopped P o).p s a t = ∑ t ∈ V, P.p s a t := by
    intro s a
    rw [← add_sum_erase _ (fun t => (stopped P o).p s a t) (mem_univ o)]
    change (if o = o then 0 else P.p s a o) + ∑ t ∈ V, (stopped P o).p s a t = _
    rw [if_pos rfl, zero_add]
    refine sum_congr rfl (fun t ht => ?_)
    exact if_neg (mem_erase.mp ht).1
  by_cases hv : V.Nonempty
  · have hn : V ≠ univ := by
      intro he
      have ho : o ∈ V := by rw [he]; exact mem_univ _
      exact notMem_erase o univ ho
    obtain ⟨s, _, ha⟩ := h V hv hn
    exact ⟨s, mem_univ s, fun a => by rw [red]; exact ha a⟩
  · refine ⟨o, mem_univ o, fun a => ?_⟩
    rw [red, not_nonempty_iff_eq_empty.mp hv, sum_empty]
    exact zero_lt_one

def op (P : Table S A) (f : S → ℝ) (s : S) :=
  univ.sup' univ_nonempty (fun a => ∑ t, P.p s a t * f t)

def surv (P : Table S A) : ℕ → S → ℝ
  | 0 => fun _ => 1
  | n + 1 => op P (surv P n)

lemma op_max (P : Table S A) (f : S → ℝ) (s : S) :
    ∃ a, op P f s = ∑ t, P.p s a t * f t := by
  obtain ⟨a, _, e⟩ := exists_mem_eq_sup' univ_nonempty (fun a => ∑ t, P.p s a t * f t)
  exact ⟨a, e⟩

lemma le_op (P : Table S A) (f : S → ℝ) (s : S) (a : A) :
    ∑ t, P.p s a t * f t ≤ op P f s :=
  le_sup' (fun b => ∑ t, P.p s b t * f t) (mem_univ a)

lemma op_mono (P : Table S A) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (s : S) :
    op P f s ≤ op P g s := by
  obtain ⟨a, e⟩ := op_max P f s
  rw [e]
  exact le_trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (P.nonneg s a t))
    (le_op P g s a)

lemma surv_nn (P : Table S A) (n : ℕ) (s : S) : 0 ≤ surv P n s := by
  induction n generalizing s with
  | zero => exact zero_le_one
  | succ n ih =>
    obtain ⟨a, e⟩ := op_max P (surv P n) s
    rw [surv, e]
    exact sum_nonneg fun t _ => mul_nonneg (P.nonneg s a t) (ih t)

lemma surv_dec (P : Table S A) (n : ℕ) (s : S) :
    surv P (n + 1) s ≤ surv P n s := by
  induction n generalizing s with
  | zero =>
    obtain ⟨a, e⟩ := op_max P (surv P 0) s
    change op P (surv P 0) s ≤ 1
    rw [e]
    simpa [surv] using P.mass s a
  | succ n ih => exact op_mono P ih s

lemma surv_le (P : Table S A) (n : ℕ) (s : S) : surv P n s ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (surv_dec P n s).trans ih
end Clock

section Shrink
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]

def certain (P : Table S A) (n : ℕ) : Finset S :=
  univ.filter (fun s => surv P n s = 1)

lemma mem_certain {P : Table S A} {n : ℕ} {s : S} :
    s ∈ certain P n ↔ surv P n s = 1 := by simp [certain]

lemma certain_nested (P : Table S A) (n : ℕ) : certain P (n + 1) ⊆ certain P n := by
  intro s hs
  have e := mem_certain.mp hs
  exact mem_certain.mpr (le_antisymm (surv_le P n s) (e ▸ surv_dec P n s))

def full_mass_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p f : S → ℝ),
    (∀ s, 0 ≤ p s) → ∑ s, p s ≤ 1 → (∀ s, f s ≤ 1) →
    ∑ s, p s * f s = 1 → ∑ s ∈ univ.filter (fun s => f s = 1), p s = 1

theorem full_mass : full_mass_stmt := by
  intro S _ p f hp hm hf hw
  have h : ∀ s, p s * f s ≤ p s :=
    fun s => mul_le_of_le_one_right (hp s) (hf s)
  have g : ∀ s, f s ≠ 1 → p s = 0 := by
    intro s hs
    by_contra bad
    have c : p s * f s < p s := mul_lt_of_lt_one_right
      (lt_of_le_of_ne (hp s) (Ne.symm bad)) (lt_of_le_of_ne (hf s) hs)
    have t : ∑ i, p i * f i < ∑ i, p i :=
      sum_lt_sum (fun i _ => h i) ⟨s, mem_univ s, c⟩
    linarith
  rw [sum_filter]
  have he : (∑ s, if f s = 1 then p s else 0) = ∑ s, p s := by
    apply sum_congr rfl
    intro s _
    split
    · rfl
    · exact (g s ‹_›).symm
  rw [he]
  exact le_antisymm hm (hw ▸ sum_le_sum (s := univ) (fun s _ => h s))

def shrink_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : Table S A),
    Transient P → ∀ n : ℕ, (certain P n).Nonempty →
      (certain P (n + 1)).card < (certain P n).card

theorem shrink : shrink_stmt := by
  intro S A _ _ _ P h n hn
  apply card_lt_card
  refine ⟨certain_nested P n, ?_⟩
  intro sub
  obtain ⟨s, hs, leak⟩ := h _ hn
  obtain ⟨a, ha⟩ := op_max P (surv P n) s
  have hw : ∑ t, P.p s a t * surv P n t = 1 :=
    ha.symm.trans (mem_certain.mp (sub hs))
  exact (ne_of_lt (leak a)) (full_mass _ _ (P.nonneg s a) (P.mass s a) (surv_le P n) hw)

def strict_block_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : Table S A),
    Transient P → ∀ s, surv P (Fintype.card S) s < 1

theorem strict_block : strict_block_stmt := by
  intro S A _ _ _ P h
  have count : ∀ n : ℕ, (certain P n).card ≤ Fintype.card S - n := by
    intro n
    induction n with
    | zero => exact card_le_univ _
    | succ n ih =>
      by_cases hc : (certain P n).Nonempty
      · have := shrink P h n hc
        omega
      · have he := not_nonempty_iff_eq_empty.mp hc
        have ha := card_le_card (certain_nested P n)
        rw [he, card_empty] at ha
        omega
  intro s
  refine lt_of_le_of_ne (surv_le P _ s) (fun he => ?_)
  have hp := card_pos.mpr (show (certain P (Fintype.card S)).Nonempty from
    ⟨s, mem_certain.mpr he⟩)
  have := count (Fintype.card S)
  omega

lemma survives_inside (P : Table S A) (U : Finset S) (h : ¬Leaks P U)
    (n : ℕ) : ∀ s ∈ U, surv P n s = 1 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro s hs
    have ex : ∃ a, 1 ≤ ∑ t ∈ U, P.p s a t := by
      by_contra! hn
      exact h ⟨s, hs, hn⟩
    obtain ⟨a, ha⟩ := ex
    refine le_antisymm (surv_le P _ s) (ha.trans ?_)
    calc
      _ = ∑ t ∈ U, P.p s a t * surv P n t := by
        exact sum_congr rfl fun t ht => by rw [ih t ht, mul_one]
      _ ≤ ∑ t, P.p s a t * surv P n t :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun t _ _ => mul_nonneg (P.nonneg s a t) (surv_nn P n t))
      _ ≤ _ := le_op P _ s a

def return_criterion_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : Table S A),
    NoTrap P ↔ ∀ o s, surv (stopped P o) (Fintype.card S) s < 1

theorem return_criterion : return_criterion_stmt := by
  intro S A _ _ _ P
  refine ⟨fun h o => strict_block _ (stop_transient P o h), ?_⟩
  intro hc U hu hne
  obtain ⟨s, hs⟩ := hu
  obtain ⟨o, ho⟩ : ∃ o : S, o ∉ U := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  by_contra hn
  have hk : ¬Leaks (stopped P o) U := by
    rintro ⟨i, hi, ha⟩
    apply hn
    refine ⟨i, hi, fun a => ?_⟩
    refine lt_of_eq_of_lt (sum_congr rfl (fun t ht => ?_)) (ha a)
    have ht' : t ≠ o := by rintro rfl; contradiction
    simp [stopped, ht']
  exact (ne_of_lt (hc o s)) (survives_inside _ _ hk _ s hs)
end Shrink

section Uniform
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]

/-- A history can include all the random draws already observed. Only a
one-step upper bound by one of the rows is required at a history. -/
def Envelope {H : Type} (P : Table S A) (f : H → S → ℕ → ℝ) : Prop :=
  (∀ h s, f h s 0 ≤ 1) ∧ ∀ h s n, ∃ (a : A) (next : S → H),
    f h s (n+1) ≤ ∑ t, P.p s a t * f (next t) t n

def mixture_step_stmt : Prop :=
  ∀ {S A H : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Table S A) (s : S) (f : H → S → ℝ) (next : A → S → H)
    (w : A → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∃ (a : A) (k : S → H),
      ∑ i, w i * ∑ t, P.p s i t * f (next i t) t ≤ ∑ t, P.p s a t * f (k t) t

theorem mixture_step : mixture_step_stmt := by
  intro S A H _ _ _ P s f next w hw hsum
  let g := fun i => ∑ t, P.p s i t * f (next i t) t
  obtain ⟨a, _, ha⟩ := exists_max_image univ g univ_nonempty
  refine ⟨a, next a, ?_⟩
  calc
    ∑ i, w i * g i ≤ ∑ i, w i * g a :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hw i)
    _ = g a := by rw [← sum_mul, hsum, one_mul]

lemma env_scale {H : Type} (P : Table S A) (f : H → S → ℕ → ℝ)
    (hf : Envelope P f) {c : ℝ} (hc : 0 ≤ c) {m : ℕ}
    (h : ∀ x s, f x s m ≤ c) (n : ℕ) :
    ∀ x s, f x s (m+n) ≤ surv P n s * c := by
  induction n with
  | zero => simpa [surv]
  | succ n ih =>
    intro x s
    obtain ⟨a, k, ha⟩ := hf.2 x s (m+n)
    refine ha.trans ?_
    calc
      _ ≤ ∑ t, P.p s a t * (surv P n t * c) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih _ t) (P.nonneg s a t)
      _ = (∑ t, P.p s a t * surv P n t) * c := by simp only [sum_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_op P (surv P n) s a) hc

lemma uniform_rate (P : Table S A) [Nonempty S] (hp : Transient P) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ s, surv P (Fintype.card S) s ≤ c := by
  obtain ⟨s, _, hs⟩ := exists_max_image univ (surv P (Fintype.card S)) univ_nonempty
  exact ⟨_, surv_nn P _ s, strict_block P hp s, fun t => hs t (mem_univ t)⟩

def geometric_clock_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (P : Table S A) (o : S), NoTrap P →
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ {H : Type} (f : H → S → ℕ → ℝ), Envelope (stopped P o) f →
    ∀ k r h s, f h s (Fintype.card S * k + r) ≤ c ^ k

theorem geometric_clock : geometric_clock_stmt := by
  intro S A _ _ _ P o ht
  letI : Nonempty S := ⟨o⟩
  let Q := stopped P o
  obtain ⟨c,hc,hl,hd⟩ := uniform_rate Q (stop_transient P o ht)
  refine ⟨c,hc,hl,?_⟩
  intro H f hf k
  have h : ∀ j : ℕ, ∀ x s, f x s (Fintype.card S * j) ≤ c ^ j := by
    intro j
    induction j with
    | zero => simpa using hf.1
    | succ j ih =>
      intro x s
      rw [Nat.mul_succ, pow_succ']
      exact (env_scale Q f hf (pow_nonneg hc j) ih _ x s).trans
        (mul_le_mul_of_nonneg_right (hd s) (pow_nonneg hc j))
  intro r x s
  exact (env_scale Q f hf (pow_nonneg hc k) (h k) r x s).trans
    (mul_le_of_le_one_left (pow_nonneg hc k) (surv_le _ _ _))

def Lyapunov (P : Table S A) (b : S → ℝ) : Prop :=
  (∀ s, 0 < b s) ∧ ∀ s a, 1 + ∑ t, P.p s a t * b t ≤ b s

def common_budget_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : Table S A), Transient P → ∃ b, Lyapunov P b

theorem common_budget : common_budget_stmt := by
  intro S A _ _ _ _ P ht
  obtain ⟨c,_,hc,h⟩ := uniform_rate P ht
  let n := Fintype.card S
  let f := fun s => ∑ j ∈ range n, surv P j s
  have hp : 0 < 1-c := by linarith
  have strong : ∀ s a, (1-c) + ∑ t, P.p s a t * f t ≤ f s := by
    intro s a
    have main : ∑ t, P.p s a t * f t ≤ ∑ j ∈ range n, surv P (j+1) s := by
      simp only [f, mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun j _ => le_op P _ _ a
    have eq : (∑ j ∈ range n, surv P (j+1) s) + 1 = f s + surv P n s := by
      simpa [f, surv] using (sum_range_succ' (fun j => surv P j s) n).symm.trans
        (sum_range_succ (fun j => surv P j s) n)
    have hsn : surv P n s ≤ c := h s
    linarith
  refine ⟨fun s => f s / (1-c), ?_, ?_⟩
  · intro s
    apply div_pos _ hp
    have hn : ∀ t, 0 ≤ f t := fun t => sum_nonneg (fun j _ => surv_nn P j t)
    obtain ⟨a⟩ := ‹Nonempty A›
    exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg hp
      (sum_nonneg fun t _ => mul_nonneg (P.nonneg s a t) (hn t))) (strong s a)
  · intro s a
    simp_rw [← mul_div_assoc, ← sum_div]
    rw [one_add_div (ne_of_gt hp)]
    exact div_le_div_of_nonneg_right (strong s a) hp.le
end Uniform

section Solve
variable {S A : Type} [Fintype S] [Fintype A]

abbrev Kernel (S : Type) := S → S → ℝ

def Proper (K : Kernel S) : Prop :=
  (∀ s t, 0 ≤ K s t) ∧ ∃ b : S → ℝ,
    (∀ s, 0 < b s) ∧ ∀ s, 1 + ∑ t, K s t * b t ≤ b s

def mixed (P : Table S A) (x : S → A → ℝ) : Kernel S :=
  fun s t => ∑ a, x s a * P.p s a t

def mixed_proper_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : Table S A) (x : S → A → ℝ),
    Transient P → (∀ s a, 0 ≤ x s a) → (∀ s, ∑ a, x s a = 1) → Proper (mixed P x)

theorem mixed_proper : mixed_proper_stmt := by
  intro S A _ _ _ _ P x ht hx hsum
  obtain ⟨b,hb,ha⟩ := common_budget P ht
  refine ⟨fun s t => sum_nonneg fun a _ => mul_nonneg (hx s a) (P.nonneg s a t), b, hb, ?_⟩
  intro s
  have h := sum_le_sum (s := univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (ha s a) (hx s a))
  simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul, hsum, one_mul] at h
  simp only [mixed, sum_mul]
  rw [sum_comm]
  simpa only [mul_sum, mul_assoc] using h

def residual (K : Kernel S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun v s := v s - ∑ t, K s t * v t
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' z f := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl (fun j _ => by ring)

lemma residual_apply (K : Kernel S) (v : S → ℝ) (s : S) :
    residual K v s = v s - ∑ t, K s t * v t := rfl

def maximum_principle_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (K : Kernel S), Proper K →
    ∀ v : S → ℝ, (∀ s, v s ≤ ∑ t, K s t * v t) → ∀ s, v s ≤ 0

theorem maximum_principle : maximum_principle_stmt := by
  intro S _ K hk v h i
  obtain ⟨hn,b,hb,hstep⟩ := hk
  by_contra! hi
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun t => v t / b t) ⟨i,mem_univ _⟩
  let c := v s / b s
  have hc : 0 < c := lt_of_lt_of_le (div_pos hi (hb i)) (hs i (mem_univ _))
  have hu : ∀ t, v t ≤ c * b t := fun t =>
    (div_le_iff₀ (hb t)).mp (hs t (mem_univ _))
  have hbound : v s ≤ c * ∑ t, K s t * b t := by
    refine (h s).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu t) (hn s t)
  have he : c * b s = v s := div_mul_cancel₀ _ (hb s).ne'
  nlinarith [mul_le_mul_of_nonneg_left (hstep s) hc.le]

lemma residual_compare (K : Kernel S) (hk : Proper K) (u v : S → ℝ)
    (h : ∀ s, residual K u s ≤ residual K v s) : ∀ s, u s ≤ v s := by
  intro s
  apply sub_nonpos.mp
  apply maximum_principle K hk (u-v) _ s
  intro t
  have hb : residual K (u-v) t ≤ 0 := by rw [map_sub, Pi.sub_apply]; exact sub_nonpos.mpr (h t)
  exact sub_nonpos.mp hb

lemma res_bijective (K : Kernel S) (hk : Proper K) : Function.Bijective (residual K) := by
  have hi : Function.Injective (residual K) := by
    intro u v e
    funext s
    exact le_antisymm (residual_compare _ hk u v (fun _ => by rw [e]) s)
      (residual_compare _ hk v u (fun _ => by rw [e]) s)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

def solve {K : Kernel S} (hk : Proper K) : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
  (LinearEquiv.ofBijective (residual K) (res_bijective K hk)).symm

lemma solve_eq {K : Kernel S} (hk : Proper K) (r : S → ℝ) :
    residual K (solve hk r) = r := (solve hk).symm_apply_apply r

lemma solve_unique {K : Kernel S} (hk : Proper K) (v : S → ℝ) :
    solve hk (residual K v) = v := (solve hk).apply_symm_apply v

lemma solve_le {K : Kernel S} (hk : Proper K) (u v : S → ℝ) (h : ∀ s, u s ≤ v s) :
    ∀ s, solve hk u s ≤ solve hk v s :=
  residual_compare K hk _ _ (by simpa only [solve_eq] using h)

def occupation {K : Kernel S} (hk : Proper K) (o s : S) : ℝ :=
  solve hk (fun t => if s = t then 1 else 0) o

lemma occ_nonneg {K : Kernel S} (hk : Proper K) (o s : S) : 0 ≤ occupation hk o s := by
  have h := solve_le hk 0 (fun t => if s = t then 1 else 0)
    (fun t => by simp only [Pi.zero_apply]; split <;> norm_num) o
  rw [map_zero] at h
  exact h

def occupation_formula_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K : Kernel S} (hk : Proper K) (o : S) (r : S → ℝ),
    solve hk r o = ∑ s, occupation hk o s * r s

theorem occupation_formula : occupation_formula_stmt := by
  intro S _ K hk o r
  have e : r = ∑ s, r s • (fun t => if s = t then (1 : ℝ) else 0) := by
    funext t
    simp [sum_apply]
  calc
    solve hk r o = solve hk (∑ s, r s • (fun t => if s = t then (1 : ℝ) else 0)) o :=
      congrArg (fun u => solve hk u o) e
    _ = _ := by
      rw [map_sum, sum_apply]
      exact sum_congr rfl fun s _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
end Solve

section Resolvent
variable {S : Type} [Fintype S] {K K' : Kernel S}

def balance_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K : Kernel S} (hk : Proper K) (o t : S),
    occupation hk o t = (if t = o then 1 else 0) + ∑ s, occupation hk o s * K s t

theorem balance : balance_stmt := by
  intro S _ K hk o t
  let v : S → ℝ := fun i => if t = i then 1 else 0
  have h := occupation_formula hk o (residual K v)
  rw [solve_unique] at h
  simp only [residual_apply, v, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    if_true, mul_sub, sum_sub_distrib] at h
  linarith

def response_change_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K K' : Kernel S} (h : Proper K) (h' : Proper K')
    (o : S) (r r' : S → ℝ),
    solve h' r' o - solve h r o =
      ∑ s, occupation h' o s * (r' s + ∑ t, K' s t * solve h r t - solve h r s)

theorem response_change : response_change_stmt := by
  intro S _ K K' h h' o r r'
  have v := occupation_formula h' o (r' - residual K' (solve h r))
  rw [map_sub, solve_unique, Pi.sub_apply] at v
  apply v.trans
  apply sum_congr rfl
  intro s _
  rw [Pi.sub_apply, residual_apply]
  ring

def balance_transport_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K L : Kernel S} (h : Proper K) (hl : Proper L)
    (o j : S), occupation hl o j - occupation h o j =
    ∑ s, occupation hl o s * ∑ t, (L s t - K s t) * occupation h t j

theorem balance_transport : balance_transport_stmt := by
  intro S _ K L h hl o j
  let r : S → ℝ := fun t => if j = t then 1 else 0
  apply (response_change h hl o r r).trans
  apply sum_congr rfl
  intro s _
  have hh := congrFun (solve_eq h r) s
  rw [residual_apply] at hh
  simp only [occupation, sub_mul, sum_sub_distrib]
  change _ = occupation hl o s *
    ((∑ t, L s t * solve h r t) - ∑ t, K s t * solve h r t)
  apply congrArg (fun z : ℝ => occupation hl o s * z)
  linarith

def budget_bound_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K : Kernel S} (hk : Proper K) (b : S → ℝ),
    (∀ s, 1 + ∑ t, K s t * b t ≤ b s) → ∀ s, ∑ t, occupation hk s t ≤ b s

theorem budget_bound : budget_bound_stmt := by
  intro S _ K hk b hb s
  have le : ∀ i, residual K (solve hk (fun _ => 1)) i ≤ residual K b i := by
    intro i
    rw [solve_eq, residual_apply]
    linarith [hb i]
  have h := residual_compare _ hk _ _ le s
  rw [occupation_formula] at h
  simpa only [mul_one] using h

lemma occ_upper (hk : Proper K) {C : ℝ}
    (h : ∀ s, ∑ t, occupation hk s t ≤ C) (i j : S) : occupation hk i j ≤ C :=
  (single_le_sum (f := occupation hk i) (fun t _ => occ_nonneg hk i t)
    (mem_univ j)).trans (h i)

def occupation_continuity_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K L : Kernel S} (h : Proper K) (hl : Proper L)
    (B η : ℝ), 0 ≤ B → 0 ≤ η →
    (∀ s, ∑ t, occupation h s t ≤ B) → (∀ s, ∑ t, occupation hl s t ≤ B) →
    (∀ s, ∑ t, |L s t - K s t| ≤ η) →
    ∀ o j, |occupation hl o j - occupation h o j| ≤ η * B ^ 2

theorem occupation_continuity : occupation_continuity_stmt := by
  intro S _ K L h hl B η hb he h1 h2 hd o j
  rw [balance_transport]
  have hr : ∀ s, |∑ t, (L s t - K s t) * occupation h t j| ≤ η * B := by
    intro s
    calc
      _ ≤ ∑ t, |(L s t - K s t) * occupation h t j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, |L s t - K s t| * B := by
        apply sum_le_sum
        intro t _
        rw [abs_mul, abs_of_nonneg (occ_nonneg h t j)]
        exact mul_le_mul_of_nonneg_left (occ_upper h h1 _ _) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hd s) hb
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ s, occupation hl o s * (η * B) := by
      apply sum_le_sum
      intro s _
      rw [abs_mul, abs_of_nonneg (occ_nonneg hl o s)]
      exact mul_le_mul_of_nonneg_left (hr s) (occ_nonneg hl o s)
    _ ≤ B * (η * B) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h2 o) (mul_nonneg he hb)
    _ = _ := by ring

def response_upper_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K K' : Kernel S} (h : Proper K) (h' : Proper K')
    (o : S) (r r' : S → ℝ),
    (∀ s, r' s + ∑ t, K' s t * solve h r t ≤ solve h r s) →
    solve h' r' o ≤ solve h r o

theorem response_upper : response_upper_stmt := by
  intro S _ K K' h h' o r r' he
  apply sub_nonpos.mp
  rw [response_change]
  exact sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (occ_nonneg h' o s)
    (sub_nonpos.mpr (he s))
end Resolvent

section Support
variable {S A : Type} [Fintype S] [Fintype A]

def cut (P : Kernel S) (o : S) : Kernel S :=
  fun s t => if t = o then 0 else P s t

def ClosedOnlyFull (P : Kernel S) : Prop :=
  ∀ U : Finset S, U.Nonempty → U ≠ univ → ∃ s ∈ U, ∑ t ∈ U, P s t < 1

def exitMass (P : Kernel S) (d : S → ℝ) :=
  ∑ s, d s * (1 - ∑ t, P s t)

def mix_nesting_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : Table S A)
    (x : S → A → ℝ), NoTrap P → (∀ s a, 0 ≤ x s a) → (∀ s, ∑ a, x s a = 1) →
    ClosedOnlyFull (mixed P x)

theorem mix_nesting : mix_nesting_stmt := by
  intro S A _ _ _ P x h hp hsum U hu hu'
  obtain ⟨s,hs,hleak⟩ := h U hu hu'
  refine ⟨s,hs,?_⟩
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun j => ∑ t ∈ U, P.p s j t) univ_nonempty
  apply lt_of_le_of_lt _ (hleak a)
  simp only [mixed]
  rw [sum_comm]
  calc
    _ ≤ ∑ j, x s j * (∑ t ∈ U, P.p s a t) := by
      apply sum_le_sum
      intro j hj
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ha j hj) (hp s j)
    _ = _ := by rw [← sum_mul, hsum, one_mul]

lemma positive_anchor {P : Kernel S} {o : S} (h : Proper (cut P o)) :
    occupation h o o = 1 := by rw [balance]; simp [cut]

def occupied_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (P : Kernel S) (o : S) (hk : Proper (cut P o)),
    (∀ s t, 0 ≤ P s t) → (∀ s, ∑ t, P s t ≤ 1) → ClosedOnlyFull P →
    exitMass P (occupation hk o) = 0 →
    (∀ s, 0 < occupation hk o s) ∧ (∀ s, ∑ t, P s t = 1)

theorem occupied : occupied_stmt := by
  intro S _ P o hk hn hm he hex
  let d := occupation hk o
  have hd : ∀ s, 0 ≤ d s := occ_nonneg hk o
  have hr : ∀ s, 0 < d s → ∑ t, P s t = 1 := by
    intro s hs
    have hx : d s * (1 - ∑ t, P s t) ≤ exitMass P d :=
      single_le_sum (f := fun i => d i * (1 - ∑ t, P i t))
        (fun i _ => mul_nonneg (hd i) (sub_nonneg.mpr (hm i))) (mem_univ s)
    have h0 : exitMass P d = 0 := hex
    by_contra hn'
    exact (not_le_of_gt (mul_pos hs (sub_pos.mpr (lt_of_le_of_ne (hm s) hn'))))
      (hx.trans h0.le)
  let U := univ.filter fun s => 0 < d s
  have hu : ∀ s, s ∈ U ↔ 0 < d s := by intro s; simp [U]
  have ho : o ∈ U := (hu o).mpr (by change 0 < occupation hk o o; rw [positive_anchor]; norm_num)
  have hall : U = univ := by
    by_contra hne
    obtain ⟨s,hs,hrow⟩ := he U ⟨o,ho⟩ hne
    have eq : ∑ t ∈ U, P s t = ∑ t, P s t := by
      apply sum_subset (subset_univ _)
      intro t _ ht
      have hne' : t ≠ o := fun e => ht (e.symm ▸ ho)
      have hz : d t = 0 := le_antisymm (le_of_not_gt (fun h => ht ((hu t).mpr h))) (hd t)
      have hb := balance hk o t
      rw [if_neg hne', zero_add] at hb
      have hle : d s * cut P o s t ≤ d t := by
        refine le_trans ?_ hb.ge
        exact single_le_sum (f := fun i => d i * cut P o i t)
          (fun i _ => mul_nonneg (hd i) (hk.1 i t)) (mem_univ s)
      simp only [cut, if_neg hne', hz] at hle
      exact le_antisymm (le_of_not_gt (fun h =>
        (not_le_of_gt (mul_pos ((hu s).mp hs) h)) hle)) (hn s t)
    rw [eq, hr s ((hu s).mp hs)] at hrow
    exact (lt_irrefl _ hrow)
  have allpos : ∀ s, 0 < d s := fun s => (hu s).mp (by rw [hall]; exact mem_univ _)
  exact ⟨allpos, fun s => hr s (allpos s)⟩

def full_visit_stmt : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : Table S A) (o : S)
    (x : S → A → ℝ), NoTrap P → (∀ s a, 0 ≤ x s a) → (∀ s, ∑ a, x s a = 1) →
    ∃ hk : Proper (cut (mixed P x) o), exitMass (mixed P x) (occupation hk o) = 0 →
    (∀ s, 0 < occupation hk o s) ∧ ∀ s, ∑ t, mixed P x s t = 1

theorem full_visit : full_visit_stmt := by
  intro S A _ _ _ P o x h hx hs
  letI : Nonempty S := ⟨o⟩
  have eq : cut (mixed P x) o = mixed (stopped P o) x := by
    funext s t
    by_cases ht : t = o <;> simp [cut, mixed, stopped, ht]
  have hk : Proper (cut (mixed P x) o) := by
    rw [eq]
    exact mixed_proper _ x (stop_transient P o h) hx hs
  refine ⟨hk, occupied _ _ _ ?_ ?_ (mix_nesting P x h hx hs)⟩
  · exact fun s t => sum_nonneg fun a _ => mul_nonneg (hx s a) (P.nonneg s a t)
  · intro s
    unfold mixed
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) (hs s).le
    intro a _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (hx s a) (P.mass s a)

def deterministic_unique_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (f g : S → S) (s : S),
    Function.Bijective f → Function.Bijective g → (∀ t, t ≠ s → f t = g t) → f = g

theorem deterministic_unique : deterministic_unique_stmt := by
  intro S _ f g s hf hg he
  funext t
  by_cases ht : t = s
  · subst t
    obtain ⟨i,hi⟩ := hg.2 (f s)
    by_cases h : i = s
    · rw [h] at hi
      exact hi.symm
    · have c := hf.1 ((he i h).trans hi)
      exact (h c).elim
  exact he t ht
end Support

section Comparison
variable {S : Type} [Fintype S]

/-- A local price loss and a change of visit weight. The nonnegative
hazard p pays for the part of the transport error proportional to p. -/
def visit_error_stmt : Prop :=
  ∀ (p w v k y b δ C D Δ m : ℝ),
    0 ≤ p → m ≤ w → 0 ≤ m → 0 ≤ b → 0 ≤ C → 0 ≤ D → 0 ≤ Δ →
    2 * C * b ≤ Δ → 2 * D * C * (b + δ^2) ≤ Δ * m →
    |w-v| ≤ D * (b + δ^2) → |k| ≤ C * (p + b) →
    k ≤ y - Δ * p + C * b * p + C * (b^2 + δ^4) →
    v*k ≤ w*y + (w*C + 2*D*C) * (b^2 + δ^4)

theorem visit_error : visit_error_stmt := by
  intro p w v k y b δ C D Δ m hp hm hm0 hb hc hd ha h1 h2 dis hk h
  have hw := hm0.trans hm
  have ht : (v-w)*k ≤ D*(b+δ^2)*(C*(p+b)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul dis hk (abs_nonneg _) (by positivity)
  have i : D*C*(b+δ^2)*p ≤ Δ*w*p/2 := by
    have hf : 2 * D * C * (b + δ^2) ≤ Δ * w :=
      h2.trans (mul_le_mul_of_nonneg_left hm ha)
    linarith [mul_le_mul_of_nonneg_right hf hp]
  have j : w*(C*b*p) ≤ Δ*w*p/2 := by
    linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hw hp)]
  have q : (b+δ^2)*b ≤ 2*(b^2+δ^4) := by
    nlinarith [sq_nonneg (b-δ^2), sq_nonneg (δ^2)]
  have r := mul_le_mul_of_nonneg_left q (mul_nonneg hd hc)
  linarith [mul_le_mul_of_nonneg_left h hw]

/-- Explicit bound in (10) from row comparisons and a matrix perturbation.
Here p is set to zero on rows with a designated menu. -/
def comparison_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K L : Kernel S} (h : Proper K) (hl : Proper L)
    (o : S) (p k y : S → ℝ) (b δ C B Δ m : ℝ),
    0 ≤ b → 0 ≤ C → 0 ≤ B → 0 ≤ Δ → 0 ≤ m →
    2*C*b ≤ Δ → 2*(C*B^2)*C*(b + δ^2) ≤ Δ*m →
    (∀ s, ∑ t, occupation h s t ≤ B) → (∀ s, ∑ t, occupation hl s t ≤ B) →
    (∀ s, m ≤ occupation h o s) →
    (∀ s, ∑ t, |L s t - K s t| ≤ C*(b+δ^2)) →
    (∀ s, 0 ≤ p s) → (∀ s, |k s| ≤ C * (p s + b)) →
    (∀ s, k s ≤ y s - Δ * p s + C * b * p s + C * (b^2 + δ^4)) →
    0 ≤ solve hl k o →
    -(B*C + Fintype.card S * (2 * (C*B^2) * C)) * (b^2 + δ^4) ≤ solve h y o

theorem comparison : comparison_stmt := by
  intro S _ K L h hl o p k y b δ C B Δ m hb hc hB hd hm h1 h2 hw hv hw0 hp hk hn he hf
  let D := C*B^2
  have gap := occupation_continuity h hl B (C*(b+δ^2)) hB (by positivity) hw hv hp
  have diff : ∀ s, |occupation h o s - occupation hl o s| ≤ D*(b+δ^2) := by
    intro s
    rw [abs_sub_comm]
    refine (gap o s).trans ?_
    unfold D
    exact le_of_eq (by ring)
  have j : ∀ s, occupation hl o s * k s ≤ occupation h o s * y s +
      (occupation h o s*C + 2*D*C) * (b^2 + δ^4) :=
    fun s => visit_error _ _ _ _ _ b δ C D Δ m (hk s) (hw0 s) hm hb hc
      (by unfold D; positivity) hd h1 h2 (diff s) (hn s) (he s)
  have eq := sum_le_sum (s := univ) (fun s _ => j s)
  rw [← occupation_formula, sum_add_distrib, ← occupation_formula, ← sum_mul,
    sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, card_univ] at eq
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hw o) hc) (show 0 ≤ b^2 + δ^4 by positivity)
  unfold D at eq
  linarith

def controlled_comparison_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {K L : Kernel S} (h : Proper K) (hl : Proper L)
    (o : S) (r y hazard test : S → ℝ) (score err θ z D e : ℝ),
    -err ≤ solve hl y o →
    (∀ s, y s + (z-D)*hazard s + (∑ t, L s t * solve h (fun i => r i + θ * test i) t)
      ≤ solve h (fun i => r i + θ * test i) s) →
    (∑ s, occupation h o s * test s) = -(e^2) → score = solve h r o →
    θ * e^2 + (z-D)*solve hl hazard o - err ≤ score

theorem controlled_comparison : controlled_comparison_stmt := by
  intro S _ K L h hl o r y hazard test score err θ z D e he hr ht hs
  let u := fun i => r i + θ * test i
  let v := fun i => y i + (z-D)*hazard i
  have hu : solve h u o = score - θ * e^2 := by
    rw [hs, occupation_formula, occupation_formula h o r]
    unfold u
    simp only [mul_add, sum_add_distrib]
    congr 1
    have a : ∑ s, occupation h o s * (θ * test s) = θ * ∑ s, occupation h o s * test s :=
      by rw [mul_sum]; exact sum_congr rfl fun s _ => mul_left_comm _ _ _
    rw [a, ht]
    ring
  have hv : solve hl v o = solve hl y o + (z-D)*solve hl hazard o := by
    change solve hl (y + (z-D) • hazard) o = _
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [response_upper h hl o u v hr]

def finite_comparison_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {X K L : Kernel S} (hx : Proper X) (h : Proper K)
    (hl : Proper L) (o : S) (p k y hazard r test : S → ℝ) (θ e δ C B Δ m z D : ℝ),
    0 ≤ θ → 0 ≤ e → 0 ≤ C → 0 ≤ B → 0 ≤ Δ → 0 ≤ m →
    2*C*(θ*e) ≤ Δ → 2*(C*B^2)*C*(θ*e + δ^2) ≤ Δ*m →
    (∀ s, ∑ t, occupation h s t ≤ B) → (∀ s, ∑ t, occupation hl s t ≤ B) →
    (∀ s, m ≤ occupation h o s) →
    (∀ s, ∑ t, |L s t - K s t| ≤ C*(θ*e+δ^2)) →
    (∀ s, 0 ≤ p s) → (∀ s, |k s| ≤ C * (p s + θ*e)) →
    (∀ s, k s ≤ y s - Δ * p s + C * (θ*e) * p s + C * ((θ*e)^2 + δ^4)) →
    0 ≤ solve hl k o →
    (∀ s, y s + (z-D)*hazard s + (∑ t, K s t * solve hx (fun i => r i + θ * test i) t)
      ≤ solve hx (fun i => r i + θ * test i) s) →
    (∑ s, occupation hx o s * test s) = -(e^2) →
    let M := B*C + Fintype.card S * (2 * (C*B^2) * C)
    (θ-M*θ^2)*e^2 + (z-D)*solve h hazard o - M*δ^4 ≤ solve hx r o

theorem finite_comparison : finite_comparison_stmt := by
  intro S _ X K L hx h hl o p k y hazard r test θ e δ C B Δ m z D
    ht he hc hB hd hm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 M
  have alt := comparison h hl o p k y (θ*e) δ C B Δ m (mul_nonneg ht he)
    hc hB hd hm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have raw := controlled_comparison hx h o r y hazard test _ (M*((θ*e)^2+δ^4))
    θ z D e (by rw [← neg_mul]; exact alt) h11 h12 rfl
  linarith
end Comparison

section Rows
/-- For a focal player with two opponents, group each opponent's
alternative draws by conditioning on a departure. -/
def rectangle (u v a b c d : ℝ) : ℝ :=
  (1-u)*(1-v)*a+u*(1-v)*b+(1-u)*v*c+u*v*d

def rectangle_linear_stmt : Prop :=
  ∀ u v a b c d : ℝ, 0 ≤ u → 0 ≤ v → |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 →
    |rectangle u v a b c d - (a + u*(b-a) + v*(c-a))| ≤ 4*u*v

theorem rectangle_linear : rectangle_linear_stmt := by
  intro u v a b c d hu hv ha hb hc hd
  have e : rectangle u v a b c d - (a + u*(b-a) + v*(c-a)) =
      u*v*(a-b-c+d) := by unfold rectangle; ring
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg hu hv)]
  have h : |a-b-c+d| ≤ 4 := by
    rw [abs_le] at *
    constructor <;> linarith
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hu hv)]

def rectangle_move_stmt : Prop :=
  ∀ u v a b c d : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 →
    |rectangle u v a b c d - a| ≤ 2*(u+v)

theorem rectangle_move : rectangle_move_stmt := by
  intro u v a b c d hu hu1 hv hv1 ha hb hc hd
  have e : rectangle u v a b c d - a =
      u*(1-v)*(b-a)+(1-u)*v*(c-a)+u*v*(d-a) := by unfold rectangle; ring
  have hl : ∀ x : ℝ, |x| ≤ 1 → |x-a| ≤ 2 := by
    intro x hx
    rw [abs_le] at hx ha ⊢
    constructor <;> linarith
  have huv := mul_nonneg hu hv
  have t := mul_nonneg hu (sub_nonneg.mpr hv1)
  have s := mul_nonneg (sub_nonneg.mpr hu1) hv
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add_right (abs_add_le _ _) _) ?_
  rw [abs_mul, abs_mul ((1-u)*v), abs_mul (u*v), abs_of_nonneg t, abs_of_nonneg s,
    abs_of_nonneg huv]
  linarith [mul_le_mul_of_nonneg_left (hl b hb) t,
    mul_le_mul_of_nonneg_left (hl c hc) s, mul_le_mul_of_nonneg_left (hl d hd) huv]

/-- Score change at an ordinary row. T dominates both departure
probabilities and the coefficient of the live perturbation. -/
def ordinary_row_stmt : Prop :=
  ∀ u v t T a b c d f g w w' p z Δ : ℝ,
    0 ≤ u → u ≤ T → 0 ≤ v → v ≤ T → 0 ≤ t → t ≤ T →
    |a| ≤ p → p ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 →
    a ≤ z - Δ*p → b ≤ f → c ≤ g → w' ≤ w + 4*T →
    rectangle u v a b c d + t*w' ≤
      z + u*f + v*g + t*w - Δ*p + 2*T*p + 8*T^2

theorem ordinary_row : ordinary_row_stmt := by
  intro u v t T a b c d f g w w' p z Δ hu huT hv hvT ht htT ha hp hb hc hd
    h0 h1 h2 h3
  have hn := hu.trans huT
  have hpos := (abs_nonneg _).trans ha
  have hl := (abs_le.mp (rectangle_linear _ _ _ _ _ _ hu hv (ha.trans hp) hb hc hd)).2
  have hA := (abs_le.mp ha).1
  have hvp := mul_le_mul_of_nonneg_right hvT hpos
  have hup := mul_le_mul_of_nonneg_right huT hpos
  linarith [mul_le_mul_of_nonneg_left hA hu, mul_le_mul_of_nonneg_left hA hv,
    mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hv,
    mul_le_mul_of_nonneg_left h3 ht, mul_le_mul huT hvT hv hn,
    mul_le_mul_of_nonneg_right htT hn]

def priced_row_stmt : Prop :=
  ∀ u v t T b c d f g w w' best : ℝ,
    0 ≤ u → u ≤ T → 0 ≤ v → v ≤ T → 0 ≤ t → t ≤ T →
    |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 → b ≤ f → c ≤ g →
    t*w+u*f+v*g ≤ t*best → w' ≤ w+4*T →
    rectangle u v 0 b c d + t*w' ≤ t*best + 8*T^2

theorem priced_row : priced_row_stmt := by
  intro u v t T b c d f g w w' best hu huT hv hvT ht htT hb hc hd hf hg hp hw
  have h := ordinary_row u v t T 0 b c d f g w w' 0 0 0 hu huT hv hvT ht htT
    (by norm_num) zero_le_one hb hc hd (by norm_num) hf hg hw
  linarith

def active_row_stmt : Prop :=
  ∀ u v t δ b c d w w' : ℝ,
    0 ≤ u → u ≤ δ^2 → 0 ≤ v → v ≤ δ^2 → 0 ≤ t →
    0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → |d| ≤ 1 →
    w - 4*δ^2 ≤ w' →
    t*w-6*δ^4-2*t^2 ≤ rectangle u v 0 b c d + t*w'

theorem active_row : active_row_stmt := by
  intro u v t δ b c d w w' hu huT hv hvT ht hb hb1 hc hc1 hd h
  have hl := (abs_le.mp (rectangle_linear u v 0 b c d hu hv (by norm_num)
    (by rwa [abs_of_nonneg hb]) (by rwa [abs_of_nonneg hc]) hd)).1
  linarith [mul_nonneg hu hb, mul_nonneg hv hc,
    mul_le_mul huT hvT hv (sq_nonneg δ), mul_le_mul_of_nonneg_left h ht,
    sq_nonneg (t-δ^2)]

def simultaneous_floor_stmt : Prop :=
  ∀ u v a b r p : ℝ, 0 < u → u < 1 → 0 < v → v < 1 →
    a ≤ 0 → b ≤ 0 → 0 < p →
    0 ≤ rectangle u v 0 a b (p*r) → 0 ≤ r

theorem simultaneous_floor : simultaneous_floor_stmt := by
  intro u v a b r p hu h1 hv h2 ha hb hp hr
  by_contra! hn
  unfold rectangle at hr
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu.le (sub_nonneg.mpr h2.le)) ha,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr h1.le) hv.le) hb,
    mul_neg_of_pos_of_neg (mul_pos hu hv) (mul_neg_of_pos_of_neg hp hn)]
end Rows

section Menu
variable {A R : Type} [Fintype A] [Fintype R]

def mean (x f : A → ℝ) := ∑ i, x i * f i

def Law (x : A → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def dual_menu_stmt : Prop :=
  ∀ {A R : Type} [Fintype A] [Fintype R] (x target g : A → ℝ) (f : R → A → ℝ)
    (price : R → ℝ), Law x → (∀ r, 0 ≤ price r) →
    (∀ r, 0 ≤ mean x (f r)) →
    (∀ a, g a + ∑ r, price r * f r a ≤ mean target g) → mean x g ≤ mean target g

theorem dual_menu : dual_menu_stmt := by
  intro A R _ _ x target g f price hx hp hf hd
  have u := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hd i) (hx.1 i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hx.2, one_mul] at u
  have w : 0 ≤ ∑ i, x i * ∑ r, price r * f r i := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_nonneg
    intro r _
    have h := mul_nonneg (hp r) (hf r)
    unfold mean at h
    rw [mul_sum] at h
    convert h using 1
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  exact le_trans (le_add_of_nonneg_right w) u

def shortfall (f : R → ℝ) (r : R) := max 0 (-f r)

def shortfall_identity_stmt : Prop :=
  ∀ {R : Type} [Fintype R] (f : R → ℝ),
    ∑ r, shortfall f r * f r = -∑ r, shortfall f r ^ 2

theorem shortfall_identity : shortfall_identity_stmt := by
  intro R _ f
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro r _
  unfold shortfall
  by_cases h : 0 ≤ -f r
  · rw [max_eq_right h]; ring
  · rw [max_eq_left (le_of_not_ge h)]; ring

def weighted_tests_stmt : Prop :=
  ∀ {S R : Type} [Fintype S] [Fintype R] (d : S → ℝ) (g : R → S → ℝ),
    let f := fun r => ∑ s, d s * g r s
    ∑ s, d s * (∑ r, shortfall f r * g r s) = -∑ r, shortfall f r ^ 2

theorem weighted_tests : weighted_tests_stmt := by
  intro S R _ _ d g f
  rw [← shortfall_identity]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  change _ = shortfall f r * (∑ s, d s * g r s)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def correction (x target k : A → ℝ) (α : ℝ) (a : A) :=
  k a + α*(target a - x a - mean x (fun i => target i - x i))

def centered_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (x t k : A → ℝ) (α : ℝ), Law x →
    mean x (correction x t k α) = mean x k

theorem centered : centered_stmt := by
  intro A _ x t k α hx
  unfold mean correction
  rw [show (∑ i, x i * (k i + α*(t i - x i - mean x (fun j => t j - x j)))) =
      (∑ i, x i * k i) + α * ((∑ i, x i * (t i - x i)) -
        (∑ i, x i) * mean x (fun j => t j - x j)) from ?_]
  · rw [hx.2, one_mul]
    simp [mean]
  · rw [sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

def menu_selection_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (x t k : A → ℝ) (α v : ℝ), Law t →
    (∀ a, correction x t k α a ≤ v) →
    mean t k + α * (∑ a, (t a - x a)^2) ≤ v

theorem menu_selection : menu_selection_stmt := by
  intro A _ x t k α v ht hv
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hv i) (ht.1 i)
  rw [← sum_mul, ht.2, one_mul] at h
  apply le_trans _ h
  apply le_of_eq
  have he : (∑ i, t i * mean x (fun j => t j - x j)) =
      ∑ i, x i * (t i - x i) := by rw [← sum_mul, ht.2, one_mul]; rfl
  have u : (∑ i, t i * correction x t k α i) =
      mean t k + α * ((∑ i, t i * (t i - x i)) -
        ∑ i, t i * mean x (fun j => t j - x j)) := by
    unfold correction mean
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [u, he, ← sum_sub_distrib]
  congr 2
  exact sum_congr rfl fun i _ => by ring

def unique_split_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (x t : A → ℝ) (α v : ℝ), 0 < α → Law t →
    (∀ a, correction x t (fun _ => v) α a ≤ v) → x = t

theorem unique_split : unique_split_stmt := by
  intro A _ x t α v hp ht h
  have m := menu_selection _ _ _ _ _ ht h
  have e : mean t (fun _ => v) = v := by unfold mean; rw [← sum_mul, ht.2, one_mul]
  rw [e] at m
  funext a
  by_contra hn
  have q : 0 < (t a - x a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn))
  have r := single_le_sum (f := fun j => (t j - x j)^2)
    (fun i _ => sq_nonneg _) (mem_univ a)
  linarith [mul_pos hp (lt_of_lt_of_le q r)]
end Menu

section Floors
/-- A strictly negative normalized floor obstruction bounds the hazard
as soon as the comparison is available for every binding player. -/
def fourth_order_stmt : Prop :=
  ∀ {I : Type} (q ε δ M θ : ℝ) (score err gap alt : I → ℝ),
    0 ≤ q → 0 < ε → 0 ≤ M → 0 ≤ θ → M*θ ≤ 1/2 →
    (∀ i, 0 ≤ gap i) → (∀ i, 0 ≤ alt i) →
    (∀ i, (θ-M*θ^2)*(err i)^2 + gap i*alt i - M*δ^4 ≤ score i) →
    (0 < q → ∃ i, score i ≤ -ε*q) → ε*q ≤ M*δ^4

theorem fourth_order : fourth_order_stmt := by
  intro I q ε δ M θ score err gap alt hq _ hm ht hc hg ha he hbad
  rcases hq.eq_or_lt with z|hp
  · rw [← z, mul_zero]; positivity
  obtain ⟨i,hi⟩ := hbad hp
  have h : 0 ≤ θ-M*θ^2 := by nlinarith [mul_le_mul_of_nonneg_right hc ht]
  linarith [he i, mul_nonneg (hg i) (ha i), mul_nonneg h (sq_nonneg (err i))]

def binding_shortfall_stmt : Prop :=
  ∀ (δ M A e q k : ℝ), 0 < δ → M*δ ≤ 1/2 → q ≤ A*δ^4 → k ≤ 2*q →
    (δ-M*δ^2)*e^2-M*δ^4 ≤ k → e^2 ≤ (4*A+2*M)*δ^3

theorem binding_shortfall : binding_shortfall_stmt := by
  intro δ M A e q k hd hm hq hk he
  have h : δ/2 ≤ δ-M*δ^2 := by linarith [mul_le_mul_of_nonneg_right hm hd.le]
  apply le_of_mul_le_mul_left _ hd
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg e)]

def positive_alternative_stmt : Prop :=
  ∀ (δ M A e q k a c : ℝ), 0 < δ → M*δ ≤ 1/2 → q ≤ A*δ^4 → k ≤ 2*q →
    0 < c → c ≤ e → (M+2*A)*δ^3 ≤ c^2/4 →
    (δ-M*δ^2)*e^2-2*a-M*δ^4 ≤ k → δ*c^2/8 ≤ a

theorem positive_alternative : positive_alternative_stmt := by
  intro δ M A e q k a c hd hm hq hk hc he hs hu
  have h : δ/2 ≤ δ-M*δ^2 := by linarith [mul_le_mul_of_nonneg_right hm hd.le]
  have hr := mul_le_mul h (pow_le_pow_left₀ hc.le he 2) (sq_nonneg c) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hs hd.le]

def current_terms_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (d f : S → ℝ) (e : ℝ),
    (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ f i) →
    (∑ i, d i * f i) ≤ e → ∀ i, d i * f i ≤ e

theorem current_terms : current_terms_stmt := by
  intro S _ d f e hd hf he i
  exact (single_le_sum (f := fun i => d i * f i)
    (fun j _ => mul_nonneg (hd j) (hf j)) (mem_univ i)).trans he

def injected_hazard_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p r d v : S → ℝ) (δ c : ℝ),
    0 ≤ δ → δ ≤ 1 → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ r i) →
    (∀ i, 0 ≤ v i) → (∀ i, c * d i ≤ v i) →
    δ*c*(∑ i, d i * r i) ≤ ∑ i, v i*((1-δ)*p i + δ*r i)

theorem injected_hazard : injected_hazard_stmt := by
  intro S _ p r d v δ c hd hu hp hr hv hc
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (hc i) (mul_nonneg hd (hr i))
  linarith [mul_nonneg (hv i) (mul_nonneg (sub_nonneg.mpr hu) (hp i))]

def injected_score_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p k f d v : S → ℝ) (δ C e : ℝ),
    0 ≤ e → 0 ≤ δ → δ ≤ 1 → 0 ≤ C →
    (∀ i, 0 ≤ p i) → (∀ i, -p i ≤ k i) → (∀ i, -e ≤ d i * f i) →
    (∀ i, 0 ≤ v i) → (∀ i, v i ≤ C*d i) →
    -C*((∑ i, d i*p i)+Fintype.card S*δ*e) ≤
      ∑ i, v i*((1-δ)*k i + δ*f i)

theorem injected_score : injected_score_stmt := by
  intro S _ p k f d v δ C e h0 hd hu hc hp hk hf hv hvd
  have h : ∀ i, -C*(d i*p i+δ*e) ≤ v i*((1-δ)*k i + δ*f i) := by
    intro i
    have q : -C*e ≤ v i*f i := by
      by_cases h : f i ≤ 0
      · linarith [mul_le_mul_of_nonpos_right (hvd i) h,
          mul_le_mul_of_nonneg_left (hf i) hc]
      · linarith [mul_nonneg hc h0, mul_nonneg (hv i) (le_of_not_ge h)]
    have a := mul_le_mul_of_nonneg_right (hvd i) (hp i)
    have b := mul_le_mul_of_nonneg_left (hk i) (mul_nonneg (hv i) (sub_nonneg.mpr hu))
    linarith [mul_le_mul_of_nonneg_left q hd, mul_nonneg (mul_nonneg (hv i) hd) (hp i)]
  have t := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_assoc] at t
  exact t

/-- No limiting argument is needed for the last exclusion. For a
fourth-order original hazard and squared errors of order three, the
adverse receipt cannot balance a second-order injected hazard. -/
def floor_exclusion_stmt : Prop :=
  ∀ δ A B C d m q k e : ℝ,
    0 < δ → 0 ≤ A → 0 ≤ C → 0 < d → 0 < m →
    e^2 ≤ B*δ^3 → d*δ^2 ≤ q →
    -A*δ^4-C*δ*e ≤ k →
    2*A*δ^2 ≤ m*d → 4*C^2*B*δ < (m*d)^2 → -m*q < k

theorem floor_exclusion : floor_exclusion_stmt := by
  intro δ A B C d m q k e hd _ _ hp hm he hq hk hs ht
  have t : 2*C*e < m*d*δ := by
    have h : (2*C*e)^2 < (m*d*δ)^2 := by
      linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (2*C)),
        mul_lt_mul_of_pos_right ht (pow_pos hd 2)]
    by_contra! hn
    exact (not_le_of_gt h) (pow_le_pow_left₀ (by positivity) hn 2)
  linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg δ),
    mul_lt_mul_of_pos_left t hd, mul_le_mul_of_nonneg_left hq hm.le]

def label_tests_stmt : Prop :=
  ∀ (e M η : ℝ), 0 ≤ M → 0 < η →
    (∀ δ : ℝ, 0 < δ → δ < η → δ * e^2 ≤ M*(δ^2 * e^2 + δ^4)) → e = 0

theorem label_tests : label_tests_stmt := by
  intro e M η hm hη h
  by_contra hn
  have he := sq_pos_of_ne_zero hn
  let δ := min (min (1/2 : ℝ) (η/2)) (e^2 / ((2*M+1)*(e^2+1)))
  have hp : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hu : δ ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have heη : δ ≤ η/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hk : δ*((2*M+1)*(e^2+1)) ≤ e^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hm' := h δ hp (by linarith)
  have hsmall : δ^2 ≤ 1 := by nlinarith
  have t : e^2 ≤ M*δ*(e^2+1) := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hm (sq_nonneg δ))]
  linarith [mul_pos hp (show 0 < e^2+1 by positivity)]
end Floors

section Assignment

/-- Likelihood identity for finite public histories, including histories
that have zero probability under compliance. -/
def public_history_stmt : Prop :=
  ∀ {T : Type} [Fintype T] (w x y x' y' : T → ℝ),
    (∏ t, w t*x' t*y t) * (∏ t, w t*x t*y' t) =
      (∏ t, w t*x t*y t) * (∏ t, w t*x' t*y' t)

theorem public_history : public_history_stmt := by
  intro T _ w x y x' y'
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ => by ring

def bayes_leaf_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (a : I → ℝ) (j : I), (∀ i, 0 ≤ a i) →
    (∀ i, a i ≤ a j) →
    ((∑ i, a i) - a j)^2 ≤ ∑ i, ∑ k, if k = i then 0 else a i * a k

theorem bayes_leaf : bayes_leaf_stmt := by
  intro I _ a j h hm
  let s := ∑ i, a i
  have b : a j ≤ s := single_le_sum (fun i _ => h i) (mem_univ j)
  have eq : (∑ i, ∑ k, if k = i then (0 : ℝ) else a i*a k) + ∑ i, (a i)^2 = s*s := by
    rw [← sum_add_distrib]
    unfold s
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    have hc : (a i)^2 = ∑ k, if k = i then a i*a k else 0 := by simp [sq]
    rw [hc, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by split <;> simp
  have hsq : ∑ i, (a i)^2 ≤ s*a j := by
    unfold s
    rw [sum_mul]
    exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hm i) (h i)
  change (s-a j)^2 ≤ _
  linarith [mul_le_mul_of_nonneg_right b (h j)]

def bayes_bound_stmt : Prop :=
  ∀ {I T : Type} [Fintype I] [Fintype T] (p : I → ℝ) (ν : T → ℝ)
    (u : I → T → ℝ) (v : I → I → T → ℝ) (j : T → I),
    Law p → (∀ t, 0 ≤ ν t) → (∀ i t, 0 ≤ u i t) →
    (∀ i k t, 0 ≤ v i k t) → (∀ i k, ∑ t, v i k t ≤ 1) →
    (∀ i k, i ≠ k → ∀ t, u i t * u k t = ν t * v i k t) →
    (∀ t i, p i * u i t ≤ p (j t) * u (j t) t) →
    (∑ t, ((∑ i, p i * u i t) - p (j t) * u (j t) t))^2 ≤ ∑ t, ν t

theorem bayes_bound : bayes_bound_stmt := by
  intro I T _ _ p ν u v j hp hn hu hv hs hcross hj
  let a := fun t i => p i * u i t
  let b := fun t => ∑ i, ∑ k, p i * p k * v i k t
  let m := fun t => (∑ i, a t i) - a t (j t)
  have hb : ∀ t, 0 ≤ b t := fun t => sum_nonneg fun i _ =>
    sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hp.1 i) (hp.1 k)) (hv i k t)
  have hb1 : ∑ t, b t ≤ 1 := by
    unfold b
    rw [sum_comm]
    have hmax : ∑ i, ∑ k, p i * p k = 1 := by simp [← mul_sum, hp.2]
    refine le_trans (sum_le_sum ?_) hmax.le
    intro i _
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (hp.1 i) (hp.1 k)) (hs i k)
  have hm : ∀ t, (m t)^2 ≤ ν t * b t := by
    intro t
    have hnn : ∀ i, 0 ≤ a t i := fun i => mul_nonneg (hp.1 i) (hu i t)
    refine (bayes_leaf _ _ hnn (hj t)).trans ?_
    unfold b
    simp only [mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro k _
    by_cases e : k = i
    · rw [if_pos e]
      exact mul_nonneg (hn t) (mul_nonneg (mul_nonneg (hp.1 i) (hp.1 k)) (hv i k t))
    · rw [if_neg e]
      apply le_of_eq
      unfold a
      linear_combination p i * p k * hcross i k (Ne.symm e) t
  have pair : ∀ t r, 2 * m t * m r ≤ ν t * b r + ν r * b t := by
    intro t r
    have tmp : (m t * m r)^2 ≤ (ν t * b r) * (ν r * b t) := by
      rw [mul_pow]
      convert mul_le_mul (hm t) (hm r) (sq_nonneg _) (mul_nonneg (hn t) (hb t)) using 1
      ring
    by_contra! bad
    have ha : 0 ≤ ν t * b r + ν r * b t :=
      add_nonneg (mul_nonneg (hn t) (hb r)) (mul_nonneg (hn r) (hb t))
    linarith [pow_lt_pow_left₀ bad ha (show (2 : ℕ) ≠ 0 by decide),
      sq_nonneg (ν t * b r - ν r * b t)]
  have a1 : ∀ t, 2*m t*∑ r, m r ≤ ν t*(∑ r, b r) + (∑ r, ν r)*b t := by
    intro t
    rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_le_sum (fun r _ => pair t r)
  have z := sum_le_sum (s := univ) fun t _ => a1 t
  rw [← sum_mul, ← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum] at z
  change (∑ t, m t)^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left hb1 (sum_nonneg (s := univ) fun t _ => hn t)]

def rounding_stmt : Prop :=
  ∀ {I T : Type} [Fintype I] [Fintype T] (x : T → I → ℝ) (u : T → ℝ)
    (i : I) (j : T → I), (∀ t, Law (x t)) → (∀ t, 0 ≤ u t) →
    (∀ t k, x t k ≤ x t (j t)) →
    ∑ t, (if i = j t then 0 else u t) ≤ 2 * ∑ t, u t * (1 - x t i)

theorem rounding : rounding_stmt := by
  intro I T _ _ x u i j hx hu hm
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have hi : x t i ≤ 1 := (single_le_sum (fun k _ => (hx t).1 k) (mem_univ i)).trans
    (hx t).2.le
  split
  · exact mul_nonneg (by norm_num) (mul_nonneg (hu t) (sub_nonneg.mpr hi))
  · rename_i h
    have q : x t i + x t (j t) ≤ 1 := by
      have hle := sum_le_sum_of_subset_of_nonneg (f := x t)
        (subset_univ ({i,j t} : Finset I)) (fun k _ _ => (hx t).1 k)
      simpa [h, (hx t).2] using hle
    have hl : 0 ≤ 1-2*x t i := by linarith [hm t i]
    linarith [mul_nonneg (hu t) hl]
end Assignment

section Price
variable {I : Type} [Fintype I]

def mismatch (D U : I → ℝ) (b : ℝ) : ℝ :=
  (∑ i, |U i-D i|) + b

def excess (D Z : I → ℝ) (h : ℝ) : ℝ :=
  ∑ i, max 0 (Z i-D i-h)

def cost (D U Z : I → ℝ) (b h W : ℝ) :=
  mismatch D U b + W * excess D Z h

def floor_cost_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (D U Z : I → ℝ) (b h W : ℝ),
    0 ≤ b → 0 < h → 0 < W →
    cost D U Z b h W ≤ W*h/2 →
    (4*h < b ∨ ∃ i, 4*h < Z i-U i) →
    2*h < mismatch D U b

theorem floor_cost : floor_cost_stmt := by
  intro I _ D U Z b h W hb hh hw hc hs
  have nn : 0 ≤ ∑ i, |U i-D i| := sum_nonneg fun i _ => abs_nonneg _
  rcases hs with h1 | ⟨i,hi⟩
  · unfold mismatch; linarith
  have q : 0 ≤ mismatch D U b := add_nonneg nn hb
  have h1 : excess D Z h ≤ h/2 := by
    apply le_of_mul_le_mul_left _ hw
    unfold cost at hc
    linarith
  have h2 : Z i-D i-h ≤ excess D Z h :=
    (le_max_right _ _).trans (single_le_sum (f := fun k => max 0 (Z k-D k-h))
      (fun _ _ => le_max_left _ _) (mem_univ i))
  have h3 : -(U i-D i) ≤ ∑ k, |U k-D k| :=
    (neg_le_abs _).trans (single_le_sum (f := fun k => |U k-D k|)
      (fun _ _ => abs_nonneg _) (mem_univ i))
  unfold mismatch
  linarith

def terminal_nonexpansion_stmt : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] (r p : A → ℝ)
    (x y : ℝ) (i : A),
    (∀ a, 0 ≤ p a) → (∀ a, p a ≤ 1) →
    (∀ a, r a+p a*x ≤ r i+p i*x) →
    ∀ a, r a+p a*y ≤ r i+p i*x + max 0 (y-x)

theorem terminal_nonexpansion : terminal_nonexpansion_stmt := by
  intro A _ _ r p x y i hp h1 hx a
  have h : p a * (y-x) ≤ max 0 (y-x) := by
    obtain h|h := le_total 0 (y-x)
    · exact (mul_le_of_le_one_left h (h1 a)).trans (le_max_right _ _)
    exact (mul_nonpos_of_nonneg_of_nonpos (hp a) h).trans (le_max_left _ _)
  linarith [hx a]

def lower_corner_stmt : Prop :=
  ∀ (x y z e h : ℝ), 0 ≤ h → e-h/2 ≤ x → e ≤ z →
    z ≤ y + max 0 (e-x) → e-h/2 ≤ y

theorem lower_corner : lower_corner_stmt := by
  intro x y z e h hh hx he hz
  rcases max_choice (0 : ℝ) (e-x) with h0|h0 <;> rw [h0] at hz <;> linarith

def price_step_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (D U Z Y U' Z' : I → ℝ) (b h W q : ℝ),
    0 ≤ h → 0 ≤ W → 0 ≤ q → q ≤ 1 → 2*h ≤ mismatch D U b →
    (∀ i, U' i-Y i = (1-q)*(U i-D i)) →
    (∀ i, Z' i ≤ Y i + max 0 (Z i-D i)) →
    cost Y U' Z' ((1-q)*b) h W ≤ cost D U Z b h W - 2*h*q

theorem price_step : price_step_stmt := by
  intro I _ D U Z Y U' Z' b h W q hh hw hq hu hm he hz
  have h1 : mismatch Y U' ((1-q)*b) = (1-q)*mismatch D U b := by
    unfold mismatch
    rw [mul_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
  have h2 : excess Y Z' h ≤ excess D Z h := by
    apply sum_le_sum
    intro i _
    refine max_le (le_max_left _ _) ?_
    have bnd := hz i
    rcases max_choice (0 : ℝ) (Z i - D i) with c|c
    · rw [c] at bnd
      exact le_trans (by linarith : Z' i - Y i - h ≤ 0) (le_max_left _ _)
    · rw [c] at bnd
      exact le_trans (by linarith : Z' i - Y i - h ≤ Z i-D i-h) (le_max_right _ _)
  unfold cost
  linarith [mul_le_mul_of_nonneg_left h2 hw, mul_le_mul_of_nonneg_left hm hq]

def short_step_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (D U Z Y U' Z' : I → ℝ) (b h W t : ℝ),
    0 ≤ W → 0 ≤ t → t ≤ 1 → 2*h ≤ mismatch D U b →
    (∑ i, |(U' i-Y i) - (1-t)*(U i-D i)|) ≤ t*h →
    (∀ i, Z' i ≤ Y i + h + max 0 (Z i-D i-h)) →
    cost Y U' Z' ((1-t)*b) h W ≤ cost D U Z b h W - h*t

theorem short_step : short_step_stmt := by
  intro I _ D U Z Y U' Z' b h W t hw ht hu hm he hz
  have h1 : mismatch Y U' ((1-t)*b) ≤ (1-t)*mismatch D U b + t*h := by
    have h2 : ∑ i, |U' i-Y i| ≤
        ∑ i, (|(U' i-Y i) - (1-t)*(U i-D i)| + (1-t)*|U i-D i|) := by
      apply sum_le_sum
      intro i _
      have hi := abs_add_le ((U' i-Y i) - (1-t)*(U i-D i)) ((1-t)*(U i-D i))
      rw [sub_add_cancel, abs_mul (1-t), abs_of_nonneg (sub_nonneg.mpr hu)] at hi
      exact hi
    rw [sum_add_distrib, ← mul_sum] at h2
    unfold mismatch
    linarith
  have h2 : excess Y Z' h ≤ excess D Z h := by
    apply sum_le_sum
    intro i _
    exact max_le (le_max_left _ _) (by linarith [hz i])
  unfold cost
  linarith [mul_le_mul_of_nonneg_left h2 hw, mul_le_mul_of_nonneg_left hm ht]

def block_budget_stmt : Prop :=
  ∀ (u t π z h r B : ℝ), 0 ≤ u → 0 ≤ t → t ≤ h/32 →
    t*π ≤ u → u-t*π ≤ t*u → r-z ≤ 2 → z+h-2*t ≤ B →
    u*(r-B) ≤ t*π*(r-z)

theorem block_budget : block_budget_stmt := by
  intro u t π z h r B hu ht hc hlo hhi hr hb
  linarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hlo),
    mul_le_mul_of_nonneg_left hb hu, mul_le_mul_of_nonneg_left hc hu,
    mul_nonneg ht hu]

def balance_test_stmt : Prop :=
  ∀ (b c d p ξ e : ℝ), d + c ≤ ξ → 0 ≤ p → 0 ≤ e →
    b+d+(1-p)*(ξ-c-d+e) ≤ b+ξ-c+e

theorem balance_test : balance_test_stmt := by
  intro b c d p ξ e h hp he
  linarith [mul_nonneg hp (show 0 ≤ ξ-c-d+e by linarith)]

def signal_gap_stmt : Prop :=
  ∀ (n α h W L L' A : ℝ), 0 < h → 0 < α → 0 ≤ n → W*h = 8*(n+1) →
    L' ≤ L+(n+1)*α+W*A → 0 ≤ W → A ≤ -(α*h/4) → L' < L

theorem signal_gap : signal_gap_stmt := by
  intro n α h W L L' A _ hα hn he hc hw ha
  linarith [mul_le_mul_of_nonneg_left ha hw, congrArg (fun q : ℝ => q*α) he,
    mul_nonneg hn hα.le]
end Price

section Topology
variable {X : Type} [TopologicalSpace X]

/-- Connectivity version of the price of first contact. The comparison
uses only connected subsets, so paths also provide witnesses. -/
def Contact (L : X → ℝ) (a : ℝ) (V O : Set X) (x : X) : Prop :=
  ∀ b : ℝ, a < b → ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ C ⊆ V ∧
    (∀ y ∈ C, L y < b) ∧ ∃ y ∈ C, y ∉ O

def price_barrier_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (L : X → ℝ) (a : ℝ) (V O K G : Set X) (x : X),
    Continuous L → IsOpen V → IsOpen O →
    (∀ y ∈ V, L y ≤ a → y ∈ K) → IsClosed G → IsClosed (K \ G) →
    G ⊆ V → G ⊆ O → x ∈ G → ¬Contact L a V O x

theorem price_barrier : price_barrier_stmt := by
  intro X _ _ _ L a V O K G x hL hv ho hk hg hrest hgv hgo hx hit
  have sub : G ⊆ (V ∩ O) ∩ (K \ G)ᶜ :=
    fun y hy => ⟨⟨hgv hy,hgo hy⟩, fun h => h.2 hy⟩
  obtain ⟨U,hu,hgu,huv⟩ := normal_exists_closure_subset hg
    ((hv.inter ho).inter hrest.isOpen_compl) sub
  let F := closure U ∩ Uᶜ
  have hprice : ∀ y ∈ F, a < L y := by
    intro y hy
    have h := huv hy.1
    by_contra! le
    have hne : y ∉ G := fun e => hy.2 (hgu e)
    exact h.2 ⟨hk y h.1.1 le,hne⟩
  obtain ⟨b,hb,hgap⟩ : ∃ b, a < b ∧ ∀ y ∈ F, b ≤ L y := by
    by_cases h : F.Nonempty
    · have hc : IsClosed F := isClosed_closure.inter hu.isClosed_compl
      obtain ⟨z,hz,hmin⟩ := hc.isCompact.exists_isMinOn h hL.continuousOn
      exact ⟨L z,hprice z hz,fun _ hy => hmin hy⟩
    exact ⟨a+1, by linarith, fun y hy => (h ⟨y,hy⟩).elim⟩
  obtain ⟨C,hc,hxC,_,hcL,y,hy,hyO⟩ := hit b hb
  have hin : C ⊆ U := by
    apply hc.subset_of_closure_inter_subset hu ⟨x,hxC,hgu hx⟩
    intro z hz
    by_contra hout
    exact not_lt_of_ge (hgap z ⟨hz.1,hout⟩) (hcL z hz.2)
  exact hyO (huv (subset_closure (hin hy))).1.2

lemma closed_by_local {K G : Set X} (hk : IsClosed K) (hg : G ⊆ K)
    (h : ∀ x ∈ K, x ∉ G → ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, y ∈ K → y ∉ G) :
    IsClosed G := by
  apply closure_subset_iff_isClosed.mp
  intro x hx
  by_contra hn
  obtain ⟨W,hw,hxw,hsep⟩ := h x (closure_minimal hg hk hx) hn
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx W hw hxw
  exact hsep y hy (hg hy') hy'

/-- For an open strict sublevel inside an open component, the component
itself is closed relative to the sublevel. -/
def closed_cut_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    (L : X → ℝ) (a b : ℝ) (x : X), Continuous L → a < b →
    IsClosed (connectedComponentIn {y | L y < b} x ∩ {y | L y ≤ a})

theorem closed_cut : closed_cut_stmt := by
  intro X _ _ L a b x hL hab
  let V := {y | L y < b}
  let K := {y | L y ≤ a}
  have ho : IsOpen V := isOpen_lt hL continuous_const
  have hc : IsClosed K := isClosed_le hL continuous_const
  apply closed_by_local hc Set.inter_subset_right
  intro z hz hn
  have hv : z ∈ V := lt_of_le_of_lt hz hab
  refine ⟨connectedComponentIn V z,ho.connectedComponentIn,mem_connectedComponentIn hv,?_⟩
  rintro y hy _ ⟨hy',_⟩
  have eq : connectedComponentIn V x = connectedComponentIn V z :=
    (connectedComponentIn_eq hy').trans (connectedComponentIn_eq hy).symm
  exact hn ⟨eq.symm ▸ mem_connectedComponentIn hv,hz⟩
end Topology

section Transfer
variable {X J I : Type} [TopologicalSpace X]

/-- A is the strict list. H indexes the open lower components meeting
the nonstrict region. Degrees are signed and are tracked separately. -/
def strictRegion (A : X → Finset J) (j : J) := {x : X | j ∈ A x}

def covered (H : I → Set X) := {x | ∃ i, x ∈ H i}

def side (K : Set X) (A : X → Finset J) (j : J) (H : I → Set X) (deg : X → I → ℤ) :=
  {x | x ∈ K ∧ j ∈ A x ∧ x ∉ closure (covered H) ∧ ∀ i, deg x i = 0}

/-- Local incidence at a regular price. Nearby closed-sublevel points
are in the closure of one lower component C, which belongs to the
indexed list if it meets one, or if the input is on the label wall. -/
def Incidence (K O : Set X) (H : I → Set X) (x : X) : Prop :=
  ∃ W C : Set X, IsOpen W ∧ x ∈ W ∧ W ∩ K ⊆ closure C ∧
    (∀ i, (H i ∩ C).Nonempty → C ⊆ H i) ∧ (x ∉ O → ∃ i, C ⊆ H i)

/-- Local degree after excising each strict label with unit index. -/
def LocalCount (K : Set X) (A : X → Finset J) (H : I → Set X)
    (deg : X → I → ℤ) (x : X) : Prop :=
  ∃ (W : Set X) (r : I → ℤ), IsOpen W ∧ x ∈ W ∧
    ∀ y ∈ W, y ∈ K → A y = A x ∧
    ∀ i, (y ∈ H i ∨ y ∉ closure (covered H)) → deg y i = r i + (if y ∈ H i then ((A x).card : ℤ) else 0)

def StableAway (K : Set X) (H : I → Set X) (deg : X → I → ℤ) : Prop :=
  ∀ x ∈ K, x ∉ closure (covered H) →
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, y ∈ K → deg y = deg x

def Counts (A : X → Finset J) (j : J) (H : I → Set X) (deg : X → I → ℤ) : Prop :=
  ∀ i, ∃ B : Finset J, j ∉ B ∧ ∀ x ∈ H i, B ⊆ A x ∧ deg x i = (B.card : ℤ)

lemma in_side_of_limit {K : Set X} {A : X → Finset J} {j : J}
    {H : I → Set X} {deg : X → I → ℤ} {x : X}
    (hx : x ∈ K) (hs : x ∈ closure (side K A j H deg))
    (hd : StableAway K H deg) (hj : j ∈ A x) (hn : x ∉ closure (covered H)) :
    x ∈ side K A j H deg := by
  obtain ⟨W,hw,hxw,hc⟩ := hd x hx hn
  obtain ⟨y,hy,he⟩ := mem_closure_iff.mp hs W hw hxw
  exact ⟨hx,hj,hn,fun i => by rw [← hc y hy he.1]; exact he.2.2.2 i⟩

def regular_incidence_stmt : Prop :=
  ∀ {X J I : Type} [TopologicalSpace X] (K : Set X) (A : X → Finset J) (j : J)
    (H : I → Set X) (deg : X → I → ℤ) (x : X), x ∈ K →
    (∀ i, H i ⊆ K) → (∀ i, IsOpen (H i)) → StableAway K H deg →
    Incidence K (strictRegion A j) H x → x ∈ closure (side K A j H deg) →
    x ∈ side K A j H deg

theorem regular_incidence : regular_incidence_stmt := by
  intro X J I _ K A j H deg x hx hsub ho hd hi hs
  obtain ⟨W,C,hw,hxw,wk,hcover,hwall⟩ := hi
  obtain ⟨y,hy,he⟩ := mem_closure_iff.mp hs W hw hxw
  have avoid : ∀ i, ¬ C ⊆ H i := by
    intro i hc
    have sub : C ⊆ covered H := fun t h => ⟨i,hc h⟩
    exact he.2.2.1 (closure_mono sub (wk ⟨hy,he.1⟩))
  have hj : j ∈ A x := by
    by_contra hn
    obtain ⟨i,h⟩ := hwall hn
    exact avoid i h
  apply in_side_of_limit hx hs hd hj
  intro hb
  obtain ⟨z,hz,i,hzi⟩ := mem_closure_iff.mp hb W hw hxw
  have hc : z ∈ closure C := wk ⟨hz,hsub i hzi⟩
  exact avoid i (hcover i (mem_closure_iff.mp hc (H i) (ho i) hzi))

def residual_contact_stmt : Prop :=
  ∀ {X J I : Type} [TopologicalSpace X] (K : Set X) (A : X → Finset J) (j : J)
    (H : I → Set X) (deg : X → I → ℤ) (x : X), x ∈ K →
    (∀ i, H i ⊆ K) → StableAway K H deg → Counts A j H deg →
    LocalCount K A H deg x → x ∈ closure (side K A j H deg) →
    x ∈ side K A j H deg

theorem residual_contact : residual_contact_stmt := by
  intro X J I _ K A j H deg x hx hs hd hc hl hlim
  obtain ⟨W,r,hw,hxw,hlocal⟩ := hl
  obtain ⟨y,hy,he⟩ := mem_closure_iff.mp hlim W hw hxw
  obtain ⟨ha,hydeg⟩ := hlocal y hy he.1
  have hj : j ∈ A x := by rw [← ha]; exact he.2.1
  have hz : ∀ i, r i = 0 := by
    intro i
    have hout : y ∉ H i := fun h => he.2.2.1 (subset_closure (show y ∈ covered H from ⟨i,h⟩))
    have et := hydeg i (Or.inr he.2.2.1)
    rw [if_neg hout, add_zero, he.2.2.2 i] at et
    exact et.symm
  apply in_side_of_limit hx hlim hd hj
  intro hb
  obtain ⟨z,hwz,i,hzi⟩ := mem_closure_iff.mp hb W hw hxw
  obtain ⟨haz,hzdeg⟩ := hlocal z hwz (hs i hzi)
  have h := hzdeg i (Or.inl hzi)
  rw [hz i,zero_add,if_pos hzi] at h
  obtain ⟨B,hbj,hB⟩ := hc i
  obtain ⟨sub,e⟩ := hB z hzi
  rw [haz] at sub
  have ss : B ⊂ A x := (ssubset_iff_of_subset sub).mpr ⟨j,hj,hbj⟩
  have hlt := card_lt_card ss
  omega
end Transfer

section Cut
variable {X J I : Type} [TopologicalSpace X]

def clopen_side_stmt : Prop :=
  ∀ {X J I : Type} [TopologicalSpace X] (K : Set X) (A : X → Finset J) (j : J)
    (H : I → Set X) (deg : X → I → ℤ), IsClosed K → IsOpen (strictRegion A j) →
    (∀ i, H i ⊆ K) → (∀ i, IsOpen (H i)) →
    StableAway K H deg → Counts A j H deg →
    (∀ x ∈ K, x ∈ closure (strictRegion A j) →
      Incidence K (strictRegion A j) H x ∨ LocalCount K A H deg x) →
    IsClosed (side K A j H deg) ∧ IsClosed (K \ side K A j H deg)

theorem clopen_side : clopen_side_stmt := by
  intro X J I _ K A j H deg hk ho hsub hh hd hc hcases
  let G := side K A j H deg
  have hg : G ⊆ K := fun _ h => h.1
  have hg' : G ⊆ strictRegion A j := fun _ h => h.2.1
  constructor
  · apply closure_subset_iff_isClosed.mp
    intro x hx
    have h := closure_minimal hg hk hx
    rcases hcases x h (closure_mono hg' hx) with e|e
    · exact regular_incidence _ _ _ _ _ _ h hsub hh hd e hx
    exact residual_contact _ _ _ _ _ _ h hsub hd hc e hx
  · apply closed_by_local hk Set.diff_subset
    intro x hx h
    have hxg : x ∈ G := by by_contra ht; exact h ⟨hx,ht⟩
    obtain ⟨W,hw,hxw,he⟩ := hd x hx hxg.2.2.1
    refine ⟨W ∩ strictRegion A j ∩ (closure (covered H))ᶜ,
      (hw.inter ho).inter isClosed_closure.isOpen_compl,
      ⟨⟨hxw,hxg.2.1⟩,hxg.2.2.1⟩,?_⟩
    intro y hy hyk hy'
    apply hy'.2
    exact ⟨hyk, hy.1.2, hy.2, fun i => by rw [he y hy.1.1 hyk]; exact hxg.2.2.2 i⟩

/-- A label strict at the minimum cannot be lost at an intermediate
price when the separate lower-component counts are valid. The output
degrees and regular incidences are explicit inputs to this theorem. -/
def first_loss_stmt : Prop :=
  ∀ {X J I : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (L : X → ℝ) (a : ℝ) (V K : Set X) (A : X → Finset J) (j : J)
    (H : I → Set X) (deg : X → I → ℤ) (v : X),
    Continuous L → IsOpen V → K ⊆ V → (∀ y ∈ V, L y ≤ a → y ∈ K) →
    IsClosed K → IsOpen (strictRegion A j) →
    (∀ i, H i ⊆ K) → (∀ i, IsOpen (H i)) →
    StableAway K H deg → Counts A j H deg →
    (∀ x ∈ K, x ∈ closure (strictRegion A j) →
      Incidence K (strictRegion A j) H x ∨ LocalCount K A H deg x) →
    v ∈ K → j ∈ A v → v ∉ closure (covered H) → (∀ i, deg v i = 0) →
    ¬Contact L a V (strictRegion A j) v

theorem first_loss : first_loss_stmt := by
  intro X J I _ _ _ L a V K A j H deg v hl ho hk hsub hkc hj hs hhi hd hc hh hv hvi he hz
  obtain ⟨h1,h2⟩ := clopen_side K A j H deg hkc hj hs hhi hd hc hh
  exact price_barrier L a V (strictRegion A j) K (side K A j H deg) v hl ho hj hsub h1 h2
    (fun _ h => hk h.1) (fun _ h => h.2.1) ⟨hv,hvi,he,hz⟩

/-- Data for a putative first loss. The family index is a subtype of
the components tracked in the finite-cover induction. -/
structure Crossing {Z : Type} (L : X → ℝ) (A : X → Finset J) (region : Z → Set X)
    (root : Z → X) (index : Z → ℤ) (rank : Z → ℕ) (z : Z) (j : J) where
  level : ℝ
  K : Set X
  lower : Set Z
  deg : X → lower → ℤ
  smaller : ∀ i : lower, rank i.val < rank z
  covered_subset : ∀ i : lower, region i.val ⊆ K
  misses : ∀ i : lower, ∃ y ∈ region i.val, j ∉ A y
  self_degree : ∀ i : lower, ∀ x ∈ region i.val, deg x i = index i.val
  sub : K ⊆ region z
  cut : ∀ y ∈ region z, L y ≤ level → y ∈ K
  closed : IsClosed K
  stable : StableAway K (fun i : lower => region i.val) deg
  cases_at : ∀ x ∈ K, x ∈ closure (strictRegion A j) →
    Incidence K (strictRegion A j) (fun i : lower => region i.val) x ∨
      LocalCount K A (fun i : lower => region i.val) deg x
  start : root z ∈ K
  separate : root z ∉ closure (covered (fun i : lower => region i.val))
  zero : ∀ i, deg (root z) i = 0
  reach : Contact L level (region z) (strictRegion A j) (root z)

def transfer_all_stmt : Prop :=
  ∀ {X J Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (L : X → ℝ) (A : X → Finset J) (region : Z → Set X) (root : Z → X)
    (index : Z → ℤ) (rank : Z → ℕ),
    Continuous L → (∀ z, IsOpen (region z)) → (∀ j, IsOpen (strictRegion A j)) →
    (∀ z, index z = ((A (root z)).card : ℤ)) →
    (∀ z j, j ∈ A (root z) → (∃ y ∈ region z, j ∉ A y) →
      Nonempty (Crossing L A region root index rank z j)) →
    ∀ z, ∀ x ∈ region z, A (root z) ⊆ A x

theorem transfer_all : transfer_all_stmt := by
  intro X J Z _ _ _ L A region root index rank hL hopen hstrict hbase hcross z
  induction z using (measure rank).wf.induction with
  | h z ih =>
    intro x hx j hj
    by_contra hn
    obtain ⟨w⟩ := hcross z j hj ⟨x,hx,hn⟩
    let H := fun i : w.lower => region i.val
    have count : Counts A j H w.deg := by
      intro i
      have sub : ∀ x ∈ region i.val, A (root i.val) ⊆ A x := ih i.val (w.smaller i)
      obtain ⟨y,hy,hm⟩ := w.misses i
      refine ⟨A (root i.val),fun e => hm (sub y hy e),?_⟩
      intro t ht
      exact ⟨sub t ht, (w.self_degree i t ht).trans (hbase i.val)⟩
    exact first_loss L w.level (region z) w.K A j H w.deg (root z)
      hL (hopen z) w.sub w.cut w.closed (hstrict j) w.covered_subset
      (fun i => hopen i.val) w.stable count w.cases_at w.start hj w.separate w.zero w.reach

def unit_count_stmt : Prop :=
  ∀ {X J Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (L : X → ℝ) (A : X → Finset J) (region : Z → Set X) (root : Z → X)
    (index : Z → ℤ) (rank : Z → ℕ),
    Continuous L → (∀ z, IsOpen (region z)) → (∀ j, IsOpen (strictRegion A j)) →
    (∀ z, index z = ((A (root z)).card : ℤ)) →
    (∀ z j, j ∈ A (root z) → (∃ y ∈ region z, j ∉ A y) →
      Nonempty (Crossing L A region root index rank z j)) →
    (∃ z, region z = Set.univ ∧ index z = 1) →
    ∃! j, ∀ x, j ∈ A x

theorem unit_count : unit_count_stmt := by
  intro X J Z _ _ _ L A region root index rank hL hR hS hb hc ht
  obtain ⟨z,hz,he⟩ := ht
  have h := transfer_all L A region root index rank hL hR hS hb hc z
  rw [hz] at h
  have c : (A (root z)).card = 1 := by exact_mod_cast ((hb z).symm.trans he)
  obtain ⟨j,hj⟩ := card_eq_one.mp c
  refine ⟨j, fun x => h x (Set.mem_univ x) (by simp [hj]), ?_⟩
  intro k hk
  have hh := hk (root z)
  simpa [hj] using hh
end Cut

section Sublevel
variable {X : Type} [TopologicalSpace X]

def below (L : X → ℝ) (a : ℝ) : Set X := {y | L y < a}

def basin (L : X → ℝ) (a : ℝ) (x : X) :=
  connectedComponentIn (below L a) x

lemma basin_limit {L : X → ℝ} {a : ℝ} {x y : X} (h : y ∈ basin L a x) : L y < a :=
  connectedComponentIn_subset (below L a) x h

lemma basin_mono (L : X → ℝ) {a b : ℝ} (h : a ≤ b) (x : X) :
    basin L a x ⊆ basin L b x := connectedComponentIn_mono x (fun _ hy => lt_of_lt_of_le hy h)

lemma basin_eq {L : X → ℝ} {a : ℝ} {x y : X} (h : y ∈ basin L a x) :
    basin L a x = basin L a y := connectedComponentIn_eq h

lemma basin_open [LocallyConnectedSpace X] {L : X → ℝ} (hc : Continuous L) (a : ℝ) (x : X) :
    IsOpen (basin L a x) := (isOpen_lt hc continuous_const).connectedComponentIn

lemma basin_start {L : X → ℝ} {a : ℝ} {x : X} (h : L x < a) :
    x ∈ basin L a x := mem_connectedComponentIn h

lemma lower_join {L : X → ℝ} {a b : ℝ} {x y z : X}
    (h : y ∈ basin L a x) (h' : y ∈ basin L b z) (hab : a ≤ b) :
    basin L a x ⊆ basin L b z := by
  rw [basin_eq h, basin_eq h']
  exact basin_mono _ hab _

/-- Any two points in one strict component already lie together below
a smaller cutoff. This does not require a differentiable price. -/
def interior_cut_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    (L : X → ℝ) (b : ℝ) (x y : X), Continuous L → L x < b →
    y ∈ basin L b x → ∃ a < b, y ∈ basin L a x

theorem interior_cut : interior_cut_stmt := by
  intro X _ _ L b x y hc hx hy
  let U := {z | ∃ a < b, z ∈ basin L a x}
  have ho : IsOpen U := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨a,ha,hz⟩
    exact ⟨_,fun _ ht => ⟨a,ha,ht⟩,basin_open hc a x,hz⟩
  obtain ⟨a,ha,hab⟩ := exists_between hx
  have hi : (basin L b x ∩ U).Nonempty := ⟨x,basin_start hx,a,hab,basin_start ha⟩
  have hh : closure U ∩ basin L b x ⊆ U := by
    intro z hz
    obtain ⟨u,hu,hub⟩ := exists_between (basin_limit hz.2)
    obtain ⟨t,ht,v,hv,hvx⟩ := mem_closure_iff.mp hz.1 (basin L u z)
      (basin_open hc u z) (basin_start hu)
    refine ⟨max u v,max_lt hub hv,?_⟩
    exact lower_join ht (basin_mono L (le_max_right u v) x hvx)
      (le_max_left _ _) (basin_start hu)
  exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho hi hh hy

structure Region (L : X → ℝ) where
  cap : ℝ
  base : X
  inside : L base < cap
  low : ∀ y ∈ basin L cap base, L base ≤ L y

def Region.zone {L : X → ℝ} (z : Region L) : Set X := basin L z.cap z.base

lemma base_in {L : X → ℝ} (z : Region L) : z.base ∈ z.zone := basin_start z.inside

def regions_exist_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    (L : X → ℝ) (b : ℝ) (x : X), Continuous L → L x < b →
    ∃ z : Region L, z.cap = b ∧ z.zone = basin L b x

theorem regions_exist : regions_exist_stmt := by
  intro X _ _ _ L b x hc hx
  have hk := (closed_cut L (L x) b x hc hx).isCompact
  obtain ⟨s,hs,hmin⟩ := hk.exists_isMinOn ⟨x,basin_start hx,show L x ≤ L x from le_rfl⟩ hc.continuousOn
  have eq := basin_eq (show s ∈ basin L b x from hs.1)
  have low : ∀ y ∈ basin L b s, L s ≤ L y := by
    intro y hy
    rw [← eq] at hy
    by_cases h : L y ≤ L x
    · exact hmin ⟨hy,h⟩
    exact le_trans (show L s ≤ L x from hs.2) (le_of_not_ge h)
  exact ⟨⟨b,s,basin_limit (show s ∈ basin L b x from hs.1),low⟩,rfl,eq.symm⟩

structure Tiles (L : X → ℝ) (η : ℝ) where
  sets : X → Set X
  finite : Finset X
  connected : ∀ i, IsPreconnected (sets i)
  cover : ∀ x, ∃ i ∈ finite, x ∈ sets i
  variation : ∀ i x y, x ∈ sets i → y ∈ sets i → L y < L x + η

def tiles_exist_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    (L : X → ℝ) (η : ℝ), Continuous L → 0 < η → Nonempty (Tiles L η)

theorem tiles_exist : tiles_exist_stmt := by
  intro X _ _ _ L η hc he
  let U := fun i => {x | L i-η/2 < L x} ∩ {x | L x < L i+η/2}
  let C := fun i => connectedComponentIn (U i) i
  have ho : ∀ i, IsOpen (C i) := fun _ =>
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).connectedComponentIn
  have cov : Set.univ ⊆ ⋃ i, C i := by
    intro i _
    apply Set.mem_iUnion.mpr
    exact ⟨i,mem_connectedComponentIn (show i ∈ U i from ⟨by dsimp; linarith,by dsimp; linarith⟩)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover C ho cov
  refine ⟨C,s,fun _ => isPreconnected_connectedComponentIn,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨i,hi,hu⟩
  · intro i x y hx hy
    have h1 : L i-η/2 < L x := (connectedComponentIn_subset (U i) i hx).1
    have h2 : L y < L i+η/2 := (connectedComponentIn_subset (U i) i hy).2
    linarith
end Sublevel

section Barrier
variable {X : Type} [TopologicalSpace X] {L : X → ℝ} {η : ℝ}

def falls (L : X → ℝ) (η : ℝ) (O : Set X) : Prop :=
  ∀ x ∈ closure O, x ∉ O → ∀ b, L x < b →
    ∃ y ∈ basin L b x, L y + η ≤ L x

def levLoss (z : Region L) (O : Set X) :=
  {b | b < z.cap ∧ ∃ y ∈ basin L b z.base, y ∉ O}

def first_level_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] {L : X → ℝ}
    (z : Region L) (O : Set X) (η : ℝ),
    Continuous L → IsOpen O → falls L η O → z.base ∈ O →
    (∃ y ∈ z.zone, y ∉ O) →
    ∃ a : ℝ, L z.base+η ≤ a ∧ a < z.cap ∧
      basin L a z.base ⊆ O ∧ Contact L a z.zone O z.base

theorem first_level : first_level_stmt := by
  intro X _ _ L z O η hc ho hf hi hn
  obtain ⟨y,hy,hout⟩ := hn
  let D := levLoss z O
  obtain ⟨b,hb,hby⟩ := interior_cut L z.cap z.base y hc z.inside hy
  have hbD : b ∈ D := ⟨hb,y,hby,hout⟩
  have low : ∀ t ∈ D, L z.base + η ≤ t := by
    rintro t ⟨ht,w,hw,hwo⟩
    have hu : z.base ∈ basin L t z.base :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨w,hw⟩)
    obtain ⟨p,hp,hpt,hpo⟩ : ∃ p ∈ closure O, p ∈ basin L t z.base ∧ p ∉ O := by
      by_contra! hall
      exact hwo (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        ho ⟨z.base,hu,hi⟩ (fun a h => hall a h.1 h.2) hw)
    obtain ⟨q,hqp,hle⟩ := hf p hp hpo t (basin_limit hpt)
    rw [← basin_eq hpt] at hqp
    have hm := z.low q (basin_mono L ht.le z.base hqp)
    linarith [basin_limit hpt]
  have hd : BddBelow D := ⟨L z.base+η, fun _ h => low _ h⟩
  have hne : D.Nonempty := ⟨b,hbD⟩
  have hau : sInf D < z.cap := lt_of_le_of_lt (csInf_le hd hbD) hb
  refine ⟨sInf D, le_csInf hne low, hau, ?_, ?_⟩
  · intro p hp
    by_contra hpo
    have ht : L z.base < sInf D :=
      (connectedComponentIn_nonempty_iff (F := below L (sInf D)) (x := z.base)).mp ⟨p,hp⟩
    obtain ⟨v,hv,hvp⟩ := interior_cut L _ _ _ hc ht hp
    exact not_le_of_gt hv (csInf_le hd ⟨hv.trans hau,p,hvp,hpo⟩)
  · intro t ht
    obtain ⟨v,⟨hv,p,hp,hpo⟩,hlt⟩ := exists_lt_of_csInf_lt hne ht
    have hb' : L z.base < v := (connectedComponentIn_nonempty_iff (F := below L v) (x := z.base)).mp ⟨p,hp⟩
    refine ⟨basin L v z.base,isPreconnected_connectedComponentIn,basin_start hb',
      basin_mono L hv.le _,?_,p,hp,hpo⟩
    exact fun _ h => (basin_limit h).trans hlt

def met (T : Tiles L η) (z : Region L) : Finset X :=
  T.finite.filter fun i => (T.sets i ∩ z.zone).Nonempty

def lowers (z : Region L) (a : ℝ) (O : Set X) :=
  {w : Region L | w.cap = a ∧ w.zone ⊆ z.zone ∧ ∃ y ∈ w.zone, y ∉ O}

lemma zones_disjoint {a : ℝ} {z w : Region L} {O : Set X}
    (hw : w ∈ lowers z a O) (h : basin L a z.base ⊆ O) :
    ∀ x ∈ w.zone, x ∉ basin L a z.base := by
  intro x hx hy
  obtain ⟨he,_,r,hz,ho⟩ := hw
  have ha : w.zone = basin L a w.base := by unfold Region.zone; rw [he]
  rw [ha,basin_eq (ha ▸ hx : x ∈ basin L a w.base),← basin_eq hy] at hz
  exact ho (h hz)

def rank_drop_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {L : X → ℝ} {η : ℝ}
    (T : Tiles L η) (z w : Region L) (O : Set X) (a : ℝ),
    w ∈ lowers z a O → L z.base + η ≤ a → basin L a z.base ⊆ O →
    (met T w).card < (met T z).card

theorem rank_drop : rank_drop_stmt := by
  intro X _ L η T z w O a hw he ho
  have inc : met T w ⊆ met T z := by
    intro i hi
    obtain ⟨hif,y,hy,hz⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hif,y,hy,hw.2.1 hz⟩
  obtain ⟨i,hif,hi⟩ := T.cover z.base
  apply card_lt_card
  apply (ssubset_iff_of_subset inc).mpr
  refine ⟨i,mem_filter.mpr ⟨hif,z.base,hi,base_in z⟩,?_⟩
  intro hn
  obtain ⟨_,y,hiy,hy⟩ := mem_filter.mp hn
  have inc' : T.sets i ⊆ below L a :=
    fun p hp => lt_of_lt_of_le (T.variation _ _ _ hi hp) he
  exact zones_disjoint hw ho y hy
    ((T.connected i).subset_connectedComponentIn hi inc' hiy)

lemma outside_lower [LocallyConnectedSpace X] (hc : Continuous L) (z : Region L)
    {O : Set X} {a : ℝ} (ha : L z.base < a) (ho : basin L a z.base ⊆ O) :
    z.base ∉ closure (covered (fun w : lowers z a O => w.val.zone)) := by
  intro h
  obtain ⟨x,hx,w,hw⟩ := mem_closure_iff.mp h (basin L a z.base)
    (basin_open hc a z.base) (basin_start ha)
  exact zones_disjoint w.property ho x hw hx
end Barrier

section Levels
variable {X J : Type} [TopologicalSpace X] {L : X → ℝ}

def slice (z : Region L) (a : ℝ) := z.zone ∩ {x | L x ≤ a}

def family (z : Region L) (a : ℝ) (O : Set X) :=
  fun i : lowers z a O => i.val.zone

lemma family_in (z : Region L) (a : ℝ) (O : Set X) (i : lowers z a O) :
    family z a O i ⊆ slice z a := by
  intro x hx
  refine ⟨i.property.2.1 hx, ?_⟩
  have gt : L x < i.val.cap := basin_limit hx
  exact le_of_lt (i.property.1 ▸ gt : L x < a)

/-- An endpoint map of a local descent. Intermediate points with
positive time stay in the strict sublevel and approach their start. -/
def Motion (L : X → ℝ) (O : Set X) (a : ℝ) (x : X) : Prop :=
  ∃ (W : Set X) (f : X → X), IsOpen W ∧ x ∈ W ∧ ContinuousOn f W ∧
    (∀ y ∈ W, L y ≤ a → L (f y) < a ∧ y ∈ closure (basin L a (f y))) ∧
    (x ∉ O → f x ∉ O)

def descent_incidence_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] [CompactSpace X]
    {L : X → ℝ} (z : Region L) (O : Set X) (a : ℝ) (x : X),
    Continuous L → a < z.cap → x ∈ slice z a → Motion L O a x →
    Incidence (slice z a) O (family z a O) x

theorem descent_incidence : descent_incidence_stmt := by
  intro X _ _ _ L z O a x hc ha hx hm
  obtain ⟨W,f,hw,hxw,hf,hmove,hout⟩ := hm
  obtain ⟨hfx,hcx⟩ := hmove x hxw hx.2
  let C := basin L a (f x)
  have hco : IsOpen C := basin_open hc _ _
  have hc0 : f x ∈ C := basin_start hfx
  have hv : IsOpen z.zone := basin_open hc _ _
  have hs : C ⊆ z.zone := by
    obtain ⟨y,hy,hc'⟩ := mem_closure_iff.mp hcx z.zone hv hx.1
    exact lower_join hc' hy ha.le
  have hu : IsOpen (W ∩ f ⁻¹' C) :=
    hf.isOpen_inter_preimage hw hco
  refine ⟨_,C,hu,⟨hxw,hc0⟩,?_,?_,?_⟩
  · rintro y ⟨⟨hy,hy'⟩,hyk⟩
    have eq : C = basin L a (f y) := basin_eq hy'
    rw [eq]
    exact (hmove y hy hyk.2).2
  · rintro i ⟨y,hy,hy'⟩
    exact lower_join hy' hy i.property.1.ge
  · intro hn
    obtain ⟨z',he,hz⟩ := regions_exist L a (f x) hc hfx
    have eq : z'.zone = C := hz
    have hl : z' ∈ lowers z a O :=
      ⟨he,eq.symm ▸ hs,f x,eq.symm ▸ hc0,hout hn⟩
    exact ⟨⟨z',hl⟩,eq.ge⟩

/-- Degree inputs on each fixed closed cutoff. They concern local root
groupings, independent of any putative global conclusion. -/
structure DegreeData (L : X → ℝ) (A : X → Finset J) where
  index : Region L → ℤ
  bottom : ∀ z, index z = ((A z.base).card : ℤ)
  total : ∀ z, z.zone = Set.univ → index z = 1
  fibers : ∀ (z : Region L) (a : ℝ) (j : J), L z.base < a → a < z.cap →
    basin L a z.base ⊆ strictRegion A j →
    let O := strictRegion A j
    let K := slice z a
    let H := family z a O
    ∃ deg : X → lowers z a O → ℤ,
      (∀ i, ∀ x ∈ H i, deg x i = index i.val) ∧ StableAway K H deg ∧
      (∀ i, deg z.base i = 0) ∧
      ∀ x ∈ K, x ∈ closure O → Motion L O a x ∨ LocalCount K A H deg x

def smaller_crossing_stmt : Prop :=
  ∀ {X J : Type} [TopologicalSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    {L : X → ℝ} (A : X → Finset J) (d : DegreeData L A)
    (η : ℝ) (T : Tiles L η) (z : Region L) (j : J),
    Continuous L → 0 < η → IsOpen (strictRegion A j) → falls L η (strictRegion A j) →
    j ∈ A z.base → (∃ y ∈ z.zone, j ∉ A y) →
    Nonempty (Crossing L A Region.zone Region.base d.index (fun r => (met T r).card) z j)

theorem smaller_crossing : smaller_crossing_stmt := by
  intro X J _ _ _ L A d η T z j hc hη ho hf hj hl
  let O := strictRegion A j
  obtain ⟨a,ha,hu,hz,hit⟩ := first_level z O η hc ho hf hj hl
  have ha' : L z.base < a := by linarith
  obtain ⟨deg,hd,hs,hn,hcse⟩ := d.fibers z a j ha' hu hz
  refine ⟨a,slice z a,lowers z a O,deg,fun i => rank_drop T z _ O a i.property ha hz,
    family_in z a O,fun i => i.property.2.2,hd,Set.inter_subset_left,
    fun _ h1 h2 => ⟨h1,h2⟩,closed_cut L a z.cap z.base hc hu,hs,?_,
    ⟨base_in z,ha'.le⟩,outside_lower hc z ha' hz,hn,hit⟩
  intro x hx hxx
  rcases hcse x hx hxx with hm|hloc
  · exact Or.inl (descent_incidence _ _ _ _ hc hu hx hm)
  exact Or.inr hloc

/-- Global persistence of exactly one label follows from the wall
estimate and the local degree data, on any compact connected locally
connected Hausdorff space. -/
def degree_transfer_stmt : Prop :=
  ∀ {X J : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] [ConnectedSpace X]
    (L : X → ℝ) (A : X → Finset J) (η : ℝ), Continuous L → 0 < η →
    (∀ j, IsOpen (strictRegion A j)) → (∀ j, falls L η (strictRegion A j)) →
    Nonempty (DegreeData L A) → ∃! j, ∀ x, j ∈ A x

theorem degree_transfer : degree_transfer_stmt := by
  intro X J _ _ _ _ _ L A η hc hη ho hf hd
  obtain ⟨d⟩ := hd
  obtain ⟨T⟩ := tiles_exist L η hc hη
  refine unit_count L A Region.zone Region.base d.index (fun r => (met T r).card) hc
    (fun z => basin_open hc z.cap z.base) ho d.bottom
    (fun z j => smaller_crossing A d η T z j hc hη (ho j) (hf j)) ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  have bound : ∀ t, L t < M+1 := fun t =>
    lt_of_le_of_lt (hM (Set.mem_image_of_mem L (Set.mem_univ t))) (by linarith)
  obtain ⟨z,_,hz⟩ := regions_exist L _ _ hc (bound x)
  have e : below L (M+1) = Set.univ := Set.eq_univ_of_forall bound
  have hz' : z.zone = Set.univ := by
    rw [hz]
    unfold basin
    rw [e]
    exact isPreconnected_univ.connectedComponentIn (Set.mem_univ x)
  exact ⟨z,hz',d.total z hz'⟩
end Levels

section Deform
variable {X : Type} [TopologicalSpace X] {L : X → ℝ} {O : Set X}

/-- A local motion need only have a continuous endpoint map and
a continuous decreasing-from-the-start arc at each starting point. -/
def ArcDrop (L : X → ℝ) (x y : X) : Prop :=
  ∃ f : ℝ → X, ContinuousOn f (Set.Icc 0 1) ∧ f 0 = x ∧ f 1 = y ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, L (f t) < L x

def regular (L : X → ℝ) := {x |
  ∃ (W : Set X) (f : X → X), IsOpen W ∧ x ∈ W ∧ ContinuousOn f W ∧
    ∀ y ∈ W, ArcDrop L y (f y)}

def localMin (L : X → ℝ) (x : X) :=
  ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, L x ≤ L y

def wallMotion (L : X → ℝ) (O : Set X) :=
  ∀ x ∈ closure O, x ∉ O →
  ∃ (W : Set X) (f : X → X), IsOpen W ∧ x ∈ W ∧ ContinuousOn f W ∧
    (∀ y ∈ W, ArcDrop L y (f y)) ∧ f x ∉ O

lemma reg_open (L : X → ℝ) : IsOpen (regular L) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨W,f,hw,hx,hf,hd⟩
  exact ⟨W,fun _ h => ⟨W,f,hw,h,hf,hd⟩,hw,hx⟩

lemma arc_contact {x y : X} {a : ℝ} (h : ArcDrop L x y) (he : L x ≤ a) :
    L y < a ∧ x ∈ closure (basin L a y) := by
  obtain ⟨f,hf,hx,hy,hlt⟩ := h
  let I := Set.Ioc (0 : ℝ) 1
  have hi : I ⊆ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self
  have h1 : (1 : ℝ) ∈ I := ⟨zero_lt_one,le_rfl⟩
  have hin : f '' I ⊆ below L a := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hlt t ht).trans_le he
  have sub : f '' I ⊆ basin L a y :=
    (isPreconnected_Ioc.image f (hf.mono hi)).subset_connectedComponentIn ⟨1,h1,hy⟩ hin
  have h0 := (hf 0 ⟨le_rfl,zero_le_one⟩).mono hi
  have hm : (0 : ℝ) ∈ closure I := by
    unfold I
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  exact ⟨hin ⟨1,h1,hy⟩,hx ▸ closure_mono sub (h0.mem_closure_image hm)⟩

lemma regular_not_min {x : X} (h : x ∈ regular L) : ¬localMin L x := by
  obtain ⟨W,f,_,hx,_,hd⟩ := h
  rintro ⟨V,hv,hxv,h⟩
  obtain ⟨y,hy,hc⟩ := mem_closure_iff.mp (arc_contact (hd x hx) le_rfl).2 V hv hxv
  exact not_le_of_gt (basin_limit hc) (h y hy)

lemma make_motion {a : ℝ} {x : X}
    (hw : wallMotion L O) (hc : x ∈ closure O) (hr : x ∈ regular L) :
    Motion L O a x := by
  by_cases hx : x ∈ O
  · obtain ⟨W,f,ho,hxw,hf,hd⟩ := hr
    exact ⟨W,f,ho,hxw,hf,fun y hy he => arc_contact (hd y hy) he,
      fun hn => (hn hx).elim⟩
  obtain ⟨W,f,ho,hxw,hf,hd,hout⟩ := hw x hc hx
  exact ⟨W,f,ho,hxw,hf,fun y hy he => arc_contact (hd y hy) he,fun _ => hout⟩

def flat_closed_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (L : X → ℝ) (O : Set X) (a : ℝ),
    Continuous L → IsOpen O → wallMotion L O →
    (∀ x ∈ O, x ∉ regular L → localMin L x) →
    let G := {x | x ∈ O ∧ L x = a ∧ localMin L x}
    IsClosed G ∧ IsClosed ({x | L x ≤ a} \ G)

theorem flat_closed : flat_closed_stmt := by
  intro X _ L O a hc ho hw hlocal G
  have hcut : IsClosed {x | L x ≤ a} := isClosed_le hc continuous_const
  constructor
  · apply closure_subset_iff_isClosed.mp
    intro x hx
    have hn : x ∉ regular L := by
      intro h
      obtain ⟨y,hy,hg⟩ := mem_closure_iff.mp hx _ (reg_open L) h
      exact regular_not_min hy hg.2.2
    have hy : x ∈ O := by
      by_contra hout
      obtain ⟨W,f,h1,h2,h3,h4,_⟩ :=
        hw x (closure_mono (show G ⊆ O from fun _ h => h.1) hx) hout
      exact hn ⟨W,f,h1,h2,h3,h4⟩
    have he : G ⊆ {y | L y = a} := fun _ h => h.2.1
    exact ⟨hy,closure_minimal he (isClosed_eq hc continuous_const) hx,hlocal x hy hn⟩
  · apply closed_by_local hcut Set.diff_subset
    intro x hx hn
    have hg : x ∈ G := by by_contra h; exact hn ⟨hx,h⟩
    obtain ⟨W,hW,hxw,hmin⟩ := hg.2.2
    refine ⟨W ∩ O,hW.inter ho,⟨hxw,hg.1⟩,?_⟩
    intro y hy hyk hf
    have eq : L x = L y := le_antisymm (hmin y hy.1) (hg.2.1.symm ▸ hyk)
    exact hf.2 ⟨hy.2,eq.symm.trans hg.2.1,W,hW,hy.1,eq ▸ hmin⟩
end Deform

section Exclusion

variable {X : Type} [TopologicalSpace X] {L : X → ℝ} {O : Set X}

lemma motion_collar [LocallyConnectedSpace X] (hc : Continuous L) {a : ℝ} {x y : X}
    (hy : y ∈ closure (basin L a x)) (hle : L y ≤ a) (hm : Motion L O a y) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ W ∩ {z | L z ≤ a} ⊆ closure (basin L a x) ∧
    (y ∉ O → ∃ t ∈ basin L a x, t ∉ O) := by
  obtain ⟨W,f,ho,hyW,hf,hm',hout⟩ := hm
  let B := basin L a (f y)
  let N := W ∩ f ⁻¹' B
  have hn : IsOpen N := hf.isOpen_inter_preimage ho (basin_open hc _ _)
  have hyN : y ∈ N := ⟨hyW,basin_start (hm' y hyW hle).1⟩
  have hb : N ∩ {z | L z ≤ a} ⊆ closure B := by
    rintro z ⟨⟨hz,hz'⟩,he⟩
    have eq : B = basin L a (f z) := basin_eq hz'
    rw [eq]
    exact (hm' z hz he).2
  obtain ⟨z,hz,hzx⟩ := mem_closure_iff.mp hy N hn hyN
  obtain ⟨r,hr,hrb⟩ := mem_closure_iff.mp (hb ⟨hz,(basin_limit hzx).le⟩)
    _ (basin_open hc a x) hzx
  have sub : B ⊆ basin L a x := lower_join hrb hr le_rfl
  exact ⟨N,hn,hyN,hb.trans (closure_mono sub),fun hy' => ⟨f y,sub hyN.2,hout hy'⟩⟩

def basin_closure_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] (L : X → ℝ)
    (O : Set X) (a : ℝ) (x : X), Continuous L → wallMotion L O →
    (∀ y ∈ O, y ∉ regular L → localMin L y) →
    basin L a x ⊆ O →
    closure (basin L a x) ⊆ O ∧ IsClosed ({y | L y ≤ a} \ closure (basin L a x))

theorem basin_closure : basin_closure_stmt := by
  intro X _ _ L O a x hc hw hlocal ho
  let B := basin L a x
  let K := {y | L y ≤ a}
  have hk : IsClosed K := isClosed_le hc continuous_const
  have sub : closure B ⊆ K :=
    closure_minimal (fun _ h => (basin_limit (show _ ∈ B from h)).le) hk
  have hpl : ∀ y ∈ closure B,
      y ∈ O ∧ ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ W ∩ K ⊆ closure B := by
    intro y hy
    by_cases h : y ∈ B
    · exact ⟨ho h,B,basin_open hc _ _,h,fun _ hm => subset_closure hm.1⟩
    have he : L y = a := by
      apply le_antisymm (sub hy)
      by_contra! ht
      obtain ⟨z,hz,hzx⟩ := mem_closure_iff.mp hy _ (basin_open hc _ _) (basin_start ht)
      exact h (lower_join hz hzx le_rfl (basin_start ht))
    have hr : y ∈ regular L := by
      by_cases hinge : y ∈ O
      · by_contra hn
        obtain ⟨W,hW,hyW,hl⟩ := hlocal y hinge hn
        obtain ⟨z,hz,hzb⟩ := mem_closure_iff.mp hy W hW hyW
        exact (not_lt_of_ge (hl z hz)) ((basin_limit hzb).trans_eq he.symm)
      obtain ⟨W,f,h1,h2,h3,h4,_⟩ := hw y (closure_mono ho hy) hinge
      exact ⟨W,f,h1,h2,h3,h4⟩
    obtain ⟨W,hW,hyW,hsub,hout⟩ := motion_collar hc hy he.le (make_motion hw (closure_mono ho hy) hr)
    have hin : y ∈ O := by
      by_contra hy'
      obtain ⟨z,hz,hn⟩ := hout hy'
      exact hn (ho hz)
    exact ⟨hin,W,hW,hyW,hsub⟩
  refine ⟨fun _ h => (hpl _ h).1, ?_⟩
  apply closed_by_local hk Set.diff_subset
  intro y hy hn
  have hb : y ∈ closure B := by by_contra h; exact hn ⟨hy,h⟩
  obtain ⟨W,hw,hyW,hsub⟩ := (hpl y hb).2
  exact ⟨W,hw,hyW,fun t ht ht' h => h.2 (hsub ⟨ht,ht'⟩)⟩

def first_contact_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] [ConnectedSpace X]
    [CompactSpace X] (L : X → ℝ) (O : Set X) (x : X),
    Continuous L → O ≠ Set.univ → ∃ a, L x ≤ a ∧ basin L a x ⊆ O ∧ Contact L a Set.univ O x

theorem first_contact : first_contact_stmt := by
  intro X _ _ _ _ L O x hc hn
  let D := {t | ∃ y ∈ basin L t x, y ∉ O}
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  have bound : ∀ t, L t < M+1 := fun t =>
    lt_of_le_of_lt (hM (Set.mem_image_of_mem L (Set.mem_univ t))) (by linarith)
  have he : basin L (M+1) x = Set.univ := by
    have eq : below L (M+1) = Set.univ := Set.eq_univ_of_forall bound
    unfold basin
    rw [eq]
    exact isPreconnected_univ.connectedComponentIn (Set.mem_univ x)
  obtain ⟨y,hy⟩ : ∃ y, y ∉ O := by by_contra! h; exact hn (Set.eq_univ_of_forall h)
  have hne : D.Nonempty := ⟨M+1,y,he.symm ▸ Set.mem_univ y,hy⟩
  have low : ∀ t ∈ D, L x ≤ t := by
    rintro t ⟨z,hz,_⟩
    have hx : x ∈ below L t := connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩
    exact le_of_lt hx
  have hd : BddBelow D := ⟨L x,fun _ h => low _ h⟩
  refine ⟨sInf D,le_csInf hne low,?_,?_⟩
  · intro z hz
    by_contra hout
    have hx : x ∈ below L (sInf D) := connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩
    obtain ⟨t,ht,hzx⟩ := interior_cut L (sInf D) x z hc hx hz
    exact not_le_of_gt ht (csInf_le hd ⟨z,hzx,hout⟩)
  · intro b hb
    obtain ⟨v,⟨p,hp,hpo⟩,hlt⟩ := exists_lt_of_csInf_lt hne hb
    have hx : x ∈ below L v := connectedComponentIn_nonempty_iff.mp ⟨p,hp⟩
    exact ⟨basin L v x,isPreconnected_connectedComponentIn,mem_connectedComponentIn hx,
      Set.subset_univ _,fun _ h => (basin_limit h).trans hlt,p,hp,hpo⟩

def exclude_local_minima_stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] [ConnectedSpace X]
    [CompactSpace X] [T2Space X] (L : X → ℝ) (O : Set X),
    Continuous L → IsOpen O → O ≠ Set.univ → wallMotion L O →
    (∀ x ∈ O, x ∉ regular L → localMin L x) → closure O ⊆ regular L

theorem exclude_local_minima : exclude_local_minima_stmt := by
  intro X _ _ _ _ _ L O hc ho hn hw hl x hx
  by_contra h
  have hi : x ∈ O := by
    by_contra hout
    obtain ⟨W,f,h1,h2,h3,h4,_⟩ := hw x hx hout
    exact h ⟨W,f,h1,h2,h3,h4⟩
  obtain ⟨a,ha,hb,hit⟩ := first_contact L O x hc hn
  rcases ha.eq_or_lt with he|ht
  · obtain ⟨c1,c2⟩ := flat_closed L O a hc ho hw hl
    exact price_barrier L a _ _ {y | L y ≤ a} _ x hc isOpen_univ ho
      (fun _ _ h => h) c1 c2 (Set.subset_univ _) (fun _ hg => hg.1)
      ⟨hi,he,hl x hi h⟩ hit
  · obtain ⟨hs,cl⟩ := basin_closure L O a x hc hw hl hb
    exact price_barrier L a _ _ {y | L y ≤ a} _ x hc isOpen_univ ho
      (fun _ _ h => h) isClosed_closure cl (Set.subset_univ _) hs
      (subset_closure (basin_start ht)) hit
end Exclusion

section Examples
abbrev UnitBox := Set.Icc (0 : ℝ) 1

def height (x : UnitBox) : ℝ := x.val

def lists (x : UnitBox) : Finset Bool :=
  if 1/2 < height x then {false,true} else {false}

def foot : UnitBox := ⟨0,le_rfl,zero_le_one⟩

lemma lc_interval : LocallyConnectedSpace UnitBox := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨_,he,Metric.isOpen_ball,Metric.mem_ball_self hε,
    ⟨x,Metric.mem_ball_self hε⟩, Set.OrdConnected.isPreconnected ?_⟩
  rw [Set.ordConnected_def]
  intro y hy z hz u hu
  simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy hz ⊢
  have yl : y.val ≤ u.val := hu.1
  have zr : u.val ≤ z.val := hu.2
  constructor <;> linarith

lemma interval_basin {a : ℝ} {x : UnitBox} (h : height x < a) :
    basin height a x = below height a := by
  have mono : Monotone height := fun _ _ he => he
  have hc : IsPreconnected (below height a) :=
    (Set.ordConnected_Iio.preimage_mono mono).isPreconnected
  exact hc.connectedComponentIn h

lemma interval_closure {a : ℝ} (ha : 0 < a) {x : UnitBox} (hx : height x ≤ a) :
    x ∈ closure (below height a) := by
  rcases hx.eq_or_lt with he|hl
  · have hs : Set.Iio x ⊆ below height a :=
      fun t h => lt_of_lt_of_eq (show height t < height x from h) he
    have h0 : foot < x := show height foot < height x from he.symm ▸ ha
    apply closure_mono hs
    rw [closure_Iio' (show (Set.Iio x).Nonempty from ⟨_,h0⟩)]
    exact show x ≤ x from le_rfl
  exact subset_closure hl

lemma false_visible (x : UnitBox) : false ∈ lists x := by
  unfold lists
  split <;> simp

lemma true_vis (x : UnitBox) : true ∈ lists x ↔ 1/2 < height x := by
  unfold lists
  split <;> simp_all

lemma interval_open (j : Bool) : IsOpen (strictRegion lists j) := by
  cases j with
  | false =>
    have e : strictRegion lists false = Set.univ := Set.eq_univ_of_forall false_visible
    rw [e]
    exact isOpen_univ
  | true =>
    have e : strictRegion lists true = {x | 1/2 < height x} := Set.ext true_vis
    rw [e]
    exact isOpen_lt continuous_const continuous_subtype_val

lemma interval_falls (j : Bool) : falls height (1/4) (strictRegion lists j) := by
  intro x hx hn a ha
  cases j with
  | false => exact (hn (false_visible x)).elim
  | true =>
    have sub : strictRegion lists true ⊆ {y | 1/2 ≤ height y} :=
      fun y h => ((true_vis y).mp h).le
    have hlow : 1/2 ≤ height x :=
      closure_minimal sub (isClosed_le continuous_const continuous_subtype_val) hx
    have h0 : height foot = 0 := rfl
    rw [interval_basin ha]
    exact ⟨foot,show height foot < a by linarith, by linarith⟩

lemma interval_data : Nonempty (DegreeData height lists) := by
  refine ⟨fun _ => 1,?_,fun _ _ => rfl,?_⟩
  · intro z
    have hu : height foot < z.cap := lt_of_le_of_lt z.base.property.1 z.inside
    have h : foot ∈ z.zone := by
      unfold Region.zone
      rw [interval_basin z.inside]
      exact hu
    have low : height z.base ≤ 0 := z.low foot h
    rw [lists,if_neg (show ¬ 1/2 < height z.base by linarith)]
    simp
  · intro z a j ha _ hsub O K H
    have empty : ∀ i : lowers z a O, False := by
      intro i
      obtain ⟨he,_,y,hy,hout⟩ := i.property
      apply hout
      apply hsub
      rw [interval_basin ha]
      rw [← he]
      exact basin_limit (show y ∈ basin height i.val.cap i.val.base from hy)
    refine ⟨fun _ _ => 0,fun i => (empty i).elim,?_,fun _ => rfl,?_⟩
    · intro x _ _
      exact ⟨Set.univ,isOpen_univ,Set.mem_univ x,fun _ _ _ => rfl⟩
    intro x _ _
    left
    have ha0 : 0 < a := lt_of_le_of_lt z.base.property.1 ha
    refine ⟨Set.univ,fun _ => foot,isOpen_univ,Set.mem_univ _,continuousOn_const,?_,?_⟩
    · intro y _ hy
      refine ⟨ha0,?_⟩
      rw [interval_basin (show height foot < a from ha0)]
      exact interval_closure ha0 hy
    intro hx
    cases j with
    | false => exact (hx (false_visible x)).elim
    | true =>
      show true ∉ lists foot
      rw [true_vis]
      norm_num [foot,height]

/-- Explicit varying lists on the real unit interval. The second label
is strict on only half the interval and fails at the common minimum. -/
def example_count_stmt : Prop :=
  (∃! j, ∀ x, j ∈ lists x) ∧ (∃ x, (lists x).card = 2) ∧ (lists foot).card = 1

theorem example_count : example_count_stmt := by
  letI : LocallyConnectedSpace UnitBox := lc_interval
  refine ⟨degree_transfer height lists (1/4) continuous_subtype_val (by norm_num)
    interval_open interval_falls interval_data,?_,?_⟩
  · refine ⟨⟨1,zero_le_one,le_rfl⟩,?_⟩
    norm_num [lists,height]
  norm_num [lists,height,foot]

def switches : Table Bool Bool where
  p s a t :=
    match s,a,t with
    | false,false,false => 0
    | false,false,true => 1
    | false,true,true => 3/4
    | false,true,false => 0
    | true,false,false => 1
    | true,false,true => 0
    | true,true,_ => 1/2
  nonneg s a t := by cases s <;> cases a <;> cases t <;> norm_num
  mass s a := by cases s <;> cases a <;> norm_num [Fintype.sum_bool]

lemma switch_free : NoTrap switches := by
  intro U hu hne
  have e : U = {false} ∨ U = {true} := by
    obtain ⟨s,hs⟩ := hu
    have h : ¬(false ∈ U ∧ true ∈ U) := by
      rintro ⟨a,b⟩
      exact hne (eq_univ_of_forall (by intro t; cases t <;> assumption))
    cases s
    · left
      ext i
      cases i <;> simp [hs,show true ∉ U from fun he => h ⟨hs,he⟩]
    right
    ext i
    cases i <;> simp [hs,show false ∉ U from fun he => h ⟨he,hs⟩]
  rcases e with rfl|rfl
  · exact ⟨false,by simp,fun a => by cases a <;> norm_num [switches]⟩
  exact ⟨true,by simp,fun a => by cases a <;> norm_num [switches]⟩

def switch_visit_stmt : Prop :=
  NoTrap switches ∧
    ∃ h : Proper (cut (mixed switches (fun s a => if s = a then 1 else 0)) false),
      occupation h false false = 1 ∧ occupation h false true = 2 ∧
      exitMass (mixed switches (fun s a => if s = a then 1 else 0)) (occupation h false) = 0

theorem switch_visit : switch_visit_stmt := by
  let x := fun s a : Bool => if s = a then (1:ℝ) else 0
  obtain ⟨h,_⟩ := full_visit switches false x switch_free
    (by intro s a; unfold x; split <;> norm_num) (by intro s; cases s <;> norm_num [x,Fintype.sum_bool])
  have hz := positive_anchor h
  refine ⟨switch_free,h,hz,?_,?_⟩
  · have v := balance h false true
    rw [Fintype.sum_bool, hz] at v
    have e1 : cut (mixed switches x) false true true = 1/2 := by
      norm_num [cut,mixed,Fintype.sum_bool,switches,x]
    have e2 : cut (mixed switches x) false false true = 1 := by
      norm_num [cut,mixed,Fintype.sum_bool,switches,x]
    rw [e1,e2,if_neg (by decide)] at v
    linarith
  norm_num [exitMass, mixed, Fintype.sum_bool, switches, x]
end Examples

section Calendar
open Real

lemma quadratic_left (x : ℝ) (hx : x ≤ 0) : exp x ≤ 1+x+x^2/2 := by
  let f := fun y : ℝ => exp y-1-y-y^2/2
  have deriv : ∀ y, HasDerivAt f (exp y-1-y) y := by
    intro y
    have h := (((hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id' y)).sub
      (((hasDerivAt_id' y).pow 2).div_const 2)
    convert h using 1
    norm_num
  have mono : Monotone f := monotone_of_hasDerivAt_nonneg
    (f' := fun y => exp y-1-y) deriv (fun y => show 0 ≤ exp y-1-y by linarith [add_one_le_exp y])
  have he := mono hx
  unfold f at he
  rw [exp_zero] at he
  linarith

lemma quadratic_right (x : ℝ) (hx : 0 ≤ x) : exp x ≤ 1+x+x^2/2*exp x := by
  let f := fun y : ℝ => (y^2/2 - 1)*exp y+1+y
  have hd : ∀ y, HasDerivAt f ((y+y^2/2-1)*exp y+1) y := by
    intro y
    have h := (((((((hasDerivAt_id' y).pow 2).div_const 2).sub_const 1).mul
      (hasDerivAt_exp y)).add_const 1).add (hasDerivAt_id' y))
    convert h using 1
    norm_num
    ring
  have mono : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun y => (y+y^2/2-1)*exp y+1) hd
    intro y
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add, neg_add_cancel,exp_zero] at e
    change 0 ≤ (y+y^2/2-1)*exp y+1
    linarith [mul_nonneg (sq_nonneg y) (exp_pos y).le]
  have he := mono hx
  unfold f at he
  rw [exp_zero] at he
  linarith

def capValue (x : ℝ) := if x ≤ 0 then exp x else 1+x
def capSlope (x : ℝ) := if x ≤ 0 then exp x else 1

def capped_taylor_stmt : Prop :=
  ∀ x y : ℝ, capValue (x+y) ≤ capValue x + capSlope x*y +
    capSlope x * (y^2/2 * exp |y|)

theorem capped_taylor : capped_taylor_stmt := by
  intro x y
  have up : 1 ≤ exp |y| := Real.one_le_exp (abs_nonneg _)
  have hq : y^2/2 ≤ y^2/2 * exp |y| := le_mul_of_one_le_right (by positivity) up
  unfold capValue capSlope
  by_cases h : x ≤ 0
  · rw [if_pos h,if_pos h]
    have k : exp y ≤ 1+y+y^2/2 * exp |y| := by
      rcases le_total 0 y with hy|hy
      · rw [abs_of_nonneg hy]
        exact quadratic_right y hy
      linarith [quadratic_left y hy]
    have d := mul_le_mul_of_nonneg_left k (exp_pos x).le
    rw [← exp_add] at d
    split
    · linarith
    linarith [add_one_le_exp (x+y)]
  rw [if_neg h,if_neg h]
  split
  · rename_i ho
    have le : (x+y)^2 ≤ y^2 := by nlinarith
    linarith [quadratic_left (x+y) ho]
  linarith [sq_nonneg y]

def potential (α β s : ℝ) := α/β*capValue (β*s)
def slope (α β s : ℝ) := α*capSlope (β*s)

def episode_increment_stmt : Prop :=
  ∀ α β s B N : ℝ, 0 ≤ α → 0 < β → |B| ≤ 2*N →
    potential α β (s+B) - potential α β s ≤
      slope α β s*B + 2*β*slope α β s*N^2*exp (2*β*N)

theorem episode_increment : episode_increment_stmt := by
  intro α β s B N ha hb he
  have hs : 0 ≤ capSlope (β*s) := by unfold capSlope; split <;> positivity
  have hle : |β*B| ≤ 2*β*N := by rw [abs_mul,abs_of_pos hb]; nlinarith
  have hw : (β*B)^2 ≤ (2*β*N)^2 := by
    rw [← sq_abs (β*B)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hd := mul_le_mul (show (β*B)^2/2 ≤ (2*β*N)^2/2 by linarith)
    (exp_le_exp.mpr hle) (exp_pos _).le (by positivity)
  have hz := mul_le_mul_of_nonneg_left hd hs
  have hc := capped_taylor (β*s) (β*B)
  unfold potential slope
  field_simp
  rw [mul_add β s B, mul_comm β (2:ℝ)]
  linarith [mul_le_mul_of_nonneg_left hc ha, mul_le_mul_of_nonneg_left hz ha]

def positive_account_stmt : Prop :=
  ∀ α β s : ℝ, 0 ≤ α → 0 < β → α * max 0 s ≤ potential α β s

theorem positive_account : positive_account_stmt := by
  intro α β s ha hb
  unfold potential capValue
  split
  · rename_i h
    have hs : s ≤ 0 := nonpos_of_mul_nonpos_right h hb
    rw [max_eq_left hs, mul_zero]; positivity
  · rename_i h
    have hs : 0 < s := pos_of_mul_pos_right (lt_of_not_ge h) hb.le
    rw [max_eq_right hs.le]
    field_simp
    linarith
end Calendar

section Stop
open Real

/-- One conditional expectation comparison, with the draw here
encoding the whole episode. No independence of length and exit
receipt is required. -/
def episode_drift_stmt : Prop :=
  ∀ {A : Type} [Fintype A] (w r B N : A → ℝ) (α β s a : ℝ), Law w →
    0 ≤ α → 0 < β → (∀ i, |B i| ≤ 2*N i) →
    mean w (fun i => r i + slope α β s * B i) ≤ -a * slope α β s →
    2*β * mean w (fun i => N i^2 * exp (2*β*N i)) ≤ a / 2 →
    mean w (fun i => r i + potential α β (s+B i)) + a/2 * slope α β s ≤ potential α β s

theorem episode_drift : episode_drift_stmt := by
  intro A _ w r B N α β s a hw ha hb hn hr hm
  let u := slope α β s
  have hu : 0 ≤ u := by unfold u slope capSlope; split <;> positivity
  have h : mean w (fun i => r i + potential α β (s+B i)) ≤
      mean w (fun i => r i + slope α β s * B i) +
        (2*β)*mean w (fun i => N i^2 * exp (2*β*N i))*slope α β s +
        (∑ i, w i) * potential α β s := by
    unfold mean
    rw [mul_sum, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have e := episode_increment α β s (B i) (N i) ha hb (hn i)
    linarith [mul_le_mul_of_nonneg_left e (hw.1 i)]
  rw [hw.2] at h
  have s0 : 0 ≤ slope α β s := hu
  linarith [mul_le_mul_of_nonneg_right hm s0]

/-- The indicator of an absorbed continuation is charged on actual
dates. Completing the episode early charges it over at most one
episode. -/
def overshoot_stmt : Prop :=
  ∀ (T start finish length : ℕ) (r : ℝ),
    start ≤ finish → finish ≤ start + length → |r| ≤ 2 →
    |((↑(T - start) : ℝ) - ↑(T - finish))*r| ≤ 2*(length:ℝ)

theorem overshoot : overshoot_stmt := by
  intro T start finish n r hs hf hr
  have a : (↑(T-finish) : ℝ) ≤ ↑(T-start) := by exact_mod_cast (show T-finish ≤ T-start by omega)
  have b : (↑(T-start) : ℝ) ≤ ↑(T-finish) + (n:ℝ) := by
    exact_mod_cast (show T-start ≤ T-finish+n by omega)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr a),mul_comm (2:ℝ)]
  exact mul_le_mul (by linarith) hr (abs_nonneg _) (by positivity)

/-- Expected endpoint bounds imply a single bound on excess reward
through calendar date T, identical for all adaptive responses. -/
def calendar_cost_stmt : Prop :=
  ∀ T : ℕ, ∀ (exit account : ℕ → ℝ) (α live M rest initial : ℝ),
    0 < α → (∀ t ≤ T, 0 ≤ account t) →
    (∀ t ≤ T, exit t + account t ≤ initial) → -2 ≤ exit T →
    α * (live - 2*M) ≤ account T →
    rest ≤ (∑ t ∈ range T, exit (t+1)) + 2*M →
    live + rest ≤ T*initial + (initial+2)/α + 4*M

theorem calendar_cost : calendar_cost_stmt := by
  intro T e a α live M rest initial ha hn h hlast hl hr
  have up : ∑ t ∈ range T, e (t+1) ≤ ∑ _ ∈ range T, initial := by
    apply sum_le_sum
    intro t ht
    have le : t+1 ≤ T := mem_range.mp ht
    linarith [h _ le, hn _ le]
  rw [sum_const, nsmul_eq_mul, card_range] at up
  have le : live-2*M ≤ (initial+2)/α := by
    apply (le_div_iff₀ ha).mpr
    linarith [h T le_rfl]
  linarith

def prefix_test_stmt : Prop :=
  ∀ (N T flag : ℕ) (f : ℕ → ℝ) (c α : ℝ), 0 ≤ c → 0 ≤ α →
    (∀ k, f k ≤ c) →
    (∀ k, N ≤ k → k < flag → (∑ i ∈ range k, f i) ≤ α*k) →
    (∑ i ∈ range (min flag T), f i) ≤ c*(N+1:ℝ)+α*T

theorem prefix_test : prefix_test_stmt := by
  intro N T flag f c α hc ha hb hp
  obtain he|he := Nat.eq_zero_or_pos (min flag T)
  · rw [he,range_zero,sum_empty]; positivity
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have h1 : k < flag := by omega
  have h2 : (k:ℝ) ≤ T := by exact_mod_cast (show k ≤ T by omega)
  rw [hk,sum_range_succ]
  by_cases h : N ≤ k
  · linarith [hp k h h1,hb k,mul_le_mul_of_nonneg_left h2 ha,
      mul_nonneg hc (show (0:ℝ) ≤ N by positivity)]
  have hx : ∑ i ∈ range k, f i ≤ ∑ _ ∈ range k, c := sum_le_sum fun i _ => hb i
  rw [sum_const, nsmul_eq_mul, card_range] at hx
  have h3 : (k:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge h)
  linarith [mul_le_mul_of_nonneg_left h3 hc,hb k,mul_nonneg ha (show (0:ℝ) ≤ T by positivity)]

def anchor_bias_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {P : Kernel S} (o : S) (h : Proper (cut P o))
    (g : S → ℝ) (v : ℝ),
    ∑ s, occupation h o s * g s = v * ∑ s, occupation h o s →
    ∃ b : S → ℝ, b o = 0 ∧ ∀ s, b s = g s-v + ∑ t, P s t * b t

theorem anchor_bias : anchor_bias_stmt := by
  intro S _ P o h g v he
  let b := solve h (fun i => g i-v)
  have hz : b o = 0 := by
    unfold b
    rw [occupation_formula]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [he]
    ring
  refine ⟨b,hz,?_⟩
  intro s
  have e : b s - ∑ t, cut P o s t * b t = g s-v :=
    congrFun (solve_eq h (fun i => g i-v)) s
  have hu : ∑ t, cut P o s t * b t = ∑ t, P s t * b t := by
    apply sum_congr rfl
    intro t _
    by_cases ht : t = o <;> simp [cut,ht,hz]
  linarith
end Stop

section Compose

/-- The law of the public entry history may depend on the initial
state, player, deviation, horizon and on the chosen pair of profiles.
The residual strategy is allowed to use the entire entry history. -/
structure BoundaryLaw (S D : Type) (T : ℕ) where
  count : ℕ
  w : Fin count → ℝ
  law : Law w
  state : Fin count → S
  response : Fin count → Option D
  left : Fin count → ℕ
  le : ∀ h, left h ≤ T

/-- The functional returns expected cumulative payoff. None denotes
compliance. The choice for a tolerance is made before all
quantifiers over starts, players, horizons and unilateral deviations. -/
structure Payoffs (S I D P : Type) where
  value : S → I → ℝ
  total : P → S → I → Option D → ℕ → ℝ

variable {S R I D E P Q : Type}

def LegalComparison {D : Type} (d : Option D) (ε : ℝ) :=
  ε = 1 ∨ (d = none ∧ ε = -1)

def error (F : Payoffs S I D P) (p : P) (s : S) (i : I) (d : Option D) (T : ℕ) (ε : ℝ) :=
  ε * (F.total p s i d T - T * F.value s i)

def Bound (F : Payoffs S I D P) (p : P) (η C : ℝ) : Prop :=
  ∀ s i d T ε, LegalComparison d ε → error F p s i d T ε ≤ η*T + C

def Achievable (F : Payoffs S I D P) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ p C, Bound F p η C

def Uniform (F : Payoffs S I D P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p T₀, ∀ T : ℕ, T₀ ≤ T →
    ∀ i s d, F.total p s i (some d) T / (T:ℝ) ≤ F.total p s i none T / (T:ℝ) + ε

def Replaces (F : Payoffs S I D P) (G : Payoffs R I E Q)
    (J : Payoffs S I D (P × Q)) (C : ℝ) : Prop :=
  ∀ p q s i d T ε, LegalComparison d ε → ∃ b : BoundaryLaw R E T,
    (∀ h, LegalComparison (b.response h) ε) ∧
    error J (p,q) s i d T ε ≤ error F p s i d T ε + C +
      ∑ h, b.w h * error G q (b.state h) i (b.response h) (b.left h) ε

def entry_error_stmt : Prop :=
  ∀ {R I E Q : Type} (G : Payoffs R I E Q) (q : Q) (η C : ℝ),
    0 ≤ η → Bound G q η C → ∀ (T : ℕ) (b : BoundaryLaw R E T) (i : I) (ε : ℝ),
      (∀ h, LegalComparison (b.response h) ε) →
      ∑ h, b.w h * error G q (b.state h) i (b.response h) (b.left h) ε ≤ η*T + C

theorem entry_error : entry_error_stmt := by
  intro R I E Q G q η C hη hg T b i ε hd
  have h : ∀ r, error G q (b.state r) i (b.response r) (b.left r) ε ≤ η*T + C := by
    intro r
    have le : (b.left r : ℝ) ≤ T := by exact_mod_cast b.le r
    linarith [hg (b.state r) i (b.response r) (b.left r) ε (hd r),
      mul_le_mul_of_nonneg_left le hη]
  have k := sum_le_sum (s := univ) fun r _ =>
    mul_le_mul_of_nonneg_left (h r) (b.law.1 r)
  rw [← sum_mul, b.law.2, one_mul] at k
  exact k

def splice_stmt : Prop :=
  ∀ {S R I D E P Q : Type} (F : Payoffs S I D P) (G : Payoffs R I E Q)
    (J : Payoffs S I D (P × Q)) (C : ℝ),
    Replaces F G J C → Achievable F → Achievable G → Achievable J

theorem splice : splice_stmt := by
  intro S R I D E P Q F G J C h hf hg η hη
  obtain ⟨p,A,hp⟩ := hf (η/2) (by linarith)
  obtain ⟨q,B,hq⟩ := hg (η/2) (by linarith)
  refine ⟨(p,q),A+B+C,?_⟩
  intro s i d T ε hd
  obtain ⟨b,hb,he⟩ := h p q s i d T ε hd
  linarith [hp s i d T ε hd,entry_error G q (η/2) B (by linarith) hq T b i ε hb]

def common_horizon_stmt : Prop :=
  ∀ {S I D P : Type} (F : Payoffs S I D P), Achievable F → Uniform F

theorem common_horizon : common_horizon_stmt := by
  intro S I D P F h ε hε
  obtain ⟨p,C,hp⟩ := h (ε/4) (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (4*C / ε)
  refine ⟨p,N+1,?_⟩
  intro T hT i s d
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hc : 4*C < T*ε := (div_lt_iff₀ hε).mp
    (hN.trans_le (by exact_mod_cast (show N ≤ T by omega)))
  have upper := hp s i (some d) T 1 (Or.inl rfl)
  have lower := hp s i none T (-1) (Or.inr ⟨rfl,rfl⟩)
  unfold error at upper lower
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ ht]
  linarith

def bounded_early_stmt : Prop :=
  ∀ {S I D P : Type} (F : Payoffs S I D P) (p : P) (η : ℝ) (N : ℕ), 0 ≤ η →
    (∀ s i d T ε, LegalComparison d ε → error F p s i d T ε ≤ T) →
    (∀ T : ℕ, N ≤ T → ∀ s i d ε, LegalComparison d ε → error F p s i d T ε ≤ η*T) →
    Bound F p η (N:ℝ)

theorem bounded_early : bounded_early_stmt := by
  intro S I D P F p η N hη hb hl s i d T ε hd
  rcases le_total N T with h|h
  · linarith [hl T h s i d ε hd, show (0:ℝ) ≤ N by positivity]
  have le : (T:ℝ) ≤ N := by exact_mod_cast h
  linarith [hb s i d T ε hd,mul_nonneg hη (show (0:ℝ) ≤ T by positivity)]
end Compose

end

end StrategicExcursions

-- Public statement comparisons and dependency reports.
example : StrategicExcursions.stop_transient_stmt := StrategicExcursions.stop_transient
#print axioms StrategicExcursions.stop_transient
example : StrategicExcursions.full_mass_stmt := StrategicExcursions.full_mass
#print axioms StrategicExcursions.full_mass
example : StrategicExcursions.shrink_stmt := StrategicExcursions.shrink
#print axioms StrategicExcursions.shrink
example : StrategicExcursions.strict_block_stmt := StrategicExcursions.strict_block
#print axioms StrategicExcursions.strict_block
example : StrategicExcursions.return_criterion_stmt := StrategicExcursions.return_criterion
#print axioms StrategicExcursions.return_criterion
example : StrategicExcursions.mixture_step_stmt := StrategicExcursions.mixture_step
#print axioms StrategicExcursions.mixture_step
example : StrategicExcursions.geometric_clock_stmt := StrategicExcursions.geometric_clock
#print axioms StrategicExcursions.geometric_clock
example : StrategicExcursions.common_budget_stmt := StrategicExcursions.common_budget
#print axioms StrategicExcursions.common_budget
example : StrategicExcursions.mixed_proper_stmt := StrategicExcursions.mixed_proper
#print axioms StrategicExcursions.mixed_proper
example : StrategicExcursions.maximum_principle_stmt := StrategicExcursions.maximum_principle
#print axioms StrategicExcursions.maximum_principle
example : StrategicExcursions.occupation_formula_stmt := StrategicExcursions.occupation_formula
#print axioms StrategicExcursions.occupation_formula
example : StrategicExcursions.balance_stmt := StrategicExcursions.balance
#print axioms StrategicExcursions.balance
example : StrategicExcursions.response_change_stmt := StrategicExcursions.response_change
#print axioms StrategicExcursions.response_change
example : StrategicExcursions.balance_transport_stmt := StrategicExcursions.balance_transport
#print axioms StrategicExcursions.balance_transport
example : StrategicExcursions.budget_bound_stmt := StrategicExcursions.budget_bound
#print axioms StrategicExcursions.budget_bound
example : StrategicExcursions.occupation_continuity_stmt := StrategicExcursions.occupation_continuity
#print axioms StrategicExcursions.occupation_continuity
example : StrategicExcursions.response_upper_stmt := StrategicExcursions.response_upper
#print axioms StrategicExcursions.response_upper
example : StrategicExcursions.mix_nesting_stmt := StrategicExcursions.mix_nesting
#print axioms StrategicExcursions.mix_nesting
example : StrategicExcursions.occupied_stmt := StrategicExcursions.occupied
#print axioms StrategicExcursions.occupied
example : StrategicExcursions.full_visit_stmt := StrategicExcursions.full_visit
#print axioms StrategicExcursions.full_visit
example : StrategicExcursions.deterministic_unique_stmt := StrategicExcursions.deterministic_unique
#print axioms StrategicExcursions.deterministic_unique
example : StrategicExcursions.visit_error_stmt := StrategicExcursions.visit_error
#print axioms StrategicExcursions.visit_error
example : StrategicExcursions.comparison_stmt := StrategicExcursions.comparison
#print axioms StrategicExcursions.comparison
example : StrategicExcursions.controlled_comparison_stmt := StrategicExcursions.controlled_comparison
#print axioms StrategicExcursions.controlled_comparison
example : StrategicExcursions.finite_comparison_stmt := StrategicExcursions.finite_comparison
#print axioms StrategicExcursions.finite_comparison
example : StrategicExcursions.rectangle_linear_stmt := StrategicExcursions.rectangle_linear
#print axioms StrategicExcursions.rectangle_linear
example : StrategicExcursions.rectangle_move_stmt := StrategicExcursions.rectangle_move
#print axioms StrategicExcursions.rectangle_move
example : StrategicExcursions.ordinary_row_stmt := StrategicExcursions.ordinary_row
#print axioms StrategicExcursions.ordinary_row
example : StrategicExcursions.priced_row_stmt := StrategicExcursions.priced_row
#print axioms StrategicExcursions.priced_row
example : StrategicExcursions.active_row_stmt := StrategicExcursions.active_row
#print axioms StrategicExcursions.active_row
example : StrategicExcursions.simultaneous_floor_stmt := StrategicExcursions.simultaneous_floor
#print axioms StrategicExcursions.simultaneous_floor
example : StrategicExcursions.dual_menu_stmt := StrategicExcursions.dual_menu
#print axioms StrategicExcursions.dual_menu
example : StrategicExcursions.shortfall_identity_stmt := StrategicExcursions.shortfall_identity
#print axioms StrategicExcursions.shortfall_identity
example : StrategicExcursions.weighted_tests_stmt := StrategicExcursions.weighted_tests
#print axioms StrategicExcursions.weighted_tests
example : StrategicExcursions.centered_stmt := StrategicExcursions.centered
#print axioms StrategicExcursions.centered
example : StrategicExcursions.menu_selection_stmt := StrategicExcursions.menu_selection
#print axioms StrategicExcursions.menu_selection
example : StrategicExcursions.unique_split_stmt := StrategicExcursions.unique_split
#print axioms StrategicExcursions.unique_split
example : StrategicExcursions.fourth_order_stmt := StrategicExcursions.fourth_order
#print axioms StrategicExcursions.fourth_order
example : StrategicExcursions.binding_shortfall_stmt := StrategicExcursions.binding_shortfall
#print axioms StrategicExcursions.binding_shortfall
example : StrategicExcursions.positive_alternative_stmt := StrategicExcursions.positive_alternative
#print axioms StrategicExcursions.positive_alternative
example : StrategicExcursions.current_terms_stmt := StrategicExcursions.current_terms
#print axioms StrategicExcursions.current_terms
example : StrategicExcursions.injected_hazard_stmt := StrategicExcursions.injected_hazard
#print axioms StrategicExcursions.injected_hazard
example : StrategicExcursions.injected_score_stmt := StrategicExcursions.injected_score
#print axioms StrategicExcursions.injected_score
example : StrategicExcursions.floor_exclusion_stmt := StrategicExcursions.floor_exclusion
#print axioms StrategicExcursions.floor_exclusion
example : StrategicExcursions.label_tests_stmt := StrategicExcursions.label_tests
#print axioms StrategicExcursions.label_tests
example : StrategicExcursions.public_history_stmt := StrategicExcursions.public_history
#print axioms StrategicExcursions.public_history
example : StrategicExcursions.bayes_leaf_stmt := StrategicExcursions.bayes_leaf
#print axioms StrategicExcursions.bayes_leaf
example : StrategicExcursions.bayes_bound_stmt := StrategicExcursions.bayes_bound
#print axioms StrategicExcursions.bayes_bound
example : StrategicExcursions.rounding_stmt := StrategicExcursions.rounding
#print axioms StrategicExcursions.rounding
example : StrategicExcursions.floor_cost_stmt := StrategicExcursions.floor_cost
#print axioms StrategicExcursions.floor_cost
example : StrategicExcursions.terminal_nonexpansion_stmt := StrategicExcursions.terminal_nonexpansion
#print axioms StrategicExcursions.terminal_nonexpansion
example : StrategicExcursions.lower_corner_stmt := StrategicExcursions.lower_corner
#print axioms StrategicExcursions.lower_corner
example : StrategicExcursions.price_step_stmt := StrategicExcursions.price_step
#print axioms StrategicExcursions.price_step
example : StrategicExcursions.short_step_stmt := StrategicExcursions.short_step
#print axioms StrategicExcursions.short_step
example : StrategicExcursions.block_budget_stmt := StrategicExcursions.block_budget
#print axioms StrategicExcursions.block_budget
example : StrategicExcursions.balance_test_stmt := StrategicExcursions.balance_test
#print axioms StrategicExcursions.balance_test
example : StrategicExcursions.signal_gap_stmt := StrategicExcursions.signal_gap
#print axioms StrategicExcursions.signal_gap
example : StrategicExcursions.price_barrier_stmt := StrategicExcursions.price_barrier
#print axioms StrategicExcursions.price_barrier
example : StrategicExcursions.closed_cut_stmt := StrategicExcursions.closed_cut
#print axioms StrategicExcursions.closed_cut
example : StrategicExcursions.regular_incidence_stmt := StrategicExcursions.regular_incidence
#print axioms StrategicExcursions.regular_incidence
example : StrategicExcursions.residual_contact_stmt := StrategicExcursions.residual_contact
#print axioms StrategicExcursions.residual_contact
example : StrategicExcursions.clopen_side_stmt := StrategicExcursions.clopen_side
#print axioms StrategicExcursions.clopen_side
example : StrategicExcursions.first_loss_stmt := StrategicExcursions.first_loss
#print axioms StrategicExcursions.first_loss
example : StrategicExcursions.transfer_all_stmt := StrategicExcursions.transfer_all
#print axioms StrategicExcursions.transfer_all
example : StrategicExcursions.unit_count_stmt := StrategicExcursions.unit_count
#print axioms StrategicExcursions.unit_count
example : StrategicExcursions.interior_cut_stmt := StrategicExcursions.interior_cut
#print axioms StrategicExcursions.interior_cut
example : StrategicExcursions.regions_exist_stmt := StrategicExcursions.regions_exist
#print axioms StrategicExcursions.regions_exist
example : StrategicExcursions.tiles_exist_stmt := StrategicExcursions.tiles_exist
#print axioms StrategicExcursions.tiles_exist
example : StrategicExcursions.first_level_stmt := StrategicExcursions.first_level
#print axioms StrategicExcursions.first_level
example : StrategicExcursions.rank_drop_stmt := StrategicExcursions.rank_drop
#print axioms StrategicExcursions.rank_drop
example : StrategicExcursions.descent_incidence_stmt := StrategicExcursions.descent_incidence
#print axioms StrategicExcursions.descent_incidence
example : StrategicExcursions.smaller_crossing_stmt := StrategicExcursions.smaller_crossing
#print axioms StrategicExcursions.smaller_crossing
example : StrategicExcursions.degree_transfer_stmt := StrategicExcursions.degree_transfer
#print axioms StrategicExcursions.degree_transfer
example : StrategicExcursions.flat_closed_stmt := StrategicExcursions.flat_closed
#print axioms StrategicExcursions.flat_closed
example : StrategicExcursions.basin_closure_stmt := StrategicExcursions.basin_closure
#print axioms StrategicExcursions.basin_closure
example : StrategicExcursions.first_contact_stmt := StrategicExcursions.first_contact
#print axioms StrategicExcursions.first_contact
example : StrategicExcursions.exclude_local_minima_stmt := StrategicExcursions.exclude_local_minima
#print axioms StrategicExcursions.exclude_local_minima
example : StrategicExcursions.example_count_stmt := StrategicExcursions.example_count
#print axioms StrategicExcursions.example_count
example : StrategicExcursions.switch_visit_stmt := StrategicExcursions.switch_visit
#print axioms StrategicExcursions.switch_visit
example : StrategicExcursions.capped_taylor_stmt := StrategicExcursions.capped_taylor
#print axioms StrategicExcursions.capped_taylor
example : StrategicExcursions.episode_increment_stmt := StrategicExcursions.episode_increment
#print axioms StrategicExcursions.episode_increment
example : StrategicExcursions.positive_account_stmt := StrategicExcursions.positive_account
#print axioms StrategicExcursions.positive_account
example : StrategicExcursions.episode_drift_stmt := StrategicExcursions.episode_drift
#print axioms StrategicExcursions.episode_drift
example : StrategicExcursions.overshoot_stmt := StrategicExcursions.overshoot
#print axioms StrategicExcursions.overshoot
example : StrategicExcursions.calendar_cost_stmt := StrategicExcursions.calendar_cost
#print axioms StrategicExcursions.calendar_cost
example : StrategicExcursions.prefix_test_stmt := StrategicExcursions.prefix_test
#print axioms StrategicExcursions.prefix_test
example : StrategicExcursions.anchor_bias_stmt := StrategicExcursions.anchor_bias
#print axioms StrategicExcursions.anchor_bias
example : StrategicExcursions.entry_error_stmt := StrategicExcursions.entry_error
#print axioms StrategicExcursions.entry_error
example : StrategicExcursions.splice_stmt := StrategicExcursions.splice
#print axioms StrategicExcursions.splice
example : StrategicExcursions.common_horizon_stmt := StrategicExcursions.common_horizon
#print axioms StrategicExcursions.common_horizon
example : StrategicExcursions.bounded_early_stmt := StrategicExcursions.bounded_early
#print axioms StrategicExcursions.bounded_early

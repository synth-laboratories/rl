import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false


namespace FrontierRL.MEMDPThreshold506

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

noncomputable section

-- Section 1: Exact Finite Rational MEMDP Model (Matching question.json Verbatim)

structure RationalMEMDP where
  S : Type
  A : Type
  E : Type
  [fintypeS : Fintype S]
  [decEqS : DecidableEq S]
  [nonemptyS : Nonempty S]
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  [nonemptyA : Nonempty A]
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  [nonemptyE : Nonempty E]
  s₀ : S
  P : E → S → A → S → ℚ
  P_nonneg : ∀ e s a s', 0 ≤ P e s a s'
  P_sum_one : ∀ e s a, ∑ s' : S, P e s a s' = 1
  prio : S → ℕ

attribute [instance] RationalMEMDP.fintypeS RationalMEMDP.decEqS RationalMEMDP.nonemptyS
  RationalMEMDP.fintypeA RationalMEMDP.decEqA RationalMEMDP.nonemptyA
  RationalMEMDP.fintypeE RationalMEMDP.decEqE RationalMEMDP.nonemptyE

lemma RationalMEMDP.P_le_one (M : RationalMEMDP) (e : M.E) (s : M.S) (a : M.A) (s' : M.S) :
    M.P e s a s' ≤ 1 := by
  have h := Finset.single_le_sum (f := fun x : M.S => M.P e s a x)
    (fun x _ => M.P_nonneg e s a x) (Finset.mem_univ s')
  linarith [M.P_sum_one e s a]

-- Finite state-action histories: Hist S A k represents (s_0, a_0, ..., a_{k-1}, s_k).
inductive Hist (S A : Type) : ℕ → Type
  | nil (s : S) : Hist S A 0
  | snoc {k : ℕ} (h : Hist S A k) (a : A) (s : S) : Hist S A (k + 1)

namespace Hist

variable {S A : Type}

def last : {k : ℕ} → Hist S A k → S
  | 0, nil s => s
  | _ + 1, snoc _ _ s => s

def first : {k : ℕ} → Hist S A k → S
  | 0, nil s => s
  | _ + 1, snoc h _ _ => h.first

def states : {k : ℕ} → Hist S A k → List S
  | 0, nil s => [s]
  | _ + 1, snoc h _ s => h.states ++ [s]

def visits [DecidableEq S] (target : S) : {k : ℕ} → Hist S A k → Bool
  | 0, nil s => decide (s = target)
  | _ + 1, snoc h _ s => h.visits target || decide (s = target)

def allStates (p : S → Prop) : {k : ℕ} → Hist S A k → Prop
  | 0, nil s => p s
  | _ + 1, snoc h _ s => h.allStates p ∧ p s

instance instDecidableAllStates (p : S → Prop) [DecidablePred p] :
    ∀ {k : ℕ} (h : Hist S A k), Decidable (h.allStates p)
  | 0, nil s => inferInstanceAs (Decidable (p s))
  | _ + 1, snoc h _ s =>
      letI := instDecidableAllStates p h
      inferInstanceAs (Decidable (h.allStates p ∧ p s))

def prepend (s₀ : S) (a₀ : A) : {k : ℕ} → Hist S A k → Hist S A (k + 1)
  | 0, nil s => snoc (nil s₀) a₀ s
  | _ + 1, snoc h a s => snoc (prepend s₀ a₀ h) a s

@[simp] lemma last_prepend (s₀ : S) (a₀ : A) :
    ∀ {k : ℕ} (h : Hist S A k), (prepend s₀ a₀ h).last = h.last
  | 0, nil _ => rfl
  | _ + 1, snoc _ _ _ => rfl

@[simp] lemma first_prepend (s₀ : S) (a₀ : A) :
    ∀ {k : ℕ} (h : Hist S A k), (prepend s₀ a₀ h).first = s₀
  | 0, nil _ => rfl
  | _ + 1, snoc h _ _ => first_prepend s₀ a₀ h

lemma states_prepend (s₀ : S) (a₀ : A) :
    ∀ {k : ℕ} (h : Hist S A k), (prepend s₀ a₀ h).states = s₀ :: h.states
  | 0, nil _ => rfl
  | _ + 1, snoc h _ s => by simp [prepend, states, states_prepend s₀ a₀ h]

lemma visits_prepend [DecidableEq S] (target s₀ : S) (a₀ : A) (hs₀ : s₀ ≠ target) :
    ∀ {k : ℕ} (h : Hist S A k), (prepend s₀ a₀ h).visits target = h.visits target
  | 0, nil s => by simp [prepend, visits, hs₀]
  | _ + 1, snoc h _ s => by simp [prepend, visits, visits_prepend target s₀ a₀ hs₀ h]

def equivZero : Hist S A 0 ≃ S where
  toFun | nil s => s
  invFun s := nil s
  left_inv | nil _ => rfl
  right_inv _ := rfl

def equivSucc (k : ℕ) : Hist S A (k + 1) ≃ Hist S A k × A × S where
  toFun | snoc h a s => (h, a, s)
  invFun x := snoc x.1 x.2.1 x.2.2
  left_inv | snoc _ _ _ => rfl
  right_inv _ := rfl

def unprepend : {k : ℕ} → Hist S A (k + 1) → S × A × Hist S A k
  | 0, snoc (nil s₀) a₀ s₁ => (s₀, a₀, nil s₁)
  | _ + 1, snoc h a s =>
      let r := unprepend h
      (r.1, r.2.1, snoc r.2.2 a s)

lemma prepend_unprepend :
    ∀ {k : ℕ} (h : Hist S A (k + 1)),
      prepend (unprepend h).1 (unprepend h).2.1 (unprepend h).2.2 = h
  | 0, snoc (nil _) _ _ => rfl
  | _ + 1, snoc h a s => by
      simp only [unprepend, prepend]
      rw [prepend_unprepend h]

lemma unprepend_prepend (s₀ : S) (a₀ : A) :
    ∀ {k : ℕ} (h : Hist S A k), unprepend (prepend s₀ a₀ h) = (s₀, a₀, h)
  | 0, nil _ => rfl
  | _ + 1, snoc h a s => by
      simp only [prepend, unprepend, unprepend_prepend s₀ a₀ h]

def equivPrepend (k : ℕ) : Hist S A (k + 1) ≃ S × A × Hist S A k where
  toFun := unprepend
  invFun x := prepend x.1 x.2.1 x.2.2
  left_inv := prepend_unprepend
  right_inv x := unprepend_prepend x.1 x.2.1 x.2.2

instance instDecidableEq [DecidableEq S] [DecidableEq A] :
    ∀ {k : ℕ}, DecidableEq (Hist S A k)
  | 0 => Equiv.decidableEq equivZero
  | k + 1 =>
      letI := instDecidableEq (k := k)
      Equiv.decidableEq (equivSucc k)

instance instFintype [Fintype S] [Fintype A] : ∀ {k : ℕ}, Fintype (Hist S A k)
  | 0 => Fintype.ofEquiv S equivZero.symm
  | k + 1 =>
      letI := instFintype (k := k)
      Fintype.ofEquiv (Hist S A k × A × S) (equivSucc k).symm

-- Take the prefix of length r (when r ≤ k)
def take : {k : ℕ} → (r : ℕ) → r ≤ k → Hist S A k → Hist S A r
  | _, r, hr, nil s => by
      have : r = 0 := Nat.eq_zero_of_le_zero hr
      subst this
      exact nil s
  | k + 1, r, hr, snoc h a s =>
      if hlt : r ≤ k then take r hlt h
      else by
        have : r = k + 1 := by omega
        subst this
        exact snoc h a s

@[simp] lemma take_self : ∀ {k : ℕ} (h : Hist S A k), take k le_rfl h = h
  | 0, nil _ => rfl
  | k + 1, snoc h a s => by simp [take]

lemma take_snoc_of_le {k r : ℕ} (hr : r ≤ k) (h : Hist S A k) (a : A) (s : S) :
    take r (Nat.le_succ_of_le hr) (snoc h a s) = take r hr h := by
  simp [take, hr]

lemma take_take :
    ∀ {k r₁ r₂ : ℕ} (h₁ : r₁ ≤ r₂) (h₂ : r₂ ≤ k) (h : Hist S A k),
      take r₁ h₁ (take r₂ h₂ h) = take r₁ (h₁.trans h₂) h
  | 0, r₁, r₂, h₁, h₂, nil s => by
      have hr₂ : r₂ = 0 := Nat.eq_zero_of_le_zero h₂
      have hr₁ : r₁ = 0 := Nat.eq_zero_of_le_zero (h₁.trans h₂)
      subst hr₁; subst hr₂; rfl
  | k + 1, r₁, r₂, h₁, h₂, snoc h a s => by
      by_cases hlt₂ : r₂ ≤ k
      · rw [take_snoc_of_le hlt₂, take_snoc_of_le (h₁.trans hlt₂)]
        exact take_take h₁ hlt₂ h
      · have hr₂ : r₂ = k + 1 := by omega
        subst hr₂
        rw [take_self]

def IsPrefix {k₁ k₂ : ℕ} (h₁ : Hist S A k₁) (h₂ : Hist S A k₂) : Prop :=
  ∃ hr : k₁ ≤ k₂, take k₁ hr h₂ = h₁

instance instDecidableIsPrefix [DecidableEq S] [DecidableEq A]
    {k₁ k₂ : ℕ} (h₁ : Hist S A k₁) (h₂ : Hist S A k₂) :
    Decidable (IsPrefix h₁ h₂) :=
  if hr : k₁ ≤ k₂ then
    if heq : take k₁ hr h₂ = h₁ then isTrue ⟨hr, heq⟩
    else isFalse (fun ⟨_, h⟩ => heq h)
  else isFalse (fun ⟨h, _⟩ => hr h)

lemma isPrefix_same_len {k : ℕ} (h₁ h₂ : Hist S A k) :
    IsPrefix h₁ h₂ ↔ h₂ = h₁ := by
  constructor
  · rintro ⟨_, heq⟩
    simpa [take_self] using heq
  · rintro rfl
    exact ⟨le_rfl, take_self h₂⟩

lemma isPrefix_snoc_of_isPrefix {k₁ k₂ : ℕ} {h₁ : Hist S A k₁} {h₂ : Hist S A k₂}
    (hp : IsPrefix h₁ h₂) (a : A) (s : S) : IsPrefix h₁ (snoc h₂ a s) := by
  rcases hp with ⟨hr, rfl⟩
  exact ⟨Nat.le_succ_of_le hr, take_snoc_of_le hr h₂ a s⟩

lemma isPrefix_trans {k₁ k₂ k₃ : ℕ} {h₁ : Hist S A k₁} {h₂ : Hist S A k₂} {h₃ : Hist S A k₃}
    (h₁₂ : IsPrefix h₁ h₂) (h₂₃ : IsPrefix h₂ h₃) : IsPrefix h₁ h₃ := by
  rcases h₁₂ with ⟨r₁, rfl⟩
  rcases h₂₃ with ⟨r₂, rfl⟩
  exact ⟨r₁.trans r₂, (take_take r₁ r₂ h₃).symm⟩

lemma isPrefix_succ_iff {k₁ j : ℕ} (h₁ : Hist S A k₁) (h₂ : Hist S A (k₁ + 1 + j)) :
    IsPrefix h₁ h₂ ↔ ∃ a s, IsPrefix (snoc h₁ a s) h₂ := by
  constructor
  · rintro ⟨_, heq⟩
    have hle : k₁ + 1 ≤ k₁ + 1 + j := Nat.le_add_right _ _
    cases hsub : take (k₁ + 1) hle h₂ with
    | snoc h' a s =>
        refine ⟨a, s, hle, ?_⟩
        have h1 : take k₁ (Nat.le_succ k₁) (take (k₁ + 1) hle h₂) = h₁ := by
          rw [take_take]; exact heq
        rw [hsub, take_snoc_of_le le_rfl, take_self] at h1
        rw [hsub, h1]
  · rintro ⟨a, s, h⟩
    exact isPrefix_trans ⟨Nat.le_succ k₁, by simp [take_snoc_of_le]⟩ h

lemma isPrefix_snoc_unique {k₁ k₂ : ℕ} {h₁ : Hist S A k₁} {a₁ a₂ : A} {s₁ s₂ : S}
    {h₂ : Hist S A k₂} (p₁ : IsPrefix (snoc h₁ a₁ s₁) h₂) (p₂ : IsPrefix (snoc h₁ a₂ s₂) h₂) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  rcases p₁ with ⟨_, heq₁⟩
  rcases p₂ with ⟨_, heq₂⟩
  have h : snoc h₁ a₁ s₁ = snoc h₁ a₂ s₂ := heq₁.symm.trans heq₂
  cases h
  exact ⟨rfl, rfl⟩

end Hist

-- Behavioral randomized strategies using full state-action histories
structure Strategy (S A : Type) [Fintype A] where
  prob : ∀ {k : ℕ}, Hist S A k → A → ℝ
  prob_nonneg : ∀ {k : ℕ} (h : Hist S A k) (a : A), 0 ≤ prob h a
  prob_sum_one : ∀ {k : ℕ} (h : Hist S A k), ∑ a : A, prob h a = 1

namespace Strategy

variable {S A : Type} [Fintype A]

lemma prob_le_one (σ : Strategy S A) {k : ℕ} (h : Hist S A k) (a : A) :
    σ.prob h a ≤ 1 := by
  have hle := Finset.single_le_sum (f := fun x : A => σ.prob h x)
    (fun x _ => σ.prob_nonneg h x) (Finset.mem_univ a)
  linarith [σ.prob_sum_one h]

def IsStateHistoryOnly (σ : Strategy S A) : Prop :=
  ∀ {k : ℕ} (h₁ h₂ : Hist S A k), h₁.states = h₂.states → σ.prob h₁ = σ.prob h₂

def shift (s₀ : S) (a₀ : A) (σ : Strategy S A) : Strategy S A where
  prob h a := σ.prob (Hist.prepend s₀ a₀ h) a
  prob_nonneg _ a := σ.prob_nonneg _ a
  prob_sum_one _ := σ.prob_sum_one _

def det [DecidableEq A] (a₀ : A) : Strategy S A where
  prob _ a := if a = a₀ then 1 else 0
  prob_nonneg _ a := by split_ifs <;> norm_num
  prob_sum_one _ := by simp

lemma det_isStateHistoryOnly [DecidableEq A] (a₀ : A) :
    (det (S := S) a₀).IsStateHistoryOnly := by
  intro _ _ _ _
  rfl

instance instNonempty [DecidableEq A] [Nonempty A] : Nonempty (Strategy S A) :=
  ⟨det (Classical.arbitrary A)⟩

instance instNonemptyStateOnly [DecidableEq A] [Nonempty A] :
    Nonempty { σ : Strategy S A // σ.IsStateHistoryOnly } :=
  ⟨⟨det (Classical.arbitrary A), det_isStateHistoryOnly _⟩⟩

end Strategy

-- Strategy factor R_σ(h) and environment factor Q_e(h)
def stratFactor {S A : Type} [Fintype A] (σ : Strategy S A) : {k : ℕ} → Hist S A k → ℝ
  | 0, .nil _ => 1
  | _ + 1, .snoc h a _ => stratFactor σ h * σ.prob h a

def envFactor {S A : Type} (P : S → A → S → ℚ) : {k : ℕ} → Hist S A k → ℝ
  | 0, .nil _ => 1
  | _ + 1, .snoc h a s' => envFactor P h * (P h.last a s' : ℝ)

lemma stratFactor_nonneg {S A : Type} [Fintype A] (σ : Strategy S A) :
    ∀ {k : ℕ} (h : Hist S A k), 0 ≤ stratFactor σ h
  | 0, .nil _ => zero_le_one
  | _ + 1, .snoc h a _ => mul_nonneg (stratFactor_nonneg σ h) (σ.prob_nonneg h a)

lemma stratFactor_le_one {S A : Type} [Fintype A] (σ : Strategy S A) :
    ∀ {k : ℕ} (h : Hist S A k), stratFactor σ h ≤ 1
  | 0, .nil _ => le_rfl
  | _ + 1, .snoc h a _ => by
      calc stratFactor σ h * σ.prob h a
          ≤ 1 * 1 := mul_le_mul (stratFactor_le_one σ h) (σ.prob_le_one h a)
              (σ.prob_nonneg h a) zero_le_one
        _ = 1 := one_mul 1

lemma envFactor_nonneg {S A : Type} (P : S → A → S → ℚ)
    (hP : ∀ s a s', 0 ≤ P s a s') :
    ∀ {k : ℕ} (h : Hist S A k), 0 ≤ envFactor P h
  | 0, .nil _ => zero_le_one
  | _ + 1, .snoc h a s' =>
      mul_nonneg (envFactor_nonneg P hP h) (by exact_mod_cast hP h.last a s')

lemma stratFactor_prepend {S A : Type} [Fintype A] (σ : Strategy S A) (s₀ : S) (a₀ : A) :
    ∀ {k : ℕ} (h : Hist S A k),
      stratFactor σ (Hist.prepend s₀ a₀ h) =
        σ.prob (.nil s₀) a₀ * stratFactor (σ.shift s₀ a₀) h
  | 0, .nil _ => by simp [Hist.prepend, stratFactor]
  | _ + 1, .snoc h a _ => by
      simp only [Hist.prepend, stratFactor]
      rw [stratFactor_prepend σ s₀ a₀ h, mul_assoc]
      rfl

lemma envFactor_prepend {S A : Type} (P : S → A → S → ℚ) (s₀ : S) (a₀ : A) :
    ∀ {k : ℕ} (h : Hist S A k),
      envFactor P (Hist.prepend s₀ a₀ h) =
        (P s₀ a₀ h.first : ℝ) * envFactor P h
  | 0, .nil _ => by simp [Hist.prepend, Hist.first, Hist.last, envFactor]
  | _ + 1, .snoc h a _ => by
      simp only [Hist.prepend, Hist.first, Hist.last_prepend, envFactor]
      rw [envFactor_prepend P s₀ a₀ h, mul_assoc]

-- Runs, cylinders, and Ionescu-Tulcea path measure
abbrev StepSpace (S A : Type) : ℕ → Type := fun _ => S × A
abbrev Runs (S A : Type) := Π n : ℕ, StepSpace S A n

def runMeasurableSpace (S A : Type) : MeasurableSpace (Runs S A) :=
  @MeasurableSpace.pi ℕ (StepSpace S A) (fun _ => ⊤)

def runPrefix {S A : Type} (ω : Runs S A) : (k : ℕ) → Hist S A k
  | 0 => .nil (ω 0).1
  | k + 1 => .snoc (runPrefix ω k) (ω k).2 (ω (k + 1)).1

@[simp] lemma runPrefix_last {S A : Type} (ω : Runs S A) :
    ∀ k : ℕ, (runPrefix ω k).last = (ω k).1
  | 0 => rfl
  | _ + 1 => rfl

@[simp] lemma runPrefix_first {S A : Type} (ω : Runs S A) :
    ∀ k : ℕ, (runPrefix ω k).first = (ω 0).1
  | 0 => rfl
  | k + 1 => runPrefix_first ω k

lemma runPrefix_take {S A : Type} (ω : Runs S A) :
    ∀ {k r : ℕ} (hr : r ≤ k), (runPrefix ω k).take r hr = runPrefix ω r
  | 0, r, hr => by
      have : r = 0 := Nat.eq_zero_of_le_zero hr
      subst this; rfl
  | k + 1, r, hr => by
      by_cases hlt : r ≤ k
      · simp only [runPrefix, Hist.take_snoc_of_le hlt]
        exact runPrefix_take ω hlt
      · have : r = k + 1 := by omega
        subst this
        exact Hist.take_self _

lemma runPrefix_visits_iff {S A : Type} [DecidableEq S] (target : S) (ω : Runs S A) :
    ∀ k : ℕ, (runPrefix ω k).visits target = true ↔ ∃ j ≤ k, (ω j).1 = target
  | 0 => by
      simp only [runPrefix, Hist.visits, decide_eq_true_eq, Nat.le_zero]
      exact ⟨fun h => ⟨0, rfl, h⟩, fun ⟨j, hj, h⟩ => by subst hj; exact h⟩
  | k + 1 => by
      simp only [runPrefix, Hist.visits, Bool.or_eq_true, decide_eq_true_eq,
        runPrefix_visits_iff target ω k]
      constructor
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, Nat.le_succ_of_le hj, h⟩
        · exact ⟨k + 1, le_rfl, h⟩
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, h⟩
        · exact Or.inr h

lemma runPrefix_allStates_iff {S A : Type} (p : S → Prop) (ω : Runs S A) :
    ∀ k : ℕ, (runPrefix ω k).allStates p ↔ ∀ j ≤ k, p (ω j).1
  | 0 => by
      simp only [runPrefix, Hist.allStates, Nat.le_zero]
      exact ⟨fun h j hj => by subst hj; exact h, fun h => h 0 rfl⟩
  | k + 1 => by
      simp only [runPrefix, Hist.allStates, runPrefix_allStates_iff p ω k]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact h1 j (Nat.lt_succ_iff.mp hlt)
        · exact h2
      · intro h
        exact ⟨fun j hj => h j (Nat.le_succ_of_le hj), h (k + 1) le_rfl⟩

def Cyl {S A : Type} {k : ℕ} (h : Hist S A k) : Set (Runs S A) :=
  {ω | runPrefix ω k = h}

def CylAct {S A : Type} {k : ℕ} (h : Hist S A k) (a : A) : Set (Runs S A) :=
  {ω | runPrefix ω k = h ∧ (ω k).2 = a}

lemma cyl_snoc_subset {S A : Type} {k : ℕ} (h : Hist S A k) (a : A) (s : S) :
    Cyl (Hist.snoc h a s) ⊆ Cyl h := by
  intro ω hω
  change runPrefix ω (k + 1) = Hist.snoc h a s at hω
  simp only [runPrefix, Hist.snoc.injEq] at hω
  exact hω.1

lemma cyl_eq_iUnion_cylAct {S A : Type} {k : ℕ} (h : Hist S A k) :
    Cyl h = ⋃ a : A, CylAct h a := by
  ext ω
  simp [Cyl, CylAct]

lemma cylAct_eq_iUnion_snoc {S A : Type} {k : ℕ} (h : Hist S A k) (a : A) :
    CylAct h a = ⋃ s : S, Cyl (Hist.snoc h a s) := by
  ext ω
  simp only [CylAct, Cyl, Set.mem_setOf_eq, Set.mem_iUnion, runPrefix, Hist.snoc.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(ω (k + 1)).1, h1, h2, rfl⟩
  · rintro ⟨_, h1, h2, _⟩
    exact ⟨h1, h2⟩

lemma cyl_eq_iUnion_snoc {S A : Type} {k : ℕ} (h : Hist S A k) :
    Cyl h = ⋃ a : A, ⋃ s : S, Cyl (Hist.snoc h a s) := by
  rw [cyl_eq_iUnion_cylAct]
  simp_rw [cylAct_eq_iUnion_snoc]

lemma cyl_pairwiseDisjoint {S A : Type} (k : ℕ) :
    Pairwise (fun h₁ h₂ : Hist S A k => Disjoint (Cyl h₁) (Cyl h₂)) := by
  intro h₁ h₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact hne (h1.symm.trans h2)

lemma cylAct_pairwiseDisjoint {S A : Type} {k : ℕ} (h : Hist S A k) :
    Pairwise (fun a₁ a₂ : A => Disjoint (CylAct h a₁) (CylAct h a₂)) := by
  intro a₁ a₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact hne (h1.2.symm.trans h2.2)

lemma cyl_subset_of_isPrefix {S A : Type} {k₁ k₂ : ℕ} {h₁ : Hist S A k₁} {h₂ : Hist S A k₂}
    (hp : Hist.IsPrefix h₁ h₂) : Cyl h₂ ⊆ Cyl h₁ := by
  rcases hp with ⟨hr, rfl⟩
  intro ω hω
  change runPrefix ω k₂ = h₂ at hω
  change runPrefix ω k₁ = h₂.take k₁ hr
  rw [← hω, runPrefix_take]

-- Bijection between Hist S A n × A and Π i : Finset.Iic n, StepSpace S A i
section TupleBijection

variable {S A : Type}

private def histOfTuple : {n : ℕ} → (Π i : Finset.Iic n, StepSpace S A i) → Hist S A n
  | 0, x => .nil (x ⟨0, Finset.mem_Iic.2 le_rfl⟩).1
  | n + 1, x =>
      .snoc (histOfTuple (Preorder.frestrictLe₂ (π := StepSpace S A) (Nat.le_succ n) x))
        (x ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩).2
        (x ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩).1

private def tupleOfHistAct : {n : ℕ} → Hist S A n → A → (Π i : Finset.Iic n, StepSpace S A i)
  | 0, .nil s, a => fun _ => (s, a)
  | n + 1, .snoc h a_prev s_last, a_last => fun i =>
      if hi : i.1 ≤ n then tupleOfHistAct h a_prev ⟨i.1, Finset.mem_Iic.2 hi⟩
      else (s_last, a_last)

private lemma frestrictLe₂_tupleOfHistAct {n : ℕ} (h : Hist S A n) (a_prev : A)
    (s_last : S) (a_last : A) :
    Preorder.frestrictLe₂ (π := StepSpace S A) (Nat.le_succ n)
        (tupleOfHistAct (.snoc h a_prev s_last) a_last) =
      tupleOfHistAct h a_prev := by
  ext i
  · simp [Preorder.frestrictLe₂, tupleOfHistAct, Finset.mem_Iic.1 i.2]
  · simp [Preorder.frestrictLe₂, tupleOfHistAct, Finset.mem_Iic.1 i.2]

private lemma tupleOfHistAct_last {n : ℕ} (h : Hist S A n) (a : A) :
    tupleOfHistAct h a ⟨n, Finset.mem_Iic.2 le_rfl⟩ = (h.last, a) := by
  cases h with
  | nil _ => rfl
  | snoc _ _ _ => simp [tupleOfHistAct, Hist.last]

private lemma histOfTuple_tupleOfHistAct :
    ∀ {n : ℕ} (h : Hist S A n) (a : A), histOfTuple (tupleOfHistAct h a) = h
  | 0, .nil _, _ => rfl
  | n + 1, .snoc h a_prev s_last, a_last => by
      simp only [histOfTuple, frestrictLe₂_tupleOfHistAct,
        histOfTuple_tupleOfHistAct h a_prev]
      have h1 : tupleOfHistAct (.snoc h a_prev s_last) a_last
          ⟨n, Finset.mem_Iic.2 (Nat.le_succ n)⟩ = (h.last, a_prev) := by
        simp [tupleOfHistAct, tupleOfHistAct_last]
      have h2 : tupleOfHistAct (.snoc h a_prev s_last) a_last
          ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ = (s_last, a_last) := by
        simp [tupleOfHistAct]
      rw [h1, h2]

private lemma tupleOfHistAct_histOfTuple :
    ∀ {n : ℕ} (x : Π i : Finset.Iic n, StepSpace S A i),
      tupleOfHistAct (histOfTuple x) (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 = x
  | 0, x => by
      funext ⟨i, hi⟩
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hi)
      subst hi0
      rfl
  | n + 1, x => by
      funext ⟨i, hi⟩
      simp only [histOfTuple, tupleOfHistAct]
      by_cases hle : i ≤ n
      · rw [dif_pos hle]
        have hx := tupleOfHistAct_histOfTuple
          (Preorder.frestrictLe₂ (π := StepSpace S A) (Nat.le_succ n) x)
        have := congrFun hx ⟨i, Finset.mem_Iic.2 hle⟩
        simpa [Preorder.frestrictLe₂] using this
      · rw [dif_neg hle]
        have hi' : i = n + 1 := by
          have := Finset.mem_Iic.1 hi
          omega
        subst hi'
        rfl

private lemma histOfTuple_frestrictLe (ω : Runs S A) :
    ∀ n : ℕ, histOfTuple (Preorder.frestrictLe (π := StepSpace S A) n ω) = runPrefix ω n
  | 0 => rfl
  | n + 1 => by
      simp only [histOfTuple, runPrefix]
      have hfr : Preorder.frestrictLe₂ (π := StepSpace S A) (Nat.le_succ n)
          (Preorder.frestrictLe (π := StepSpace S A) (n + 1) ω) =
          Preorder.frestrictLe (π := StepSpace S A) n ω := rfl
      rw [hfr, histOfTuple_frestrictLe ω n]
      rfl

private lemma cylAct_eq_preimage_singleton {n : ℕ} (h : Hist S A n) (a : A) :
    CylAct h a = Preorder.frestrictLe (π := StepSpace S A) n ⁻¹' {tupleOfHistAct h a} := by
  ext ω
  simp only [CylAct, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have := tupleOfHistAct_histOfTuple (Preorder.frestrictLe (π := StepSpace S A) n ω)
    rw [histOfTuple_frestrictLe] at this
    change tupleOfHistAct (runPrefix ω n) (ω n).2 =
      Preorder.frestrictLe (π := StepSpace S A) n ω at this
    rw [h1, h2] at this
    exact this.symm
  · intro heq
    have h1 : histOfTuple (Preorder.frestrictLe (π := StepSpace S A) n ω) = h := by
      rw [heq, histOfTuple_tupleOfHistAct]
    rw [histOfTuple_frestrictLe] at h1
    have h2 : (Preorder.frestrictLe (π := StepSpace S A) n ω ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 = a := by
      rw [heq, tupleOfHistAct_last]
    exact ⟨h1, h2⟩

end TupleBijection

section PathMeasureConstruction

variable {S A : Type}

private lemma discrete_measurable_of_top {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ => MeasurableSet.of_discrete

private def stepMeasure [Fintype S] [Fintype A] (P : S → A → S → ℚ) (σ : Strategy S A) (n : ℕ)
    (x : Π i : Finset.Iic n, StepSpace S A i) :
    @Measure (StepSpace S A (n + 1)) ⊤ :=
  letI : MeasurableSpace (S × A) := ⊤
  let h := histOfTuple x
  let a_n := (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2
  ∑ sa : S × A,
    ENNReal.ofReal ((P h.last a_n sa.1 : ℝ) * σ.prob (.snoc h a_n sa.1) sa.2) •
      Measure.dirac sa

private lemma stepMeasure_apply_singleton [Fintype S] [Fintype A]
    (P : S → A → S → ℚ) (σ : Strategy S A) (n : ℕ)
    (x : Π i : Finset.Iic n, StepSpace S A i) (sa : S × A) :
    stepMeasure P σ n x {sa} =
      ENNReal.ofReal ((P (histOfTuple x).last (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 sa.1 : ℝ) *
        σ.prob (.snoc (histOfTuple x) (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 sa.1) sa.2) := by
  letI : MeasurableSpace (S × A) := ⊤
  change (∑ b : S × A,
    ENNReal.ofReal ((P (histOfTuple x).last (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 b.1 : ℝ) *
      σ.prob (.snoc (histOfTuple x) (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 b.1) b.2) •
      Measure.dirac b) {sa} = _
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [Finset.sum_eq_single sa]
  · simp
  · intro b _ hba
    simp [hba]
  · intro h; exact absurd (Finset.mem_univ sa) h

private lemma stepMeasure_isProb [Fintype S] [Fintype A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (σ : Strategy S A) (n : ℕ) (x : Π i : Finset.Iic n, StepSpace S A i) :
    @IsProbabilityMeasure (StepSpace S A (n + 1)) ⊤ (stepMeasure P σ n x) := by
  letI : MeasurableSpace (S × A) := ⊤
  constructor
  change (∑ b : S × A,
    ENNReal.ofReal ((P (histOfTuple x).last (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 b.1 : ℝ) *
      σ.prob (.snoc (histOfTuple x) (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 b.1) b.2) •
      Measure.dirac b) Set.univ = 1
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · rw [Fintype.sum_prod_type]
    have hsum : ∑ s' : S, ∑ a' : A,
        (P (histOfTuple x).last (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 s' : ℝ) *
          σ.prob (.snoc (histOfTuple x) (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 s') a' = 1 := by
      calc ∑ s' : S, ∑ a' : A,
            (P (histOfTuple x).last (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 s' : ℝ) *
              σ.prob (.snoc (histOfTuple x) (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 s') a'
          = ∑ s' : S, (P (histOfTuple x).last (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 s' : ℝ) *
              (∑ a' : A, σ.prob (.snoc (histOfTuple x) (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 s') a') := by
            congr 1; ext s'; rw [Finset.mul_sum]
        _ = ∑ s' : S, (P (histOfTuple x).last (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2 s' : ℝ) * 1 := by
            congr 1; ext s'; rw [σ.prob_sum_one]
        _ = 1 := by
            simp only [mul_one]
            exact_mod_cast hP_sum (histOfTuple x).last (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).2
    rw [hsum, ENNReal.ofReal_one]
  · intro sa _
    exact mul_nonneg (by exact_mod_cast hP_nonneg _ _ _) (σ.prob_nonneg _ _)

private def stepKernel [Fintype S] [Fintype A] (P : S → A → S → ℚ) (σ : Strategy S A) (n : ℕ) :
    @Kernel (Π i : Finset.Iic n, StepSpace S A i) (StepSpace S A (n + 1))
      (@MeasurableSpace.pi (Finset.Iic n) (fun i => StepSpace S A i) (fun _ => ⊤)) ⊤ :=
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  { toFun := stepMeasure P σ n
    measurable' := discrete_measurable_of_top _ }

private lemma stepKernel_isMarkov [Fintype S] [Fintype A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (σ : Strategy S A) (n : ℕ) :
    @IsMarkovKernel (Π i : Finset.Iic n, StepSpace S A i) (StepSpace S A (n + 1))
      (@MeasurableSpace.pi (Finset.Iic n) (fun i => StepSpace S A i) (fun _ => ⊤)) ⊤
      (stepKernel P σ n) :=
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  ⟨fun x => stepMeasure_isProb P hP_nonneg hP_sum σ n x⟩

-- Canonical path measure via Mathlib's Ionescu-Tulcea theorem (Kernel.traj)
def pathMeasure [Fintype S] [Fintype A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) :
    @Measure (Runs S A) (runMeasurableSpace S A) :=
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  letI : ∀ n, IsMarkovKernel (stepKernel P σ n) := fun n =>
    stepKernel_isMarkov P hP_nonneg hP_sum σ n
  ∑ a : A, ENNReal.ofReal (σ.prob (.nil s_init) a) •
    ProbabilityTheory.Kernel.traj (X := StepSpace S A) (stepKernel P σ) 0
      (tupleOfHistAct (.nil s_init) a)

lemma pathMeasure_isProbabilityMeasure [Fintype S] [Fintype A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) :
    @IsProbabilityMeasure (Runs S A) (runMeasurableSpace S A)
      (pathMeasure P hP_nonneg hP_sum s_init σ) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  letI : ∀ n, IsMarkovKernel (stepKernel P σ n) := fun n =>
    stepKernel_isMarkov P hP_nonneg hP_sum σ n
  constructor
  change (∑ a : A, ENNReal.ofReal (σ.prob (.nil s_init) a) •
    ProbabilityTheory.Kernel.traj (X := StepSpace S A) (stepKernel P σ) 0
      (tupleOfHistAct (.nil s_init) a)) Set.univ = 1
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => σ.prob_nonneg _ a), σ.prob_sum_one,
    ENNReal.ofReal_one]

private lemma partialTraj_succ_singleton [Fintype S] [Fintype A]
    (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (σ : Strategy S A) (x₀ : Π i : Finset.Iic 0, StepSpace S A i)
    {k : ℕ} (h : Hist S A k) (a_prev : A) (s_last : S) (a_last : A) :
    letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
    letI : ∀ n, IsMarkovKernel (stepKernel P σ n) := fun n =>
      stepKernel_isMarkov P hP_nonneg hP_sum σ n
    ProbabilityTheory.Kernel.partialTraj (X := StepSpace S A) (stepKernel P σ) 0 (k + 1) x₀
      {tupleOfHistAct (.snoc h a_prev s_last) a_last} =
    ProbabilityTheory.Kernel.partialTraj (X := StepSpace S A) (stepKernel P σ) 0 k x₀
      {tupleOfHistAct h a_prev} *
    ENNReal.ofReal ((P h.last a_prev s_last : ℝ) * σ.prob (.snoc h a_prev s_last) a_last) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  letI : ∀ n, IsMarkovKernel (stepKernel P σ n) := fun n =>
    stepKernel_isMarkov P hP_nonneg hP_sum σ n
  let z : Π i : Finset.Iic (k + 1), StepSpace S A i :=
    tupleOfHistAct (.snoc h a_prev s_last) a_last
  let y₀ : Π i : Finset.Iic k, StepSpace S A i :=
    tupleOfHistAct h a_prev
  rw [ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le k)]
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ MeasurableSet.of_discrete]
  rw [lintegral_fintype]
  rw [Finset.sum_eq_single y₀]
  · have hstep : ProbabilityTheory.Kernel.partialTraj (X := StepSpace S A) (stepKernel P σ) k
        (k + 1) y₀ {z} =
        ENNReal.ofReal ((P h.last a_prev s_last : ℝ) * σ.prob (.snoc h a_prev s_last) a_last) := by
      rw [ProbabilityTheory.Kernel.partialTraj_succ_self]
      rw [ProbabilityTheory.Kernel.map_apply' _ (by fun_prop) _ MeasurableSet.of_discrete]
      rw [ProbabilityTheory.Kernel.prod_apply' _ _ _ (MeasurableSet.of_discrete.preimage (by fun_prop))]
      rw [ProbabilityTheory.Kernel.id_apply, lintegral_dirac' _ (discrete_measurable_of_top _)]
      rw [ProbabilityTheory.Kernel.map_apply' _ (by fun_prop) _ MeasurableSet.of_discrete]
      have hset : (MeasurableEquiv.piSingleton (X := StepSpace S A) k) ⁻¹'
          (Prod.mk y₀ ⁻¹' ((_root_.IicProdIoc (X := StepSpace S A) k (k + 1)) ⁻¹' {z})) =
          {(s_last, a_last)} := by
        ext sa
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro heq
          have := congrFun heq ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩
          simpa [_root_.IicProdIoc, MeasurableEquiv.piSingleton, z,
            tupleOfHistAct] using this
        · intro hsa
          subst hsa
          funext ⟨i, hi⟩
          simp only [_root_.IicProdIoc, MeasurableEquiv.piSingleton, MeasurableEquiv.coe_mk,
            Equiv.coe_fn_mk, z, y₀, tupleOfHistAct]
          by_cases hle : i ≤ k
          · simp [hle]
          · have hi' : i = k + 1 := by
              have := Finset.mem_Iic.1 hi
              omega
            subst hi'
            simp
      rw [hset]
      have := stepMeasure_apply_singleton P σ k y₀ (s_last, a_last)
      simpa [stepKernel, y₀, histOfTuple_tupleOfHistAct, tupleOfHistAct_last] using this
    rw [hstep, mul_comm]
  · intro y _ hy
    have hzero : ProbabilityTheory.Kernel.partialTraj (X := StepSpace S A) (stepKernel P σ) k
        (k + 1) y {z} = 0 := by
      rw [ProbabilityTheory.Kernel.partialTraj_succ_self]
      rw [ProbabilityTheory.Kernel.map_apply' _ (by fun_prop) _ MeasurableSet.of_discrete]
      rw [ProbabilityTheory.Kernel.prod_apply' _ _ _ (MeasurableSet.of_discrete.preimage (by fun_prop))]
      rw [ProbabilityTheory.Kernel.id_apply, lintegral_dirac' _ (discrete_measurable_of_top _)]
      have hempty : Prod.mk y ⁻¹'
          ((_root_.IicProdIoc (X := StepSpace S A) k (k + 1)) ⁻¹' {z}) = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        apply hy
        funext ⟨i, hi⟩
        have hle : i ≤ k := Finset.mem_Iic.1 hi
        have := congrFun heq ⟨i, Finset.mem_Iic.2 (Nat.le_succ_of_le hle)⟩
        simpa [_root_.IicProdIoc, z, y₀, tupleOfHistAct, hle] using this
      rw [hempty, measure_empty]
    rw [hzero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ y₀) hmem

lemma pathMeasure_cylAct [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) {k : ℕ} (h : Hist S A k) (a : A) :
    pathMeasure P hP_nonneg hP_sum s_init σ (CylAct h a) =
      ENNReal.ofReal ((if h.first = s_init then 1 else 0) *
        stratFactor σ h * envFactor P h * σ.prob h a) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  letI : ∀ n, IsMarkovKernel (stepKernel P σ n) := fun n =>
    stepKernel_isMarkov P hP_nonneg hP_sum σ n
  rw [cylAct_eq_preimage_singleton]
  change (∑ a₀ : A, ENNReal.ofReal (σ.prob (.nil s_init) a₀) •
    ProbabilityTheory.Kernel.traj (X := StepSpace S A) (stepKernel P σ) 0
      (tupleOfHistAct (.nil s_init) a₀))
    (Preorder.frestrictLe (π := StepSpace S A) k ⁻¹' {tupleOfHistAct h a}) = _
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  have hmap : ∀ a₀ : A,
      ProbabilityTheory.Kernel.traj (X := StepSpace S A) (stepKernel P σ) 0
        (tupleOfHistAct (.nil s_init) a₀)
        (Preorder.frestrictLe (π := StepSpace S A) k ⁻¹' {tupleOfHistAct h a}) =
      ProbabilityTheory.Kernel.partialTraj (X := StepSpace S A) (stepKernel P σ) 0 k
        (tupleOfHistAct (.nil s_init) a₀) {tupleOfHistAct h a} := by
    intro a₀
    rw [← Measure.map_apply (Preorder.measurable_frestrictLe (X := StepSpace S A) k)
      MeasurableSet.of_discrete, ProbabilityTheory.Kernel.traj_map_frestrictLe_apply]
  simp_rw [hmap]
  clear hmap
  induction h generalizing a with
  | nil s =>
      simp only [ProbabilityTheory.Kernel.partialTraj_self, ProbabilityTheory.Kernel.id_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply, Hist.first, stratFactor, envFactor, mul_one]
      by_cases hs : s = s_init
      · subst hs
        rw [if_pos rfl, one_mul]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a₀ _ ha₀
          have hne : tupleOfHistAct (.nil s) a₀ ≠ tupleOfHistAct (.nil s) a := by
            intro heq
            have := congrFun heq ⟨0, Finset.mem_Iic.2 le_rfl⟩
            simp [tupleOfHistAct] at this
            exact ha₀ this
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ a) hmem
      · rw [if_neg hs, zero_mul, ENNReal.ofReal_zero]
        apply Finset.sum_eq_zero
        intro a₀ _
        have hne : tupleOfHistAct (.nil s_init) a₀ ≠ tupleOfHistAct (.nil s) a := by
          intro heq
          have := congrFun heq ⟨0, Finset.mem_Iic.2 le_rfl⟩
          simp [tupleOfHistAct] at this
          exact hs this.1.symm
        simp [hne]
  | @snoc k h a_prev s_last ih =>
      simp_rw [partialTraj_succ_singleton P hP_nonneg hP_sum σ _ h a_prev s_last a]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ih a_prev]
      rw [← ENNReal.ofReal_mul]
      · congr 1
        simp only [Hist.first, stratFactor, envFactor]
        ring
      · have h1 : (0 : ℝ) ≤ if h.first = s_init then 1 else 0 := by split_ifs <;> norm_num
        exact mul_nonneg (mul_nonneg (mul_nonneg h1 (stratFactor_nonneg σ h))
          (envFactor_nonneg P hP_nonneg h)) (σ.prob_nonneg h a_prev)

lemma measurableSet_cylAct [Fintype S] [Fintype A] {k : ℕ} (h : Hist S A k) (a : A) :
    @MeasurableSet (Runs S A) (runMeasurableSpace S A) (CylAct h a) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  rw [cylAct_eq_preimage_singleton]
  exact (Preorder.measurable_frestrictLe (X := StepSpace S A) k) MeasurableSet.of_discrete

lemma measurableSet_cyl [Fintype S] [Fintype A] {k : ℕ} (h : Hist S A k) :
    @MeasurableSet (Runs S A) (runMeasurableSpace S A) (Cyl h) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  rw [cyl_eq_iUnion_cylAct]
  exact MeasurableSet.iUnion (fun a => measurableSet_cylAct h a)

lemma measurableSet_stateAt (k : ℕ) (s : S) :
    @MeasurableSet (Runs S A) (runMeasurableSpace S A) {ω : Runs S A | (ω k).1 = s} := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  have h : {ω : Runs S A | (ω k).1 = s} =
      (fun ω : Runs S A => ω k) ⁻¹' {sa : S × A | sa.1 = s} := rfl
  rw [h]
  exact (measurable_pi_apply k) MeasurableSet.of_discrete

lemma pathMeasure_cyl [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) {k : ℕ} (h : Hist S A k) :
    pathMeasure P hP_nonneg hP_sum s_init σ (Cyl h) =
      ENNReal.ofReal ((if h.first = s_init then 1 else 0) *
        stratFactor σ h * envFactor P h) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  rw [cyl_eq_iUnion_cylAct, measure_iUnion (cylAct_pairwiseDisjoint h)]
  · simp_rw [pathMeasure_cylAct P hP_nonneg hP_sum s_init σ h]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      rw [← Finset.mul_sum, σ.prob_sum_one, mul_one]
    · intro a _
      have h1 : (0 : ℝ) ≤ if h.first = s_init then 1 else 0 := by split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 (stratFactor_nonneg σ h))
        (envFactor_nonneg P hP_nonneg h)) (σ.prob_nonneg h a)
  · intro a
    exact measurableSet_cylAct h a

lemma pathMeasure_cyl_toReal [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) {k : ℕ} (h : Hist S A k) :
    (pathMeasure P hP_nonneg hP_sum s_init σ (Cyl h)).toReal =
      (if h.first = s_init then 1 else 0) * stratFactor σ h * envFactor P h := by
  rw [pathMeasure_cyl, ENNReal.toReal_ofReal]
  have h1 : (0 : ℝ) ≤ if h.first = s_init then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg h1 (stratFactor_nonneg σ h)) (envFactor_nonneg P hP_nonneg h)

lemma pathMeasure_cyl_snoc_toReal [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) {k : ℕ} (h : Hist S A k) (a : A) (s' : S) :
    (pathMeasure P hP_nonneg hP_sum s_init σ (Cyl (.snoc h a s'))).toReal =
      (pathMeasure P hP_nonneg hP_sum s_init σ (Cyl h)).toReal *
        σ.prob h a * (P h.last a s' : ℝ) := by
  simp only [pathMeasure_cyl_toReal, Hist.first, stratFactor, envFactor]
  ring

lemma pathMeasure_stateAt_toReal [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) (k : ℕ) (s : S) :
    (pathMeasure P hP_nonneg hP_sum s_init σ {ω | (ω k).1 = s}).toReal =
      ∑ h : Hist S A k, if h.last = s then
        (pathMeasure P hP_nonneg hP_sum s_init σ (Cyl h)).toReal else 0 := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  letI : IsProbabilityMeasure (pathMeasure P hP_nonneg hP_sum s_init σ) :=
    pathMeasure_isProbabilityMeasure P hP_nonneg hP_sum s_init σ
  have hset : {ω : Runs S A | (ω k).1 = s} =
      ⋃ h ∈ Finset.univ.filter (fun h : Hist S A k => h.last = s), Cyl h := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Cyl]
    constructor
    · intro hω
      exact ⟨runPrefix ω k, by rw [runPrefix_last, hω], rfl⟩
    · rintro ⟨h, hh, rfl⟩
      rw [← runPrefix_last, hh]
  rw [hset, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_filter]
  · intro h₁ _ h₂ _ hne
    exact cyl_pairwiseDisjoint k hne
  · intro h _
    exact measurableSet_cyl h

end PathMeasureConstruction

-- Objectives: exact min-even parity Ω (matching question.json verbatim) and reachability
def InfStates {S A : Type} (ω : Runs S A) : Set S :=
  {s : S | ∀ N : ℕ, ∃ n ≥ N, (ω n).1 = s}

def InfPrios {S A : Type} (prio : S → ℕ) (ω : Runs S A) : Set ℕ :=
  prio '' InfStates ω

def ParityEvent {S A : Type} (prio : S → ℕ) : Set (Runs S A) :=
  {ω | ∃ m ∈ InfPrios prio ω, (∀ m' ∈ InfPrios prio ω, m ≤ m') ∧ Even m}

def ReachEvent {S A : Type} (target : S) : Set (Runs S A) :=
  {ω | ∃ k : ℕ, (ω k).1 = target}

def ReachWithin {S A : Type} (target : S) (N : ℕ) : Set (Runs S A) :=
  {ω | ∃ k ≤ N, (ω k).1 = target}

lemma measurableSet_reachWithin {S A : Type} (target : S) (N : ℕ) :
    @MeasurableSet (Runs S A) (runMeasurableSpace S A) (ReachWithin target N) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  have h : ReachWithin target N =
      ⋃ k ∈ Finset.range (N + 1), {ω : Runs S A | (ω k).1 = target} := by
    ext ω
    simp only [ReachWithin, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
  rw [h]
  exact Finset.measurableSet_biUnion _ (fun k _ => measurableSet_stateAt k target)

lemma measurableSet_reachEvent {S A : Type} (target : S) :
    @MeasurableSet (Runs S A) (runMeasurableSpace S A) (ReachEvent target) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  have h : ReachEvent target = ⋃ k : ℕ, {ω : Runs S A | (ω k).1 = target} := by
    ext ω; simp [ReachEvent]
  rw [h]
  exact MeasurableSet.iUnion (fun k => measurableSet_stateAt k target)

lemma reachWithin_monotone {S A : Type} (target : S) : Monotone (ReachWithin (A := A) target) := by
  intro m n hmn ω ⟨k, hk, h⟩
  exact ⟨k, hk.trans hmn, h⟩

lemma iUnion_reachWithin {S A : Type} (target : S) :
    (⋃ N : ℕ, ReachWithin (A := A) target N) = ReachEvent target := by
  ext ω
  simp only [Set.mem_iUnion, ReachWithin, ReachEvent, Set.mem_setOf_eq]
  exact ⟨fun ⟨_, k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, k, le_rfl, h⟩⟩

lemma pathMeasure_reachWithin_toReal {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) (target : S) (N : ℕ) :
    (pathMeasure P hP_nonneg hP_sum s_init σ (ReachWithin target N)).toReal =
      ∑ h : Hist S A N, if h.visits target = true then
        (pathMeasure P hP_nonneg hP_sum s_init σ (Cyl h)).toReal else 0 := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  letI : IsProbabilityMeasure (pathMeasure P hP_nonneg hP_sum s_init σ) :=
    pathMeasure_isProbabilityMeasure P hP_nonneg hP_sum s_init σ
  have hset : ReachWithin target N =
      ⋃ h ∈ Finset.univ.filter (fun h : Hist S A N => h.visits target = true), Cyl h := by
    ext ω
    simp only [ReachWithin, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Cyl]
    constructor
    · intro hω
      exact ⟨runPrefix ω N, (runPrefix_visits_iff target ω N).2 hω, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact (runPrefix_visits_iff target ω N).1 hh
  rw [hset, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_filter]
  · intro h₁ _ h₂ _ hne
    exact cyl_pairwiseDisjoint N hne
  · intro h _
    exact measurableSet_cyl h

lemma tendsto_pathMeasure_reachWithin {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init : S) (σ : Strategy S A) (target : S) :
    Tendsto (fun N => (pathMeasure P hP_nonneg hP_sum s_init σ (ReachWithin target N)).toReal)
      atTop (𝓝 (pathMeasure P hP_nonneg hP_sum s_init σ (ReachEvent target)).toReal) := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  letI : IsProbabilityMeasure (pathMeasure P hP_nonneg hP_sum s_init σ) :=
    pathMeasure_isProbabilityMeasure P hP_nonneg hP_sum s_init σ
  have h1 : Tendsto (fun N => pathMeasure P hP_nonneg hP_sum s_init σ (ReachWithin target N))
      atTop (𝓝 (pathMeasure P hP_nonneg hP_sum s_init σ (ReachEvent target))) := by
    rw [← iUnion_reachWithin target]
    exact tendsto_measure_iUnion_atTop (reachWithin_monotone target)
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h1

-- One-step conditioning lemma for ReachEvent when s_init ≠ target
lemma pathMeasure_reachWithin_succ {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init target : S) (hne : s_init ≠ target) (σ : Strategy S A) (N : ℕ) :
    (pathMeasure P hP_nonneg hP_sum s_init σ (ReachWithin target (N + 1))).toReal =
      ∑ a₀ : A, σ.prob (.nil s_init) a₀ *
        ∑ s₁ : S, (P s_init a₀ s₁ : ℝ) *
          (pathMeasure P hP_nonneg hP_sum s₁ (σ.shift s_init a₀) (ReachWithin target N)).toReal := by
  rw [pathMeasure_reachWithin_toReal]
  rw [← Equiv.sum_comp (Hist.equivPrepend (S := S) (A := A) N).symm]
  simp only [Hist.equivPrepend, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s_init]
  · rw [Fintype.sum_prod_type]
    congr 1; ext a₀
    dsimp only
    have hinner : ∑ h : Hist S A N,
        (if (Hist.prepend s_init a₀ h).visits target = true then
          (pathMeasure P hP_nonneg hP_sum s_init σ (Cyl (Hist.prepend s_init a₀ h))).toReal
        else 0) =
        σ.prob (.nil s_init) a₀ *
          ∑ s₁ : S, (P s_init a₀ s₁ : ℝ) *
            ∑ h : Hist S A N, if h.visits target = true then
              (pathMeasure P hP_nonneg hP_sum s₁ (σ.shift s_init a₀) (Cyl h)).toReal else 0 := by
      calc ∑ h : Hist S A N,
            (if (Hist.prepend s_init a₀ h).visits target = true then
              (pathMeasure P hP_nonneg hP_sum s_init σ (Cyl (Hist.prepend s_init a₀ h))).toReal
            else 0)
          = ∑ h : Hist S A N,
              if h.visits target = true then
                σ.prob (.nil s_init) a₀ * (P s_init a₀ h.first : ℝ) *
                  (stratFactor (σ.shift s_init a₀) h * envFactor P h)
              else 0 := by
            congr 1; ext h
            rw [Hist.visits_prepend target s_init a₀ hne h,
              pathMeasure_cyl_toReal, Hist.first_prepend, if_pos rfl, one_mul,
              stratFactor_prepend, envFactor_prepend]
            split_ifs <;> ring
        _ = ∑ s₁ : S, ∑ h : Hist S A N,
              if h.first = s₁ then
                if h.visits target = true then
                  σ.prob (.nil s_init) a₀ * (P s_init a₀ s₁ : ℝ) *
                    (stratFactor (σ.shift s_init a₀) h * envFactor P h)
                else 0
              else 0 := by
            rw [Finset.sum_comm]
            congr 1; ext h
            rw [Finset.sum_eq_single h.first]
            · simp
            · intro s₁ _ hs₁; rw [if_neg (Ne.symm hs₁)]
            · intro hmem; exact absurd (Finset.mem_univ h.first) hmem
        _ = σ.prob (.nil s_init) a₀ *
              ∑ s₁ : S, (P s_init a₀ s₁ : ℝ) *
                ∑ h : Hist S A N, if h.visits target = true then
                  (pathMeasure P hP_nonneg hP_sum s₁ (σ.shift s_init a₀) (Cyl h)).toReal
                else 0 := by
            rw [Finset.mul_sum]
            congr 1; ext s₁
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1; ext h
            rw [pathMeasure_cyl_toReal]
            by_cases hf : h.first = s₁ <;> by_cases hv : h.visits target = true
            · simp only [hf, hv, ↓reduceIte, one_mul]; ring
            · simp [hf, hv]
            · simp [hf, hv]
            · simp [hf, hv]
    simpa [pathMeasure_reachWithin_toReal] using hinner
  · intro s₀ _ hs₀
    apply Finset.sum_eq_zero
    rintro ⟨a₀, h⟩ _
    dsimp only
    split_ifs
    · simp [pathMeasure_cyl_toReal, Hist.first_prepend, hs₀]
    · rfl
  · intro h; exact absurd (Finset.mem_univ s_init) h

lemma pathMeasure_reach_one_step {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init target : S) (hne : s_init ≠ target) (σ : Strategy S A) :
    (pathMeasure P hP_nonneg hP_sum s_init σ (ReachEvent target)).toReal =
      ∑ a₀ : A, σ.prob (.nil s_init) a₀ *
        ∑ s₁ : S, (P s_init a₀ s₁ : ℝ) *
          (pathMeasure P hP_nonneg hP_sum s₁ (σ.shift s_init a₀) (ReachEvent target)).toReal := by
  have hL : Tendsto
      (fun N => (pathMeasure P hP_nonneg hP_sum s_init σ (ReachWithin target (N + 1))).toReal)
      atTop (𝓝 (pathMeasure P hP_nonneg hP_sum s_init σ (ReachEvent target)).toReal) :=
    (tendsto_pathMeasure_reachWithin P hP_nonneg hP_sum s_init σ target).comp
      (tendsto_add_atTop_nat 1)
  have hR : Tendsto
      (fun N => ∑ a₀ : A, σ.prob (.nil s_init) a₀ *
        ∑ s₁ : S, (P s_init a₀ s₁ : ℝ) *
          (pathMeasure P hP_nonneg hP_sum s₁ (σ.shift s_init a₀) (ReachWithin target N)).toReal)
      atTop
      (𝓝 (∑ a₀ : A, σ.prob (.nil s_init) a₀ *
        ∑ s₁ : S, (P s_init a₀ s₁ : ℝ) *
          (pathMeasure P hP_nonneg hP_sum s₁ (σ.shift s_init a₀) (ReachEvent target)).toReal)) := by
    refine tendsto_finset_sum _ (fun a₀ _ => Tendsto.const_mul _ ?_)
    refine tendsto_finset_sum _ (fun s₁ _ => Tendsto.const_mul _ ?_)
    exact tendsto_pathMeasure_reachWithin P hP_nonneg hP_sum s₁ (σ.shift s_init a₀) target
  simp_rw [← pathMeasure_reachWithin_succ P hP_nonneg hP_sum s_init target hne σ] at hR
  exact tendsto_nhds_unique hL hR

lemma pathMeasure_reach_self {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (target : S) (σ : Strategy S A) :
    (pathMeasure P hP_nonneg hP_sum target σ (ReachEvent target)).toReal = 1 := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  let μ := pathMeasure P hP_nonneg hP_sum target σ
  letI : IsProbabilityMeasure μ :=
    pathMeasure_isProbabilityMeasure P hP_nonneg hP_sum target σ
  have hsub : Cyl (A := A) (.nil target) ⊆ ReachEvent target := by
    intro ω hω
    refine ⟨0, ?_⟩
    change runPrefix ω 0 = .nil target at hω
    simpa [runPrefix] using hω
  have h1 : μ (Cyl (.nil target)) = 1 := by
    change pathMeasure P hP_nonneg hP_sum target σ (Cyl (.nil target)) = 1
    rw [pathMeasure_cyl]
    simp [Hist.first, stratFactor, envFactor]
  have hle1 : μ (ReachEvent target) ≤ 1 := by
    calc μ (ReachEvent target) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hge1 : 1 ≤ μ (ReachEvent target) := h1 ▸ measure_mono hsub
  change (μ (ReachEvent target)).toReal = 1
  rw [le_antisymm hle1 hge1, ENNReal.toReal_one]

lemma pathMeasure_reach_of_absorbing_ne {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_abs target : S) (hne : s_abs ≠ target)
    (habs : ∀ a s', P s_abs a s' = if s' = s_abs then 1 else 0) (σ : Strategy S A) :
    (pathMeasure P hP_nonneg hP_sum s_abs σ (ReachEvent target)).toReal = 0 := by
  have hzero : ∀ N : ℕ,
      (pathMeasure P hP_nonneg hP_sum s_abs σ (ReachWithin target N)).toReal = 0 := by
    intro N
    rw [pathMeasure_reachWithin_toReal]
    apply Finset.sum_eq_zero
    intro h _
    split_ifs with hv
    · rw [pathMeasure_cyl_toReal]
      by_cases hf : h.first = s_abs
      · have heq0 : envFactor P h = 0 := by
          have haux : ∀ {k : ℕ} (h : Hist S A k),
              h.first = s_abs → envFactor P h ≠ 0 →
                h.last = s_abs ∧ h.visits target = false := by
            intro k h
            induction h with
            | nil s =>
                intro hf' _
                simp only [Hist.first] at hf'
                subst hf'
                simp [Hist.last, Hist.visits, hne]
            | snoc h a s' ih =>
                intro hf' hne0
                simp only [Hist.first] at hf'
                simp only [envFactor, ne_eq, mul_eq_zero, not_or] at hne0
                obtain ⟨hlast, hvis⟩ := ih hf' hne0.1
                rw [hlast, habs] at hne0
                have hs' : s' = s_abs := by
                  by_contra hns
                  simp [hns] at hne0
                subst hs'
                simp [Hist.last, Hist.visits, hvis, hne]
          by_contra hne0
          have := (haux h hf hne0).2
          rw [hv] at this
          exact Bool.noConfusion this
        rw [heq0, mul_zero]
      · simp [hf]
    · rfl
  have ht := tendsto_pathMeasure_reachWithin P hP_nonneg hP_sum s_abs σ target
  simp_rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

-- Almost-sure invariance of absorbing state
lemma pathMeasure_absorbing_stay_ae {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init s_abs : S) (habs : ∀ a s', P s_abs a s' = if s' = s_abs then 1 else 0)
    (σ : Strategy S A) :
    pathMeasure P hP_nonneg hP_sum s_init σ
      {ω : Runs S A | ∀ k : ℕ, (ω k).1 = s_abs → (ω (k + 1)).1 = s_abs}ᶜ = 0 := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  have hcompl : {ω : Runs S A | ∀ k : ℕ, (ω k).1 = s_abs → (ω (k + 1)).1 = s_abs}ᶜ =
      ⋃ k : ℕ, {ω : Runs S A | (ω k).1 = s_abs ∧ (ω (k + 1)).1 ≠ s_abs} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, not_forall, exists_prop]
  rw [hcompl]
  refine measure_iUnion_null fun k => ?_
  have hsub : {ω : Runs S A | (ω k).1 = s_abs ∧ (ω (k + 1)).1 ≠ s_abs} ⊆
      ⋃ h ∈ Finset.univ.filter (fun h : Hist S A (k + 1) =>
        ∃ h' a s', h = .snoc h' a s' ∧ h'.last = s_abs ∧ s' ≠ s_abs), Cyl h := by
    intro ω ⟨h1, h2⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Cyl, exists_prop]
    exact ⟨runPrefix ω (k + 1), ⟨runPrefix ω k, (ω k).2, (ω (k + 1)).1, rfl, by simpa using h1, h2⟩, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun h => measure_iUnion_null fun hh => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
  rcases hh with ⟨h', a, s', rfl, hlast, hne⟩
  rw [pathMeasure_cyl]
  have hP0 : (P h'.last a s' : ℝ) = 0 := by
    rw [hlast, habs, if_neg hne]
    norm_num
  simp [envFactor, hP0]

-- Lemma 2.2 (General Version): Parity objective Ω equals ReachEvent top under absorbing top
lemma pathMeasure_parity_eq_reach_of_absorbing {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (prio : S → ℕ) (top : S)
    (hprio_top : prio top = 0) (hprio_other : ∀ s ≠ top, prio s = 1)
    (habs : ∀ a s', P top a s' = if s' = top then 1 else 0)
    (s_init : S) (σ : Strategy S A) :
    (pathMeasure P hP_nonneg hP_sum s_init σ (ParityEvent prio)).toReal =
      (pathMeasure P hP_nonneg hP_sum s_init σ (ReachEvent top)).toReal := by
  letI : ∀ m, MeasurableSpace (StepSpace S A m) := fun _ => ⊤
  let μ := pathMeasure P hP_nonneg hP_sum s_init σ
  let G : Set (Runs S A) := {ω | ∀ k : ℕ, (ω k).1 = top → (ω (k + 1)).1 = top}
  have hGc : μ Gᶜ = 0 := pathMeasure_absorbing_stay_ae P hP_nonneg hP_sum s_init top habs σ
  have hEq : ParityEvent (A := A) prio ∩ G = ReachEvent (A := A) top ∩ G := by
    ext ω
    constructor
    · rintro ⟨⟨m, ⟨s, hsInf, rfl⟩, _, heven⟩, hG⟩
      by_cases hst : s = top
      · subst hst
        obtain ⟨k, _, hk⟩ := hsInf 0
        exact ⟨⟨k, hk⟩, hG⟩
      · exfalso
        rw [hprio_other s hst] at heven
        exact Nat.not_even_one heven
    · rintro ⟨⟨k, hk⟩, hG⟩
      have hge : ∀ n ≥ k, (ω n).1 = top := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact hk
        | succ m _ ih => exact hG m ih
      have htopInf : top ∈ InfStates ω := fun N => ⟨max N k, le_max_left _ _, hge _ (le_max_right _ _)⟩
      refine ⟨⟨0, ⟨top, htopInf, hprio_top⟩, fun m' _ => Nat.zero_le m', Even.zero⟩, hG⟩
  have hμ1 : μ (ParityEvent prio) = μ (ParityEvent prio ∩ G) := by
    apply le_antisymm
    · calc μ (ParityEvent prio)
          ≤ μ (ParityEvent prio ∩ G ∪ Gᶜ) := measure_mono (fun ω hω => by
            by_cases hG : ω ∈ G
            · exact Or.inl ⟨hω, hG⟩
            · exact Or.inr hG)
        _ ≤ μ (ParityEvent prio ∩ G) + μ Gᶜ := measure_union_le _ _
        _ = μ (ParityEvent prio ∩ G) := by rw [hGc, add_zero]
    · exact measure_mono Set.inter_subset_left
  have hμ2 : μ (ReachEvent top) = μ (ReachEvent top ∩ G) := by
    apply le_antisymm
    · calc μ (ReachEvent top)
          ≤ μ (ReachEvent top ∩ G ∪ Gᶜ) := measure_mono (fun ω hω => by
            by_cases hG : ω ∈ G
            · exact Or.inl ⟨hω, hG⟩
            · exact Or.inr hG)
        _ ≤ μ (ReachEvent top ∩ G) + μ Gᶜ := measure_union_le _ _
        _ = μ (ReachEvent top ∩ G) := by rw [hGc, add_zero]
    · exact measure_mono Set.inter_subset_left
  rw [show pathMeasure P hP_nonneg hP_sum s_init σ (ParityEvent prio) =
      pathMeasure P hP_nonneg hP_sum s_init σ (ReachEvent top) by
    change μ (ParityEvent prio) = μ (ReachEvent top)
    rw [hμ1, hEq, ← hμ2]]

-- Exact universal value V_uni and strategy-restricted variants (matching question.json verbatim)
def envProb (M : RationalMEMDP) (e : M.E) (s_init : M.S) (σ : Strategy M.S M.A)
    (B : Set (Runs M.S M.A)) : ℝ :=
  (pathMeasure (M.P e) (M.P_nonneg e) (M.P_sum_one e) s_init σ B).toReal

lemma envProb_nonneg (M : RationalMEMDP) (e : M.E) (s_init : M.S) (σ : Strategy M.S M.A)
    (B : Set (Runs M.S M.A)) : 0 ≤ envProb M e s_init σ B :=
  ENNReal.toReal_nonneg

lemma envProb_le_one (M : RationalMEMDP) (e : M.E) (s_init : M.S) (σ : Strategy M.S M.A)
    (B : Set (Runs M.S M.A)) : envProb M e s_init σ B ≤ 1 := by
  letI : ∀ m, MeasurableSpace (StepSpace M.S M.A m) := fun _ => ⊤
  let μ := pathMeasure (M.P e) (M.P_nonneg e) (M.P_sum_one e) s_init σ
  letI : IsProbabilityMeasure μ :=
    pathMeasure_isProbabilityMeasure (M.P e) (M.P_nonneg e) (M.P_sum_one e) s_init σ
  change (μ B).toReal ≤ 1
  have hle : μ B ≤ 1 := by
    calc μ B ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

def worstCaseProb (M : RationalMEMDP) (σ : Strategy M.S M.A) : ℝ :=
  ⨅ e : M.E, envProb M e M.s₀ σ (ParityEvent M.prio)

lemma worstCaseProb_le (M : RationalMEMDP) (σ : Strategy M.S M.A) (e : M.E) :
    worstCaseProb M σ ≤ envProb M e M.s₀ σ (ParityEvent M.prio) :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) e

lemma le_worstCaseProb (M : RationalMEMDP) (σ : Strategy M.S M.A) {c : ℝ}
    (hc : ∀ e : M.E, c ≤ envProb M e M.s₀ σ (ParityEvent M.prio)) :
    c ≤ worstCaseProb M σ :=
  le_ciInf hc

lemma worstCaseProb_le_one (M : RationalMEMDP) (σ : Strategy M.S M.A) :
    worstCaseProb M σ ≤ 1 :=
  (worstCaseProb_le M σ (Classical.arbitrary M.E)).trans (envProb_le_one M _ _ _ _)

def V_uni (M : RationalMEMDP) : ℝ :=
  ⨆ σ : Strategy M.S M.A, worstCaseProb M σ

def V_uni_stateOnly (M : RationalMEMDP) : ℝ :=
  ⨆ σ : {σ : Strategy M.S M.A // σ.IsStateHistoryOnly}, worstCaseProb M σ.1

lemma le_V_uni (M : RationalMEMDP) (σ : Strategy M.S M.A) :
    worstCaseProb M σ ≤ V_uni M :=
  le_ciSup ⟨1, Set.forall_mem_range.2 (fun τ => worstCaseProb_le_one M τ)⟩ σ

lemma V_uni_le (M : RationalMEMDP) {c : ℝ} (hc : ∀ σ : Strategy M.S M.A, worstCaseProb M σ ≤ c) :
    V_uni M ≤ c :=
  ciSup_le hc

lemma V_uni_stateOnly_le_V_uni (M : RationalMEMDP) :
    V_uni_stateOnly M ≤ V_uni M :=
  ciSup_le fun σ => le_V_uni M σ.1

lemma le_V_uni_stateOnly (M : RationalMEMDP) (σ : Strategy M.S M.A)
    (hσ : σ.IsStateHistoryOnly) :
    worstCaseProb M σ ≤ V_uni_stateOnly M :=
  le_ciSup (f := fun τ : {τ : Strategy M.S M.A // τ.IsStateHistoryOnly} => worstCaseProb M τ.1)
    ⟨1, Set.forall_mem_range.2 (fun τ => worstCaseProb_le_one M τ.1)⟩ ⟨σ, hσ⟩

end

end FrontierRL.MEMDPThreshold506

namespace FrontierRL.MEMDPThreshold506

open Finset

noncomputable section

-- Section 2: Deterministic 2-Counter Minsky Machines and the Reduction MEMDP M_M

inductive MinskyInst (Q : Type)
  | inc (counter : Fin 2) (next : Q)
  | dec (counter : Fin 2) (zeroNext posNext : Q)
  deriving DecidableEq

structure MinskyMachine where
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  q₀ : Q
  qHalt : Q
  inst : Q → MinskyInst Q

attribute [instance] MinskyMachine.fintypeQ MinskyMachine.decEqQ

structure MinskyConfig (Q : Type) where
  q : Q
  c : Fin 2 → ℕ

def otherCounter (c : Fin 2) : Fin 2 :=
  if c = 0 then 1 else 0

def counterIdx (c : Fin 2) : Fin 4 :=
  if c = 0 then 1 else 2

lemma counterIdx_ne_zero (c : Fin 2) : counterIdx c ≠ 0 := by
  fin_cases c <;> decide

lemma counterIdx_ne_three (c : Fin 2) : counterIdx c ≠ 3 := by
  fin_cases c <;> decide

lemma counterIdx_other_ne (c : Fin 2) : counterIdx (otherCounter c) ≠ counterIdx c := by
  fin_cases c <;> decide

lemma otherCounter_ne (c : Fin 2) : otherCounter c ≠ c := by
  fin_cases c <;> decide

lemma otherCounter_otherCounter (c : Fin 2) : otherCounter (otherCounter c) = c := by
  fin_cases c <;> decide

def MinskyMachine.step (M : MinskyMachine) (cfg : MinskyConfig M.Q) : MinskyConfig M.Q :=
  if cfg.q = M.qHalt then cfg
  else match M.inst cfg.q with
    | .inc ℓ q' => ⟨q', Function.update cfg.c ℓ (cfg.c ℓ + 1)⟩
    | .dec ℓ qz qp =>
        if cfg.c ℓ = 0 then ⟨qz, cfg.c⟩
        else ⟨qp, Function.update cfg.c ℓ (cfg.c ℓ - 1)⟩

def MinskyMachine.initConfig (M : MinskyMachine) : MinskyConfig M.Q :=
  ⟨M.q₀, fun _ => 0⟩

def MinskyMachine.run (M : MinskyMachine) (t : ℕ) : MinskyConfig M.Q :=
  M.step^[t] M.initConfig

lemma MinskyMachine.run_zero (M : MinskyMachine) : M.run 0 = M.initConfig := rfl

lemma MinskyMachine.run_succ (M : MinskyMachine) (t : ℕ) :
    M.run (t + 1) = M.step (M.run t) :=
  Function.iterate_succ_apply' M.step t M.initConfig

def MinskyMachine.Halts (M : MinskyMachine) : Prop :=
  ∃ t : ℕ, (M.run t).q = M.qHalt

def MinskyMachine.firstHaltTime {M : MinskyMachine} (h : M.Halts) : ℕ :=
  Nat.find h

lemma MinskyMachine.run_firstHaltTime {M : MinskyMachine} (h : M.Halts) :
    (M.run (M.firstHaltTime h)).q = M.qHalt :=
  Nat.find_spec h

lemma MinskyMachine.run_ne_qHalt_of_lt {M : MinskyMachine} (h : M.Halts)
    {t : ℕ} (ht : t < M.firstHaltTime h) :
    (M.run t).q ≠ M.qHalt :=
  Nat.find_min h ht

-- Environments (|E| = 16), Actions (|A| = 2), Depth-8 Binary Check Tree
abbrev Env := Fin 4 × Fin 4
abbrev Act := Fin 2
abbrev TreeNode := Σ r : Fin 8, (Fin r.val → Fin 2)

lemma card_Env : Fintype.card Env = 16 := by decide
lemma card_Act : Fintype.card Act = 2 := by decide

def chkRoot : TreeNode := ⟨⟨0, by decide⟩, Fin.elim0⟩

def treeChild (r : Fin 8) (hr : r.val < 7) (w : Fin r.val → Fin 2) (a : Fin 2) : TreeNode :=
  ⟨⟨r.val + 1, by omega⟩, Fin.snoc w a⟩

def treeLeaf (w : Fin 7 → Fin 2) (a : Fin 2) : Fin 8 → Fin 2 :=
  Fin.snoc w a

def bitsToFin4 (b₀ b₁ : Fin 2) : Fin 4 :=
  ⟨2 * b₀.val + b₁.val, by omega⟩

def fin4Hi (x : Fin 4) : Fin 2 := ⟨x.val / 2, by omega⟩
def fin4Lo (x : Fin 4) : Fin 2 := ⟨x.val % 2, by omega⟩

lemma bitsToFin4_hi_lo (x : Fin 4) : bitsToFin4 (fin4Hi x) (fin4Lo x) = x := by
  fin_cases x <;> decide

lemma fin4Hi_bitsToFin4 (b₀ b₁ : Fin 2) : fin4Hi (bitsToFin4 b₀ b₁) = b₀ := by
  fin_cases b₀ <;> fin_cases b₁ <;> decide

lemma fin4Lo_bitsToFin4 (b₀ b₁ : Fin 2) : fin4Lo (bitsToFin4 b₀ b₁) = b₁ := by
  fin_cases b₀ <;> fin_cases b₁ <;> decide

def leafEquiv : (Fin 8 → Fin 2) ≃ Env × Env where
  toFun u :=
    ((bitsToFin4 (u 0) (u 1), bitsToFin4 (u 2) (u 3)),
     (bitsToFin4 (u 4) (u 5), bitsToFin4 (u 6) (u 7)))
  invFun p i := match i with
    | ⟨0, _⟩ => fin4Hi p.1.1
    | ⟨1, _⟩ => fin4Lo p.1.1
    | ⟨2, _⟩ => fin4Hi p.1.2
    | ⟨3, _⟩ => fin4Lo p.1.2
    | ⟨4, _⟩ => fin4Hi p.2.1
    | ⟨5, _⟩ => fin4Lo p.2.1
    | ⟨6, _⟩ => fin4Hi p.2.2
    | ⟨7, _⟩ => fin4Lo p.2.2
  left_inv u := by
    funext i
    fin_cases i <;> simp [fin4Hi_bitsToFin4, fin4Lo_bitsToFin4]
  right_inv p := by
    rcases p with ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    simp [bitsToFin4_hi_lo]

-- State space S = {start} ⊔ S_chk ⊔ (Q ⊔ Q_L1 ⊔ Q_L2) ⊔ {top, bot}
inductive MState (Q : Type)
  | start
  | chk (node : TreeNode)
  | ctrl (q : Q)
  | loop1 (q : Q)
  | loop2 (q : Q)
  | top
  | bot
  deriving DecidableEq

namespace MState

variable {Q : Type}

def isActive : MState Q → Bool
  | ctrl _ => true
  | loop1 _ => true
  | loop2 _ => true
  | _ => false

def isMach : MState Q → Bool
  | ctrl _ => true
  | loop1 _ => true
  | loop2 _ => true
  | top => true
  | bot => true
  | _ => false

def equivSum (Q : Type) :
    MState Q ≃ Unit ⊕ TreeNode ⊕ Q ⊕ Q ⊕ Q ⊕ Unit ⊕ Unit where
  toFun
    | start => Sum.inl ()
    | chk w => Sum.inr (Sum.inl w)
    | ctrl q => Sum.inr (Sum.inr (Sum.inl q))
    | loop1 q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
    | loop2 q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))
    | top => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    | bot => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
  invFun
    | Sum.inl () => start
    | Sum.inr (Sum.inl w) => chk w
    | Sum.inr (Sum.inr (Sum.inl q)) => ctrl q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => loop1 q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => loop2 q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => top
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) => bot
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | w | q | q | q | ⟨⟩ | ⟨⟩ <;> rfl

instance instFintype [Fintype Q] : Fintype (MState Q) :=
  Fintype.ofEquiv _ (equivSum Q).symm

instance instNonempty : Nonempty (MState Q) := ⟨.start⟩

lemma ne_top_of_isActive {s : MState Q} (h : s.isActive = true) : s ≠ .top := by
  cases s <;> simp [isActive] at h ⊢

lemma ne_bot_of_isActive {s : MState Q} (h : s.isActive = true) : s ≠ .bot := by
  cases s <;> simp [isActive] at h ⊢

lemma isMach_of_isActive {s : MState Q} (h : s.isActive = true) : s.isMach = true := by
  cases s <;> simp [isActive, isMach] at h ⊢

end MState

-- Section 2.2: Primitive Rational Transition Templates
section Templates

variable {Q : Type} [DecidableEq Q]

def diracKernel (t : MState Q) (_ : Env) (s' : MState Q) : ℚ :=
  if s' = t then 1 else 0

lemma diracKernel_nonneg (t : MState Q) (e : Env) (s' : MState Q) :
    0 ≤ diracKernel t e s' := by
  unfold diracKernel; split_ifs <;> norm_num

lemma diracKernel_sum_one [Fintype Q] (t : MState Q) (e : Env) :
    ∑ s' : MState Q, diracKernel t e s' = 1 := by
  simp [diracKernel]

def scaleKernel (ρ : Fin 4 → ℚ) (s_next : MState Q) (e : Env) (s' : MState Q) : ℚ :=
  let p := ρ e.1 * ρ e.2
  if s' = s_next then p
  else if s' = .top then (1 - p) / 2
  else if s' = .bot then (1 - p) / 2
  else 0

lemma scaleKernel_nonneg (ρ : Fin 4 → ℚ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (s_next : MState Q) (e : Env) (s' : MState Q) :
    0 ≤ scaleKernel ρ s_next e s' := by
  unfold scaleKernel
  have hp0 : 0 ≤ ρ e.1 * ρ e.2 := mul_nonneg (hρ e.1).1 (hρ e.2).1
  have hp1 : ρ e.1 * ρ e.2 ≤ 1 := by
    calc ρ e.1 * ρ e.2 ≤ 1 * 1 := mul_le_mul (hρ e.1).2 (hρ e.2).2 (hρ e.2).1 zero_le_one
      _ = 1 := one_mul 1
  split_ifs <;> linarith

lemma scaleKernel_sum_one [Fintype Q] (ρ : Fin 4 → ℚ) (s_next : MState Q)
    (hact : s_next.isActive = true) (e : Env) :
    ∑ s' : MState Q, scaleKernel ρ s_next e s' = 1 := by
  have hnt : s_next ≠ .top := MState.ne_top_of_isActive hact
  have hnb : s_next ≠ .bot := MState.ne_bot_of_isActive hact
  have htb : (MState.top : MState Q) ≠ .bot := fun h => MState.noConfusion h
  have hsum : ∑ s' : MState Q, scaleKernel ρ s_next e s' =
      scaleKernel ρ s_next e s_next + scaleKernel ρ s_next e .top +
        scaleKernel ρ s_next e .bot := by
    rw [← Finset.sum_subset (s₁ := {s_next, .top, .bot}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [hnt, hnb]),
        Finset.sum_insert (by simp [htb]), Finset.sum_singleton]
      ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [scaleKernel, hx.1, hx.2.1, hx.2.2]
  rw [hsum]
  simp only [scaleKernel, ↓reduceIte, hnt.symm, hnb.symm, htb.symm]
  ring

def checkKernel (ℓ : Fin 4) (s_next : MState Q) (e : Env) (s' : MState Q) : ℚ :=
  if s' = s_next then 1 / 2
  else if s' = .top then
    if e = (0, 0) ∨ e = (ℓ, ℓ) then 0
    else if e = (0, ℓ) ∨ e = (ℓ, 0) then 1 / 2
    else 1 / 4
  else if s' = .bot then
    if e = (0, 0) ∨ e = (ℓ, ℓ) then 1 / 2
    else if e = (0, ℓ) ∨ e = (ℓ, 0) then 0
    else 1 / 4
  else 0

lemma checkKernel_nonneg (ℓ : Fin 4) (s_next : MState Q) (e : Env) (s' : MState Q) :
    0 ≤ checkKernel ℓ s_next e s' := by
  unfold checkKernel
  split_ifs <;> norm_num

lemma checkKernel_sum_one [Fintype Q] (ℓ : Fin 4) (s_next : MState Q)
    (hact : s_next.isActive = true) (e : Env) :
    ∑ s' : MState Q, checkKernel ℓ s_next e s' = 1 := by
  have hnt : s_next ≠ .top := MState.ne_top_of_isActive hact
  have hnb : s_next ≠ .bot := MState.ne_bot_of_isActive hact
  have htb : (MState.top : MState Q) ≠ .bot := fun h => MState.noConfusion h
  have hsum : ∑ s' : MState Q, checkKernel ℓ s_next e s' =
      checkKernel ℓ s_next e s_next + checkKernel ℓ s_next e .top +
        checkKernel ℓ s_next e .bot := by
    rw [← Finset.sum_subset (s₁ := {s_next, .top, .bot}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [hnt, hnb]),
        Finset.sum_insert (by simp [htb]), Finset.sum_singleton]
      ring
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [checkKernel, hx.1, hx.2.1, hx.2.2]
  rw [hsum]
  simp only [checkKernel, ↓reduceIte, hnt.symm, hnb.symm, htb.symm]
  split_ifs <;> norm_num

def betTopProb (e₁ e₂ e : Env) : ℚ :=
  (1 / 2 : ℚ) + (if e = e₁ then 1 / 2 else 0) - (if e = e₂ then 1 / 2 else 0)

def betKernel (e₁ e₂ : Env) (e : Env) (s' : MState Q) : ℚ :=
  if s' = .top then betTopProb e₁ e₂ e
  else if s' = .bot then 1 - betTopProb e₁ e₂ e
  else 0

lemma betTopProb_nonneg (e₁ e₂ e : Env) : 0 ≤ betTopProb e₁ e₂ e := by
  unfold betTopProb; split_ifs <;> norm_num

lemma betTopProb_le_one (e₁ e₂ e : Env) : betTopProb e₁ e₂ e ≤ 1 := by
  unfold betTopProb; split_ifs <;> norm_num

lemma betKernel_nonneg (e₁ e₂ : Env) (e : Env) (s' : MState Q) :
    0 ≤ betKernel e₁ e₂ e s' := by
  unfold betKernel
  have h0 := betTopProb_nonneg e₁ e₂ e
  have h1 := betTopProb_le_one e₁ e₂ e
  split_ifs <;> linarith

lemma betKernel_sum_one [Fintype Q] (e₁ e₂ : Env) (e : Env) :
    ∑ s' : MState Q, betKernel e₁ e₂ e s' = 1 := by
  have htb : (MState.top : MState Q) ≠ .bot := fun h => MState.noConfusion h
  have hsum : ∑ s' : MState Q, betKernel e₁ e₂ e s' =
      betKernel e₁ e₂ e (MState.top : MState Q) + betKernel e₁ e₂ e (MState.bot : MState Q) := by
    rw [← Finset.sum_subset (s₁ := ({.top, .bot} : Finset (MState Q))) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [htb]), Finset.sum_singleton]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [betKernel, hx.1, hx.2]
  rw [hsum]
  simp only [betKernel, ↓reduceIte, htb.symm]
  ring

end Templates

-- Section 2.3: Scaling Parameter Vectors and Full Transition Kernel P_e(s, a)
def rhoInc (c : Fin 2) (i : Fin 4) : ℚ :=
  if i = counterIdx c then 1 / 2 else 1 / 4

def rhoDec (c : Fin 2) (i : Fin 4) : ℚ :=
  if i = counterIdx c then 1 / 4 else 1 / 2

def rhoStep1 (c : Fin 2) (i : Fin 4) : ℚ :=
  if i = counterIdx c ∨ i = 3 then 1 / 2 else 1

def rhoStep2 (c : Fin 2) (i : Fin 4) : ℚ :=
  if i = counterIdx c ∨ i = 3 then 1 else 1 / 2

lemma rhoInc_bounds (c : Fin 2) (i : Fin 4) : 0 ≤ rhoInc c i ∧ rhoInc c i ≤ 1 := by
  unfold rhoInc; split_ifs <;> norm_num

lemma rhoDec_bounds (c : Fin 2) (i : Fin 4) : 0 ≤ rhoDec c i ∧ rhoDec c i ≤ 1 := by
  unfold rhoDec; split_ifs <;> norm_num

lemma rhoStep1_bounds (c : Fin 2) (i : Fin 4) : 0 ≤ rhoStep1 c i ∧ rhoStep1 c i ≤ 1 := by
  unfold rhoStep1; split_ifs <;> norm_num

lemma rhoStep2_bounds (c : Fin 2) (i : Fin 4) : 0 ≤ rhoStep2 c i ∧ rhoStep2 c i ≤ 1 := by
  unfold rhoStep2; split_ifs <;> norm_num

def memdpP (M : MinskyMachine) (e : Env) (s : MState M.Q) (a : Act) (s' : MState M.Q) : ℚ :=
  match s with
  | .start =>
      if s' = .ctrl M.q₀ then 1 / 9
      else if s' = .chk chkRoot then 8 / 9
      else 0
  | .top => diracKernel .top e s'
  | .bot => diracKernel .bot e s'
  | .chk ⟨r, w⟩ =>
      if hr : r.val < 7 then
        diracKernel (.chk (treeChild r hr w a)) e s'
      else
        let p := leafEquiv (treeLeaf (w ∘ Fin.cast (by omega)) a)
        betKernel p.1 p.2 e s'
  | .ctrl q =>
      if q = M.qHalt then diracKernel .bot e s'
      else match M.inst q with
        | .inc c q' => scaleKernel (rhoInc c) (.ctrl q') e s'
        | .dec c qz _ =>
            if a = 0 then checkKernel (counterIdx c) (.ctrl qz) e s'
            else scaleKernel (rhoDec c) (.loop1 q) e s'
  | .loop1 q =>
      if q = M.qHalt then diracKernel .bot e s'
      else match M.inst q with
        | .inc _ _ => diracKernel .bot e s'
        | .dec c _ _ =>
            if a = 0 then scaleKernel (rhoStep1 c) (.loop1 q) e s'
            else checkKernel (counterIdx c) (.loop2 q) e s'
  | .loop2 q =>
      if q = M.qHalt then diracKernel .bot e s'
      else match M.inst q with
        | .inc _ _ => diracKernel .bot e s'
        | .dec c _ qp =>
            if a = 0 then scaleKernel (rhoStep2 c) (.loop2 q) e s'
            else checkKernel 3 (.ctrl qp) e s'

lemma memdpP_nonneg (M : MinskyMachine) (e : Env) (s : MState M.Q) (a : Act) (s' : MState M.Q) :
    0 ≤ memdpP M e s a s' := by
  cases s with
  | start => simp only [memdpP]; split_ifs <;> norm_num
  | top => exact diracKernel_nonneg _ e s'
  | bot => exact diracKernel_nonneg _ e s'
  | chk node =>
      rcases node with ⟨r, w⟩
      simp only [memdpP]
      split_ifs
      · exact diracKernel_nonneg _ e s'
      · exact betKernel_nonneg _ _ e s'
  | ctrl q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · rw [if_pos hq]; exact diracKernel_nonneg _ e s'
      · rw [if_neg hq]
        cases M.inst q with
        | inc c q' => exact scaleKernel_nonneg _ (rhoInc_bounds c) _ e s'
        | dec c qz qp =>
            dsimp only
            split_ifs
            · exact checkKernel_nonneg _ _ e s'
            · exact scaleKernel_nonneg _ (rhoDec_bounds c) _ e s'
  | loop1 q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · rw [if_pos hq]; exact diracKernel_nonneg _ e s'
      · rw [if_neg hq]
        cases M.inst q with
        | inc _ _ => exact diracKernel_nonneg _ e s'
        | dec c _ _ =>
            dsimp only
            split_ifs
            · exact scaleKernel_nonneg _ (rhoStep1_bounds c) _ e s'
            · exact checkKernel_nonneg _ _ e s'
  | loop2 q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · rw [if_pos hq]; exact diracKernel_nonneg _ e s'
      · rw [if_neg hq]
        cases M.inst q with
        | inc _ _ => exact diracKernel_nonneg _ e s'
        | dec c _ _ =>
            dsimp only
            split_ifs
            · exact scaleKernel_nonneg _ (rhoStep2_bounds c) _ e s'
            · exact checkKernel_nonneg _ _ e s'

lemma memdpP_sum_one (M : MinskyMachine) (e : Env) (s : MState M.Q) (a : Act) :
    ∑ s' : MState M.Q, memdpP M e s a s' = 1 := by
  cases s with
  | start =>
      have hne : (MState.ctrl M.q₀ : MState M.Q) ≠ .chk chkRoot := fun h => MState.noConfusion h
      have hsum : ∑ s' : MState M.Q, memdpP M e .start a s' =
          memdpP M e .start a (.ctrl M.q₀) + memdpP M e .start a (.chk chkRoot) := by
        rw [← Finset.sum_subset (s₁ := {.ctrl M.q₀, .chk chkRoot}) (Finset.subset_univ _)]
        · rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [memdpP, hx.1, hx.2]
      rw [hsum]
      simp only [memdpP, ↓reduceIte, hne.symm]
      norm_num
  | top => exact diracKernel_sum_one _ e
  | bot => exact diracKernel_sum_one _ e
  | chk node =>
      rcases node with ⟨r, w⟩
      simp only [memdpP]
      split_ifs
      · exact diracKernel_sum_one _ e
      · exact betKernel_sum_one _ _ e
  | ctrl q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · simp only [hq, ↓reduceIte]; exact diracKernel_sum_one _ e
      · simp only [hq, ↓reduceIte]
        cases M.inst q with
        | inc c q' => exact scaleKernel_sum_one _ _ rfl e
        | dec c qz qp =>
            dsimp only
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte]; exact checkKernel_sum_one _ _ rfl e
            · simp only [ha, ↓reduceIte]; exact scaleKernel_sum_one _ _ rfl e
  | loop1 q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · simp only [hq, ↓reduceIte]; exact diracKernel_sum_one _ e
      · simp only [hq, ↓reduceIte]
        cases M.inst q with
        | inc _ _ => exact diracKernel_sum_one _ e
        | dec c _ _ =>
            dsimp only
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte]; exact scaleKernel_sum_one _ _ rfl e
            · simp only [ha, ↓reduceIte]; exact checkKernel_sum_one _ _ rfl e
  | loop2 q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · simp only [hq, ↓reduceIte]; exact diracKernel_sum_one _ e
      · simp only [hq, ↓reduceIte]
        cases M.inst q with
        | inc _ _ => exact diracKernel_sum_one _ e
        | dec c _ _ =>
            dsimp only
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte]; exact scaleKernel_sum_one _ _ rfl e
            · simp only [ha, ↓reduceIte]; exact checkKernel_sum_one _ _ rfl e

def memdpPrio {Q : Type} : MState Q → ℕ
  | .top => 0
  | _ => 1

-- Lemma 2.1: Well-defined finite rational MEMDP M_M with |A| = 2, |E| = 16, pure reachability parity
def memdpOfMinsky (M : MinskyMachine) : RationalMEMDP where
  S := MState M.Q
  A := Act
  E := Env
  s₀ := .start
  P := memdpP M
  P_nonneg := memdpP_nonneg M
  P_sum_one := memdpP_sum_one M
  prio := memdpPrio

lemma memdpOfMinsky_card_A (M : MinskyMachine) : Fintype.card (memdpOfMinsky M).A = 2 := card_Act
lemma memdpOfMinsky_card_E (M : MinskyMachine) : Fintype.card (memdpOfMinsky M).E = 16 := card_Env

lemma memdpOfMinsky_prio_top (M : MinskyMachine) : (memdpOfMinsky M).prio .top = 0 := rfl

lemma memdpOfMinsky_prio_ne_top (M : MinskyMachine) {s : MState M.Q} (hs : s ≠ .top) :
    (memdpOfMinsky M).prio s = 1 := by
  cases s <;> simp [memdpOfMinsky, memdpPrio] at hs ⊢

lemma memdpP_top (M : MinskyMachine) (e : Env) (a : Act) (s' : MState M.Q) :
    memdpP M e .top a s' = if s' = .top then 1 else 0 := rfl

lemma memdpP_bot (M : MinskyMachine) (e : Env) (a : Act) (s' : MState M.Q) :
    memdpP M e .bot a s' = if s' = .bot then 1 else 0 := rfl

-- Closure of S_mach under memdpP
lemma memdpP_zero_of_isMach_not_isMach (M : MinskyMachine) (e : Env)
    {s s' : MState M.Q} (hs : s.isMach = true) (hs' : s'.isMach = false) (a : Act) :
    memdpP M e s a s' = 0 := by
  have hnt : s' ≠ .top := by intro h; subst h; simp [MState.isMach] at hs'
  have hnb : s' ≠ .bot := by intro h; subst h; simp [MState.isMach] at hs'
  have hna : ∀ t : MState M.Q, t.isActive = true → s' ≠ t := by
    intro t ht heq; subst heq
    have := MState.isMach_of_isActive ht
    rw [hs'] at this; exact Bool.noConfusion this
  cases s with
  | start => simp [MState.isMach] at hs
  | chk _ => simp [MState.isMach] at hs
  | top => simp [memdpP, diracKernel, hnt]
  | bot => simp [memdpP, diracKernel, hnb]
  | ctrl q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · rw [if_pos hq]; simp [diracKernel, hnb]
      · rw [if_neg hq]
        cases M.inst q with
        | inc c q' => simp [scaleKernel, hna (.ctrl q') rfl, hnt, hnb]
        | dec c qz qp =>
            dsimp only
            split_ifs
            · simp [checkKernel, hna (.ctrl qz) rfl, hnt, hnb]
            · simp [scaleKernel, hna (.loop1 q) rfl, hnt, hnb]
  | loop1 q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · rw [if_pos hq]; simp [diracKernel, hnb]
      · rw [if_neg hq]
        cases M.inst q with
        | inc _ _ => simp [diracKernel, hnb]
        | dec c _ _ =>
            dsimp only
            split_ifs
            · simp [scaleKernel, hna (.loop1 q) rfl, hnt, hnb]
            · simp [checkKernel, hna (.loop2 q) rfl, hnt, hnb]
  | loop2 q =>
      simp only [memdpP]
      by_cases hq : q = M.qHalt
      · rw [if_pos hq]; simp [diracKernel, hnb]
      · rw [if_neg hq]
        cases M.inst q with
        | inc _ _ => simp [diracKernel, hnb]
        | dec c _ qp =>
            dsimp only
            split_ifs
            · simp [scaleKernel, hna (.loop2 q) rfl, hnt, hnb]
            · simp [checkKernel, hna (.ctrl qp) rfl, hnt, hnb]

-- Lemma 2.2: Exact parity-reachability equivalence on memdpOfMinsky M
lemma memdpOfMinsky_parity_eq_reach (M : MinskyMachine) (e : Env)
    (s_init : MState M.Q) (σ : Strategy (MState M.Q) Act) :
    envProb (memdpOfMinsky M) e s_init σ (ParityEvent (memdpOfMinsky M).prio) =
      envProb (memdpOfMinsky M) e s_init σ (ReachEvent .top) :=
  pathMeasure_parity_eq_reach_of_absorbing (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
    memdpPrio .top rfl (fun _ hs => memdpOfMinsky_prio_ne_top M hs) (memdpP_top M e) s_init σ

-- One-step conditioning at start state s₀ (used in both Propositions 5.1 and 6.2)
lemma memdpOfMinsky_start_decomp (M : MinskyMachine) (e : Env) (σ : Strategy (MState M.Q) Act) :
    envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) =
      ∑ a₀ : Act, σ.prob (.nil .start) a₀ *
        ((1 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) (σ.shift .start a₀) (ReachEvent .top) +
         (8 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.chk chkRoot) (σ.shift .start a₀) (ReachEvent .top)) := by
  rw [memdpOfMinsky_parity_eq_reach]
  unfold envProb
  dsimp only [memdpOfMinsky]
  rw [pathMeasure_reach_one_step (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
    .start .top (fun h => MState.noConfusion h) σ]
  congr 1; ext a₀
  congr 1
  have hne : (MState.ctrl M.q₀ : MState M.Q) ≠ .chk chkRoot := fun h => MState.noConfusion h
  rw [← Finset.sum_subset (s₁ := ({.ctrl M.q₀, .chk chkRoot} : Finset (MState M.Q)))
    (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    simp only [memdpP, ↓reduceIte, hne.symm]
    norm_num
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [memdpP, hx.1, hx.2]

end

end FrontierRL.MEMDPThreshold506

namespace FrontierRL.MEMDPThreshold506

open Finset

noncomputable section

-- Section 3: Analysis of the Depth-8 Binary Primal-Compensation Check Tree

lemma avg_betTopProb (e₁ e₂ : Env) :
    (1 / 16 : ℝ) * ∑ e : Env, (betTopProb e₁ e₂ e : ℝ) = 1 / 2 := by
  have hbet : ∀ e : Env, (betTopProb e₁ e₂ e : ℝ) =
      (1 / 2 : ℝ) + (if e = e₁ then (1 / 2 : ℝ) else 0) -
        (if e = e₂ then (1 / 2 : ℝ) else 0) := by
    intro e
    simp only [betTopProb, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    split_ifs <;> norm_num
  have hsum : ∑ e : Env, (betTopProb e₁ e₂ e : ℝ) = 8 := by
    simp_rw [hbet]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [hsum]
  norm_num

-- One-step reachability formula at any internal check tree node (r < 7)
lemma checkTree_step_internal (M : MinskyMachine) (e : Env)
    (r : Fin 8) (hr : r.val < 7) (w : Fin r.val → Fin 2)
    (σ : Strategy (MState M.Q) Act) :
    envProb (memdpOfMinsky M) e (.chk ⟨r, w⟩) σ (ReachEvent .top) =
      ∑ a : Act, σ.prob (.nil (.chk ⟨r, w⟩)) a *
        envProb (memdpOfMinsky M) e (.chk (treeChild r hr w a))
          (σ.shift (.chk ⟨r, w⟩) a) (ReachEvent .top) := by
  unfold envProb
  dsimp only [memdpOfMinsky]
  rw [pathMeasure_reach_one_step (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
    (.chk ⟨r, w⟩) .top (fun h => MState.noConfusion h) σ]
  congr 1; ext a
  congr 1
  rw [Finset.sum_eq_single (.chk (treeChild r hr w a))]
  · simp [memdpP, hr, diracKernel]
  · intro s' _ hs'
    simp [memdpP, hr, diracKernel, hs']
  · intro h; exact absurd (Finset.mem_univ _) h

-- One-step reachability formula at a depth-7 check tree node (r = 7)
lemma checkTree_step_leaf (M : MinskyMachine) (e : Env)
    (r : Fin 8) (hr : ¬ r.val < 7) (w : Fin r.val → Fin 2)
    (σ : Strategy (MState M.Q) Act) :
    envProb (memdpOfMinsky M) e (.chk ⟨r, w⟩) σ (ReachEvent .top) =
      ∑ a : Act, σ.prob (.nil (.chk ⟨r, w⟩)) a *
        (betTopProb
          (leafEquiv (treeLeaf (w ∘ Fin.cast (by omega)) a)).1
          (leafEquiv (treeLeaf (w ∘ Fin.cast (by omega)) a)).2 e : ℝ) := by
  unfold envProb
  dsimp only [memdpOfMinsky]
  rw [pathMeasure_reach_one_step (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
    (.chk ⟨r, w⟩) .top (fun h => MState.noConfusion h) σ]
  congr 1; ext a
  congr 1
  have htb : (MState.top : MState M.Q) ≠ .bot := fun h => MState.noConfusion h
  rw [← Finset.sum_subset (s₁ := ({.top, .bot} : Finset (MState M.Q))) (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simp [htb]), Finset.sum_singleton]
    have htop := pathMeasure_reach_self (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
      .top (σ.shift (.chk ⟨r, w⟩) a)
    have hbot := pathMeasure_reach_of_absorbing_ne (memdpP M e) (memdpP_nonneg M e)
      (memdpP_sum_one M e) .bot .top (fun h => MState.noConfusion h) (memdpP_bot M e)
      (σ.shift (.chk ⟨r, w⟩) a)
    simp only [memdpP, dif_neg hr, betKernel, ↓reduceIte, htb.symm]
    rw [htop, hbot]
    ring
  · intro s' _ hs'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
    simp [memdpP, dif_neg hr, betKernel, hs'.1, hs'.2]

-- Lemma 3.1 (Uniform-Prior Invariance on the Check Tree): holds at every node, hence at chkRoot
lemma checkTree_avg_invariant_node (M : MinskyMachine) :
    ∀ (k : ℕ) (r : Fin 8) (_hrk : r.val + k = 7) (w : Fin r.val → Fin 2)
      (σ : Strategy (MState M.Q) Act),
      (1 / 16 : ℝ) * ∑ e : Env,
        envProb (memdpOfMinsky M) e (.chk ⟨r, w⟩) σ (ReachEvent .top) = 1 / 2
  | 0, r, hrk, w, σ => by
      have hnot : ¬ r.val < 7 := by omega
      simp_rw [checkTree_step_leaf M _ r hnot w σ]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ a : Act, (1 / 16 : ℝ) * ∑ e : Env,
            σ.prob (.nil (.chk ⟨r, w⟩)) a *
              (betTopProb
                (leafEquiv (treeLeaf (w ∘ Fin.cast (by omega)) a)).1
                (leafEquiv (treeLeaf (w ∘ Fin.cast (by omega)) a)).2 e : ℝ)
          = ∑ a : Act, σ.prob (.nil (.chk ⟨r, w⟩)) a *
              ((1 / 16 : ℝ) * ∑ e : Env,
                (betTopProb
                  (leafEquiv (treeLeaf (w ∘ Fin.cast (by omega)) a)).1
                  (leafEquiv (treeLeaf (w ∘ Fin.cast (by omega)) a)).2 e : ℝ)) := by
            congr 1; ext a; rw [← Finset.mul_sum]; ring
        _ = ∑ a : Act, σ.prob (.nil (.chk ⟨r, w⟩)) a * (1 / 2) := by
            congr 1; ext a; rw [avg_betTopProb]
        _ = (∑ a : Act, σ.prob (.nil (.chk ⟨r, w⟩)) a) * (1 / 2) := by rw [← Finset.sum_mul]
        _ = 1 / 2 := by rw [σ.prob_sum_one, one_mul]
  | k + 1, r, hrk, w, σ => by
      have hlt : r.val < 7 := by omega
      simp_rw [checkTree_step_internal M _ r hlt w σ]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ a : Act, (1 / 16 : ℝ) * ∑ e : Env,
            σ.prob (.nil (.chk ⟨r, w⟩)) a *
              envProb (memdpOfMinsky M) e (.chk (treeChild r hlt w a))
                (σ.shift (.chk ⟨r, w⟩) a) (ReachEvent .top)
          = ∑ a : Act, σ.prob (.nil (.chk ⟨r, w⟩)) a *
              ((1 / 16 : ℝ) * ∑ e : Env,
                envProb (memdpOfMinsky M) e (.chk (treeChild r hlt w a))
                  (σ.shift (.chk ⟨r, w⟩) a) (ReachEvent .top)) := by
            congr 1; ext a; rw [← Finset.mul_sum]; ring
        _ = ∑ a : Act, σ.prob (.nil (.chk ⟨r, w⟩)) a * (1 / 2) := by
            congr 1; ext a
            exact congrArg (σ.prob (.nil (.chk ⟨r, w⟩)) a * ·)
              (checkTree_avg_invariant_node M k ⟨r.val + 1, by omega⟩ (by dsimp; omega)
                (Fin.snoc w a) (σ.shift (.chk ⟨r, w⟩) a))
        _ = (∑ a : Act, σ.prob (.nil (.chk ⟨r, w⟩)) a) * (1 / 2) := by rw [← Finset.sum_mul]
        _ = 1 / 2 := by rw [σ.prob_sum_one, one_mul]

theorem lemma_3_1_checkTree_invariance (M : MinskyMachine) (σ : Strategy (MState M.Q) Act) :
    (1 / 16 : ℝ) * ∑ e : Env,
      envProb (memdpOfMinsky M) e (.chk chkRoot) σ (ReachEvent .top) = 1 / 2 :=
  checkTree_avg_invariant_node M 7 ⟨0, by decide⟩ rfl Fin.elim0 σ

-- Lemma 3.2 (Exact Primal Compensation on the Check Tree)

def compPairWeight (d : Env → ℝ) (p : Env × Env) : ℝ :=
  let x : Env → ℝ := fun e => -(1 / 8 : ℝ) * d e
  let xp : Env → ℝ := fun e => max (x e) 0
  let xm : Env → ℝ := fun e => max (-x e) 0
  let Splus : ℝ := ∑ e : Env, xp e
  if Splus = 0 then
    if p = ((0, 0), (0, 0)) then 1 else 0
  else
    if p.1 ≠ p.2 then 2 * xp p.1 * xm p.2 / Splus
    else if p.1 = (0, 0) then 1 - 2 * Splus
    else 0

lemma compPairWeight_spec (d : Env → ℝ)
    (hd_bound : ∀ e : Env, -(1 / 2 : ℝ) ≤ d e ∧ d e ≤ 1 / 2)
    (hd_sum : ∑ e : Env, d e = 0) :
    (∀ p : Env × Env, 0 ≤ compPairWeight d p) ∧
    (∑ p : Env × Env, compPairWeight d p = 1) ∧
    (∀ e : Env, ∑ p : Env × Env, compPairWeight d p * (betTopProb p.1 p.2 e : ℝ) =
      1 / 2 - (1 / 8 : ℝ) * d e) := by
  let x : Env → ℝ := fun e => -(1 / 8 : ℝ) * d e
  let xp : Env → ℝ := fun e => max (x e) 0
  let xm : Env → ℝ := fun e => max (-x e) 0
  let Splus : ℝ := ∑ e : Env, xp e
  have hxp_nonneg : ∀ e, 0 ≤ xp e := fun e => le_max_right _ _
  have hxm_nonneg : ∀ e, 0 ≤ xm e := fun e => le_max_right _ _
  have hdiff : ∀ e, xp e - xm e = x e := by
    intro e; dsimp only [xp, xm]; rcases le_total (x e) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have habs : ∀ e, xp e + xm e = |x e| := by
    intro e; dsimp only [xp, xm]; rcases le_total (x e) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h]; ring
  have hprod0 : ∀ e, xp e * xm e = 0 := by
    intro e; dsimp only [xp, xm]; rcases le_total (x e) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (neg_nonpos.2 h), mul_zero]
  have hx_sum : ∑ e : Env, x e = 0 := by
    dsimp only [x]; rw [← Finset.mul_sum, hd_sum, mul_zero]
  have hxm_sum : ∑ e : Env, xm e = Splus := by
    have h0 : ∑ e : Env, (xp e - xm e) = 0 := by simpa [hdiff] using hx_sum
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have hSplus_nonneg : 0 ≤ Splus := Finset.sum_nonneg (fun e _ => hxp_nonneg e)
  have h2Splus_le : 2 * Splus ≤ 1 := by
    have h1 : 2 * Splus = ∑ e : Env, |x e| := by
      calc 2 * Splus = Splus + ∑ e : Env, xm e := by rw [hxm_sum]; ring
        _ = ∑ e : Env, (xp e + xm e) := by rw [Finset.sum_add_distrib]
        _ = ∑ e : Env, |x e| := by simp_rw [habs]
    have h2 : ∑ e : Env, |x e| ≤ ∑ _e : Env, (1 / 16 : ℝ) := by
      refine Finset.sum_le_sum fun e _ => ?_
      dsimp only [x]
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      have hde : |d e| ≤ 1 / 2 := abs_le.2 (hd_bound e)
      linarith
    have h3 : ∑ _e : Env, (1 / 16 : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul]
      norm_num
    linarith
  have hbet : ∀ (e₁ e₂ e : Env),
      (betTopProb e₁ e₂ e : ℝ) =
        (1 / 2 : ℝ) + (if e = e₁ then (1 / 2 : ℝ) else 0) - (if e = e₂ then (1 / 2 : ℝ) else 0) := by
    intro e₁ e₂ e
    simp only [betTopProb, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    split_ifs <;> norm_num
  by_cases hS0 : Splus = 0
  · have hxp0 : ∀ e, xp e = 0 := fun e =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hxp_nonneg i)).1 hS0 e (Finset.mem_univ e)
    have hxm0 : ∀ e, xm e = 0 := fun e =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hxm_nonneg i)).1
        (hxm_sum.trans hS0) e (Finset.mem_univ e)
    have hx0 : ∀ e, x e = 0 := fun e => by rw [← hdiff e, hxp0 e, hxm0 e, sub_zero]
    have hw_eq : ∀ p, compPairWeight d p = if p = ((0, 0), (0, 0)) then 1 else 0 := fun p => by
      change (if Splus = 0 then (if p = ((0, 0), (0, 0)) then 1 else 0) else _) = _
      rw [if_pos hS0]
    refine ⟨fun p => by rw [hw_eq]; split_ifs <;> norm_num, ?_, ?_⟩
    · simp_rw [hw_eq]; simp
    · intro e
      simp_rw [hw_eq]
      rw [Finset.sum_eq_single (((0, 0), (0, 0)) : Env × Env)]
      · simp only [↓reduceIte, one_mul, hbet (0, 0) (0, 0) e]
        have := hx0 e
        dsimp only [x] at this
        linarith
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hw_eq : ∀ p : Env × Env, compPairWeight d p =
        if p.1 ≠ p.2 then 2 * xp p.1 * xm p.2 / Splus
        else if p.1 = (0, 0) then 1 - 2 * Splus
        else 0 := fun p => by
      change (if Splus = 0 then _ else
        if p.1 ≠ p.2 then 2 * xp p.1 * xm p.2 / Splus
        else if p.1 = (0, 0) then 1 - 2 * Splus
        else 0) = _
      rw [if_neg hS0]
    have hw_nonneg : ∀ p : Env × Env, 0 ≤ compPairWeight d p := by
      intro p; rw [hw_eq]
      split_ifs
      · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hxp_nonneg _)) (hxm_nonneg _))
          hSplus_nonneg
      · linarith
      · exact le_rfl
    have hsum_off : ∑ e₁ : Env, ∑ e₂ : Env,
        (if e₁ ≠ e₂ then 2 * xp e₁ * xm e₂ / Splus else 0) = 2 * Splus := by
      have hsame : ∀ e₁ e₂ : Env,
          (if e₁ ≠ e₂ then 2 * xp e₁ * xm e₂ / Splus else 0) = 2 * xp e₁ * xm e₂ / Splus := by
        intro e₁ e₂
        by_cases h : e₁ = e₂
        · subst h; simp [mul_assoc, hprod0]
        · simp [h]
      simp_rw [hsame]
      calc ∑ e₁ : Env, ∑ e₂ : Env, 2 * xp e₁ * xm e₂ / Splus
          = ∑ e₁ : Env, (2 * xp e₁ / Splus) * ∑ e₂ : Env, xm e₂ := by
            congr 1; ext e₁; rw [Finset.mul_sum]; congr 1; ext e₂; ring
        _ = ∑ e₁ : Env, 2 * xp e₁ := by
            congr 1; ext e₁; rw [hxm_sum]; field_simp [hS0]
        _ = 2 * Splus := by rw [← Finset.mul_sum]
    have hw_sum : ∑ p : Env × Env, compPairWeight d p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [hw_eq]
      have hsplit : ∀ e₁ e₂ : Env,
          (if e₁ ≠ e₂ then 2 * xp e₁ * xm e₂ / Splus
            else if e₁ = (0, 0) then 1 - 2 * Splus else 0) =
          (if e₁ ≠ e₂ then 2 * xp e₁ * xm e₂ / Splus else 0) +
          (if e₁ = e₂ ∧ e₁ = (0, 0) then 1 - 2 * Splus else 0) := by
        intro e₁ e₂
        by_cases h1 : e₁ = e₂
        · subst h1; by_cases h2 : e₁ = (0, 0) <;> simp [h2]
        · simp [h1]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hsum_off]
      have hdiag : ∑ e₁ : Env, ∑ e₂ : Env,
          (if e₁ = e₂ ∧ e₁ = (0, 0) then 1 - 2 * Splus else 0) = 1 - 2 * Splus := by
        rw [Finset.sum_eq_single ((0, 0) : Env)]
        · rw [Finset.sum_eq_single ((0, 0) : Env)]
          · simp
          · intro e₂ _ h2; simp [Ne.symm h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro e₁ _ h1
          apply Finset.sum_eq_zero; intro e₂ _; simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdiag]; ring
    refine ⟨hw_nonneg, hw_sum, ?_⟩
    intro e
    simp_rw [hbet]
    have hlin : ∑ p : Env × Env,
        compPairWeight d p *
          ((1 / 2 : ℝ) + (if e = p.1 then (1 / 2 : ℝ) else 0) -
            (if e = p.2 then (1 / 2 : ℝ) else 0)) =
        (1 / 2 : ℝ) * (∑ p : Env × Env, compPairWeight d p) +
        (1 / 2 : ℝ) * (∑ p : Env × Env, if e = p.1 then compPairWeight d p else 0) -
        (1 / 2 : ℝ) * (∑ p : Env × Env, if e = p.2 then compPairWeight d p else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      congr 1; ext p
      split_ifs <;> ring
    rw [hlin, hw_sum, mul_one]
    have hA : ∑ p : Env × Env, (if e = p.1 then compPairWeight d p else 0) =
        ∑ e₂ : Env, compPairWeight d (e, e₂) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single e]
      · simp
      · intro e₁ _ h1; apply Finset.sum_eq_zero; intro e₂ _; simp [Ne.symm h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : ∑ p : Env × Env, (if e = p.2 then compPairWeight d p else 0) =
        ∑ e₁ : Env, compPairWeight d (e₁, e) := by
      rw [Fintype.sum_prod_type]
      congr 1; ext e₁
      rw [Finset.sum_eq_single e]
      · simp
      · intro e₂ _ h2; simp [Ne.symm h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiff_terms :
        (∑ p : Env × Env, if e = p.1 then compPairWeight d p else 0) -
        (∑ p : Env × Env, if e = p.2 then compPairWeight d p else 0) =
        2 * (xp e - xm e) := by
      rw [hA, hB, ← Finset.sum_sub_distrib]
      have hterm : ∀ e' : Env,
          compPairWeight d (e, e') - compPairWeight d (e', e) =
            2 * xp e * xm e' / Splus - 2 * xp e' * xm e / Splus := by
        intro e'
        rw [hw_eq, hw_eq]
        by_cases h : e = e'
        · subst h; simp
        · have h' : e' ≠ e := Ne.symm h
          simp [h, h']
      simp_rw [hterm, Finset.sum_sub_distrib]
      have h1 : ∑ e' : Env, 2 * xp e * xm e' / Splus = 2 * xp e := by
        calc ∑ e' : Env, 2 * xp e * xm e' / Splus
            = (2 * xp e / Splus) * ∑ e' : Env, xm e' := by
              rw [Finset.mul_sum]; congr 1; ext e'; ring
          _ = 2 * xp e := by rw [hxm_sum]; field_simp [hS0]
      have h2 : ∑ e' : Env, 2 * xp e' * xm e / Splus = 2 * xm e := by
        calc ∑ e' : Env, 2 * xp e' * xm e / Splus
            = (2 * xm e / Splus) * ∑ e' : Env, xp e' := by
              rw [Finset.mul_sum]; congr 1; ext e'; ring
          _ = 2 * xm e := by change (2 * xm e / Splus) * Splus = 2 * xm e; field_simp [hS0]
      rw [h1, h2]; ring
    have hx_eq : xp e - xm e = -(1 / 8 : ℝ) * d e := hdiff e
    linarith

-- Subtree cumulative weights W(v) for v : Fin r → Fin 2 (r ≤ 8)
def subWeight (wLeaf : (Fin 8 → Fin 2) → ℝ) (r : ℕ) (hr : r ≤ 8) (v : Fin r → Fin 2) : ℝ :=
  ∑ u : Fin 8 → Fin 2, if ∀ i : Fin r, u ⟨i.1, by omega⟩ = v i then wLeaf u else 0

lemma subWeight_nonneg {wLeaf : (Fin 8 → Fin 2) → ℝ} (hw : ∀ u, 0 ≤ wLeaf u)
    (r : ℕ) (hr : r ≤ 8) (v : Fin r → Fin 2) :
    0 ≤ subWeight wLeaf r hr v := by
  apply Finset.sum_nonneg
  intro u _
  split_ifs
  · exact hw u
  · exact le_rfl

lemma subWeight_zero (wLeaf : (Fin 8 → Fin 2) → ℝ) :
    subWeight wLeaf 0 (by omega) Fin.elim0 = ∑ u : Fin 8 → Fin 2, wLeaf u := by
  unfold subWeight
  apply Finset.sum_congr rfl
  intro u _
  rw [if_pos (fun i => Fin.elim0 i)]

private lemma fin_snoc_lt {r : ℕ} (v : Fin r → Fin 2) (a : Fin 2) (j : ℕ) (hj : j < r) :
    Fin.snoc (α := fun _ => Fin 2) v a ⟨j, Nat.lt_succ_of_lt hj⟩ = v ⟨j, hj⟩ :=
  Fin.snoc_castSucc (α := fun _ => Fin 2) a v ⟨j, hj⟩

private lemma fin_snoc_eq {r : ℕ} (v : Fin r → Fin 2) (a : Fin 2) :
    Fin.snoc (α := fun _ => Fin 2) v a ⟨r, Nat.lt_succ_self r⟩ = a :=
  Fin.snoc_last (α := fun _ => Fin 2) a v

lemma subWeight_split (wLeaf : (Fin 8 → Fin 2) → ℝ)
    (r : ℕ) (hr : r < 8) (v : Fin r → Fin 2) :
    subWeight wLeaf r (by omega) v =
      ∑ a : Fin 2, subWeight wLeaf (r + 1) (by omega) (Fin.snoc v a) := by
  unfold subWeight
  rw [Finset.sum_comm]
  congr 1; ext u
  by_cases hv : ∀ i : Fin r, u ⟨i.1, by omega⟩ = v i
  · rw [if_pos hv]
    rw [Finset.sum_eq_single (u ⟨r, hr⟩)]
    · rw [if_pos]
      intro ⟨j, hj⟩
      by_cases hlt : j < r
      · rw [fin_snoc_lt v (u ⟨r, hr⟩) j hlt]
        exact hv ⟨j, hlt⟩
      · have hjeq : j = r := by omega
        subst hjeq
        rw [fin_snoc_eq v (u ⟨j, hr⟩)]
    · intro a _ ha
      rw [if_neg]
      intro hall
      have hlast := hall ⟨r, Nat.lt_succ_self r⟩
      rw [fin_snoc_eq v a] at hlast
      exact ha hlast.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hv]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    intro hall
    apply hv
    intro ⟨j, hj⟩
    have h1 := hall ⟨j, Nat.lt_succ_of_lt hj⟩
    rw [fin_snoc_lt v a j hj] at h1
    exact h1

-- Memoryless behavioral strategy on the depth-8 check tree realizing any leaf distribution
def tauProb (wLeaf : (Fin 8 → Fin 2) → ℝ) (r : Fin 8) (v : Fin r.val → Fin 2) (a : Fin 2) : ℝ :=
  let W := subWeight wLeaf r.val (by omega) v
  if 0 < W then subWeight wLeaf (r.val + 1) (by omega) (Fin.snoc v a) / W
  else if a = 0 then 1 else 0

lemma tauProb_nonneg {wLeaf : (Fin 8 → Fin 2) → ℝ} (hw : ∀ u, 0 ≤ wLeaf u)
    (r : Fin 8) (v : Fin r.val → Fin 2) (a : Fin 2) :
    0 ≤ tauProb wLeaf r v a := by
  unfold tauProb
  by_cases hW : 0 < subWeight wLeaf r.val (by omega) v
  · rw [if_pos hW]
    exact div_nonneg (subWeight_nonneg hw _ _ _) (le_of_lt hW)
  · rw [if_neg hW]
    split_ifs <;> norm_num

lemma tauProb_sum_one (wLeaf : (Fin 8 → Fin 2) → ℝ) (r : Fin 8) (v : Fin r.val → Fin 2) :
    ∑ a : Fin 2, tauProb wLeaf r v a = 1 := by
  unfold tauProb
  by_cases hW : 0 < subWeight wLeaf r.val (by omega) v
  · simp only [if_pos hW]
    rw [← Finset.sum_div, ← subWeight_split wLeaf r.val r.isLt v, div_self (ne_of_gt hW)]
  · simp only [if_neg hW]
    simp

def tauComp (M : MinskyMachine) (wLeaf : (Fin 8 → Fin 2) → ℝ) (hw : ∀ u, 0 ≤ wLeaf u) :
    Strategy (MState M.Q) Act where
  prob h a := match h.last with
    | .chk ⟨r, v⟩ => tauProb wLeaf r v a
    | _ => if a = 0 then 1 else 0
  prob_nonneg h a := by
    cases h.last with
    | chk node => rcases node with ⟨r, v⟩; exact tauProb_nonneg hw r v a
    | _ => dsimp only; split_ifs <;> norm_num
  prob_sum_one h := by
    cases h.last with
    | chk node => rcases node with ⟨r, v⟩; exact tauProb_sum_one wLeaf r v
    | _ => simp

lemma tauComp_shift (M : MinskyMachine) (wLeaf : (Fin 8 → Fin 2) → ℝ) (hw : ∀ u, 0 ≤ wLeaf u)
    (s : MState M.Q) (a : Act) :
    (tauComp M wLeaf hw).shift s a = tauComp M wLeaf hw := by
  unfold Strategy.shift tauComp
  simp only [Hist.last_prepend]

lemma tauComp_eval_node (M : MinskyMachine) (wLeaf : (Fin 8 → Fin 2) → ℝ) (hw : ∀ u, 0 ≤ wLeaf u)
    (e : Env) :
    ∀ (k : ℕ) (r : Fin 8) (_hrk : r.val + k = 7) (v : Fin r.val → Fin 2),
      subWeight wLeaf r.val (by omega) v *
        envProb (memdpOfMinsky M) e (.chk ⟨r, v⟩) (tauComp M wLeaf hw) (ReachEvent .top) =
      ∑ u : Fin 8 → Fin 2,
        if ∀ i : Fin r.val, u ⟨i.1, by omega⟩ = v i then
          wLeaf u * (betTopProb (leafEquiv u).1 (leafEquiv u).2 e : ℝ)
        else 0
  | 0, r, hrk, v => by
      have hnot : ¬ r.val < 7 := by omega
      have hr7 : r.val = 7 := by omega
      rw [checkTree_step_leaf M e r hnot v (tauComp M wLeaf hw)]
      by_cases hW : 0 < subWeight wLeaf r.val (by omega) v
      · rw [Finset.mul_sum]
        have hstep : ∀ a : Act,
            subWeight wLeaf r.val (by omega) v *
              ((tauComp M wLeaf hw).prob (.nil (.chk ⟨r, v⟩)) a *
                (betTopProb
                  (leafEquiv (treeLeaf (v ∘ Fin.cast (by omega)) a)).1
                  (leafEquiv (treeLeaf (v ∘ Fin.cast (by omega)) a)).2 e : ℝ)) =
            subWeight wLeaf (r.val + 1) (by omega) (Fin.snoc v a) *
              (betTopProb
                (leafEquiv (treeLeaf (v ∘ Fin.cast (by omega)) a)).1
                (leafEquiv (treeLeaf (v ∘ Fin.cast (by omega)) a)).2 e : ℝ) := by
          intro a
          simp only [tauComp, Hist.last, tauProb, if_pos hW]
          have hne : subWeight wLeaf r.val (by omega) v ≠ 0 := ne_of_gt hW
          field_simp [hne]
        simp_rw [hstep]
        have hleaf : ∀ a : Act,
            subWeight wLeaf (r.val + 1) (by omega) (Fin.snoc v a) *
              (betTopProb
                (leafEquiv (treeLeaf (v ∘ Fin.cast (by omega)) a)).1
                (leafEquiv (treeLeaf (v ∘ Fin.cast (by omega)) a)).2 e : ℝ) =
            ∑ u : Fin 8 → Fin 2,
              if ∀ i : Fin (r.val + 1), u ⟨i.1, by omega⟩ =
                  Fin.snoc (α := fun _ => Fin 2) v a i then
                wLeaf u * (betTopProb (leafEquiv u).1 (leafEquiv u).2 e : ℝ)
              else 0 := by
          intro a
          unfold subWeight
          rw [Finset.sum_mul]
          congr 1; ext u
          by_cases hu : ∀ i : Fin (r.val + 1),
              u ⟨i.1, by omega⟩ = Fin.snoc (α := fun _ => Fin 2) v a i
          · rw [if_pos hu, if_pos hu]
            have heq : u = treeLeaf (v ∘ Fin.cast (by omega)) a := by
              funext ⟨j, hj⟩
              have h1 := hu ⟨j, by omega⟩
              by_cases hlt : j < 7
              · have hlt' : j < r.val := by omega
                have hsnoc1 : Fin.snoc (α := fun _ => Fin 2) v a ⟨j, by omega⟩ =
                    v ⟨j, hlt'⟩ := fin_snoc_lt v a j hlt'
                have hsnoc2 : treeLeaf (v ∘ Fin.cast (by omega)) a ⟨j, hj⟩ =
                    v ⟨j, hlt'⟩ := by
                  unfold treeLeaf
                  exact fin_snoc_lt (v ∘ Fin.cast (by omega)) a j hlt
                rw [h1, hsnoc1, hsnoc2]
              · have hj7 : j = 7 := by omega
                subst hj7
                have hsnoc1 : Fin.snoc (α := fun _ => Fin 2) v a ⟨7, by omega⟩ = a := by
                  have hlast := fin_snoc_eq v a
                  convert hlast using 2
                  ext; simp [hr7]
                have hsnoc2 : treeLeaf (v ∘ Fin.cast (by omega)) a ⟨7, hj⟩ = a := by
                  unfold treeLeaf
                  exact fin_snoc_eq (v ∘ Fin.cast (by omega)) a
                rw [h1, hsnoc1, hsnoc2]
            rw [heq]
          · rw [if_neg hu, if_neg hu, zero_mul]
        simp_rw [hleaf]
        have hcomb := subWeight_split
          (fun u => wLeaf u * (betTopProb (leafEquiv u).1 (leafEquiv u).2 e : ℝ))
          r.val r.isLt v
        simpa [subWeight] using hcomb.symm
      · have hW0 : subWeight wLeaf r.val (by omega) v = 0 :=
          le_antisymm (not_lt.1 hW) (subWeight_nonneg hw _ _ _)
        rw [hW0, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro u _
        split_ifs with hu
        · have hu0 : wLeaf u = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => by
              split_ifs
              · exact hw u'
              · exact le_rfl)).1 hW0 u (Finset.mem_univ u)
            simpa [hu] using this
          rw [hu0, zero_mul]
        · rfl
  | k + 1, r, hrk, v => by
      have hlt : r.val < 7 := by omega
      rw [checkTree_step_internal M e r hlt v (tauComp M wLeaf hw)]
      simp_rw [tauComp_shift M wLeaf hw]
      by_cases hW : 0 < subWeight wLeaf r.val (by omega) v
      · rw [Finset.mul_sum]
        have hstep : ∀ a : Act,
            subWeight wLeaf r.val (by omega) v *
              ((tauComp M wLeaf hw).prob (.nil (.chk ⟨r, v⟩)) a *
                envProb (memdpOfMinsky M) e (.chk (treeChild r hlt v a))
                  (tauComp M wLeaf hw) (ReachEvent .top)) =
            subWeight wLeaf (r.val + 1) (by omega) (Fin.snoc v a) *
              envProb (memdpOfMinsky M) e (.chk (treeChild r hlt v a))
                (tauComp M wLeaf hw) (ReachEvent .top) := by
          intro a
          simp only [tauComp, Hist.last, tauProb, if_pos hW]
          have hne : subWeight wLeaf r.val (by omega) v ≠ 0 := ne_of_gt hW
          field_simp [hne]
        simp_rw [hstep]
        have hih : ∀ a : Act,
            subWeight wLeaf (r.val + 1) (by omega) (Fin.snoc v a) *
              envProb (memdpOfMinsky M) e (.chk (treeChild r hlt v a))
                (tauComp M wLeaf hw) (ReachEvent .top) =
            ∑ u : Fin 8 → Fin 2,
              if ∀ i : Fin (r.val + 1), u ⟨i.1, by omega⟩ =
                  Fin.snoc (α := fun _ => Fin 2) v a i then
                wLeaf u * (betTopProb (leafEquiv u).1 (leafEquiv u).2 e : ℝ)
              else 0 := fun a =>
          tauComp_eval_node M wLeaf hw e k ⟨r.val + 1, by omega⟩ (by dsimp; omega) (Fin.snoc v a)
        simp_rw [hih]
        have hcomb := subWeight_split
          (fun u => wLeaf u * (betTopProb (leafEquiv u).1 (leafEquiv u).2 e : ℝ))
          r.val r.isLt v
        simpa [subWeight] using hcomb.symm
      · have hW0 : subWeight wLeaf r.val (by omega) v = 0 :=
          le_antisymm (not_lt.1 hW) (subWeight_nonneg hw _ _ _)
        rw [hW0, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro u _
        split_ifs with hu
        · have hu0 : wLeaf u = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => by
              split_ifs
              · exact hw u'
              · exact le_rfl)).1 hW0 u (Finset.mem_univ u)
            simpa [hu] using this
          rw [hu0, zero_mul]
        · rfl

-- Full Lemma 3.2: Memoryless (hence state-history-only) primal compensation strategy
theorem lemma_3_2_primal_compensation (M : MinskyMachine) (d : Env → ℝ)
    (hd_bound : ∀ e : Env, -(1 / 2 : ℝ) ≤ d e ∧ d e ≤ 1 / 2)
    (hd_sum : ∑ e : Env, d e = 0) :
    let wLeaf : (Fin 8 → Fin 2) → ℝ := fun u => compPairWeight d (leafEquiv u)
    let hw : ∀ u, 0 ≤ wLeaf u := fun u => (compPairWeight_spec d hd_bound hd_sum).1 (leafEquiv u)
    ∀ e : Env,
      envProb (memdpOfMinsky M) e (.chk chkRoot) (tauComp M wLeaf hw) (ReachEvent .top) =
        1 / 2 - (1 / 8 : ℝ) * d e := by
  intro wLeaf hw e
  obtain ⟨_, hw_sum, hw_bet⟩ := compPairWeight_spec d hd_bound hd_sum
  have hW0 : subWeight wLeaf 0 (by omega) Fin.elim0 = 1 := by
    rw [subWeight_zero]
    exact (Equiv.sum_comp leafEquiv (compPairWeight d)).trans hw_sum
  have heval := tauComp_eval_node M wLeaf hw e 7 ⟨0, by decide⟩ rfl Fin.elim0
  rw [hW0, one_mul] at heval
  change envProb (memdpOfMinsky M) e (.chk ⟨⟨0, by decide⟩, Fin.elim0⟩)
    (tauComp M wLeaf hw) (ReachEvent .top) = _
  rw [heval]
  have hroot : (∑ u : Fin 8 → Fin 2,
      if ∀ i : Fin 0, u ⟨i.1, by omega⟩ = Fin.elim0 i then
        wLeaf u * (betTopProb (leafEquiv u).1 (leafEquiv u).2 e : ℝ)
      else 0) =
      ∑ u : Fin 8 → Fin 2, wLeaf u * (betTopProb (leafEquiv u).1 (leafEquiv u).2 e : ℝ) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [if_pos (fun i => Fin.elim0 i)]
  rw [hroot]
  exact (Equiv.sum_comp leafEquiv
    (fun p : Env × Env => compPairWeight d p * (betTopProb p.1 p.2 e : ℝ))).trans (hw_bet e)

end

end FrontierRL.MEMDPThreshold506

namespace FrontierRL.MEMDPThreshold506

open MeasureTheory Finset Filter
open scoped ENNReal Topology

noncomputable section

-- Section 4: Rank-1 Factorization, Exact Drift-Stay Identity, and Loop-Unrolling

-- Modular classification of transitions from active states
inductive MachTrans (Q : Type)
  | scale (ρ : Fin 4 → ℚ) (s_next : MState Q)
  | check (ℓ : Fin 4) (s_next : MState Q)
  | haltBot

def classifyTrans (M : MinskyMachine) (s : MState M.Q) (a : Act) : MachTrans M.Q :=
  match s with
  | .ctrl q =>
      if q = M.qHalt then .haltBot
      else match M.inst q with
        | .inc c q' => .scale (rhoInc c) (.ctrl q')
        | .dec c qz _ =>
            if a = 0 then .check (counterIdx c) (.ctrl qz)
            else .scale (rhoDec c) (.loop1 q)
  | .loop1 q =>
      if q = M.qHalt then .haltBot
      else match M.inst q with
        | .inc _ _ => .haltBot
        | .dec c _ _ =>
            if a = 0 then .scale (rhoStep1 c) (.loop1 q)
            else .check (counterIdx c) (.loop2 q)
  | .loop2 q =>
      if q = M.qHalt then .haltBot
      else match M.inst q with
        | .inc _ _ => .haltBot
        | .dec c _ qp =>
            if a = 0 then .scale (rhoStep2 c) (.loop2 q)
            else .check 3 (.ctrl qp)
  | _ => .haltBot

lemma memdpP_of_classifyTrans_scale (M : MinskyMachine) {s : MState M.Q}
    (hs : s.isActive = true) (a : Act) {ρ : Fin 4 → ℚ} {s_next : MState M.Q}
    (h : classifyTrans M s a = .scale ρ s_next) :
    (∀ e s', memdpP M e s a s' = scaleKernel ρ s_next e s') ∧
    s_next.isActive = true ∧
    (∀ i, 0 < ρ i ∧ ρ i ≤ 1) := by
  have hInc : ∀ c i, 0 < rhoInc c i ∧ rhoInc c i ≤ 1 := fun c i => by
    unfold rhoInc; split_ifs <;> norm_num
  have hDec : ∀ c i, 0 < rhoDec c i ∧ rhoDec c i ≤ 1 := fun c i => by
    unfold rhoDec; split_ifs <;> norm_num
  have hS1 : ∀ c i, 0 < rhoStep1 c i ∧ rhoStep1 c i ≤ 1 := fun c i => by
    unfold rhoStep1; split_ifs <;> norm_num
  have hS2 : ∀ c i, 0 < rhoStep2 c i ∧ rhoStep2 c i ≤ 1 := fun c i => by
    unfold rhoStep2; split_ifs <;> norm_num
  cases s with
  | start => simp [MState.isActive] at hs
  | chk _ => simp [MState.isActive] at hs
  | top => simp [MState.isActive] at hs
  | bot => simp [MState.isActive] at hs
  | ctrl q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · simp [hq] at h
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' =>
            rw [hinst] at h; cases h
            refine ⟨fun e s' => by simp [memdpP, hq, hinst], rfl, hInc c⟩
        | dec c qz qp =>
            rw [hinst] at h; dsimp only at h
            by_cases ha : a = 0
            · simp [ha] at h
            · simp only [ha, ↓reduceIte, MachTrans.scale.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              refine ⟨fun e s' => by simp [memdpP, hq, hinst, ha], rfl, hDec c⟩
  | loop1 q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · simp [hq] at h
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' => rw [hinst] at h; cases h
        | dec c qz qp =>
            rw [hinst] at h; dsimp only at h
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte, MachTrans.scale.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              refine ⟨fun e s' => by simp [memdpP, hq, hinst, ha], rfl, hS1 c⟩
            · simp [ha] at h
  | loop2 q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · simp [hq] at h
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' => rw [hinst] at h; cases h
        | dec c qz qp =>
            rw [hinst] at h; dsimp only at h
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte, MachTrans.scale.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              refine ⟨fun e s' => by simp [memdpP, hq, hinst, ha], rfl, hS2 c⟩
            · simp [ha] at h

lemma memdpP_of_classifyTrans_check (M : MinskyMachine) {s : MState M.Q}
    (hs : s.isActive = true) (a : Act) {ℓ : Fin 4} {s_next : MState M.Q}
    (h : classifyTrans M s a = .check ℓ s_next) :
    (∀ e s', memdpP M e s a s' = checkKernel ℓ s_next e s') ∧
    s_next.isActive = true ∧
    ℓ ≠ 0 := by
  cases s with
  | start => simp [MState.isActive] at hs
  | chk _ => simp [MState.isActive] at hs
  | top => simp [MState.isActive] at hs
  | bot => simp [MState.isActive] at hs
  | ctrl q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · simp [hq] at h
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' => rw [hinst] at h; cases h
        | dec c qz qp =>
            rw [hinst] at h; dsimp only at h
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte, MachTrans.check.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨fun e s' => by simp [memdpP, hq, hinst, ha], rfl, counterIdx_ne_zero c⟩
            · simp [ha] at h
  | loop1 q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · simp [hq] at h
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' => rw [hinst] at h; cases h
        | dec c qz qp =>
            rw [hinst] at h; dsimp only at h
            by_cases ha : a = 0
            · simp [ha] at h
            · simp only [ha, ↓reduceIte, MachTrans.check.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨fun e s' => by simp [memdpP, hq, hinst, ha], rfl, counterIdx_ne_zero c⟩
  | loop2 q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · simp [hq] at h
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' => rw [hinst] at h; cases h
        | dec c qz qp =>
            rw [hinst] at h; dsimp only at h
            by_cases ha : a = 0
            · simp [ha] at h
            · simp only [ha, ↓reduceIte, MachTrans.check.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨fun e s' => by simp [memdpP, hq, hinst, ha], rfl, by decide⟩

lemma memdpP_of_classifyTrans_haltBot (M : MinskyMachine) {s : MState M.Q}
    (hs : s.isActive = true) (a : Act)
    (h : classifyTrans M s a = .haltBot) :
    ∀ e s', memdpP M e s a s' = diracKernel .bot e s' := by
  cases s with
  | start => simp [MState.isActive] at hs
  | chk _ => simp [MState.isActive] at hs
  | top => simp [MState.isActive] at hs
  | bot => simp [MState.isActive] at hs
  | ctrl q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · intro e s'; simp [memdpP, hq]
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' => rw [hinst] at h; cases h
        | dec c qz qp => rw [hinst] at h; dsimp only at h; split_ifs at h
  | loop1 q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · intro e s'; simp [memdpP, hq]
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' => intro e s'; simp [memdpP, hq, hinst]
        | dec c qz qp => rw [hinst] at h; dsimp only at h; split_ifs at h
  | loop2 q =>
      simp only [classifyTrans] at h
      by_cases hq : q = M.qHalt
      · intro e s'; simp [memdpP, hq]
      · rw [if_neg hq] at h
        cases hinst : M.inst q with
        | inc c q' => intro e s'; simp [memdpP, hq, hinst]
        | dec c qz qp => rw [hinst] at h; dsimp only at h; split_ifs at h

-- Active histories starting at q₀
def IsActiveHist (M : MinskyMachine) {k : ℕ} (h : Hist (MState M.Q) Act k) : Prop :=
  h.first = .ctrl M.q₀ ∧ h.allStates (fun s => s.isActive = true)

instance instDecidableIsActiveHist (M : MinskyMachine) {k : ℕ} (h : Hist (MState M.Q) Act k) :
    Decidable (IsActiveHist M h) :=
  inferInstanceAs (Decidable (h.first = .ctrl M.q₀ ∧ h.allStates (fun s : MState M.Q => s.isActive = true)))

lemma isActiveHist_last {M : MinskyMachine} {k : ℕ} {h : Hist (MState M.Q) Act k}
    (ha : IsActiveHist M h) : h.last.isActive = true := by
  cases h with
  | nil s => exact ha.2
  | snoc _ _ s => exact ha.2.2

lemma isActiveHist_snoc_iff {M : MinskyMachine} {k : ℕ} (h : Hist (MState M.Q) Act k)
    (a : Act) (s' : MState M.Q) :
    IsActiveHist M (.snoc h a s') ↔ IsActiveHist M h ∧ s'.isActive = true := by
  simp only [IsActiveHist, Hist.first, Hist.allStates]
  tauto

lemma isActiveHist_nil (M : MinskyMachine) : IsActiveHist M (.nil (.ctrl M.q₀)) :=
  ⟨rfl, rfl⟩

-- Section 4.1: Recursive rank-1 belief parameters κ(h) and v(h)
def kappa (M : MinskyMachine) : {k : ℕ} → Hist (MState M.Q) Act k → ℚ
  | 0, .nil _ => 1
  | _ + 1, .snoc h a s' =>
      match classifyTrans M h.last a with
      | .scale _ s_next => if s' = s_next then kappa M h else 0
      | .check _ s_next => if s' = s_next then (1 / 2 : ℚ) * kappa M h else 0
      | .haltBot => 0

def vVec (M : MinskyMachine) : {k : ℕ} → Hist (MState M.Q) Act k → Fin 4 → ℚ
  | 0, .nil _ => fun _ => 1
  | _ + 1, .snoc h a s' =>
      match classifyTrans M h.last a with
      | .scale ρ s_next => if s' = s_next then fun i => ρ i * vVec M h i else vVec M h
      | _ => vVec M h

lemma kappa_nonneg (M : MinskyMachine) :
    ∀ {k : ℕ} (h : Hist (MState M.Q) Act k), 0 ≤ kappa M h
  | 0, .nil _ => zero_le_one
  | _ + 1, .snoc h a s' => by
      simp only [kappa]
      cases classifyTrans M h.last a with
      | scale ρ sn =>
          dsimp only; split_ifs
          · exact kappa_nonneg M h
          · exact le_rfl
      | check ℓ sn =>
          dsimp only; split_ifs
          · exact mul_nonneg (by norm_num) (kappa_nonneg M h)
          · exact le_rfl
      | haltBot => exact le_rfl

lemma vVec_pos (M : MinskyMachine) :
    ∀ {k : ℕ} (h : Hist (MState M.Q) Act k), IsActiveHist M h → ∀ i : Fin 4, 0 < vVec M h i
  | 0, .nil _, _, _ => zero_lt_one
  | _ + 1, .snoc h a s', ha, i => by
      obtain ⟨hah, _⟩ := (isActiveHist_snoc_iff h a s').1 ha
      simp only [vVec]
      cases hcl : classifyTrans M h.last a with
      | scale ρ sn =>
          dsimp only; split_ifs
          · obtain ⟨_, _, hρ⟩ := memdpP_of_classifyTrans_scale M (isActiveHist_last hah) a hcl
            exact mul_pos (hρ i).1 (vVec_pos M h hah i)
          · exact vVec_pos M h hah i
      | check _ _ => exact vVec_pos M h hah i
      | haltBot => exact vVec_pos M h hah i

-- Lemma 4.1 (Rank-1 Factorization): Q_{(i,j)}(h) = κ(h) v_i(h) v_j(h)
theorem lemma_4_1_rank1_factorization (M : MinskyMachine) :
    ∀ {k : ℕ} (h : Hist (MState M.Q) Act k), IsActiveHist M h →
      ∀ e : Env, envFactor (memdpP M e) h =
        (kappa M h : ℝ) * (vVec M h e.1 : ℝ) * (vVec M h e.2 : ℝ)
  | 0, .nil _, _, _ => by simp [envFactor, kappa, vVec]
  | _ + 1, .snoc h a s', ha, e => by
      obtain ⟨hah, hs'⟩ := (isActiveHist_snoc_iff h a s').1 ha
      have ih := lemma_4_1_rank1_factorization M h hah e
      have hnt : s' ≠ .top := MState.ne_top_of_isActive hs'
      have hnb : s' ≠ .bot := MState.ne_bot_of_isActive hs'
      simp only [envFactor, kappa, vVec]
      rw [ih]
      cases hcl : classifyTrans M h.last a with
      | scale ρ sn =>
          obtain ⟨hP, _, _⟩ := memdpP_of_classifyTrans_scale M (isActiveHist_last hah) a hcl
          rw [hP e s']
          dsimp only [scaleKernel]
          by_cases heq : s' = sn
          · simp only [heq, ↓reduceIte, Rat.cast_mul]
            ring
          · simp only [heq, hnt, hnb, ↓reduceIte, Rat.cast_zero, mul_zero, zero_mul]
      | check ℓ sn =>
          obtain ⟨hP, _, _⟩ := memdpP_of_classifyTrans_check M (isActiveHist_last hah) a hcl
          rw [hP e s']
          dsimp only [checkKernel]
          by_cases heq : s' = sn
          · simp only [heq, ↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
            ring
          · simp only [heq, hnt, hnb, ↓reduceIte, Rat.cast_zero, mul_zero, zero_mul]
      | haltBot =>
          have hP := memdpP_of_classifyTrans_haltBot M (isActiveHist_last hah) a hcl e s'
          rw [hP]
          simp only [diracKernel, hnb, ↓reduceIte, Rat.cast_zero, mul_zero, zero_mul]

-- One-step drift r_e(s, a) and history-action drift drift_σ(h, a)
def oneStepDrift (M : MinskyMachine) (e : Env) (s : MState M.Q) (a : Act) : ℝ :=
  (1 / 2 : ℝ) * ((memdpP M e s a .top : ℝ) - (memdpP M e s a .bot : ℝ))

def histDrift (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (h : Hist (MState M.Q) Act k) (a : Act) : ℝ :=
  (1 / 16 : ℝ) * ∑ e : Env,
    stratFactor σ h * envFactor (memdpP M e) h * oneStepDrift M e h.last a

-- Lemma 4.2 (Exact Drift Formulas and Nonpositivity)
lemma lemma_4_2_drift_scale (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} {h : Hist (MState M.Q) Act k} (ha : IsActiveHist M h) (a : Act)
    {ρ : Fin 4 → ℚ} {s_next : MState M.Q}
    (hcl : classifyTrans M h.last a = .scale ρ s_next) :
    histDrift M σ h a = 0 := by
  obtain ⟨hP, hsn, _⟩ := memdpP_of_classifyTrans_scale M (isActiveHist_last ha) a hcl
  have hnt : (MState.top : MState M.Q) ≠ s_next := (MState.ne_top_of_isActive hsn).symm
  have hnb : (MState.bot : MState M.Q) ≠ s_next := (MState.ne_bot_of_isActive hsn).symm
  have htb : (MState.bot : MState M.Q) ≠ .top := fun h => MState.noConfusion h
  unfold histDrift oneStepDrift
  have h0 : ∀ e : Env, ((memdpP M e h.last a .top : ℝ) - (memdpP M e h.last a .bot : ℝ)) = 0 := by
    intro e
    rw [hP e .top, hP e .bot]
    simp [scaleKernel, hnt, hnb, htb]
  simp [h0]

lemma lemma_4_2_drift_check (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} {h : Hist (MState M.Q) Act k} (ha : IsActiveHist M h) (a : Act)
    {ℓ : Fin 4} {s_next : MState M.Q}
    (hcl : classifyTrans M h.last a = .check ℓ s_next) :
    histDrift M σ h a =
      -(1 / 64 : ℝ) * stratFactor σ h * (kappa M h : ℝ) *
        ((vVec M h ℓ : ℝ) - (vVec M h 0 : ℝ)) ^ 2 := by
  obtain ⟨hP, hsn, hℓ0⟩ := memdpP_of_classifyTrans_check M (isActiveHist_last ha) a hcl
  have hnt : (MState.top : MState M.Q) ≠ s_next := (MState.ne_top_of_isActive hsn).symm
  have hnb : (MState.bot : MState M.Q) ≠ s_next := (MState.ne_bot_of_isActive hsn).symm
  have htb : (MState.bot : MState M.Q) ≠ .top := fun h => MState.noConfusion h
  have hr : ∀ e : Env, oneStepDrift M e h.last a =
      if e = (0, 0) ∨ e = (ℓ, ℓ) then -(1 / 4 : ℝ)
      else if e = (0, ℓ) ∨ e = (ℓ, 0) then (1 / 4 : ℝ)
      else 0 := by
    intro e
    unfold oneStepDrift
    rw [hP e .top, hP e .bot]
    simp only [checkKernel, hnt, hnb, htb, ↓reduceIte]
    split_ifs <;> norm_num
  unfold histDrift
  simp_rw [lemma_4_1_rank1_factorization M h ha, hr]
  let S4 : Finset Env := {(0, 0), (ℓ, ℓ), (0, ℓ), (ℓ, 0)}
  have h00_ll : ((0, 0) : Env) ≠ (ℓ, ℓ) := fun h => hℓ0 (Prod.mk.inj h).1.symm
  have h00_0l : ((0, 0) : Env) ≠ (0, ℓ) := fun h => hℓ0 (Prod.mk.inj h).2.symm
  have h00_l0 : ((0, 0) : Env) ≠ (ℓ, 0) := fun h => hℓ0 (Prod.mk.inj h).1.symm
  have hll_0l : ((ℓ, ℓ) : Env) ≠ (0, ℓ) := fun h => hℓ0 (Prod.mk.inj h).1
  have hll_l0 : ((ℓ, ℓ) : Env) ≠ (ℓ, 0) := fun h => hℓ0 (Prod.mk.inj h).2
  have h0l_l0 : ((0, ℓ) : Env) ≠ (ℓ, 0) := fun h => hℓ0 (Prod.mk.inj h).1.symm
  rw [← Finset.sum_subset (s₁ := S4) (Finset.subset_univ _)]
  · simp only [S4]
    rw [Finset.sum_insert (by simp [h00_ll, h00_0l, h00_l0]),
      Finset.sum_insert (by simp [hll_0l, hll_l0]),
      Finset.sum_insert (by simp [h0l_l0]), Finset.sum_singleton]
    simp only [h00_0l.symm, hll_0l.symm, h00_l0.symm, hll_l0.symm, or_self, ↓reduceIte,
      true_or, or_true]
    ring
  · intro e _ he
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    simp [he.1, he.2.1, he.2.2.1, he.2.2.2]

lemma lemma_4_2_drift_haltBot (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} {h : Hist (MState M.Q) Act k} (ha : IsActiveHist M h) (a : Act)
    (hcl : classifyTrans M h.last a = .haltBot) :
    histDrift M σ h a =
      -(1 / 32 : ℝ) * stratFactor σ h * (kappa M h : ℝ) *
        (∑ i : Fin 4, (vVec M h i : ℝ)) ^ 2 := by
  have hP := memdpP_of_classifyTrans_haltBot M (isActiveHist_last ha) a hcl
  have htb : (MState.top : MState M.Q) ≠ .bot := fun h => MState.noConfusion h
  have hr : ∀ e : Env, oneStepDrift M e h.last a = -(1 / 2 : ℝ) := by
    intro e
    unfold oneStepDrift
    rw [hP e .top, hP e .bot]
    simp only [diracKernel, htb, ↓reduceIte]
    norm_num
  unfold histDrift
  simp_rw [lemma_4_1_rank1_factorization M h ha, hr]
  rw [Fintype.sum_prod_type]
  have hfactor : (∑ i : Fin 4, ∑ j : Fin 4,
      stratFactor σ h * ((kappa M h : ℝ) * (vVec M h i : ℝ) * (vVec M h j : ℝ)) * -(1 / 2 : ℝ)) =
      -(1 / 2 : ℝ) * stratFactor σ h * (kappa M h : ℝ) *
        (∑ i : Fin 4, (vVec M h i : ℝ)) * (∑ j : Fin 4, (vVec M h j : ℝ)) := by
    calc ∑ i : Fin 4, ∑ j : Fin 4,
          stratFactor σ h * ((kappa M h : ℝ) * (vVec M h i : ℝ) * (vVec M h j : ℝ)) * -(1 / 2 : ℝ)
        = ∑ i : Fin 4, (-(1 / 2 : ℝ) * stratFactor σ h * (kappa M h : ℝ) * (vVec M h i : ℝ)) *
            (∑ j : Fin 4, (vVec M h j : ℝ)) := by
          congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = (∑ i : Fin 4, (-(1 / 2 : ℝ) * stratFactor σ h * (kappa M h : ℝ) * (vVec M h i : ℝ))) *
            (∑ j : Fin 4, (vVec M h j : ℝ)) := by rw [← Finset.sum_mul]
      _ = (-(1 / 2 : ℝ) * stratFactor σ h * (kappa M h : ℝ) *
            ∑ i : Fin 4, (vVec M h i : ℝ)) * (∑ j : Fin 4, (vVec M h j : ℝ)) := by
          rw [← Finset.mul_sum]
  rw [hfactor]
  ring

theorem lemma_4_2_drift_nonpos (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} {h : Hist (MState M.Q) Act k} (ha : IsActiveHist M h) (a : Act) :
    histDrift M σ h a ≤ 0 := by
  have hR : 0 ≤ stratFactor σ h := stratFactor_nonneg σ h
  have hK : (0 : ℝ) ≤ (kappa M h : ℝ) := by exact_mod_cast kappa_nonneg M h
  cases hcl : classifyTrans M h.last a with
  | scale ρ sn =>
      rw [lemma_4_2_drift_scale M σ ha a hcl]
  | check ℓ sn =>
      rw [lemma_4_2_drift_check M σ ha a hcl]
      have hsq : 0 ≤ ((vVec M h ℓ : ℝ) - (vVec M h 0 : ℝ)) ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg (mul_nonneg hR hK) hsq]
  | haltBot =>
      rw [lemma_4_2_drift_haltBot M σ ha a hcl]
      have hsq : 0 ≤ (∑ i : Fin 4, (vVec M h i : ℝ)) ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg (mul_nonneg hR hK) hsq]

-- Section 4.2: Exact Infinite-Horizon Drift-Stay Identity (Lemma 4.3)
def StayEvent (M : MinskyMachine) : Set (Runs (MState M.Q) Act) :=
  {ω | ∀ k : ℕ, (ω k).1.isActive = true}

lemma measurableSet_stayEvent (M : MinskyMachine) :
    @MeasurableSet (Runs (MState M.Q) Act) (runMeasurableSpace (MState M.Q) Act) (StayEvent M) := by
  letI : ∀ m, MeasurableSpace (StepSpace (MState M.Q) Act m) := fun _ => ⊤
  have h : StayEvent M = ⋂ k : ℕ, (fun ω : Runs (MState M.Q) Act => ω k) ⁻¹'
      {sa : MState M.Q × Act | sa.1.isActive = true} := by
    ext ω; simp [StayEvent]
  rw [h]
  exact MeasurableSet.iInter (fun k => (measurable_pi_apply k) MeasurableSet.of_discrete)

def P_avg (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    (B : Set (Runs (MState M.Q) Act)) : ℝ :=
  (1 / 16 : ℝ) * ∑ e : Env, envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ B

def stepDrift (M : MinskyMachine) (σ : Strategy (MState M.Q) Act) (k : ℕ) : ℝ :=
  ∑ h : Hist (MState M.Q) Act k,
    if IsActiveHist M h then ∑ a : Act, σ.prob h a * histDrift M σ h a else 0

lemma stepDrift_nonpos (M : MinskyMachine) (σ : Strategy (MState M.Q) Act) (k : ℕ) :
    stepDrift M σ k ≤ 0 := by
  unfold stepDrift
  apply Finset.sum_nonpos
  intro h _
  split_ifs with ha
  · apply Finset.sum_nonpos
    intro a _
    exact mul_nonpos_of_nonneg_of_nonpos (σ.prob_nonneg h a)
      (lemma_4_2_drift_nonpos M σ ha a)
  · exact le_rfl

-- Reachability invariant: positive-weight histories from q₀ stay in S_mach and stay active until top/bot
private lemma envFactor_pos_mach_inv (M : MinskyMachine) (e : Env) :
    ∀ {k : ℕ} (h : Hist (MState M.Q) Act k),
      h.first = .ctrl M.q₀ → envFactor (memdpP M e) h ≠ 0 →
        h.allStates (fun s => s.isMach = true) ∧
        (h.last ≠ .top → h.last ≠ .bot → h.allStates (fun s => s.isActive = true))
  | 0, .nil s, hf, _ => by
      simp only [Hist.first] at hf; subst hf
      exact ⟨rfl, fun _ _ => rfl⟩
  | _ + 1, .snoc h a s', hf, hne => by
      simp only [Hist.first] at hf
      simp only [envFactor, ne_eq, mul_eq_zero, not_or] at hne
      obtain ⟨ihM, ihA⟩ := envFactor_pos_mach_inv M e h hf hne.1
      have hlastM : h.last.isMach = true := by
        cases h with
        | nil _ => exact ihM
        | snoc _ _ _ => exact ihM.2
      have hs'M : s'.isMach = true := by
        by_contra hnm
        have hfalse : s'.isMach = false := Bool.eq_false_iff.2 hnm
        have h0 := memdpP_zero_of_isMach_not_isMach M e hlastM hfalse a
        exact hne.2 (by exact_mod_cast h0)
      refine ⟨⟨ihM, hs'M⟩, fun hnt hnb => ?_⟩
      have hnt' : s' ≠ .top := hnt
      have hnb' : s' ≠ .bot := hnb
      have hs'A : s'.isActive = true := by
        cases s' <;> simp [MState.isMach, MState.isActive] at hs'M hnt' hnb' ⊢
      have hlast_nt : h.last ≠ .top := by
        intro heq; rw [heq] at hne
        have h0 : memdpP M e .top a s' = 0 := by simp [memdpP_top, hnt']
        exact hne.2 (by exact_mod_cast h0)
      have hlast_nb : h.last ≠ .bot := by
        intro heq; rw [heq] at hne
        have h0 : memdpP M e .bot a s' = 0 := by simp [memdpP_bot, hnb']
        exact hne.2 (by exact_mod_cast h0)
      exact ⟨ihA hlast_nt hlast_nb, hs'A⟩

private def zVal {Q : Type} : MState Q → ℝ
  | .top => 1 / 2
  | .bot => -(1 / 2)
  | _ => 0

private lemma expectedZ_eq (M : MinskyMachine) (e : Env) (σ : Strategy (MState M.Q) Act) (N : ℕ) :
    (1 / 2 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ {ω | (ω N).1 = .top} -
    (1 / 2 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ {ω | (ω N).1 = .bot} =
    ∑ h : Hist (MState M.Q) Act N,
      (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
        zVal h.last := by
  unfold envProb
  dsimp only [memdpOfMinsky]
  rw [pathMeasure_stateAt_toReal (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
        (.ctrl M.q₀) σ N .top,
      pathMeasure_stateAt_toReal (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
        (.ctrl M.q₀) σ N .bot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; ext h
  cases h.last <;> simp [zVal] <;> ring

-- Finite-horizon telescoping identity (★) in Lemma 4.3
lemma drift_telescope (M : MinskyMachine) (σ : Strategy (MState M.Q) Act) (N : ℕ) :
    (1 / 2 : ℝ) * P_avg M σ {ω | (ω N).1 = .top} -
    (1 / 2 : ℝ) * P_avg M σ {ω | (ω N).1 = .bot} =
    ∑ k ∈ Finset.range N, stepDrift M σ k := by
  have havg : ∀ n : ℕ,
      (1 / 2 : ℝ) * P_avg M σ {ω | (ω n).1 = .top} -
      (1 / 2 : ℝ) * P_avg M σ {ω | (ω n).1 = .bot} =
      (1 / 16 : ℝ) * ∑ e : Env, ∑ h : Hist (MState M.Q) Act n,
        (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
          zVal h.last := by
    intro n
    unfold P_avg
    calc (1 / 2 : ℝ) * ((1 / 16 : ℝ) * ∑ e : Env,
            envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ {ω | (ω n).1 = .top}) -
          (1 / 2 : ℝ) * ((1 / 16 : ℝ) * ∑ e : Env,
            envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ {ω | (ω n).1 = .bot})
        = (1 / 16 : ℝ) * ∑ e : Env,
            ((1 / 2 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ {ω | (ω n).1 = .top} -
             (1 / 2 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ {ω | (ω n).1 = .bot}) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = _ := by
          congr 1; apply Finset.sum_congr rfl; intro e _; exact expectedZ_eq M e σ n
  induction N with
  | zero =>
      rw [havg 0, Finset.range_zero, Finset.sum_empty]
      have h0 : ∀ e : Env, ∑ h : Hist (MState M.Q) Act 0,
          (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
            zVal h.last = 0 := by
        intro e
        apply Finset.sum_eq_zero
        intro h _
        cases h with
        | nil s =>
            rw [pathMeasure_cyl_toReal]
            by_cases hs : s = .ctrl M.q₀
            · subst hs; simp [Hist.last, zVal]
            · simp [Hist.first, hs]
      simp [h0]
  | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, havg (N + 1), havg N]
      have hstep : ∀ e : Env,
          (∑ h : Hist (MState M.Q) Act (N + 1),
            (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
              zVal h.last) -
          (∑ h : Hist (MState M.Q) Act N,
            (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
              zVal h.last) =
          ∑ h : Hist (MState M.Q) Act N,
            if IsActiveHist M h then
              ∑ a : Act, σ.prob h a *
                (stratFactor σ h * envFactor (memdpP M e) h * oneStepDrift M e h.last a)
            else 0 := by
        intro e
        rw [← Equiv.sum_comp (Hist.equivSucc N).symm]
        simp only [Hist.equivSucc, Equiv.coe_fn_symm_mk]
        rw [Fintype.sum_prod_type]
        rw [← Finset.sum_sub_distrib]
        congr 1; ext h
        rw [Fintype.sum_prod_type]
        have hlast_snoc : ∀ (a : Act) (s' : MState M.Q), (Hist.snoc h a s').last = s' :=
          fun _ _ => rfl
        simp_rw [hlast_snoc, pathMeasure_cyl_snoc_toReal]
        have hfactor : (∑ a : Act, ∑ s' : MState M.Q,
            (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
              σ.prob h a * (memdpP M e h.last a s' : ℝ) * zVal s') -
            (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
              zVal h.last =
            (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
              ∑ a : Act, σ.prob h a *
                ((∑ s' : MState M.Q, (memdpP M e h.last a s' : ℝ) * zVal s') - zVal h.last) := by
          have h1 : (∑ a : Act, ∑ s' : MState M.Q,
              (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
                σ.prob h a * (memdpP M e h.last a s' : ℝ) * zVal s') =
              (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
                ∑ a : Act, σ.prob h a * ∑ s' : MState M.Q, (memdpP M e h.last a s' : ℝ) * zVal s' := by
            rw [Finset.mul_sum]
            congr 1; ext a
            rw [← mul_assoc, Finset.mul_sum]
            congr 1; ext s'; ring
          have h2 : (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
              zVal h.last =
              (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
                ∑ a : Act, σ.prob h a * zVal h.last := by
            rw [← Finset.sum_mul, σ.prob_sum_one, one_mul]
          rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; congr 1; ext a; ring
        rw [hfactor]
        have hsumZ : ∀ a : Act,
            ∑ s' : MState M.Q, (memdpP M e h.last a s' : ℝ) * zVal s' =
              oneStepDrift M e h.last a := by
          intro a
          have htb : (MState.top : MState M.Q) ≠ .bot := fun h => MState.noConfusion h
          rw [← Finset.sum_subset (s₁ := ({.top, .bot} : Finset (MState M.Q))) (Finset.subset_univ _)]
          · rw [Finset.sum_insert (by simp [htb]), Finset.sum_singleton]
            simp only [zVal, oneStepDrift]
            ring
          · intro s' _ hs'
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
            cases s' <;> simp [zVal] at hs' ⊢
        by_cases ha : IsActiveHist M h
        · rw [if_pos ha]
          have hz0 : zVal h.last = 0 := by
            have hact := isActiveHist_last ha
            cases hs : h.last <;> simp [MState.isActive, zVal, hs] at hact ⊢
          rw [pathMeasure_cyl_toReal, if_pos ha.1, one_mul, Finset.mul_sum]
          congr 1; ext a
          rw [hsumZ a, hz0, sub_zero]
          ring
        · rw [if_neg ha]
          by_cases htop : h.last = .top
          · have hzero : ∀ a : Act,
                ((∑ s' : MState M.Q, (memdpP M e h.last a s' : ℝ) * zVal s') - zVal h.last) = 0 := by
              intro a
              rw [hsumZ a, htop]
              simp only [oneStepDrift, memdpP_top, ↓reduceIte, zVal]
              have htb : (MState.bot : MState M.Q) ≠ .top := fun h => MState.noConfusion h
              simp [htb]
            simp [hzero]
          · by_cases hbot : h.last = .bot
            · have hzero : ∀ a : Act,
                  ((∑ s' : MState M.Q, (memdpP M e h.last a s' : ℝ) * zVal s') - zVal h.last) = 0 := by
                intro a
                rw [hsumZ a, hbot]
                simp only [oneStepDrift, memdpP_bot, ↓reduceIte, zVal]
                have htb : (MState.top : MState M.Q) ≠ .bot := fun h => MState.noConfusion h
                simp [htb]
              simp [hzero]
            · rw [pathMeasure_cyl_toReal]
              by_cases hf : h.first = .ctrl M.q₀
              · have hQ0 : envFactor (memdpP M e) h = 0 := by
                  by_contra hne
                  exact ha ⟨hf, (envFactor_pos_mach_inv M e h hf hne).2 htop hbot⟩
                simp [hQ0]
              · simp [hf]
      have hsub : (1 / 16 : ℝ) * (∑ e : Env, ∑ h : Hist (MState M.Q) Act (N + 1),
            (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
              zVal h.last) -
          (1 / 16 : ℝ) * (∑ e : Env, ∑ h : Hist (MState M.Q) Act N,
            (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h)).toReal *
              zVal h.last) = stepDrift M σ N := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        simp_rw [hstep]
        rw [Finset.sum_comm, Finset.mul_sum]
        unfold stepDrift
        congr 1; ext h
        by_cases ha : IsActiveHist M h
        · simp only [if_pos ha]
          rw [Finset.sum_comm, Finset.mul_sum]
          congr 1; ext a
          unfold histDrift
          rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
          congr 1; ext e
          ring
        · simp [ha]
      linarith

-- Almost-sure closure of S_mach from q₀
private lemma pathMeasure_mach_good_ae (M : MinskyMachine) (e : Env) (σ : Strategy (MState M.Q) Act) :
    let μ := pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
    μ {ω : Runs (MState M.Q) Act |
        (ω 0).1 = .ctrl M.q₀ ∧
        (∀ k, (ω k).1.isMach = true) ∧
        (∀ k, (ω k).1 = .top → (ω (k + 1)).1 = .top) ∧
        (∀ k, (ω k).1 = .bot → (ω (k + 1)).1 = .bot)}ᶜ = 0 := by
  letI : ∀ m, MeasurableSpace (StepSpace (MState M.Q) Act m) := fun _ => ⊤
  intro μ
  let A₀ : Set (Runs (MState M.Q) Act) := {ω | (ω 0).1 ≠ .ctrl M.q₀}
  let A₁ : Set (Runs (MState M.Q) Act) := {ω | ∃ k, (ω k).1.isMach = false}
  let A₂ : Set (Runs (MState M.Q) Act) := {ω | ∀ k, (ω k).1 = .top → (ω (k + 1)).1 = .top}ᶜ
  let A₃ : Set (Runs (MState M.Q) Act) := {ω | ∀ k, (ω k).1 = .bot → (ω (k + 1)).1 = .bot}ᶜ
  have hsub : {ω : Runs (MState M.Q) Act |
        (ω 0).1 = .ctrl M.q₀ ∧
        (∀ k, (ω k).1.isMach = true) ∧
        (∀ k, (ω k).1 = .top → (ω (k + 1)).1 = .top) ∧
        (∀ k, (ω k).1 = .bot → (ω (k + 1)).1 = .bot)}ᶜ ⊆ A₀ ∪ A₁ ∪ A₂ ∪ A₃ := by
    intro ω hω
    by_cases h0 : (ω 0).1 = .ctrl M.q₀
    · by_cases h1 : ∀ k, (ω k).1.isMach = true
      · by_cases h2 : ∀ k, (ω k).1 = .top → (ω (k + 1)).1 = .top
        · right
          intro h3
          exact hω ⟨h0, h1, h2, h3⟩
        · exact Or.inl (Or.inr h2)
      · push_neg at h1
        rcases h1 with ⟨k, hk⟩
        exact Or.inl (Or.inl (Or.inr ⟨k, Bool.eq_false_iff.2 hk⟩))
    · exact Or.inl (Or.inl (Or.inl h0))
  have hA₀ : μ A₀ = 0 := by
    have hsub0 : A₀ ⊆ ⋃ s ∈ Finset.univ.filter (fun s : MState M.Q => s ≠ .ctrl M.q₀),
        Cyl (A := Act) (.nil s) := by
      intro ω hω
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Cyl, exists_prop]
      exact ⟨(ω 0).1, hω, rfl⟩
    refine measure_mono_null hsub0 (measure_iUnion_null fun s => measure_iUnion_null fun hs => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    change pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
      (Cyl (.nil s)) = 0
    rw [pathMeasure_cyl]
    simp [Hist.first, hs]
  have hA₁ : μ A₁ = 0 := by
    have hsub1 : A₁ ⊆ ⋃ k : ℕ, ⋃ h ∈ Finset.univ.filter
        (fun h : Hist (MState M.Q) Act k => h.last.isMach = false), Cyl h := by
      intro ω ⟨k, hk⟩
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Cyl, exists_prop]
      exact ⟨k, runPrefix ω k, by simpa using hk, rfl⟩
    refine measure_mono_null hsub1 (measure_iUnion_null fun k =>
      measure_iUnion_null fun h => measure_iUnion_null fun hh => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    change pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ (Cyl h) = 0
    rw [pathMeasure_cyl]
    by_cases hf : h.first = .ctrl M.q₀
    · have hQ0 : envFactor (memdpP M e) h = 0 := by
        by_contra hne
        have hm := (envFactor_pos_mach_inv M e h hf hne).1
        have hlastM : h.last.isMach = true := by
          cases h with
          | nil _ => exact hm
          | snoc _ _ _ => exact hm.2
        rw [hh] at hlastM
        exact Bool.noConfusion hlastM
      simp [hQ0]
    · simp [hf]
  have hA₂ : μ A₂ = 0 :=
    pathMeasure_absorbing_stay_ae (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
      (.ctrl M.q₀) .top (memdpP_top M e) σ
  have hA₃ : μ A₃ = 0 :=
    pathMeasure_absorbing_stay_ae (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
      (.ctrl M.q₀) .bot (memdpP_bot M e) σ
  refine measure_mono_null hsub ?_
  have h1 := measure_union_null hA₀ hA₁
  have h2 := measure_union_null h1 hA₂
  exact measure_union_null h2 hA₃

-- Partition of unity on S_mach: Pr(Reach top) + Pr(Reach bot) + Pr(Stay) = 1
lemma envProb_mach_partition (M : MinskyMachine) (e : Env) (σ : Strategy (MState M.Q) Act) :
    envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ (ReachEvent .top) +
    envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ (ReachEvent .bot) +
    envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ (StayEvent M) = 1 := by
  letI : ∀ m, MeasurableSpace (StepSpace (MState M.Q) Act m) := fun _ => ⊤
  let μ := pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
  letI : IsProbabilityMeasure μ :=
    pathMeasure_isProbabilityMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
  let G : Set (Runs (MState M.Q) Act) :=
    {ω | (ω 0).1 = .ctrl M.q₀ ∧ (∀ k, (ω k).1.isMach = true) ∧
      (∀ k, (ω k).1 = .top → (ω (k + 1)).1 = .top) ∧
      (∀ k, (ω k).1 = .bot → (ω (k + 1)).1 = .bot)}
  have hGc : μ Gᶜ = 0 := pathMeasure_mach_good_ae M e σ
  have hinter : ∀ S : Set (Runs (MState M.Q) Act), μ S = μ (S ∩ G) := fun S => by
    apply le_antisymm
    · calc μ S ≤ μ (S ∩ G ∪ Gᶜ) := measure_mono (fun ω hω => by
            by_cases hG : ω ∈ G; exact Or.inl ⟨hω, hG⟩; exact Or.inr hG)
        _ ≤ μ (S ∩ G) + μ Gᶜ := measure_union_le _ _
        _ = μ (S ∩ G) := by rw [hGc, add_zero]
    · exact measure_mono Set.inter_subset_left
  have hdisj_tb : Disjoint (ReachEvent (A := Act) (MState.top : MState M.Q) ∩ G)
      (ReachEvent .bot ∩ G) := by
    rw [Set.disjoint_left]
    rintro ω ⟨⟨k₁, hk₁⟩, hG⟩ ⟨⟨k₂, hk₂⟩, _⟩
    have ht : ∀ n ≥ k₁, (ω n).1 = .top := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact hk₁
      | succ m _ ih => exact hG.2.2.1 m ih
    have hb : ∀ n ≥ k₂, (ω n).1 = .bot := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact hk₂
      | succ m _ ih => exact hG.2.2.2 m ih
    have h1 := ht (max k₁ k₂) (le_max_left _ _)
    have h2 := hb (max k₁ k₂) (le_max_right _ _)
    rw [h1] at h2
    exact MState.noConfusion h2
  have hdisj_ts : Disjoint (ReachEvent (A := Act) (MState.top : MState M.Q) ∩ G ∪
      ReachEvent .bot ∩ G) (StayEvent M ∩ G) := by
    rw [Set.disjoint_left]
    rintro ω (⟨⟨k, hk⟩, _⟩ | ⟨⟨k, hk⟩, _⟩) ⟨hstay, _⟩
    · have := hstay k; rw [hk] at this; simp [MState.isActive] at this
    · have := hstay k; rw [hk] at this; simp [MState.isActive] at this
  have hunion : (ReachEvent (A := Act) (MState.top : MState M.Q) ∩ G ∪
      ReachEvent .bot ∩ G) ∪ (StayEvent M ∩ G) = G := by
    ext ω
    constructor
    · rintro ((⟨_, hG⟩ | ⟨_, hG⟩) | ⟨_, hG⟩) <;> exact hG
    · intro hG
      by_cases ht : ω ∈ ReachEvent .top
      · exact Or.inl (Or.inl ⟨ht, hG⟩)
      · by_cases hb : ω ∈ ReachEvent .bot
        · exact Or.inl (Or.inr ⟨hb, hG⟩)
        · refine Or.inr ⟨fun k => ?_, hG⟩
          have hm := hG.2.1 k
          have hnt : (ω k).1 ≠ .top := fun h => ht ⟨k, h⟩
          have hnb : (ω k).1 ≠ .bot := fun h => hb ⟨k, h⟩
          cases hwk : (ω k).1 <;> simp [MState.isMach, MState.isActive, hwk] at hm hnt hnb ⊢
  have hG1 : μ G = 1 := by
    have := hinter Set.univ
    rw [Set.univ_inter, measure_univ] at this
    exact this.symm
  have hmeasG : @MeasurableSet (Runs (MState M.Q) Act) (runMeasurableSpace (MState M.Q) Act) G := by
    have hGeq : G = {ω | (ω 0).1 = .ctrl M.q₀} ∩
        (⋂ k : ℕ, (fun ω : Runs (MState M.Q) Act => ω k) ⁻¹' {sa | sa.1.isMach = true}) ∩
        (⋂ k : ℕ, ({ω | (ω k).1 = .top}ᶜ ∪ {ω | (ω (k + 1)).1 = .top})) ∩
        (⋂ k : ℕ, ({ω | (ω k).1 = .bot}ᶜ ∪ {ω | (ω (k + 1)).1 = .bot})) := by
      ext ω
      simp only [G, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_union, Set.mem_compl_iff, ← imp_iff_not_or]
      tauto
    rw [hGeq]
    refine (((measurableSet_stateAt (A := Act) 0 (MState.ctrl M.q₀)).inter
      (MeasurableSet.iInter fun k => (measurable_pi_apply k) MeasurableSet.of_discrete)).inter
      (MeasurableSet.iInter fun k =>
        (measurableSet_stateAt (A := Act) k (MState.top : MState M.Q)).compl.union
          (measurableSet_stateAt (A := Act) (k + 1) (MState.top : MState M.Q)))).inter
      (MeasurableSet.iInter fun k =>
        (measurableSet_stateAt (A := Act) k (MState.bot : MState M.Q)).compl.union
          (measurableSet_stateAt (A := Act) (k + 1) (MState.bot : MState M.Q)))
  have hm1 : @MeasurableSet (Runs (MState M.Q) Act) (runMeasurableSpace (MState M.Q) Act)
      (ReachEvent .top ∩ G) := (measurableSet_reachEvent .top).inter hmeasG
  have hm2 : @MeasurableSet (Runs (MState M.Q) Act) (runMeasurableSpace (MState M.Q) Act)
      (ReachEvent .bot ∩ G) := (measurableSet_reachEvent .bot).inter hmeasG
  have hm3 : @MeasurableSet (Runs (MState M.Q) Act) (runMeasurableSpace (MState M.Q) Act)
      (StayEvent M ∩ G) := (measurableSet_stayEvent M).inter hmeasG
  have hsumE : μ (ReachEvent .top) + μ (ReachEvent .bot) + μ (StayEvent M) = 1 := by
    rw [hinter (ReachEvent .top), hinter (ReachEvent .bot), hinter (StayEvent M),
      ← measure_union hdisj_tb hm2, ← measure_union hdisj_ts hm3, hunion, hG1]
  have htoR := congrArg ENNReal.toReal hsumE
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_one] at htoR
  exact htoR

-- Tendsto for {ω | (ω N).1 = s_abs} → ReachEvent s_abs when s_abs is absorbing
private lemma tendsto_absorbing_stateAt (M : MinskyMachine) (e : Env)
    (σ : Strategy (MState M.Q) Act) (s_abs : MState M.Q)
    (habs : ∀ a s', memdpP M e s_abs a s' = if s' = s_abs then 1 else 0) :
    Tendsto (fun N => envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ {ω | (ω N).1 = s_abs})
      atTop (𝓝 (envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ (ReachEvent s_abs))) := by
  letI : ∀ m, MeasurableSpace (StepSpace (MState M.Q) Act m) := fun _ => ⊤
  let μ := pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
  letI : IsProbabilityMeasure μ :=
    pathMeasure_isProbabilityMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
  let G : Set (Runs (MState M.Q) Act) := {ω | ∀ k, (ω k).1 = s_abs → (ω (k + 1)).1 = s_abs}
  have hGc : μ Gᶜ = 0 :=
    pathMeasure_absorbing_stay_ae (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
      (.ctrl M.q₀) s_abs habs σ
  have hinter : ∀ S : Set (Runs (MState M.Q) Act), μ S = μ (S ∩ G) := fun S => by
    apply le_antisymm
    · calc μ S ≤ μ (S ∩ G ∪ Gᶜ) := measure_mono (fun ω hω => by
            by_cases hG : ω ∈ G; exact Or.inl ⟨hω, hG⟩; exact Or.inr hG)
        _ ≤ μ (S ∩ G) + μ Gᶜ := measure_union_le _ _
        _ = μ (S ∩ G) := by rw [hGc, add_zero]
    · exact measure_mono Set.inter_subset_left
  have hmono : Monotone (fun N => {ω : Runs (MState M.Q) Act | (ω N).1 = s_abs} ∩ G) := by
    intro m n hmn ω ⟨hm, hG⟩
    refine ⟨?_, hG⟩
    induction n, hmn using Nat.le_induction with
    | base => exact hm
    | succ k _ ih => exact hG k ih
  have hunion : (⋃ N : ℕ, ({ω : Runs (MState M.Q) Act | (ω N).1 = s_abs} ∩ G)) =
      ReachEvent s_abs ∩ G := by
    ext ω; simp [ReachEvent]
  have htE : Tendsto (fun N => μ {ω | (ω N).1 = s_abs}) atTop (𝓝 (μ (ReachEvent s_abs))) := by
    simp_rw [hinter {ω | (ω _).1 = s_abs}, hinter (ReachEvent s_abs), ← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  change Tendsto (fun N => (μ {ω | (ω N).1 = s_abs}).toReal) atTop (𝓝 (μ (ReachEvent s_abs)).toReal)
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htE

-- Lemma 4.3 (Exact Infinite-Horizon Drift-Stay Identity)
theorem lemma_4_3_drift_stay_identity (M : MinskyMachine) (σ : Strategy (MState M.Q) Act) :
    Summable (stepDrift M σ) ∧
    P_avg M σ (ReachEvent .top) - 1 / 2 =
      (∑' k : ℕ, stepDrift M σ k) - (1 / 2 : ℝ) * P_avg M σ (StayEvent M) := by
  have hTop : Tendsto (fun N => P_avg M σ {ω | (ω N).1 = .top}) atTop
      (𝓝 (P_avg M σ (ReachEvent .top))) :=
    Tendsto.const_mul _ (tendsto_finset_sum _ fun e _ =>
      tendsto_absorbing_stateAt M e σ .top (memdpP_top M e))
  have hBot : Tendsto (fun N => P_avg M σ {ω | (ω N).1 = .bot}) atTop
      (𝓝 (P_avg M σ (ReachEvent .bot))) :=
    Tendsto.const_mul _ (tendsto_finset_sum _ fun e _ =>
      tendsto_absorbing_stateAt M e σ .bot (memdpP_bot M e))
  have hLim : Tendsto (fun N => ∑ k ∈ Finset.range N, stepDrift M σ k) atTop
      (𝓝 ((1 / 2 : ℝ) * P_avg M σ (ReachEvent .top) -
        (1 / 2 : ℝ) * P_avg M σ (ReachEvent .bot))) := by
    simp_rw [← drift_telescope M σ]
    exact (Tendsto.const_mul _ hTop).sub (Tendsto.const_mul _ hBot)
  have hNegLim : Tendsto (fun N => ∑ k ∈ Finset.range N, -stepDrift M σ k) atTop
      (𝓝 (-((1 / 2 : ℝ) * P_avg M σ (ReachEvent .top) -
        (1 / 2 : ℝ) * P_avg M σ (ReachEvent .bot)))) := by
    simpa [Finset.sum_neg_distrib] using hLim.neg
  have hHasNeg : HasSum (fun k => -stepDrift M σ k)
      (-((1 / 2 : ℝ) * P_avg M σ (ReachEvent .top) -
        (1 / 2 : ℝ) * P_avg M σ (ReachEvent .bot))) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => neg_nonneg.2 (stepDrift_nonpos M σ k)) _).2 hNegLim
  have hHas : HasSum (stepDrift M σ)
      ((1 / 2 : ℝ) * P_avg M σ (ReachEvent .top) -
        (1 / 2 : ℝ) * P_avg M σ (ReachEvent .bot)) := by
    simpa using hHasNeg.neg
  refine ⟨hHas.summable, ?_⟩
  rw [hHas.tsum_eq]
  have hpart : P_avg M σ (ReachEvent .top) + P_avg M σ (ReachEvent .bot) +
      P_avg M σ (StayEvent M) = 1 := by
    unfold P_avg
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [envProb_mach_partition M _ σ]
    simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul]
    norm_num
  linarith

-- Subtree excess Δ^σ_sub(h*) and Lemma 4.4
def subtreeStepDrift (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (j : ℕ) : ℝ :=
  ∑ h : Hist (MState M.Q) Act (k + j),
    if IsActiveHist M h ∧ Hist.IsPrefix hStar h then
      ∑ a : Act, σ.prob h a * histDrift M σ h a
    else 0

lemma subtreeStepDrift_nonpos (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (j : ℕ) :
    subtreeStepDrift M σ hStar j ≤ 0 := by
  unfold subtreeStepDrift
  apply Finset.sum_nonpos
  intro h _
  split_ifs with hp
  · apply Finset.sum_nonpos
    intro a _
    exact mul_nonpos_of_nonneg_of_nonpos (σ.prob_nonneg h a)
      (lemma_4_2_drift_nonpos M σ hp.1 a)
  · exact le_rfl

lemma stepDrift_le_subtreeStepDrift (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (j : ℕ) :
    stepDrift M σ (k + j) ≤ subtreeStepDrift M σ hStar j := by
  unfold stepDrift subtreeStepDrift
  apply Finset.sum_le_sum
  intro h _
  by_cases ha : IsActiveHist M h
  · by_cases hp : Hist.IsPrefix hStar h
    · simp [ha, hp]
    · simp only [ha, hp, and_false, ↓reduceIte]
      apply Finset.sum_nonpos
      intro a _
      exact mul_nonpos_of_nonneg_of_nonpos (σ.prob_nonneg h a)
        (lemma_4_2_drift_nonpos M σ ha a)
  · simp [ha]

lemma summable_subtreeStepDrift (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) :
    Summable (subtreeStepDrift M σ hStar) := by
  have hsum : Summable (fun j => -stepDrift M σ (k + j)) := by
    simpa [Nat.add_comm] using
      ((summable_nat_add_iff k).2 (lemma_4_3_drift_stay_identity M σ).1).neg
  have hneg : Summable (fun j => -subtreeStepDrift M σ hStar j) :=
    Summable.of_nonneg_of_le
      (fun j => neg_nonneg.2 (subtreeStepDrift_nonpos M σ hStar j))
      (fun j => neg_le_neg (stepDrift_le_subtreeStepDrift M σ hStar j))
      hsum
  simpa using hneg.neg

def subtreeExcess (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) : ℝ :=
  (∑' j : ℕ, subtreeStepDrift M σ hStar j) - (1 / 2 : ℝ) * P_avg M σ (StayEvent M ∩ Cyl hStar)

lemma subtreeExcess_root (M : MinskyMachine) (σ : Strategy (MState M.Q) Act) :
    subtreeExcess M σ (.nil (.ctrl M.q₀)) = P_avg M σ (ReachEvent .top) - 1 / 2 := by
  rw [(lemma_4_3_drift_stay_identity M σ).2]
  unfold subtreeExcess
  have h1 : ∀ j : ℕ, subtreeStepDrift M σ (.nil (.ctrl M.q₀)) j = stepDrift M σ j := by
    intro j
    have hcast : ∀ {n : ℕ} (hn : n = j),
        (∑ h : Hist (MState M.Q) Act n,
          if IsActiveHist M h ∧ Hist.IsPrefix (.nil (.ctrl M.q₀)) h then
            ∑ a : Act, σ.prob h a * histDrift M σ h a else 0) =
        ∑ h : Hist (MState M.Q) Act j,
          if IsActiveHist M h then ∑ a : Act, σ.prob h a * histDrift M σ h a else 0 := by
      intro n hn; subst hn
      congr 1; ext h
      by_cases ha : IsActiveHist M h
      · have hp : Hist.IsPrefix (.nil (.ctrl M.q₀)) h := by
          refine ⟨Nat.zero_le n, ?_⟩
          have h0 : ∀ {m : ℕ} (h' : Hist (MState M.Q) Act m),
              h'.take 0 (Nat.zero_le m) = .nil h'.first := by
            intro m h'
            induction h' with
            | nil s => rfl
            | snoc h' a s ih =>
                rw [Hist.take_snoc_of_le (Nat.zero_le _), ih]; rfl
          rw [h0, ha.1]
        simp [ha, hp]
      · simp [ha]
    exact hcast (Nat.zero_add j)
  have h2 : P_avg M σ (StayEvent M ∩ Cyl (.nil (.ctrl M.q₀))) = P_avg M σ (StayEvent M) := by
    unfold P_avg
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    letI : ∀ m, MeasurableSpace (StepSpace (MState M.Q) Act m) := fun _ => ⊤
    let μ := pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
    unfold envProb
    dsimp only [memdpOfMinsky]
    congr 1
    have hcompl : μ (Cyl (A := Act) (.nil (.ctrl M.q₀)))ᶜ = 0 := by
      have hsub : (Cyl (A := Act) (.nil (.ctrl M.q₀)))ᶜ ⊆
          ⋃ s ∈ Finset.univ.filter (fun s : MState M.Q => s ≠ .ctrl M.q₀),
            Cyl (A := Act) (.nil s) := by
        intro ω hω
        simp only [Set.mem_compl_iff, Cyl, runPrefix, Set.mem_setOf_eq, Hist.nil.injEq] at hω
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Cyl, exists_prop]
        exact ⟨(ω 0).1, hω, rfl⟩
      refine measure_mono_null hsub (measure_iUnion_null fun s => measure_iUnion_null fun hs => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      change μ (Cyl (.nil s)) = 0
      rw [pathMeasure_cyl]; simp [Hist.first, hs]
    apply le_antisymm
    · exact measure_mono Set.inter_subset_left
    · calc μ (StayEvent M)
          ≤ μ (StayEvent M ∩ Cyl (.nil (.ctrl M.q₀)) ∪ (Cyl (.nil (.ctrl M.q₀)))ᶜ) :=
            measure_mono (fun ω hω => by
              by_cases hc : ω ∈ Cyl (.nil (.ctrl M.q₀))
              · exact Or.inl ⟨hω, hc⟩
              · exact Or.inr hc)
        _ ≤ μ (StayEvent M ∩ Cyl (.nil (.ctrl M.q₀))) + μ (Cyl (.nil (.ctrl M.q₀)))ᶜ :=
            measure_union_le _ _
        _ = μ (StayEvent M ∩ Cyl (.nil (.ctrl M.q₀))) := by rw [hcompl, add_zero]
  simp_rw [h1]
  rw [h2]

-- Lemma 4.4(1): Unconditional nonpositivity of subtree excess
theorem lemma_4_4_1_subtreeExcess_nonpos (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) :
    subtreeExcess M σ hStar ≤ 0 := by
  unfold subtreeExcess
  have h1 : ∑' j : ℕ, subtreeStepDrift M σ hStar j ≤ 0 :=
    tsum_nonpos (subtreeStepDrift_nonpos M σ hStar)
  have h2 : 0 ≤ P_avg M σ (StayEvent M ∩ Cyl hStar) := by
    unfold P_avg
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => envProb_nonneg _ _ _ _ _)
  linarith

-- Vanishing of subtreeExcess on impossible successor histories
lemma subtreeExcess_zero_of_P_zero (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (h : Hist (MState M.Q) Act k) (a : Act) (s' : MState M.Q)
    (hP0 : ∀ e : Env, memdpP M e h.last a s' = 0) :
    subtreeExcess M σ (.snoc h a s') = 0 := by
  have hQ0 : ∀ e : Env, envFactor (memdpP M e) (.snoc h a s') = 0 := by
    intro e; simp [envFactor, hP0 e]
  have hQext : ∀ {m : ℕ} (h₂ : Hist (MState M.Q) Act m),
      Hist.IsPrefix (.snoc h a s') h₂ → ∀ e : Env, envFactor (memdpP M e) h₂ = 0 := by
    intro m h₂ hp e
    induction h₂ with
    | nil s =>
        rcases hp with ⟨hr, _⟩
        omega
    | @snoc n h₂ a₂ s₂ ih =>
        rcases hp with ⟨hr, heq⟩
        by_cases hle : k + 1 ≤ n
        · rw [Hist.take_snoc_of_le hle] at heq
          rw [envFactor, ih ⟨hle, heq⟩, zero_mul]
        · have hkn : n = k := by omega
          subst hkn
          rw [Hist.take_self] at heq
          rw [heq]
          exact hQ0 e
  have hdrift0 : ∀ j : ℕ, subtreeStepDrift M σ (.snoc h a s') j = 0 := by
    intro j
    unfold subtreeStepDrift
    apply Finset.sum_eq_zero
    intro h₂ _
    split_ifs with hp
    · apply Finset.sum_eq_zero
      intro b _
      have hd0 : histDrift M σ h₂ b = 0 := by
        unfold histDrift
        have : ∀ e : Env, stratFactor σ h₂ * envFactor (memdpP M e) h₂ *
            oneStepDrift M e h₂.last b = 0 := fun e => by rw [hQext h₂ hp.2 e]; ring
        simp [this]
      rw [hd0, mul_zero]
    · rfl
  have hstay0 : P_avg M σ (StayEvent M ∩ Cyl (.snoc h a s')) = 0 := by
    unfold P_avg
    have h0 : ∀ e : Env,
        envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ (StayEvent M ∩ Cyl (.snoc h a s')) = 0 := by
      intro e
      letI : ∀ m, MeasurableSpace (StepSpace (MState M.Q) Act m) := fun _ => ⊤
      let μ := pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
      have hcyl0 : μ (Cyl (.snoc h a s')) = 0 := by
        rw [pathMeasure_cyl, hQ0 e]; simp
      have hle : μ (StayEvent M ∩ Cyl (.snoc h a s')) ≤ μ (Cyl (.snoc h a s')) :=
        measure_mono Set.inter_subset_right
      have heq0 : μ (StayEvent M ∩ Cyl (.snoc h a s')) = 0 := le_antisymm (hcyl0 ▸ hle) (zero_le _)
      change (μ (StayEvent M ∩ Cyl (.snoc h a s'))).toReal = 0
      rw [heq0, ENNReal.toReal_zero]
    simp [h0]
  unfold subtreeExcess
  simp [hdrift0, hstay0]

-- Lemma 4.4(2): Exact one-step decomposition of subtree excess
theorem lemma_4_4_2_subtreeExcess_decomp (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (ha : IsActiveHist M hStar) :
    subtreeExcess M σ hStar =
      (∑ a : Act, σ.prob hStar a * histDrift M σ hStar a) +
      ∑ a : Act, ∑ s' : MState M.Q,
        if s'.isActive = true then subtreeExcess M σ (.snoc hStar a s') else 0 := by
  have htsum : ∑' j : ℕ, subtreeStepDrift M σ hStar j =
      subtreeStepDrift M σ hStar 0 +
        ∑' j : ℕ, subtreeStepDrift M σ hStar (j + 1) :=
    (summable_subtreeStepDrift M σ hStar).tsum_eq_zero_add
  have h0 : subtreeStepDrift M σ hStar 0 = ∑ a : Act, σ.prob hStar a * histDrift M σ hStar a := by
    unfold subtreeStepDrift
    change ∑ h : Hist (MState M.Q) Act k, _ = _
    rw [Finset.sum_eq_single hStar]
    · simp [ha, Hist.isPrefix_same_len]
    · intro h _ hne
      rw [if_neg]
      rintro ⟨_, hp⟩
      exact hne ((Hist.isPrefix_same_len hStar h).1 hp)
    · intro hmem; exact absurd (Finset.mem_univ hStar) hmem
  have hsucc : ∀ j : ℕ, subtreeStepDrift M σ hStar (j + 1) =
      ∑ a : Act, ∑ s' : MState M.Q,
        if s'.isActive = true then subtreeStepDrift M σ (.snoc hStar a s') j else 0 := by
    intro j
    have hsum_cast : subtreeStepDrift M σ hStar (j + 1) =
        ∑ h : Hist (MState M.Q) Act (k + 1 + j),
          if IsActiveHist M h ∧ Hist.IsPrefix hStar h then
            ∑ b : Act, σ.prob h b * histDrift M σ h b
          else 0 := by
      have hcast : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂),
          (∑ h : Hist (MState M.Q) Act n₁,
            if IsActiveHist M h ∧ Hist.IsPrefix hStar h then
              ∑ b : Act, σ.prob h b * histDrift M σ h b else 0) =
          (∑ h : Hist (MState M.Q) Act n₂,
            if IsActiveHist M h ∧ Hist.IsPrefix hStar h then
              ∑ b : Act, σ.prob h b * histDrift M σ h b else 0) := by
        intro n₁ n₂ heq; subst heq; rfl
      exact hcast (by omega)
    rw [hsum_cast]
    have hsplit : ∀ h : Hist (MState M.Q) Act (k + 1 + j),
        (if IsActiveHist M h ∧ Hist.IsPrefix hStar h then
          ∑ b : Act, σ.prob h b * histDrift M σ h b else 0) =
        ∑ a : Act, ∑ s' : MState M.Q,
          if s'.isActive = true then
            if IsActiveHist M h ∧ Hist.IsPrefix (.snoc hStar a s') h then
              ∑ b : Act, σ.prob h b * histDrift M σ h b
            else 0
          else 0 := by
      intro h
      by_cases hcond : IsActiveHist M h ∧ Hist.IsPrefix hStar h
      · rw [if_pos hcond]
        obtain ⟨a₀, s₀, hp₀⟩ := (Hist.isPrefix_succ_iff hStar h).1 hcond.2
        have hs₀ : s₀.isActive = true := by
          rcases hp₀ with ⟨hr, heq⟩
          have hall : ∀ {m r : ℕ} (h' : Hist (MState M.Q) Act m) (hr' : r ≤ m),
              h'.allStates (fun s => s.isActive = true) →
              (h'.take r hr').allStates (fun s => s.isActive = true) := by
            intro m r h' hr' hA
            induction h' with
            | nil s =>
                have : r = 0 := Nat.eq_zero_of_le_zero hr'
                subst this; exact hA
            | @snoc n h' a' s' ih =>
                by_cases hlt : r ≤ n
                · rw [Hist.take_snoc_of_le hlt]; exact ih hlt hA.1
                · have : r = n + 1 := by omega
                  subst this; rw [Hist.take_self]; exact hA
          have htakeA := hall h hr hcond.1.2
          rw [heq] at htakeA
          exact htakeA.2
        symm
        rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single s₀]
          · simp [hs₀, hcond.1, hp₀]
          · intro s' _ hs'
            split_ifs with hact h2
            · exfalso; exact hs' (Hist.isPrefix_snoc_unique h2.2 hp₀).2
            · rfl
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ s₀) hmem
        · intro a _ ha'
          apply Finset.sum_eq_zero; intro s' _
          split_ifs with hact h2
          · exfalso; exact ha' (Hist.isPrefix_snoc_unique h2.2 hp₀).1
          · rfl
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
      · rw [if_neg hcond]
        symm
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro s' _
        split_ifs with hact h2
        · exfalso
          exact hcond ⟨h2.1, (Hist.isPrefix_succ_iff hStar h).2 ⟨a, s', h2.2⟩⟩
        · rfl
        · rfl
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    congr 1; ext a
    rw [Finset.sum_comm]
    congr 1; ext s'
    by_cases hs' : s'.isActive = true
    · simp only [if_pos hs']; rfl
    · simp [hs']
  have htsum_succ : ∑' j : ℕ, subtreeStepDrift M σ hStar (j + 1) =
      ∑ a : Act, ∑ s' : MState M.Q,
        if s'.isActive = true then ∑' j : ℕ, subtreeStepDrift M σ (.snoc hStar a s') j else 0 := by
    simp_rw [hsucc]
    rw [Summable.tsum_finsetSum (fun a _ =>
      summable_sum fun s' _ => by
        by_cases hs' : s'.isActive = true
        · simp only [if_pos hs']; exact summable_subtreeStepDrift M σ (.snoc hStar a s')
        · simp only [if_neg hs']; exact summable_zero)]
    congr 1; ext a
    rw [Summable.tsum_finsetSum (fun s' _ => by
      by_cases hs' : s'.isActive = true
      · simp only [if_pos hs']; exact summable_subtreeStepDrift M σ (.snoc hStar a s')
      · simp only [if_neg hs']; exact summable_zero)]
    congr 1; ext s'
    by_cases hs' : s'.isActive = true
    · simp [hs']
    · simp [hs']
  have hstay : P_avg M σ (StayEvent M ∩ Cyl hStar) =
      ∑ a : Act, ∑ s' : MState M.Q,
        if s'.isActive = true then P_avg M σ (StayEvent M ∩ Cyl (.snoc hStar a s')) else 0 := by
    have hset : StayEvent M ∩ Cyl hStar =
        ⋃ p ∈ Finset.univ.filter (fun p : Act × MState M.Q => p.2.isActive = true),
          (StayEvent M ∩ Cyl (.snoc hStar p.1 p.2)) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop]
      constructor
      · rintro ⟨hstay, hcyl⟩
        refine ⟨((ω k).2, (ω (k + 1)).1), hstay (k + 1), hstay, ?_⟩
        change runPrefix ω (k + 1) = .snoc hStar (ω k).2 (ω (k + 1)).1
        rw [runPrefix, hcyl]
      · rintro ⟨⟨a, s'⟩, _, hstay, hcyl⟩
        exact ⟨hstay, cyl_snoc_subset hStar a s' hcyl⟩
    have hper_e : ∀ e : Env,
        envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ (StayEvent M ∩ Cyl hStar) =
        ∑ a : Act, ∑ s' : MState M.Q,
          if s'.isActive = true then
            envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ (StayEvent M ∩ Cyl (.snoc hStar a s'))
          else 0 := by
      intro e
      letI : ∀ m, MeasurableSpace (StepSpace (MState M.Q) Act m) := fun _ => ⊤
      let μ := pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
      letI : IsProbabilityMeasure μ :=
        pathMeasure_isProbabilityMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e) (.ctrl M.q₀) σ
      unfold envProb
      dsimp only [memdpOfMinsky]
      change (μ (StayEvent M ∩ Cyl hStar)).toReal = _
      rw [hset, measure_biUnion_finset]
      · rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_filter,
          Fintype.sum_prod_type]
      · rintro ⟨a₁, s₁⟩ _ ⟨a₂, s₂⟩ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro ω ⟨_, h1⟩ ⟨_, h2⟩
        have heq : Hist.snoc hStar a₁ s₁ = Hist.snoc hStar a₂ s₂ := h1.symm.trans h2
        cases heq
        exact hne rfl
      · intro p _
        exact (measurableSet_stayEvent M).inter (measurableSet_cyl _)
    unfold P_avg
    simp_rw [hper_e]
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; ext a
    rw [Finset.sum_comm, Finset.mul_sum]
    congr 1; ext s'
    by_cases hs' : s'.isActive = true
    · simp only [if_pos hs']
    · simp [hs']
  unfold subtreeExcess
  rw [htsum, h0, htsum_succ, hstay]
  rw [Finset.mul_sum, ← sub_add_eq_add_sub]
  have hcomb : (∑ a : Act, ∑ s' : MState M.Q,
      if s'.isActive = true then ∑' j : ℕ, subtreeStepDrift M σ (.snoc hStar a s') j else 0) -
      (∑ a : Act, (1 / 2 : ℝ) * ∑ s' : MState M.Q,
        if s'.isActive = true then P_avg M σ (StayEvent M ∩ Cyl (.snoc hStar a s')) else 0) =
      ∑ a : Act, ∑ s' : MState M.Q,
        if s'.isActive = true then
          (∑' j : ℕ, subtreeStepDrift M σ (.snoc hStar a s') j) -
            (1 / 2 : ℝ) * P_avg M σ (StayEvent M ∩ Cyl (.snoc hStar a s'))
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    congr 1; ext a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; ext s'
    split_ifs <;> ring
  linarith

-- Clean one-step decomposition for an action's contribution according to classifyTrans
lemma subtreeExcess_action_scale (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (ha : IsActiveHist M hStar) (a : Act)
    {ρ : Fin 4 → ℚ} {s_next : MState M.Q}
    (hcl : classifyTrans M hStar.last a = .scale ρ s_next) :
    (∑ s' : MState M.Q,
      if s'.isActive = true then subtreeExcess M σ (.snoc hStar a s') else 0) =
      subtreeExcess M σ (.snoc hStar a s_next) := by
  obtain ⟨hP, hsn, _⟩ := memdpP_of_classifyTrans_scale M (isActiveHist_last ha) a hcl
  rw [Finset.sum_eq_single s_next]
  · simp [hsn]
  · intro s' _ hne
    split_ifs with hact
    · apply subtreeExcess_zero_of_P_zero
      intro e; rw [hP e s']
      simp [scaleKernel, hne, MState.ne_top_of_isActive hact, MState.ne_bot_of_isActive hact]
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ s_next) hmem

lemma subtreeExcess_action_check (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (ha : IsActiveHist M hStar) (a : Act)
    {ℓ : Fin 4} {s_next : MState M.Q}
    (hcl : classifyTrans M hStar.last a = .check ℓ s_next) :
    (∑ s' : MState M.Q,
      if s'.isActive = true then subtreeExcess M σ (.snoc hStar a s') else 0) =
      subtreeExcess M σ (.snoc hStar a s_next) := by
  obtain ⟨hP, hsn, _⟩ := memdpP_of_classifyTrans_check M (isActiveHist_last ha) a hcl
  rw [Finset.sum_eq_single s_next]
  · simp [hsn]
  · intro s' _ hne
    split_ifs with hact
    · apply subtreeExcess_zero_of_P_zero
      intro e; rw [hP e s']
      simp [checkKernel, hne, MState.ne_top_of_isActive hact, MState.ne_bot_of_isActive hact]
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ s_next) hmem

lemma subtreeExcess_action_haltBot (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (ha : IsActiveHist M hStar) (a : Act)
    (hcl : classifyTrans M hStar.last a = .haltBot) :
    (∑ s' : MState M.Q,
      if s'.isActive = true then subtreeExcess M σ (.snoc hStar a s') else 0) = 0 := by
  have hP := memdpP_of_classifyTrans_haltBot M (isActiveHist_last ha) a hcl
  apply Finset.sum_eq_zero
  intro s' _
  split_ifs with hact
  · apply subtreeExcess_zero_of_P_zero
    intro e; rw [hP e s']
    simp [diracKernel, MState.ne_bot_of_isActive hact]
  · rfl

-- Loop histories h^(m), stopping distribution (q_m, q_∞), and Lemma 4.4(3)
def loopHist {Q : Type} {k : ℕ} (hStar : Hist (MState Q) Act k) (s_loop : MState Q) :
    (m : ℕ) → Hist (MState Q) Act (k + m)
  | 0 => hStar
  | m + 1 => .snoc (loopHist hStar s_loop m) 0 s_loop

lemma loopHist_last {Q : Type} {k : ℕ} (hStar : Hist (MState Q) Act k) (s_loop : MState Q)
    (hlast : hStar.last = s_loop) : ∀ m : ℕ, (loopHist hStar s_loop m).last = s_loop
  | 0 => hlast
  | _ + 1 => rfl

lemma loopHist_isActive {M : MinskyMachine} {k : ℕ} {hStar : Hist (MState M.Q) Act k}
    (ha : IsActiveHist M hStar) {s_loop : MState M.Q} (hsl : s_loop.isActive = true) :
    ∀ m : ℕ, IsActiveHist M (loopHist hStar s_loop m)
  | 0 => ha
  | m + 1 => (isActiveHist_snoc_iff _ 0 s_loop).2 ⟨loopHist_isActive ha hsl m, hsl⟩

def loopStayProb {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) (m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range m, σ.prob (loopHist hStar s_loop r) 0

def loopExitProb {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) (m : ℕ) : ℝ :=
  loopStayProb σ hStar s_loop m * σ.prob (loopHist hStar s_loop m) 1

def loopInfProb {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) : ℝ :=
  ⨅ m : ℕ, loopStayProb σ hStar s_loop m

lemma loopStayProb_nonneg {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) (m : ℕ) :
    0 ≤ loopStayProb σ hStar s_loop m :=
  Finset.prod_nonneg (fun _ _ => σ.prob_nonneg _ 0)

lemma loopStayProb_antitone {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) :
    Antitone (loopStayProb σ hStar s_loop) := by
  refine antitone_nat_of_succ_le (fun m => ?_)
  unfold loopStayProb
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right (loopStayProb_nonneg σ hStar s_loop m) (σ.prob_le_one _ 0)

lemma loopStayProb_tendsto {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) :
    Tendsto (loopStayProb σ hStar s_loop) atTop (𝓝 (loopInfProb σ hStar s_loop)) :=
  tendsto_atTop_ciInf (loopStayProb_antitone σ hStar s_loop)
    ⟨0, Set.forall_mem_range.2 (loopStayProb_nonneg σ hStar s_loop)⟩

lemma loopInfProb_nonneg {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) :
    0 ≤ loopInfProb σ hStar s_loop :=
  le_ciInf (loopStayProb_nonneg σ hStar s_loop)

lemma loopExitProb_nonneg {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) (m : ℕ) :
    0 ≤ loopExitProb σ hStar s_loop m :=
  mul_nonneg (loopStayProb_nonneg σ hStar s_loop m) (σ.prob_nonneg _ 1)

lemma loopExitProb_eq_sub {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) (m : ℕ) :
    loopExitProb σ hStar s_loop m =
      loopStayProb σ hStar s_loop m - loopStayProb σ hStar s_loop (m + 1) := by
  unfold loopExitProb loopStayProb
  rw [Finset.prod_range_succ]
  have hsum : σ.prob (loopHist hStar s_loop m) 0 + σ.prob (loopHist hStar s_loop m) 1 = 1 := by
    simpa [Fin.sum_univ_two] using σ.prob_sum_one (loopHist hStar s_loop m)
  linarith [show (∏ r ∈ Finset.range m, σ.prob (loopHist hStar s_loop r) 0) *
      (σ.prob (loopHist hStar s_loop m) 0 + σ.prob (loopHist hStar s_loop m) 1) =
      ∏ r ∈ Finset.range m, σ.prob (loopHist hStar s_loop r) 0 by rw [hsum, mul_one]]

lemma sum_loopExitProb {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) (N : ℕ) :
    ∑ m ∈ Finset.range N, loopExitProb σ hStar s_loop m =
      1 - loopStayProb σ hStar s_loop N := by
  induction N with
  | zero => simp [loopStayProb]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, loopExitProb_eq_sub]
      ring

lemma hasSum_loopExitProb {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) :
    HasSum (loopExitProb σ hStar s_loop) (1 - loopInfProb σ hStar s_loop) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (loopExitProb_nonneg σ hStar s_loop)]
  simp_rw [sum_loopExitProb]
  exact tendsto_const_nhds.sub (loopStayProb_tendsto σ hStar s_loop)

lemma stratFactor_loopHist {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop : MState Q) :
    ∀ m : ℕ, stratFactor σ (loopHist hStar s_loop m) =
      stratFactor σ hStar * loopStayProb σ hStar s_loop m
  | 0 => by simp [loopHist, loopStayProb]
  | m + 1 => by
      simp only [loopHist, stratFactor, loopStayProb, Finset.prod_range_succ]
      rw [stratFactor_loopHist σ hStar s_loop m, mul_assoc]
      rfl

lemma stratFactor_loopExit {Q : Type} (σ : Strategy (MState Q) Act) {k : ℕ}
    (hStar : Hist (MState Q) Act k) (s_loop s_exit : MState Q) (m : ℕ) :
    stratFactor σ (.snoc (loopHist hStar s_loop m) 1 s_exit) =
      stratFactor σ hStar * loopExitProb σ hStar s_loop m := by
  simp only [stratFactor, stratFactor_loopHist, loopExitProb, mul_assoc]

-- Lemma 4.4(3): Loop-unrolling inequality (both finite-N and infinite-series forms)
lemma lemma_4_4_3_loop_unroll_finite (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (ha : IsActiveHist M hStar)
    {s_loop s_exit : MState M.Q} (hlast : hStar.last = s_loop)
    {ρ : Fin 4 → ℚ} {ℓ : Fin 4}
    (hcl0 : classifyTrans M s_loop 0 = .scale ρ s_loop)
    (hcl1 : classifyTrans M s_loop 1 = .check ℓ s_exit)
    {eStar : Env} (heStar : memdpP M eStar s_loop 0 s_loop = 1) (N : ℕ) :
    subtreeExcess M σ hStar ≤
      (∑ m ∈ Finset.range N,
        (σ.prob (loopHist hStar s_loop m) 1 * histDrift M σ (loopHist hStar s_loop m) 1 +
          subtreeExcess M σ (.snoc (loopHist hStar s_loop m) 1 s_exit))) -
      (1 / 32 : ℝ) * stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
        loopInfProb σ hStar s_loop := by
  have hsl : s_loop.isActive = true := hlast ▸ isActiveHist_last ha
  have hexact : ∀ n : ℕ, subtreeExcess M σ hStar =
      (∑ m ∈ Finset.range n,
        (σ.prob (loopHist hStar s_loop m) 1 * histDrift M σ (loopHist hStar s_loop m) 1 +
          subtreeExcess M σ (.snoc (loopHist hStar s_loop m) 1 s_exit))) +
      subtreeExcess M σ (loopHist hStar s_loop n) := by
    intro n
    induction n with
    | zero => simp [loopHist]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, add_assoc]
        congr 1
        have ha_n : IsActiveHist M (loopHist hStar s_loop n) := loopHist_isActive ha hsl n
        have hl_n : (loopHist hStar s_loop n).last = s_loop := loopHist_last hStar s_loop hlast n
        rw [lemma_4_4_2_subtreeExcess_decomp M σ (loopHist hStar s_loop n) ha_n]
        simp only [Fin.sum_univ_two]
        have hd0 : histDrift M σ (loopHist hStar s_loop n) 0 = 0 :=
          lemma_4_2_drift_scale M σ ha_n 0 (hl_n.symm ▸ hcl0)
        have hs0 := subtreeExcess_action_scale M σ (loopHist hStar s_loop n) ha_n 0
          (show classifyTrans M (loopHist hStar s_loop n).last 0 = .scale ρ s_loop by
            rw [hl_n]; exact hcl0)
        have hs1 := subtreeExcess_action_check M σ (loopHist hStar s_loop n) ha_n 1
          (show classifyTrans M (loopHist hStar s_loop n).last 1 = .check ℓ s_exit by
            rw [hl_n]; exact hcl1)
        rw [hd0, mul_zero, zero_add, hs0, hs1]
        change _ = _ + subtreeExcess M σ (.snoc (loopHist hStar s_loop n) 0 s_loop)
        ring
  rw [hexact N]
  have htail : subtreeExcess M σ (loopHist hStar s_loop N) ≤
      -(1 / 32 : ℝ) * stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
        loopInfProb σ hStar s_loop := by
    have hstep1 : subtreeExcess M σ (loopHist hStar s_loop N) ≤
        -(1 / 2 : ℝ) * P_avg M σ (StayEvent M ∩ Cyl (loopHist hStar s_loop N)) := by
      unfold subtreeExcess
      have hts : ∑' j : ℕ, subtreeStepDrift M σ (loopHist hStar s_loop N) j ≤ 0 :=
        tsum_nonpos (subtreeStepDrift_nonpos M σ _)
      linarith
    have hstep2 : (1 / 16 : ℝ) *
        envProb (memdpOfMinsky M) eStar (.ctrl M.q₀) σ
          (StayEvent M ∩ Cyl (loopHist hStar s_loop N)) ≤
        P_avg M σ (StayEvent M ∩ Cyl (loopHist hStar s_loop N)) := by
      unfold P_avg
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun e : Env =>
          envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ
            (StayEvent M ∩ Cyl (loopHist hStar s_loop N)))
          (fun e _ => envProb_nonneg _ _ _ _ _) (Finset.mem_univ eStar))
        (by norm_num)
    letI : ∀ m, MeasurableSpace (StepSpace (MState M.Q) Act m) := fun _ => ⊤
    let μ := pathMeasure (memdpP M eStar) (memdpP_nonneg M eStar) (memdpP_sum_one M eStar)
      (.ctrl M.q₀) σ
    letI : IsProbabilityMeasure μ :=
      pathMeasure_isProbabilityMeasure (memdpP M eStar) (memdpP_nonneg M eStar)
        (memdpP_sum_one M eStar) (.ctrl M.q₀) σ
    let E_inf : Set (Runs (MState M.Q) Act) := ⋂ r : ℕ, Cyl (loopHist hStar s_loop r)
    have hsub : E_inf ⊆ StayEvent M ∩ Cyl (loopHist hStar s_loop N) := by
      intro ω hω
      simp only [E_inf, Set.mem_iInter] at hω
      refine ⟨fun j => ?_, hω N⟩
      by_cases hj : j ≤ k
      · have h0 : runPrefix ω k = hStar := hω 0
        have hall := (runPrefix_allStates_iff (fun s : MState M.Q => s.isActive = true) ω k).1
          (h0.symm ▸ ha.2)
        exact hall j hj
      · have hge : k ≤ j := by omega
        let m := j - k
        have hkm : k + m = j := by omega
        have hm := hω m
        change runPrefix ω (k + m) = loopHist hStar s_loop m at hm
        have hlast_m : (ω j).1 = (loopHist hStar s_loop m).last := by
          rw [← hkm, ← runPrefix_last, hm]
        rw [hlast_m, loopHist_last hStar s_loop hlast m]
        exact hsl
    have hQ_const : ∀ r : ℕ, envFactor (memdpP M eStar) (loopHist hStar s_loop r) =
        envFactor (memdpP M eStar) hStar := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
          simp only [loopHist, envFactor, loopHist_last hStar s_loop hlast r, heStar,
            Rat.cast_one, mul_one, ih]
    have hcyl_r : ∀ r : ℕ, (μ (Cyl (loopHist hStar s_loop r))).toReal =
        stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
          loopStayProb σ hStar s_loop r := by
      intro r
      change (pathMeasure (memdpP M eStar) (memdpP_nonneg M eStar) (memdpP_sum_one M eStar)
        (.ctrl M.q₀) σ (Cyl (loopHist hStar s_loop r))).toReal = _
      rw [pathMeasure_cyl_toReal]
      have hf : (loopHist hStar s_loop r).first = .ctrl M.q₀ := (loopHist_isActive ha hsl r).1
      rw [if_pos hf, one_mul, stratFactor_loopHist, hQ_const r]
      ring
    have hanti : Antitone (fun r : ℕ => Cyl (loopHist hStar s_loop r)) :=
      antitone_nat_of_succ_le (fun r => cyl_snoc_subset _ 0 s_loop)
    have htE : Tendsto (fun r => μ (Cyl (loopHist hStar s_loop r))) atTop (𝓝 (μ E_inf)) :=
      tendsto_measure_iInter_atTop (fun r => (measurableSet_cyl _).nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩
    have htR : Tendsto (fun r => (μ (Cyl (loopHist hStar s_loop r))).toReal) atTop
        (𝓝 (μ E_inf).toReal) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htE
    have htR' : Tendsto (fun r => (μ (Cyl (loopHist hStar s_loop r))).toReal) atTop
        (𝓝 (stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
          loopInfProb σ hStar s_loop)) := by
      simp_rw [hcyl_r]
      exact Tendsto.const_mul _ (loopStayProb_tendsto σ hStar s_loop)
    have hEinf_eq : (μ E_inf).toReal =
        stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
          loopInfProb σ hStar s_loop :=
      tendsto_nhds_unique htR htR'
    have hmono : (μ E_inf).toReal ≤
        envProb (memdpOfMinsky M) eStar (.ctrl M.q₀) σ
          (StayEvent M ∩ Cyl (loopHist hStar s_loop N)) := by
      change (μ E_inf).toReal ≤ (μ (StayEvent M ∩ Cyl (loopHist hStar s_loop N))).toReal
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    rw [hEinf_eq] at hmono
    linarith
  linarith

theorem lemma_4_4_3_loop_unroll (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (ha : IsActiveHist M hStar)
    {s_loop s_exit : MState M.Q} (hlast : hStar.last = s_loop)
    {ρ : Fin 4 → ℚ} {ℓ : Fin 4}
    (hcl0 : classifyTrans M s_loop 0 = .scale ρ s_loop)
    (hcl1 : classifyTrans M s_loop 1 = .check ℓ s_exit)
    {eStar : Env} (heStar : memdpP M eStar s_loop 0 s_loop = 1) :
    let term : ℕ → ℝ := fun m =>
      σ.prob (loopHist hStar s_loop m) 1 * histDrift M σ (loopHist hStar s_loop m) 1 +
        subtreeExcess M σ (.snoc (loopHist hStar s_loop m) 1 s_exit)
    Summable term ∧
    subtreeExcess M σ hStar ≤
      (∑' m : ℕ, term m) -
      (1 / 32 : ℝ) * stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
        loopInfProb σ hStar s_loop := by
  intro term
  have hsl : s_loop.isActive = true := hlast ▸ isActiveHist_last ha
  have hterm_nonpos : ∀ m : ℕ, term m ≤ 0 := fun m => by
    have ha_m := loopHist_isActive ha hsl m
    have h1 : σ.prob (loopHist hStar s_loop m) 1 * histDrift M σ (loopHist hStar s_loop m) 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (σ.prob_nonneg _ 1) (lemma_4_2_drift_nonpos M σ ha_m 1)
    have h2 : subtreeExcess M σ (.snoc (loopHist hStar s_loop m) 1 s_exit) ≤ 0 :=
      lemma_4_4_1_subtreeExcess_nonpos M σ _
    linarith
  have hfin := lemma_4_4_3_loop_unroll_finite M σ hStar ha hlast hcl0 hcl1 heStar
  have hbdd : ∀ N : ℕ, ∑ m ∈ Finset.range N, -term m ≤
      -subtreeExcess M σ hStar -
        (1 / 32 : ℝ) * stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
          loopInfProb σ hStar s_loop := by
    intro N
    rw [Finset.sum_neg_distrib]
    linarith [hfin N]
  have hsumNeg : Summable (fun m => -term m) :=
    summable_of_sum_range_le (fun m => neg_nonneg.2 (hterm_nonpos m)) hbdd
  have hsum : Summable term := by simpa using hsumNeg.neg
  refine ⟨hsum, ?_⟩
  have ht : Tendsto (fun N => (∑ m ∈ Finset.range N, term m) -
      (1 / 32 : ℝ) * stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
        loopInfProb σ hStar s_loop) atTop
      (𝓝 ((∑' m : ℕ, term m) -
        (1 / 32 : ℝ) * stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
          loopInfProb σ hStar s_loop)) :=
    (hsum.hasSum.tendsto_sum_nat).sub tendsto_const_nhds
  exact ge_of_tendsto ht (Eventually.of_forall hfin)

-- Uniform bound corollary of Lemma 4.4(3) (used directly in backward induction Proposition 6.1)
lemma loop_unroll_uniform_bound (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (hStar : Hist (MState M.Q) Act k) (ha : IsActiveHist M hStar)
    {s_loop s_exit : MState M.Q} (hlast : hStar.last = s_loop)
    {ρ : Fin 4 → ℚ} {ℓ : Fin 4}
    (hcl0 : classifyTrans M s_loop 0 = .scale ρ s_loop)
    (hcl1 : classifyTrans M s_loop 1 = .check ℓ s_exit)
    {eStar : Env} (heStar : memdpP M eStar s_loop 0 s_loop = 1)
    {C : ℝ}
    (hExit : ∀ m : ℕ,
      σ.prob (loopHist hStar s_loop m) 1 * histDrift M σ (loopHist hStar s_loop m) 1 +
        subtreeExcess M σ (.snoc (loopHist hStar s_loop m) 1 s_exit) ≤
      -C * loopExitProb σ hStar s_loop m)
    (hInf : -(1 / 32 : ℝ) * stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
        loopInfProb σ hStar s_loop ≤ -C * loopInfProb σ hStar s_loop) :
    subtreeExcess M σ hStar ≤ -C := by
  have hfin : ∀ N : ℕ, subtreeExcess M σ hStar ≤
      -C * (1 - loopStayProb σ hStar s_loop N + loopInfProb σ hStar s_loop) := by
    intro N
    have h1 := lemma_4_4_3_loop_unroll_finite M σ hStar ha hlast hcl0 hcl1 heStar N
    have h2 : ∑ m ∈ Finset.range N,
        (σ.prob (loopHist hStar s_loop m) 1 * histDrift M σ (loopHist hStar s_loop m) 1 +
          subtreeExcess M σ (.snoc (loopHist hStar s_loop m) 1 s_exit)) ≤
        ∑ m ∈ Finset.range N, -C * loopExitProb σ hStar s_loop m :=
      Finset.sum_le_sum (fun m _ => hExit m)
    rw [← Finset.mul_sum, sum_loopExitProb] at h2
    linarith
  have ht : Tendsto (fun N => -C * (1 - loopStayProb σ hStar s_loop N + loopInfProb σ hStar s_loop))
      atTop (𝓝 (-C)) := by
    have h1 : Tendsto (fun N => 1 - loopStayProb σ hStar s_loop N + loopInfProb σ hStar s_loop)
        atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (loopStayProb_tendsto σ hStar s_loop)).add
        (tendsto_const_nhds (x := loopInfProb σ hStar s_loop))
      simpa using this
    simpa using h1.const_mul (-C)
  exact ge_of_tendsto ht (Eventually.of_forall hfin)

end

end FrontierRL.MEMDPThreshold506

namespace FrontierRL.MEMDPThreshold506

open MeasureTheory Finset Filter
open scoped ENNReal Topology

noncomputable section

-- Section 5: Trace Parameters, Strategy Congruence, and Completeness (Non-Halting => V_uni = 1/2)

-- General helper: state list determines last state
lemma Hist.states_ne_nil {S A : Type} : ∀ {k : ℕ} (h : Hist S A k), h.states ≠ []
  | 0, .nil _ => List.cons_ne_nil _ _
  | _ + 1, .snoc _ _ _ => List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

lemma Hist.getLast_states {S A : Type} :
    ∀ {k : ℕ} (h : Hist S A k), h.states.getLast (Hist.states_ne_nil h) = h.last
  | 0, .nil _ => rfl
  | _ + 1, .snoc h _ s => by
      simp [Hist.states, Hist.last]

lemma Hist.last_eq_of_states_eq {S A : Type} {k : ℕ} {h₁ h₂ : Hist S A k}
    (hst : h₁.states = h₂.states) : h₁.last = h₂.last := by
  rw [← Hist.getLast_states h₁, ← Hist.getLast_states h₂]
  congr 1

-- General helper: reachability probability depends only on strategy values on positive-weight histories
lemma stratFactor_congr_of_envFactor_ne_zero {S A : Type} [Fintype A]
    (P : S → A → S → ℚ) (s_init : S) (σ₁ σ₂ : Strategy S A)
    (hagree : ∀ {k : ℕ} (h : Hist S A k),
      h.first = s_init → envFactor P h ≠ 0 → σ₁.prob h = σ₂.prob h) :
    ∀ {k : ℕ} (h : Hist S A k),
      h.first = s_init → envFactor P h ≠ 0 → stratFactor σ₁ h = stratFactor σ₂ h
  | 0, .nil _, _, _ => rfl
  | _ + 1, .snoc h a s', hf, hne => by
      simp only [Hist.first] at hf
      simp only [envFactor, ne_eq, mul_eq_zero, not_or] at hne
      simp only [stratFactor]
      rw [stratFactor_congr_of_envFactor_ne_zero P s_init σ₁ σ₂ hagree h hf hne.1,
        hagree h hf hne.1]

lemma envProb_reach_congr {S A : Type} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] (P : S → A → S → ℚ)
    (hP_nonneg : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    (s_init target : S) (σ₁ σ₂ : Strategy S A)
    (hagree : ∀ {k : ℕ} (h : Hist S A k),
      h.first = s_init → envFactor P h ≠ 0 → σ₁.prob h = σ₂.prob h) :
    (pathMeasure P hP_nonneg hP_sum s_init σ₁ (ReachEvent target)).toReal =
      (pathMeasure P hP_nonneg hP_sum s_init σ₂ (ReachEvent target)).toReal := by
  have hN : ∀ N : ℕ,
      (pathMeasure P hP_nonneg hP_sum s_init σ₁ (ReachWithin target N)).toReal =
      (pathMeasure P hP_nonneg hP_sum s_init σ₂ (ReachWithin target N)).toReal := by
    intro N
    rw [pathMeasure_reachWithin_toReal, pathMeasure_reachWithin_toReal]
    congr 1; ext h
    split_ifs
    · rw [pathMeasure_cyl_toReal, pathMeasure_cyl_toReal]
      by_cases hf : h.first = s_init
      · by_cases hQ : envFactor P h = 0
        · simp [hQ]
        · rw [stratFactor_congr_of_envFactor_ne_zero P s_init σ₁ σ₂ hagree h hf hQ]
      · simp [hf]
    · rfl
  have ht1 := tendsto_pathMeasure_reachWithin P hP_nonneg hP_sum s_init σ₁ target
  have ht2 := tendsto_pathMeasure_reachWithin P hP_nonneg hP_sum s_init σ₂ target
  simp_rw [hN] at ht1
  exact tendsto_nhds_unique ht1 ht2

-- Positive-weight histories from chkRoot stay inside {chk, top, bot}
lemma envFactor_chk_states (M : MinskyMachine) (e : Env) :
    ∀ {k : ℕ} (h : Hist (MState M.Q) Act k),
      h.first = .chk chkRoot → envFactor (memdpP M e) h ≠ 0 →
        h.last = .top ∨ h.last = .bot ∨ ∃ node, h.last = .chk node
  | 0, .nil s, hf, _ => by
      simp only [Hist.first] at hf; subst hf
      exact Or.inr (Or.inr ⟨chkRoot, rfl⟩)
  | _ + 1, .snoc h a s', hf, hne => by
      simp only [Hist.first] at hf
      simp only [envFactor, ne_eq, mul_eq_zero, not_or] at hne
      rcases envFactor_chk_states M e h hf hne.1 with htop | hbot | ⟨⟨r, w⟩, hchk⟩
      · rw [htop, memdpP_top] at hne
        by_cases hs : s' = .top
        · exact Or.inl hs
        · simp [hs] at hne
      · rw [hbot, memdpP_bot] at hne
        by_cases hs : s' = .bot
        · exact Or.inr (Or.inl hs)
        · simp [hs] at hne
      · rw [hchk] at hne
        simp only [memdpP] at hne
        by_cases hr : r.val < 7
        · rw [dif_pos hr] at hne
          simp only [diracKernel] at hne
          by_cases hs : s' = .chk (treeChild r hr w a)
          · exact Or.inr (Or.inr ⟨treeChild r hr w a, hs⟩)
          · simp [hs] at hne
        · rw [dif_neg hr] at hne
          simp only [betKernel] at hne
          by_cases hs1 : s' = .top
          · exact Or.inl hs1
          · by_cases hs2 : s' = .bot
            · exact Or.inr (Or.inl hs2)
            · simp [hs1, hs2] at hne

-- Positive-weight histories from ctrl q₀ stay inside S_mach
lemma envFactor_mach_last (M : MinskyMachine) (e : Env) :
    ∀ {k : ℕ} (h : Hist (MState M.Q) Act k),
      h.first = .ctrl M.q₀ → envFactor (memdpP M e) h ≠ 0 → h.last.isMach = true
  | 0, .nil s, hf, _ => by
      simp only [Hist.first] at hf; subst hf; rfl
  | _ + 1, .snoc h a s', hf, hne => by
      simp only [Hist.first] at hf
      simp only [envFactor, ne_eq, mul_eq_zero, not_or] at hne
      have hlastM := envFactor_mach_last M e h hf hne.1
      by_contra hnm
      have hfalse : s'.isMach = false := Bool.eq_false_iff.2 hnm
      have h0 := memdpP_zero_of_isMach_not_isMach M e hlastM hfalse a
      exact hne.2 (by exact_mod_cast h0)

-- Shared helper: κ and vVec along loopHist
lemma kappa_loopHist (M : MinskyMachine) {k : ℕ} (hStar : Hist (MState M.Q) Act k)
    {s_loop : MState M.Q} (hlast : hStar.last = s_loop)
    {ρ : Fin 4 → ℚ} (hcl0 : classifyTrans M s_loop 0 = .scale ρ s_loop) :
    ∀ m : ℕ, kappa M (loopHist hStar s_loop m) = kappa M hStar
  | 0 => rfl
  | m + 1 => by
      simp only [loopHist, kappa, loopHist_last hStar s_loop hlast m, hcl0, ↓reduceIte]
      exact kappa_loopHist M hStar hlast hcl0 m

lemma vVec_loopHist (M : MinskyMachine) {k : ℕ} (hStar : Hist (MState M.Q) Act k)
    {s_loop : MState M.Q} (hlast : hStar.last = s_loop)
    {ρ : Fin 4 → ℚ} (hcl0 : classifyTrans M s_loop 0 = .scale ρ s_loop) :
    ∀ (m : ℕ) (i : Fin 4), vVec M (loopHist hStar s_loop m) i = (ρ i) ^ m * vVec M hStar i
  | 0, i => by simp [loopHist]
  | m + 1, i => by
      simp only [loopHist, vVec, loopHist_last hStar s_loop hlast m, hcl0, ↓reduceIte]
      rw [vVec_loopHist M hStar hlast hcl0 m i, pow_succ']
      ring

-- Exact rational trace parameters (κ_t, v^(t)) along the Minsky execution
def kappaTrace (M : MinskyMachine) : ℕ → ℚ
  | 0 => 1
  | t + 1 =>
      if (M.run t).q = M.qHalt then kappaTrace M t
      else match M.inst (M.run t).q with
        | .inc _ _ => kappaTrace M t
        | .dec c _ _ =>
            if (M.run t).c c = 0 then (1 / 2 : ℚ) * kappaTrace M t
            else (1 / 4 : ℚ) * kappaTrace M t

def vTrace (M : MinskyMachine) : ℕ → Fin 4 → ℚ
  | 0 => fun _ => 1
  | t + 1 =>
      if (M.run t).q = M.qHalt then vTrace M t
      else match M.inst (M.run t).q with
        | .inc c _ => fun i => rhoInc c i * vTrace M t i
        | .dec c _ _ =>
            if (M.run t).c c = 0 then vTrace M t
            else
              let d := (M.run t).c c - 1
              fun i => rhoDec c i * (rhoStep1 c i) ^ d * (rhoStep2 c i) ^ d * vTrace M t i

lemma trace_inv (M : MinskyMachine) :
    ∀ t : ℕ, (∀ r < t, (M.run r).q ≠ M.qHalt) →
      0 < kappaTrace M t ∧
      0 < vTrace M t 0 ∧
      (∀ c : Fin 2, vTrace M t (counterIdx c) = (2 : ℚ) ^ ((M.run t).c c) * vTrace M t 0) ∧
      vTrace M t 3 = vTrace M t 0
  | 0, _ => by
      refine ⟨by norm_num [kappaTrace], by norm_num [vTrace], fun c => ?_, rfl⟩
      simp [vTrace, MinskyMachine.run_zero, MinskyMachine.initConfig]
  | t + 1, hne => by
      obtain ⟨hκ, hv0, hvc, hv3⟩ := trace_inv M t (fun r hr => hne r (Nat.lt_succ_of_lt hr))
      have hqt : (M.run t).q ≠ M.qHalt := hne t (Nat.lt_succ_self t)
      cases hinst : M.inst (M.run t).q with
      | inc c q' =>
          have hrun : M.run (t + 1) = ⟨q', Function.update (M.run t).c c ((M.run t).c c + 1)⟩ := by
            rw [MinskyMachine.run_succ, MinskyMachine.step, if_neg hqt, hinst]
          have hκ1 : kappaTrace M (t + 1) = kappaTrace M t := by
            simp [kappaTrace, hqt, hinst]
          have hv1 : ∀ i, vTrace M (t + 1) i = rhoInc c i * vTrace M t i := fun i => by
            simp [vTrace, hqt, hinst]
          have hv1_0 : vTrace M (t + 1) 0 = (1 / 4 : ℚ) * vTrace M t 0 := by
            rw [hv1 0]; simp [rhoInc, (counterIdx_ne_zero c).symm]
          refine ⟨hκ1 ▸ hκ, by rw [hv1_0]; linarith, fun c' => ?_, ?_⟩
          · rw [hrun, hv1 (counterIdx c'), hv1_0]
            by_cases hcc : c' = c
            · subst hcc
              simp only [Function.update_self, rhoInc, ↓reduceIte, hvc c', pow_succ']
              ring
            · have hneIdx : counterIdx c' ≠ counterIdx c := by
                fin_cases c <;> fin_cases c' <;> simp_all [counterIdx]
              simp only [Function.update_of_ne hcc, rhoInc, hneIdx, ↓reduceIte, hvc c']
              ring
          · rw [hv1 3, hv1_0, hv3]
            simp [rhoInc, (counterIdx_ne_three c).symm]
      | dec c qz qp =>
          by_cases hc0 : (M.run t).c c = 0
          · have hrun : M.run (t + 1) = ⟨qz, (M.run t).c⟩ := by
              simp [MinskyMachine.run_succ, MinskyMachine.step, hqt, hinst, hc0]
            have hκ1 : kappaTrace M (t + 1) = (1 / 2 : ℚ) * kappaTrace M t := by
              simp [kappaTrace, hqt, hinst, hc0]
            have hv1 : vTrace M (t + 1) = vTrace M t := by
              simp [vTrace, hqt, hinst, hc0]
            refine ⟨by rw [hκ1]; linarith, by rw [hv1]; exact hv0, fun c' => ?_, by rw [hv1]; exact hv3⟩
            rw [hrun, hv1]
            exact hvc c'
          · let d := (M.run t).c c - 1
            have hcd : (M.run t).c c = d + 1 := by omega
            have hrun : M.run (t + 1) = ⟨qp, Function.update (M.run t).c c d⟩ := by
              simp [MinskyMachine.run_succ, MinskyMachine.step, hqt, hinst, hc0, d]
            have hκ1 : kappaTrace M (t + 1) = (1 / 4 : ℚ) * kappaTrace M t := by
              simp [kappaTrace, hqt, hinst, hc0]
            have hv1 : ∀ i, vTrace M (t + 1) i =
                rhoDec c i * (rhoStep1 c i) ^ d * (rhoStep2 c i) ^ d * vTrace M t i := fun i => by
              simp [vTrace, hqt, hinst, hc0, d]
            have hv1_0 : vTrace M (t + 1) 0 = (1 / 2 : ℚ) ^ (d + 1) * vTrace M t 0 := by
              rw [hv1 0]
              have h0c : (0 : Fin 4) ≠ counterIdx c := (counterIdx_ne_zero c).symm
              have h03 : (0 : Fin 4) ≠ 3 := by decide
              simp only [rhoDec, rhoStep1, rhoStep2, h0c, h03, or_self, ↓reduceIte, one_pow,
                mul_one, pow_succ']
            have hpow_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ (d + 1) := by positivity
            refine ⟨by rw [hκ1]; linarith, by rw [hv1_0]; exact mul_pos hpow_pos hv0, fun c' => ?_, ?_⟩
            · rw [hrun, hv1 (counterIdx c'), hv1_0]
              by_cases hcc : c' = c
              · subst hcc
                simp only [Function.update_self, rhoDec, rhoStep1, rhoStep2, true_or, ↓reduceIte,
                  one_pow, mul_one, hvc c', hcd]
                have h2half : ((1 / 2 : ℚ) ^ d) * ((2 : ℚ) ^ (d + 1)) = 2 := by
                  rw [pow_succ, ← mul_assoc, ← mul_pow]
                  norm_num
                have h2half' : ((2 : ℚ) ^ d) * ((1 / 2 : ℚ) ^ (d + 1)) = 1 / 2 := by
                  rw [pow_succ, ← mul_assoc, ← mul_pow]
                  norm_num
                calc (1 / 4 : ℚ) * (1 / 2 : ℚ) ^ d * ((2 : ℚ) ^ (d + 1) * vTrace M t 0)
                    = (1 / 4 : ℚ) * (((1 / 2 : ℚ) ^ d) * ((2 : ℚ) ^ (d + 1))) * vTrace M t 0 := by ring
                  _ = (1 / 2 : ℚ) * vTrace M t 0 := by rw [h2half]; ring
                  _ = ((2 : ℚ) ^ d * (1 / 2 : ℚ) ^ (d + 1)) * vTrace M t 0 := by rw [h2half']
                  _ = (2 : ℚ) ^ d * ((1 / 2 : ℚ) ^ (d + 1) * vTrace M t 0) := by ring
              · have hneIdx : counterIdx c' ≠ counterIdx c := by
                  fin_cases c <;> fin_cases c' <;> simp_all [counterIdx]
                have hne3 : counterIdx c' ≠ 3 := counterIdx_ne_three c'
                simp only [Function.update_of_ne hcc, rhoDec, rhoStep1, rhoStep2, hneIdx, hne3,
                  or_self, ↓reduceIte, one_pow, mul_one, hvc c', pow_succ']
                ring
            · rw [hv1 3, hv1_0, hv3]
              have h3c : (3 : Fin 4) ≠ counterIdx c := (counterIdx_ne_three c).symm
              simp only [rhoDec, rhoStep1, rhoStep2, h3c, or_true, ↓reduceIte, one_pow, mul_one,
                pow_succ']

-- Honest micro-step decomposition for completeness (¬ M.Halts)
def macroStepLen (M : MinskyMachine) (t : ℕ) : ℕ :=
  match M.inst (M.run t).q with
  | .inc _ _ => 1
  | .dec c _ _ => if (M.run t).c c = 0 then 1 else 2 * ((M.run t).c c - 1) + 3

lemma macroStepLen_pos (M : MinskyMachine) (t : ℕ) : 1 ≤ macroStepLen M t := by
  unfold macroStepLen
  cases M.inst (M.run t).q with
  | inc _ _ => exact le_rfl
  | dec c _ _ => dsimp only; split_ifs <;> omega

def macroTime (M : MinskyMachine) : ℕ → ℕ
  | 0 => 0
  | t + 1 => macroTime M t + macroStepLen M t

def locateMacro (M : MinskyMachine) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
      let p := locateMacro M k
      if p.2 + 1 < macroStepLen M p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

lemma locateMacro_spec (M : MinskyMachine) :
    ∀ k : ℕ, (locateMacro M k).2 < macroStepLen M (locateMacro M k).1 ∧
      macroTime M (locateMacro M k).1 + (locateMacro M k).2 = k
  | 0 => ⟨by have := macroStepLen_pos M 0; dsimp [locateMacro]; omega, rfl⟩
  | k + 1 => by
      obtain ⟨hlt, heq⟩ := locateMacro_spec M k
      simp only [locateMacro]
      split_ifs with h
      · exact ⟨h, by dsimp only; omega⟩
      · have hpos := macroStepLen_pos M ((locateMacro M k).1 + 1)
        exact ⟨by dsimp only; omega, by dsimp only [macroTime]; omega⟩

lemma locateMacro_eq (M : MinskyMachine) (t off : ℕ) (hoff : off < macroStepLen M t) :
    locateMacro M (macroTime M t + off) = (t, off) := by
  induction off with
  | zero =>
      simp only [Nat.add_zero]
      induction t with
      | zero => rfl
      | succ t ih =>
          have hlen := macroStepLen_pos M t
          have hprev : locateMacro M (macroTime M t + (macroStepLen M t - 1)) =
              (t, macroStepLen M t - 1) := by
            clear ih
            have hstep : ∀ j < macroStepLen M t, locateMacro M (macroTime M t + j) = (t, j) := by
              intro j
              induction j with
              | zero =>
                  intro _
                  have hbase : locateMacro M (macroTime M t) = (t, 0) := by
                    have huniq : ∀ k, (locateMacro M k).1 = t ∧ (locateMacro M k).2 = 0 ↔
                        k = macroTime M t := by
                      intro k
                      obtain ⟨hlt', heq'⟩ := locateMacro_spec M k
                      constructor
                      · rintro ⟨h1, h2⟩; rw [← heq', h1, h2, Nat.add_zero]
                      · intro hk
                        subst hk
                        have hmono : ∀ a b, a < b → macroTime M a < macroTime M b := by
                          intro a b hab
                          induction b with
                          | zero => omega
                          | succ b ihb =>
                              have hltb : macroTime M b < macroTime M (b + 1) := by
                                simp only [macroTime]; have := macroStepLen_pos M b; omega
                              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hab) with h | rfl
                              · exact (ihb h).trans hltb
                              · exact hltb
                        have h1 : (locateMacro M (macroTime M t)).1 = t := by
                          by_contra hne
                          rcases lt_or_gt_of_ne hne with hlt1 | hgt1
                          · have : macroTime M ((locateMacro M (macroTime M t)).1 + 1) ≤ macroTime M t := by
                              by_cases he : (locateMacro M (macroTime M t)).1 + 1 = t
                              · rw [he]
                              · exact le_of_lt (hmono _ _ (by omega))
                            simp only [macroTime] at this
                            omega
                          · have := hmono _ _ hgt1
                            omega
                        exact ⟨h1, by rw [h1] at heq'; omega⟩
                    exact Prod.ext ((huniq _).2 rfl).1 ((huniq _).2 rfl).2
                  simpa using hbase
              | succ j ihj =>
                  intro hj
                  have hj' : j < macroStepLen M t := by omega
                  have h1 := ihj hj'
                  have hadd : macroTime M t + (j + 1) = (macroTime M t + j) + 1 := by omega
                  rw [hadd]
                  simp only [locateMacro, h1, hj, ↓reduceIte]
            exact hstep (macroStepLen M t - 1) (by omega)
          have heq : macroTime M (t + 1) = macroTime M t + (macroStepLen M t - 1) + 1 := by
            simp only [macroTime]; omega
          rw [heq]
          simp only [locateMacro, hprev]
          have hnot : ¬ (macroStepLen M t - 1 + 1 < macroStepLen M t) := by omega
          rw [if_neg hnot]
  | succ off ih =>
      have h1 := ih (by omega)
      have hadd : macroTime M t + (off + 1) = (macroTime M t + off) + 1 := by omega
      rw [hadd]
      simp only [locateMacro, h1, hoff, ↓reduceIte]

def honestStateAt (M : MinskyMachine) (t off : ℕ) : MState M.Q :=
  match M.inst (M.run t).q with
  | .inc _ _ => .ctrl (M.run t).q
  | .dec c _ _ =>
      if (M.run t).c c = 0 then .ctrl (M.run t).q
      else
        let d := (M.run t).c c - 1
        if off = 0 then .ctrl (M.run t).q
        else if off ≤ d + 1 then .loop1 (M.run t).q
        else .loop2 (M.run t).q

def honestActAt (M : MinskyMachine) (t off : ℕ) : Act :=
  match M.inst (M.run t).q with
  | .inc _ _ => 0
  | .dec c _ _ =>
      if (M.run t).c c = 0 then 0
      else
        let d := (M.run t).c c - 1
        if off = 0 then 1
        else if off ≤ d then 0
        else if off = d + 1 then 1
        else if off ≤ 2 * d + 1 then 0
        else 1

def honestState (M : MinskyMachine) (k : ℕ) : MState M.Q :=
  honestStateAt M (locateMacro M k).1 (locateMacro M k).2

def honestAct (M : MinskyMachine) (k : ℕ) : Act :=
  honestActAt M (locateMacro M k).1 (locateMacro M k).2

lemma honestState_isActive (M : MinskyMachine) (k : ℕ) : (honestState M k).isActive = true := by
  unfold honestState honestStateAt
  cases M.inst (M.run (locateMacro M k).1).q with
  | inc _ _ => rfl
  | dec _ _ _ => dsimp only; split_ifs <;> rfl

lemma honestState_macroTime (M : MinskyMachine) (t : ℕ) :
    honestState M (macroTime M t) = .ctrl (M.run t).q := by
  unfold honestState
  have h := locateMacro_eq M t 0 (macroStepLen_pos M t)
  simp only [Nat.add_zero] at h
  rw [h]
  unfold honestStateAt
  cases M.inst (M.run t).q with
  | inc _ _ => rfl
  | dec c _ _ =>
      dsimp only
      by_cases hc : (M.run t).c c = 0 <;> simp [hc]

def honestHist (M : MinskyMachine) : (k : ℕ) → Hist (MState M.Q) Act k
  | 0 => .nil (.ctrl M.q₀)
  | k + 1 => .snoc (honestHist M k) (honestAct M k) (honestState M (k + 1))

lemma honestHist_last (M : MinskyMachine) : ∀ k : ℕ, (honestHist M k).last = honestState M k
  | 0 => by
      change .ctrl M.q₀ = honestState M (macroTime M 0)
      rw [honestState_macroTime, MinskyMachine.run_zero]
      rfl
  | _ + 1 => rfl

lemma honestHist_isActive (M : MinskyMachine) : ∀ k : ℕ, IsActiveHist M (honestHist M k)
  | 0 => isActiveHist_nil M
  | k + 1 => (isActiveHist_snoc_iff _ _ _).2 ⟨honestHist_isActive M k, honestState_isActive M (k + 1)⟩

-- State-history-only deterministic honest strategy on S_mach
def honestStrat (M : MinskyMachine) : Strategy (MState M.Q) Act where
  prob {k} h a :=
    if h.states = (honestHist M k).states then
      if a = honestAct M k then 1 else 0
    else
      if a = 0 then 1 else 0
  prob_nonneg _ _ := by split_ifs <;> norm_num
  prob_sum_one _ := by split_ifs <;> simp

lemma honestStrat_isStateHistoryOnly (M : MinskyMachine) :
    (honestStrat M).IsStateHistoryOnly := by
  intro k h₁ h₂ hst
  funext a
  simp [honestStrat, hst]

lemma stratFactor_honestHist (M : MinskyMachine) :
    ∀ k : ℕ, stratFactor (honestStrat M) (honestHist M k) = 1
  | 0 => rfl
  | k + 1 => by
      simp only [honestHist, stratFactor, honestStrat, ↓reduceIte, mul_one]
      exact stratFactor_honestHist M k

-- Every honest step transitions to a unique active successor honestState M (k + 1)
lemma honestStep_unique_succ (M : MinskyMachine) (hnh : ¬ M.Halts) (k : ℕ) :
    ∀ s' : MState M.Q, s'.isActive = true → s' ≠ honestState M (k + 1) →
      ∀ e : Env, memdpP M e (honestState M k) (honestAct M k) s' = 0 := by
  obtain ⟨hlt, heq⟩ := locateMacro_spec M k
  set t := (locateMacro M k).1
  set off := (locateMacro M k).2
  have hqt : (M.run t).q ≠ M.qHalt := fun h => hnh ⟨t, h⟩
  have hloc_k : locateMacro M k = (t, off) := Prod.ext rfl rfl
  have hk_eq : k = macroTime M t + off := heq.symm
  have hnext_st : ∀ s' : MState M.Q, s'.isActive = true → s' ≠ honestState M (k + 1) →
      ∀ e : Env, memdpP M e (honestStateAt M t off) (honestActAt M t off) s' = 0 := by
    intro s' hs' hne e
    have hnt := MState.ne_top_of_isActive hs'
    have hnb := MState.ne_bot_of_isActive hs'
    cases hinst : M.inst (M.run t).q with
    | inc c q' =>
        have hlen : macroStepLen M t = 1 := by simp [macroStepLen, hinst]
        have hoff0 : off = 0 := by omega
        have hk1 : k + 1 = macroTime M (t + 1) := by simp [macroTime, hlen]; omega
        have hhs1 : honestState M (k + 1) = .ctrl q' := by
          simp [hk1, honestState_macroTime, MinskyMachine.run_succ, MinskyMachine.step, hqt, hinst]
        rw [hhs1] at hne
        simp [honestStateAt, hinst, memdpP, hqt, scaleKernel, hne, hnt, hnb]
    | dec c qz qp =>
        by_cases hc0 : (M.run t).c c = 0
        · have hlen : macroStepLen M t = 1 := by simp [macroStepLen, hinst, hc0]
          have hoff0 : off = 0 := by omega
          have hk1 : k + 1 = macroTime M (t + 1) := by simp [macroTime, hlen]; omega
          have hhs1 : honestState M (k + 1) = .ctrl qz := by
            simp [hk1, honestState_macroTime, MinskyMachine.run_succ, MinskyMachine.step,
              hqt, hinst, hc0]
          rw [hhs1] at hne
          simp [honestStateAt, honestActAt, hinst, hc0, memdpP, hqt, checkKernel, hne, hnt, hnb]
        · set d := (M.run t).c c - 1
          have hlen : macroStepLen M t = 2 * d + 3 := by simp [macroStepLen, hinst, hc0, d]
          by_cases h0 : off = 0
          · have hk1 : k + 1 = macroTime M t + 1 := by omega
            have hhs1 : honestState M (k + 1) = .loop1 (M.run t).q := by
              unfold honestState
              rw [hk1, locateMacro_eq M t 1 (by omega)]
              simp [honestStateAt, hinst, hc0]
            rw [hhs1] at hne
            simp [honestStateAt, honestActAt, hinst, hc0, h0, memdpP, hqt, scaleKernel, hne, hnt, hnb]
          · by_cases h1 : off ≤ d
            · have hk1 : k + 1 = macroTime M t + (off + 1) := by omega
              have hhs1 : honestState M (k + 1) = .loop1 (M.run t).q := by
                unfold honestState
                rw [hk1, locateMacro_eq M t (off + 1) (by omega)]
                have hle' : off + 1 ≤ d + 1 := by omega
                simp [honestStateAt, hinst, hc0, d, hle']
              rw [hhs1] at hne
              have hle1 : off ≤ d + 1 := by omega
              simp [honestStateAt, honestActAt, hinst, hc0, d, h0, h1, hle1, memdpP, hqt,
                scaleKernel, hne, hnt, hnb]
            · by_cases h2 : off = d + 1
              · have hk1 : k + 1 = macroTime M t + (d + 2) := by omega
                have hhs1 : honestState M (k + 1) = .loop2 (M.run t).q := by
                  unfold honestState
                  rw [hk1, locateMacro_eq M t (d + 2) (by omega)]
                  have hnot : ¬ (d + 2 ≤ d + 1) := by omega
                  simp [honestStateAt, hinst, hc0, d, hnot]
                rw [hhs1] at hne
                simp [honestStateAt, honestActAt, hinst, hc0, d, h2, memdpP,
                  hqt, checkKernel, hne, hnt, hnb]
              · by_cases h3 : off ≤ 2 * d + 1
                · have hk1 : k + 1 = macroTime M t + (off + 1) := by omega
                  have hhs1 : honestState M (k + 1) = .loop2 (M.run t).q := by
                    unfold honestState
                    rw [hk1, locateMacro_eq M t (off + 1) (by omega)]
                    have hnot : ¬ (off + 1 ≤ d + 1) := by omega
                    simp [honestStateAt, hinst, hc0, d, hnot]
                  rw [hhs1] at hne
                  have hnot1 : ¬ (off ≤ d) := by omega
                  have hnot2 : ¬ (off ≤ d + 1) := by omega
                  simp [honestStateAt, honestActAt, hinst, hc0, d, h0, hnot1, h2, h3, hnot2,
                    memdpP, hqt, scaleKernel, hne, hnt, hnb]
                · have h4 : off = 2 * d + 2 := by omega
                  have hk1 : k + 1 = macroTime M (t + 1) := by simp [macroTime, hlen]; omega
                  have hhs1 : honestState M (k + 1) = .ctrl qp := by
                    simp [hk1, honestState_macroTime, MinskyMachine.run_succ, MinskyMachine.step,
                      hqt, hinst, hc0]
                  rw [hhs1] at hne
                  have hnot1 : ¬ (off ≤ d) := by omega
                  have hnot2 : ¬ (off ≤ d + 1) := by omega
                  simp [honestStateAt, honestActAt, hinst, hc0, d, h0, hnot1, h2, h3, hnot2,
                    memdpP, hqt, checkKernel, hne, hnt, hnb]
  simpa [honestState, honestAct, hloc_k] using hnext_st

-- Any active history ≠ honestHist M k has zero weight under honestStrat M
lemma honestStrat_active_unique (M : MinskyMachine) (hnh : ¬ M.Halts) :
    ∀ {k : ℕ} (h : Hist (MState M.Q) Act k), IsActiveHist M h → h ≠ honestHist M k →
      ∀ e : Env, stratFactor (honestStrat M) h * envFactor (memdpP M e) h = 0
  | 0, .nil s, ha, hne, _ => by
      exfalso; apply hne
      have hs : s = .ctrl M.q₀ := ha.1
      rw [hs]; rfl
  | k + 1, .snoc h a s', ha, hne, e => by
      obtain ⟨hah, hs'⟩ := (isActiveHist_snoc_iff h a s').1 ha
      simp only [stratFactor, envFactor]
      by_cases hh : h = honestHist M k
      · subst hh
        by_cases ha_eq : a = honestAct M k
        · subst ha_eq
          have hs_ne : s' ≠ honestState M (k + 1) := fun hs => hne (by rw [hs]; rfl)
          have hP0 := honestStep_unique_succ M hnh k s' hs' hs_ne e
          rw [honestHist_last]
          simp [hP0]
        · have hprob0 : (honestStrat M).prob (honestHist M k) a = 0 := by
            simp [honestStrat, ha_eq]
          simp [hprob0]
      · have ih := honestStrat_active_unique M hnh h hah hh e
        calc stratFactor (honestStrat M) h * (honestStrat M).prob h a *
              (envFactor (memdpP M e) h * (memdpP M e h.last a s' : ℝ))
            = (stratFactor (honestStrat M) h * envFactor (memdpP M e) h) *
                ((honestStrat M).prob h a * (memdpP M e h.last a s' : ℝ)) := by ring
          _ = 0 := by rw [ih, zero_mul]

private lemma honest_dec_pos_step (M : MinskyMachine) {t : ℕ} {c : Fin 2} {qz qp : M.Q}
    (hqt : (M.run t).q ≠ M.qHalt) (hinst : M.inst (M.run t).q = .dec c qz qp)
    (hc0 : (M.run t).c c ≠ 0)
    (hKt : kappa M (honestHist M (macroTime M t)) = kappaTrace M t)
    (hVt : vVec M (honestHist M (macroTime M t)) = vTrace M t) :
    let d := (M.run t).c c - 1
    (∀ i, vVec M (honestHist M (macroTime M t + (d + 1))) i =
        (rhoStep1 c i) ^ d * rhoDec c i * vTrace M t i) ∧
    kappa M (honestHist M (macroTime M (t + 1))) = kappaTrace M (t + 1) ∧
    vVec M (honestHist M (macroTime M (t + 1))) = vTrace M (t + 1) := by
  set d := (M.run t).c c - 1
  set base := macroTime M t
  have hlen : macroStepLen M t = 2 * d + 3 := by simp [macroStepLen, hinst, hc0, d]
  have hmt : macroTime M (t + 1) = base + (2 * d + 3) := by simp [macroTime, hlen, base]
  have hloc0 : locateMacro M base = (t, 0) := by
    simpa [base] using locateMacro_eq M t 0 (macroStepLen_pos M t)
  have hact0 : honestAct M base = 1 := by simp [honestAct, hloc0, honestActAt, hinst, hc0]
  have hst1 : honestState M (base + 1) = .loop1 (M.run t).q := by
    unfold honestState; rw [locateMacro_eq M t 1 (by omega)]; simp [honestStateAt, hinst, hc0]
  have hcl0 : classifyTrans M (honestHist M base).last (honestAct M base) =
      .scale (rhoDec c) (.loop1 (M.run t).q) := by
    rw [honestHist_last, honestState_macroTime, hact0]; simp [classifyTrans, hqt, hinst]
  have hK1 : kappa M (honestHist M (base + 1)) = kappaTrace M t := by
    simp only [honestHist, kappa, hcl0, hst1, ↓reduceIte, hKt]
  have hV1 : ∀ i, vVec M (honestHist M (base + 1)) i = rhoDec c i * vTrace M t i := fun i => by
    simp only [honestHist, vVec, hcl0, hst1, ↓reduceIte, hVt]
  have hP1 : ∀ m ≤ d, kappa M (honestHist M (base + 1 + m)) = kappaTrace M t ∧
      ∀ i, vVec M (honestHist M (base + 1 + m)) i =
        (rhoStep1 c i) ^ m * rhoDec c i * vTrace M t i := by
    intro m hm
    induction m with
    | zero => exact ⟨hK1, fun i => by simp [hV1 i]⟩
    | succ m ihm =>
      obtain ⟨ihKm, ihVm⟩ := ihm (by omega)
      have hkm : base + 1 + (m + 1) = (base + 1 + m) + 1 := by omega
      have hloc_m : locateMacro M (base + 1 + m) = (t, 1 + m) := by
        have : base + 1 + m = base + (1 + m) := by omega
        rw [this]; exact locateMacro_eq M t (1 + m) (by omega)
      have hstm : honestState M (base + 1 + m) = .loop1 (M.run t).q := by
        unfold honestState; rw [hloc_m]
        have hle : 1 + m ≤ d + 1 := by omega
        simp [honestStateAt, hinst, hc0, d, hle]
      have hactm : honestAct M (base + 1 + m) = 0 := by
        unfold honestAct; rw [hloc_m]
        have hle : 1 + m ≤ d := by omega
        simp [honestActAt, hinst, hc0, d, hle]
      have hstm1 : honestState M ((base + 1 + m) + 1) = .loop1 (M.run t).q := by
        unfold honestState
        have : (base + 1 + m) + 1 = base + (2 + m) := by omega
        rw [this, locateMacro_eq M t (2 + m) (by omega)]
        have hle : 2 + m ≤ d + 1 := by omega
        simp [honestStateAt, hinst, hc0, d, hle]
      have hclm : classifyTrans M (honestHist M (base + 1 + m)).last
          (honestAct M (base + 1 + m)) = .scale (rhoStep1 c) (.loop1 (M.run t).q) := by
        rw [honestHist_last, hstm, hactm]; simp [classifyTrans, hqt, hinst]
      rw [hkm]
      refine ⟨by simp only [honestHist, kappa, hclm, hstm1, ↓reduceIte, ihKm], fun i => ?_⟩
      simp only [honestHist, vVec, hclm, hstm1, ↓reduceIte, ihVm i, pow_succ']; ring
  obtain ⟨hKd1, hVd1⟩ := hP1 d le_rfl
  have hloc_ex1 : locateMacro M (base + 1 + d) = (t, d + 1) := by
    have : base + 1 + d = base + (d + 1) := by omega
    rw [this]; exact locateMacro_eq M t (d + 1) (by omega)
  have hst_ex1 : honestState M (base + 1 + d) = .loop1 (M.run t).q := by
    unfold honestState; rw [hloc_ex1]; simp [honestStateAt, hinst, hc0, d]
  have hact_ex1 : honestAct M (base + 1 + d) = 1 := by
    unfold honestAct; rw [hloc_ex1]
    have hnot : ¬ (d + 1 ≤ d) := by omega
    simp [honestActAt, hinst, hc0, d, hnot]
  have hst_p2 : honestState M ((base + 1 + d) + 1) = .loop2 (M.run t).q := by
    unfold honestState
    have : (base + 1 + d) + 1 = base + (d + 2) := by omega
    rw [this, locateMacro_eq M t (d + 2) (by omega)]
    have hnot : ¬ (d + 2 ≤ d + 1) := by omega
    simp [honestStateAt, hinst, hc0, d, hnot]
  have hcl_ex1 : classifyTrans M (honestHist M (base + 1 + d)).last
      (honestAct M (base + 1 + d)) = .check (counterIdx c) (.loop2 (M.run t).q) := by
    rw [honestHist_last, hst_ex1, hact_ex1]; simp [classifyTrans, hqt, hinst]
  have hK2 : kappa M (honestHist M (base + (d + 2))) = (1 / 2 : ℚ) * kappaTrace M t := by
    have heq2 : base + (d + 2) = (base + 1 + d) + 1 := by omega
    rw [heq2]; simp only [honestHist, kappa, hcl_ex1, hst_p2, ↓reduceIte, hKd1]
  have hV2 : ∀ i, vVec M (honestHist M (base + (d + 2))) i =
      (rhoStep1 c i) ^ d * rhoDec c i * vTrace M t i := fun i => by
    have heq2 : base + (d + 2) = (base + 1 + d) + 1 := by omega
    rw [heq2]; simp only [honestHist, vVec, hcl_ex1, hVd1 i]
  have hP2 : ∀ m ≤ d, kappa M (honestHist M (base + (d + 2) + m)) =
      (1 / 2 : ℚ) * kappaTrace M t ∧
      ∀ i, vVec M (honestHist M (base + (d + 2) + m)) i =
        (rhoStep2 c i) ^ m * (rhoStep1 c i) ^ d * rhoDec c i * vTrace M t i := by
    intro m hm
    induction m with
    | zero => exact ⟨hK2, fun i => by simp [hV2 i]⟩
    | succ m ihm =>
      obtain ⟨ihKm, ihVm⟩ := ihm (by omega)
      have hkm : base + (d + 2) + (m + 1) = (base + (d + 2) + m) + 1 := by omega
      have hloc_m : locateMacro M (base + (d + 2) + m) = (t, d + 2 + m) := by
        have : base + (d + 2) + m = base + (d + 2 + m) := by omega
        rw [this]; exact locateMacro_eq M t (d + 2 + m) (by omega)
      have hstm : honestState M (base + (d + 2) + m) = .loop2 (M.run t).q := by
        unfold honestState; rw [hloc_m]
        have hnot : ¬ (d + 2 + m ≤ d + 1) := by omega
        simp [honestStateAt, hinst, hc0, d, hnot]
      have hactm : honestAct M (base + (d + 2) + m) = 0 := by
        unfold honestAct; rw [hloc_m]
        have hnot1 : ¬ (d + 2 + m ≤ d) := by omega
        have hne1 : d + 2 + m ≠ d + 1 := by omega
        have hle2 : d + 2 + m ≤ 2 * d + 1 := by omega
        simp [honestActAt, hinst, hc0, d, hnot1, hne1, hle2]
      have hstm1 : honestState M ((base + (d + 2) + m) + 1) = .loop2 (M.run t).q := by
        unfold honestState
        have : (base + (d + 2) + m) + 1 = base + (d + 3 + m) := by omega
        rw [this, locateMacro_eq M t (d + 3 + m) (by omega)]
        have hnot : ¬ (d + 3 + m ≤ d + 1) := by omega
        simp [honestStateAt, hinst, hc0, d, hnot]
      have hclm : classifyTrans M (honestHist M (base + (d + 2) + m)).last
          (honestAct M (base + (d + 2) + m)) = .scale (rhoStep2 c) (.loop2 (M.run t).q) := by
        rw [honestHist_last, hstm, hactm]; simp [classifyTrans, hqt, hinst]
      rw [hkm]
      refine ⟨by simp only [honestHist, kappa, hclm, hstm1, ↓reduceIte, ihKm], fun i => ?_⟩
      simp only [honestHist, vVec, hclm, hstm1, ↓reduceIte, ihVm i, pow_succ']; ring
  obtain ⟨hKd2, hVd2⟩ := hP2 d le_rfl
  have hloc_ex2 : locateMacro M (base + (d + 2) + d) = (t, 2 * d + 2) := by
    have : base + (d + 2) + d = base + (2 * d + 2) := by omega
    rw [this]; exact locateMacro_eq M t (2 * d + 2) (by omega)
  have hst_ex2 : honestState M (base + (d + 2) + d) = .loop2 (M.run t).q := by
    unfold honestState; rw [hloc_ex2]
    have hnot : ¬ (2 * d + 2 ≤ d + 1) := by omega
    simp [honestStateAt, hinst, hc0, d, hnot]
  have hact_ex2 : honestAct M (base + (d + 2) + d) = 1 := by
    unfold honestAct; rw [hloc_ex2]
    have hnot1 : ¬ (2 * d + 2 ≤ d) := by omega
    have hne1 : 2 * d + 2 ≠ d + 1 := by omega
    have hnot2 : ¬ (2 * d + 2 ≤ 2 * d + 1) := by omega
    simp [honestActAt, hinst, hc0, d, hnot1, hne1, hnot2]
  have hmt_eq : macroTime M (t + 1) = (base + (d + 2) + d) + 1 := by rw [hmt]; omega
  have hst_next : honestState M ((base + (d + 2) + d) + 1) = .ctrl qp := by
    simp [← hmt_eq, honestState_macroTime, MinskyMachine.run_succ, MinskyMachine.step,
      hqt, hinst, hc0]
  have hcl_ex2 : classifyTrans M (honestHist M (base + (d + 2) + d)).last
      (honestAct M (base + (d + 2) + d)) = .check 3 (.ctrl qp) := by
    rw [honestHist_last, hst_ex2, hact_ex2]; simp [classifyTrans, hqt, hinst]
  refine ⟨?_, ?_, ?_⟩
  · have : base + (d + 1) = base + 1 + d := by omega
    rw [this]; exact hVd1
  · rw [hmt_eq]
    simp only [honestHist, kappa, hcl_ex2, hst_next, ↓reduceIte, hKd2, kappaTrace, hqt, hinst, hc0]
    ring
  · rw [hmt_eq]; funext i
    simp only [honestHist, vVec, hcl_ex2, hVd2 i, vTrace, hqt, hinst, hc0, d, ↓reduceIte]
    ring

-- Lemma 5.1 (Honest Invariant along the infinite execution when ¬ M.Halts)
theorem lemma_5_1_honest_invariant (M : MinskyMachine) (hnh : ¬ M.Halts) :
    ∀ t : ℕ,
      kappa M (honestHist M (macroTime M t)) = kappaTrace M t ∧
      vVec M (honestHist M (macroTime M t)) = vTrace M t ∧
      ∀ off < macroStepLen M t,
        histDrift M (honestStrat M) (honestHist M (macroTime M t + off))
          (honestAct M (macroTime M t + off)) = 0 := by
  have hmain : ∀ t : ℕ,
      kappa M (honestHist M (macroTime M t)) = kappaTrace M t ∧
      vVec M (honestHist M (macroTime M t)) = vTrace M t := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      obtain ⟨ihK, ihV⟩ := ih
      have hqt : (M.run t).q ≠ M.qHalt := fun h => hnh ⟨t, h⟩
      have hloc0 : locateMacro M (macroTime M t) = (t, 0) := by
        simpa using locateMacro_eq M t 0 (macroStepLen_pos M t)
      cases hinst : M.inst (M.run t).q with
      | inc c q' =>
        have hlen : macroStepLen M t = 1 := by simp [macroStepLen, hinst]
        have hmt : macroTime M (t + 1) = macroTime M t + 1 := by simp [macroTime, hlen]
        have hst1 : honestState M (macroTime M t + 1) = .ctrl q' := by
          rw [← hmt, honestState_macroTime, MinskyMachine.run_succ, MinskyMachine.step,
            if_neg hqt, hinst]
        have hcl : classifyTrans M (honestHist M (macroTime M t)).last
            (honestAct M (macroTime M t)) = .scale (rhoInc c) (.ctrl q') := by
          rw [honestHist_last, honestState_macroTime]; simp [classifyTrans, hqt, hinst]
        rw [hmt]
        exact ⟨by simp only [honestHist, kappa, hcl, hst1, ↓reduceIte, ihK, kappaTrace, hqt, hinst],
          funext fun i => by simp only [honestHist, vVec, hcl, hst1, ↓reduceIte, ihV, vTrace, hqt, hinst]⟩
      | dec c qz qp =>
        by_cases hc0 : (M.run t).c c = 0
        · have hlen : macroStepLen M t = 1 := by simp [macroStepLen, hinst, hc0]
          have hmt : macroTime M (t + 1) = macroTime M t + 1 := by simp [macroTime, hlen]
          have hst1 : honestState M (macroTime M t + 1) = .ctrl qz := by
            simp [← hmt, honestState_macroTime, MinskyMachine.run_succ, MinskyMachine.step,
              hqt, hinst, hc0]
          have hact0 : honestAct M (macroTime M t) = 0 := by
            simp [honestAct, hloc0, honestActAt, hinst, hc0]
          have hcl : classifyTrans M (honestHist M (macroTime M t)).last
              (honestAct M (macroTime M t)) = .check (counterIdx c) (.ctrl qz) := by
            rw [honestHist_last, honestState_macroTime, hact0]; simp [classifyTrans, hqt, hinst]
          rw [hmt]
          exact ⟨by simp only [honestHist, kappa, hcl, hst1, ↓reduceIte, ihK, kappaTrace, hqt, hinst, hc0],
            by simp only [honestHist, vVec, hcl, ihV, vTrace, hqt, hinst, hc0, ↓reduceIte]⟩
        · exact (honest_dec_pos_step M hqt hinst hc0 ihK ihV).2
  intro t
  obtain ⟨hKt, hVt⟩ := hmain t
  obtain ⟨_, _, hvc, _⟩ := trace_inv M t (fun r _ => fun h => hnh ⟨r, h⟩)
  refine ⟨hKt, hVt, fun off hoff => ?_⟩
  have hqt : (M.run t).q ≠ M.qHalt := fun h => hnh ⟨t, h⟩
  have hloc := locateMacro_eq M t off hoff
  have ha := honestHist_isActive M (macroTime M t + off)
  cases hinst : M.inst (M.run t).q with
  | inc c q' =>
    have hlen : macroStepLen M t = 1 := by simp [macroStepLen, hinst]
    have hoff0 : off = 0 := by omega
    subst hoff0
    have hcl : classifyTrans M (honestHist M (macroTime M t + 0)).last
        (honestAct M (macroTime M t + 0)) = .scale (rhoInc c) (.ctrl q') := by
      rw [honestHist_last, honestState, hloc]; simp [honestStateAt, classifyTrans, hqt, hinst]
    exact lemma_4_2_drift_scale M (honestStrat M) ha _ hcl
  | dec c qz qp =>
    by_cases hc0 : (M.run t).c c = 0
    · have hlen : macroStepLen M t = 1 := by simp [macroStepLen, hinst, hc0]
      have hoff0 : off = 0 := by omega
      subst hoff0
      have hact0 : honestAct M (macroTime M t + 0) = 0 := by
        rw [honestAct, hloc]; simp [honestActAt, hinst, hc0]
      have hcl : classifyTrans M (honestHist M (macroTime M t + 0)).last
          (honestAct M (macroTime M t + 0)) = .check (counterIdx c) (.ctrl qz) := by
        rw [honestHist_last, hact0, honestState, hloc]
        simp [honestStateAt, classifyTrans, hqt, hinst, hc0]
      rw [lemma_4_2_drift_check M (honestStrat M) ha _ hcl]
      have hveq : vVec M (honestHist M (macroTime M t + 0)) (counterIdx c) =
          vVec M (honestHist M (macroTime M t + 0)) 0 := by
        simp only [Nat.add_zero, hVt, hvc c, hc0, pow_zero, one_mul]
      rw [hveq]; ring
    · set d := (M.run t).c c - 1
      have hcd : (M.run t).c c = d + 1 := by omega
      have hlen : macroStepLen M t = 2 * d + 3 := by simp [macroStepLen, hinst, hc0, d]
      by_cases h0 : off = 0
      · subst h0
        have hact0 : honestAct M (macroTime M t + 0) = 1 := by
          rw [honestAct, hloc]; simp [honestActAt, hinst, hc0]
        have hcl : classifyTrans M (honestHist M (macroTime M t + 0)).last
            (honestAct M (macroTime M t + 0)) = .scale (rhoDec c) (.loop1 (M.run t).q) := by
          rw [honestHist_last, hact0, honestState, hloc]
          simp [honestStateAt, classifyTrans, hqt, hinst, hc0]
        exact lemma_4_2_drift_scale M (honestStrat M) ha _ hcl
      · by_cases h1 : off ≤ d
        · have hst : honestState M (macroTime M t + off) = .loop1 (M.run t).q := by
            have hle : off ≤ d + 1 := by omega
            rw [honestState, hloc]; simp [honestStateAt, hinst, hc0, d, h0, hle]
          have hact : honestAct M (macroTime M t + off) = 0 := by
            rw [honestAct, hloc]; simp [honestActAt, hinst, hc0, d, h0, h1]
          have hcl : classifyTrans M (honestHist M (macroTime M t + off)).last
              (honestAct M (macroTime M t + off)) = .scale (rhoStep1 c) (.loop1 (M.run t).q) := by
            rw [honestHist_last, hst, hact]; simp [classifyTrans, hqt, hinst]
          exact lemma_4_2_drift_scale M (honestStrat M) ha _ hcl
        · by_cases h2 : off = d + 1
          · subst h2
            have hst : honestState M (macroTime M t + (d + 1)) = .loop1 (M.run t).q := by
              rw [honestState, hloc]; simp [honestStateAt, hinst, hc0, d]
            have hact : honestAct M (macroTime M t + (d + 1)) = 1 := by
              have hnot : ¬ (d + 1 ≤ d) := by omega
              rw [honestAct, hloc]; simp [honestActAt, hinst, hc0, d, hnot]
            have hcl : classifyTrans M (honestHist M (macroTime M t + (d + 1))).last
                (honestAct M (macroTime M t + (d + 1))) =
                .check (counterIdx c) (.loop2 (M.run t).q) := by
              rw [honestHist_last, hst, hact]; simp [classifyTrans, hqt, hinst]
            rw [lemma_4_2_drift_check M (honestStrat M) ha _ hcl]
            have hV_ex1 := (honest_dec_pos_step M hqt hinst hc0 hKt hVt).1
            have hveq : vVec M (honestHist M (macroTime M t + (d + 1))) (counterIdx c) =
                vVec M (honestHist M (macroTime M t + (d + 1))) 0 := by
              rw [hV_ex1 (counterIdx c), hV_ex1 0, hvc c, hcd]
              have h0c : (0 : Fin 4) ≠ counterIdx c := (counterIdx_ne_zero c).symm
              have h03 : (0 : Fin 4) ≠ 3 := by decide
              simp only [rhoStep1, rhoDec, h0c, h03, or_self, true_or, ↓reduceIte, one_pow, one_mul]
              have h2half : ((1 / 2 : ℚ) ^ d) * ((2 : ℚ) ^ (d + 1)) = 2 := by
                rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
              calc (1 / 2 : ℚ) ^ d * (1 / 4 : ℚ) * ((2 : ℚ) ^ (d + 1) * vTrace M t 0)
                  = (1 / 4 : ℚ) * (((1 / 2 : ℚ) ^ d) * ((2 : ℚ) ^ (d + 1))) * vTrace M t 0 := by ring
                _ = (1 / 2 : ℚ) * vTrace M t 0 := by rw [h2half]; ring
            rw [hveq]; ring
          · by_cases h3 : off ≤ 2 * d + 1
            · have hnot2 : ¬ (off ≤ d + 1) := by omega
              have hst : honestState M (macroTime M t + off) = .loop2 (M.run t).q := by
                rw [honestState, hloc]; simp [honestStateAt, hinst, hc0, d, h0, hnot2]
              have hact : honestAct M (macroTime M t + off) = 0 := by
                rw [honestAct, hloc]; simp [honestActAt, hinst, hc0, d, h0, h1, h2, h3]
              have hcl : classifyTrans M (honestHist M (macroTime M t + off)).last
                  (honestAct M (macroTime M t + off)) =
                  .scale (rhoStep2 c) (.loop2 (M.run t).q) := by
                rw [honestHist_last, hst, hact]; simp [classifyTrans, hqt, hinst]
              exact lemma_4_2_drift_scale M (honestStrat M) ha _ hcl
            · have h4 : off = 2 * d + 2 := by omega
              subst h4
              have hnot2 : ¬ (2 * d + 2 ≤ d + 1) := by omega
              have hst : honestState M (macroTime M t + (2 * d + 2)) = .loop2 (M.run t).q := by
                rw [honestState, hloc]; simp [honestStateAt, hinst, hc0, d, hnot2]
              have hact : honestAct M (macroTime M t + (2 * d + 2)) = 1 := by
                rw [honestAct, hloc]; simp [honestActAt, hinst, hc0, d, h1, h2, h3]
              have hcl : classifyTrans M (honestHist M (macroTime M t + (2 * d + 2))).last
                  (honestAct M (macroTime M t + (2 * d + 2))) = .check 3 (.ctrl qp) := by
                rw [honestHist_last, hst, hact]; simp [classifyTrans, hqt, hinst]
              rw [lemma_4_2_drift_check M (honestStrat M) ha _ hcl]
              have hmt_eq : macroTime M (t + 1) = (macroTime M t + (2 * d + 2)) + 1 := by
                simp only [macroTime, hlen]; omega
              have hv_same : vVec M (honestHist M (macroTime M t + (2 * d + 2))) =
                  vTrace M (t + 1) := by
                have hnext := (hmain (t + 1)).2
                rw [hmt_eq] at hnext
                change vVec M (.snoc (honestHist M (macroTime M t + (2 * d + 2)))
                  (honestAct M (macroTime M t + (2 * d + 2)))
                  (honestState M ((macroTime M t + (2 * d + 2)) + 1))) = vTrace M (t + 1) at hnext
                simpa only [vVec, hcl] using hnext
              have hv3_eq := (trace_inv M (t + 1) (fun r _ => fun h => hnh ⟨r, h⟩)).2.2.2
              rw [hv_same, hv3_eq]; ring

-- All step drifts vanish for honestStrat when ¬ M.Halts
lemma honestStrat_stepDrift_zero (M : MinskyMachine) (hnh : ¬ M.Halts) (k : ℕ) :
    stepDrift M (honestStrat M) k = 0 := by
  unfold stepDrift
  apply Finset.sum_eq_zero
  intro h _
  split_ifs with ha
  · by_cases hh : h = honestHist M k
    · subst hh
      rw [Finset.sum_eq_single (honestAct M k)]
      · obtain ⟨hlt, heq⟩ := locateMacro_spec M k
        have hdrift := (lemma_5_1_honest_invariant M hnh (locateMacro M k).1).2.2
          (locateMacro M k).2 hlt
        rw [heq] at hdrift
        rw [hdrift, mul_zero]
      · intro a _ hne
        have hp0 : (honestStrat M).prob (honestHist M k) a = 0 := by
          simp [honestStrat, hne]
        rw [hp0, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · apply Finset.sum_eq_zero
      intro a _
      have hd0 : histDrift M (honestStrat M) h a = 0 := by
        unfold histDrift
        have h0 : ∀ e : Env, stratFactor (honestStrat M) h * envFactor (memdpP M e) h *
            oneStepDrift M e h.last a = 0 := fun e => by
          rw [honestStrat_active_unique M hnh h ha hh e, zero_mul]
        simp [h0]
      rw [hd0, mul_zero]
  · rfl

-- StayEvent has probability 0 under honestStrat when ¬ M.Halts (geometric decay ≤ (1/2)^m)
lemma honestStrat_stay_zero (M : MinskyMachine) (hnh : ¬ M.Halts) (e : Env) :
    envProb (memdpOfMinsky M) e (.ctrl M.q₀) (honestStrat M) (StayEvent M) = 0 := by
  have hQ_step_le_one : ∀ k : ℕ, (memdpP M e (honestState M k) (honestAct M k)
      (honestState M (k + 1)) : ℝ) ≤ 1 := fun k => by
    exact_mod_cast (memdpOfMinsky M).P_le_one e _ _ _
  have hQ_macro_le_half : ∀ t : ℕ,
      (memdpP M e (honestState M (macroTime M t)) (honestAct M (macroTime M t))
        (honestState M (macroTime M t + 1)) : ℝ) ≤ 1 / 2 := by
    intro t
    have hqt : (M.run t).q ≠ M.qHalt := fun h => hnh ⟨t, h⟩
    have hloc0 : locateMacro M (macroTime M t) = (t, 0) := by
      simpa using locateMacro_eq M t 0 (macroStepLen_pos M t)
    rw [honestState_macroTime]
    cases hinst : M.inst (M.run t).q with
    | inc c q' =>
        have hlen : macroStepLen M t = 1 := by simp [macroStepLen, hinst]
        have hst1 : honestState M (macroTime M t + 1) = .ctrl q' := by
          have : macroTime M t + 1 = macroTime M (t + 1) := by simp [macroTime, hlen]
          rw [this, honestState_macroTime, MinskyMachine.run_succ, MinskyMachine.step,
            if_neg hqt, hinst]
        rw [hst1]
        simp only [memdpP, hqt, ↓reduceIte, hinst, scaleKernel]
        have h1 : (rhoInc c e.1 : ℝ) ≤ 1 / 2 := by
          unfold rhoInc; split_ifs <;> norm_num
        have h2 : (rhoInc c e.2 : ℝ) ≤ 1 / 2 := by
          unfold rhoInc; split_ifs <;> norm_num
        have h2_nn : (0 : ℝ) ≤ (rhoInc c e.2 : ℝ) := by exact_mod_cast (rhoInc_bounds c e.2).1
        have hmul : (rhoInc c e.1 : ℝ) * (rhoInc c e.2 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
          mul_le_mul h1 h2 h2_nn (by norm_num)
        push_cast; linarith
    | dec c qz qp =>
        by_cases hc0 : (M.run t).c c = 0
        · have hlen : macroStepLen M t = 1 := by simp [macroStepLen, hinst, hc0]
          have hst1 : honestState M (macroTime M t + 1) = .ctrl qz := by
            have : macroTime M t + 1 = macroTime M (t + 1) := by simp [macroTime, hlen]
            simp [this, honestState_macroTime, MinskyMachine.run_succ, MinskyMachine.step,
              hqt, hinst, hc0]
          have hact0 : honestAct M (macroTime M t) = 0 := by
            simp [honestAct, hloc0, honestActAt, hinst, hc0]
          rw [hact0, hst1]
          simp only [memdpP, hqt, ↓reduceIte, hinst, checkKernel]
          norm_num
        · set d := (M.run t).c c - 1
          have hlen : macroStepLen M t = 2 * d + 3 := by simp [macroStepLen, hinst, hc0, d]
          have hst1 : honestState M (macroTime M t + 1) = .loop1 (M.run t).q := by
            unfold honestState; rw [locateMacro_eq M t 1 (by omega)]
            simp [honestStateAt, hinst, hc0]
          have hact0 : honestAct M (macroTime M t) = 1 := by
            simp [honestAct, hloc0, honestActAt, hinst, hc0]
          rw [hact0, hst1]
          simp only [memdpP, hqt, ↓reduceIte, hinst, Fin.one_eq_zero_iff, scaleKernel]
          have h1 : (rhoDec c e.1 : ℝ) ≤ 1 / 2 := by
            unfold rhoDec; split_ifs <;> norm_num
          have h2 : (rhoDec c e.2 : ℝ) ≤ 1 / 2 := by
            unfold rhoDec; split_ifs <;> norm_num
          have h2_nn : (0 : ℝ) ≤ (rhoDec c e.2 : ℝ) := by exact_mod_cast (rhoDec_bounds c e.2).1
          have hmul : (rhoDec c e.1 : ℝ) * (rhoDec c e.2 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
            mul_le_mul h1 h2 h2_nn (by norm_num)
          push_cast; linarith
  have hQ_mono : ∀ {a b : ℕ}, a ≤ b →
      envFactor (memdpP M e) (honestHist M b) ≤ envFactor (memdpP M e) (honestHist M a) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
        calc envFactor (memdpP M e) (honestHist M (n + 1))
            = envFactor (memdpP M e) (honestHist M n) *
                (memdpP M e (honestState M n) (honestAct M n) (honestState M (n + 1)) : ℝ) := by
              simp [honestHist, envFactor, honestHist_last]
          _ ≤ envFactor (memdpP M e) (honestHist M n) * 1 :=
              mul_le_mul_of_nonneg_left (hQ_step_le_one n)
                (envFactor_nonneg _ (memdpP_nonneg M e) _)
          _ = envFactor (memdpP M e) (honestHist M n) := mul_one _
          _ ≤ envFactor (memdpP M e) (honestHist M a) := ih
  have hQ_pow : ∀ m : ℕ, envFactor (memdpP M e) (honestHist M (macroTime M m)) ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp [macroTime, honestHist, envFactor]
    | succ m ih =>
        have hle : macroTime M m + 1 ≤ macroTime M (m + 1) := by
          simp only [macroTime]; have := macroStepLen_pos M m; omega
        calc envFactor (memdpP M e) (honestHist M (macroTime M (m + 1)))
            ≤ envFactor (memdpP M e) (honestHist M (macroTime M m + 1)) := hQ_mono hle
          _ = envFactor (memdpP M e) (honestHist M (macroTime M m)) *
                (memdpP M e (honestState M (macroTime M m)) (honestAct M (macroTime M m))
                  (honestState M (macroTime M m + 1)) : ℝ) := by
              simp [honestHist, envFactor, honestHist_last]
          _ ≤ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) :=
              mul_le_mul ih (hQ_macro_le_half m)
                (by exact_mod_cast memdpP_nonneg M e _ _ _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]
  have hbound : ∀ m : ℕ,
      envProb (memdpOfMinsky M) e (.ctrl M.q₀) (honestStrat M) (StayEvent M) ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    letI : ∀ n, MeasurableSpace (StepSpace (MState M.Q) Act n) := fun _ => ⊤
    let μ := pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
      (.ctrl M.q₀) (honestStrat M)
    letI : IsProbabilityMeasure μ :=
      pathMeasure_isProbabilityMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
        (.ctrl M.q₀) (honestStrat M)
    let K := macroTime M m
    have hsub : StayEvent M ⊆ ⋃ h ∈ Finset.univ.filter
        (fun h : Hist (MState M.Q) Act K => h.allStates (fun s => s.isActive = true)), Cyl h := by
      intro ω hω
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Cyl, exists_prop]
      exact ⟨runPrefix ω K, (runPrefix_allStates_iff _ ω K).2 (fun j _ => hω j), rfl⟩
    have hle1 : (μ (StayEvent M)).toReal ≤
        ∑ h : Hist (MState M.Q) Act K,
          if h.allStates (fun s => s.isActive = true) then (μ (Cyl h)).toReal else 0 := by
      have hm1 := measure_mono (μ := μ) hsub
      rw [measure_biUnion_finset (fun h₁ _ h₂ _ hne => cyl_pairwiseDisjoint K hne)
        (fun h _ => measurableSet_cyl h)] at hm1
      have htr := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _) hm1
      rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_filter] at htr
      exact htr
    have hsum_eq : (∑ h : Hist (MState M.Q) Act K,
          if h.allStates (fun s => s.isActive = true) then (μ (Cyl h)).toReal else 0) =
        envFactor (memdpP M e) (honestHist M K) := by
      rw [Finset.sum_eq_single (honestHist M K)]
      · rw [if_pos (honestHist_isActive M K).2]
        change (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
          (.ctrl M.q₀) (honestStrat M) (Cyl (honestHist M K))).toReal = _
        rw [pathMeasure_cyl_toReal, if_pos (honestHist_isActive M K).1, one_mul,
          stratFactor_honestHist, one_mul]
      · intro h _ hh
        split_ifs with hact
        · change (pathMeasure (memdpP M e) (memdpP_nonneg M e) (memdpP_sum_one M e)
            (.ctrl M.q₀) (honestStrat M) (Cyl h)).toReal = 0
          rw [pathMeasure_cyl_toReal]
          by_cases hf : h.first = .ctrl M.q₀
          · rw [if_pos hf, one_mul, honestStrat_active_unique M hnh h ⟨hf, hact⟩ hh e]
          · simp [hf]
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    change (μ (StayEvent M)).toReal ≤ (1 / 2 : ℝ) ^ m
    linarith [hle1, hQ_pow m]
  have hle0 : envProb (memdpOfMinsky M) e (.ctrl M.q₀) (honestStrat M) (StayEvent M) ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall hbound)
  exact le_antisymm hle0 (envProb_nonneg _ _ _ _ _)

lemma honestStrat_avg_half (M : MinskyMachine) (hnh : ¬ M.Halts) :
    P_avg M (honestStrat M) (ReachEvent .top) = 1 / 2 := by
  have hid := (lemma_4_3_drift_stay_identity M (honestStrat M)).2
  have hstay : P_avg M (honestStrat M) (StayEvent M) = 0 := by
    unfold P_avg
    simp [honestStrat_stay_zero M hnh]
  simp_rw [honestStrat_stepDrift_zero M hnh, tsum_zero, hstay] at hid
  linarith

-- Combined explicit state-history-only strategy σ̂ on s₀ (Proposition 5.1)
def compDev (M : MinskyMachine) (e : Env) : ℝ :=
  envProb (memdpOfMinsky M) e (.ctrl M.q₀) (honestStrat M) (ReachEvent .top) - 1 / 2

lemma compDev_bounds (M : MinskyMachine) (e : Env) :
    -(1 / 2 : ℝ) ≤ compDev M e ∧ compDev M e ≤ 1 / 2 := by
  unfold compDev
  have h0 := envProb_nonneg (memdpOfMinsky M) e (.ctrl M.q₀) (honestStrat M) (ReachEvent .top)
  have h1 := envProb_le_one (memdpOfMinsky M) e (.ctrl M.q₀) (honestStrat M) (ReachEvent .top)
  constructor <;> linarith

lemma compDev_sum_zero (M : MinskyMachine) (hnh : ¬ M.Halts) :
    ∑ e : Env, compDev M e = 0 := by
  unfold compDev
  rw [Finset.sum_sub_distrib]
  have h1 := honestStrat_avg_half M hnh
  unfold P_avg at h1
  have h2 : ∑ _e : Env, (1 / 2 : ℝ) = 8 := by
    simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul]
    norm_num
  linarith

def sigmaHat (M : MinskyMachine) (hnh : ¬ M.Halts) : Strategy (MState M.Q) Act :=
  let wLeaf : (Fin 8 → Fin 2) → ℝ := fun u => compPairWeight (compDev M) (leafEquiv u)
  let hw : ∀ u, 0 ≤ wLeaf u := fun u =>
    (compPairWeight_spec (compDev M) (compDev_bounds M) (compDev_sum_zero M hnh)).1 (leafEquiv u)
  { prob := fun {k} h a =>
      match h.last with
      | .start => if a = 0 then 1 else 0
      | .chk ⟨r, v⟩ => tauProb wLeaf r v a
      | _ =>
          match h.states with
          | .start :: rest =>
              if rest = (honestHist M (k - 1)).states then
                if a = honestAct M (k - 1) then 1 else 0
              else if a = 0 then 1 else 0
          | _ => if a = 0 then 1 else 0
    prob_nonneg := fun {k} h a => by
      cases h.last with
      | start => dsimp only; split_ifs <;> norm_num
      | chk node => rcases node with ⟨r, v⟩; exact tauProb_nonneg hw r v a
      | _ =>
          dsimp only
          cases h.states with
          | nil => split_ifs <;> norm_num
          | cons s rest => cases s <;> (dsimp only; split_ifs <;> norm_num)
    prob_sum_one := fun {k} h => by
      cases h.last with
      | start => simp
      | chk node => rcases node with ⟨r, v⟩; exact tauProb_sum_one wLeaf r v
      | _ =>
          dsimp only
          cases h.states with
          | nil => simp
          | cons s rest =>
              cases s with
              | start => dsimp only; split_ifs <;> simp
              | _ => simp }

lemma sigmaHat_isStateHistoryOnly (M : MinskyMachine) (hnh : ¬ M.Halts) :
    (sigmaHat M hnh).IsStateHistoryOnly := by
  intro k h₁ h₂ hst
  have hlast := Hist.last_eq_of_states_eq hst
  funext a
  simp only [sigmaHat, hlast, hst]

-- Proposition 5.1 (Completeness)
theorem prop_5_1_completeness (M : MinskyMachine) (hnh : ¬ M.Halts) :
    (sigmaHat M hnh).IsStateHistoryOnly ∧
    (∀ e : Env,
      envProb (memdpOfMinsky M) e .start (sigmaHat M hnh)
        (ParityEvent (memdpOfMinsky M).prio) = 1 / 2) ∧
    V_uni (memdpOfMinsky M) = 1 / 2 ∧
    V_uni_stateOnly (memdpOfMinsky M) = 1 / 2 := by
  let wLeaf : (Fin 8 → Fin 2) → ℝ := fun u => compPairWeight (compDev M) (leafEquiv u)
  let hw : ∀ u, 0 ≤ wLeaf u := fun u =>
    (compPairWeight_spec (compDev M) (compDev_bounds M) (compDev_sum_zero M hnh)).1 (leafEquiv u)
  have hEach : ∀ e : Env,
      envProb (memdpOfMinsky M) e .start (sigmaHat M hnh)
        (ParityEvent (memdpOfMinsky M).prio) = 1 / 2 := by
    intro e
    rw [memdpOfMinsky_start_decomp]
    rw [Finset.sum_eq_single (0 : Act)]
    · have hp0 : (sigmaHat M hnh).prob (.nil .start) 0 = 1 := by simp [sigmaHat, Hist.last]
      rw [hp0, one_mul]
      have hMach : envProb (memdpOfMinsky M) e (.ctrl M.q₀)
            ((sigmaHat M hnh).shift .start (0 : Act)) (ReachEvent .top) =
          envProb (memdpOfMinsky M) e (.ctrl M.q₀) (honestStrat M) (ReachEvent .top) := by
        unfold envProb; dsimp only [memdpOfMinsky]
        apply envProb_reach_congr
        intro k h hf hQ
        have hM := envFactor_mach_last M e h hf hQ
        funext a
        simp only [Strategy.shift, sigmaHat, Hist.last_prepend, Hist.states_prepend,
          Nat.add_sub_cancel, honestStrat]
        cases hs : h.last <;> simp [MState.isMach, hs] at hM ⊢
      have hChk : envProb (memdpOfMinsky M) e (.chk chkRoot)
            ((sigmaHat M hnh).shift .start (0 : Act)) (ReachEvent .top) =
          envProb (memdpOfMinsky M) e (.chk chkRoot) (tauComp M wLeaf hw) (ReachEvent .top) := by
        unfold envProb; dsimp only [memdpOfMinsky]
        apply envProb_reach_congr
        intro k h hf hQ
        rcases envFactor_chk_states M e h hf hQ with htop | hbot | ⟨⟨r, v⟩, hchk⟩
        · funext a
          have hne_s : h.states ≠ (honestHist M k).states := by
            intro heq
            have hl := Hist.last_eq_of_states_eq heq
            rw [htop, honestHist_last] at hl
            have ha := honestState_isActive M k
            rw [← hl] at ha; simp [MState.isActive] at ha
          simp [Strategy.shift, sigmaHat, tauComp, Hist.last_prepend, Hist.states_prepend,
            htop, hne_s]
        · funext a
          have hne_s : h.states ≠ (honestHist M k).states := by
            intro heq
            have hl := Hist.last_eq_of_states_eq heq
            rw [hbot, honestHist_last] at hl
            have ha := honestState_isActive M k
            rw [← hl] at ha; simp [MState.isActive] at ha
          simp [Strategy.shift, sigmaHat, tauComp, Hist.last_prepend, Hist.states_prepend,
            hbot, hne_s]
        · funext a
          simp [Strategy.shift, sigmaHat, tauComp, Hist.last_prepend, hchk, wLeaf]
      rw [hMach, hChk]
      have hcomp := lemma_3_2_primal_compensation M (compDev M) (compDev_bounds M)
        (compDev_sum_zero M hnh) e
      change (1 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) (honestStrat M) (ReachEvent .top) +
          (8 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.chk chkRoot) (tauComp M wLeaf hw) (ReachEvent .top) =
          1 / 2
      rw [hcomp]
      unfold compDev
      ring
    · intro a _ ha
      have hp : (sigmaHat M hnh).prob (.nil .start) a = 0 := by simp [sigmaHat, Hist.last, ha]
      rw [hp, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hUpper : ∀ σ : Strategy (MState M.Q) Act, worstCaseProb (memdpOfMinsky M) σ ≤ 1 / 2 := by
    intro σ
    have hle_avg : worstCaseProb (memdpOfMinsky M) σ ≤
        (1 / 16 : ℝ) * ∑ e : Env,
          envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) := by
      have h1 : ∑ _e : Env, worstCaseProb (memdpOfMinsky M) σ ≤
          ∑ e : Env, envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) :=
        Finset.sum_le_sum (fun e _ => worstCaseProb_le (memdpOfMinsky M) σ e)
      simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul] at h1
      norm_num at h1
      linarith
    have havg_le : (1 / 16 : ℝ) * ∑ e : Env,
        envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ≤ 1 / 2 := by
      simp_rw [memdpOfMinsky_start_decomp M _ σ]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ a₀ : Act, (1 / 16 : ℝ) * ∑ e : Env,
            σ.prob (.nil .start) a₀ *
              ((1 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) (σ.shift .start a₀) (ReachEvent .top) +
               (8 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.chk chkRoot) (σ.shift .start a₀) (ReachEvent .top))
          = ∑ a₀ : Act, σ.prob (.nil .start) a₀ *
              ((1 / 9 : ℝ) * P_avg M (σ.shift .start a₀) (ReachEvent .top) +
               (8 / 9 : ℝ) * ((1 / 16 : ℝ) * ∑ e : Env,
                  envProb (memdpOfMinsky M) e (.chk chkRoot) (σ.shift .start a₀) (ReachEvent .top))) := by
            congr 1; ext a₀
            unfold P_avg
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            ring
        _ ≤ ∑ a₀ : Act, σ.prob (.nil .start) a₀ * (1 / 2 : ℝ) := by
            apply Finset.sum_le_sum
            intro a₀ _
            apply mul_le_mul_of_nonneg_left _ (σ.prob_nonneg _ a₀)
            rw [lemma_3_1_checkTree_invariance]
            have hmach : P_avg M (σ.shift .start a₀) (ReachEvent .top) ≤ 1 / 2 := by
              have hsub := lemma_4_4_1_subtreeExcess_nonpos M (σ.shift .start a₀) (.nil (.ctrl M.q₀))
              rw [subtreeExcess_root] at hsub
              linarith
            linarith
        _ = (∑ a₀ : Act, σ.prob (.nil .start) a₀) * (1 / 2 : ℝ) := by rw [← Finset.sum_mul]
        _ = 1 / 2 := by rw [σ.prob_sum_one, one_mul]
    linarith
  have hwc : 1 / 2 ≤ worstCaseProb (memdpOfMinsky M) (sigmaHat M hnh) :=
    le_worstCaseProb (memdpOfMinsky M) (sigmaHat M hnh) (fun e => by
      change 1 / 2 ≤ envProb (memdpOfMinsky M) e .start (sigmaHat M hnh)
        (ParityEvent (memdpOfMinsky M).prio)
      rw [hEach e])
  have hV_eq : V_uni (memdpOfMinsky M) = 1 / 2 :=
    le_antisymm (V_uni_le (memdpOfMinsky M) hUpper)
      (hwc.trans (le_V_uni (memdpOfMinsky M) (sigmaHat M hnh)))
  have hVs_eq : V_uni_stateOnly (memdpOfMinsky M) = 1 / 2 :=
    le_antisymm ((V_uni_stateOnly_le_V_uni (memdpOfMinsky M)).trans (le_of_eq hV_eq))
      (hwc.trans (le_V_uni_stateOnly (memdpOfMinsky M) (sigmaHat M hnh)
        (sigmaHat_isStateHistoryOnly M hnh)))
  exact ⟨sigmaHat_isStateHistoryOnly M hnh, hEach, hV_eq, hVs_eq⟩

end

end FrontierRL.MEMDPThreshold506

namespace FrontierRL.MEMDPThreshold506

open Finset

noncomputable section

-- Section 6: Soundness (Halting => V_uni < 1/2)

-- Lemma 6.1: Elementary quadratic gap for nonzero integer powers of 2
lemma lemma_6_1_pow2_gap (n : ℤ) (hn : n ≠ 0) :
    (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ n - 1) ^ 2 := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · let m : ℕ := (-n).toNat - 1
    have hnm : n = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hnm, zpow_neg, zpow_natCast]
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    have hinv : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hge
    nlinarith
  · let m : ℕ := n.toNat - 1
    have hnm : n = ((m + 1 : ℕ) : ℤ) := by omega
    rw [hnm, zpow_natCast]
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    nlinarith

private lemma pow_half_sub_one_sq (m : ℕ) :
    (1 / 4 : ℝ) ≤ ((1 / 2 : ℝ) ^ (m + 1) - 1) ^ 2 := by
  have hle : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
    rw [pow_succ']
    have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  nlinarith

private lemma pow_two_mul_pow_half_sub_one_sq {d m : ℕ} (hne : m ≠ d) :
    (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m - 1) ^ 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let r := d - m - 1
    have hd : d = m + (r + 1) := by omega
    have heq : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (r + 1) := by
      rw [hd, pow_add]
      calc (2 : ℝ) ^ m * (2 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ m
          = ((2 : ℝ) * (1 / 2 : ℝ)) ^ m * (2 : ℝ) ^ (r + 1) := by rw [mul_pow]; ring
        _ = (2 : ℝ) ^ (r + 1) := by norm_num
    rw [heq]
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      rw [pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      linarith
    nlinarith
  · let r := m - d - 1
    have hm : m = d + (r + 1) := by omega
    have heq : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (r + 1) := by
      rw [hm, pow_add]
      calc (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (r + 1))
          = ((2 : ℝ) * (1 / 2 : ℝ)) ^ d * (1 / 2 : ℝ) ^ (r + 1) := by rw [mul_pow]; ring
        _ = (1 / 2 : ℝ) ^ (r + 1) := by norm_num
    rw [heq]
    exact pow_half_sub_one_sq r

-- Backward-recursive explicit positive rational gaps δ_t = deltaRem M T (T - t)
def deltaRem (M : MinskyMachine) (T : ℕ) : ℕ → ℚ
  | 0 => (1 / 32 : ℚ) * kappaTrace M T * (∑ i : Fin 4, vTrace M T i) ^ 2
  | k + 1 =>
      let t := T - (k + 1)
      let prev := deltaRem M T k
      match M.inst (M.run t).q with
      | .inc _ _ => prev
      | .dec c _ _ =>
          if (M.run t).c c = 0 then
            min prev ((1 / 1024 : ℚ) * kappaTrace M t * (vTrace M t 0) ^ 2)
          else
            let d := (M.run t).c c - 1
            min prev ((1 / (2048 * (4 : ℚ) ^ d)) * kappaTrace M t * (vTrace M t 0) ^ 2)

def deltaZero {M : MinskyMachine} (hHalt : M.Halts) : ℚ :=
  deltaRem M (M.firstHaltTime hHalt) (M.firstHaltTime hHalt)

lemma deltaRem_pos {M : MinskyMachine} (hHalt : M.Halts) :
    ∀ k ≤ M.firstHaltTime hHalt, 0 < deltaRem M (M.firstHaltTime hHalt) k := by
  let T := M.firstHaltTime hHalt
  intro k hk
  induction k with
  | zero =>
      obtain ⟨hκ, hv0, hvc, hv3⟩ := trace_inv M T (fun r hr => M.run_ne_qHalt_of_lt hHalt hr)
      have hsum_pos : 0 < ∑ i : Fin 4, vTrace M T i := by
        have h1 : 0 < vTrace M T 1 := by
          have hidx : counterIdx 0 = 1 := rfl
          rw [← hidx, hvc 0]; positivity
        have h2 : 0 < vTrace M T 2 := by
          have hidx : counterIdx 1 = 2 := rfl
          rw [← hidx, hvc 1]; positivity
        have h3 : 0 < vTrace M T 3 := hv3 ▸ hv0
        rw [Fin.sum_univ_four]
        linarith
      unfold deltaRem
      positivity
  | succ k ih =>
      have hih := ih (by omega)
      set t := T - (k + 1)
      obtain ⟨hκ, hv0, _, _⟩ := trace_inv M t (fun r hr => M.run_ne_qHalt_of_lt hHalt (by omega))
      simp only [deltaRem]
      cases M.inst (M.run t).q with
      | inc _ _ => exact hih
      | dec c _ _ =>
          dsimp only
          split_ifs
          · exact lt_min hih (by positivity)
          · exact lt_min hih (by positivity)

lemma deltaZero_pos {M : MinskyMachine} (hHalt : M.Halts) : 0 < deltaZero hHalt :=
  deltaRem_pos hHalt (M.firstHaltTime hHalt) le_rfl

-- Helper for Case 2 of Proposition 6.1 (dishonest claim_pos when c_ℓ = 0)
private lemma prop_6_1_dec_zero_loop1 (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {t len : ℕ} {c : Fin 2} {qz qp : M.Q}
    (hqt : (M.run t).q ≠ M.qHalt) (hinst : M.inst (M.run t).q = .dec c qz qp)
    (hc0 : (M.run t).c c = 0)
    (hκ_pos : 0 < kappaTrace M t)
    (hvc : vTrace M t (counterIdx c) = (2 : ℚ) ^ ((M.run t).c c) * vTrace M t 0)
    {h₁ : Hist (MState M.Q) Act len} (ha₁ : IsActiveHist M h₁)
    (hl₁ : h₁.last = .loop1 (M.run t).q)
    (hK₁ : kappa M h₁ = kappaTrace M t)
    (hV₁ : ∀ i, vVec M h₁ i = rhoDec c i * vTrace M t i)
    {δ : ℝ} (hδ : δ ≤ (1 / 1024 : ℝ) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2) :
    subtreeExcess M σ h₁ ≤ -(stratFactor σ h₁ * δ) := by
  have hκR : (0 : ℝ) < (kappaTrace M t : ℝ) := by exact_mod_cast hκ_pos
  have h0c : (0 : Fin 4) ≠ counterIdx c := (counterIdx_ne_zero c).symm
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have hcl_L1_0 : classifyTrans M (.loop1 (M.run t).q) 0 =
      .scale (rhoStep1 c) (.loop1 (M.run t).q) := by simp [classifyTrans, hqt, hinst]
  have hcl_L1_1 : classifyTrans M (.loop1 (M.run t).q) 1 =
      .check (counterIdx c) (.loop2 (M.run t).q) := by simp [classifyTrans, hqt, hinst]
  have hP_00 : memdpP M (0, 0) (.loop1 (M.run t).q) 0 (.loop1 (M.run t).q) = 1 := by
    simp [memdpP, hqt, hinst, scaleKernel, rhoStep1, h0c, h03]
  have hQ_00 : envFactor (memdpP M (0, 0)) h₁ =
      (1 / 4 : ℝ) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
    rw [lemma_4_1_rank1_factorization M h₁ ha₁ (0, 0), hK₁, hV₁ 0]
    simp only [rhoDec, h0c, ↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  refine loop_unroll_uniform_bound M σ h₁ ha₁ hl₁ hcl_L1_0 hcl_L1_1 hP_00 (fun m => ?_) ?_
  · have ha_m := loopHist_isActive ha₁ (s_loop := .loop1 (M.run t).q) rfl m
    have hl_m := loopHist_last h₁ (.loop1 (M.run t).q) hl₁ m
    have hcl_m : classifyTrans M (loopHist h₁ (.loop1 (M.run t).q) m).last 1 =
        .check (counterIdx c) (.loop2 (M.run t).q) := by rw [hl_m]; exact hcl_L1_1
    have hKm : kappa M (loopHist h₁ (.loop1 (M.run t).q) m) = kappaTrace M t := by
      rw [kappa_loopHist M h₁ hl₁ hcl_L1_0 m, hK₁]
    have hVm0 : (vVec M (loopHist h₁ (.loop1 (M.run t).q) m) 0 : ℝ) =
        (1 / 2 : ℝ) * (vTrace M t 0 : ℝ) := by
      rw [vVec_loopHist M h₁ hl₁ hcl_L1_0 m 0, hV₁ 0]
      simp only [rhoStep1, rhoDec, h0c, h03, or_self, ↓reduceIte, one_pow, one_mul,
        Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    have hVmℓ : (vVec M (loopHist h₁ (.loop1 (M.run t).q) m) (counterIdx c) : ℝ) =
        (1 / 2 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) * (vTrace M t 0 : ℝ)) := by
      rw [vVec_loopHist M h₁ hl₁ hcl_L1_0 m (counterIdx c), hV₁ (counterIdx c),
        hvc, hc0, pow_zero, one_mul]
      simp only [rhoStep1, rhoDec, true_or, ↓reduceIte, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, pow_succ']
      ring
    have hsq : (1 / 16 : ℝ) * (vTrace M t 0 : ℝ) ^ 2 ≤
        ((vVec M (loopHist h₁ (.loop1 (M.run t).q) m) (counterIdx c) : ℝ) -
          (vVec M (loopHist h₁ (.loop1 (M.run t).q) m) 0 : ℝ)) ^ 2 := by
      rw [hVmℓ, hVm0]
      have hfac : ((1 / 2 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) * (vTrace M t 0 : ℝ)) -
          (1 / 2 : ℝ) * (vTrace M t 0 : ℝ)) ^ 2 =
          ((1 / 2 : ℝ) ^ (m + 1) - 1) ^ 2 * ((1 / 4 : ℝ) * (vTrace M t 0 : ℝ) ^ 2) := by ring
      rw [hfac]
      have hm := mul_le_mul_of_nonneg_right (pow_half_sub_one_sq m)
        (show (0 : ℝ) ≤ (1 / 4 : ℝ) * (vTrace M t 0 : ℝ) ^ 2 by positivity)
      linarith
    have hdrift_m : σ.prob (loopHist h₁ (.loop1 (M.run t).q) m) 1 *
        histDrift M σ (loopHist h₁ (.loop1 (M.run t).q) m) 1 ≤
        -(1 / 1024 : ℝ) * stratFactor σ h₁ * loopExitProb σ h₁ (.loop1 (M.run t).q) m *
          (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
      rw [lemma_4_2_drift_check M σ ha_m 1 hcl_m, hKm, stratFactor_loopHist]
      have hcoeff : 0 ≤ stratFactor σ h₁ * loopExitProb σ h₁ (.loop1 (M.run t).q) m *
          (kappaTrace M t : ℝ) :=
        mul_nonneg (mul_nonneg (stratFactor_nonneg σ h₁)
          (loopExitProb_nonneg σ h₁ _ m)) (le_of_lt hκR)
      have heq : σ.prob (loopHist h₁ (.loop1 (M.run t).q) m) 1 *
          (-(1 / 64 : ℝ) * (stratFactor σ h₁ * loopStayProb σ h₁ (.loop1 (M.run t).q) m) *
            (kappaTrace M t : ℝ) *
            ((vVec M (loopHist h₁ (.loop1 (M.run t).q) m) (counterIdx c) : ℝ) -
              (vVec M (loopHist h₁ (.loop1 (M.run t).q) m) 0 : ℝ)) ^ 2) =
          -(1 / 64 : ℝ) * (stratFactor σ h₁ * loopExitProb σ h₁ (.loop1 (M.run t).q) m *
            (kappaTrace M t : ℝ)) *
            ((vVec M (loopHist h₁ (.loop1 (M.run t).q) m) (counterIdx c) : ℝ) -
              (vVec M (loopHist h₁ (.loop1 (M.run t).q) m) 0 : ℝ)) ^ 2 := by
        unfold loopExitProb; ring
      rw [heq]
      have hm := mul_le_mul_of_nonneg_left hsq hcoeff
      linarith
    have hsub_le := lemma_4_4_1_subtreeExcess_nonpos M σ
      (.snoc (loopHist h₁ (.loop1 (M.run t).q) m) 1 (.loop2 (M.run t).q))
    have hRq : 0 ≤ stratFactor σ h₁ * loopExitProb σ h₁ (.loop1 (M.run t).q) m :=
      mul_nonneg (stratFactor_nonneg σ h₁) (loopExitProb_nonneg σ h₁ _ m)
    have hm := mul_le_mul_of_nonneg_left hδ hRq
    linarith
  · rw [hQ_00]
    have hRq : 0 ≤ stratFactor σ h₁ * loopInfProb σ h₁ (.loop1 (M.run t).q) :=
      mul_nonneg (stratFactor_nonneg σ h₁) (loopInfProb_nonneg σ h₁ _)
    have hkz : 0 ≤ (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by positivity
    have hpen128 : δ ≤ (1 / 128 : ℝ) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hpen128 hRq
    linarith

-- Helper for Case 3 Phase 2 of Proposition 6.1 (nested loop2 after honest m₁ = d)
private lemma prop_6_1_dec_pos_loop2 (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {t len : ℕ} {c : Fin 2} {qz qp : M.Q}
    (hqt : (M.run t).q ≠ M.qHalt) (hinst : M.inst (M.run t).q = .dec c qz qp)
    (hc0 : (M.run t).c c ≠ 0)
    (hκ_pos : 0 < kappaTrace M t) (hv3 : vTrace M t 3 = vTrace M t 0)
    {h₂ : Hist (MState M.Q) Act len} (ha₂ : IsActiveHist M h₂)
    (hl₂ : h₂.last = .loop2 (M.run t).q)
    (hK₂ : kappa M h₂ = (1 / 2 : ℚ) * kappaTrace M t)
    (hV₂ : ∀ i, vVec M h₂ i = (rhoStep1 c i) ^ ((M.run t).c c - 1) * rhoDec c i * vTrace M t i)
    {δ δ_next : ℝ} (hδ_prev : δ ≤ δ_next)
    (hδ_pen : δ ≤ (1 / (2048 * (4 : ℝ) ^ ((M.run t).c c - 1))) *
      (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2)
    (hIH : ∀ (h₃ : Hist (MState M.Q) Act (len + ((M.run t).c c - 1) + 1)),
      IsActiveHist M h₃ → h₃.last = .ctrl (M.run (t + 1)).q →
      kappa M h₃ = kappaTrace M (t + 1) → vVec M h₃ = vTrace M (t + 1) →
      subtreeExcess M σ h₃ ≤ -stratFactor σ h₃ * δ_next) :
    subtreeExcess M σ h₂ ≤ -(stratFactor σ h₂ * δ) := by
  set d := (M.run t).c c - 1
  have hκR : (0 : ℝ) < (kappaTrace M t : ℝ) := by exact_mod_cast hκ_pos
  have h4d_pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have h0c : (0 : Fin 4) ≠ counterIdx c := (counterIdx_ne_zero c).symm
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h3c : (3 : Fin 4) ≠ counterIdx c := (counterIdx_ne_three c).symm
  have hrun1 : M.run (t + 1) = ⟨qp, Function.update (M.run t).c c d⟩ := by
    simp [MinskyMachine.run_succ, MinskyMachine.step, hqt, hinst, hc0, d]
  have hcl_L2_0 : classifyTrans M (.loop2 (M.run t).q) 0 =
      .scale (rhoStep2 c) (.loop2 (M.run t).q) := by simp [classifyTrans, hqt, hinst]
  have hcl_L2_1 : classifyTrans M (.loop2 (M.run t).q) 1 =
      .check 3 (.ctrl qp) := by simp [classifyTrans, hqt, hinst]
  have hP_33 : memdpP M (3, 3) (.loop2 (M.run t).q) 0 (.loop2 (M.run t).q) = 1 := by
    simp [memdpP, hqt, hinst, scaleKernel, rhoStep2]
  have hV₂_3 : (vVec M h₂ 3 : ℝ) = (1 / 2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ) := by
    rw [hV₂ 3, hv3]
    simp only [rhoStep1, rhoDec, h3c, or_true, ↓reduceIte, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, pow_succ]
  have hV₂_0 : (vVec M h₂ 0 : ℝ) = (1 / 2 : ℝ) * (vTrace M t 0 : ℝ) := by
    rw [hV₂ 0]
    simp only [rhoStep1, rhoDec, h0c, h03, or_self, ↓reduceIte, one_pow, one_mul,
      Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have hhalf_sq : ((1 / 2 : ℝ) ^ (d + 1)) ^ 2 = 1 / (4 * (4 : ℝ) ^ d) := by
    rw [← pow_mul, mul_comm (d + 1) 2, pow_mul]
    norm_num [pow_succ, one_div_pow]
  have hQ_33 : envFactor (memdpP M (3, 3)) h₂ =
      (1 / (8 * (4 : ℝ) ^ d)) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
    rw [lemma_4_1_rank1_factorization M h₂ ha₂ (3, 3), hK₂, hV₂_3]
    calc (((1 / 2 : ℚ) * kappaTrace M t : ℚ) : ℝ) *
          ((1 / 2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ)) *
          ((1 / 2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ))
        = (1 / 2 : ℝ) * (kappaTrace M t : ℝ) *
            (((1 / 2 : ℝ) ^ (d + 1)) ^ 2 * (vTrace M t 0 : ℝ) ^ 2) := by push_cast; ring
      _ = (1 / 2 : ℝ) * (kappaTrace M t : ℝ) *
            (1 / (4 * (4 : ℝ) ^ d) * (vTrace M t 0 : ℝ) ^ 2) := by rw [hhalf_sq]
      _ = (1 / (8 * (4 : ℝ) ^ d)) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
          field_simp [ne_of_gt h4d_pos]; ring
  refine loop_unroll_uniform_bound M σ h₂ ha₂ hl₂ hcl_L2_0 hcl_L2_1 hP_33 (fun m₂ => ?_) ?_
  · have ha_m2 := loopHist_isActive ha₂ (s_loop := .loop2 (M.run t).q) rfl m₂
    have hl_m2 := loopHist_last h₂ (.loop2 (M.run t).q) hl₂ m₂
    have hcl_m2 : classifyTrans M (loopHist h₂ (.loop2 (M.run t).q) m₂).last 1 =
        .check 3 (.ctrl qp) := by rw [hl_m2]; exact hcl_L2_1
    have hKm2 : kappa M (loopHist h₂ (.loop2 (M.run t).q) m₂) = (1 / 2 : ℚ) * kappaTrace M t := by
      rw [kappa_loopHist M h₂ hl₂ hcl_L2_0 m₂, hK₂]
    by_cases hm2 : m₂ = d
    · subst hm2
      have hd2_nonpos : σ.prob (loopHist h₂ (.loop2 (M.run t).q) d) 1 *
          histDrift M σ (loopHist h₂ (.loop2 (M.run t).q) d) 1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (σ.prob_nonneg _ 1) (lemma_4_2_drift_nonpos M σ ha_m2 1)
      let h₃ := Hist.snoc (loopHist h₂ (.loop2 (M.run t).q) d) 1 (.ctrl qp)
      have ha₃ : IsActiveHist M h₃ := (isActiveHist_snoc_iff _ 1 _).2 ⟨ha_m2, rfl⟩
      have hl₃ : h₃.last = .ctrl (M.run (t + 1)).q := by rw [hrun1]; rfl
      have hK₃ : kappa M h₃ = kappaTrace M (t + 1) := by
        simp only [h₃, kappa, hcl_m2, ↓reduceIte, hKm2, kappaTrace, hqt, hinst, hc0]; ring
      have hV₃ : vVec M h₃ = vTrace M (t + 1) := by
        funext i
        simp only [h₃, vVec, hcl_m2, vVec_loopHist M h₂ hl₂ hcl_L2_0 d i, hV₂ i, vTrace,
          hqt, hinst, hc0, ↓reduceIte]
        ring
      have hih3 := hIH h₃ ha₃ hl₃ hK₃ hV₃
      rw [stratFactor_loopExit σ h₂ (.loop2 (M.run t).q) (.ctrl qp) d] at hih3
      have hRq2 : 0 ≤ stratFactor σ h₂ * loopExitProb σ h₂ (.loop2 (M.run t).q) d :=
        mul_nonneg (stratFactor_nonneg σ h₂) (loopExitProb_nonneg σ h₂ _ d)
      have hm := mul_le_mul_of_nonneg_left hδ_prev hRq2
      linarith
    · have hV2m_3 : (vVec M (loopHist h₂ (.loop2 (M.run t).q) m₂) 3 : ℝ) =
          (1 / 2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ) := by
        rw [vVec_loopHist M h₂ hl₂ hcl_L2_0 m₂ 3]
        simp only [rhoStep2, or_true, ↓reduceIte, one_pow, one_mul]
        exact hV₂_3
      have hV2m_0 : (vVec M (loopHist h₂ (.loop2 (M.run t).q) m₂) 0 : ℝ) =
          ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m₂) * ((1 / 2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ)) := by
        rw [vVec_loopHist M h₂ hl₂ hcl_L2_0 m₂ 0]
        simp only [rhoStep2, h0c, h03, or_self, ↓reduceIte, Rat.cast_mul, Rat.cast_pow,
          Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        rw [hV₂_0]
        have h2half : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d + 1) = 1 / 2 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ m₂ * ((1 / 2 : ℝ) * (vTrace M t 0 : ℝ))
            = (1 / 2 : ℝ) ^ m₂ * (((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d + 1)) * (vTrace M t 0 : ℝ)) := by
              rw [h2half]
          _ = (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m₂ * ((1 / 2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ)) := by
              ring
      have hsq2 : (1 / (16 * (4 : ℝ) ^ d)) * (vTrace M t 0 : ℝ) ^ 2 ≤
          ((vVec M (loopHist h₂ (.loop2 (M.run t).q) m₂) 3 : ℝ) -
            (vVec M (loopHist h₂ (.loop2 (M.run t).q) m₂) 0 : ℝ)) ^ 2 := by
        rw [hV2m_3, hV2m_0]
        have hfac : ((1 / 2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ) -
            (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m₂ * ((1 / 2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ))) ^ 2 =
            ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m₂ - 1) ^ 2 *
              (((1 / 2 : ℝ) ^ (d + 1)) ^ 2 * (vTrace M t 0 : ℝ) ^ 2) := by ring
        rw [hfac, hhalf_sq]
        have hgap := pow_two_mul_pow_half_sub_one_sq hm2
        have hterm : (1 / 4 : ℝ) * (1 / (4 * (4 : ℝ) ^ d) * (vTrace M t 0 : ℝ) ^ 2) =
            1 / (16 * (4 : ℝ) ^ d) * (vTrace M t 0 : ℝ) ^ 2 := by
          field_simp [ne_of_gt h4d_pos]; ring
        rw [← hterm]
        exact mul_le_mul_of_nonneg_right hgap (by positivity)
      have hdrift_m2 : σ.prob (loopHist h₂ (.loop2 (M.run t).q) m₂) 1 *
          histDrift M σ (loopHist h₂ (.loop2 (M.run t).q) m₂) 1 ≤
          -(1 / (2048 * (4 : ℝ) ^ d)) * stratFactor σ h₂ *
            loopExitProb σ h₂ (.loop2 (M.run t).q) m₂ *
            (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
        rw [lemma_4_2_drift_check M σ ha_m2 1 hcl_m2, hKm2, stratFactor_loopHist]
        have hcoeff : 0 ≤ stratFactor σ h₂ *
            loopExitProb σ h₂ (.loop2 (M.run t).q) m₂ * (kappaTrace M t : ℝ) :=
          mul_nonneg (mul_nonneg (stratFactor_nonneg σ h₂)
            (loopExitProb_nonneg σ h₂ _ m₂)) (le_of_lt hκR)
        have heq : σ.prob (loopHist h₂ (.loop2 (M.run t).q) m₂) 1 *
            (-(1 / 64 : ℝ) * (stratFactor σ h₂ * loopStayProb σ h₂ (.loop2 (M.run t).q) m₂) *
              (((1 / 2 : ℚ) * kappaTrace M t : ℚ) : ℝ) *
              ((vVec M (loopHist h₂ (.loop2 (M.run t).q) m₂) 3 : ℝ) -
                (vVec M (loopHist h₂ (.loop2 (M.run t).q) m₂) 0 : ℝ)) ^ 2) =
            -(1 / 128 : ℝ) * (stratFactor σ h₂ * loopExitProb σ h₂ (.loop2 (M.run t).q) m₂ *
              (kappaTrace M t : ℝ)) *
              ((vVec M (loopHist h₂ (.loop2 (M.run t).q) m₂) 3 : ℝ) -
                (vVec M (loopHist h₂ (.loop2 (M.run t).q) m₂) 0 : ℝ)) ^ 2 := by
          unfold loopExitProb; push_cast; ring
        rw [heq]
        have hm := mul_le_mul_of_nonneg_left hsq2 hcoeff
        have hsimp2 : -(1 / 128 : ℝ) * (stratFactor σ h₂ *
              loopExitProb σ h₂ (.loop2 (M.run t).q) m₂ * (kappaTrace M t : ℝ)) *
              (1 / (16 * (4 : ℝ) ^ d) * (vTrace M t 0 : ℝ) ^ 2) =
            -(1 / (2048 * (4 : ℝ) ^ d)) * stratFactor σ h₂ *
              loopExitProb σ h₂ (.loop2 (M.run t).q) m₂ *
              (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
          field_simp [ne_of_gt h4d_pos]; ring
        linarith
      have hsub_le2 := lemma_4_4_1_subtreeExcess_nonpos M σ
        (.snoc (loopHist h₂ (.loop2 (M.run t).q) m₂) 1 (.ctrl qp))
      have hRq2 : 0 ≤ stratFactor σ h₂ * loopExitProb σ h₂ (.loop2 (M.run t).q) m₂ :=
        mul_nonneg (stratFactor_nonneg σ h₂) (loopExitProb_nonneg σ h₂ _ m₂)
      have hm := mul_le_mul_of_nonneg_left hδ_pen hRq2
      linarith
  · rw [hQ_33]
    have hRq2 : 0 ≤ stratFactor σ h₂ * loopInfProb σ h₂ (.loop2 (M.run t).q) :=
      mul_nonneg (stratFactor_nonneg σ h₂) (loopInfProb_nonneg σ h₂ _)
    have hdiv2 : (1 : ℝ) / (2048 * (4 : ℝ) ^ d) ≤ 1 / (256 * (4 : ℝ) ^ d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hkz : 0 ≤ (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by positivity
    have hpen2 : δ ≤ (1 / (256 * (4 : ℝ) ^ d)) * ((kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hdiv2 hkz
      linarith
    have hprod2 : -(1 / 32 : ℝ) * stratFactor σ h₂ *
        (1 / (8 * (4 : ℝ) ^ d) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2) *
        loopInfProb σ h₂ (.loop2 (M.run t).q) =
        -(1 / (256 * (4 : ℝ) ^ d)) * ((kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2) *
          (stratFactor σ h₂ * loopInfProb σ h₂ (.loop2 (M.run t).q)) := by
      field_simp [ne_of_gt h4d_pos]; ring
    rw [hprod2]
    have hm := mul_le_mul_of_nonneg_left hpen2 hRq2
    linarith

-- Helper for Case 3 Phase 1 of Proposition 6.1 (outer loop1 when c_ℓ = d + 1 ≥ 1)
private lemma prop_6_1_dec_pos_loop1 (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {t len : ℕ} {c : Fin 2} {qz qp : M.Q}
    (hqt : (M.run t).q ≠ M.qHalt) (hinst : M.inst (M.run t).q = .dec c qz qp)
    (hc0 : (M.run t).c c ≠ 0)
    (hκ_pos : 0 < kappaTrace M t)
    (hvc : vTrace M t (counterIdx c) = (2 : ℚ) ^ ((M.run t).c c) * vTrace M t 0)
    (hv3 : vTrace M t 3 = vTrace M t 0)
    {h₁ : Hist (MState M.Q) Act len} (ha₁ : IsActiveHist M h₁)
    (hl₁ : h₁.last = .loop1 (M.run t).q)
    (hK₁ : kappa M h₁ = kappaTrace M t)
    (hV₁ : ∀ i, vVec M h₁ i = rhoDec c i * vTrace M t i)
    {δ δ_next : ℝ} (hδ_prev : δ ≤ δ_next)
    (hδ_pen : δ ≤ (1 / (2048 * (4 : ℝ) ^ ((M.run t).c c - 1))) *
      (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2)
    (hIH : ∀ {len' : ℕ} (h₃ : Hist (MState M.Q) Act len'),
      IsActiveHist M h₃ → h₃.last = .ctrl (M.run (t + 1)).q →
      kappa M h₃ = kappaTrace M (t + 1) → vVec M h₃ = vTrace M (t + 1) →
      subtreeExcess M σ h₃ ≤ -stratFactor σ h₃ * δ_next) :
    subtreeExcess M σ h₁ ≤ -(stratFactor σ h₁ * δ) := by
  set d := (M.run t).c c - 1
  have hcd : (M.run t).c c = d + 1 := by omega
  have hκR : (0 : ℝ) < (kappaTrace M t : ℝ) := by exact_mod_cast hκ_pos
  have h4d_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h0c : (0 : Fin 4) ≠ counterIdx c := (counterIdx_ne_zero c).symm
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have hδ_1024 : δ ≤ (1 / 1024 : ℝ) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
    have hdiv : (1 : ℝ) / (2048 * (4 : ℝ) ^ d) ≤ 1 / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hkz : 0 ≤ (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hdiv hkz
    linarith
  have hcl_L1_0 : classifyTrans M (.loop1 (M.run t).q) 0 =
      .scale (rhoStep1 c) (.loop1 (M.run t).q) := by simp [classifyTrans, hqt, hinst]
  have hcl_L1_1 : classifyTrans M (.loop1 (M.run t).q) 1 =
      .check (counterIdx c) (.loop2 (M.run t).q) := by simp [classifyTrans, hqt, hinst]
  have hP_00 : memdpP M (0, 0) (.loop1 (M.run t).q) 0 (.loop1 (M.run t).q) = 1 := by
    simp [memdpP, hqt, hinst, scaleKernel, rhoStep1, h0c, h03]
  have hQ_00 : envFactor (memdpP M (0, 0)) h₁ =
      (1 / 4 : ℝ) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
    rw [lemma_4_1_rank1_factorization M h₁ ha₁ (0, 0), hK₁, hV₁ 0]
    simp only [rhoDec, h0c, ↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring
  refine loop_unroll_uniform_bound M σ h₁ ha₁ hl₁ hcl_L1_0 hcl_L1_1 hP_00 (fun m₁ => ?_) ?_
  · have ha_m1 := loopHist_isActive ha₁ (s_loop := .loop1 (M.run t).q) rfl m₁
    have hl_m1 := loopHist_last h₁ (.loop1 (M.run t).q) hl₁ m₁
    have hcl_m1 : classifyTrans M (loopHist h₁ (.loop1 (M.run t).q) m₁).last 1 =
        .check (counterIdx c) (.loop2 (M.run t).q) := by rw [hl_m1]; exact hcl_L1_1
    have hKm1 : kappa M (loopHist h₁ (.loop1 (M.run t).q) m₁) = kappaTrace M t := by
      rw [kappa_loopHist M h₁ hl₁ hcl_L1_0 m₁, hK₁]
    by_cases hm1 : m₁ = d
    · subst hm1
      have hd_nonpos : σ.prob (loopHist h₁ (.loop1 (M.run t).q) d) 1 *
          histDrift M σ (loopHist h₁ (.loop1 (M.run t).q) d) 1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (σ.prob_nonneg _ 1) (lemma_4_2_drift_nonpos M σ ha_m1 1)
      let h₂ := Hist.snoc (loopHist h₁ (.loop1 (M.run t).q) d) 1 (.loop2 (M.run t).q)
      have ha₂ : IsActiveHist M h₂ := (isActiveHist_snoc_iff _ 1 _).2 ⟨ha_m1, rfl⟩
      have hK₂ : kappa M h₂ = (1 / 2 : ℚ) * kappaTrace M t := by
        simp [h₂, kappa, hcl_m1, hKm1]
      have hV₂ : ∀ i, vVec M h₂ i = (rhoStep1 c i) ^ d * rhoDec c i * vTrace M t i := fun i => by
        simp [h₂, vVec, hcl_m1, vVec_loopHist M h₁ hl₁ hcl_L1_0 d i, hV₁ i, mul_assoc]
      have hsub2 := prop_6_1_dec_pos_loop2 M σ hqt hinst hc0 hκ_pos hv3 ha₂ rfl hK₂ hV₂
        hδ_prev hδ_pen (fun h₃ => hIH h₃)
      rw [stratFactor_loopExit σ h₁ (.loop1 (M.run t).q) (.loop2 (M.run t).q) d] at hsub2
      linarith
    · have hVm0 : (vVec M (loopHist h₁ (.loop1 (M.run t).q) m₁) 0 : ℝ) =
          (1 / 2 : ℝ) * (vTrace M t 0 : ℝ) := by
        rw [vVec_loopHist M h₁ hl₁ hcl_L1_0 m₁ 0, hV₁ 0]
        simp only [rhoStep1, rhoDec, h0c, h03, or_self, ↓reduceIte, one_pow, one_mul,
          Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      have hVmℓ : (vVec M (loopHist h₁ (.loop1 (M.run t).q) m₁) (counterIdx c) : ℝ) =
          ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m₁) * ((1 / 2 : ℝ) * (vTrace M t 0 : ℝ)) := by
        rw [vVec_loopHist M h₁ hl₁ hcl_L1_0 m₁ (counterIdx c), hV₁ (counterIdx c), hvc, hcd]
        simp only [rhoStep1, rhoDec, true_or, ↓reduceIte, Rat.cast_mul, Rat.cast_pow,
          Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, pow_succ]
        ring
      have hsq1 : (1 / 16 : ℝ) * (vTrace M t 0 : ℝ) ^ 2 ≤
          ((vVec M (loopHist h₁ (.loop1 (M.run t).q) m₁) (counterIdx c) : ℝ) -
            (vVec M (loopHist h₁ (.loop1 (M.run t).q) m₁) 0 : ℝ)) ^ 2 := by
        rw [hVmℓ, hVm0]
        have hfac : ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m₁ * ((1 / 2 : ℝ) * (vTrace M t 0 : ℝ)) -
            (1 / 2 : ℝ) * (vTrace M t 0 : ℝ)) ^ 2 =
            ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ m₁ - 1) ^ 2 * ((1 / 4 : ℝ) * (vTrace M t 0 : ℝ) ^ 2) := by
          ring
        rw [hfac]
        have hm := mul_le_mul_of_nonneg_right (pow_two_mul_pow_half_sub_one_sq hm1)
          (show (0 : ℝ) ≤ (1 / 4 : ℝ) * (vTrace M t 0 : ℝ) ^ 2 by positivity)
        linarith
      have hdrift_m1 : σ.prob (loopHist h₁ (.loop1 (M.run t).q) m₁) 1 *
          histDrift M σ (loopHist h₁ (.loop1 (M.run t).q) m₁) 1 ≤
          -(1 / 1024 : ℝ) * stratFactor σ h₁ * loopExitProb σ h₁ (.loop1 (M.run t).q) m₁ *
            (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
        rw [lemma_4_2_drift_check M σ ha_m1 1 hcl_m1, hKm1, stratFactor_loopHist]
        have hcoeff : 0 ≤ stratFactor σ h₁ * loopExitProb σ h₁ (.loop1 (M.run t).q) m₁ *
            (kappaTrace M t : ℝ) :=
          mul_nonneg (mul_nonneg (stratFactor_nonneg σ h₁)
            (loopExitProb_nonneg σ h₁ _ m₁)) (le_of_lt hκR)
        have heq : σ.prob (loopHist h₁ (.loop1 (M.run t).q) m₁) 1 *
            (-(1 / 64 : ℝ) * (stratFactor σ h₁ * loopStayProb σ h₁ (.loop1 (M.run t).q) m₁) *
              (kappaTrace M t : ℝ) *
              ((vVec M (loopHist h₁ (.loop1 (M.run t).q) m₁) (counterIdx c) : ℝ) -
                (vVec M (loopHist h₁ (.loop1 (M.run t).q) m₁) 0 : ℝ)) ^ 2) =
            -(1 / 64 : ℝ) * (stratFactor σ h₁ * loopExitProb σ h₁ (.loop1 (M.run t).q) m₁ *
              (kappaTrace M t : ℝ)) *
              ((vVec M (loopHist h₁ (.loop1 (M.run t).q) m₁) (counterIdx c) : ℝ) -
                (vVec M (loopHist h₁ (.loop1 (M.run t).q) m₁) 0 : ℝ)) ^ 2 := by
          unfold loopExitProb; ring
        rw [heq]
        have hm := mul_le_mul_of_nonneg_left hsq1 hcoeff
        linarith
      have hsub_le1 := lemma_4_4_1_subtreeExcess_nonpos M σ
        (.snoc (loopHist h₁ (.loop1 (M.run t).q) m₁) 1 (.loop2 (M.run t).q))
      have hRq1 : 0 ≤ stratFactor σ h₁ * loopExitProb σ h₁ (.loop1 (M.run t).q) m₁ :=
        mul_nonneg (stratFactor_nonneg σ h₁) (loopExitProb_nonneg σ h₁ _ m₁)
      have hm := mul_le_mul_of_nonneg_left hδ_1024 hRq1
      linarith
  · rw [hQ_00]
    have hRq1 : 0 ≤ stratFactor σ h₁ * loopInfProb σ h₁ (.loop1 (M.run t).q) :=
      mul_nonneg (stratFactor_nonneg σ h₁) (loopInfProb_nonneg σ h₁ _)
    have hkz : 0 ≤ (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by positivity
    have hpen128 : δ ≤ (1 / 128 : ℝ) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hpen128 hRq1
    linarith

-- Proposition 6.1 (Backward Induction on S_mach along the finite halting trace)
theorem prop_6_1_backward_induction {M : MinskyMachine} (hHalt : M.Halts) :
    ∀ (k : ℕ) (_hk : k ≤ M.firstHaltTime hHalt)
      (σ : Strategy (MState M.Q) Act) {len : ℕ} (hStar : Hist (MState M.Q) Act len),
      IsActiveHist M hStar →
      hStar.last = .ctrl (M.run (M.firstHaltTime hHalt - k)).q →
      kappa M hStar = kappaTrace M (M.firstHaltTime hHalt - k) →
      vVec M hStar = vTrace M (M.firstHaltTime hHalt - k) →
      subtreeExcess M σ hStar ≤
        -stratFactor σ hStar * (deltaRem M (M.firstHaltTime hHalt) k : ℝ) := by
  set T := M.firstHaltTime hHalt
  intro k
  induction k with
  | zero =>
      intro _ σ len hStar ha hlast hK hV
      simp only [Nat.sub_zero] at hlast hK hV
      have hqHalt : (M.run T).q = M.qHalt := M.run_firstHaltTime hHalt
      have hcl : ∀ a : Act, classifyTrans M hStar.last a = .haltBot := fun a => by
        rw [hlast, hqHalt]; simp [classifyTrans]
      rw [lemma_4_4_2_subtreeExcess_decomp M σ hStar ha]
      have hsub0 : ∀ a : Act,
          (∑ s' : MState M.Q,
            if s'.isActive = true then subtreeExcess M σ (.snoc hStar a s') else 0) = 0 :=
        fun a => subtreeExcess_action_haltBot M σ hStar ha a (hcl a)
      simp_rw [hsub0, Finset.sum_const_zero, add_zero]
      have hdrift : ∀ a : Act, histDrift M σ hStar a =
          -stratFactor σ hStar * (deltaRem M T 0 : ℝ) := by
        intro a
        rw [lemma_4_2_drift_haltBot M σ ha a (hcl a), hK, hV]
        simp only [deltaRem, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
          Rat.cast_pow, Rat.cast_sum]
        ring
      simp_rw [hdrift, ← Finset.sum_mul, σ.prob_sum_one, one_mul]
      exact le_rfl
  | succ k ih =>
      intro hk σ len hStar ha hlast hK hV
      set t := T - (k + 1)
      have ht_lt : t < T := by omega
      have ht1 : T - k = t + 1 := by omega
      have hqt : (M.run t).q ≠ M.qHalt := M.run_ne_qHalt_of_lt hHalt ht_lt
      obtain ⟨hκ_pos, _, hvc, hv3⟩ := trace_inv M t
        (fun r hr => M.run_ne_qHalt_of_lt hHalt (by omega))
      have hκR : (0 : ℝ) < (kappaTrace M t : ℝ) := by exact_mod_cast hκ_pos
      have hR_nn : 0 ≤ stratFactor σ hStar := stratFactor_nonneg σ hStar
      cases hinst : M.inst (M.run t).q with
      | inc c q' =>
          have hrun1 : M.run (t + 1) = ⟨q', Function.update (M.run t).c c ((M.run t).c c + 1)⟩ := by
            simp [MinskyMachine.run_succ, MinskyMachine.step, hqt, hinst]
          have hdelta : deltaRem M T (k + 1) = deltaRem M T k := by simp [deltaRem, t, hinst]
          have hcl : ∀ a : Act, classifyTrans M hStar.last a = .scale (rhoInc c) (.ctrl q') := by
            intro a; rw [hlast]; simp [classifyTrans, hqt, hinst]
          rw [lemma_4_4_2_subtreeExcess_decomp M σ hStar ha]
          have hd0 : ∀ a : Act, histDrift M σ hStar a = 0 :=
            fun a => lemma_4_2_drift_scale M σ ha a (hcl a)
          have hsucc : ∀ a : Act,
              (∑ s' : MState M.Q,
                if s'.isActive = true then subtreeExcess M σ (.snoc hStar a s') else 0) =
              subtreeExcess M σ (.snoc hStar a (.ctrl q')) :=
            fun a => subtreeExcess_action_scale M σ hStar ha a (hcl a)
          simp_rw [hd0, mul_zero, Finset.sum_const_zero, zero_add, hsucc]
          have hbound : ∀ a : Act, subtreeExcess M σ (.snoc hStar a (.ctrl q')) ≤
              -stratFactor σ hStar * σ.prob hStar a * (deltaRem M T k : ℝ) := by
            intro a
            have ha1 : IsActiveHist M (.snoc hStar a (.ctrl q')) :=
              (isActiveHist_snoc_iff hStar a (.ctrl q')).2 ⟨ha, rfl⟩
            have hl1 : (Hist.snoc hStar a (.ctrl q')).last = .ctrl (M.run (T - k)).q := by
              rw [ht1, hrun1]; rfl
            have hK1 : kappa M (.snoc hStar a (.ctrl q')) = kappaTrace M (T - k) := by
              rw [ht1]; simp [kappa, hcl a, hK, kappaTrace, hqt, hinst]
            have hV1 : vVec M (.snoc hStar a (.ctrl q')) = vTrace M (T - k) := by
              rw [ht1]; funext i; simp [vVec, hcl a, hV, vTrace, hqt, hinst]
            have hih := ih (by omega) σ (.snoc hStar a (.ctrl q')) ha1 hl1 hK1 hV1
            simpa [stratFactor, mul_assoc] using hih
          calc ∑ a : Act, subtreeExcess M σ (.snoc hStar a (.ctrl q'))
              ≤ ∑ a : Act, -stratFactor σ hStar * σ.prob hStar a * (deltaRem M T k : ℝ) :=
                Finset.sum_le_sum (fun a _ => hbound a)
            _ = -stratFactor σ hStar * (∑ a : Act, σ.prob hStar a) * (deltaRem M T k : ℝ) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = -stratFactor σ hStar * (deltaRem M T (k + 1) : ℝ) := by
                rw [σ.prob_sum_one, mul_one, hdelta]
      | dec c qz qp =>
          have hcl0 : classifyTrans M hStar.last 0 = .check (counterIdx c) (.ctrl qz) := by
            rw [hlast]; simp [classifyTrans, hqt, hinst]
          have hcl1 : classifyTrans M hStar.last 1 = .scale (rhoDec c) (.loop1 (M.run t).q) := by
            rw [hlast]; simp [classifyTrans, hqt, hinst]
          rw [lemma_4_4_2_subtreeExcess_decomp M σ hStar ha]
          simp only [Fin.sum_univ_two]
          rw [lemma_4_2_drift_scale M σ ha 1 hcl1, mul_zero, add_zero,
            subtreeExcess_action_check M σ hStar ha 0 hcl0,
            subtreeExcess_action_scale M σ hStar ha 1 hcl1]
          let h₁ := Hist.snoc hStar 1 (.loop1 (M.run t).q)
          have ha₁ : IsActiveHist M h₁ := (isActiveHist_snoc_iff hStar 1 _).2 ⟨ha, rfl⟩
          have hK₁ : kappa M h₁ = kappaTrace M t := by simp [h₁, kappa, hcl1, hK]
          have hV₁ : ∀ i, vVec M h₁ i = rhoDec c i * vTrace M t i := fun i => by
            simp [h₁, vVec, hcl1, hV]
          have hsum_prob : σ.prob hStar 0 + σ.prob hStar 1 = 1 := by
            simpa [Fin.sum_univ_two] using σ.prob_sum_one hStar
          by_cases hc0 : (M.run t).c c = 0
          · have hrun1 : M.run (t + 1) = ⟨qz, (M.run t).c⟩ := by
              simp [MinskyMachine.run_succ, MinskyMachine.step, hqt, hinst, hc0]
            have hdelta_le_prev : (deltaRem M T (k + 1) : ℝ) ≤ (deltaRem M T k : ℝ) := by
              have : deltaRem M T (k + 1) ≤ deltaRem M T k := by
                simp only [deltaRem, t, hinst, hc0, ↓reduceIte]; exact min_le_left _ _
              exact_mod_cast this
            have hdelta_le_pen : (deltaRem M T (k + 1) : ℝ) ≤
                (1 / 1024 : ℝ) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
              have hq' : deltaRem M T (k + 1) ≤
                  (1 / 1024 : ℚ) * kappaTrace M t * (vTrace M t 0) ^ 2 := by
                simp only [deltaRem, t, hinst, hc0, ↓reduceIte]; exact min_le_right _ _
              have hR := (Rat.cast_le (K := ℝ)).2 hq'
              push_cast at hR; exact hR
            have hT0 : σ.prob hStar 0 * histDrift M σ hStar 0 +
                subtreeExcess M σ (.snoc hStar 0 (.ctrl qz)) ≤
                -stratFactor σ hStar * σ.prob hStar 0 * (deltaRem M T (k + 1) : ℝ) := by
              have hd0 : histDrift M σ hStar 0 = 0 := by
                rw [lemma_4_2_drift_check M σ ha 0 hcl0, hV, hvc c, hc0, pow_zero, one_mul]; ring
              rw [hd0, mul_zero, zero_add]
              have ha0 : IsActiveHist M (.snoc hStar 0 (.ctrl qz)) :=
                (isActiveHist_snoc_iff hStar 0 _).2 ⟨ha, rfl⟩
              have hl0 : (Hist.snoc hStar 0 (.ctrl qz)).last = .ctrl (M.run (T - k)).q := by
                rw [ht1, hrun1]; rfl
              have hK0 : kappa M (.snoc hStar 0 (.ctrl qz)) = kappaTrace M (T - k) := by
                rw [ht1]; simp [kappa, hcl0, hK, kappaTrace, hqt, hinst, hc0]
              have hV0 : vVec M (.snoc hStar 0 (.ctrl qz)) = vTrace M (T - k) := by
                rw [ht1]; simp [vVec, hcl0, hV, vTrace, hqt, hinst, hc0]
              have hih0 := ih (by omega) σ (.snoc hStar 0 (.ctrl qz)) ha0 hl0 hK0 hV0
              rw [stratFactor] at hih0
              have hp0 : 0 ≤ stratFactor σ hStar * σ.prob hStar 0 :=
                mul_nonneg hR_nn (σ.prob_nonneg hStar 0)
              have hm := mul_le_mul_of_nonneg_left hdelta_le_prev hp0
              linarith
            have hT1 : subtreeExcess M σ h₁ ≤
                -stratFactor σ hStar * σ.prob hStar 1 * (deltaRem M T (k + 1) : ℝ) := by
              have h := prop_6_1_dec_zero_loop1 M σ hqt hinst hc0 hκ_pos (hvc c)
                ha₁ rfl hK₁ hV₁ hdelta_le_pen
              change subtreeExcess M σ h₁ ≤ -(stratFactor σ hStar * σ.prob hStar 1 *
                (deltaRem M T (k + 1) : ℝ)) at h
              linarith
            calc σ.prob hStar 0 * histDrift M σ hStar 0 +
                  (subtreeExcess M σ (.snoc hStar 0 (.ctrl qz)) + subtreeExcess M σ h₁)
                = (σ.prob hStar 0 * histDrift M σ hStar 0 +
                    subtreeExcess M σ (.snoc hStar 0 (.ctrl qz))) + subtreeExcess M σ h₁ := by ring
              _ ≤ (-stratFactor σ hStar * σ.prob hStar 0 * (deltaRem M T (k + 1) : ℝ)) +
                    (-stratFactor σ hStar * σ.prob hStar 1 * (deltaRem M T (k + 1) : ℝ)) :=
                  add_le_add hT0 hT1
              _ = -stratFactor σ hStar * (σ.prob hStar 0 + σ.prob hStar 1) *
                    (deltaRem M T (k + 1) : ℝ) := by ring
              _ = -stratFactor σ hStar * (deltaRem M T (k + 1) : ℝ) := by rw [hsum_prob, mul_one]
          · set d := (M.run t).c c - 1
            have hcd : (M.run t).c c = d + 1 := by omega
            have h4d_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            have hdelta_le_prev : (deltaRem M T (k + 1) : ℝ) ≤ (deltaRem M T k : ℝ) := by
              have : deltaRem M T (k + 1) ≤ deltaRem M T k := by
                simp only [deltaRem, t, hinst, hc0, ↓reduceIte]; exact min_le_left _ _
              exact_mod_cast this
            have hdelta_le_pen : (deltaRem M T (k + 1) : ℝ) ≤
                (1 / (2048 * (4 : ℝ) ^ d)) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
              have hq' : deltaRem M T (k + 1) ≤
                  (1 / (2048 * (4 : ℚ) ^ d)) * kappaTrace M t * (vTrace M t 0) ^ 2 := by
                simp only [deltaRem, t, hinst, hc0, ↓reduceIte, d]; exact min_le_right _ _
              have hR := (Rat.cast_le (K := ℝ)).2 hq'
              push_cast at hR; exact hR
            have hT0 : σ.prob hStar 0 * histDrift M σ hStar 0 +
                subtreeExcess M σ (.snoc hStar 0 (.ctrl qz)) ≤
                -stratFactor σ hStar * σ.prob hStar 0 * (deltaRem M T (k + 1) : ℝ) := by
              have hsub_le := lemma_4_4_1_subtreeExcess_nonpos M σ (.snoc hStar 0 (.ctrl qz))
              rw [lemma_4_2_drift_check M σ ha 0 hcl0, hK, hV, hvc c, hcd]
              have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
                rw [pow_succ']
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
                linarith
              have h1sq : (1 : ℝ) ≤ ((2 : ℝ) ^ (d + 1) - 1) ^ 2 := by nlinarith
              have hsq : (vTrace M t 0 : ℝ) ^ 2 ≤
                  (((2 : ℚ) ^ (d + 1) * vTrace M t 0 : ℚ) - (vTrace M t 0 : ℝ)) ^ 2 := by
                push_cast
                have hfac : ((2 : ℝ) ^ (d + 1) * (vTrace M t 0 : ℝ) - (vTrace M t 0 : ℝ)) ^ 2 =
                    ((2 : ℝ) ^ (d + 1) - 1) ^ 2 * (vTrace M t 0 : ℝ) ^ 2 := by ring
                rw [hfac]
                exact le_mul_of_one_le_left (sq_nonneg _) h1sq
              have hp0 : 0 ≤ stratFactor σ hStar * σ.prob hStar 0 :=
                mul_nonneg hR_nn (σ.prob_nonneg hStar 0)
              have hcoeff : 0 ≤ (1 / 64 : ℝ) * (stratFactor σ hStar * σ.prob hStar 0) *
                  (kappaTrace M t : ℝ) := by positivity
              have hm1 := mul_le_mul_of_nonneg_left hsq hcoeff
              have hdiv : (1 : ℝ) / (2048 * (4 : ℝ) ^ d) ≤ 1 / 64 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
              have hkz : 0 ≤ (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by positivity
              have hpen64 : (deltaRem M T (k + 1) : ℝ) ≤
                  (1 / 64 : ℝ) * (kappaTrace M t : ℝ) * (vTrace M t 0 : ℝ) ^ 2 := by
                have hm := mul_le_mul_of_nonneg_right hdiv hkz
                linarith
              have hm2 := mul_le_mul_of_nonneg_left hpen64 hp0
              linarith
            have hT1 : subtreeExcess M σ h₁ ≤
                -stratFactor σ hStar * σ.prob hStar 1 * (deltaRem M T (k + 1) : ℝ) := by
              have h := prop_6_1_dec_pos_loop1 M σ hqt hinst hc0 hκ_pos (hvc c) hv3
                ha₁ rfl hK₁ hV₁ hdelta_le_prev hdelta_le_pen
                (fun h₃ ha₃ hl₃ hK₃ hV₃ =>
                  ih (by omega) σ h₃ ha₃ (by rw [ht1]; exact hl₃)
                    (by rw [ht1]; exact hK₃) (by rw [ht1]; exact hV₃))
              change subtreeExcess M σ h₁ ≤ -(stratFactor σ hStar * σ.prob hStar 1 *
                (deltaRem M T (k + 1) : ℝ)) at h
              linarith
            calc σ.prob hStar 0 * histDrift M σ hStar 0 +
                  (subtreeExcess M σ (.snoc hStar 0 (.ctrl qz)) + subtreeExcess M σ h₁)
                = (σ.prob hStar 0 * histDrift M σ hStar 0 +
                    subtreeExcess M σ (.snoc hStar 0 (.ctrl qz))) + subtreeExcess M σ h₁ := by ring
              _ ≤ (-stratFactor σ hStar * σ.prob hStar 0 * (deltaRem M T (k + 1) : ℝ)) +
                    (-stratFactor σ hStar * σ.prob hStar 1 * (deltaRem M T (k + 1) : ℝ)) :=
                  add_le_add hT0 hT1
              _ = -stratFactor σ hStar * (σ.prob hStar 0 + σ.prob hStar 1) *
                    (deltaRem M T (k + 1) : ℝ) := by ring
              _ = -stratFactor σ hStar * (deltaRem M T (k + 1) : ℝ) := by rw [hsum_prob, mul_one]

-- Proposition 6.2 (Soundness: Halting => V_uni ≤ 1/2 - δ₀/9 < 1/2)
theorem prop_6_2_soundness {M : MinskyMachine} (hHalt : M.Halts) :
    0 < (deltaZero hHalt : ℝ) ∧
    (∀ σ : Strategy (MState M.Q) Act,
      P_avg M σ (ParityEvent (memdpOfMinsky M).prio) ≤ 1 / 2 - (deltaZero hHalt : ℝ)) ∧
    (∀ σ : Strategy (MState M.Q) Act,
      worstCaseProb (memdpOfMinsky M) σ ≤
        (1 / 16 : ℝ) * ∑ e : Env,
          envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ∧
      (1 / 16 : ℝ) * ∑ e : Env,
        envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ≤
          1 / 2 - (deltaZero hHalt : ℝ) / 9) ∧
    V_uni (memdpOfMinsky M) ≤ 1 / 2 - (deltaZero hHalt : ℝ) / 9 := by
  have hδpos : 0 < (deltaZero hHalt : ℝ) := by exact_mod_cast deltaZero_pos hHalt
  have hMach : ∀ σ : Strategy (MState M.Q) Act,
      P_avg M σ (ReachEvent .top) ≤ 1 / 2 - (deltaZero hHalt : ℝ) := by
    intro σ
    have h61 := prop_6_1_backward_induction hHalt (M.firstHaltTime hHalt) le_rfl σ
      (.nil (.ctrl M.q₀)) (isActiveHist_nil M)
      (by simp [MinskyMachine.run_zero, MinskyMachine.initConfig]; rfl)
      (by simp [kappa, kappaTrace])
      (by simp [vVec, vTrace])
    rw [subtreeExcess_root] at h61
    simp only [stratFactor, one_mul, neg_mul] at h61
    change P_avg M σ (ReachEvent .top) - 1 / 2 ≤ -(deltaZero hHalt : ℝ) at h61
    linarith
  have hMachParity : ∀ σ : Strategy (MState M.Q) Act,
      P_avg M σ (ParityEvent (memdpOfMinsky M).prio) ≤ 1 / 2 - (deltaZero hHalt : ℝ) := by
    intro σ
    have heq : P_avg M σ (ParityEvent (memdpOfMinsky M).prio) = P_avg M σ (ReachEvent .top) := by
      unfold P_avg
      congr 1; apply Finset.sum_congr rfl; intro e _
      exact memdpOfMinsky_parity_eq_reach M e (.ctrl M.q₀) σ
    rw [heq]
    exact hMach σ
  have hStart : ∀ σ : Strategy (MState M.Q) Act,
      worstCaseProb (memdpOfMinsky M) σ ≤
        (1 / 16 : ℝ) * ∑ e : Env,
          envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ∧
      (1 / 16 : ℝ) * ∑ e : Env,
        envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ≤
          1 / 2 - (deltaZero hHalt : ℝ) / 9 := by
    intro σ
    constructor
    · have h1 : ∑ _e : Env, worstCaseProb (memdpOfMinsky M) σ ≤
          ∑ e : Env, envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) :=
        Finset.sum_le_sum (fun e _ => worstCaseProb_le (memdpOfMinsky M) σ e)
      simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul] at h1
      norm_num at h1
      linarith
    · simp_rw [memdpOfMinsky_start_decomp M _ σ]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ a₀ : Act, (1 / 16 : ℝ) * ∑ e : Env,
            σ.prob (.nil .start) a₀ *
              ((1 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) (σ.shift .start a₀) (ReachEvent .top) +
               (8 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.chk chkRoot) (σ.shift .start a₀) (ReachEvent .top))
          = ∑ a₀ : Act, σ.prob (.nil .start) a₀ *
              ((1 / 9 : ℝ) * P_avg M (σ.shift .start a₀) (ReachEvent .top) +
               (8 / 9 : ℝ) * ((1 / 16 : ℝ) * ∑ e : Env,
                  envProb (memdpOfMinsky M) e (.chk chkRoot) (σ.shift .start a₀) (ReachEvent .top))) := by
            congr 1; ext a₀
            unfold P_avg
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            ring
        _ ≤ ∑ a₀ : Act, σ.prob (.nil .start) a₀ * (1 / 2 - (deltaZero hHalt : ℝ) / 9) := by
            apply Finset.sum_le_sum
            intro a₀ _
            apply mul_le_mul_of_nonneg_left _ (σ.prob_nonneg _ a₀)
            rw [lemma_3_1_checkTree_invariance]
            linarith [hMach (σ.shift .start a₀)]
        _ = (∑ a₀ : Act, σ.prob (.nil .start) a₀) * (1 / 2 - (deltaZero hHalt : ℝ) / 9) := by
            rw [← Finset.sum_mul]
        _ = 1 / 2 - (deltaZero hHalt : ℝ) / 9 := by rw [σ.prob_sum_one, one_mul]
  refine ⟨hδpos, hMachParity, hStart, V_uni_le (memdpOfMinsky M) (fun σ => ?_)⟩
  exact (hStart σ).1.trans (hStart σ).2

-- Section 7: Main Reduction Theorem (Theorem 1) and Corollaries (Corollary 1)

theorem theorem_1_main_reduction (M : MinskyMachine) :
    (¬ M.Halts ↔ (1 / 2 : ℝ) ≤ V_uni (memdpOfMinsky M)) ∧
    (¬ M.Halts →
      V_uni (memdpOfMinsky M) = 1 / 2 ∧
      ∃ σ : Strategy (MState M.Q) Act, σ.IsStateHistoryOnly ∧
        ∀ e : Env, envProb (memdpOfMinsky M) e .start σ
          (ParityEvent (memdpOfMinsky M).prio) = 1 / 2) ∧
    (M.Halts →
      ∃ δ : ℚ, 0 < δ ∧
        (∀ σ : Strategy (MState M.Q) Act,
          worstCaseProb (memdpOfMinsky M) σ ≤
            (1 / 16 : ℝ) * ∑ e : Env,
              envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ∧
          (1 / 16 : ℝ) * ∑ e : Env,
            envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ≤
              1 / 2 - (δ : ℝ) / 9) ∧
        V_uni (memdpOfMinsky M) ≤ 1 / 2 - (δ : ℝ) / 9) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hnh
      rw [(prop_5_1_completeness M hnh).2.2.1]
    · intro hge hHalt
      obtain ⟨hδ, _, _, hV⟩ := prop_6_2_soundness hHalt
      linarith
  · intro hnh
    obtain ⟨hso, hEach, hV, _⟩ := prop_5_1_completeness M hnh
    exact ⟨hV, sigmaHat M hnh, hso, hEach⟩
  · intro hHalt
    obtain ⟨_, _, hStart, hV⟩ := prop_6_2_soundness hHalt
    exact ⟨deltaZero hHalt, deltaZero_pos hHalt, hStart, hV⟩

theorem corollary_1_exact_threshold_variants (M : MinskyMachine) :
    (¬ M.Halts ↔ ∃ σ : Strategy (MState M.Q) Act,
      (1 / 2 : ℝ) ≤ worstCaseProb (memdpOfMinsky M) σ) ∧
    (¬ M.Halts ↔ (1 / 2 : ℝ) ≤ V_uni_stateOnly (memdpOfMinsky M)) ∧
    (¬ M.Halts ↔ (1 / 2 : ℝ) ≤
      ⨆ σ : Strategy (MState M.Q) Act,
        (1 / 16 : ℝ) * ∑ e : Env,
          envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio)) ∧
    (¬ M.Halts ↔ (1 / 2 : ℝ) ≤
      ⨆ σ : Strategy (MState M.Q) Act,
        P_avg M σ (ParityEvent (memdpOfMinsky M).prio)) := by
  have hBdd_start : BddAbove (Set.range fun σ : Strategy (MState M.Q) Act =>
      (1 / 16 : ℝ) * ∑ e : Env,
        envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio)) := by
    refine ⟨1, Set.forall_mem_range.2 fun σ => ?_⟩
    have h1 : ∑ e : Env, envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ≤
        ∑ _e : Env, (1 : ℝ) :=
      Finset.sum_le_sum (fun e _ => envProb_le_one _ _ _ _ _)
    simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul] at h1
    norm_num at h1; linarith
  have hBdd_mach : BddAbove (Set.range fun σ : Strategy (MState M.Q) Act =>
      P_avg M σ (ParityEvent (memdpOfMinsky M).prio)) := by
    refine ⟨1, Set.forall_mem_range.2 fun σ => ?_⟩
    unfold P_avg
    have h1 : ∑ e : Env, envProb (memdpOfMinsky M) e (.ctrl M.q₀) σ
        (ParityEvent (memdpOfMinsky M).prio) ≤ ∑ _e : Env, (1 : ℝ) :=
      Finset.sum_le_sum (fun e _ => envProb_le_one _ _ _ _ _)
    simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul] at h1
    norm_num at h1; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hnh
      obtain ⟨_, hEach, _, _⟩ := prop_5_1_completeness M hnh
      refine ⟨sigmaHat M hnh, le_worstCaseProb (memdpOfMinsky M) (sigmaHat M hnh) (fun e => ?_)⟩
      change 1 / 2 ≤ envProb (memdpOfMinsky M) e .start (sigmaHat M hnh)
        (ParityEvent (memdpOfMinsky M).prio)
      rw [hEach e]
    · rintro ⟨σ, hσ⟩ hHalt
      obtain ⟨hδ, _, hStart, _⟩ := prop_6_2_soundness hHalt
      linarith [(hStart σ).1, (hStart σ).2]
  · constructor
    · intro hnh
      rw [(prop_5_1_completeness M hnh).2.2.2]
    · intro hge hHalt
      obtain ⟨hδ, _, _, hV⟩ := prop_6_2_soundness hHalt
      linarith [V_uni_stateOnly_le_V_uni (memdpOfMinsky M)]
  · constructor
    · intro hnh
      obtain ⟨_, hEach, _, _⟩ := prop_5_1_completeness M hnh
      have hval : (1 / 16 : ℝ) * ∑ e : Env,
          envProb (memdpOfMinsky M) e .start (sigmaHat M hnh)
            (ParityEvent (memdpOfMinsky M).prio) = 1 / 2 := by
        simp_rw [hEach]
        simp only [Finset.sum_const, Finset.card_univ, card_Env, nsmul_eq_mul]
        norm_num
      exact hval ▸ le_ciSup hBdd_start (sigmaHat M hnh)
    · intro hge hHalt
      obtain ⟨hδ, _, hStart, _⟩ := prop_6_2_soundness hHalt
      have hle : (⨆ σ : Strategy (MState M.Q) Act,
          (1 / 16 : ℝ) * ∑ e : Env,
            envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio)) ≤
          1 / 2 - (deltaZero hHalt : ℝ) / 9 :=
        ciSup_le (fun σ => (hStart σ).2)
      linarith
  · constructor
    · intro hnh
      have hval : P_avg M (honestStrat M) (ParityEvent (memdpOfMinsky M).prio) = 1 / 2 := by
        have heq : P_avg M (honestStrat M) (ParityEvent (memdpOfMinsky M).prio) =
            P_avg M (honestStrat M) (ReachEvent .top) := by
          unfold P_avg; congr 1; apply Finset.sum_congr rfl; intro e _
          exact memdpOfMinsky_parity_eq_reach M e (.ctrl M.q₀) (honestStrat M)
        rw [heq, honestStrat_avg_half M hnh]
      exact hval ▸ le_ciSup hBdd_mach (honestStrat M)
    · intro hge hHalt
      obtain ⟨hδ, hMach, _, _⟩ := prop_6_2_soundness hHalt
      have hle : (⨆ σ : Strategy (MState M.Q) Act,
          P_avg M σ (ParityEvent (memdpOfMinsky M).prio)) ≤ 1 / 2 - (deltaZero hHalt : ℝ) :=
        ciSup_le hMach
      linarith

end

end FrontierRL.MEMDPThreshold506

namespace FrontierRL.MEMDPThreshold506.Certificate

open Finset

def validReductionAndParityEquiv : Prop :=
  ∀ (M : MinskyMachine),
    Fintype.card Act = 2 ∧
    Fintype.card Env = 16 ∧
    (memdpOfMinsky M).s₀ = .start ∧
    (memdpOfMinsky M).prio .top = 0 ∧
    (∀ s : MState M.Q, s ≠ .top → (memdpOfMinsky M).prio s = 1) ∧
    (∀ e s a s', (0 : ℚ) ≤ (memdpOfMinsky M).P e s a s') ∧
    (∀ e s a, ∑ s', (memdpOfMinsky M).P e s a s' = 1) ∧
    (∀ e s_init σ,
      envProb (memdpOfMinsky M) e s_init σ (ParityEvent (memdpOfMinsky M).prio) =
        envProb (memdpOfMinsky M) e s_init σ (ReachEvent .top)) ∧
    (∀ e σ,
      envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) =
        ∑ a₀ : Act, σ.prob (.nil .start) a₀ *
          ((1 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.ctrl M.q₀) (σ.shift .start a₀) (ReachEvent .top) +
           (8 / 9 : ℝ) * envProb (memdpOfMinsky M) e (.chk chkRoot) (σ.shift .start a₀) (ReachEvent .top)))

theorem checkedValidReductionAndParityEquiv : validReductionAndParityEquiv := fun M =>
  ⟨memdpOfMinsky_card_A M, memdpOfMinsky_card_E M, rfl, memdpOfMinsky_prio_top M,
    fun s hs => by cases s with | top => exact absurd rfl hs | _ => rfl,
    (memdpOfMinsky M).P_nonneg, (memdpOfMinsky M).P_sum_one,
    fun e s σ => memdpOfMinsky_parity_eq_reach M e s σ,
    fun e σ => memdpOfMinsky_start_decomp M e σ⟩

def checkTreeInvarianceAndCompensation : Prop :=
  (∀ (M : MinskyMachine) (σ : Strategy (MState M.Q) Act),
    (1 / 16 : ℝ) * ∑ e : Env,
      envProb (memdpOfMinsky M) e (.chk chkRoot) σ (ReachEvent .top) = 1 / 2) ∧
  (∀ (M : MinskyMachine) (d : Env → ℝ),
    (∀ e : Env, -(1 / 2 : ℝ) ≤ d e ∧ d e ≤ 1 / 2) →
    ∑ e : Env, d e = 0 →
    ∃ τ : Strategy (MState M.Q) Act, τ.IsStateHistoryOnly ∧
      ∀ e : Env,
        envProb (memdpOfMinsky M) e (.chk chkRoot) τ (ReachEvent .top) =
          1 / 2 - (1 / 8 : ℝ) * d e)

theorem checkedCheckTreeInvarianceAndCompensation : checkTreeInvarianceAndCompensation :=
  ⟨fun M σ => lemma_3_1_checkTree_invariance M σ,
   fun M d hbd hsum => by
     let wLeaf : (Fin 8 → Fin 2) → ℝ := fun u => compPairWeight d (leafEquiv u)
     let hw : ∀ u, 0 ≤ wLeaf u := fun u => (compPairWeight_spec d hbd hsum).1 (leafEquiv u)
     refine ⟨tauComp M wLeaf hw, ?_, lemma_3_2_primal_compensation M d hbd hsum⟩
     intro k h₁ h₂ hst
     funext a
     have hlast : h₁.last = h₂.last := Hist.last_eq_of_states_eq hst
     simp [tauComp, hlast]⟩

def rankOneAndDriftNonpos : Prop :=
  ∀ (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
    {k : ℕ} (h : Hist (MState M.Q) Act k), IsActiveHist M h →
    (∀ e : Env, envFactor (memdpP M e) h =
      (kappa M h : ℝ) * (vVec M h e.1 : ℝ) * (vVec M h e.2 : ℝ)) ∧
    (∀ a : Act, histDrift M σ h a ≤ 0) ∧
    (∀ a ρ s_next, classifyTrans M h.last a = .scale ρ s_next → histDrift M σ h a = 0) ∧
    (∀ a ℓ s_next, classifyTrans M h.last a = .check ℓ s_next →
      histDrift M σ h a =
        -(1 / 64 : ℝ) * stratFactor σ h * (kappa M h : ℝ) *
          ((vVec M h ℓ : ℝ) - (vVec M h 0 : ℝ)) ^ 2) ∧
    (∀ a, classifyTrans M h.last a = .haltBot →
      histDrift M σ h a =
        -(1 / 32 : ℝ) * stratFactor σ h * (kappa M h : ℝ) *
          (∑ i : Fin 4, (vVec M h i : ℝ)) ^ 2)

theorem checkedRankOneAndDriftNonpos : rankOneAndDriftNonpos :=
  fun M σ _ h ha =>
    ⟨lemma_4_1_rank1_factorization M h ha,
     fun a => lemma_4_2_drift_nonpos M σ ha a,
     fun a _ _ hcl => lemma_4_2_drift_scale M σ ha a hcl,
     fun a _ _ hcl => lemma_4_2_drift_check M σ ha a hcl,
     fun a hcl => lemma_4_2_drift_haltBot M σ ha a hcl⟩

def driftStayAndLoopUnroll : Prop :=
  (∀ (M : MinskyMachine) (σ : Strategy (MState M.Q) Act),
    Summable (stepDrift M σ) ∧
    P_avg M σ (ReachEvent .top) - 1 / 2 =
      (∑' k : ℕ, stepDrift M σ k) - (1 / 2 : ℝ) * P_avg M σ (StayEvent M)) ∧
  (∀ (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
      {k : ℕ} (hStar : Hist (MState M.Q) Act k),
    subtreeExcess M σ hStar ≤ 0 ∧
    (IsActiveHist M hStar →
      subtreeExcess M σ hStar =
        (∑ a : Act, σ.prob hStar a * histDrift M σ hStar a) +
        ∑ a : Act, ∑ s' : MState M.Q,
          if s'.isActive = true then subtreeExcess M σ (.snoc hStar a s') else 0)) ∧
  (∀ (M : MinskyMachine) (σ : Strategy (MState M.Q) Act)
      {k : ℕ} (hStar : Hist (MState M.Q) Act k) (_ : IsActiveHist M hStar)
      {s_loop s_exit : MState M.Q} (_ : hStar.last = s_loop)
      {ρ : Fin 4 → ℚ} {ℓ : Fin 4}
      (_ : classifyTrans M s_loop 0 = .scale ρ s_loop)
      (_ : classifyTrans M s_loop 1 = .check ℓ s_exit)
      {eStar : Env} (_ : memdpP M eStar s_loop 0 s_loop = 1),
    let term : ℕ → ℝ := fun m =>
      σ.prob (loopHist hStar s_loop m) 1 * histDrift M σ (loopHist hStar s_loop m) 1 +
        subtreeExcess M σ (.snoc (loopHist hStar s_loop m) 1 s_exit)
    Summable term ∧
    subtreeExcess M σ hStar ≤
      (∑' m : ℕ, term m) -
      (1 / 32 : ℝ) * stratFactor σ hStar * envFactor (memdpP M eStar) hStar *
        loopInfProb σ hStar s_loop)

theorem checkedDriftStayAndLoopUnroll : driftStayAndLoopUnroll :=
  ⟨fun M σ => lemma_4_3_drift_stay_identity M σ,
   fun M σ _ hStar =>
     ⟨lemma_4_4_1_subtreeExcess_nonpos M σ hStar,
      fun ha => lemma_4_4_2_subtreeExcess_decomp M σ hStar ha⟩,
   fun M σ _ hStar ha _ _ hlast _ _ hcl0 hcl1 _ heStar =>
     lemma_4_4_3_loop_unroll M σ hStar ha hlast hcl0 hcl1 heStar⟩

def completenessNonHalting : Prop :=
  ∀ (M : MinskyMachine) (hnh : ¬ M.Halts),
    (∀ t : ℕ,
      kappa M (honestHist M (macroTime M t)) = kappaTrace M t ∧
      vVec M (honestHist M (macroTime M t)) = vTrace M t ∧
      ∀ off < macroStepLen M t,
        histDrift M (honestStrat M) (honestHist M (macroTime M t + off))
          (honestAct M (macroTime M t + off)) = 0) ∧
    P_avg M (honestStrat M) (ReachEvent .top) = 1 / 2 ∧
    (sigmaHat M hnh).IsStateHistoryOnly ∧
    (∀ e : Env,
      envProb (memdpOfMinsky M) e .start (sigmaHat M hnh)
        (ParityEvent (memdpOfMinsky M).prio) = 1 / 2) ∧
    V_uni (memdpOfMinsky M) = 1 / 2 ∧
    V_uni_stateOnly (memdpOfMinsky M) = 1 / 2

theorem checkedCompletenessNonHalting : completenessNonHalting := fun M hnh =>
  ⟨lemma_5_1_honest_invariant M hnh, honestStrat_avg_half M hnh, prop_5_1_completeness M hnh⟩

def soundnessHalting : Prop :=
  (∀ n : ℤ, n ≠ 0 → (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ n - 1) ^ 2) ∧
  (∀ (M : MinskyMachine) (hHalt : M.Halts),
    0 < (deltaZero hHalt : ℝ) ∧
    (∀ σ : Strategy (MState M.Q) Act,
      P_avg M σ (ParityEvent (memdpOfMinsky M).prio) ≤ 1 / 2 - (deltaZero hHalt : ℝ)) ∧
    (∀ σ : Strategy (MState M.Q) Act,
      worstCaseProb (memdpOfMinsky M) σ ≤
        (1 / 16 : ℝ) * ∑ e : Env,
          envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ∧
      (1 / 16 : ℝ) * ∑ e : Env,
        envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ≤
          1 / 2 - (deltaZero hHalt : ℝ) / 9) ∧
    V_uni (memdpOfMinsky M) ≤ 1 / 2 - (deltaZero hHalt : ℝ) / 9)

theorem checkedSoundnessHalting : soundnessHalting :=
  ⟨lemma_6_1_pow2_gap, fun _ hHalt => prop_6_2_soundness hHalt⟩

def mainReductionTheorem : Prop :=
  ∀ (M : MinskyMachine),
    (¬ M.Halts ↔ (1 / 2 : ℝ) ≤ V_uni (memdpOfMinsky M)) ∧
    (¬ M.Halts →
      V_uni (memdpOfMinsky M) = 1 / 2 ∧
      ∃ σ : Strategy (MState M.Q) Act, σ.IsStateHistoryOnly ∧
        ∀ e : Env, envProb (memdpOfMinsky M) e .start σ
          (ParityEvent (memdpOfMinsky M).prio) = 1 / 2) ∧
    (M.Halts →
      ∃ δ : ℚ, 0 < δ ∧
        (∀ σ : Strategy (MState M.Q) Act,
          worstCaseProb (memdpOfMinsky M) σ ≤
            (1 / 16 : ℝ) * ∑ e : Env,
              envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ∧
          (1 / 16 : ℝ) * ∑ e : Env,
            envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio) ≤
              1 / 2 - (δ : ℝ) / 9) ∧
        V_uni (memdpOfMinsky M) ≤ 1 / 2 - (δ : ℝ) / 9)

theorem checkedMainReductionTheorem : mainReductionTheorem :=
  theorem_1_main_reduction

def exactThresholdVariants : Prop :=
  ∀ (M : MinskyMachine),
    (¬ M.Halts ↔ ∃ σ : Strategy (MState M.Q) Act,
      (1 / 2 : ℝ) ≤ worstCaseProb (memdpOfMinsky M) σ) ∧
    (¬ M.Halts ↔ (1 / 2 : ℝ) ≤ V_uni_stateOnly (memdpOfMinsky M)) ∧
    (¬ M.Halts ↔ (1 / 2 : ℝ) ≤
      ⨆ σ : Strategy (MState M.Q) Act,
        (1 / 16 : ℝ) * ∑ e : Env,
          envProb (memdpOfMinsky M) e .start σ (ParityEvent (memdpOfMinsky M).prio)) ∧
    (¬ M.Halts ↔ (1 / 2 : ℝ) ≤
      ⨆ σ : Strategy (MState M.Q) Act,
        P_avg M σ (ParityEvent (memdpOfMinsky M).prio))

theorem checkedExactThresholdVariants : exactThresholdVariants :=
  corollary_1_exact_threshold_variants

end FrontierRL.MEMDPThreshold506.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.MEMDPThreshold506.Certificate.validReductionAndParityEquiv := FrontierRL.MEMDPThreshold506.Certificate.checkedValidReductionAndParityEquiv
#print axioms FrontierRL.MEMDPThreshold506.Certificate.checkedValidReductionAndParityEquiv
example : FrontierRL.MEMDPThreshold506.Certificate.checkTreeInvarianceAndCompensation := FrontierRL.MEMDPThreshold506.Certificate.checkedCheckTreeInvarianceAndCompensation
#print axioms FrontierRL.MEMDPThreshold506.Certificate.checkedCheckTreeInvarianceAndCompensation
example : FrontierRL.MEMDPThreshold506.Certificate.rankOneAndDriftNonpos := FrontierRL.MEMDPThreshold506.Certificate.checkedRankOneAndDriftNonpos
#print axioms FrontierRL.MEMDPThreshold506.Certificate.checkedRankOneAndDriftNonpos
example : FrontierRL.MEMDPThreshold506.Certificate.driftStayAndLoopUnroll := FrontierRL.MEMDPThreshold506.Certificate.checkedDriftStayAndLoopUnroll
#print axioms FrontierRL.MEMDPThreshold506.Certificate.checkedDriftStayAndLoopUnroll
example : FrontierRL.MEMDPThreshold506.Certificate.completenessNonHalting := FrontierRL.MEMDPThreshold506.Certificate.checkedCompletenessNonHalting
#print axioms FrontierRL.MEMDPThreshold506.Certificate.checkedCompletenessNonHalting
example : FrontierRL.MEMDPThreshold506.Certificate.soundnessHalting := FrontierRL.MEMDPThreshold506.Certificate.checkedSoundnessHalting
#print axioms FrontierRL.MEMDPThreshold506.Certificate.checkedSoundnessHalting
example : FrontierRL.MEMDPThreshold506.Certificate.mainReductionTheorem := FrontierRL.MEMDPThreshold506.Certificate.checkedMainReductionTheorem
#print axioms FrontierRL.MEMDPThreshold506.Certificate.checkedMainReductionTheorem
example : FrontierRL.MEMDPThreshold506.Certificate.exactThresholdVariants := FrontierRL.MEMDPThreshold506.Certificate.checkedExactThresholdVariants
#print axioms FrontierRL.MEMDPThreshold506.Certificate.checkedExactThresholdVariants

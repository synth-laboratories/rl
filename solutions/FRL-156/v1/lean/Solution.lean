import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace GoalValues

variable {S A : Type} [Fintype S] [Fintype A]

/-- `P s a t` is the probability of moving from `s` to `t` under action `a`. -/
def IsKernel (P : S → A → S → ℝ) : Prop :=
  (∀ s a t, 0 ≤ P s a t) ∧ ∀ s a, ∑ t, P s a t = 1

/-- `π g s a` is the probability of action `a` in state `s` when the goal is `g`. -/
def IsPolicy (π : ℝ → S → A → ℝ) : Prop :=
  (∀ g s a, 0 ≤ π g s a) ∧ (∀ g s, ∑ a, π g s a = 1) ∧ ∀ s a, Measurable fun g => π g s a

/-- The Gaussian reward for arriving at `x` when the goal is `g`. -/
noncomputable def reward (σ g x : ℝ) : ℝ := Real.exp (-(x - g) ^ 2 / (2 * σ ^ 2))

/-- `Q` solves the Bellman equation for the action values of the policy `π g`:
take `a` in `s`, collect the reward on arrival, then follow the policy. -/
def IsActionValue (x : S → ℝ) (γ σ : ℝ) (π : ℝ → S → A → ℝ) (P : S → A → S → ℝ) (g : ℝ)
    (Q : S → A → ℝ) : Prop :=
  ∀ s a, Q s a = ∑ t, P s a t * (reward σ g (x t) + γ * ∑ b, π g t b * Q t b)

/-- Exact action values for every state, first action and goal in `G` determine the kernel,
over finite state spaces on the line and all goal-dependent policies. -/
def ValuesIdentifyKernel : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (x : S → ℝ) (γ σ : ℝ) (G : Set ℝ)
    (π : ℝ → S → A → ℝ) (P P' : S → A → S → ℝ) (Q : ℝ → S → A → ℝ),
    Function.Injective x → 0 ≤ γ → γ < 1 → 0 < σ → (interior G).Nonempty →
    IsPolicy π → IsKernel P → IsKernel P' →
    (∀ g ∈ G, IsActionValue x γ σ π P g (Q g)) →
    (∀ g ∈ G, IsActionValue x γ σ π P' g (Q g)) →
    P = P'

end GoalValues

namespace GoalValues

abbrev St := Fin 3
abbrev Ac := Fin 3

def emb (s : St) : ℝ := if s = 0 then -1 else if s = 1 then 1 else 0
noncomputable def r0 (g : ℝ) : ℝ := reward 1 g (-1)
noncomputable def r1 (g : ℝ) : ℝ := reward 1 g 1
noncomputable def r2 (g : ℝ) : ℝ := reward 1 g 0
def goodGoals : Set ℝ := {g | 0 < r0 g - r1 g ∧ r0 g - r1 g < r2 g - r0 g}
noncomputable def mix (g : ℝ) : ℝ := (r0 g - r1 g) / (r2 g - r0 g)

noncomputable def pol (g : ℝ) (s : St) (a : Ac) : ℝ := by
  classical
  exact if s = 0 then (if a = 0 then 1 else 0) else
    if s = 2 then (if a = 1 then 1 else 0) else
    if g ∈ goodGoals then
      if a = 0 then 1 - mix g else if a = 1 then mix g else 0
    else if a = 0 then 1 else 0

def dest (_s : St) (a : Ac) : St := if a = 0 then 0 else if a = 1 then 2 else 0
def destAlt (s : St) (a : Ac) : St := if s = 0 ∧ a = 2 then 1 else dest s a
def kern (s : St) (a : Ac) (t : St) : ℝ := if t = dest s a then 1 else 0
def kernAlt (s : St) (a : Ac) (t : St) : ℝ := if t = destAlt s a then 1 else 0
noncomputable def valF (g : ℝ) (s : St) : ℝ := if s = 0 then 2*r0 g else if s = 1 then 2*r0 g else 2*r2 g
noncomputable def qval (g : ℝ) (s : St) (a : Ac) : ℝ := valF g (dest s a)

lemma r0_center : r0 (-1/10) = Real.exp (-81/200) := by norm_num [r0, reward]
lemma r1_center : r1 (-1/10) = Real.exp (-121/200) := by norm_num [r1, reward]
lemma r2_center : r2 (-1/10) = Real.exp (-1/200) := by norm_num [r2, reward]
lemma center_products : (Real.exp (-81/200))^2 < Real.exp (-121/200)*Real.exp (-1/200) := by
  rw [show (Real.exp (-81/200))^2 = Real.exp (-81/100) by rw [pow_two, ← Real.exp_add]; congr 1; norm_num]
  rw [show Real.exp (-121/200)*Real.exp (-1/200) = Real.exp (-61/100) by rw [← Real.exp_add]; congr 1; norm_num]
  exact Real.exp_lt_exp.mpr (by norm_num)

lemma mix_bounds {g : ℝ} (hg : g ∈ goodGoals) : 0 < mix g ∧ mix g < 1 := by
  rcases hg with ⟨hnum, hlt⟩
  have hden : 0 < r2 g - r0 g := lt_trans hnum hlt
  constructor
  · exact div_pos hnum hden
  · change (r0 g-r1 g)/(r2 g-r0 g) < 1
    exact (div_lt_iff₀ hden).2 (by nlinarith)

theorem goodGoals_open : IsOpen goodGoals := by
  have h0 : Continuous r0 := by
    show Continuous (fun g => r0 g); unfold r0 reward; fun_prop
  have h1 : Continuous r1 := by
    show Continuous (fun g => r1 g); unfold r1 reward; fun_prop
  have h2 : Continuous r2 := by
    show Continuous (fun g => r2 g); unfold r2 reward; fun_prop
  have hp : IsOpen ({g | 0 < r0 g-r1 g} ∩ {g | r0 g-r1 g < r2 g-r0 g}) :=
    (isOpen_lt continuous_const (h0.sub h1)).inter (isOpen_lt (h0.sub h1) (h2.sub h0))
  exact hp

theorem goodGoals_nonempty : (interior goodGoals).Nonempty := by
  have h01 : Real.exp (-121/200:ℝ) < Real.exp (-81/200) := Real.exp_lt_exp.mpr (by norm_num)
  have hpos : 0 < Real.exp (-81/200:ℝ) := Real.exp_pos _
  have hbpos : 0 < Real.exp (-121/200:ℝ) := Real.exp_pos _
  have hcpos : 0 < Real.exp (-1/200:ℝ) := Real.exp_pos _
  have hprod := center_products
  have hquad : (Real.exp (-121/200:ℝ)+Real.exp (-1/200))^2 > (2*Real.exp (-81/200))^2 := by
    nlinarith [sq_nonneg (Real.exp (-121/200:ℝ)-Real.exp (-1/200))]
  have hsum : 2*Real.exp (-81/200:ℝ) < Real.exp (-121/200)+Real.exp (-1/200) := by
    nlinarith [sq_nonneg (Real.exp (-121/200:ℝ)+Real.exp (-1/200)-2*Real.exp (-81/200))]
  have hm : (-1/10:ℝ) ∈ goodGoals := by
    change 0 < r0 (-1/10)-r1 (-1/10) ∧ r0 (-1/10)-r1 (-1/10) < r2 (-1/10)-r0 (-1/10)
    rw [r0_center, r1_center, r2_center]
    constructor <;> linarith
  rw [interior_eq_iff_isOpen.mpr goodGoals_open]
  exact ⟨-1/10, hm⟩

lemma mix_measurable : Measurable mix := by
  have h0 : Measurable r0 := by
    show Measurable (fun g => r0 g); unfold r0 reward; fun_prop
  have h1 : Measurable r1 := by
    show Measurable (fun g => r1 g); unfold r1 reward; fun_prop
  have h2 : Measurable r2 := by
    show Measurable (fun g => r2 g); unfold r2 reward; fun_prop
  exact (h0.sub h1).div (h2.sub h0)

theorem pol_isPolicy : IsPolicy pol := by
  classical
  unfold IsPolicy
  constructor
  · intro g s a
    fin_cases s <;> fin_cases a <;> simp [pol]
    all_goals
      by_cases hg : g ∈ goodGoals
      · have hm := mix_bounds hg
        simp [hg]
        linarith
      · simp [hg]
  constructor
  · intro g s
    fin_cases s <;> by_cases hg : g ∈ goodGoals <;> simp [pol, hg, Fin.sum_univ_succ]
  · intro s a
    have hset : MeasurableSet goodGoals := goodGoals_open.measurableSet
    fin_cases s <;> fin_cases a <;> simp [pol]
    all_goals first
      | exact Measurable.ite hset (measurable_const.sub mix_measurable) measurable_const
      | exact Measurable.ite hset mix_measurable measurable_const

theorem kern_isKernel : IsKernel kern := by
  constructor
  · intro s a t
    simp only [kern]
    split_ifs <;> norm_num
  · intro s a
    simp [kern]

theorem kernAlt_isKernel : IsKernel kernAlt := by
  constructor
  · intro s a t
    simp only [kernAlt]
    split_ifs <;> norm_num
  · intro s a
    simp [kernAlt]

noncomputable def vPol (g : ℝ) (s : St) : ℝ :=
  if s = 0 then 2*r0 g else if s = 1 then 4*r0 g-2*r1 g else 2*r2 g

lemma cont_eq {g : ℝ} (hg : g ∈ goodGoals) (s : St) :
    (∑ b : Ac, pol g s b * qval g s b) = vPol g s := by
  fin_cases s
  · simp [pol, qval, dest, valF, vPol, Fin.sum_univ_succ]
  · simp [pol, qval, dest, valF, vPol, hg, Fin.sum_univ_succ]
    have hden : r2 g-r0 g ≠ 0 := ne_of_gt (lt_trans hg.1 hg.2)
    unfold mix
    field_simp
    ring
  · simp [pol, qval, dest, valF, vPol, Fin.sum_univ_succ]

lemma reward_cont_eq {g : ℝ} (hg : g ∈ goodGoals) (s : St) :
    reward 1 g (emb s) + (1/2) * (∑ b : Ac, pol g s b * qval g s b) = valF g s := by
  rw [cont_eq hg s]
  fin_cases s <;> simp [emb, r0, r1, r2, reward, valF, vPol] <;> ring

lemma outer_kern (g : ℝ) (s : St) (a : Ac) :
    (∑ t : St, kern s a t * valF g t) = valF g (dest s a) := by
  simp [kern]

lemma outer_kernAlt (g : ℝ) (s : St) (a : Ac) :
    (∑ t : St, kernAlt s a t * valF g t) = valF g (dest s a) := by
  fin_cases s <;> fin_cases a <;> simp [kernAlt, destAlt, dest, valF, Fin.sum_univ_succ]

lemma action_kern (g : ℝ) (hg : g ∈ goodGoals) : IsActionValue emb (1/2) 1 pol kern g (qval g) := by
  intro s a
  simp_rw [reward_cont_eq hg]
  exact (outer_kern g s a).symm

lemma action_kernAlt (g : ℝ) (hg : g ∈ goodGoals) : IsActionValue emb (1/2) 1 pol kernAlt g (qval g) := by
  intro s a
  simp_rw [reward_cont_eq hg]
  exact (outer_kernAlt g s a).symm

theorem values_do_not_identify : ¬ ValuesIdentifyKernel := by
  intro hID
  have hx : Function.Injective emb := by
    intro s t h
    fin_cases s <;> fin_cases t <;> simp [emb] at h ⊢ <;> norm_num at h
  have heq := hID St Ac emb (1/2) 1 goodGoals pol kern kernAlt qval hx
    (by norm_num) (by norm_num) (by norm_num) goodGoals_nonempty pol_isPolicy kern_isKernel kernAlt_isKernel
    (by intro g hg; exact action_kern g hg)
    (by intro g hg; exact action_kernAlt g hg)
  have hbad := congrFun (congrFun (congrFun heq (0:St)) (2:Ac)) (0:St)
  have e1 : kern (0:St) (2:Ac) (0:St) = 1 := if_pos (by decide)
  have e2 : kernAlt (0:St) (2:Ac) (0:St) = 0 := if_neg (by decide)
  rw [e1, e2] at hbad
  exact one_ne_zero hbad


set_option maxHeartbeats 1000000 in
theorem actionValue_unique {S A : Type} [Fintype S] [Fintype A] (x : S → ℝ) (γ σ : ℝ)
    (π : ℝ → S → A → ℝ) (P : S → A → S → ℝ) (g : ℝ) (Q Q' : S → A → ℝ)
    (h0 : 0 ≤ γ) (h1 : γ < 1) (hπ : IsPolicy π) (hP : IsKernel P)
    (hQ : IsActionValue x γ σ π P g Q) (hQ' : IsActionValue x γ σ π P g Q') : Q = Q' := by
  classical
  by_cases hS : IsEmpty S
  · funext s a
    exact isEmptyElim s
  · let : Nonempty S := (not_isEmpty_iff.mp hS)
    have hA : Nonempty A := by
      by_contra hn
      have hE : IsEmpty A := not_nonempty_iff.mp hn
      let : IsEmpty A := hE
      have hs := hπ.2.1 g (Classical.choice (inferInstance : Nonempty S))
      simp at hs
    let : Nonempty A := hA
    let d : S → A → ℝ := fun s a => Q s a - Q' s a
    let idx : Finset (S × A) := Finset.univ
    have hidx : idx.Nonempty := by simp [idx]
    let M : ℝ := idx.sup' hidx (fun p => |d p.1 p.2|)
    have hdbound (s : S) (a : A) : |d s a| ≤ M := by
      have hp : (s, a) ∈ idx := by simp [idx]
      change |d s a| ≤ idx.sup' hidx (fun p => |d p.1 p.2|)
      exact Finset.le_sup' (s := idx) (f := fun p : S × A => |d p.1 p.2|) (b := (s, a)) hp
    have hM0 : 0 ≤ M := by
      obtain ⟨s⟩ := (inferInstance : Nonempty S)
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact le_trans (abs_nonneg (d s a)) (hdbound s a)
    have hpiSum (t : S) : ∑ b, π g t b = 1 := hπ.2.1 g t
    have hinner (t : S) : |∑ b, π g t b * d t b| ≤ M := by
      apply abs_le.mpr
      constructor
      · calc
          -M = ∑ b, π g t b * (-M) := by rw [← Finset.sum_mul, hpiSum t]; ring
          _ ≤ ∑ b, π g t b * d t b := by
            apply Finset.sum_le_sum
            intro b hb
            exact mul_le_mul_of_nonneg_left ((abs_le.mp (hdbound t b)).1) (hπ.1 g t b)
      · calc
          ∑ b, π g t b * d t b ≤ ∑ b, π g t b * M := by
            apply Finset.sum_le_sum
            intro b hb
            exact mul_le_mul_of_nonneg_left ((abs_le.mp (hdbound t b)).2) (hπ.1 g t b)
          _ = M := by rw [← Finset.sum_mul, hpiSum t]; ring
    have houter (s : S) (a : A) : |∑ t, P s a t * ∑ b, π g t b * d t b| ≤ M := by
      calc
        |∑ t, P s a t * ∑ b, π g t b * d t b| ≤ ∑ t, |P s a t * ∑ b, π g t b * d t b| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t, P s a t * |∑ b, π g t b * d t b| := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [abs_mul, abs_of_nonneg (hP.1 s a t)]
        _ ≤ ∑ t, P s a t * M := by
          apply Finset.sum_le_sum
          intro t ht
          exact mul_le_mul_of_nonneg_left (hinner t) (hP.1 s a t)
        _ = M := by rw [← Finset.sum_mul, hP.2 s a]; ring
    have hdEq (s : S) (a : A) : d s a = γ * ∑ t, P s a t * ∑ b, π g t b * d t b := by
      dsimp [d]
      rw [hQ s a, hQ' s a]
      calc
        (∑ t, P s a t * (reward σ g (x t) + γ * ∑ b, π g t b * Q t b)) -
            (∑ t, P s a t * (reward σ g (x t) + γ * ∑ b, π g t b * Q' t b)) =
            ∑ t, (P s a t * (reward σ g (x t) + γ * ∑ b, π g t b * Q t b) -
              P s a t * (reward σ g (x t) + γ * ∑ b, π g t b * Q' t b)) := by
          rw [← Finset.sum_sub_distrib]
        _ = ∑ t, P s a t * (γ * ∑ b, π g t b * (Q t b - Q' t b)) := by
          apply Finset.sum_congr rfl
          intro t ht
          have hs : (∑ b, π g t b * Q t b) - (∑ b, π g t b * Q' t b) =
              ∑ b, (π g t b * Q t b - π g t b * Q' t b) :=
            (Finset.sum_sub_distrib _ _).symm
          have hs2 : (∑ b, (π g t b * Q t b - π g t b * Q' t b)) =
              ∑ b, π g t b * (Q t b - Q' t b) := by
            apply Finset.sum_congr rfl
            intro b hb
            ring
          calc
            P s a t * (reward σ g (x t) + γ * ∑ b, π g t b * Q t b) -
                P s a t * (reward σ g (x t) + γ * ∑ b, π g t b * Q' t b) =
                P s a t * (γ * ((∑ b, π g t b * Q t b) - (∑ b, π g t b * Q' t b))) := by ring
            _ = P s a t * (γ * ∑ b, (π g t b * Q t b - π g t b * Q' t b)) := by rw [hs]
            _ = P s a t * (γ * ∑ b, π g t b * (Q t b - Q' t b)) := by rw [hs2]
        _ = γ * ∑ t, P s a t * ∑ b, π g t b * (Q t b - Q' t b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          ring
    have hcontract : M ≤ γ * M := by
      apply Finset.sup'_le hidx
      intro p hp
      rcases p with ⟨s, a⟩
      calc
        |d s a| = |γ * ∑ t, P s a t * ∑ b, π g t b * d t b| := by rw [hdEq]
        _ = γ * |∑ t, P s a t * ∑ b, π g t b * d t b| := by
          rw [abs_mul, abs_of_nonneg h0]
        _ ≤ γ * M := mul_le_mul_of_nonneg_left (houter s a) h0
    have hMzero : M = 0 := by nlinarith
    funext s a
    have habs : |d s a| = 0 := le_antisymm (by simpa [hMzero] using hdbound s a) (abs_nonneg _)
    have hd : d s a = 0 := abs_eq_zero.mp habs
    dsimp [d] at hd
    linarith


end GoalValues

open GoalValues

example : ¬ ValuesIdentifyKernel := GoalValues.values_do_not_identify
#print axioms GoalValues.values_do_not_identify

example : ∀ {S A : Type} [Fintype S] [Fintype A] (x : S → ℝ) (γ σ : ℝ)
    (π : ℝ → S → A → ℝ) (P : S → A → S → ℝ) (g : ℝ) (Q Q' : S → A → ℝ)
    (_h0 : 0 ≤ γ) (_h1 : γ < 1) (_hπ : IsPolicy π) (_hP : IsKernel P)
    (_hQ : IsActionValue x γ σ π P g Q) (_hQ' : IsActionValue x γ σ π P g Q'), Q = Q' := GoalValues.actionValue_unique
#print axioms GoalValues.actionValue_unique

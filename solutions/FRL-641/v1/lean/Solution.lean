import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Learning a hidden actuator

For any fixed exogenous path, a deterministic oracle policy sees every
past image of its commanded vectors. We construct a single orthogonal
actuator leaving the target observation entirely unattenuated in its
original direction at any specified time below the dimension.

The choice of actuator may depend on the path and rule. This geometric
statement alone makes no exchange of expectation and worst case.
-/

namespace BlindActuator
noncomputable section
open Finset Module Submodule
open scoped InnerProductSpace

abbrev Rule (E : Type) := ℕ → (ℕ → E) → E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Log the images of past inputs. Unfilled slots are zero. -/
def tape (B : E ≃ₗᵢ[ℝ] E) (π : Rule E) : ℕ → ℕ → E
  | 0 => fun _ => 0
  | t + 1 => fun i => if i = t then B (π t (tape B π t)) else tape B π t i

def answer (B : E ≃ₗᵢ[ℝ] E) (π : Rule E) (t : ℕ) : E := B (π t (tape B π t))

def tape_agree_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E ≃ₗᵢ[ℝ] E) (π : Rule E) (R : E ≃ₗᵢ[ℝ] E) (t : ℕ),
    (∀ i < t, R (answer B π i) = answer B π i) →
    tape (B.trans R) π t = tape B π t

theorem tape_agree : tape_agree_stmt := by
  intro E _ _ B π R t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have e := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    funext i
    rw [tape,tape,e]
    dsimp only
    by_cases hi : i = t
    · rw [if_pos hi,if_pos hi]
      exact h t (Nat.lt_succ_self t)
    · rw [if_neg hi,if_neg hi]

def rotated_answer_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E ≃ₗᵢ[ℝ] E) (π : Rule E) (R : E ≃ₗᵢ[ℝ] E) (t : ℕ),
    (∀ i < t, R (answer B π i) = answer B π i) →
    answer (B.trans R) π t = R (answer B π t)

theorem rotated_answer : rotated_answer_stmt := by
  intro E _ _ B π R t h
  unfold answer
  rw [tape_agree B π R t h]
  rfl

def fresh_vector_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {t : ℕ} (u : ℕ → E) (s : E),
    t < finrank ℝ E →
    ∃ v : E, ‖v‖ = ‖s‖ ∧ ∀ i < t, ⟪u i, v⟫_ℝ = 0

theorem fresh_vector : fresh_vector_stmt := by
  intro E _ _ _ t u s ht
  let v : Fin t → E := fun i => u i.val
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hk : K ≠ ⊤ := by
    intro eq
    have h : finrank ℝ E ≤ Fintype.card (Fin t) := finrank_le_of_span_eq_top eq
    rw [Fintype.card_fin] at h
    exact (Nat.not_le.mpr ht) h
  have ho : Kᗮ ≠ ⊥ := fun e => hk (Submodule.orthogonal_eq_bot_iff.mp e)
  obtain ⟨w,hw,hw'⟩ := (Kᗮ).ne_bot_iff.mp ho
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw'
  refine ⟨(‖s‖ / ‖w‖) • w, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg s) hn.le)]
    exact div_mul_cancel₀ _ hn.ne'
  · intro i hi
    have hu : u i ∈ K := Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    rw [real_inner_smul_right,Submodule.inner_right_of_mem_orthogonal hu hw,mul_zero]

def rotation_step_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {t : ℕ} (u : ℕ → E) (s : E),
    t+1 < finrank ℝ E → (∀ i < t, ⟪u i,s⟫_ℝ = 0) →
    ∃ R : E ≃ₗᵢ[ℝ] E, (∀ i < t, R (u i) = u i) ∧ ∀ i < t+1, ⟪R (u i),s⟫_ℝ = 0

theorem rotation_step : rotation_step_stmt := by
  intro E _ _ _ t u s ht old
  obtain ⟨v,hn,hv⟩ := fresh_vector u s ht
  let L : Submodule ℝ E := (ℝ ∙ (v-s))ᗮ
  have hr : L.reflection v = s := Submodule.reflection_sub hn
  refine ⟨L.reflection, ?_, ?_⟩
  · intro i hi
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_right,hv i (Nat.lt_succ_of_lt hi),old i hi,sub_zero]
  · intro i hi
    exact (congrArg (fun x => ⟪L.reflection (u i),x⟫_ℝ) hr.symm).trans
      ((L.reflection.inner_map_map (u i) v).trans (hv i hi))

def hidden_axis_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (π : Rule E) (s : E) (t : ℕ), t < finrank ℝ E →
    ∃ B : E ≃ₗᵢ[ℝ] E, ∀ i < t, ⟪answer B π i,s⟫_ℝ = 0

theorem hidden_axis : hidden_axis_stmt := by
  intro E _ _ _ π s t
  induction t with
  | zero =>
    intro _
    exact ⟨LinearIsometryEquiv.refl ℝ E, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ t ih =>
    intro ht
    obtain ⟨B,hb⟩ := ih (Nat.lt_of_succ_lt ht)
    obtain ⟨R,keep,kill⟩ := rotation_step (answer B π) s ht hb
    refine ⟨B.trans R, ?_⟩
    intro i hi
    rw [rotated_answer B π R i (fun j hj => keep j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))]
    exact kill i hi

/-- The uncontrolled state and the part generated by the inputs. -/
def drift (a : ℝ) (x : E) (w : ℕ → E) : ℕ → E
  | 0 => x
  | t + 1 => a • drift a x w t + w t

def drive (a : ℝ) (u : ℕ → E) : ℕ → E
  | 0 => 0
  | t + 1 => a • drive a u t + u t

def system (a : ℝ) (x : E) (w : ℕ → E) (B : E ≃ₗᵢ[ℝ] E) (π : Rule E) : ℕ → E
  | 0 => x
  | t + 1 => a • system a x w B π t + answer B π t + w t

def split_state_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (x : E) (w : ℕ → E) (B : E ≃ₗᵢ[ℝ] E) (π : Rule E) (t : ℕ),
    system a x w B π t = drift a x w t + drive a (answer B π) t

theorem split_state : split_state_stmt := by
  intro E _ _ a x w B π t
  induction t with
  | zero => exact (add_zero x).symm
  | succ t ih =>
    rw [system,drift,drive,ih,smul_add,add_assoc _ _ (answer B π t),add_right_comm _ _ (w t)]

def drive_silent_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (u : ℕ → E) (s : E) (t : ℕ),
    (∀ i < t, ⟪u i,s⟫_ℝ = 0) → ⟪drive a u t,s⟫_ℝ = 0

theorem drive_silent : drive_silent_stmt := by
  intro E _ _ a u s t
  induction t with
  | zero => intro _; exact inner_zero_left _
  | succ t ih =>
    intro h
    rw [drive,inner_add_left,real_inner_smul_left,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h t (Nat.lt_succ_self t),mul_zero,add_zero]

def startup_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) (x : E) (w v : ℕ → E)
    (π : Rule E) (t : ℕ), t < finrank ℝ E →
    ∃ B : E ≃ₗᵢ[ℝ] E,
      ‖system a x w B π t + v t‖ ^ 2 =
      ‖drift a x w t + v t‖ ^ 2 + ‖drive a (answer B π) t‖ ^ 2

theorem startup : startup_stmt := by
  intro E _ _ _ a x w v π t ht
  obtain ⟨B,hb⟩ := hidden_axis π (drift a x w t + v t) t ht
  refine ⟨B,?_⟩
  rw [split_state,add_right_comm,norm_add_sq_real,real_inner_comm,
    drive_silent a (answer B π) _ t hb,mul_zero,add_zero]

def free_power_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) (x : E) (t : ℕ),
    drift a x (fun _ => 0) t = a^t • x

theorem free_power : free_power_stmt := by
  intro E _ _ a x t
  induction t with
  | zero => rw [drift,pow_zero,one_smul]
  | succ t ih => rw [drift,ih,add_zero,smul_smul,pow_succ']

def noiseless_cost_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) (π : Rule E) (t : ℕ), t < finrank ℝ E →
    ∃ B : E ≃ₗᵢ[ℝ] E,
      (16:ℝ)^t * ‖x‖ ^ 2 ≤ ‖system 4 x (fun _ => 0) B π t‖ ^ 2

theorem noiseless_cost : noiseless_cost_stmt := by
  intro E _ _ _ x π t ht
  obtain ⟨B,h⟩ := startup 4 x (fun _ => 0) (fun _ => 0) π t ht
  rw [add_zero,add_zero,free_power,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^t),mul_pow,← pow_mul,mul_comm t,
    pow_mul,show (4:ℝ)^2 = 16 by norm_num] at h
  refine ⟨B,?_⟩
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- A small interface for expectation on integrable functions.

Monotonicity is used only on the specified domain. No invariance
of the averaging operator is part of this definition.
-/
structure Average (Ω : Type) where
  eval : (Ω → ℝ) → ℝ
  ok : (Ω → ℝ) → Prop
  zero : ok (fun _ => 0)
  empty : eval (fun _ => 0) = 0
  normed : eval (fun _ => 1) = 1
  plus : ∀ f g, ok f → ok g → ok (fun w => f w + g w) ∧
    eval (fun w => f w + g w) = eval f + eval g
  order : ∀ f g, ok f → ok g → (∀ w, f w ≤ g w) → eval f ≤ eval g

def weighted {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (h : ∑ w, p w = 1) : Average Ω where
  eval f := ∑ w, p w * f w
  ok _ := True
  zero := True.intro
  empty := by simp
  normed := by simpa using h
  plus f g _ _ := ⟨True.intro, by simp only [mul_add,Finset.sum_add_distrib]⟩
  order f g _ _ le := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hp i)

def sum_eval_stmt : Prop :=
  ∀ {Ω I : Type} (P : Average Ω) (s : Finset I) (f : I → Ω → ℝ),
    (∀ i, P.ok (f i)) →
    P.ok (fun w => ∑ i ∈ s, f i w) ∧
    P.eval (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, P.eval (f i)

theorem sum_eval : sum_eval_stmt := by
  intro Ω I P s f h
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨P.zero,P.empty⟩
  | @insert i s hi ih =>
    have H := P.plus (f i) (fun w => ∑ j ∈ s, f j w) (h i) ih.1
    simp only [sum_insert hi]
    exact ⟨H.1,H.2.trans (congrArg (fun z => P.eval (f i) + z) ih.2)⟩

def coord {Ω I : Type} [Fintype I] (U : Ω → OrthonormalBasis I ℝ E)
    (s : Ω → E) (i : I) (w : Ω) : ℝ := ⟪U w i,s w⟫_ℝ ^ 2

def parseval_average_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω I : Type} [Fintype I] (P : Average Ω) (U : Ω → OrthonormalBasis I ℝ E)
    (s : Ω → E), (∀ i, P.ok (coord U s i)) →
    P.eval (fun w => ‖s w‖^2) = ∑ i, P.eval (coord U s i)

theorem parseval_average : parseval_average_stmt := by
  intro E _ _ Ω I _ P U s hs
  have h := (sum_eval P univ (coord U s) hs).2
  have e : (fun w => ∑ i, coord U s i w) = (fun w => ‖s w‖^2) := by
    funext w
    exact (U w).sum_sq_inner_right (s w)
  rw [e] at h
  exact h

def flat_average_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω I : Type} [Fintype I] (P : Average Ω) (U : Ω → OrthonormalBasis I ℝ E)
    (s : Ω → E), (∀ i, P.ok (coord U s i)) →
    (∀ i j, P.eval (coord U s i) = P.eval (coord U s j)) →
    ∀ i, (Fintype.card I : ℝ) * P.eval (coord U s i) = P.eval (fun w => ‖s w‖^2)

theorem flat_average : flat_average_stmt := by
  intro E _ _ Ω I _ P U s hs he i
  rw [parseval_average P U s hs]
  calc
    _ = ∑ _j : I, P.eval (coord U s i) := by simp
    _ = _ := Finset.sum_congr rfl (fun j _ => he i j)

def frame_loss_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω I : Type} [Fintype I] (P : Average Ω) (U : Ω → OrthonormalBasis I ℝ E)
    (s y : Ω → E) (H : Finset I), (∀ i, P.ok (coord U s i)) →
    P.ok (fun w => ‖y w‖^2) →
    (∀ i j, P.eval (coord U s i) = P.eval (coord U s j)) →
    (∀ w i, i ∈ H → ⟪U w i,y w⟫_ℝ = ⟪U w i,s w⟫_ℝ) →
    (H.card : ℝ) * P.eval (fun w => ‖s w‖^2) ≤
      (Fintype.card I : ℝ) * P.eval (fun w => ‖y w‖^2)

theorem frame_loss : frame_loss_stmt := by
  intro E _ _ Ω I _ P U s y H hs hy he hf
  have a := sum_eval P H (coord U s) hs
  have b : P.eval (fun w => ∑ i ∈ H, coord U s i w) ≤ P.eval (fun w => ‖y w‖^2) := by
    apply P.order _ _ a.1 hy
    intro w
    calc
      _ = ∑ i ∈ H, ⟪U w i,y w⟫_ℝ^2 :=
        Finset.sum_congr rfl (fun i hi => congrArg (fun z : ℝ => z^2) (hf w i hi).symm)
      _ ≤ ∑ i, ⟪U w i,y w⟫_ℝ^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun i _ _ => sq_nonneg _)
      _ = _ := (U w).sum_sq_inner_right (y w)
  rw [a.2] at b
  calc
    _ = ∑ _i ∈ H, P.eval (fun w => ‖s w‖^2) := by simp
    _ = ∑ i ∈ H, (Fintype.card I : ℝ) * P.eval (coord U s i) :=
      Finset.sum_congr rfl (fun i _ => (flat_average P U s hs he i).symm)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)

def freeOut {Ω : Type} (a : ℝ) (x : Ω → E) (w v : Ω → ℕ → E) (n : ℕ)
    (r : Ω) : E := drift a (x r) (w r) n + v r n

def paidOut {Ω : Type} (a : ℝ) (x : Ω → E) (w v : Ω → ℕ → E) (B : Ω → E ≃ₗᵢ[ℝ] E)
    (π : Ω → Rule E) (n : ℕ) (r : Ω) : E := system a (x r) (w r) (B r) (π r) n + v r n

def startup_mean_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω I : Type} [Fintype I] (P : Average Ω) (U : Ω → OrthonormalBasis I ℝ E)
    (a : ℝ) (x : Ω → E) (w v : Ω → ℕ → E) (B : Ω → E ≃ₗᵢ[ℝ] E) (π : Ω → Rule E)
    (n : ℕ) (H : Finset I),
    (∀ i, P.ok (coord U (freeOut a x w v n) i)) →
    P.ok (fun r => ‖paidOut a x w v B π n r‖^2) →
    (∀ i j, P.eval (coord U (freeOut a x w v n) i) =
      P.eval (coord U (freeOut a x w v n) j)) →
    (∀ r i, i ∈ H → ∀ j < n, ⟪answer (B r) (π r) j,U r i⟫_ℝ = 0) →
    (H.card : ℝ) * P.eval (fun r => ‖freeOut a x w v n r‖^2) ≤
      (Fintype.card I : ℝ) * P.eval (fun r => ‖paidOut a x w v B π n r‖^2)

theorem startup_mean : startup_mean_stmt := by
  intro E _ _ Ω I _ P U a x w v B π n H hs hy he hf
  apply frame_loss P U (freeOut a x w v n) (paidOut a x w v B π n) H hs hy he
  intro r i hi
  unfold paidOut freeOut
  rw [split_state,add_right_comm,inner_add_right,
    real_inner_comm (drive _ _ _) (U r i),drive_silent a _ _ n (hf r i hi),add_zero]

/-- The factor for a given hidden subset is attained by cancelling
every coordinate outside that subset. This is a geometric example. -/
def part {I : Type} [Fintype I] (U : OrthonormalBasis I ℝ E) (H : Finset I) : E :=
  ∑ i ∈ H, U i

def part_entry_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Type} [Fintype I] [DecidableEq I]
    (U : OrthonormalBasis I ℝ E) (H : Finset I) (i : I),
    ⟪U i, part U H⟫_ℝ = if i ∈ H then 1 else 0

theorem part_entry : part_entry_stmt := by
  intro E _ _ I _ _ U H i
  unfold part
  rw [inner_sum]
  simp only [orthonormal_iff_ite.mp U.orthonormal]
  exact Finset.sum_ite_eq H i (fun _ => (1:ℝ))

def part_energy_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Type} [Fintype I]
    (U : OrthonormalBasis I ℝ E) (H : Finset I), ‖part U H‖^2 = H.card

theorem part_energy : part_energy_stmt := by
  intro E _ _ I _ U H
  classical
  rw [← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ i ∈ H, ⟪U i,part U H⟫_ℝ := by
      exact sum_inner H (fun i => U i) (part U H)
    _ = ∑ _i ∈ H, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [part_entry U H i,if_pos hi]
    _ = _ := by simp

def sharp_frame_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Type} [Fintype I]
    (U : OrthonormalBasis I ℝ E) (H : Finset I),
    ∃ s r : E, (∀ i, ⟪U i,s⟫_ℝ = 1) ∧
      (∀ i ∈ H, ⟪U i,r⟫_ℝ = 0) ∧
      ‖s‖^2 = Fintype.card I ∧ ‖s+r‖^2 = H.card

theorem sharp_frame : sharp_frame_stmt := by
  intro E _ _ I _ U H
  classical
  refine ⟨part U univ, part U H - part U univ, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [part_entry,if_pos (mem_univ _)]
  · intro i hi
    rw [inner_sub_right,part_entry,part_entry,if_pos hi,if_pos (mem_univ _),sub_self]
  · rw [part_energy,card_univ]
  · rw [add_comm,sub_add_cancel,part_energy]

/-- A reset after any pilot sequence. The same input cancellation works
for the entire family of actuator maps. -/
def drive_map_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) (u : ℕ → E) (B : E ≃ₗᵢ[ℝ] E) (n : ℕ),
    drive a (fun t => B (u t)) n = B (drive a u n)

theorem drive_map : drive_map_stmt := by
  intro E _ _ a u B n
  induction n with
  | zero => exact (map_zero B).symm
  | succ n ih => rw [drive,drive,ih,map_add,map_smul]

def kill_pulses_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) (u : ℕ → E) (n : ℕ),
    u n = -(a • drive a u n) →
    ∀ B : E ≃ₗᵢ[ℝ] E, drive a (fun t => B (u t)) (n+1) = 0

theorem kill_pulses : kill_pulses_stmt := by
  intro E _ _ a u n h B
  rw [drive_map,drive,h,add_neg_cancel,map_zero]

def pulse_residual_stmt : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) (B : E ≃ₗᵢ[ℝ] E) (x u w v v' : E),
    (a • x + B u + w + v') - a • (x+v) = B u + (w + v' - a • v)

theorem pulse_residual : pulse_residual_stmt := by
  intro E _ _ a B x u w v v'
  rw [smul_add]
  abel

/-- The harmonic information cost remains logarithmic when the
controller's own losses are included in the information budget. -/
def bill (a b : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, a/(b+(i:ℝ)*a)

def log_step_stmt : Prop :=
  ∀ {b a : ℝ}, 0 < b → 0 ≤ a → Real.log (b+a) - Real.log b ≤ a/b

theorem log_step : log_step_stmt := by
  intro b a hb ha
  have hp := add_pos_of_pos_of_nonneg hb ha
  have h := Real.log_le_sub_one_of_pos (div_pos hp hb)
  rw [Real.log_div hp.ne' hb.ne',add_div,div_self hb.ne'] at h
  linarith only [h]

def bill_lower_stmt : Prop :=
  ∀ {b a : ℝ}, 0 < b → 0 ≤ a → ∀ n : ℕ,
    Real.log (b + (n:ℝ)*a) - Real.log b ≤ bill a b n

theorem bill_lower : bill_lower_stmt := by
  intro b a hb ha n
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    have hp : 0 < b+(n:ℝ)*a :=
      add_pos_of_pos_of_nonneg hb (mul_nonneg (Nat.cast_nonneg _) ha)
    have h := log_step hp ha
    unfold bill at ih ⊢
    rw [sum_range_succ,Nat.cast_succ,show b+((n:ℝ)+1)*a = b+(n:ℝ)*a+a by ring]
    linarith only [ih,h]

def feedback_cost_stmt : Prop :=
  ∀ {b a c x : ℝ} (n : ℕ), 0 < b → 0 ≤ a → 0 ≤ x →
    bill a (b+x) n ≤ c*x →
    Real.log (1 + (n:ℝ)*a/b) ≤ c*x + x/b

theorem feedback_cost : feedback_cost_stmt := by
  intro b a c x n hb ha hx h
  have hbx := add_pos_of_pos_of_nonneg hb hx
  have h1 := (bill_lower hbx ha n).trans h
  have h2 := log_step hb hx
  have pos : 0 < b+(n:ℝ)*a :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (Nat.cast_nonneg _) ha)
  have h3 := Real.log_le_log pos (show b+(n:ℝ)*a ≤ b+x+(n:ℝ)*a by linarith)
  rw [show 1+(n:ℝ)*a/b=(b+(n:ℝ)*a)/b by rw [add_div,div_self hb.ne'],
    Real.log_div pos.ne' hb.ne']
  linarith only [h1,h2,h3]

def score_bound_stmt : Prop :=
  ∀ {m s c : ℝ}, (∀ z : ℝ, 0 ≤ m-2*z*c+z^2*s) → 0 < s → c^2 ≤ m*s

theorem score_bound : score_bound_stmt := by
  intro m s c h hs
  have h1 := h (c/s)
  have h2 := mul_nonneg h1 hs.le
  have he : (m-2*(c/s)*c+(c/s)^2*s)*s = m*s-c^2 := by
    field_simp
    ring
  rw [he] at h2
  exact sub_nonneg.mp h2

def loss_information_stmt : Prop :=
  ∀ (n : ℕ) (loss info : ℕ → ℝ) {a b x : ℝ},
    0 < a → 0 < b → 0 ≤ x →
    (∑ i ∈ range n, loss i) ≤ x →
    (∀ i < n, 0 < info i ∧ info i ≤ b+x+(i:ℝ)*a) →
    (∀ i < n, ∀ z : ℝ, 0 ≤ loss i - 2*z + z^2*info i) →
    Real.log (1+(n:ℝ)*a/b) ≤ a*x+x/b

theorem loss_information : loss_information_stmt := by
  intro n loss info a b x ha hb hx hs hi hc
  apply feedback_cost n hb ha.le hx
  calc
    bill a (b+x) n ≤ ∑ i ∈ range n, a*loss i := by
      apply Finset.sum_le_sum
      intro i ii
      have hi' := mem_range.mp ii
      obtain ⟨ip,il⟩ := hi i hi'
      have hl : 0 ≤ loss i := by simpa using hc i hi' 0
      have h : (1:ℝ)^2 ≤ loss i*info i := score_bound (fun z => by
        simpa using hc i hi' z) ip
      rw [div_le_iff₀ (ip.trans_le il),mul_assoc]
      calc
        a = a*1 := (mul_one a).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((show 1 ≤ loss i*info i by simpa using h).trans
            (mul_le_mul_of_nonneg_left il hl)) ha.le
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs ha.le

/-- Scalar law after eliminating the two fresh hidden coordinates.
The gain is computed from the output cost. -/
def response (f : ℝ → ℝ) (x : ℝ) := 1+x/2-f x
def gain (f : ℝ → ℝ) (x : ℝ) :=
  response f x * (1+x) / (1+(1+x)^2)
def meanOut (f : ℝ → ℝ) (x z u : ℝ) := response f x*z+(1+x)*u
def pairCost (f : ℝ → ℝ) (x z u : ℝ) := u^2+(meanOut f x z u)^2+6

def conditional_variance_stmt : Prop :=
  ∀ a g : ℝ, g^2 = 4-2*a^2 →
    ((2*a)^2+g^2+2) - (2*a)^2/2 = 6

theorem conditional_variance : conditional_variance_stmt := by
  intro a g h
  linarith only [h]

def optimal_pair_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x z u : ℝ),
    pairCost f x z u - pairCost f x z (-(gain f x)*z) =
    (1+(1+x)^2)*(u+gain f x*z)^2

theorem optimal_pair : optimal_pair_stmt := by
  intro f x z u
  have h : 0 < 1+(1+x)^2 := by positivity
  unfold pairCost meanOut gain
  field_simp
  ring

def minimizer_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x z u : ℝ),
    pairCost f x z u ≤ pairCost f x z (-(gain f x)*z) ↔ u = -(gain f x)*z

theorem minimizer : minimizer_stmt := by
  intro f x z u
  constructor
  · intro h
    have he := optimal_pair f x z u
    have hl : (1+(1+x)^2)*(u+gain f x*z)^2 ≤ 0 := by linarith only [h,he]
    have ha := nonpos_of_mul_nonpos_right hl (by positivity)
    have hb : u+gain f x*z = 0 := by nlinarith only [ha]
    linarith only [hb]
  · intro h
    exact le_of_eq (congrArg (pairCost f x z) h)

def signal_gap_stmt : Prop :=
  ∀ (f : ℝ → ℝ), f 0 = 0 → ∀ x z u,
    meanOut f x z u - meanOut f 0 z u = x*(u+z/2)-f x*z

theorem signal_gap : signal_gap_stmt := by
  intro f hf x z u
  unfold meanOut response
  rw [hf]
  ring

def passive_zero_stmt : Prop :=
  ∀ (f : ℝ → ℝ), f 0 = 0 → ∀ x z,
    meanOut f x z (-(gain f 0)*z) - meanOut f 0 z (-(gain f 0)*z) = -f x*z

theorem passive_zero : passive_zero_stmt := by
  intro f hf x z
  rw [signal_gap f hf]
  unfold gain response
  rw [hf]
  ring

def open_loop_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x y z : ℝ),
    meanOut f x z 1 - meanOut f x z 0 =
    meanOut f y z 1 - meanOut f y z 0 ↔ x = y

theorem open_loop : open_loop_stmt := by
  intro f x y z
  unfold meanOut
  constructor
  · intro h
    linarith only [h]
  · rintro rfl
    rfl

def regression_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (x z k e : ℝ),
    z*((1-k)*z-(meanOut f x z (-(k*z))+e)) =
      z^2*(f x+(k-1/2)*x)-z*e

theorem regression : regression_stmt := by
  intro f x z k e
  unfold meanOut response
  ring

/-- Increasing secant slopes through zero on the parameter interval. -/
structure Shape (f : ℝ → ℝ) : Prop where
  origin : f 0 = 0
  pos : ∀ x, 0 ≤ x → x ≤ 1/16 → 0 ≤ f x
  slopes : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1/16 → y*f x ≤ x*f y

def power_shape_stmt : Prop :=
  ∀ {c b : ℝ}, 0 ≤ c → 0 ≤ b → Shape (fun x => c*x + b*x^2)

theorem power_shape : power_shape_stmt := by
  intro c b hc hb
  refine ⟨by ring,?_,?_⟩
  · intro x hx _
    exact add_nonneg (mul_nonneg hc hx) (mul_nonneg hb (sq_nonneg x))
  · intro x y hx hxy _
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hb hx) (hx.trans hxy))
      (sub_nonneg.mpr hxy)]

def gain_shift_stmt : Prop :=
  ∀ {f : ℝ → ℝ}, Shape f → ∀ {x : ℝ},
    0 ≤ x → x ≤ 1/16 → f x ≤ x/16 →
    x/8 ≤ gain f x-1/2 ∧ gain f x-1/2 ≤ x

theorem gain_shift : gain_shift_stmt := by
  intro f hf x hx hb hs
  have hp : 0 < 1+(1+x)^2 := by positivity
  have hl := mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+x by linarith)
  have hu := mul_nonneg (hf.pos x hx hb) (show 0 ≤ 1+x by linarith)
  have h2 := mul_le_mul_of_nonneg_left hb hx
  have h3 := mul_le_mul_of_nonneg_left hb (sq_nonneg x)
  unfold gain response
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith only [hl,h2,h3,hx]
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [hu,hx,sq_nonneg x,mul_nonneg hx (sq_nonneg x)]

def signal (f : ℝ → ℝ) (q g a x : ℝ) := q*x+g*(f x+a*x)

def scaled_shape_stmt : Prop :=
  ∀ {f : ℝ → ℝ} {q g a : ℝ}, Shape f → 0 ≤ q → 0 ≤ g → 0 ≤ a →
    Shape (signal f q g a)

theorem scaled_shape : scaled_shape_stmt := by
  intro f q g a hf hq hg ha
  refine ⟨?_,?_,?_⟩
  · simp [signal,hf.origin]
  · intro x hx hb
    exact add_nonneg (mul_nonneg hq hx) (mul_nonneg hg
      (add_nonneg (hf.pos x hx hb) (mul_nonneg ha hx)))
  · intro x y hx hxy hy
    unfold signal
    linarith only [mul_le_mul_of_nonneg_left (hf.slopes x y hx hxy hy) hg]

def false_alarm_stmt : Prop :=
  ∀ {S : ℝ → ℝ} {x y r d : ℝ}, Shape S →
    0 ≤ x → 2*x < y → y ≤ 1/16 → S y ≤ r → d ≤ r →
    d/2 ≤ r-S x

theorem false_alarm : false_alarm_stmt := by
  intro S x y r d h hx hxy hy hr hd
  have hl := h.slopes x y hx (by linarith) hy
  have hg := h.pos y (by linarith) hy
  have ht := mul_le_mul_of_nonneg_right hxy.le hg
  have hp : 0 < y := by linarith
  have hs : 2*S x ≤ S y := le_of_mul_le_mul_left
    (by linarith only [hl,ht]) hp
  linarith only [hs,hd,hr]

def slope_lower_stmt : Prop :=
  ∀ {S : ℝ → ℝ} {x y : ℝ}, Shape S →
    0 < x → x ≤ 1/16 → 0 ≤ y → y ≤ 1/16 →
    S x * |y-x| ≤ x * |S y-S x|

theorem slope_lower : slope_lower_stmt := by
  intro S x y hs hx hb hy hc
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hs.slopes x y hx.le h hc,
      mul_le_mul_of_nonneg_left (le_abs_self (S y - S x)) hx.le]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hs.slopes y x hy h hb,
      mul_le_mul_of_nonneg_left (neg_le_abs (S y - S x)) hx.le]

/-- Inversion after projecting the statistic to the signal range. -/
structure Inverse (S : ℝ → ℝ) (r y : ℝ) : Prop where
  zero : 0 ≤ y
  cap : y ≤ 1/16
  lower : 0 < y → S y ≤ r
  upper : y < 1/16 → r ≤ S y

def shape_mono_stmt : Prop :=
  ∀ {S : ℝ → ℝ} {x y : ℝ}, Shape S → 0 ≤ x → x ≤ y → y ≤ 1/16 → S x ≤ S y

theorem shape_mono : shape_mono_stmt := by
  intro S x y h hx hl hy
  rcases hl.eq_or_lt with e | e
  · rw [e]
  · have hp := lt_of_le_of_lt hx e
    exact le_of_mul_le_mul_left
      ((h.slopes x y hx hl hy).trans (mul_le_mul_of_nonneg_right hl
        (h.pos y hp.le hy))) hp

def projection_error_stmt : Prop :=
  ∀ {S : ℝ → ℝ} {x y r : ℝ}, Shape S → 0 ≤ x → x ≤ 1/16 →
    Inverse S r y → |S y-S x| ≤ |r-S x|

theorem projection_error : projection_error_stmt := by
  intro S x y r h hx hb hy
  rcases lt_trichotomy x y with lt | eq | gt
  · have ht := shape_mono h hx lt.le hy.cap
    have hr := hy.lower (hx.trans_lt lt)
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith only [hr,le_abs_self (r-S x)]
  · rw [eq,sub_self,abs_zero]
    exact abs_nonneg _
  · have ht := shape_mono h hy.zero gt.le hb
    have hr := hy.upper (gt.trans_le hb)
    rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    linarith only [hr,neg_le_abs (r-S x)]

def projection_scale_stmt : Prop :=
  ∀ {S : ℝ → ℝ} {x y r : ℝ}, Shape S → 0 < x → x ≤ 1/16 →
    Inverse S r y → S x * |y-x| ≤ x * |r-S x|

theorem projection_scale : projection_scale_stmt := by
  intro S x y r h hx hb hy
  exact (slope_lower h hx hb hy.zero hy.cap).trans
    (mul_le_mul_of_nonneg_left (projection_error h hx.le hb hy) hx.le)

/-- A lower bracket of the clipped inverse can be used in the test. -/
def decision (threshold : ℝ → ℝ) (r y : ℝ) : ℝ :=
  if threshold y ≤ r then y else 0

def no_overshoot_stmt : Prop :=
  ∀ {S : ℝ → ℝ} {x y r v : ℝ}, Shape S → 0 ≤ x →
    Inverse S r y → 0 ≤ v → v ≤ y → ∀ D : ℝ → ℝ,
    2*x < decision D r v → D v/2 ≤ r - S x

theorem no_overshoot : no_overshoot_stmt := by
  intro S x y r v h hx hy hv hle D hg
  unfold decision at hg
  split at hg
  · rename_i hd
    have h1 := shape_mono h hv hle hy.cap
    have h2 := hy.lower (show 0 < y by linarith)
    exact false_alarm h hx hg (hle.trans hy.cap) (h1.trans h2) hd
  · linarith only [hg,hx]

def detect_stmt : Prop :=
  ∀ {S : ℝ → ℝ} {x y r v : ℝ}, Shape S → 0 < x → x ≤ 1/16 →
    0 < S x → Inverse S r y → y-x/4 ≤ v → v ≤ y →
    |r-S x| ≤ S x/4 →
    ∀ D : ℝ → ℝ, (∀ u, x/2 ≤ u → u ≤ 5*x/4 → D u ≤ 3*S x/4) →
      x/2 ≤ decision D r v ∧ decision D r v ≤ 5*x/4

theorem detect : detect_stmt := by
  intro S x y r v hs hx hb hp hy hv hl he D hd
  have h1 := (projection_scale hs hx hb hy).trans (mul_le_mul_of_nonneg_left he hx.le)
  have h2 : |y-x| ≤ x/4 :=
    le_of_mul_le_mul_left (by linarith only [h1]) hp
  obtain ⟨l,u⟩ := abs_le.mp h2
  have lo : x/2 ≤ v := by linarith only [hv,l]
  have hi : v ≤ 5*x/4 := by linarith only [hl,u]
  have hr : D v ≤ r := (hd v lo hi).trans (by linarith only [(abs_le.mp he).1])
  rw [decision,if_pos hr]
  exact ⟨lo,hi⟩

end

end BlindActuator

-- Public statement comparisons and dependency reports.
example : BlindActuator.tape_agree_stmt := BlindActuator.tape_agree
#print axioms BlindActuator.tape_agree
example : BlindActuator.rotated_answer_stmt := BlindActuator.rotated_answer
#print axioms BlindActuator.rotated_answer
example : BlindActuator.fresh_vector_stmt := BlindActuator.fresh_vector
#print axioms BlindActuator.fresh_vector
example : BlindActuator.rotation_step_stmt := BlindActuator.rotation_step
#print axioms BlindActuator.rotation_step
example : BlindActuator.hidden_axis_stmt := BlindActuator.hidden_axis
#print axioms BlindActuator.hidden_axis
example : BlindActuator.split_state_stmt := BlindActuator.split_state
#print axioms BlindActuator.split_state
example : BlindActuator.drive_silent_stmt := BlindActuator.drive_silent
#print axioms BlindActuator.drive_silent
example : BlindActuator.startup_stmt := BlindActuator.startup
#print axioms BlindActuator.startup
example : BlindActuator.free_power_stmt := BlindActuator.free_power
#print axioms BlindActuator.free_power
example : BlindActuator.noiseless_cost_stmt := BlindActuator.noiseless_cost
#print axioms BlindActuator.noiseless_cost
example : BlindActuator.sum_eval_stmt := BlindActuator.sum_eval
#print axioms BlindActuator.sum_eval
example : BlindActuator.parseval_average_stmt := BlindActuator.parseval_average
#print axioms BlindActuator.parseval_average
example : BlindActuator.flat_average_stmt := BlindActuator.flat_average
#print axioms BlindActuator.flat_average
example : BlindActuator.frame_loss_stmt := BlindActuator.frame_loss
#print axioms BlindActuator.frame_loss
example : BlindActuator.startup_mean_stmt := BlindActuator.startup_mean
#print axioms BlindActuator.startup_mean
example : BlindActuator.part_entry_stmt := BlindActuator.part_entry
#print axioms BlindActuator.part_entry
example : BlindActuator.part_energy_stmt := BlindActuator.part_energy
#print axioms BlindActuator.part_energy
example : BlindActuator.sharp_frame_stmt := BlindActuator.sharp_frame
#print axioms BlindActuator.sharp_frame
example : BlindActuator.drive_map_stmt := BlindActuator.drive_map
#print axioms BlindActuator.drive_map
example : BlindActuator.kill_pulses_stmt := BlindActuator.kill_pulses
#print axioms BlindActuator.kill_pulses
example : BlindActuator.pulse_residual_stmt := BlindActuator.pulse_residual
#print axioms BlindActuator.pulse_residual
example : BlindActuator.log_step_stmt := BlindActuator.log_step
#print axioms BlindActuator.log_step
example : BlindActuator.bill_lower_stmt := BlindActuator.bill_lower
#print axioms BlindActuator.bill_lower
example : BlindActuator.feedback_cost_stmt := BlindActuator.feedback_cost
#print axioms BlindActuator.feedback_cost
example : BlindActuator.score_bound_stmt := BlindActuator.score_bound
#print axioms BlindActuator.score_bound
example : BlindActuator.loss_information_stmt := BlindActuator.loss_information
#print axioms BlindActuator.loss_information
example : BlindActuator.conditional_variance_stmt := BlindActuator.conditional_variance
#print axioms BlindActuator.conditional_variance
example : BlindActuator.optimal_pair_stmt := BlindActuator.optimal_pair
#print axioms BlindActuator.optimal_pair
example : BlindActuator.minimizer_stmt := BlindActuator.minimizer
#print axioms BlindActuator.minimizer
example : BlindActuator.signal_gap_stmt := BlindActuator.signal_gap
#print axioms BlindActuator.signal_gap
example : BlindActuator.passive_zero_stmt := BlindActuator.passive_zero
#print axioms BlindActuator.passive_zero
example : BlindActuator.open_loop_stmt := BlindActuator.open_loop
#print axioms BlindActuator.open_loop
example : BlindActuator.regression_stmt := BlindActuator.regression
#print axioms BlindActuator.regression
example : BlindActuator.power_shape_stmt := BlindActuator.power_shape
#print axioms BlindActuator.power_shape
example : BlindActuator.gain_shift_stmt := BlindActuator.gain_shift
#print axioms BlindActuator.gain_shift
example : BlindActuator.scaled_shape_stmt := BlindActuator.scaled_shape
#print axioms BlindActuator.scaled_shape
example : BlindActuator.false_alarm_stmt := BlindActuator.false_alarm
#print axioms BlindActuator.false_alarm
example : BlindActuator.slope_lower_stmt := BlindActuator.slope_lower
#print axioms BlindActuator.slope_lower
example : BlindActuator.shape_mono_stmt := BlindActuator.shape_mono
#print axioms BlindActuator.shape_mono
example : BlindActuator.projection_error_stmt := BlindActuator.projection_error
#print axioms BlindActuator.projection_error
example : BlindActuator.projection_scale_stmt := BlindActuator.projection_scale
#print axioms BlindActuator.projection_scale
example : BlindActuator.no_overshoot_stmt := BlindActuator.no_overshoot
#print axioms BlindActuator.no_overshoot
example : BlindActuator.detect_stmt := BlindActuator.detect
#print axioms BlindActuator.detect

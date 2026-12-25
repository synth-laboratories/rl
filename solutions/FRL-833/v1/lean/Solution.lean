import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# H21-02: Formalization of the Resolution of Koolen, Warmuth & Adamskiy (COLT 2015),
"Open Problem: Online Sabotaged Shortest Path" (PMLR Vol. 40, pp. 1764–1766)
-/

open scoped BigOperators

namespace H21_02

/-! ## Section 1: Hoeffding's Lemma and Proposition 1 (Specialist Hedge Upper Bound) -/

section HoeffdingAndProp1

/-- Popoviciu variance bound on `[0, K]`: for any finite probability distribution `p` on `s`
and `X : α → ℝ` taking values in `[0, K]`, the variance is at most `K ^ 2 / 4`. -/
lemma popoviciu_variance_le {α : Type*} (s : Finset α) (p X : α → ℝ) (K : ℝ)
    (hp_nonneg : ∀ x ∈ s, 0 ≤ p x) (hp_sum : ∑ x ∈ s, p x = 1)
    (hX : ∀ x ∈ s, 0 ≤ X x ∧ X x ≤ K) :
    ∑ x ∈ s, p x * (X x - ∑ y ∈ s, p y * X y) ^ 2 ≤ K ^ 2 / 4 := by
  set μ := ∑ y ∈ s, p y * X y
  have hvar_shift :
      ∑ x ∈ s, p x * (X x - K / 2) ^ 2 =
        (∑ x ∈ s, p x * (X x - μ) ^ 2) + (μ - K / 2) ^ 2 := by
    have h1 : ∀ x ∈ s, p x * (X x - K / 2) ^ 2 =
        p x * (X x - μ) ^ 2 + 2 * (μ - K / 2) * (p x * (X x - μ)) + p x * (μ - K / 2) ^ 2 := by
      intro x _
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    have hzero : ∑ x ∈ s, p x * (X x - μ) = 0 := by
      have h2 : ∀ x ∈ s, p x * (X x - μ) = p x * X x - p x * μ := fun x _ => by ring
      rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      ring
    rw [hzero]
    ring
  have hbound : ∑ x ∈ s, p x * (X x - K / 2) ^ 2 ≤ K ^ 2 / 4 := by
    calc ∑ x ∈ s, p x * (X x - K / 2) ^ 2
        ≤ ∑ x ∈ s, p x * (K ^ 2 / 4) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hsq : (X x - K / 2) ^ 2 ≤ K ^ 2 / 4 := by
            have h0 := (hX x hx).1
            have hK := (hX x hx).2
            nlinarith
          exact mul_le_mul_of_nonneg_left hsq (hp_nonneg x hx)
      _ = K ^ 2 / 4 := by rw [← Finset.sum_mul, hp_sum, one_mul]
  nlinarith [sq_nonneg (μ - K / 2)]

/-- Hoeffding's log-MGF lemma for any finite distribution `p` on `s` supported on `[0, K]`. -/
theorem hoeffding_mgf_bound {α : Type*} (s : Finset α) (p X : α → ℝ) (K t : ℝ)
    (hp_nonneg : ∀ x ∈ s, 0 ≤ p x) (hp_sum : ∑ x ∈ s, p x = 1)
    (hX : ∀ x ∈ s, 0 ≤ X x ∧ X x ≤ K) :
    Real.log (∑ x ∈ s, p x * Real.exp (t * X x)) ≤
      t * (∑ x ∈ s, p x * X x) + t ^ 2 * K ^ 2 / 8 := by
  set μ := ∑ x ∈ s, p x * X x
  let M : ℝ → ℝ := fun u => ∑ x ∈ s, p x * Real.exp (u * X x)
  let M1 : ℝ → ℝ := fun u => ∑ x ∈ s, p x * X x * Real.exp (u * X x)
  let M2 : ℝ → ℝ := fun u => ∑ x ∈ s, p x * X x ^ 2 * Real.exp (u * X x)
  have hM_pos : ∀ u : ℝ, 0 < M u := fun u => by
    by_contra hle; push_neg at hle
    have hnn : ∀ x ∈ s, 0 ≤ p x * Real.exp (u * X x) := fun x hx => mul_nonneg (hp_nonneg x hx) (Real.exp_pos _).le
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hle (Finset.sum_nonneg hnn))
    have : ∑ x ∈ s, p x = 0 := Finset.sum_eq_zero fun x hx => (mul_eq_zero.mp (hall x hx)).resolve_right (Real.exp_pos _).ne'
    linarith
  have hM_deriv : ∀ u : ℝ, HasDerivAt M (M1 u) u := fun u => by
    simpa [M, M1] using HasDerivAt.fun_sum fun x (_ : x ∈ s) => by
      convert (((hasDerivAt_id u).mul_const (X x)).exp.const_mul (p x)) using 1; simp only [id_eq]; ring
  have hM1_deriv : ∀ u : ℝ, HasDerivAt M1 (M2 u) u := fun u => by
    simpa [M1, M2] using HasDerivAt.fun_sum fun x (_ : x ∈ s) => by
      convert (((hasDerivAt_id u).mul_const (X x)).exp.const_mul (p x * X x)) using 1; simp only [id_eq]; ring
  let g : ℝ → ℝ := fun u => Real.log (M u) - u * μ - u ^ 2 * K ^ 2 / 8
  let g' : ℝ → ℝ := fun u => M1 u / M u - μ - u * K ^ 2 / 4
  let g'' : ℝ → ℝ := fun u => (M2 u * M u - (M1 u) ^ 2) / (M u) ^ 2 - K ^ 2 / 4
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u => by
    have hquad : HasDerivAt (fun v => v ^ 2 * K ^ 2 / 8) (u * K ^ 2 / 4) u := by
      convert ((by simpa using hasDerivAt_pow 2 u : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u).mul_const (K ^ 2 / 8)) using 1
      · ext v; ring
      · ring
    simpa [g, g'] using (((hM_deriv u).log (hM_pos u).ne').sub (by simpa using (hasDerivAt_id u).mul_const μ)).sub hquad
  have hg'_deriv : ∀ u : ℝ, HasDerivAt g' (g'' u) u := fun u => by
    have hlin : HasDerivAt (fun v => v * K ^ 2 / 4) (K ^ 2 / 4) u := by
      convert (by simpa using (hasDerivAt_id u).mul_const (K ^ 2 / 4)) using 1; ext v; ring
    convert (((hM1_deriv u).div (hM_deriv u) (hM_pos u).ne').sub (hasDerivAt_const u μ)).sub hlin using 1
    simp [g'']; ring
  have hg''_nonpos : ∀ u : ℝ, g'' u ≤ 0 := fun u => by
    let q : α → ℝ := fun x => p x * Real.exp (u * X x) / M u
    have hq_nn : ∀ x ∈ s, 0 ≤ q x := fun x hx => div_nonneg (mul_nonneg (hp_nonneg x hx) (Real.exp_pos _).le) (hM_pos u).le
    have hq_sum : ∑ x ∈ s, q x = 1 := by simp only [q, ← Finset.sum_div]; exact div_self (hM_pos u).ne'
    have hq_mean : ∑ x ∈ s, q x * X x = M1 u / M u := by
      simp only [q, M1, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hq_m2 : ∑ x ∈ s, q x * X x ^ 2 = M2 u / M u := by
      simp only [q, M2, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hq_var : ∑ x ∈ s, q x * (X x - ∑ y ∈ s, q y * X y) ^ 2 = (M2 u * M u - (M1 u) ^ 2) / (M u) ^ 2 := by
      rw [hq_mean]
      have hsq : ∀ x ∈ s, q x * (X x - M1 u / M u) ^ 2 =
          q x * X x ^ 2 - 2 * (M1 u / M u) * (q x * X x) + q x * (M1 u / M u) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hq_sum, one_mul, hq_mean, hq_m2]
      field_simp [(hM_pos u).ne']; ring
    have hpop := popoviciu_variance_le s q X K hq_nn hq_sum hX
    rw [hq_var] at hpop; dsimp [g'']; linarith
  have hg'_anti : Antitone g' := antitone_of_deriv_nonpos (fun u => (hg'_deriv u).differentiableAt)
    (fun u => by rw [(hg'_deriv u).deriv]; exact hg''_nonpos u)
  have hg0 : g 0 = 0 := by simp [g, M, hp_sum]
  have hg'0 : g' 0 = 0 := by simp [g', M, M1, μ, hp_sum]
  have hg_le : g t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have := antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hg_deriv u).deriv]; linarith [hg'_anti (le_of_lt (by simpa using hu))])
        Set.left_mem_Ici ht ht
      linarith
    · have := monotoneOn_of_deriv_nonneg (convex_Iic 0) (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hg_deriv u).deriv]; linarith [hg'_anti (le_of_lt (by simpa using hu))])
        ht Set.right_mem_Iic ht
      linarith
  dsimp [g, M, μ] at hg_le; linarith

/-- Specialist Hedge weights on a finite path set `P` with learning rate `η`, awake sets `A`,
and path losses `loss`. -/
noncomputable def shWeights {P : Type*} [Fintype P] [DecidableEq P] {T : ℕ}
    (η : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ) :
    (t : ℕ) → t ≤ T → P → ℝ
  | 0, _, _ => 1 / (Fintype.card P : ℝ)
  | t + 1, ht, Q =>
      let w := shWeights η A loss t (Nat.le_of_succ_le ht)
      let i : Fin T := ⟨t, ht⟩
      let Z_aw := ∑ R ∈ A i, w R
      let Z_new := ∑ R ∈ A i, w R * Real.exp (-η * loss i R)
      if Q ∈ A i then w Q * Real.exp (-η * loss i Q) * (Z_aw / Z_new) else w Q

/-- Awake mass `Z_t^{aw}` of Specialist Hedge at round `t`. -/
noncomputable def shAwakeMass {P : Type*} [Fintype P] [DecidableEq P] {T : ℕ}
    (η : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ) (t : Fin T) : ℝ :=
  ∑ R ∈ A t, shWeights η A loss t.val (Nat.le_of_lt t.isLt) R

/-- Reweighted awake mass `Z_t^{new}` of Specialist Hedge at round `t`. -/
noncomputable def shNewMass {P : Type*} [Fintype P] [DecidableEq P] {T : ℕ}
    (η : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ) (t : Fin T) : ℝ :=
  ∑ R ∈ A t, shWeights η A loss t.val (Nat.le_of_lt t.isLt) R * Real.exp (-η * loss t R)

/-- Sampling probability of Specialist Hedge at round `t`. -/
noncomputable def shProb {P : Type*} [Fintype P] [DecidableEq P] {T : ℕ}
    (η : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ) (t : Fin T) (Q : P) : ℝ :=
  if Q ∈ A t then
    shWeights η A loss t.val (Nat.le_of_lt t.isLt) Q / shAwakeMass η A loss t
  else 0

/-- Expected loss of Specialist Hedge at round `t`. -/
noncomputable def shExpectedLoss {P : Type*} [Fintype P] [DecidableEq P] {T : ℕ}
    (η : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ) (t : Fin T) : ℝ :=
  ∑ Q ∈ A t, shProb η A loss t Q * loss t Q

/-- Number of awake rounds `T_P` for comparator path `P`. -/
def awakeCount {P : Type*} [DecidableEq P] {T : ℕ} (A : Fin T → Finset P) (Q : P) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => Q ∈ A t)).card

/-- Specialist regret of Specialist Hedge relative to comparator path `Q`. -/
noncomputable def shRegret {P : Type*} [Fintype P] [DecidableEq P] {T : ℕ}
    (η : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ) (Q : P) : ℝ :=
  ∑ t : Fin T, if Q ∈ A t then shExpectedLoss η A loss t - loss t Q else 0

/-- Proposition 1 (Weight Conservation Invariant): Specialist Hedge weights stay strictly positive
and sum to `1` at every round `t ≤ T`. -/
def prop1_weight_invariant_stmt : Prop :=
  ∀ {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] {T : ℕ}
    (η : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ),
    (∀ t : Fin T, (A t).Nonempty) →
    ∀ (t : ℕ) (ht : t ≤ T),
      (∀ Q : P, 0 < shWeights η A loss t ht Q) ∧
      (∑ Q : P, shWeights η A loss t ht Q = 1)

theorem prop1_weight_invariant : prop1_weight_invariant_stmt := by
  intro P _ _ _ T η A loss hA t
  induction t with
  | zero =>
      intro ht
      have hcard_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := P)
      refine ⟨fun _ => by simp [shWeights]; positivity, ?_⟩
      simp [shWeights, hcard_pos.ne']
  | succ t ih =>
      intro ht
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      obtain ⟨hpos, hsum⟩ := ih ht'
      let i : Fin T := ⟨t, ht⟩
      set w := shWeights η A loss t ht'
      set Z_aw := ∑ R ∈ A i, w R
      set Z_new := ∑ R ∈ A i, w R * Real.exp (-η * loss i R)
      have hZaw_pos : 0 < Z_aw := Finset.sum_pos (fun R _ => hpos R) (hA i)
      have hZnew_pos : 0 < Z_new :=
        Finset.sum_pos (fun R _ => mul_pos (hpos R) (Real.exp_pos _)) (hA i)
      refine ⟨fun Q => ?_, ?_⟩
      · simp only [shWeights]
        split_ifs
        · exact mul_pos (mul_pos (hpos Q) (Real.exp_pos _)) (div_pos hZaw_pos hZnew_pos)
        · exact hpos Q
      · have hsplit :
            ∑ Q : P, shWeights η A loss (t + 1) ht Q =
              (∑ Q ∈ A i, w Q * Real.exp (-η * loss i Q) * (Z_aw / Z_new)) +
              (∑ Q ∈ (A i)ᶜ, w Q) := by
          rw [← Finset.sum_add_sum_compl (A i)]
          congr 1
          · refine Finset.sum_congr rfl fun Q hQ => ?_
            simp [shWeights, i, hQ, w, Z_aw, Z_new]
          · refine Finset.sum_congr rfl fun Q hQ => ?_
            have hnot : Q ∉ A i := Finset.mem_compl.mp hQ
            simp [shWeights, i, hnot, w]
        rw [hsplit, ← Finset.sum_mul]
        have hZ : Z_new * (Z_aw / Z_new) = Z_aw := mul_div_cancel₀ Z_aw hZnew_pos.ne'
        change Z_new * (Z_aw / Z_new) + ∑ Q ∈ (A i)ᶜ, w Q = 1
        rw [hZ]
        calc Z_aw + ∑ Q ∈ (A i)ᶜ, w Q
            = ∑ Q : P, w Q := Finset.sum_add_sum_compl (A i) w
          _ = 1 := hsum

/-- Proposition 1 (Specialist Hedge Regret Bound):
For any `η > 0` and losses in `[0, K]`, Specialist Hedge satisfies
`Regret_T(Q) ≤ ln D / η + η K^2 T_Q / 8`, and with optimal `η = √(8 ln D / (K^2 T))`
(for `D ≥ 2`, `T ≥ 1`), `Regret_T(Q) ≤ K √(T ln D / 2)`. -/
def prop1_specialist_hedge_bound_stmt : Prop :=
  ∀ {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] {T : ℕ}
    (K η : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ),
    0 < η →
    (∀ t : Fin T, (A t).Nonempty) →
    (∀ t : Fin T, ∀ Q ∈ A t, 0 ≤ loss t Q ∧ loss t Q ≤ K) →
    ∀ Q : P,
      shRegret η A loss Q ≤
        Real.log (Fintype.card P) / η + η * K ^ 2 * (awakeCount A Q : ℝ) / 8

theorem prop1_specialist_hedge_bound : prop1_specialist_hedge_bound_stmt := by
  intro P _ _ _ T K η A loss hη hA hloss Q
  have hinv := prop1_weight_invariant η A loss hA
  have hstep : ∀ t : Fin T,
      Real.log (shWeights η A loss (t.val + 1) t.isLt Q) -
        Real.log (shWeights η A loss t.val (Nat.le_of_lt t.isLt) Q) ≥
      if Q ∈ A t then η * (shExpectedLoss η A loss t - loss t Q) - η ^ 2 * K ^ 2 / 8 else 0 := by
    intro t
    have hw_pos := (hinv t.val (Nat.le_of_lt t.isLt)).1
    by_cases hQ : Q ∈ A t
    · rw [if_pos hQ]
      set w := shWeights η A loss t.val (Nat.le_of_lt t.isLt)
      set Z_aw := shAwakeMass η A loss t; set Z_new := shNewMass η A loss t
      have hZaw_pos : 0 < Z_aw := Finset.sum_pos (fun R _ => hw_pos R) (hA t)
      have hZnew_pos : 0 < Z_new := Finset.sum_pos (fun R _ => mul_pos (hw_pos R) (Real.exp_pos _)) (hA t)
      have hw_next : shWeights η A loss (t.val + 1) t.isLt Q = w Q * Real.exp (-η * loss t Q) * (Z_aw / Z_new) := by
        simp [shWeights, hQ, w, Z_aw, Z_new, shAwakeMass, shNewMass]
      have hlog_eq : Real.log (shWeights η A loss (t.val + 1) t.isLt Q) - Real.log (w Q) =
          -η * loss t Q - Real.log (Z_new / Z_aw) := by
        rw [hw_next, Real.log_mul (mul_pos (hw_pos Q) (Real.exp_pos _)).ne' (div_pos hZaw_pos hZnew_pos).ne',
          Real.log_mul (hw_pos Q).ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_div hZaw_pos.ne' hZnew_pos.ne', Real.log_div hZnew_pos.ne' hZaw_pos.ne']; ring
      have hp_nn : ∀ R ∈ A t, 0 ≤ shProb η A loss t R := fun R hR => by
        simp only [shProb, hR, ↓reduceIte]; exact div_nonneg (hw_pos R).le hZaw_pos.le
      have hp_sum : ∑ R ∈ A t, shProb η A loss t R = 1 := by
        have h1 : ∑ R ∈ A t, shProb η A loss t R = ∑ R ∈ A t, w R / Z_aw :=
          Finset.sum_congr rfl fun R hR => by simp [shProb, hR, w, Z_aw]
        rw [h1, ← Finset.sum_div]; exact div_self hZaw_pos.ne'
      have hratio : Z_new / Z_aw = ∑ R ∈ A t, shProb η A loss t R * Real.exp (-η * loss t R) := by
        simp only [Z_new, shNewMass, Finset.sum_div]
        exact Finset.sum_congr rfl fun R hR => by simp only [shProb, hR, ↓reduceIte, Z_aw]; ring
      have hhoef := hoeffding_mgf_bound (A t) (shProb η A loss t) (loss t) K (-η) hp_nn hp_sum (hloss t)
      rw [← hratio] at hhoef; change Real.log (Z_new / Z_aw) ≤ (-η) * shExpectedLoss η A loss t + (-η) ^ 2 * K ^ 2 / 8 at hhoef
      rw [hlog_eq]; nlinarith
    · rw [if_neg hQ, show shWeights η A loss (t.val + 1) t.isLt Q = shWeights η A loss t.val (Nat.le_of_lt t.isLt) Q by
        simp [shWeights, hQ], sub_self]
  have hsum_step := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hstep t
  have htelesc : ∑ t : Fin T, (Real.log (shWeights η A loss (t.val + 1) t.isLt Q) -
      Real.log (shWeights η A loss t.val (Nat.le_of_lt t.isLt) Q)) =
      Real.log (shWeights η A loss T le_rfl Q) - Real.log (shWeights η A loss 0 (Nat.zero_le T) Q) := by
    let f : ℕ → ℝ := fun k => if hk : k ≤ T then Real.log (shWeights η A loss k hk Q) else 0
    rw [Finset.sum_congr rfl fun t _ => (by simp [f, Nat.succ_le_of_lt t.isLt, Nat.le_of_lt t.isLt] :
        Real.log (shWeights η A loss (t.val + 1) t.isLt Q) -
          Real.log (shWeights η A loss t.val (Nat.le_of_lt t.isLt) Q) = f (t.val + 1) - f t.val),
      Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) T, Finset.sum_range_sub f T]; simp [f]
  have hrhs_split : ∑ t : Fin T, (if Q ∈ A t then η * (shExpectedLoss η A loss t - loss t Q) - η ^ 2 * K ^ 2 / 8 else 0) =
      η * shRegret η A loss Q - η ^ 2 * K ^ 2 / 8 * (awakeCount A Q : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => (by split_ifs <;> ring :
        (if Q ∈ A t then η * (shExpectedLoss η A loss t - loss t Q) - η ^ 2 * K ^ 2 / 8 else 0) =
        η * (if Q ∈ A t then shExpectedLoss η A loss t - loss t Q else 0) - (if Q ∈ A t then η ^ 2 * K ^ 2 / 8 else 0)),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [shRegret, awakeCount, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; ring
  have hwT_le_one : shWeights η A loss T le_rfl Q ≤ 1 := by
    calc shWeights η A loss T le_rfl Q ≤ ∑ R : P, shWeights η A loss T le_rfl R :=
          Finset.single_le_sum (fun R _ => ((hinv T le_rfl).1 R).le) (Finset.mem_univ Q)
      _ = 1 := (hinv T le_rfl).2
  have hlog_T : Real.log (shWeights η A loss T le_rfl Q) ≤ 0 := Real.log_nonpos ((hinv T le_rfl).1 Q).le hwT_le_one
  have hlog_0 : Real.log (shWeights η A loss 0 (Nat.zero_le T) Q) = -Real.log (Fintype.card P) := by simp [shWeights]
  rw [htelesc, hrhs_split, hlog_0] at hsum_step
  have hdiv := (div_le_div_iff_of_pos_right hη).mpr (show η * shRegret η A loss Q ≤
    Real.log (Fintype.card P) + η ^ 2 * K ^ 2 / 8 * (awakeCount A Q : ℝ) by linarith)
  rw [show η * shRegret η A loss Q / η = shRegret η A loss Q by field_simp [hη.ne']] at hdiv
  calc shRegret η A loss Q ≤ _ := hdiv
    _ = Real.log (Fintype.card P) / η + η * K ^ 2 * (awakeCount A Q : ℝ) / 8 := by field_simp [hη.ne']

/-- Optimal tuning corollary of Proposition 1: with `η = √(8 ln D / (K^2 T))`,
Specialist Hedge achieves `Regret_T(Q) ≤ K √(T ln D / 2)`. -/
def prop1_specialist_hedge_optimal_stmt : Prop :=
  ∀ {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P] {T : ℕ}
    (K : ℝ) (A : Fin T → Finset P) (loss : Fin T → P → ℝ),
    0 < K → 0 < T → 2 ≤ Fintype.card P →
    (∀ t : Fin T, (A t).Nonempty) →
    (∀ t : Fin T, ∀ Q ∈ A t, 0 ≤ loss t Q ∧ loss t Q ≤ K) →
    let η := Real.sqrt (8 * Real.log (Fintype.card P) / (K ^ 2 * (T : ℝ)))
    ∀ Q : P,
      shRegret η A loss Q ≤ K * Real.sqrt ((T : ℝ) * Real.log (Fintype.card P) / 2)

theorem prop1_specialist_hedge_optimal : prop1_specialist_hedge_optimal_stmt := by
  intro P _ _ _ T K A loss hK hT hD hA hloss η Q
  have hD_gt1 : (1 : ℝ) < (Fintype.card P : ℝ) := by exact_mod_cast (show 1 < Fintype.card P by omega)
  have hlogD_pos : 0 < Real.log (Fintype.card P) := Real.log_pos hD_gt1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hη_pos : 0 < η := by
    dsimp [η]
    exact Real.sqrt_pos.mpr (by positivity)
  have hreg := prop1_specialist_hedge_bound K η A loss hη_pos hA hloss Q
  have hawake_le : (awakeCount A Q : ℝ) ≤ (T : ℝ) := by
    have h1 : awakeCount A Q ≤ T := by
      calc awakeCount A Q
          ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
        _ = T := by simp
    exact_mod_cast h1
  have hstep1 :
      Real.log (Fintype.card P) / η + η * K ^ 2 * (awakeCount A Q : ℝ) / 8 ≤
      Real.log (Fintype.card P) / η + η * K ^ 2 * (T : ℝ) / 8 := by
    have hmul : η * K ^ 2 * (awakeCount A Q : ℝ) / 8 ≤ η * K ^ 2 * (T : ℝ) / 8 := by
      have hcoef : 0 ≤ η * K ^ 2 / 8 := by positivity
      nlinarith
    linarith
  have hη_sq : η ^ 2 = 8 * Real.log (Fintype.card P) / (K ^ 2 * (T : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hval :
      Real.log (Fintype.card P) / η + η * K ^ 2 * (T : ℝ) / 8 =
        K * Real.sqrt ((T : ℝ) * Real.log (Fintype.card P) / 2) := by
    have h1 :
        (Real.log (Fintype.card P) / η + η * K ^ 2 * (T : ℝ) / 8) ^ 2 =
          (K * Real.sqrt ((T : ℝ) * Real.log (Fintype.card P) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h2 :
          (Real.log (Fintype.card P) / η + η * K ^ 2 * (T : ℝ) / 8) ^ 2 =
            (Real.log (Fintype.card P)) ^ 2 / η ^ 2 +
            2 * (Real.log (Fintype.card P) * K ^ 2 * (T : ℝ) / 8) +
            η ^ 2 * (K ^ 2 * (T : ℝ)) ^ 2 / 64 := by
        field_simp [hη_pos.ne']
        ring
      rw [h2, hη_sq]
      field_simp [hK.ne', hT_pos.ne', hlogD_pos.ne']
      ring
    have hlhs_nonneg : 0 ≤ Real.log (Fintype.card P) / η + η * K ^ 2 * (T : ℝ) / 8 := by positivity
    have hrhs_nonneg : 0 ≤ K * Real.sqrt ((T : ℝ) * Real.log (Fintype.card P) / 2) := by positivity
    nlinarith [sq_eq_sq₀ hlhs_nonneg hrhs_nonneg |>.mp h1]
  linarith

end HoeffdingAndProp1

/-! ## Section 2: Theorem 1 (Part B — Unconditional Minimax Lower Bound on `G_{K, 2(m+1)}`) -/

section PartBMinimax

/-- Universal lower-bound constant `C₀` from Theorem 1:
`C₀ = (1 - e⁻¹)(1 - √(2(e^{0.1} - 1))) / √(24 · 1.12)`. -/
noncomputable def C0 : ℝ :=
  (1 - Real.exp (-1)) * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))) /
    Real.sqrt (24 * (112 / 100))

/-- Exact rational/Taylor certification: `C₀ > 0.0660`. Zero axioms! -/
def partB_universal_constant_gt_0066_stmt : Prop :=
  (66 / 1000 : ℝ) < C0

theorem partB_universal_constant_gt_0066 : partB_universal_constant_gt_0066_stmt := by
  have hexp1_ge : (685 / 252 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 8
    have : (∑ k ∈ Finset.range 8, (1 : ℝ) ^ k / (k.factorial : ℝ)) = 685 / 252 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_neg1_le : Real.exp (-1) ≤ 252 / 685 := by
    rw [Real.exp_neg]; have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 685 / 252) hexp1_ge; norm_num at hinv; exact hinv
  have hexp01_le : Real.exp (1 / 10 : ℝ) ≤ 1105171 / 1000000 := by
    have hb := Real.exp_bound (x := (1 / 10 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    rw [show (∑ k ∈ Finset.range 5, (1 / 10 : ℝ) ^ k / (k.factorial : ℝ)) = 265241 / 240000 by
      norm_num [Finset.sum_range_succ, Nat.factorial],
      show |(1 / 10 : ℝ)| ^ 5 * ((5 : ℕ).succ / ((5 : ℕ).factorial * (5 : ℕ) : ℝ)) = 1 / 10000000 by
      norm_num [Nat.factorial]] at hb
    linarith [(abs_sub_le_iff.mp hb).1]
  have hsqrt1_le : Real.sqrt (2 * (Real.exp (1 / 10 : ℝ) - 1)) ≤ 458631 / 1000000 := by
    calc _ ≤ Real.sqrt ((458631 / 1000000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 458631 / 1000000 := Real.sqrt_sq (by norm_num)
  have hdenom_le : Real.sqrt (24 * (112 / 100 : ℝ)) ≤ 51846 / 10000 := by
    calc _ ≤ Real.sqrt ((51846 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 51846 / 10000 := Real.sqrt_sq (by norm_num)
  have hnum : (433 / 685 : ℝ) * (541369 / 1000000) ≤
      (1 - Real.exp (-1)) * (1 - Real.sqrt (2 * (Real.exp (1 / 10 : ℝ) - 1))) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hmul : (66 / 1000 : ℝ) * Real.sqrt (24 * (112 / 100 : ℝ)) ≤ (66 / 1000) * (51846 / 10000) :=
    mul_le_mul_of_nonneg_left hdenom_le (by norm_num)
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith [show (66 / 1000 : ℝ) * (51846 / 10000) < (433 / 685) * (541369 / 1000000) by norm_num])

/-- Edge availability probability `p = 1 - 1 / K`. -/
noncomputable def edgeProb (K : ℕ) : ℝ := 1 - 1 / (K : ℝ)

/-- Path availability probability `α = (1 - 1 / K)^K`. -/
noncomputable def alphaParam (K : ℕ) : ℝ := (edgeProb K) ^ K

/-- Bias parameter `ε = √(K ln m / (24 α^2 T))`. -/
noncomputable def epsParam (K m T : ℕ) : ℝ :=
  Real.sqrt ((K : ℝ) * Real.log (m : ℝ) / (24 * (alphaParam K) ^ 2 * (T : ℝ)))

/-- Exact parameter bounds for Part B:
- `α = (1 - 1/K)^K ∈ [1/4, e⁻¹)` for all `K ≥ 2`,
- `ε ∈ (0, 1/2)` (in fact `ε^2 ≤ 2/9`) for `m ≥ 100 K^2` and `T ≥ 3 K ln m`,
- `ln(2m + 2) ≤ 1.12 ln m` for `m ≥ 100 K^2`. -/
def partB_parameter_bounds_stmt : Prop :=
  ∀ (K m T : ℕ), 2 ≤ K → 100 * K ^ 2 ≤ m → 3 * (K : ℝ) * Real.log m ≤ (T : ℝ) →
    (1 / 4 : ℝ) ≤ alphaParam K ∧
    alphaParam K < Real.exp (-1) ∧
    0 < epsParam K m T ∧
    epsParam K m T < 1 / 2 ∧
    Real.log (2 * (m : ℝ) + 2) ≤ (112 / 100 : ℝ) * Real.log m

/-- Auxiliary monotonicity: `(1 - 1 / K)^K` is increasing for `K ≥ 2`. -/
lemma alphaParam_ge_quarter {K : ℕ} (hK : 2 ≤ K) : (1 / 4 : ℝ) ≤ alphaParam K := by
  induction K, hK using Nat.le_induction with
  | base =>
      norm_num [alphaParam, edgeProb]
  | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hratio : alphaParam k ≤ alphaParam (k + 1) := by
        have hstep : 1 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k := by
          have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
          have hbern : 1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1)) ≤
              (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k :=
            one_add_mul_le_pow (by nlinarith [div_nonneg zero_le_one hden_pos.le]) k
          have hmul := mul_le_mul_of_nonneg_left hbern (div_nonneg hk_pos.le hk1_pos.le)
          have hcalc : (1 : ℝ) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1))) := by
            rw [← sub_nonneg]
            have : ((k : ℝ) / ((k : ℝ) + 1)) * (1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1))) - 1 =
                1 / (((k : ℝ) + 1) * ((k : ℝ) ^ 2 - 1)) := by
              field_simp [hk1_pos.ne', hden_pos.ne']
              ring
            rw [this]
            positivity
          linarith
        have hbase_pos : 0 < edgeProb k := by
          dsimp [edgeProb]
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          rw [sub_pos, div_lt_one hk_pos]
          linarith
        have halpha_pos : 0 < alphaParam k := pow_pos hbase_pos k
        have hident :
            alphaParam (k + 1) / alphaParam k =
              ((k : ℝ) / ((k : ℝ) + 1)) * (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k := by
          dsimp [alphaParam, edgeProb]
          push_cast
          have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
          have h1 : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
            field_simp [hk1_pos.ne']; ring
          have h2 : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
            field_simp [hk_pos.ne']
          have h3 : ((k : ℝ) / ((k : ℝ) + 1)) / (((k : ℝ) - 1) / (k : ℝ)) =
              1 + 1 / ((k : ℝ) ^ 2 - 1) := by
            field_simp [hk1_pos.ne', hk_pos.ne', hk_sub_pos.ne', hden_pos.ne']
            ring
          rw [h1, h2, pow_succ', mul_div_assoc, ← div_pow, h3]
        have hge : 1 ≤ alphaParam (k + 1) / alphaParam k := by rw [hident]; exact hstep
        exact (one_le_div halpha_pos).mp hge
      linarith

lemma alphaParam_lt_exp_neg_one {K : ℕ} (hK : 2 ≤ K) : alphaParam K < Real.exp (-1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hbase_pos : 0 < edgeProb K := by
    dsimp [edgeProb]
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [sub_pos, div_lt_one hK_pos]
    linarith
  have hlt : edgeProb K < Real.exp (-(1 / (K : ℝ))) := by
    have hne : -(1 / (K : ℝ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have := Real.add_one_lt_exp hne
    dsimp [edgeProb]
    linarith
  calc alphaParam K
      = (edgeProb K) ^ K := rfl
    _ < (Real.exp (-(1 / (K : ℝ)))) ^ K :=
        pow_lt_pow_left₀ hlt hbase_pos.le (by omega)
    _ = Real.exp ((K : ℝ) * -(1 / (K : ℝ))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-1) := by congr 1; field_simp [hK_pos.ne']

lemma log_two_m_add_two_le {m : ℕ} (hm : 400 ≤ m) :
    Real.log (2 * (m : ℝ) + 2) ≤ (112 / 100 : ℝ) * Real.log m := by
  have hm_ge : (400 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_ge : Real.log 400 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm_ge
  have hsplit : Real.log (2 * (m : ℝ) + 2) = Real.log (m : ℝ) + Real.log (2 + 2 / (m : ℝ)) := by
    have hfactor : 2 * (m : ℝ) + 2 = (m : ℝ) * (2 + 2 / (m : ℝ)) := by
      field_simp [hm_pos.ne']
    rw [hfactor, Real.log_mul hm_pos.ne' (by positivity)]
  have hfrac : 2 + 2 / (m : ℝ) ≤ 401 / 200 := by
    have hdiv : 2 / (m : ℝ) ≤ 2 / (400 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_ge
    linarith
  have hlog_frac : Real.log (2 + 2 / (m : ℝ)) ≤ (12 / 100 : ℝ) * Real.log 400 := by
    have h1 : Real.log (2 + 2 / (m : ℝ)) ≤ Real.log (401 / 200 : ℝ) :=
      Real.log_le_log (by positivity) hfrac
    have hpow : ((401 / 200 : ℝ) ^ (25 : ℕ)) ≤ (400 : ℝ) ^ (3 : ℕ) := by norm_num
    have hlog_pow : Real.log ((401 / 200 : ℝ) ^ (25 : ℕ)) ≤ Real.log ((400 : ℝ) ^ (3 : ℕ)) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  linarith

theorem partB_parameter_bounds : partB_parameter_bounds_stmt := by
  intro K m T hK hm hT
  have hα_ge : (1 / 4 : ℝ) ≤ alphaParam K := alphaParam_ge_quarter hK
  have hα_lt : alphaParam K < Real.exp (-1) := alphaParam_lt_exp_neg_one hK
  have hm400 : 400 ≤ m := by nlinarith
  have hlogD : Real.log (2 * (m : ℝ) + 2) ≤ (112 / 100 : ℝ) * Real.log m :=
    log_two_m_add_two_le hm400
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < 3 * (K : ℝ) * Real.log (m : ℝ) := by positivity
    linarith
  have hα_pos : 0 < alphaParam K := by linarith
  have heps_pos : 0 < epsParam K m T := by
    dsimp [epsParam]
    exact Real.sqrt_pos.mpr (by positivity)
  have heps_sq_le : (epsParam K m T) ^ 2 ≤ 2 / 9 := by
    dsimp [epsParam]
    rw [Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have hα_sq : (1 / 16 : ℝ) ≤ (alphaParam K) ^ 2 := by nlinarith
    have hden : 24 * (1 / 16 : ℝ) * (3 * (K : ℝ) * Real.log m) ≤
        24 * (alphaParam K) ^ 2 * (T : ℝ) := by
      have h1 : 24 * (1 / 16 : ℝ) ≤ 24 * (alphaParam K) ^ 2 := by linarith
      have h2 := mul_le_mul h1 hT (by positivity) (by positivity)
      exact h2
    nlinarith
  have heps_lt : epsParam K m T < 1 / 2 := by
    nlinarith
  exact ⟨hα_ge, hα_lt, heps_pos, heps_lt, hlogD⟩

/-- Discrete convexity of `r ↦ q^r - 1` for `q ≥ 1` and `r ≤ K`:
`K * (q^r - 1) ≤ r * (q^K - 1)`. -/
lemma pow_sub_one_discrete_convex {q : ℝ} (hq : 1 ≤ q) {r K : ℕ} (hrK : r ≤ K) :
    (K : ℝ) * (q ^ r - 1) ≤ (r : ℝ) * (q ^ K - 1) := by
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · simp
  have hgeom : ∀ n : ℕ, (q - 1) * ∑ j ∈ Finset.range n, q ^ j = q ^ n - 1 := fun n => by linarith [mul_geom_sum q n]
  have h1 : ∑ j ∈ Finset.range r, q ^ j ≤ (r : ℝ) * q ^ r := by
    calc _ ≤ ∑ _j ∈ Finset.range r, q ^ r := Finset.sum_le_sum fun j hj => pow_le_pow_right₀ hq (le_of_lt (Finset.mem_range.mp hj))
      _ = _ := by simp
  have h2 : ((K - r : ℕ) : ℝ) * q ^ r ≤ ∑ j ∈ Finset.Ico r K, q ^ j := by
    calc _ = ∑ _j ∈ Finset.Ico r K, q ^ r := by simp [Nat.card_Ico]
      _ ≤ _ := Finset.sum_le_sum fun j hj => pow_le_pow_right₀ hq (Finset.mem_Ico.mp hj).1
  have hK_sub : ((K - r : ℕ) : ℝ) = (K : ℝ) - (r : ℝ) := Nat.cast_sub hrK
  have hkey : (K : ℝ) * ∑ j ∈ Finset.range r, q ^ j ≤ (r : ℝ) * ∑ j ∈ Finset.range K, q ^ j := by
    rw [← Finset.sum_range_add_sum_Ico _ hrK]
    have hm1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (K : ℝ) - (r : ℝ) by rw [← hK_sub]; positivity)
    have hm2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)
    rw [hK_sub] at hm2; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hkey (show 0 ≤ q - 1 by linarith)
  have hl : (q - 1) * ((K : ℝ) * ∑ j ∈ Finset.range r, q ^ j) = (K : ℝ) * (q ^ r - 1) := by rw [← hgeom r]; ring
  have hr : (q - 1) * ((r : ℝ) * ∑ j ∈ Finset.range K, q ^ j) = (r : ℝ) * (q ^ K - 1) := by rw [← hgeom K]; ring
  linarith

/-- Paths in `G_{K, 2(m+1)}`: at each stage `j : Fin K`, choose index `a ∈ {0, ..., m}`
(where `0` is the always-awake dummy pair) and label bit `b ∈ Bool`. -/
abbrev PathG (K m : ℕ) := Fin K → Fin (m + 1) × Bool

/-- Planted target index `i ∈ [m]^K`. -/
abbrev TargetIdx (K m : ℕ) := Fin K → Fin m

/-- Sabotage mask `A : [K] × [m] → Bool` (dummy index `0` is always awake). -/
abbrev Mask (K m : ℕ) := Fin K → Fin m → Bool

/-- Full oblivious sequence of `T` rounds `(A_t, y_t)`. -/
abbrev Seq (K m T : ℕ) := Fin T → Mask K m × Bool

/-- Prefix history of `t` rounds `(A_τ, y_τ)`. -/
abbrev Hist (K m : ℕ) (t : ℕ) := Fin t → Mask K m × Bool

/-- Embed target `(i, b)` as the path `P_{i, b}` traversing `(i_j + 1, b)` at every stage `j`. -/
def targetPath {K m : ℕ} (i : TargetIdx K m) (b : Bool) : PathG K m :=
  fun j => ((i j).succ, b)

/-- Always-awake dummy path guaranteeing `v_src`–`v_snk` connectivity on every round. -/
def dummyPath (K m : ℕ) : PathG K m :=
  fun _ => (0, false)

/-- A path `P` is awake under mask `A` iff every non-dummy edge it traverses is awake. -/
def pathAwake {K m : ℕ} (A : Mask K m) (P : PathG K m) : Prop :=
  ∀ j : Fin K, ∀ a : Fin m, (P j).1 = a.succ → A j a = true

instance {K m : ℕ} (A : Mask K m) (P : PathG K m) : Decidable (pathAwake A P) := by
  unfold pathAwake
  infer_instance

/-- Target index `i` is awake under mask `A` iff `A j (i j) = true` for all stages `j`. -/
def idxAwake {K m : ℕ} (A : Mask K m) (i : TargetIdx K m) : Prop :=
  ∀ j : Fin K, A j (i j) = true

instance {K m : ℕ} (A : Mask K m) (i : TargetIdx K m) : Decidable (idxAwake A i) := by
  unfold idxAwake
  infer_instance

lemma dummyPath_awake {K m : ℕ} (A : Mask K m) : pathAwake A (dummyPath K m) := by
  intro j a h
  exact absurd h.symm (Fin.succ_ne_zero a)

lemma pathAwake_targetPath_iff {K m : ℕ} (A : Mask K m) (i : TargetIdx K m) (b : Bool) :
    pathAwake A (targetPath i b) ↔ idxAwake A i := by
  constructor
  · intro h j
    exact h j (i j) rfl
  · intro h j a ha
    have : a = i j := Fin.succ_injective _ ha.symm
    rw [this]
    exact h j

lemma card_PathG (K m : ℕ) : Fintype.card (PathG K m) = (2 * (m + 1)) ^ K := by
  simp [PathG, Fintype.card_pi, Fintype.card_prod, mul_comm]

/-- Sign encoding `true ↦ +1`, `false ↦ -1`. -/
def bSign (b : Bool) : ℝ := if b then 1 else -1

/-- Path loss on `G_{K, 2(m+1)}` given global bit `y`: each stage incurs `0` if bit matches `y`, else `1`. -/
def pathLoss {K m : ℕ} (y : Bool) (P : PathG K m) : ℝ :=
  ∑ j : Fin K, if (P j).2 = y then 0 else 1

/-- Fraction of stages where path `P` traverses a `true`-labeled edge. -/
noncomputable def fracOne {K m : ℕ} (P : PathG K m) : ℝ :=
  (∑ j : Fin K, if (P j).2 = true then (1 : ℝ) else 0) / (K : ℝ)

lemma fracOne_bounds {K m : ℕ} (hK : 0 < K) (P : PathG K m) :
    0 ≤ fracOne P ∧ fracOne P ≤ 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num) hK_pos.le
  · dsimp [fracOne]
    rw [div_le_one hK_pos]
    calc ∑ j : Fin K, (if (P j).2 = true then (1 : ℝ) else 0)
        ≤ ∑ _j : Fin K, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
      _ = (K : ℝ) := by simp

lemma abs_two_fracOne_sub_one_le {K m : ℕ} (hK : 0 < K) (P : PathG K m) :
    |2 * fracOne P - 1| ≤ 1 := by
  have ⟨h0, h1⟩ := fracOne_bounds hK P
  rw [abs_le]
  constructor <;> linarith

lemma pathLoss_targetPath {K m : ℕ} (y : Bool) (i : TargetIdx K m) (b : Bool) :
    pathLoss y (targetPath i b) = if b = y then 0 else (K : ℝ) := by
  dsimp [pathLoss, targetPath]
  by_cases h : b = y <;> simp [h]

lemma pathLoss_eq_fracOne {K m : ℕ} (hK : 0 < K) (P : PathG K m) :
    pathLoss true P = (K : ℝ) * (1 - fracOne P) ∧ pathLoss false P = (K : ℝ) * fracOne P := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_true : (K : ℝ) * fracOne P = ∑ j : Fin K, if (P j).2 = true then (1 : ℝ) else 0 := by
    dsimp [fracOne]
    field_simp [hK_pos.ne']
  constructor
  · have h1 : ∑ j : Fin K, (if (P j).2 = true then (0 : ℝ) else 1) +
        ∑ j : Fin K, (if (P j).2 = true then (1 : ℝ) else 0) = (K : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ j : Fin K, (if (P j).2 = true then (0 : ℝ) else 1) +
          (if (P j).2 = true then (1 : ℝ) else 0) = 1 := fun j => by split_ifs <;> ring
      simp [this]
    dsimp [pathLoss]
    linarith
  · rw [hsum_true]
    dsimp [pathLoss]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases (P j).2 <;> simp

/-- Exact per-round regret identity (Eq. 5 of `proof.md`). -/
lemma partB_per_round_regret_identity {K m : ℕ} (hK : 0 < K)
    (ε' : ℝ) (i : TargetIdx K m) (b : Bool) (P : PathG K m) :
    (1 / 2 + ε' * bSign b) * (pathLoss true P - pathLoss true (targetPath i b)) +
    (1 / 2 - ε' * bSign b) * (pathLoss false P - pathLoss false (targetPath i b)) =
      ε' * (K : ℝ) * (1 - bSign b * (2 * fracOne P - 1)) := by
  obtain ⟨hT, hF⟩ := pathLoss_eq_fracOne hK P
  rw [hT, hF, pathLoss_targetPath, pathLoss_targetPath]
  cases b <;> simp [bSign] <;> ring

/-- Single-stage sabotage probability on `v : Fin m → Bool`. -/
noncomputable def stageMaskProb (K m : ℕ) (v : Fin m → Bool) : ℝ :=
  ∏ a : Fin m, if v a then edgeProb K else 1 - edgeProb K

/-- Product sabotage probability over all `K` stages. -/
noncomputable def maskProb (K m : ℕ) (A : Mask K m) : ℝ :=
  ∏ j : Fin K, stageMaskProb K m (A j)

lemma stageMaskProb_nonneg {K m : ℕ} (hK : 1 ≤ K) (v : Fin m → Bool) :
    0 ≤ stageMaskProb K m v := by
  refine Finset.prod_nonneg fun a _ => ?_
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  split_ifs
  · dsimp [edgeProb]
    have : 1 / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hK_ge1
    linarith
  · dsimp [edgeProb]
    have : 0 ≤ 1 / (K : ℝ) := by positivity
    linarith

lemma maskProb_nonneg {K m : ℕ} (hK : 1 ≤ K) (A : Mask K m) : 0 ≤ maskProb K m A :=
  Finset.prod_nonneg fun j _ => stageMaskProb_nonneg hK (A j)

lemma sum_stageMaskProb (K m : ℕ) : ∑ v : Fin m → Bool, stageMaskProb K m v = 1 := by
  unfold stageMaskProb
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then edgeProb K else 1 - edgeProb K)]
  simp

lemma sum_maskProb (K m : ℕ) : ∑ A : Mask K m, maskProb K m A = 1 := by
  unfold maskProb
  rw [← Fintype.prod_sum (fun (_ : Fin K) (v : Fin m → Bool) => stageMaskProb K m v)]
  simp [sum_stageMaskProb]

lemma sum_stageMaskProb_single (K m : ℕ) (a₀ : Fin m) :
    ∑ v : Fin m → Bool, (if v a₀ = true then stageMaskProb K m v else 0) = edgeProb K := by
  have hrew : ∀ v : Fin m → Bool,
      (if v a₀ = true then stageMaskProb K m v else 0) =
      ∏ a : Fin m, if a = a₀ then (if v a then edgeProb K else 0)
                   else (if v a then edgeProb K else 1 - edgeProb K) := by
    intro v
    by_cases hv : v a₀ = true
    · rw [if_pos hv]
      dsimp [stageMaskProb]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a = a₀
      · subst ha; simp [hv]
      · simp [ha]
    · rw [if_neg hv]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
      simp [hv]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (a : Fin m) (b : Bool) =>
    if a = a₀ then (if b then edgeProb K else 0) else (if b then edgeProb K else 1 - edgeProb K))]
  have hterm : ∀ a : Fin m,
      (∑ b : Bool, if a = a₀ then (if b then edgeProb K else 0)
                   else (if b then edgeProb K else 1 - edgeProb K)) =
      if a = a₀ then edgeProb K else 1 := by
    intro a
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun a _ => hterm a]
  simp

lemma sum_stageMaskProb_pair (K m : ℕ) {a₁ a₂ : Fin m} (hne : a₁ ≠ a₂) :
    ∑ v : Fin m → Bool, (if v a₁ = true ∧ v a₂ = true then stageMaskProb K m v else 0) =
      (edgeProb K) ^ 2 := by
  have hrew : ∀ v : Fin m → Bool,
      (if v a₁ = true ∧ v a₂ = true then stageMaskProb K m v else 0) =
      ∏ a : Fin m, if a = a₁ ∨ a = a₂ then (if v a then edgeProb K else 0)
                   else (if v a then edgeProb K else 1 - edgeProb K) := by
    intro v
    by_cases hv : v a₁ = true ∧ v a₂ = true
    · rw [if_pos hv]
      dsimp [stageMaskProb]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a = a₁ ∨ a = a₂
      · rcases ha with rfl | rfl
        · simp [hv.1]
        · simp [hv.2]
      · simp [ha]
    · rw [if_neg hv]
      symm
      rw [not_and_or] at hv
      rcases hv with h1 | h2
      · refine Finset.prod_eq_zero (Finset.mem_univ a₁) ?_
        simp [h1]
      · refine Finset.prod_eq_zero (Finset.mem_univ a₂) ?_
        simp [h2]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (a : Fin m) (b : Bool) =>
    if a = a₁ ∨ a = a₂ then (if b then edgeProb K else 0)
    else (if b then edgeProb K else 1 - edgeProb K))]
  have hterm : ∀ a : Fin m,
      (∑ b : Bool, if a = a₁ ∨ a = a₂ then (if b then edgeProb K else 0)
                   else (if b then edgeProb K else 1 - edgeProb K)) =
      if a = a₁ ∨ a = a₂ then edgeProb K else 1 := by
    intro a
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter (fun a : Fin m => a = a₁ ∨ a = a₂)).card = 2 := by
    have heq : Finset.univ.filter (fun a : Fin m => a = a₁ ∨ a = a₂) = {a₁, a₂} := by
      ext a; simp
    rw [heq, Finset.card_pair hne]
  rw [hcard]

/-- Number of shared stages `d(i, i') = |{j ∈ [K] : i_j = i'_j}|`. -/
def overlap {K m : ℕ} (i i' : TargetIdx K m) : ℕ :=
  (Finset.univ.filter (fun j : Fin K => i j = i' j)).card

lemma overlap_le {K m : ℕ} (i i' : TargetIdx K m) : overlap i i' ≤ K := by
  calc overlap i i'
      ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
    _ = K := by simp

lemma sum_maskProb_idxAwake (K m : ℕ) (i : TargetIdx K m) :
    ∑ A : Mask K m, (if idxAwake A i then maskProb K m A else 0) = alphaParam K := by
  have hrew : ∀ A : Mask K m,
      (if idxAwake A i then maskProb K m A else 0) =
      ∏ j : Fin K, if A j (i j) = true then stageMaskProb K m (A j) else 0 := by
    intro A
    by_cases h : idxAwake A i
    · rw [if_pos h]
      dsimp [maskProb]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_pos (h j)]
    · rw [if_neg h]
      simp only [idxAwake, not_forall] at h
      obtain ⟨j₀, hj₀⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [if_neg hj₀]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (j : Fin K) (v : Fin m → Bool) =>
    if v (i j) = true then stageMaskProb K m v else 0)]
  simp [sum_stageMaskProb_single, alphaParam]

lemma sum_maskProb_both_awake {K m : ℕ} (hK : 2 ≤ K) (i i' : TargetIdx K m) :
    ∑ A : Mask K m, (if idxAwake A i ∧ idxAwake A i' then maskProb K m A else 0) =
      (alphaParam K) ^ 2 * ((edgeProb K)⁻¹) ^ overlap i i' := by
  have hrew : ∀ A : Mask K m,
      (if idxAwake A i ∧ idxAwake A i' then maskProb K m A else 0) =
      ∏ j : Fin K, if A j (i j) = true ∧ A j (i' j) = true then stageMaskProb K m (A j) else 0 := by
    intro A; by_cases h : idxAwake A i ∧ idxAwake A i'
    · rw [if_pos h]; exact Finset.prod_congr rfl fun j _ => (if_pos ⟨h.1 j, h.2 j⟩).symm
    · rw [if_neg h]; symm
      have ⟨j₀, hj₀⟩ : ∃ j : Fin K, ¬(A j (i j) = true ∧ A j (i' j) = true) := by
        by_contra hall; push_neg at hall; exact h ⟨fun j => (hall j).1, fun j => (hall j).2⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (j : Fin K) (v : Fin m → Bool) =>
    if v (i j) = true ∧ v (i' j) = true then stageMaskProb K m v else 0)]
  have hstage : ∀ j : Fin K,
      (∑ v : Fin m → Bool, if v (i j) = true ∧ v (i' j) = true then stageMaskProb K m v else 0) =
      if i j = i' j then edgeProb K else (edgeProb K) ^ 2 := fun j => by
    by_cases heq : i j = i' j
    · rw [if_pos heq]; simp_rw [show ∀ v : Fin m → Bool, (if v (i j) = true ∧ v (i' j) = true then stageMaskProb K m v else 0) =
        (if v (i j) = true then stageMaskProb K m v else 0) from fun v => by rw [heq]; simp]
      exact sum_stageMaskProb_single K m (i j)
    · rw [if_neg heq]; exact sum_stageMaskProb_pair K m heq
  simp_rw [hstage]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  set d := overlap i i'
  have hd_le : d ≤ K := overlap_le i i'
  have hcomp_card : (Finset.univ.filter (fun j : Fin K => ¬i j = i' j)).card = K - d := by
    have hadd := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin K))) (p := fun j => i j = i' j)
    simp only [Finset.card_univ, Fintype.card_fin] at hadd; change d + _ = K at hadd; omega
  rw [hcomp_card]
  have hp_pos : 0 < edgeProb K := by
    dsimp [edgeProb]; have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [sub_pos, div_lt_one (by exact_mod_cast (show 0 < K by omega))]; linarith
  dsimp [alphaParam]
  rw [← pow_mul, ← pow_mul, ← pow_add, inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_pos hp_pos d).ne', ← pow_add]
  congr 1; change d + 2 * (K - d) + d = K * 2; omega

/-- Centered availability indicator `g_i(A) = 1[i ⊆ A] - α`. -/
noncomputable def gInd (K m : ℕ) (A : Mask K m) (i : TargetIdx K m) : ℝ :=
  (if idxAwake A i then 1 else 0) - alphaParam K

/-- Exact covariance identity (Eq. 7 of `proof.md`):
`E[g_i(A) g_{i'}(A)] = α^2 (p^{-d(i, i')} - 1)`. -/
lemma sum_maskProb_cov {K m : ℕ} (hK : 2 ≤ K) (i i' : TargetIdx K m) :
    ∑ A : Mask K m, maskProb K m A * gInd K m A i * gInd K m A i' =
      (alphaParam K) ^ 2 * (((edgeProb K)⁻¹) ^ overlap i i' - 1) := by
  have h1 : ∀ A : Mask K m, maskProb K m A * gInd K m A i * gInd K m A i' =
      (if idxAwake A i ∧ idxAwake A i' then maskProb K m A else 0)
      - alphaParam K * (if idxAwake A i then maskProb K m A else 0)
      - alphaParam K * (if idxAwake A i' then maskProb K m A else 0)
      + (alphaParam K) ^ 2 * maskProb K m A := by
    intro A; dsimp [gInd]; by_cases h1 : idxAwake A i <;> by_cases h2 : idxAwake A i' <;>
      simp [h1, h2] <;> ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_maskProb_both_awake hK, sum_maskProb_idxAwake, sum_maskProb_idxAwake, sum_maskProb]
  ring

/-- Conditional bit probability `P_{i, b}[y_t = y | A_t] = 1/2 + ε b̃ s g_i(A_t)`. -/
noncomputable def bitProb (K m T : ℕ) (i : TargetIdx K m) (b : Bool) (A : Mask K m) (y : Bool) : ℝ :=
  1 / 2 + epsParam K m T * bSign b * bSign y * gInd K m A i

lemma bitProb_sum (K m T : ℕ) (i : TargetIdx K m) (b : Bool) (A : Mask K m) :
    ∑ y : Bool, bitProb K m T i b A y = 1 := by
  simp [bitProb, bSign]
  ring

lemma bitProb_nonneg {K m T : ℕ} (hK : 2 ≤ K) (hm : 100 * K ^ 2 ≤ m)
    (hT : 3 * (K : ℝ) * Real.log m ≤ (T : ℝ))
    (i : TargetIdx K m) (b : Bool) (A : Mask K m) (y : Bool) :
    0 ≤ bitProb K m T i b A y := by
  obtain ⟨hα_ge, hα_lt, heps_pos, heps_lt, _⟩ := partB_parameter_bounds K m T hK hm hT
  have hα_le1 : alphaParam K ≤ 1 := by
    have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hg_abs : |gInd K m A i| ≤ 1 := by
    dsimp [gInd]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hsign : |bSign b * bSign y| = 1 := by cases b <;> cases y <;> norm_num [bSign]
  have hprod : |epsParam K m T * bSign b * bSign y * gInd K m A i| ≤ 1 / 2 := by
    calc |epsParam K m T * bSign b * bSign y * gInd K m A i|
        = |epsParam K m T| * |bSign b * bSign y| * |gInd K m A i| := by
            rw [show epsParam K m T * bSign b * bSign y * gInd K m A i =
              epsParam K m T * (bSign b * bSign y) * gInd K m A i by ring, abs_mul, abs_mul]
      _ = epsParam K m T * |gInd K m A i| := by
            rw [abs_of_pos heps_pos, hsign, mul_one]
      _ ≤ (1 / 2) * 1 := mul_le_mul heps_lt.le hg_abs (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by ring
  have hlo := (abs_le.mp hprod).1
  dsimp [bitProb]
  linarith

/-- Full sequence probability under planted `(i, b)`. -/
noncomputable def seqProb (K m T : ℕ) (i : TargetIdx K m) (b : Bool) (S : Seq K m T) : ℝ :=
  ∏ t : Fin T, maskProb K m (S t).1 * bitProb K m T i b (S t).1 (S t).2

/-- Prefix history probability under planted `(i, b)`. -/
noncomputable def histProb (K m T t : ℕ) (i : TargetIdx K m) (b : Bool) (H : Hist K m t) : ℝ :=
  ∏ τ : Fin t, maskProb K m (H τ).1 * bitProb K m T i b (H τ).1 (H τ).2

/-- Null history probability `P_0(H)`. -/
noncomputable def nullHistProb (K m t : ℕ) (H : Hist K m t) : ℝ :=
  ∏ τ : Fin t, maskProb K m (H τ).1 * (1 / 2)

/-- Radon–Nikodym likelihood ratio `L_{i, b}(H) = dP_{i, b} / dP_0(H)`. -/
noncomputable def likRatio (K m T t : ℕ) (i : TargetIdx K m) (b : Bool) (H : Hist K m t) : ℝ :=
  ∏ τ : Fin t, (1 + 2 * epsParam K m T * bSign b * bSign (H τ).2 * gInd K m (H τ).1 i)

lemma histProb_eq_null_mul_likRatio (K m T t : ℕ) (i : TargetIdx K m) (b : Bool)
    (H : Hist K m t) :
    histProb K m T t i b H = nullHistProb K m t H * likRatio K m T t i b H := by
  dsimp [histProb, nullHistProb, likRatio, bitProb]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => by ring

lemma nullHistProb_nonneg {K m t : ℕ} (hK : 1 ≤ K) (H : Hist K m t) :
    0 ≤ nullHistProb K m t H :=
  Finset.prod_nonneg fun τ _ => mul_nonneg (maskProb_nonneg hK _) (by norm_num)

lemma sum_nullHistProb (K m t : ℕ) : ∑ H : Hist K m t, nullHistProb K m t H = 1 := by
  unfold nullHistProb
  rw [← Fintype.prod_sum (fun (_ : Fin t) (p : Mask K m × Bool) => maskProb K m p.1 * (1 / 2))]
  have h1 : ∑ p : Mask K m × Bool, maskProb K m p.1 * (1 / 2) = 1 := by
    rw [Fintype.sum_prod_type]
    have hbool : ∀ A : Mask K m, (∑ _y : Bool, maskProb K m A * (1 / 2)) = maskProb K m A := fun A => by
      simp; ring
    simp_rw [hbool]
    exact sum_maskProb K m
  rw [Finset.prod_const, h1, one_pow]

lemma sum_histProb (K m T t : ℕ) (i : TargetIdx K m) (b : Bool) :
    ∑ H : Hist K m t, histProb K m T t i b H = 1 := by
  unfold histProb
  rw [← Fintype.prod_sum
    (fun (_ : Fin t) (p : Mask K m × Bool) => maskProb K m p.1 * bitProb K m T i b p.1 p.2)]
  have h1 : ∑ p : Mask K m × Bool, maskProb K m p.1 * bitProb K m T i b p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, bitProb_sum, mul_one]
    exact sum_maskProb K m
  rw [Finset.prod_const, h1, one_pow]

lemma sum_seqProb (K m T : ℕ) (i : TargetIdx K m) (b : Bool) :
    ∑ S : Seq K m T, seqProb K m T i b S = 1 :=
  sum_histProb K m T T i b

lemma seqProb_nonneg {K m T : ℕ} (hK : 2 ≤ K) (hm : 100 * K ^ 2 ≤ m)
    (hT : 3 * (K : ℝ) * Real.log m ≤ (T : ℝ))
    (i : TargetIdx K m) (b : Bool) (S : Seq K m T) :
    0 ≤ seqProb K m T i b S :=
  Finset.prod_nonneg fun t _ =>
    mul_nonneg (maskProb_nonneg (by omega) _) (bitProb_nonneg hK hm hT i b _ _)

/-- Per-round cross-correlation coefficient `c_r = 4 ε^2 α^2 (p^{-r} - 1)`. -/
noncomputable def corrCoeff (K m T r : ℕ) : ℝ :=
  4 * (epsParam K m T) ^ 2 * (alphaParam K) ^ 2 * (((edgeProb K)⁻¹) ^ r - 1)

/-- Exact likelihood-ratio inner product under `P_0`:
`E_{P_0}[L_{i, b}(H) L_{i', b'}(H)] = (1 + b̃ b̃' c_{d(i, i')})^t`. -/
lemma sum_nullHistProb_likRatio_mul {K m T t : ℕ} (hK : 2 ≤ K)
    (i i' : TargetIdx K m) (b b' : Bool) :
    ∑ H : Hist K m t, nullHistProb K m t H * likRatio K m T t i b H * likRatio K m T t i' b' H =
      (1 + bSign b * bSign b' * corrCoeff K m T (overlap i i')) ^ t := by
  have hprod : ∀ H : Hist K m t,
      nullHistProb K m t H * likRatio K m T t i b H * likRatio K m T t i' b' H =
      ∏ τ : Fin t, maskProb K m (H τ).1 * (1 / 2) *
        (1 + 2 * epsParam K m T * bSign b * bSign (H τ).2 * gInd K m (H τ).1 i) *
        (1 + 2 * epsParam K m T * bSign b' * bSign (H τ).2 * gInd K m (H τ).1 i') := by
    intro H
    dsimp [nullHistProb, likRatio]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (p : Mask K m × Bool) =>
    maskProb K m p.1 * (1 / 2) *
      (1 + 2 * epsParam K m T * bSign b * bSign p.2 * gInd K m p.1 i) *
      (1 + 2 * epsParam K m T * bSign b' * bSign p.2 * gInd K m p.1 i'))]
  have hround :
      ∑ p : Mask K m × Bool, maskProb K m p.1 * (1 / 2) *
        (1 + 2 * epsParam K m T * bSign b * bSign p.2 * gInd K m p.1 i) *
        (1 + 2 * epsParam K m T * bSign b' * bSign p.2 * gInd K m p.1 i') =
      1 + bSign b * bSign b' * corrCoeff K m T (overlap i i') := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ A : Mask K m,
        (∑ y : Bool, maskProb K m A * (1 / 2) *
          (1 + 2 * epsParam K m T * bSign b * bSign y * gInd K m A i) *
          (1 + 2 * epsParam K m T * bSign b' * bSign y * gInd K m A i')) =
        maskProb K m A +
        4 * (epsParam K m T) ^ 2 * bSign b * bSign b' * (maskProb K m A * gInd K m A i * gInd K m A i') := by
      intro A
      cases b <;> cases b' <;> simp [bSign] <;> ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_maskProb, sum_maskProb_cov hK]
    dsimp [corrCoeff]
    ring
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hround]

/-- Exact likelihood-ratio difference second moment (Eq. 8 of `proof.md`). -/
lemma sum_nullHistProb_likRatio_diff {K m T t : ℕ} (hK : 2 ≤ K) (i i' : TargetIdx K m) :
    (1 / 4 : ℝ) * ∑ H : Hist K m t, nullHistProb K m t H *
        (likRatio K m T t i true H - likRatio K m T t i false H) *
        (likRatio K m T t i' true H - likRatio K m T t i' false H) =
      (1 / 2 : ℝ) *
        ((1 + corrCoeff K m T (overlap i i')) ^ t - (1 - corrCoeff K m T (overlap i i')) ^ t) := by
  have hexp : ∀ H : Hist K m t,
      nullHistProb K m t H *
        (likRatio K m T t i true H - likRatio K m T t i false H) *
        (likRatio K m T t i' true H - likRatio K m T t i' false H) =
      nullHistProb K m t H * likRatio K m T t i true H * likRatio K m T t i' true H -
      nullHistProb K m t H * likRatio K m T t i true H * likRatio K m T t i' false H -
      nullHistProb K m t H * likRatio K m T t i false H * likRatio K m T t i' true H +
      nullHistProb K m t H * likRatio K m T t i false H * likRatio K m T t i' false H := by
    intro H; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_nullHistProb_likRatio_mul hK, sum_nullHistProb_likRatio_mul hK,
    sum_nullHistProb_likRatio_mul hK, sum_nullHistProb_likRatio_mul hK]
  simp only [bSign, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Prefix extraction from a full sequence `S : Seq K m T` before round `t : Fin T`. -/
def prefixHist {K m T : ℕ} (S : Seq K m T) (t : Fin T) : Hist K m t.val :=
  fun τ => S ⟨τ.val, lt_trans τ.isLt t.isLt⟩

/-- Splitting equivalence `Seq K m T ≃ Hist K m t.val × (Mask K m × Bool) × Hist K m (T - 1 - t.val)`. -/
def seqSplitEquiv {K m T : ℕ} (t : Fin T) :
    Seq K m T ≃ Hist K m t.val × (Mask K m × Bool) × Hist K m (T - 1 - t.val) where
  toFun S := (prefixHist S t, S t, fun τ => S ⟨t.val + 1 + τ.val, by omega⟩)
  invFun x τ :=
    if h1 : τ.val < t.val then x.1 ⟨τ.val, h1⟩
    else if h2 : τ.val = t.val then x.2.1
    else x.2.2 ⟨τ.val - (t.val + 1), by omega⟩
  left_inv S := by
    funext τ
    dsimp [prefixHist]
    split_ifs with h1 h2
    · rfl
    · congr 1; exact Fin.ext h2.symm
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv := by
    rintro ⟨H, cur, R⟩
    ext1
    · funext τ
      dsimp [prefixHist]
      rw [dif_pos τ.isLt]
    · ext1
      · dsimp
        rw [dif_neg (lt_irrefl _), dif_pos rfl]
      · funext τ
        dsimp
        have h1 : ¬(t.val + 1 + τ.val < t.val) := by omega
        have h2 : ¬(t.val + 1 + τ.val = t.val) := by omega
        rw [dif_neg h1, dif_neg h2]
        congr 1; apply Fin.ext; dsimp; omega

lemma prod_seqSplit {K m T : ℕ} (t : Fin T) (f : Mask K m × Bool → ℝ) (S : Seq K m T) :
    (∏ τ : Fin T, f (S τ)) =
      (∏ τ : Fin t.val, f ((seqSplitEquiv t S).1 τ)) *
      f (seqSplitEquiv t S).2.1 *
      (∏ τ : Fin (T - 1 - t.val), f ((seqSplitEquiv t S).2.2 τ)) := by
  let g : ℕ → ℝ := fun k => if hk : k < T then f (S ⟨k, hk⟩) else 1
  have hl : (∏ τ : Fin T, f (S τ)) = ∏ k ∈ Finset.range T, g k := by
    have h1 : ∀ τ : Fin T, f (S τ) = g τ.val := fun τ => by simp [g, τ.isLt]
    simp_rw [h1]
    exact Fin.prod_univ_eq_prod_range g T
  have hT_eq : T = (t.val + 1) + (T - 1 - t.val) := by omega
  have hsplit_range :
      ∏ k ∈ Finset.range T, g k =
        (∏ k ∈ Finset.range t.val, g k) * g t.val *
        (∏ k ∈ Finset.range (T - 1 - t.val), g (t.val + 1 + k)) := by
    conv_lhs => rw [hT_eq]
    rw [Finset.prod_range_add, Finset.prod_range_succ]
  rw [hl, hsplit_range]
  congr 1
  · congr 1
    · have hleft : (∏ τ : Fin t.val, f ((seqSplitEquiv t S).1 τ)) =
          ∏ k ∈ Finset.range t.val, g k := by
        have h1 : ∀ τ : Fin t.val, f ((seqSplitEquiv t S).1 τ) = g τ.val := fun τ => by
          have hlt : τ.val < T := lt_trans τ.isLt t.isLt
          simp [seqSplitEquiv, prefixHist, g, hlt]
        simp_rw [h1]
        exact Fin.prod_univ_eq_prod_range g t.val
      exact hleft.symm
    · simp [g, t.isLt, seqSplitEquiv]
  · have hr : (∏ τ : Fin (T - 1 - t.val), f ((seqSplitEquiv t S).2.2 τ)) =
        ∏ k ∈ Finset.range (T - 1 - t.val), g (t.val + 1 + k) := by
      have h1 : ∀ τ : Fin (T - 1 - t.val),
          f ((seqSplitEquiv t S).2.2 τ) = g (t.val + 1 + τ.val) := fun τ => by
        have hlt : t.val + 1 + τ.val < T := by omega
        simp [seqSplitEquiv, g, hlt]
      simp_rw [h1]
      exact Fin.prod_univ_eq_prod_range (fun k => g (t.val + 1 + k)) (T - 1 - t.val)
    exact hr.symm

/-- Exact round marginalization over future rounds `t+1, ..., T-1`. -/
lemma sum_seqProb_round_marginal {K m T : ℕ} (t : Fin T) (i : TargetIdx K m) (b : Bool)
    (F : Hist K m t.val → Mask K m → Bool → ℝ) :
    ∑ S : Seq K m T, seqProb K m T i b S * F (prefixHist S t) (S t).1 (S t).2 =
      ∑ H : Hist K m t.val, ∑ A : Mask K m, ∑ y : Bool,
        histProb K m T t.val i b H * maskProb K m A * bitProb K m T i b A y * F H A y := by
  let f : Mask K m × Bool → ℝ := fun p => maskProb K m p.1 * bitProb K m T i b p.1 p.2
  have h1 :
      ∑ S : Seq K m T, seqProb K m T i b S * F (prefixHist S t) (S t).1 (S t).2 =
      ∑ x : Hist K m t.val × (Mask K m × Bool) × Hist K m (T - 1 - t.val),
        (histProb K m T t.val i b x.1 * f x.2.1 * histProb K m T (T - 1 - t.val) i b x.2.2) *
          F x.1 x.2.1.1 x.2.1.2 := by
    refine Fintype.sum_equiv (seqSplitEquiv t) _ _ fun S => ?_
    have hp := prod_seqSplit t f S
    change (∏ τ : Fin T, f (S τ)) * F (prefixHist S t) (S t).1 (S t).2 = _
    rw [hp]
    rfl
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  have hfactor :
      ∑ R : Hist K m (T - 1 - t.val),
        (histProb K m T t.val i b H * f (A, y) * histProb K m T (T - 1 - t.val) i b R) * F H A y =
      (histProb K m T t.val i b H * f (A, y) * F H A y) *
        ∑ R : Hist K m (T - 1 - t.val), histProb K m T (T - 1 - t.val) i b R := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => by ring
  rw [hfactor, sum_histProb, mul_one]
  dsimp [f]
  ring

/-- Elementary power-difference monotonicity: for `0 ≤ a ≤ 1` and `0 ≤ b`,
`(a + b)^K - a^K ≤ (1 + b)^K - 1`. -/
lemma pow_add_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) :
    ∀ K : ℕ, (a + b) ^ K - a ^ K ≤ (1 + b) ^ K - 1
  | 0 => by norm_num
  | K + 1 => by
      have ih := pow_add_sub_pow_le ha0 ha1 hb K
      have haK_le : a ^ K ≤ 1 := pow_le_one₀ ha0 ha1
      have hdiff_nonneg : 0 ≤ (a + b) ^ K - a ^ K := by
        have : a ^ K ≤ (a + b) ^ K := pow_le_pow_left₀ ha0 (by linarith) K
        linarith
      have hstep1 : (a + b) * ((a + b) ^ K - a ^ K) ≤ (1 + b) * ((1 + b) ^ K - 1) := by
        calc (a + b) * ((a + b) ^ K - a ^ K)
            ≤ (1 + b) * ((a + b) ^ K - a ^ K) :=
              mul_le_mul_of_nonneg_right (by linarith) hdiff_nonneg
          _ ≤ (1 + b) * ((1 + b) ^ K - 1) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
      have hstep2 : b * a ^ K ≤ b * 1 := mul_le_mul_of_nonneg_left haK_le hb
      rw [pow_succ', pow_succ', pow_succ']
      nlinarith

/-- Exact collision-moment identity across `i' ∈ [m]^K` via `Fintype.prod_sum`:
`∑ i' : [m]^K, x ^ overlap i i' = ((m - 1) + x) ^ K`. -/
lemma sum_pow_overlap {K m : ℕ} (hm : 1 ≤ m) (x : ℝ) (i : TargetIdx K m) :
    ∑ i' : TargetIdx K m, x ^ overlap i i' = (((m : ℝ) - 1) + x) ^ K := by
  have hprod : ∀ i' : TargetIdx K m,
      x ^ overlap i i' = ∏ j : Fin K, if i j = i' j then x else 1 := by
    intro i'
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin K) (a : Fin m) => if i j = a then x else 1)]
  have hstage : ∀ j : Fin K, ∑ a : Fin m, (if i j = a then x else 1) = ((m : ℝ) - 1) + x := by
    intro j
    rw [Finset.sum_ite]
    have h1 : (Finset.univ.filter (fun a : Fin m => i j = a)).card = 1 := by
      have : Finset.univ.filter (fun a : Fin m => i j = a) = {i j} := by ext a; simp [eq_comm]
      rw [this, Finset.card_singleton]
    have h2 : (Finset.univ.filter (fun a : Fin m => ¬i j = a)).card = m - 1 := by
      have hadd := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin m)))
        (p := fun a => i j = a)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    simp only [Finset.sum_const, nsmul_eq_mul, h1, h2, Nat.cast_one, one_mul, mul_one]
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  simp [hstage]

/-- Exact zero-overlap count across `i' ∈ [m]^K`. -/
lemma sum_zero_overlap {K m : ℕ} (hm : 1 ≤ m) (i : TargetIdx K m) :
    ∑ i' : TargetIdx K m, (if overlap i i' = 0 then (1 : ℝ) else 0) = ((m : ℝ) - 1) ^ K := by
  have hprod : ∀ i' : TargetIdx K m,
      (if overlap i i' = 0 then (1 : ℝ) else 0) = ∏ j : Fin K, if i j = i' j then (0 : ℝ) else 1 := by
    intro i'
    by_cases h0 : overlap i i' = 0
    · rw [if_pos h0]
      have hne : ∀ j : Fin K, i j ≠ i' j := by
        intro j hj
        have hmem : j ∈ Finset.univ.filter (fun j : Fin K => i j = i' j) := by simp [hj]
        have hpos : 0 < overlap i i' := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      symm
      exact Finset.prod_eq_one fun j _ => if_neg (hne j)
    · rw [if_neg h0]
      have hpos : 0 < overlap i i' := Nat.pos_of_ne_zero h0
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
      have heq : i j₀ = i' j₀ := (Finset.mem_filter.mp hj₀).2
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [if_pos heq]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin K) (a : Fin m) => if i j = a then (0 : ℝ) else 1)]
  have hstage : ∀ j : Fin K, ∑ a : Fin m, (if i j = a then (0 : ℝ) else 1) = (m : ℝ) - 1 := by
    intro j
    rw [Finset.sum_ite]
    have h2 : (Finset.univ.filter (fun a : Fin m => ¬i j = a)).card = m - 1 := by
      have h1 : (Finset.univ.filter (fun a : Fin m => i j = a)).card = 1 := by
        have : Finset.univ.filter (fun a : Fin m => i j = a) = {i j} := by ext a; simp [eq_comm]
        rw [this, Finset.card_singleton]
      have hadd := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin m)))
        (p := fun a => i j = a)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, zero_add, mul_one, h2]
    rw [Nat.cast_sub hm, Nat.cast_one]
  simp [hstage]

/-- Signed posterior discrepancy `Δ_t(H, A)` from Eq. (6) of `proof.md`. -/
noncomputable def deltaDisc (K m T t : ℕ) (H : Hist K m t) (A : Mask K m) : ℝ :=
  (1 / (2 * (m : ℝ) ^ K)) *
    ∑ i : TargetIdx K m,
      (if idxAwake A i then (1 : ℝ) else 0) *
        (likRatio K m T t i true H - likRatio K m T t i false H)

/-- Exact χ² / likelihood-ratio second-moment bound (Eqs. 9–11 of `proof.md`):
`E_{P_0, A_t}[Δ_t^2] ≤ 2 α^2 (e^{0.1} - 1)`. -/
def partB_second_moment_bound_stmt : Prop :=
  ∀ (K m T : ℕ) (t : Fin T),
    2 ≤ K → 100 * K ^ 2 ≤ m → 3 * (K : ℝ) * Real.log m ≤ (T : ℝ) →
    ∑ H : Hist K m t.val, ∑ A : Mask K m,
        nullHistProb K m t.val H * maskProb K m A * (deltaDisc K m T t.val H A) ^ 2 ≤
      2 * (alphaParam K) ^ 2 * (Real.exp (1 / 10) - 1)

/-- Per-pair second-moment bound for `partB_second_moment_bound`. -/
lemma partB_second_moment_term_le {K m T : ℕ} (t : Fin T)
    (hK : 2 ≤ K) (hm : 100 * K ^ 2 ≤ m) (hT : 3 * (K : ℝ) * Real.log m ≤ (T : ℝ))
    (i i' : TargetIdx K m) :
    ((alphaParam K) ^ 2 * ((edgeProb K)⁻¹) ^ overlap i i') *
    ((1 / 2 : ℝ) *
      ((1 + corrCoeff K m T (overlap i i')) ^ t.val -
       (1 - corrCoeff K m T (overlap i i')) ^ t.val)) ≤
    2 * (alphaParam K) ^ 2 * (if overlap i i' = 0 then 0 else (Real.sqrt (m : ℝ)) ^ overlap i i') := by
  obtain ⟨hα_ge, hα_lt, heps_pos, heps_lt, _⟩ := partB_parameter_bounds K m T hK hm hT
  have hm_gt1_nat : 1 < m := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt1_nat
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  set α := alphaParam K; set q := (edgeProb K)⁻¹; set r := overlap i i'; set c := corrCoeff K m T r
  have hα_pos : 0 < α := by linarith
  have hp_pos : 0 < edgeProb K := by
    dsimp [edgeProb]; have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [sub_pos, div_lt_one hK_pos]; linarith
  have hp_le1 : edgeProb K ≤ 1 := by
    dsimp [edgeProb]
    have h1 : 0 ≤ 1 / (K : ℝ) := by positivity
    linarith
  have hq_ge1 : 1 ≤ q := (one_le_inv₀ hp_pos).mpr hp_le1
  by_cases hr0 : r = 0
  · rw [if_pos hr0]; simp [c, corrCoeff, hr0]
  · rw [if_neg hr0]
    have hrK : r ≤ K := overlap_le i i'
    have hqK_le4 : q ^ K ≤ 4 := by
      dsimp [q]; rw [inv_pow, inv_le_comm₀ (pow_pos hp_pos K) (by norm_num)]
      change (1 / 4 : ℝ) ≤ α at hα_ge; dsimp [α, alphaParam] at hα_ge; linarith
    have hqr_le4 : q ^ r ≤ 4 := le_trans (pow_le_pow_right₀ hq_ge1 hrK) hqK_le4
    have hcr_nn : 0 ≤ c := by
      have : 0 ≤ q ^ r - 1 := by linarith [one_le_pow₀ hq_ge1 (n := r)]
      dsimp [c, corrCoeff, q, α]; positivity
    have hcr_le1 : c ≤ 1 := by
      have hqr_sub : q ^ r - 1 ≤ α⁻¹ - 1 := by
        have : α⁻¹ = q ^ K := by dsimp [α, alphaParam, q]; rw [inv_pow]
        rw [this]; linarith [pow_le_pow_right₀ hq_ge1 hrK]
      have h2 : α ^ 2 * (q ^ r - 1) ≤ α * (1 - α) := by
        calc α ^ 2 * (q ^ r - 1) ≤ α ^ 2 * (α⁻¹ - 1) := mul_le_mul_of_nonneg_left hqr_sub (sq_nonneg _)
          _ = α * (1 - α) := by field_simp [hα_pos.ne']
      have hα_le1 : α ≤ 1 := by linarith [Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num)]
      have : 4 * (epsParam K m T) ^ 2 ≤ 1 := by nlinarith
      dsimp [c, corrCoeff]; nlinarith [sq_nonneg α]
    have hsub_nn : 0 ≤ (1 - c) ^ t.val := pow_nonneg (by linarith) t.val
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
    have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith [show 0 < 3 * (K : ℝ) * Real.log (m : ℝ) by positivity]
    have hlam : 4 * (epsParam K m T) ^ 2 * α ^ 2 * (T : ℝ) = (1 / 6 : ℝ) * (K : ℝ) * Real.log (m : ℝ) := by
      have hα_ne : alphaParam K ≠ 0 := hα_pos.ne'
      dsimp [epsParam, α]; rw [Real.sq_sqrt (by positivity)]; field_simp [hα_ne, hT_pos.ne']; ring
    have hconv : q ^ r - 1 ≤ 3 * (r : ℝ) / (K : ℝ) := by
      have h1 := pow_sub_one_discrete_convex hq_ge1 hrK
      have h2 : (r : ℝ) * (q ^ K - 1) ≤ (r : ℝ) * 3 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
      exact (le_div_iff₀ hK_pos).mpr (by linarith)
    have hexp_arg : (t.val : ℝ) * c ≤ (r : ℝ) * Real.log (Real.sqrt (m : ℝ)) := by
      have h1 : (t.val : ℝ) * c ≤ (T : ℝ) * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt t.isLt) hcr_nn
      have h2 : (T : ℝ) * c = (1 / 6 : ℝ) * (K : ℝ) * Real.log (m : ℝ) * (q ^ r - 1) := by
        calc (T : ℝ) * c = (4 * (epsParam K m T) ^ 2 * α ^ 2 * (T : ℝ)) * (q ^ r - 1) := by dsimp [c, corrCoeff, q, α]; ring
          _ = _ := by rw [hlam]
      have h3 := mul_le_mul_of_nonneg_left hconv (show 0 ≤ (1 / 6 : ℝ) * (K : ℝ) * Real.log (m : ℝ) by positivity)
      have h4 : (1 / 6 : ℝ) * (K : ℝ) * Real.log (m : ℝ) * (3 * (r : ℝ) / (K : ℝ)) = (r : ℝ) * (Real.log (m : ℝ) / 2) := by
        field_simp [hK_pos.ne']; ring
      rw [Real.log_sqrt hm_pos.le]; linarith
    have hpow_le : (1 + c) ^ t.val ≤ (Real.sqrt (m : ℝ)) ^ r := by
      calc (1 + c) ^ t.val ≤ (Real.exp c) ^ t.val := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp c]) t.val
        _ = Real.exp ((t.val : ℝ) * c) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((r : ℝ) * Real.log (Real.sqrt (m : ℝ))) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.sqrt (m : ℝ)) ^ r := by rw [Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.mpr hm_pos)]
    have hdiff_nn : 0 ≤ (1 + c) ^ t.val - (1 - c) ^ t.val := by
      linarith [pow_le_pow_left₀ (by linarith) (show 1 - c ≤ 1 + c by linarith) t.val]
    calc (α ^ 2 * q ^ r) * ((1 / 2 : ℝ) * ((1 + c) ^ t.val - (1 - c) ^ t.val))
        ≤ (α ^ 2 * 4) * ((1 / 2 : ℝ) * (Real.sqrt (m : ℝ)) ^ r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqr_le4 (sq_nonneg _)) (by linarith) (by positivity) (by positivity)
      _ = 2 * α ^ 2 * (Real.sqrt (m : ℝ)) ^ r := by ring

theorem partB_second_moment_bound : partB_second_moment_bound_stmt := by
  intro K m T t hK hm hT
  have hm_ge1 : 1 ≤ m := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmK_pos : (0 : ℝ) < (m : ℝ) ^ K := pow_pos hm_pos K
  -- Step 1: Expand `E[Δ_t^2]` into double sum over `i, i'`
  have hexpand :
      ∑ H : Hist K m t.val, ∑ A : Mask K m,
        nullHistProb K m t.val H * maskProb K m A * (deltaDisc K m T t.val H A) ^ 2 =
      (1 / ((m : ℝ) ^ K) ^ 2) *
        ∑ i : TargetIdx K m, ∑ i' : TargetIdx K m,
          ((alphaParam K) ^ 2 * ((edgeProb K)⁻¹) ^ overlap i i') *
          ((1 / 2 : ℝ) *
            ((1 + corrCoeff K m T (overlap i i')) ^ t.val -
             (1 - corrCoeff K m T (overlap i i')) ^ t.val)) := by
    have hsq_term : ∀ H A,
        nullHistProb K m t.val H * maskProb K m A * (deltaDisc K m T t.val H A) ^ 2 =
        (1 / ((m : ℝ) ^ K) ^ 2) *
          ∑ i : TargetIdx K m, ∑ i' : TargetIdx K m,
            (if idxAwake A i ∧ idxAwake A i' then maskProb K m A else 0) *
            ((1 / 4 : ℝ) * (nullHistProb K m t.val H *
              (likRatio K m T t.val i true H - likRatio K m T t.val i false H) *
              (likRatio K m T t.val i' true H - likRatio K m T t.val i' false H))) := by
      intro H A
      dsimp [deltaDisc]
      rw [mul_pow, pow_two, pow_two, Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      by_cases h1 : idxAwake A i <;> by_cases h2 : idxAwake A i'
      · simp [h1, h2]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hsq_term, ← Finset.mul_sum]
    congr 1
    let gA : Mask K m → TargetIdx K m → TargetIdx K m → ℝ :=
      fun A i i' => if idxAwake A i ∧ idxAwake A i' then maskProb K m A else 0
    let gH : Hist K m t.val → TargetIdx K m → TargetIdx K m → ℝ := fun H i i' =>
      (1 / 4 : ℝ) * (nullHistProb K m t.val H *
        (likRatio K m T t.val i true H - likRatio K m T t.val i false H) *
        (likRatio K m T t.val i' true H - likRatio K m T t.val i' false H))
    change ∑ H, ∑ A, ∑ i, ∑ i', gA A i i' * gH H i i' = _
    rw [Finset.sum_comm]
    have h1 : ∑ A, ∑ H, ∑ i, ∑ i', gA A i i' * gH H i i' =
        ∑ i, ∑ i', ∑ A, ∑ H, gA A i i' * gH H i i' := by
      calc ∑ A, ∑ H, ∑ i, ∑ i', gA A i i' * gH H i i'
          = ∑ A, ∑ i, ∑ i', ∑ H, gA A i i' * gH H i i' :=
            Finset.sum_congr rfl fun A _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ i', ∑ A, ∑ H, gA A i i' * gH H i i' := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    dsimp [gA, gH]
    rw [sum_maskProb_both_awake hK i i', ← Finset.mul_sum, sum_nullHistProb_likRatio_diff hK i i']
  rw [hexpand]
  -- Step 2: Apply `partB_second_moment_term_le`
  have hsum_le :
      (1 / ((m : ℝ) ^ K) ^ 2) *
        ∑ i : TargetIdx K m, ∑ i' : TargetIdx K m,
          ((alphaParam K) ^ 2 * ((edgeProb K)⁻¹) ^ overlap i i') *
          ((1 / 2 : ℝ) *
            ((1 + corrCoeff K m T (overlap i i')) ^ t.val -
             (1 - corrCoeff K m T (overlap i i')) ^ t.val)) ≤
      (1 / ((m : ℝ) ^ K) ^ 2) *
        ∑ i : TargetIdx K m, ∑ i' : TargetIdx K m,
          2 * (alphaParam K) ^ 2 * (if overlap i i' = 0 then 0 else (Real.sqrt (m : ℝ)) ^ overlap i i') :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
        partB_second_moment_term_le t hK hm hT i i')
      (by positivity)
  have hinner_eval : ∀ i : TargetIdx K m,
      ∑ i' : TargetIdx K m,
        (if overlap i i' = 0 then (0 : ℝ) else (Real.sqrt (m : ℝ)) ^ overlap i i') =
      (((m : ℝ) - 1) + Real.sqrt (m : ℝ)) ^ K - ((m : ℝ) - 1) ^ K := by
    intro i
    have hsplit : ∀ i' : TargetIdx K m,
        (if overlap i i' = 0 then (0 : ℝ) else (Real.sqrt (m : ℝ)) ^ overlap i i') =
        (Real.sqrt (m : ℝ)) ^ overlap i i' - (if overlap i i' = 0 then (1 : ℝ) else 0) := by
      intro i'
      by_cases h0 : overlap i i' = 0
      · simp [h0]
      · simp [h0]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, sum_pow_overlap hm_ge1, sum_zero_overlap hm_ge1]
  have houter_eval :
      (1 / ((m : ℝ) ^ K) ^ 2) *
        ∑ i : TargetIdx K m, ∑ i' : TargetIdx K m,
          2 * (alphaParam K) ^ 2 * (if overlap i i' = 0 then 0 else (Real.sqrt (m : ℝ)) ^ overlap i i') =
      2 * (alphaParam K) ^ 2 *
        (((1 - 1 / (m : ℝ)) + 1 / Real.sqrt (m : ℝ)) ^ K - (1 - 1 / (m : ℝ)) ^ K) := by
    simp_rw [← Finset.mul_sum, hinner_eval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    have h1 : (((m : ℝ) - 1) + Real.sqrt (m : ℝ)) / (m : ℝ) = (1 - 1 / (m : ℝ)) + 1 / Real.sqrt (m : ℝ) := by
      have hsp := (Real.sqrt_pos.mpr hm_pos).ne'
      field_simp [hm_pos.ne', hsp]; nlinarith [Real.mul_self_sqrt hm_pos.le]
    have h2 : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    rw [← h1, ← h2, div_pow, div_pow]; field_simp [hmK_pos.ne']
  have hpow_bound :
      ((1 - 1 / (m : ℝ)) + 1 / Real.sqrt (m : ℝ)) ^ K - (1 - 1 / (m : ℝ)) ^ K ≤ Real.exp (1 / 10) - 1 := by
    have ha0 : 0 ≤ 1 - 1 / (m : ℝ) := by linarith [(div_le_one hm_pos).mpr (by exact_mod_cast hm_ge1 : (1 : ℝ) ≤ m)]
    have ha1 : 1 - 1 / (m : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
    have hstep1 := pow_add_sub_pow_le ha0 ha1 (show 0 ≤ 1 / Real.sqrt (m : ℝ) by positivity) K
    have hstep2 : (1 + 1 / Real.sqrt (m : ℝ)) ^ K ≤ Real.exp ((K : ℝ) / Real.sqrt (m : ℝ)) := by
      calc _ ≤ (Real.exp (1 / Real.sqrt (m : ℝ))) ^ K :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / Real.sqrt (m : ℝ))]) K
        _ = Real.exp ((K : ℝ) / Real.sqrt (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have h10K : 10 * (K : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 * (K : ℝ))]
      have hm' : (100 * K ^ 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact Real.sqrt_le_sqrt (by linarith)
    have hK_sqrtm : (K : ℝ) / Real.sqrt (m : ℝ) ≤ 1 / 10 := (div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)).mpr (by linarith)
    linarith [Real.exp_le_exp.mpr hK_sqrtm]
  have hfinal_mul := mul_le_mul_of_nonneg_left hpow_bound (show 0 ≤ 2 * (alphaParam K) ^ 2 by positivity)
  linarith

/-- Causal deterministic learner on `G_{K, 2(m+1)}`: at round `t`, observes `(H_{t-1}, A_t)`
and plays a valid awake path `P_t ⊆ A_t`. -/
structure DetLearner (K m T : ℕ) where
  play : (t : Fin T) → Hist K m t.val → Mask K m → PathG K m
  awake : ∀ (t : Fin T) (H : Hist K m t.val) (A : Mask K m), pathAwake A (play t H A)

/-- Specialist regret of a deterministic learner `alg` on sequence `S` relative to path `P`. -/
def detRegret {K m T : ℕ} (alg : DetLearner K m T) (S : Seq K m T) (P : PathG K m) : ℝ :=
  ∑ t : Fin T,
    if pathAwake (S t).1 P then
      pathLoss (S t).2 (alg.play t (prefixHist S t) (S t).1) - pathLoss (S t).2 P
    else 0

/-- Awake round count `T_P` of path `P` on sequence `S`. -/
def detAwakeCount {K m T : ℕ} (S : Seq K m T) (P : PathG K m) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => pathAwake (S t).1 P)).card

/-- Bayesian expected specialist regret under uniform planted target `(i*, b*) ~ Unif([m]^K × Bool)`. -/
noncomputable def bayesRegret {K m T : ℕ} (alg : DetLearner K m T) : ℝ :=
  (1 / (2 * (m : ℝ) ^ K)) *
    ∑ i : TargetIdx K m, ∑ b : Bool, ∑ S : Seq K m T,
      seqProb K m T i b S * detRegret alg S (targetPath i b)

/-- Weighted finite Cauchy–Schwarz: if `w ≥ 0` and `∑ w = 1`, then
`∑ x, w x * |f x| ≤ √(∑ x, w x * (f x)^2)`. -/
lemma weighted_abs_le_sqrt_sq {α : Type*} [Fintype α] (w f : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : α, w x = 1) :
    ∑ x : α, w x * |f x| ≤ Real.sqrt (∑ x : α, w x * (f x) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun x => Real.sqrt (w x)) (fun x => Real.sqrt (w x) * |f x|)
  have hlhs : ∑ x : α, Real.sqrt (w x) * (Real.sqrt (w x) * |f x|) = ∑ x : α, w x * |f x| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw x)]
  have hrhs1 : ∑ x : α, (Real.sqrt (w x)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hw _)]
    exact hsum
  have hrhs2 : ∑ x : α, (Real.sqrt (w x) * |f x|) ^ 2 = ∑ x : α, w x * (f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw x), sq_abs]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  have hnonneg : 0 ≤ ∑ x : α, w x * |f x| :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _)
  exact Real.le_sqrt_of_sq_le hcs

/-- Two-index weighted finite Cauchy–Schwarz (avoids inline `Prod` `Fintype` elaboration). -/
lemma weighted_abs_le_sqrt_sq₂ {α β : Type*} [Fintype α] [Fintype β]
    (w₁ : α → ℝ) (w₂ : β → ℝ) (f : α → β → ℝ)
    (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ b, 0 ≤ w₂ b)
    (hsum₁ : ∑ a : α, w₁ a = 1) (hsum₂ : ∑ b : β, w₂ b = 1) :
    ∑ a : α, ∑ b : β, w₁ a * w₂ b * |f a b| ≤
      Real.sqrt (∑ a : α, ∑ b : β, w₁ a * w₂ b * (f a b) ^ 2) := by
  have h := weighted_abs_le_sqrt_sq (α := α × β)
    (fun p => w₁ p.1 * w₂ p.2) (fun p => f p.1 p.2)
    (fun p => mul_nonneg (hw₁ p.1) (hw₂ p.2))
    (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hsum₂, mul_one, hsum₁])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

/-- Exact round-by-round change-of-measure decomposition of `bayesRegret alg` (Eq. 6 of `proof.md`). -/
lemma partB_bayes_regret_decomp {K m T : ℕ} (hK : 2 ≤ K) (hm : 1 ≤ m) (alg : DetLearner K m T) :
    bayesRegret alg =
    ∑ t : Fin T,
      (epsParam K m T * (1 - alphaParam K)) * (K : ℝ) *
        (alphaParam K -
          ∑ H : Hist K m t.val, ∑ A : Mask K m,
            nullHistProb K m t.val H * maskProb K m A *
              (2 * fracOne (alg.play t H A) - 1) * deltaDisc K m T t.val H A) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  set ε' := epsParam K m T * (1 - alphaParam K)
  unfold bayesRegret detRegret
  let term : TargetIdx K m → Bool → Seq K m T → Fin T → ℝ := fun i b S t =>
    if pathAwake (S t).1 (targetPath i b) then
      pathLoss (S t).2 (alg.play t (prefixHist S t) (S t).1) - pathLoss (S t).2 (targetPath i b)
    else 0
  have hmove_t :
      (1 / (2 * (m : ℝ) ^ K)) * ∑ i, ∑ b, ∑ S, seqProb K m T i b S * ∑ t, term i b S t =
      ∑ t, (1 / (2 * (m : ℝ) ^ K)) * ∑ i, ∑ b, ∑ S, seqProb K m T i b S * term i b S t := by
    simp_rw [Finset.mul_sum]
    calc ∑ i, ∑ b, ∑ S, ∑ t, (1 / (2 * (m : ℝ) ^ K)) * (seqProb K m T i b S * term i b S t)
        = ∑ i, ∑ b, ∑ t, ∑ S, (1 / (2 * (m : ℝ) ^ K)) * (seqProb K m T i b S * term i b S t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ t, ∑ b, ∑ S, (1 / (2 * (m : ℝ) ^ K)) * (seqProb K m T i b S * term i b S t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t, ∑ i, ∑ b, ∑ S, (1 / (2 * (m : ℝ) ^ K)) * (seqProb K m T i b S * term i b S t) :=
          Finset.sum_comm
  change (1 / (2 * (m : ℝ) ^ K)) * ∑ i, ∑ b, ∑ S, seqProb K m T i b S * ∑ t, term i b S t = _
  rw [hmove_t]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hround_ib : ∀ (i : TargetIdx K m) (b : Bool),
      ∑ S : Seq K m T, seqProb K m T i b S * term i b S t =
      ε' * (K : ℝ) *
        (alphaParam K -
          ∑ H : Hist K m t.val, ∑ A : Mask K m,
            histProb K m T t.val i b H * maskProb K m A *
              (if idxAwake A i then (1 : ℝ) else 0) *
              bSign b * (2 * fracOne (alg.play t H A) - 1)) := by
    intro i b
    rw [sum_seqProb_round_marginal t i b
      (fun H A y => if pathAwake A (targetPath i b) then
        pathLoss y (alg.play t H A) - pathLoss y (targetPath i b) else 0)]
    have hinner_y : ∀ H A,
        ∑ y : Bool,
          histProb K m T t.val i b H * maskProb K m A * bitProb K m T i b A y *
            (if pathAwake A (targetPath i b) then
              pathLoss y (alg.play t H A) - pathLoss y (targetPath i b) else 0) =
        ε' * (K : ℝ) *
          (histProb K m T t.val i b H * (if idxAwake A i then maskProb K m A else 0) -
           histProb K m T t.val i b H * maskProb K m A *
             (if idxAwake A i then (1 : ℝ) else 0) * bSign b * (2 * fracOne (alg.play t H A) - 1)) := by
      intro H A
      simp only [pathAwake_targetPath_iff]
      by_cases haw : idxAwake A i
      · simp only [haw, ↓reduceIte]
        have hbt : bitProb K m T i b A true = 1 / 2 + ε' * bSign b := by
          dsimp [bitProb, gInd, ε', bSign]; rw [if_pos haw]; ring
        have hbf : bitProb K m T i b A false = 1 / 2 - ε' * bSign b := by
          dsimp [bitProb, gInd, ε', bSign]; rw [if_pos haw]; ring
        have hsum_bool :
            ∑ y : Bool,
              histProb K m T t.val i b H * maskProb K m A * bitProb K m T i b A y *
                (pathLoss y (alg.play t H A) - pathLoss y (targetPath i b)) =
            histProb K m T t.val i b H * maskProb K m A *
              ((1 / 2 + ε' * bSign b) * (pathLoss true (alg.play t H A) - pathLoss true (targetPath i b)) +
               (1 / 2 - ε' * bSign b) * (pathLoss false (alg.play t H A) - pathLoss false (targetPath i b))) := by
          simp only [Fintype.sum_bool, hbt, hbf]; ring
        rw [hsum_bool, partB_per_round_regret_identity (by omega : 0 < K) ε' i b (alg.play t H A)]; ring
      · simp [haw]
    simp_rw [hinner_y, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [← Finset.mul_sum, sum_maskProb_idxAwake, ← Finset.sum_mul, sum_histProb, one_mul]
  simp_rw [hround_ib, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (1 / (2 * (m : ℝ) ^ K)) (ε' * (K : ℝ)), mul_assoc]
  congr 1
  simp_rw [Finset.sum_sub_distrib]
  rw [mul_sub]
  congr 1
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    push_cast
    field_simp [(pow_pos hm_pos K).ne']
  · let F : Hist K m t.val → Mask K m → TargetIdx K m → ℝ := fun H A i =>
      nullHistProb K m t.val H * maskProb K m A * (2 * fracOne (alg.play t H A) - 1) *
        ((if idxAwake A i then (1 : ℝ) else 0) *
          (likRatio K m T t.val i true H - likRatio K m T t.val i false H))
    have hbool : ∀ i : TargetIdx K m,
        ∑ b : Bool, ∑ H : Hist K m t.val, ∑ A : Mask K m,
          histProb K m T t.val i b H * maskProb K m A *
            (if idxAwake A i then (1 : ℝ) else 0) * bSign b * (2 * fracOne (alg.play t H A) - 1) =
        ∑ H, ∑ A, F H A i := by
      intro i
      simp only [Fintype.sum_bool, bSign, ↓reduceIte, Bool.false_eq_true]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      dsimp [F]
      rw [histProb_eq_null_mul_likRatio, histProb_eq_null_mul_likRatio]; ring
    simp_rw [hbool]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun H _ => Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp [F, deltaDisc]
    rw [← Finset.mul_sum]; ring

/-- Pure analytical assembly of `C₀` from the per-round lower bound. -/
lemma partB_constant_chain {K m T : ℕ}
    (hK : 2 ≤ K) (hm : 100 * K ^ 2 ≤ m) (hT : 3 * (K : ℝ) * Real.log m ≤ (T : ℝ)) :
    C0 * (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) ≤
      (T : ℝ) * ((epsParam K m T * (1 - alphaParam K)) * (K : ℝ) *
        (alphaParam K * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))))) := by
  obtain ⟨hα_ge, hα_lt, _, _, hlogD_stage⟩ := partB_parameter_bounds K m T hK hm hT
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by nlinarith)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < 3 * (K : ℝ) * Real.log (m : ℝ) := by positivity
    linarith
  have hα_pos : 0 < alphaParam K := by linarith
  have hαεT : (T : ℝ) * (alphaParam K * epsParam K m T) =
      Real.sqrt ((T : ℝ) * ((K : ℝ) * Real.log (m : ℝ)) / 24) := by
    dsimp [epsParam]
    have h1 : ((T : ℝ) * (alphaParam K *
        Real.sqrt ((K : ℝ) * Real.log (m : ℝ) / (24 * (alphaParam K) ^ 2 * (T : ℝ))))) ^ 2 =
        (Real.sqrt ((T : ℝ) * ((K : ℝ) * Real.log (m : ℝ)) / 24)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hα_pos.ne', hT_pos.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h1
  have hlogD_le : Real.log (Fintype.card (PathG K m)) ≤ (112 / 100 : ℝ) * ((K : ℝ) * Real.log m) := by
    rw [card_PathG]
    push_cast
    rw [Real.log_pow]
    have : 2 * ((m : ℝ) + 1) = 2 * (m : ℝ) + 2 := by ring
    rw [this]
    nlinarith [hlogD_stage]
  have hsqrt_compare :
      Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) / Real.sqrt (24 * (112 / 100)) ≤
      Real.sqrt ((T : ℝ) * ((K : ℝ) * Real.log (m : ℝ)) / 24) := by
    rw [← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [hlogD_le]
  have hfac2_pos : 0 < 1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1)) := by
    have hC : (66 / 1000 : ℝ) < C0 := partB_universal_constant_gt_0066
    dsimp [C0] at hC
    have hden_pos : 0 < Real.sqrt (24 * (112 / 100 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (0 : ℝ) < (1 - Real.exp (-1)) * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))) := by
      have := (lt_div_iff₀ hden_pos).mp hC
      linarith [mul_pos (by norm_num : (0 : ℝ) < 66 / 1000) hden_pos]
    have hf1_pos : 0 < 1 - Real.exp (-1) := by
      linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
    nlinarith
  have hrearr :
      (T : ℝ) * ((epsParam K m T * (1 - alphaParam K)) * (K : ℝ) *
        (alphaParam K * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))))) =
      (1 - alphaParam K) * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))) * (K : ℝ) *
        ((T : ℝ) * (alphaParam K * epsParam K m T)) := by ring
  rw [hrearr, hαεT]
  rw [show C0 * (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) =
      (1 - Real.exp (-1)) * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))) * (K : ℝ) *
        (Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) / Real.sqrt (24 * (112 / 100))) by dsimp [C0]; ring]
  have hf1 : 0 < 1 - Real.exp (-1) := by linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hleft_le : (1 - Real.exp (-1)) * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))) * (K : ℝ) ≤
      (1 - alphaParam K) * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))) * (K : ℝ) := by
    nlinarith [show 0 ≤ (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))) * (K : ℝ) by positivity]
  exact mul_le_mul hleft_le hsqrt_compare (by positivity) (le_trans (by positivity) hleft_le)

/-- Core Bayesian lower bound on `G_{K, 2(m+1)}`: for EVERY deterministic learner `alg`,
`bayesRegret alg ≥ C₀ * K * √(T * ln D)`. -/
lemma partB_bayes_regret_lower_bound {K m T : ℕ}
    (hK : 2 ≤ K) (hm : 100 * K ^ 2 ≤ m) (hT : 3 * (K : ℝ) * Real.log m ≤ (T : ℝ))
    (alg : DetLearner K m T) :
    C0 * (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) ≤
      bayesRegret alg := by
  obtain ⟨hα_ge, hα_lt, heps_pos, _, _⟩ := partB_parameter_bounds K m T hK hm hT
  have hm_ge1 : 1 ≤ m := by nlinarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hα_pos : 0 < alphaParam K := by linarith
  have hα_lt1 : alphaParam K < 1 := by
    linarith [Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num)]
  set ε' := epsParam K m T * (1 - alphaParam K)
  have hε'_pos : 0 < ε' := mul_pos heps_pos (by linarith)
  have hround_lb : ∀ t : Fin T,
      ε' * (K : ℝ) * (alphaParam K * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1)))) ≤
      ε' * (K : ℝ) * (alphaParam K - ∑ H, ∑ A,
        nullHistProb K m t.val H * maskProb K m A * (2 * fracOne (alg.play t H A) - 1) * deltaDisc K m T t.val H A) := by
    intro t
    have habs :
        ∑ H, ∑ A, nullHistProb K m t.val H * maskProb K m A * (2 * fracOne (alg.play t H A) - 1) * deltaDisc K m T t.val H A ≤
        ∑ H, ∑ A, nullHistProb K m t.val H * maskProb K m A * |deltaDisc K m T t.val H A| := by
      refine Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun A _ => ?_
      have hw := mul_nonneg (nullHistProb_nonneg (by omega : 1 ≤ K) H) (maskProb_nonneg (by omega) A)
      have h1 : (2 * fracOne (alg.play t H A) - 1) * deltaDisc K m T t.val H A ≤ |deltaDisc K m T t.val H A| := by
        calc _ ≤ |(2 * fracOne (alg.play t H A) - 1) * deltaDisc K m T t.val H A| := le_abs_self _
          _ = |2 * fracOne (alg.play t H A) - 1| * |deltaDisc K m T t.val H A| := abs_mul _ _
          _ ≤ 1 * |deltaDisc K m T t.val H A| := mul_le_mul_of_nonneg_right (abs_two_fracOne_sub_one_le (by omega) _) (abs_nonneg _)
          _ = |deltaDisc K m T t.val H A| := one_mul _
      rw [mul_assoc (nullHistProb K m t.val H * maskProb K m A)]
      exact mul_le_mul_of_nonneg_left h1 hw
    have hcs := weighted_abs_le_sqrt_sq₂ (nullHistProb K m t.val) (maskProb K m) (deltaDisc K m T t.val)
      (nullHistProb_nonneg (by omega)) (maskProb_nonneg (by omega)) (sum_nullHistProb K m t.val) (sum_maskProb K m)
    have hsqrt_le :
        Real.sqrt (∑ H, ∑ A, nullHistProb K m t.val H * maskProb K m A * (deltaDisc K m T t.val H A) ^ 2) ≤
        alphaParam K * Real.sqrt (2 * (Real.exp (1 / 10) - 1)) := by
      calc _ ≤ Real.sqrt (2 * (alphaParam K) ^ 2 * (Real.exp (1 / 10) - 1)) :=
            Real.sqrt_le_sqrt (partB_second_moment_bound K m T t hK hm hT)
        _ = Real.sqrt ((alphaParam K) ^ 2 * (2 * (Real.exp (1 / 10) - 1))) := by ring_nf
        _ = alphaParam K * Real.sqrt (2 * (Real.exp (1 / 10) - 1)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα_pos.le]
    have hcoef_pos : 0 < ε' * (K : ℝ) := mul_pos hε'_pos hK_pos
    nlinarith
  have hsum_lb :
      (T : ℝ) * (ε' * (K : ℝ) * (alphaParam K * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1))))) ≤ bayesRegret alg := by
    rw [partB_bayes_regret_decomp hK hm_ge1 alg]
    calc _ = ∑ _t : Fin T, ε' * (K : ℝ) * (alphaParam K * (1 - Real.sqrt (2 * (Real.exp (1 / 10) - 1)))) := by simp
      _ ≤ _ := Finset.sum_le_sum fun t _ => hround_lb t
  exact le_trans (partB_constant_chain hK hm hT) hsum_lb

/-- Probabilistic method on a finite weighted space: if `w ≥ 0`, `∑ w = 1`, and `B ≤ ∑ w f`,
then `∃ x, B ≤ f x`. -/
lemma exists_ge_of_weighted_sum_ge {α : Type*} [Fintype α] (w f : α → ℝ) (B : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : α, w x = 1) (hge : B ≤ ∑ x : α, w x * f x) :
    ∃ x : α, B ≤ f x := by
  by_contra hnone
  push_neg at hnone
  have hdiff_pos : 0 < ∑ x : α, w x * (B - f x) := by
    by_contra hle
    push_neg at hle
    have hnn : ∀ x, 0 ≤ w x * (B - f x) := fun x => mul_nonneg (hw x) (by linarith [hnone x])
    have hzero : ∑ x : α, w x * (B - f x) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun x _ => hnn x)
    have hall0 : ∀ x, w x = 0 := fun x => by
      have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn y)).mp hzero x (Finset.mem_univ x)
      exact (mul_eq_zero.mp hx).resolve_right (by linarith [hnone x])
    have hsum0 : ∑ x : α, w x = 0 := Finset.sum_eq_zero fun x _ => hall0 x
    linarith
  have hsplit : ∑ x : α, w x * (B - f x) = B - ∑ x : α, w x * f x := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  linarith

/-- Joint prior-and-sequence weight on `(i, b, S)` in `G_{K, 2(m+1)}`. -/
lemma exists_target_seq_ge {K m T : ℕ}
    (hK : 2 ≤ K) (hm : 100 * K ^ 2 ≤ m) (hT : 3 * (K : ℝ) * Real.log m ≤ (T : ℝ))
    (F : TargetIdx K m → Bool → Seq K m T → ℝ) (B : ℝ)
    (hge : B ≤ (1 / (2 * (m : ℝ) ^ K)) *
      ∑ i : TargetIdx K m, ∑ b : Bool, ∑ S : Seq K m T, seqProb K m T i b S * F i b S) :
    ∃ (i : TargetIdx K m) (b : Bool) (S : Seq K m T), B ≤ F i b S := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by nlinarith)
  have hmK_pos : (0 : ℝ) < (m : ℝ) ^ K := pow_pos hm_pos K
  let w : (TargetIdx K m × Bool) × Seq K m T → ℝ :=
    fun x => (1 / (2 * (m : ℝ) ^ K)) * seqProb K m T x.1.1 x.1.2 x.2
  have hw_nn : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg (by positivity) (seqProb_nonneg hK hm hT x.1.1 x.1.2 x.2)
  have hw_sum : ∑ x, w x = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [w, ← Finset.mul_sum, sum_seqProb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    push_cast
    field_simp [hmK_pos.ne']
  have hge' : B ≤ ∑ x, w x * F x.1.1 x.1.2 x.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have heq :
        ∑ i : TargetIdx K m, ∑ b : Bool, ∑ S : Seq K m T,
          w ((i, b), S) * F i b S =
        (1 / (2 * (m : ℝ) ^ K)) *
          ∑ i : TargetIdx K m, ∑ b : Bool, ∑ S : Seq K m T, seqProb K m T i b S * F i b S := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun S _ => by dsimp [w]; ring
    linarith
  obtain ⟨⟨⟨i, b⟩, S⟩, h⟩ := exists_ge_of_weighted_sum_ge w (fun x => F x.1.1 x.1.2 x.2) B hw_nn hw_sum hge'
  exact ⟨i, b, S, h⟩

/-- Theorem 1 (Part B — Unconditional Minimax Lower Bound for Deterministic Learners):
For every `K ≥ 2`, `m ≥ 100 K^2`, `T ≥ 3 K ln m`, and every deterministic learner `alg` on
`G_{K, 2(m+1)}`, there exist an oblivious sequence `S` and comparator path `P*` such that
`detRegret alg S P* ≥ C₀ * K * √(T * ln D) ≥ C₀ * K * √(T_{P*} * ln D)` with `C₀ > 0.0660`. -/
def theorem1_partB_deterministic_stmt : Prop :=
  ∀ (K m T : ℕ), 2 ≤ K → 100 * K ^ 2 ≤ m → 3 * (K : ℝ) * Real.log m ≤ (T : ℝ) →
    ∀ (alg : DetLearner K m T),
      ∃ (S : Seq K m T) (P : PathG K m),
        C0 * (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) ≤
          detRegret alg S P ∧
        C0 * (K : ℝ) * Real.sqrt ((detAwakeCount S P : ℝ) * Real.log (Fintype.card (PathG K m))) ≤
          detRegret alg S P

theorem theorem1_partB_deterministic : theorem1_partB_deterministic_stmt := by
  intro K m T hK hm hT alg
  have hbayes := partB_bayes_regret_lower_bound hK hm hT alg
  set B := C0 * (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m)))
  obtain ⟨i, b, S, hreg⟩ :=
    exists_target_seq_ge hK hm hT (fun i b S => detRegret alg S (targetPath i b)) B hbayes
  refine ⟨S, targetPath i b, hreg, ?_⟩
  have haw_le : (detAwakeCount S (targetPath i b) : ℝ) ≤ (T : ℝ) := by
    have : detAwakeCount S (targetPath i b) ≤ T := by
      calc detAwakeCount S (targetPath i b)
          ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
        _ = T := by simp
    exact_mod_cast this
  have hlogD_nn : 0 ≤ Real.log (Fintype.card (PathG K m)) := by
    rw [card_PathG]
    apply Real.log_nonneg
    have h1 : 1 ≤ (2 * (m + 1)) ^ K := Nat.one_le_pow K _ (by omega)
    exact_mod_cast h1
  have hC0_pos : 0 < C0 := lt_trans (by norm_num) partB_universal_constant_gt_0066
  have hsq : Real.sqrt ((detAwakeCount S (targetPath i b) : ℝ) * Real.log (Fintype.card (PathG K m))) ≤
      Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right haw_le hlogD_nn)
  have hle : C0 * (K : ℝ) * Real.sqrt ((detAwakeCount S (targetPath i b) : ℝ) * Real.log (Fintype.card (PathG K m))) ≤ B :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- Theorem 1 (Part B — Randomized Learners via Fubini / Yao's Minimax Principle):
For any finite random tape `Ω` with probability distribution `μ` and any randomized learner
`ralg : Ω → DetLearner K m T`, there exist an oblivious sequence `S` and path `P*` forcing
expected regret `≥ C₀ * K * √(T * ln D)`. -/
def theorem1_partB_randomized_stmt : Prop :=
  ∀ {Ω : Type*} [Fintype Ω] (K m T : ℕ),
    2 ≤ K → 100 * K ^ 2 ≤ m → 3 * (K : ℝ) * Real.log m ≤ (T : ℝ) →
    ∀ (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → (∑ ω : Ω, μ ω = 1) →
    ∀ (ralg : Ω → DetLearner K m T),
      ∃ (S : Seq K m T) (P : PathG K m),
        C0 * (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) ≤
          ∑ ω : Ω, μ ω * detRegret (ralg ω) S P

theorem theorem1_partB_randomized : theorem1_partB_randomized_stmt := by
  intro Ω _ K m T hK hm hT μ hμ_nn hμ_sum ralg
  set B := C0 * (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m)))
  have havg_ge : B ≤ ∑ ω : Ω, μ ω * bayesRegret (ralg ω) := by
    calc B = (∑ ω : Ω, μ ω) * B := by rw [hμ_sum, one_mul]
      _ = ∑ ω : Ω, μ ω * B := Finset.sum_mul _ _ _
      _ ≤ ∑ ω : Ω, μ ω * bayesRegret (ralg ω) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (partB_bayes_regret_lower_bound hK hm hT (ralg ω)) (hμ_nn ω)
  have hfubini :
      ∑ ω : Ω, μ ω * bayesRegret (ralg ω) =
      (1 / (2 * (m : ℝ) ^ K)) *
        ∑ i : TargetIdx K m, ∑ b : Bool, ∑ S : Seq K m T,
          seqProb K m T i b S * (∑ ω : Ω, μ ω * detRegret (ralg ω) S (targetPath i b)) := by
    dsimp [bayesRegret]
    simp_rw [← mul_assoc (μ _), mul_comm (μ _) (1 / (2 * (m : ℝ) ^ K)), mul_assoc (1 / (2 * (m : ℝ) ^ K))]
    rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.mul_sum]
    let g : Ω → TargetIdx K m → Bool → Seq K m T → ℝ :=
      fun ω i b S => μ ω * (seqProb K m T i b S * detRegret (ralg ω) S (targetPath i b))
    calc ∑ ω, ∑ i, ∑ b, ∑ S, g ω i b S
        = ∑ i, ∑ ω, ∑ b, ∑ S, g ω i b S := Finset.sum_comm
      _ = ∑ i, ∑ b, ∑ ω, ∑ S, g ω i b S := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ b, ∑ S, ∑ ω, g ω i b S := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by dsimp [g]; ring
  rw [hfubini] at havg_ge
  obtain ⟨i, b, S, hreg⟩ := exists_target_seq_ge hK hm hT
    (fun i b S => ∑ ω : Ω, μ ω * detRegret (ralg ω) S (targetPath i b)) B havg_ge
  exact ⟨S, targetPath i b, hreg⟩

/-- Subdivided simple planar series-parallel DAG `G̃_{K, 2(m+1)}` path loss:
subdividing each edge into two halves with identical loss doubles path loss (`K_simple = 2K`),
preserving `C₀ > 0.0660` exactly; appending one always-awake 0-loss edge for odd `K_simple = 2K + 1`
gives constant `(4 / 5) * C₀ > 0.0528`. -/
def subdividedPathLoss {K m : ℕ} (y : Bool) (P : PathG K m) : ℝ :=
  2 * pathLoss y P

def subdividedDetRegret {K m T : ℕ} (alg : DetLearner K m T) (S : Seq K m T) (P : PathG K m) : ℝ :=
  ∑ t : Fin T,
    if pathAwake (S t).1 P then
      subdividedPathLoss (S t).2 (alg.play t (prefixHist S t) (S t).1) - subdividedPathLoss (S t).2 P
    else 0

def theorem1_partB_simple_subdivision_stmt : Prop :=
  ∀ (K m T : ℕ), 2 ≤ K → 100 * K ^ 2 ≤ m → 3 * (K : ℝ) * Real.log m ≤ (T : ℝ) →
    ∀ (alg : DetLearner K m T),
      ∃ (S : Seq K m T) (P : PathG K m),
        C0 * ((2 * K : ℕ) : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) ≤
          subdividedDetRegret alg S P ∧
        ((4 / 5 : ℝ) * C0) * ((2 * K + 1 : ℕ) : ℝ) *
            Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) ≤
          subdividedDetRegret alg S P ∧
        (528 / 10000 : ℝ) < (4 / 5 : ℝ) * C0

theorem theorem1_partB_simple_subdivision : theorem1_partB_simple_subdivision_stmt := by
  intro K m T hK hm hT alg
  obtain ⟨S, P, hreg, _⟩ := theorem1_partB_deterministic K m T hK hm hT alg
  have hdouble : subdividedDetRegret alg S P = 2 * detRegret alg S P := by
    dsimp [subdividedDetRegret, detRegret, subdividedPathLoss]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  refine ⟨S, P, ?_, ?_, ?_⟩
  · rw [hdouble]
    push_cast
    linarith
  · rw [hdouble]
    push_cast
    have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hratio : (4 / 5 : ℝ) * (2 * (K : ℝ) + 1) ≤ 2 * (K : ℝ) := by linarith
    have hC0_nn : 0 ≤ C0 := (lt_trans (by norm_num) partB_universal_constant_gt_0066).le
    have hfac_nn : 0 ≤ C0 * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m))) := by positivity
    calc ((4 / 5 : ℝ) * C0) * (2 * (K : ℝ) + 1) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m)))
        = ((4 / 5 : ℝ) * (2 * (K : ℝ) + 1)) * (C0 * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m)))) := by ring
      _ ≤ (2 * (K : ℝ)) * (C0 * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m)))) :=
          mul_le_mul_of_nonneg_right hratio hfac_nn
      _ = 2 * (C0 * (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (PathG K m)))) := by ring
      _ ≤ 2 * detRegret alg S P := by linarith
  · have hC0 : (66 / 1000 : ℝ) < C0 := partB_universal_constant_gt_0066
    linarith

end PartBMinimax

/-! ## Section 3: Part A Reduction Core — Exact Gadget Encoding on `G̃_n` -/

section PartAGadget

/-- Literal choice at each variable stage of the treewidth-2 series-parallel DAG `G̃_n`:
`neg` (`¬x_j`), `pos` (`x_j`), or `star` (don't care). -/
inductive Lit where
  | neg
  | pos
  | star
  deriving DecidableEq, Repr

instance : Fintype Lit where
  elems := {.neg, .pos, .star}
  complete x := by cases x <;> simp

lemma card_Lit : Fintype.card Lit = 3 := rfl

/-- A conjunction over `n` Boolean variables (`3^n` choices). -/
abbrev Conj (n : ℕ) := Fin n → Lit

/-- A `v_src`–`v_snk` path in `G̃_n` corresponds bijectively to `(C, b)` (`2 · 3^n` paths). -/
abbrev GadgetPath (n : ℕ) := Conj n × Bool

/-- Empty conjunction `⊤` (selects the don't-care edge `e_{j,*}` at every stage). -/
def topConj (n : ℕ) : Conj n := fun _ => .star

/-- Literal evaluation on a Boolean bit. -/
def evalLit (l : Lit) (b : Bool) : Bool :=
  match l with
  | .neg => !b
  | .pos => b
  | .star => true

/-- Conjunction evaluation `C(x) ∈ {false, true}`. -/
def evalConj {n : ℕ} (C : Conj n) (x : Fin n → Bool) : Bool :=
  decide (∀ j : Fin n, evalLit (C j) (x j) = true)

/-- Awake predicate on `G̃_n` for input `x`: stage `j` keeps `e_{j, x_j}` and `e_{j, *}` awake
and sabotages `e_{j, ¬x_j}`; both output edges `e_{out, 0}, e_{out, 1}` stay awake. -/
def gadgetAwake {n : ℕ} (x : Fin n → Bool) (P : GadgetPath n) : Prop :=
  ∀ j : Fin n, P.1 j = .star ∨ (if x j then P.1 j = .pos else P.1 j = .neg)

instance {n : ℕ} (x : Fin n → Bool) (P : GadgetPath n) : Decidable (gadgetAwake x P) := by
  unfold gadgetAwake; infer_instance

/-- Output-stage loss encoding (Eq. 12 of `proof.md`) with asymmetry parameter `β ∈ (0, 1]`. -/
def gadgetLoss {n : ℕ} (y : Bool) (β : ℝ) (P : GadgetPath n) : ℝ :=
  if y then (if P.2 then 0 else β) else (if P.2 then 1 else 0)

lemma gadgetLoss_bounds {n : ℕ} (y : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (P : GadgetPath n) :
    0 ≤ gadgetLoss y β P ∧ gadgetLoss y β P ≤ 1 := by
  dsimp [gadgetLoss]
  cases y <;> cases P.2
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨hβ0, hβ1⟩
  · exact ⟨by norm_num, by norm_num⟩

/-- Part A Gadget Bijection & Connectivity Theorem on `G̃_n`:
- Exact path count `D = 2 · 3^n`,
- Exact bijection `P_{C, b} ⊆ A(x) ↔ C(x) = 1`,
- Connectivity via `P_{⊤, b}` on every input `x`,
- Exact awake path count `2^{n+1}` on every input `x`. -/
def partA_gadget_bijection_stmt : Prop :=
  ∀ (n : ℕ),
    Fintype.card (GadgetPath n) = 2 * 3 ^ n ∧
    (∀ (x : Fin n → Bool) (C : Conj n) (b : Bool),
      gadgetAwake x (C, b) ↔ evalConj C x = true) ∧
    (∀ (x : Fin n → Bool) (b : Bool), gadgetAwake x (topConj n, b)) ∧
    (∀ (x : Fin n → Bool),
      (Finset.univ.filter (fun P : GadgetPath n => gadgetAwake x P)).card = 2 ^ (n + 1))

theorem partA_gadget_bijection : partA_gadget_bijection_stmt := by
  intro n
  have hcard : Fintype.card (GadgetPath n) = 2 * 3 ^ n := by
    simp [GadgetPath, Conj, Fintype.card_prod, Fintype.card_pi, card_Lit, mul_comm]
  have hbij : ∀ (x : Fin n → Bool) (C : Conj n) (b : Bool),
      gadgetAwake x (C, b) ↔ evalConj C x = true := by
    intro x C b
    simp only [gadgetAwake, evalConj, decide_eq_true_eq]
    refine forall_congr' fun j => ?_
    cases hCj : C j <;> cases hxj : x j <;> simp [evalLit]
  have hconn : ∀ (x : Fin n → Bool) (b : Bool), gadgetAwake x (topConj n, b) :=
    fun _ _ _ => Or.inl rfl
  have haw_card : ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun P : GadgetPath n => gadgetAwake x P)).card = 2 ^ (n + 1) := by
    intro x
    let e : {P : GadgetPath n // gadgetAwake x P} ≃ (Fin n → Bool) × Bool :=
      { toFun := fun ⟨⟨C, b⟩, _⟩ => (fun j => decide (C j = .star), b)
        invFun := fun ⟨u, b⟩ =>
          ⟨(fun j => if u j then .star else if x j then .pos else .neg, b),
           fun j => by by_cases huj : u j <;> simp [huj]⟩
        left_inv := fun ⟨⟨C, b⟩, hP⟩ => by
          ext1; ext1
          · funext j
            have hj := hP j
            cases hCj : C j <;> cases hxj : x j <;> simp [hCj, hxj] at hj ⊢
          · rfl
        right_inv := fun ⟨u, b⟩ => by
          ext1
          · funext j
            by_cases huj : u j <;> cases hxj : x j <;> simp [huj, hxj]
          · rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e]
    simp [Fintype.card_prod, Fintype.card_pi, pow_succ]
  exact ⟨hcard, hbij, hconn, haw_card⟩

/-- Expected noisy loss difference on `G̃_n` (symmetric loss `β = 1`, noise rate `η`)
when the learner predicts `true` with probability `q` and comparator path is `(C, b)`. -/
def noisyStepDiff (η : ℝ) (y_true : Bool) (q : ℝ) (b_ref : Bool) : ℝ :=
  (1 - η) *
    (((1 - q) * gadgetLoss y_true 1 (topConj 0, false) +
      q * gadgetLoss y_true 1 (topConj 0, true)) - gadgetLoss y_true 1 (topConj 0, b_ref)) +
  η *
    (((1 - q) * gadgetLoss (!y_true) 1 (topConj 0, false) +
      q * gadgetLoss (!y_true) 1 (topConj 0, true)) - gadgetLoss (!y_true) 1 (topConj 0, b_ref))

/-- Exact conditional noise identity (Eq. 14 of `proof.md`):
when comparator bit matches `y_true`, expected noisy loss difference equals `(1 - 2η) P[ŷ ≠ y_true]`. -/
lemma partA_noisy_step_identity (η : ℝ) (y_true : Bool) (q : ℝ) :
    noisyStepDiff η y_true q y_true = (1 - 2 * η) * (if y_true then 1 - q else q) := by
  cases y_true <;> simp [noisyStepDiff, gadgetLoss] <;> ring

/-- Expected noisy specialist regret against path `(C, b)` on `G̃_n` over `T` rounds. -/
def noisySpecRegret {n T : ℕ} (μ : Fin T → (Fin n → Bool) → ℝ)
    (q : Fin T → (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → Bool) (η : ℝ)
    (P : GadgetPath n) : ℝ :=
  ∑ t : Fin T, ∑ x : Fin n → Bool,
    μ t x * (if gadgetAwake x P then noisyStepDiff η (f x) (q t x) P.2 else 0)

/-- Online-to-batch average noiseless 0-1 error across `T` rounds. -/
noncomputable def avgZeroOneErr {n T : ℕ} (μ : Fin T → (Fin n → Bool) → ℝ)
    (q : Fin T → (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin n → Bool,
    μ t x * (if f x then 1 - q t x else q t x)

/-- Part A Core Partitioned-Conjunction Reduction (Eq. 15 of `proof.md`):
if `M` disjoint conjunctions `(C_i, b_i)` partition `{0, 1}^n` with `f(x) = b_i` on `C_i(x) = 1`,
and specialist regret against each `P_{C_i, b_i}` under RCN rate `η < 1/2` is at most `R`, then
`avgZeroOneErr ≤ M * R / ((1 - 2η) * T)`. -/
def partA_noisy_partition_reduction_stmt : Prop :=
  ∀ {n M T : ℕ} (μ : Fin T → (Fin n → Bool) → ℝ) (q : Fin T → (Fin n → Bool) → ℝ)
    (f : (Fin n → Bool) → Bool) (C : Fin M → Conj n) (b : Fin M → Bool) (η R : ℝ),
    0 < T → η < 1 / 2 →
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i : Fin M => evalConj (C i) x = true)).card = 1) →
    (∀ (i : Fin M) (x : Fin n → Bool), evalConj (C i) x = true → f x = b i) →
    (∀ i : Fin M, noisySpecRegret μ q f η (C i, b i) ≤ R) →
    avgZeroOneErr μ q f ≤ (M : ℝ) * R / ((1 - 2 * η) * (T : ℝ))

theorem partA_noisy_partition_reduction : partA_noisy_partition_reduction_stmt := by
  intro n M T μ q f C b η R hT hη hpart hval hreg
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hgap_pos : 0 < 1 - 2 * η := by linarith
  have hbij := (partA_gadget_bijection n).2.1
  have hsum_reg :
      ∑ i : Fin M, noisySpecRegret μ q f η (C i, b i) ≤ (M : ℝ) * R := by
    calc ∑ i : Fin M, noisySpecRegret μ q f η (C i, b i)
        ≤ ∑ _i : Fin M, R := Finset.sum_le_sum fun i _ => hreg i
      _ = (M : ℝ) * R := by simp
  have hident :
      ∑ i : Fin M, noisySpecRegret μ q f η (C i, b i) =
      (1 - 2 * η) * ∑ t : Fin T, ∑ x : Fin n → Bool,
        μ t x * (if f x then 1 - q t x else q t x) := by
    unfold noisySpecRegret
    rw [Finset.sum_comm]
    have hswap :
        ∑ t : Fin T, ∑ i : Fin M, ∑ x : Fin n → Bool,
          μ t x * (if gadgetAwake x (C i, b i) then noisyStepDiff η (f x) (q t x) (b i) else 0) =
        ∑ t : Fin T, ∑ x : Fin n → Bool, ∑ i : Fin M,
          μ t x * (if gadgetAwake x (C i, b i) then noisyStepDiff η (f x) (q t x) (b i) else 0) :=
      Finset.sum_congr rfl fun t _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hpart x)
    have hmem : ∀ i : Fin M, evalConj (C i) x = true ↔ i = i₀ := by
      intro i
      have : i ∈ Finset.univ.filter (fun j : Fin M => evalConj (C j) x = true) ↔ i ∈ ({i₀} : Finset (Fin M)) := by
        rw [hi₀]
      simpa using this
    have hi₀_true : evalConj (C i₀) x = true := (hmem i₀).mpr rfl
    have hfx : f x = b i₀ := hval i₀ x hi₀_true
    have hsingle :
        ∑ i : Fin M, μ t x *
          (if gadgetAwake x (C i, b i) then noisyStepDiff η (f x) (q t x) (b i) else 0) =
        μ t x * noisyStepDiff η (f x) (q t x) (b i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp [(hbij x (C i₀) (b i₀)).mpr hi₀_true]
      · intro i _ hne
        have hnot : ¬gadgetAwake x (C i, b i) := by
          rw [hbij]; exact fun ht => hne ((hmem i).mp ht)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsingle, ← hfx, partA_noisy_step_identity]
    ring
  rw [hident] at hsum_reg
  dsimp [avgZeroOneErr]
  have hden_pos : 0 < (1 - 2 * η) * (T : ℝ) := mul_pos hgap_pos hT_pos
  rw [le_div_iff₀ hden_pos]
  calc (1 / (T : ℝ)) * (∑ t : Fin T, ∑ x : Fin n → Bool, μ t x * (if f x then 1 - q t x else q t x)) *
        ((1 - 2 * η) * (T : ℝ))
      = (1 - 2 * η) * ∑ t : Fin T, ∑ x : Fin n → Bool, μ t x * (if f x then 1 - q t x else q t x) := by
        field_simp [hT_pos.ne']
    _ ≤ (M : ℝ) * R := hsum_reg

/-- Parity function `χ_S(x) = ⨁_{j ∈ S} x_j`. -/
def parity {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide ((S.filter (fun j => x j = true)).card % 2 = 1)

/-- Uniform Fourier correlation `E_{x ~ Unif}[(1 - 2q(x)) (-1)^{χ_S(x)}]`. -/
noncomputable def fourierCorr {n : ℕ} (S : Finset (Fin n)) (q : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (1 - 2 * q x) * (if parity S x then -1 else 1)

/-- Exact Fourier correlation identity: `fourierCorr S q = 1 - 2 · err_{Unif}(q, χ_S)`. -/
lemma fourierCorr_eq_one_sub_two_err {n : ℕ} (S : Finset (Fin n)) (q : (Fin n → Bool) → ℝ) :
    fourierCorr S q =
      1 - 2 * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, if parity S x then 1 - q x else q x) := by
  dsimp [fourierCorr]
  have hterm : ∀ x : Fin n → Bool,
      (1 - 2 * q x) * (if parity S x then (-1 : ℝ) else 1) =
      1 - 2 * (if parity S x then 1 - q x else q x) := by
    intro x
    cases parity S x
    · simp
    · simp; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

/-- Part A (A1) — Noisy `k`-Parity Reduction on `G̃_n`:
For any subset `S ⊆ [n]` (`|S| = k`), if a learner on `G̃_n` achieves noisy specialist regret `≤ R`
under uniform `x ~ Unif({0,1}^n)` and noise rate `η < 1/2`, then the online-to-batch average
Fourier correlation with `χ_S` is at least `1 - 2 · 2^|S| · R / ((1 - 2η) T)`. -/
def partA_noisy_parity_reduction_stmt : Prop :=
  ∀ {n T : ℕ} (S : Finset (Fin n)) (q : Fin T → (Fin n → Bool) → ℝ) (η R : ℝ),
    0 < T → η < 1 / 2 →
    (∀ P : GadgetPath n,
      noisySpecRegret (fun _ _ => 1 / (2 : ℝ) ^ n) q (parity S) η P ≤ R) →
    1 - 2 * ((2 : ℝ) ^ S.card * R / ((1 - 2 * η) * (T : ℝ))) ≤
      (1 / (T : ℝ)) * ∑ t : Fin T, fourierCorr S (q t)

theorem partA_noisy_parity_reduction : partA_noisy_parity_reduction_stmt := by
  intro n T S q η R hT hη hreg
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hcard : Fintype.card ({j : Fin n // j ∈ S} → Bool) = 2 ^ S.card := by
    simp [Fintype.card_pi]
  let eIdx : Fin (2 ^ S.card) ≃ ({j : Fin n // j ∈ S} → Bool) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let C : Fin (2 ^ S.card) → Conj n := fun i j =>
    if hj : j ∈ S then (if eIdx i ⟨j, hj⟩ then .pos else .neg) else .star
  let b : Fin (2 ^ S.card) → Bool := fun i =>
    decide ((Finset.univ.filter (fun j : {j : Fin n // j ∈ S} => eIdx i j = true)).card % 2 = 1)
  have hmatch : ∀ (i : Fin (2 ^ S.card)) (x : Fin n → Bool),
      evalConj (C i) x = true ↔ eIdx i = fun j => x j.1 := by
    intro i x
    simp only [evalConj, decide_eq_true_eq]
    constructor
    · intro h
      funext ⟨j, hj⟩
      have h1 := h j
      dsimp [C] at h1
      rw [dif_pos hj] at h1
      cases he : eIdx i ⟨j, hj⟩ <;> cases hx : x j <;> simp [he, hx, evalLit] at h1 ⊢
    · intro h j
      dsimp [C]
      by_cases hj : j ∈ S
      · rw [dif_pos hj]
        have heq : eIdx i ⟨j, hj⟩ = x j := congrFun h ⟨j, hj⟩
        rw [heq]
        cases x j <;> simp [evalLit]
      · rw [dif_neg hj]; rfl
  have hpart : ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun i : Fin (2 ^ S.card) => evalConj (C i) x = true)).card = 1 := by
    intro x
    let i₀ := eIdx.symm (fun j => x j.1)
    have hfilt : Finset.univ.filter (fun i : Fin (2 ^ S.card) => evalConj (C i) x = true) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmatch]
      exact ⟨fun h => by rw [← eIdx.symm_apply_apply i, h], fun h => by rw [h, eIdx.apply_symm_apply]⟩
    rw [hfilt, Finset.card_singleton]
  have hval : ∀ (i : Fin (2 ^ S.card)) (x : Fin n → Bool),
      evalConj (C i) x = true → parity S x = b i := by
    intro i x hx
    have heq := (hmatch i x).mp hx
    dsimp [parity, b]
    congr 1; congr 1; congr 1
    rw [heq]
    refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj; simp [(Finset.mem_filter.mp hj).2]
    · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
    · intro ⟨j, hj⟩ hmem
      refine ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, rfl⟩
      simpa using hmem
  have herr := partA_noisy_partition_reduction
    (fun _ _ => 1 / (2 : ℝ) ^ n) q (parity S) C b η R hT hη hpart hval (fun i => hreg (C i, b i))
  have hcorr_eq :
      (1 / (T : ℝ)) * ∑ t : Fin T, fourierCorr S (q t) =
      1 - 2 * avgZeroOneErr (fun _ _ => 1 / (2 : ℝ) ^ n) q (parity S) := by
    simp_rw [fourierCorr_eq_one_sub_two_err, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [avgZeroOneErr]
    simp_rw [← Finset.mul_sum]
    field_simp [hT_pos.ne']
  rw [hcorr_eq]
  push_cast at herr
  linarith

/-- Binary decision tree over `n` Boolean variables. -/
inductive DTree (n : ℕ) where
  | leaf (b : Bool)
  | branch (j : Fin n) (lo hi : DTree n)

/-- Evaluate decision tree on `x : Fin n → Bool`. -/
def DTree.eval {n : ℕ} : DTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch j lo hi, x => if x j then hi.eval x else lo.eval x

/-- Number of leaves of a decision tree. -/
def DTree.leafCount {n : ℕ} : DTree n → ℕ
  | .leaf _ => 1
  | .branch _ lo hi => lo.leafCount + hi.leafCount

/-- A decision tree is read-once (reduced) if no variable is queried twice on any root-to-leaf path. -/
def DTree.NoRepeat {n : ℕ} (used : Finset (Fin n)) : DTree n → Prop
  | .leaf _ => True
  | .branch j lo hi => j ∉ used ∧ lo.NoRepeat (insert j used) ∧ hi.NoRepeat (insert j used)

/-- Constrain a conjunction `C` at coordinate `j` to literal `l`. -/
def setConj {n : ℕ} (C : Conj n) (j : Fin n) (l : Lit) : Conj n :=
  fun k => if k = j then l else C k

/-- Collect all `(conjunction, label)` pairs corresponding to leaves of a decision tree. -/
def DTree.leavesAcc {n : ℕ} (prefixC : Conj n) : DTree n → List (Conj n × Bool)
  | .leaf b => [(prefixC, b)]
  | .branch j lo hi =>
      lo.leavesAcc (setConj prefixC j .neg) ++ hi.leavesAcc (setConj prefixC j .pos)

lemma DTree.leavesAcc_length {n : ℕ} (prefixC : Conj n) (t : DTree n) :
    (t.leavesAcc prefixC).length = t.leafCount := by
  induction t generalizing prefixC with
  | leaf b => rfl
  | branch j lo hi ihlo ihhi =>
      simp [DTree.leavesAcc, DTree.leafCount, ihlo, ihhi]

lemma DTree.leavesAcc_partition {n : ℕ} (used : Finset (Fin n)) (prefixC : Conj n) (t : DTree n)
    (hpref : ∀ j ∉ used, prefixC j = .star) (hnr : t.NoRepeat used) (x : Fin n → Bool) :
    ((t.leavesAcc prefixC).countP (fun p => evalConj p.1 x) =
      if evalConj prefixC x = true then 1 else 0) ∧
    (∀ p ∈ t.leavesAcc prefixC, evalConj p.1 x = true → t.eval x = p.2) := by
  induction t generalizing used prefixC with
  | leaf b =>
      simp only [DTree.leavesAcc, DTree.eval, List.countP_cons, List.countP_nil, zero_add,
        List.mem_singleton]
      constructor
      · cases evalConj prefixC x <;> simp
      · rintro p rfl _; rfl
  | branch j lo hi ihlo ihhi =>
      obtain ⟨hj_not, hnr_lo, hnr_hi⟩ := hnr
      have hpref_lo : ∀ k ∉ insert j used, setConj prefixC j .neg k = .star := by
        intro k hk
        have hne : k ≠ j := fun h => hk (by rw [h]; exact Finset.mem_insert_self j used)
        have hnot : k ∉ used := fun h => hk (Finset.mem_insert_of_mem h)
        simp [setConj, hne, hpref k hnot]
      have hpref_hi : ∀ k ∉ insert j used, setConj prefixC j .pos k = .star := by
        intro k hk
        have hne : k ≠ j := fun h => hk (by rw [h]; exact Finset.mem_insert_self j used)
        have hnot : k ∉ used := fun h => hk (Finset.mem_insert_of_mem h)
        simp [setConj, hne, hpref k hnot]
      obtain ⟨hcnt_lo, hval_lo⟩ := ihlo (insert j used) (setConj prefixC j .neg) hpref_lo hnr_lo
      obtain ⟨hcnt_hi, hval_hi⟩ := ihhi (insert j used) (setConj prefixC j .pos) hpref_hi hnr_hi
      have hev : ∀ (l : Lit) (b : Bool), (evalLit l (x j) = true ↔ x j = b) →
          (evalConj (setConj prefixC j l) x = true ↔ evalConj prefixC x = true ∧ x j = b) := by
        intro l b hlb
        simp only [evalConj, decide_eq_true_eq]
        refine ⟨fun h => ⟨fun k => ?_, hlb.mp (by simpa [setConj] using h j)⟩, fun ⟨h1, h2⟩ k => ?_⟩
        · by_cases hk : k = j
          · subst hk; rw [hpref k hj_not]; rfl
          · simpa [setConj, hk] using h k
        · by_cases hk : k = j
          · subst hk; simpa [setConj] using hlb.mpr h2
          · simp [setConj, hk, h1 k]
      have hev_lo := hev .neg false (by cases x j <;> simp [evalLit])
      have hev_hi := hev .pos true (by cases x j <;> simp [evalLit])
      have hlo_sub : ∀ p ∈ lo.leavesAcc (setConj prefixC j .neg), evalConj p.1 x = true → x j = false := by
        intro p hp hevp; by_contra hxj
        have hnot : ¬(evalConj (setConj prefixC j .neg) x = true) := fun h => hxj (hev_lo.mp h).2
        rw [if_neg hnot] at hcnt_lo
        have hpos : 0 < (lo.leavesAcc (setConj prefixC j .neg)).countP (fun q => evalConj q.1 x) :=
          List.countP_pos_iff.mpr ⟨p, hp, hevp⟩
        omega
      have hhi_sub : ∀ p ∈ hi.leavesAcc (setConj prefixC j .pos), evalConj p.1 x = true → x j = true := by
        intro p hp hevp; by_contra hxj
        have hnot : ¬(evalConj (setConj prefixC j .pos) x = true) := fun h => hxj (hev_hi.mp h).2
        rw [if_neg hnot] at hcnt_hi
        have hpos : 0 < (hi.leavesAcc (setConj prefixC j .pos)).countP (fun q => evalConj q.1 x) :=
          List.countP_pos_iff.mpr ⟨p, hp, hevp⟩
        omega
      constructor
      · simp only [DTree.leavesAcc, List.countP_append, hcnt_lo, hcnt_hi]
        by_cases hpx : evalConj prefixC x = true <;> cases hxj : x j
        · rw [if_pos hpx, if_pos (hev_lo.mpr ⟨hpx, hxj⟩), if_neg (fun h => by have := (hev_hi.mp h).2; simp [hxj] at this)]
        · rw [if_pos hpx, if_neg (fun h => by have := (hev_lo.mp h).2; simp [hxj] at this), if_pos (hev_hi.mpr ⟨hpx, hxj⟩)]
        · rw [if_neg hpx, if_neg (fun h => hpx (hev_lo.mp h).1), if_neg (fun h => hpx (hev_hi.mp h).1)]
        · rw [if_neg hpx, if_neg (fun h => hpx (hev_lo.mp h).1), if_neg (fun h => hpx (hev_hi.mp h).1)]
      · intro p hp hevp
        simp only [DTree.leavesAcc, List.mem_append] at hp
        rcases hp with hlo | hhi
        · simp [DTree.eval, hlo_sub p hlo hevp, hval_lo p hlo hevp]
        · simp [DTree.eval, hhi_sub p hhi hevp, hval_hi p hhi hevp]

/-- Part A (A3) — Distribution-Free Noisy `s`-Leaf Decision Tree Reduction on `G̃_n`:
For any read-once decision tree `tree` with `s = tree.leafCount` leaves, any sequence of input
distributions `μ`, and RCN rate `η < 1/2`, specialist regret `≤ R` on `G̃_n` implies
`avgZeroOneErr ≤ s * R / ((1 - 2η) * T)`. -/
def partA_noisy_decision_tree_reduction_stmt : Prop :=
  ∀ {n T : ℕ} (tree : DTree n) (μ : Fin T → (Fin n → Bool) → ℝ)
    (q : Fin T → (Fin n → Bool) → ℝ) (η R : ℝ),
    0 < T → η < 1 / 2 → tree.NoRepeat ∅ →
    (∀ P : GadgetPath n, noisySpecRegret μ q tree.eval η P ≤ R) →
    avgZeroOneErr μ q tree.eval ≤ (tree.leafCount : ℝ) * R / ((1 - 2 * η) * (T : ℝ))

lemma card_filter_fin_getElem {α : Type*} (L : List α) (p : α → Bool) :
    (Finset.univ.filter (fun i : Fin L.length => p L[i] = true)).card = L.countP p := by
  induction L with
  | nil => simp
  | cons a tl ih =>
      rw [List.countP_cons, ← ih]
      have hcard :
          (Finset.univ.filter (fun i : Fin (a :: tl).length => p (a :: tl)[i] = true)).card =
          (if p a = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin tl.length => p tl[i] = true)).card := by
        rw [Finset.card_filter, Finset.card_filter]
        change ∑ i : Fin (tl.length + 1), (if p (a :: tl)[i] = true then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        rfl
      rw [hcard]
      cases p a <;> simp [add_comm]

theorem partA_noisy_decision_tree_reduction : partA_noisy_decision_tree_reduction_stmt := by
  intro n T tree μ q η R hT hη hnr hreg
  set L := tree.leavesAcc (topConj n)
  have hlen : L.length = tree.leafCount := tree.leavesAcc_length (topConj n)
  let C : Fin L.length → Conj n := fun i => (L[i]).1
  let b : Fin L.length → Bool := fun i => (L[i]).2
  have hpart : ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun i : Fin L.length => evalConj (C i) x = true)).card = 1 := by
    intro x
    have h1 := (tree.leavesAcc_partition ∅ (topConj n) (fun _ _ => rfl) hnr x).1
    have htop : evalConj (topConj n) x = true := by
      simp [evalConj, topConj, evalLit]
    rw [if_pos htop] at h1
    rw [card_filter_fin_getElem L (fun p => evalConj p.1 x), h1]
  have hval : ∀ (i : Fin L.length) (x : Fin n → Bool),
      evalConj (C i) x = true → tree.eval x = b i := by
    intro i x hx
    exact (tree.leavesAcc_partition ∅ (topConj n) (fun _ _ => rfl) hnr x).2
      (L[i]) (List.getElem_mem i.isLt) hx
  have herr := partA_noisy_partition_reduction μ q tree.eval C b η R hT hη hpart hval
    (fun i => hreg (C i, b i))
  rwa [hlen] at herr

/-- `s`-term DNF evaluation `f(x) = ⋁_{i=1}^s C_i(x)`. -/
def evalDNF {n s : ℕ} (terms : Fin s → Conj n) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin s, evalConj (terms i) x = true)

/-- Expected asymmetric-loss specialist regret on `G̃_n` for `s`-term DNF (Eq. 12 of `proof.md`). -/
def dnfSpecRegret {n s T : ℕ} (μ : Fin T → (Fin n → Bool) → ℝ)
    (q : Fin T → (Fin n → Bool) → ℝ) (terms : Fin s → Conj n) (β : ℝ)
    (P : GadgetPath n) : ℝ :=
  ∑ t : Fin T, ∑ x : Fin n → Bool,
    μ t x * (if gadgetAwake x P then
      ((1 - q t x) * gadgetLoss (evalDNF terms x) β (topConj n, false) +
       q t x * gadgetLoss (evalDNF terms x) β (topConj n, true)) -
        gadgetLoss (evalDNF terms x) β P
    else 0)

/-- Part A (A2) — Distribution-Free Asymmetric-Loss DNF Reduction on `G̃_n` (Eqs. 16–18 of `proof.md`):
for any `s`-term DNF `terms`, any distributions `μ t`, any predictions `q t x ∈ [0, 1]`, and
asymmetry `β ∈ (0, 1]`, specialist regret `≤ R` against the `s` term paths `P_{C_i, 1}` and the
always-awake baseline path `P_{⊤, 0}` implies `avgZeroOneErr ≤ β + (1 + s / β) * (R / T)`. -/
def partA_dnf_reduction_stmt : Prop :=
  ∀ {n s T : ℕ} (terms : Fin s → Conj n) (μ : Fin T → (Fin n → Bool) → ℝ)
    (q : Fin T → (Fin n → Bool) → ℝ) (β R : ℝ),
    0 < T → 0 < β →
    (∀ t x, 0 ≤ μ t x) → (∀ t, ∑ x : Fin n → Bool, μ t x = 1) →
    (∀ t x, 0 ≤ q t x ∧ q t x ≤ 1) →
    (∀ i : Fin s, dnfSpecRegret μ q terms β (terms i, true) ≤ R) →
    dnfSpecRegret μ q terms β (topConj n, false) ≤ R →
    avgZeroOneErr μ q (evalDNF terms) ≤ β + (1 + (s : ℝ) / β) * (R / (T : ℝ))

theorem partA_dnf_reduction : partA_dnf_reduction_stmt := by
  intro n s T terms μ q β R hT hβ hμ_nn hμ_sum hq hreg_term hreg_top
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hbij := (partA_gadget_bijection n).2.1
  have hconn := (partA_gadget_bijection n).2.2.1
  let dTerm : Fin s → Fin T → (Fin n → Bool) → ℝ := fun i t x =>
    μ t x * (if gadgetAwake x (terms i, true) then
      ((1 - q t x) * gadgetLoss (evalDNF terms x) β (topConj n, false) +
       q t x * gadgetLoss (evalDNF terms x) β (topConj n, true)) -
        gadgetLoss (evalDNF terms x) β (terms i, true)
    else 0)
  have hfn :
      β * ∑ t : Fin T, ∑ x : Fin n → Bool,
        μ t x * (if evalDNF terms x = true then 1 - q t x else 0) ≤ (s : ℝ) * R := by
    have hsum_terms : ∑ i : Fin s, ∑ t : Fin T, ∑ x : Fin n → Bool, dTerm i t x ≤ (s : ℝ) * R := by
      calc ∑ i : Fin s, ∑ t : Fin T, ∑ x : Fin n → Bool, dTerm i t x
          ≤ ∑ _i : Fin s, R := Finset.sum_le_sum fun i _ => hreg_term i
        _ = (s : ℝ) * R := by simp
    have hpoint : ∀ t x,
        β * (μ t x * (if evalDNF terms x = true then 1 - q t x else 0)) ≤ ∑ i : Fin s, dTerm i t x := by
      intro t x
      have h1q : 0 ≤ 1 - q t x := by linarith [(hq t x).2]
      by_cases hf : evalDNF terms x = true
      · rw [if_pos hf]
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, evalConj (terms i) x = true := by simpa [evalDNF] using hf
        have hnn : ∀ i : Fin s, 0 ≤ dTerm i t x := fun i => by
          dsimp [dTerm]
          by_cases haw : gadgetAwake x (terms i, true)
          · rw [if_pos haw]; simp only [hf, gadgetLoss, ↓reduceIte, Bool.false_eq_true]
            exact mul_nonneg (hμ_nn t x) (by nlinarith)
          · simp [haw]
        have hsingle := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀)
        have hval0 : dTerm i₀ t x = β * (μ t x * (1 - q t x)) := by
          dsimp [dTerm]; rw [if_pos ((hbij x (terms i₀) true).mpr hi₀)]
          simp only [hf, gadgetLoss, ↓reduceIte, Bool.false_eq_true]; ring
        linarith
      · rw [if_neg hf, mul_zero, mul_zero]
        refine Finset.sum_nonneg fun i _ => ?_
        have hnot : ¬gadgetAwake x (terms i, true) := by
          rw [hbij]; exact fun hc => hf (by simp [evalDNF]; exact ⟨i, hc⟩)
        simp [dTerm, hnot]
    have hsw : ∑ i, ∑ t, ∑ x, dTerm i t x = ∑ t, ∑ x, ∑ i, dTerm i t x := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hle : β * ∑ t, ∑ x, μ t x * (if evalDNF terms x = true then 1 - q t x else 0) ≤
        ∑ t, ∑ x, ∑ i, dTerm i t x := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hpoint t x
    linarith
  have hfp :
      ∑ t : Fin T, ∑ x : Fin n → Bool,
        μ t x * (if evalDNF terms x = true then 0 else q t x) ≤ β * (T : ℝ) + R := by
    have htop_eq :
        dnfSpecRegret μ q terms β (topConj n, false) =
        (∑ t, ∑ x, μ t x * (if evalDNF terms x = true then 0 else q t x)) -
        β * ∑ t, ∑ x, μ t x * (if evalDNF terms x = true then q t x else 0) := by
      unfold dnfSpecRegret
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [if_pos (hconn x false)]
      cases evalDNF terms x
      · simp [gadgetLoss]
      · simp [gadgetLoss]; ring
    have hle_T : ∑ t, ∑ x, μ t x * (if evalDNF terms x = true then q t x else 0) ≤ (T : ℝ) := by
      calc ∑ t, ∑ x, μ t x * (if evalDNF terms x = true then q t x else 0)
          ≤ ∑ t, ∑ x, μ t x * 1 := Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (by split_ifs; exact (hq t x).2; norm_num) (hμ_nn t x)
        _ = ∑ _t : Fin T, (1 : ℝ) := by simp_rw [mul_one, hμ_sum]
        _ = (T : ℝ) := by simp
    have hβ_mul := mul_le_mul_of_nonneg_left hle_T hβ.le
    linarith
  have hfn_div :
      ∑ t, ∑ x, μ t x * (if evalDNF terms x = true then 1 - q t x else 0) ≤ (s : ℝ) * R / β :=
    (le_div_iff₀ hβ).mpr (by linarith)
  have hcomb :
      ∑ t, ∑ x, μ t x * (if evalDNF terms x then 1 - q t x else q t x) =
      (∑ t, ∑ x, μ t x * (if evalDNF terms x = true then 1 - q t x else 0)) +
      (∑ t, ∑ x, μ t x * (if evalDNF terms x = true then 0 else q t x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by cases evalDNF terms x <;> simp
  dsimp [avgZeroOneErr]
  rw [hcomb]
  have htot :
      (∑ t, ∑ x, μ t x * (if evalDNF terms x = true then 1 - q t x else 0)) +
      (∑ t, ∑ x, μ t x * (if evalDNF terms x = true then 0 else q t x)) ≤
      β * (T : ℝ) + (1 + (s : ℝ) / β) * R := by
    have : (s : ℝ) * R / β + (β * (T : ℝ) + R) = β * (T : ℝ) + (1 + (s : ℝ) / β) * R := by
      field_simp [hβ.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity)
  have hrhs : (1 / (T : ℝ)) * (β * (T : ℝ) + (1 + (s : ℝ) / β) * R) =
      β + (1 + (s : ℝ) / β) * (R / (T : ℝ)) := by field_simp [hT_pos.ne']
  linarith

end PartAGadget

/-! ## Section 4: Structural Barriers & Sharp Positive Dichotomy -/

section StructuralBarriersAndDichotomy

/-- Single-round sabotaged instance on `G_{2, 2}` (`P = Bool × Bool`):
stage-1 edge `false` and both stage-2 edges awake; losses `1` on `(false, false)` and `0` on `(false, true)`. -/
def g22Awake1 : Fin 1 → Finset (Bool × Bool) :=
  fun _ => {(false, false), (false, true)}

def g22Loss1 : Fin 1 → Bool × Bool → ℝ :=
  fun _ p => if p.2 = false then 1 else 0

/-- Proposition 2 (Exact 1-Round Rank-1 Factorizability Barrier on `G_{2, 2}`):
After a single sabotaged round of Specialist Hedge on `G_{2, 2}` with any `η > 0`,
the weight matrix `w₁` has exact log cross-ratio `-η ≠ 0`, nonzero determinant, and admits no
rank-1 edge-collapsed factorization `w₁(i, j) = u₁(i) · u₂(j)`. -/
def prop2_rank1_barrier_stmt : Prop :=
  ∀ (η : ℝ), 0 < η →
    let w := shWeights η g22Awake1 g22Loss1 1 le_rfl
    w (false, false) = (1 / 2) * Real.exp (-η) / (1 + Real.exp (-η)) ∧
    w (false, true) = (1 / 2) / (1 + Real.exp (-η)) ∧
    w (true, false) = 1 / 4 ∧
    w (true, true) = 1 / 4 ∧
    Real.log ((w (false, false) * w (true, true)) / (w (false, true) * w (true, false))) = -η ∧
    ¬ ∃ (u₁ u₂ : Bool → ℝ), ∀ i j : Bool, w (i, j) = u₁ i * u₂ j

theorem prop2_rank1_barrier : prop2_rank1_barrier_stmt := by
  intro η hη w
  have hexp_pos : 0 < Real.exp (-η) := Real.exp_pos (-η)
  have h1e_pos : 0 < 1 + Real.exp (-η) := by linarith
  have hw0 : ∀ p : Bool × Bool, shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) p = 1 / 4 := by
    intro p; norm_num [shWeights]
  have hZaw : ∑ R ∈ g22Awake1 0, shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) R = 1 / 2 := by
    simp only [g22Awake1]
    rw [Finset.sum_pair (by decide), hw0, hw0]
    norm_num
  have hZnew :
      ∑ R ∈ g22Awake1 0, shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) R *
        Real.exp (-η * g22Loss1 0 R) = (1 / 4) * (Real.exp (-η) + 1) := by
    simp only [g22Awake1]
    rw [Finset.sum_pair (by decide), hw0, hw0]
    simp only [g22Loss1, ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, Real.exp_zero]
    ring
  have hw00 : w (false, false) = (1 / 2) * Real.exp (-η) / (1 + Real.exp (-η)) := by
    dsimp [w, shWeights]
    have hmem : ((false, false) : Bool × Bool) ∈ g22Awake1 0 := by decide
    rw [if_pos hmem]
    change shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) (false, false) *
      Real.exp (-η * g22Loss1 0 (false, false)) *
      ((∑ R ∈ g22Awake1 0, shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) R) /
       (∑ R ∈ g22Awake1 0, shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) R *
         Real.exp (-η * g22Loss1 0 R))) = _
    rw [hw0, hZaw, hZnew]
    simp only [g22Loss1, ↓reduceIte, mul_one]
    field_simp [h1e_pos.ne']
    ring
  have hw01 : w (false, true) = (1 / 2) / (1 + Real.exp (-η)) := by
    dsimp [w, shWeights]
    have hmem : ((false, true) : Bool × Bool) ∈ g22Awake1 0 := by decide
    rw [if_pos hmem]
    change shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) (false, true) *
      Real.exp (-η * g22Loss1 0 (false, true)) *
      ((∑ R ∈ g22Awake1 0, shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) R) /
       (∑ R ∈ g22Awake1 0, shWeights η g22Awake1 g22Loss1 0 (Nat.zero_le 1) R *
         Real.exp (-η * g22Loss1 0 R))) = _
    rw [hw0, hZaw, hZnew]
    simp only [g22Loss1, Bool.true_eq_false, ↓reduceIte, mul_zero, Real.exp_zero]
    field_simp [h1e_pos.ne']
    ring
  have hw10 : w (true, false) = 1 / 4 := by
    dsimp [w, shWeights]; rw [if_neg (by decide)]; exact hw0 (true, false)
  have hw11 : w (true, true) = 1 / 4 := by
    dsimp [w, shWeights]; rw [if_neg (by decide)]; exact hw0 (true, true)
  have hcr : Real.log ((w (false, false) * w (true, true)) / (w (false, true) * w (true, false))) = -η := by
    rw [hw00, hw01, hw10, hw11,
      show ((1 / 2) * Real.exp (-η) / (1 + Real.exp (-η)) * (1 / 4)) /
        ((1 / 2) / (1 + Real.exp (-η)) * (1 / 4)) = Real.exp (-η) by field_simp [h1e_pos.ne'], Real.log_exp]
  have hnonfac : ¬ ∃ (u₁ u₂ : Bool → ℝ), ∀ i j : Bool, w (i, j) = u₁ i * u₂ j := by
    rintro ⟨u₁, u₂, hu⟩
    have hdet : w (false, false) * w (true, true) = w (false, true) * w (true, false) := by
      rw [hu false false, hu true true, hu false true, hu true false]; ring
    rw [hw00, hw01, hw10, hw11] at hdet
    have hmul := congrArg (· * (8 * (1 + Real.exp (-η)))) hdet
    have hl : (1 / 2) * Real.exp (-η) / (1 + Real.exp (-η)) * (1 / 4) * (8 * (1 + Real.exp (-η))) =
        Real.exp (-η) := by field_simp [h1e_pos.ne']; ring
    have hr : (1 / 2) / (1 + Real.exp (-η)) * (1 / 4) * (8 * (1 + Real.exp (-η))) = 1 := by
      field_simp [h1e_pos.ne']; ring
    linarith [Real.exp_lt_one_iff.mpr (show -η < 0 by linarith)]
  exact ⟨hw00, hw01, hw10, hw11, hcr, hnonfac⟩

/-- Specialist regret of a decoupled stage-2 learner `q` on `G_{2, 2}` relative to paths `01` and `10`. -/
def g22Reg01 {T : ℕ} (q : (t : Fin T) → (Fin t.val → Bool) → ℝ) (z : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, if z t = false then 1 - q t (fun τ => z ⟨τ.val, lt_trans τ.isLt t.isLt⟩) else 0

def g22Reg10 {T : ℕ} (q : (t : Fin T) → (Fin t.val → Bool) → ℝ) (z : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, if z t = true then q t (fun τ => z ⟨τ.val, lt_trans τ.isLt t.isLt⟩) else 0

/-- Proposition 3(a) (Unconditional Decoupled-Stage `Ω(T)` Linear Regret Barrier on `G_{2, 2}`):
For ANY causal decoupled stage-2 learner `q` (whose round-`t` probability ignores `A_{t, 1}`):
1. Under i.i.d. uniform `z_t ∈ Bool`, `E[Regret_T(01) + Regret_T(10)] = T / 2`,
2. There exists a deterministic sequence `z : Fin T → Bool` forcing
   `max (Regret_T(01)) (Regret_T(10)) ≥ T / 4`. -/
def prop3_decoupled_linear_regret_stmt : Prop :=
  ∀ (T : ℕ) (q : (t : Fin T) → (Fin t.val → Bool) → ℝ),
    ((1 / (2 : ℝ) ^ T) * ∑ z : Fin T → Bool, (g22Reg01 q z + g22Reg10 q z) = (T : ℝ) / 2) ∧
    (∃ z : Fin T → Bool, (T : ℝ) / 4 ≤ max (g22Reg01 q z) (g22Reg10 q z))

theorem prop3_decoupled_linear_regret : prop3_decoupled_linear_regret_stmt := by
  intro T q
  have h2T_pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  have hround_sum : ∀ t : Fin T,
      ∑ z : Fin T → Bool,
        ((if z t = false then 1 - q t (fun τ => z ⟨τ.val, lt_trans τ.isLt t.isLt⟩) else 0) +
         (if z t = true then q t (fun τ => z ⟨τ.val, lt_trans τ.isLt t.isLt⟩) else 0)) = (2 : ℝ) ^ T / 2 := by
    intro t
    let f : (Fin T → Bool) → ℝ := fun z =>
      (if z t = false then 1 - q t (fun τ => z ⟨τ.val, lt_trans τ.isLt t.isLt⟩) else 0) +
      (if z t = true then q t (fun τ => z ⟨τ.val, lt_trans τ.isLt t.isLt⟩) else 0)
    let flip : (Fin T → Bool) ≃ (Fin T → Bool) :=
      { toFun := fun z => Function.update z t (!z t)
        invFun := fun z => Function.update z t (!z t)
        left_inv := fun z => funext fun s => by by_cases hs : s = t <;> simp [hs]
        right_inv := fun z => funext fun s => by by_cases hs : s = t <;> simp [hs] }
    have hflip_sum : ∑ z, f (flip z) = ∑ z, f z := Fintype.sum_equiv flip _ _ fun _ => rfl
    have hpair : ∀ z, f z + f (flip z) = 1 := fun z => by
      have hpref : (fun τ : Fin t.val => flip z ⟨τ.val, lt_trans τ.isLt t.isLt⟩) =
          (fun τ : Fin t.val => z ⟨τ.val, lt_trans τ.isLt t.isLt⟩) := funext fun τ => by
        simp [flip, show (⟨τ.val, lt_trans τ.isLt t.isLt⟩ : Fin T) ≠ t from fun h => Nat.ne_of_lt τ.isLt (congrArg Fin.val h)]
      dsimp [f]; rw [hpref, show flip z t = !z t by simp [flip]]; cases z t <;> simp
    have hdouble : 2 * ∑ z, f z = (2 : ℝ) ^ T := by
      calc 2 * ∑ z, f z = (∑ z, f z) + ∑ z, f (flip z) := by rw [hflip_sum]; ring
        _ = ∑ z, (f z + f (flip z)) := (Finset.sum_add_distrib).symm
        _ = ∑ _z : Fin T → Bool, (1 : ℝ) := Finset.sum_congr rfl fun z _ => hpair z
        _ = (2 : ℝ) ^ T := by simp
    linarith
  have havg : (1 / (2 : ℝ) ^ T) * ∑ z : Fin T → Bool, (g22Reg01 q z + g22Reg10 q z) = (T : ℝ) / 2 := by
    dsimp [g22Reg01, g22Reg10]
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp_rw [hround_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [h2T_pos.ne']
  refine ⟨havg, ?_⟩
  have hmax_avg : (T : ℝ) / 4 ≤
      ∑ z : Fin T → Bool, (1 / (2 : ℝ) ^ T) * max (g22Reg01 q z) (g22Reg10 q z) := by
    rw [← Finset.mul_sum]
    have hle : ∑ z : Fin T → Bool, (g22Reg01 q z + g22Reg10 q z) ≤
        ∑ z : Fin T → Bool, 2 * max (g22Reg01 q z) (g22Reg10 q z) := by
      refine Finset.sum_le_sum fun z _ => ?_
      linarith [le_max_left (g22Reg01 q z) (g22Reg10 q z), le_max_right (g22Reg01 q z) (g22Reg10 q z)]
    rw [← Finset.mul_sum] at hle
    have := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ T by positivity)
    linarith
  exact exists_ge_of_weighted_sum_ge
    (fun _ : Fin T → Bool => 1 / (2 : ℝ) ^ T)
    (fun z => max (g22Reg01 q z) (g22Reg10 q z))
    ((T : ℝ) / 4)
    (fun _ => by positivity)
    (by simp [h2T_pos.ne'])
    hmax_avg

/-- Alternating stage-2 attack on `G_{2, 2}`: even `t` sets `z_t = false` (`ℓ_2 = (1, 0)`),
odd `t` sets `z_t = true` (`ℓ_2 = (0, 1)`). -/
def altAwake (T : ℕ) : Fin T → Finset Bool := fun _ => Finset.univ

def altLoss (T : ℕ) : Fin T → Bool → ℝ :=
  fun t b => if t.val % 2 = 0 then (if b = false then 1 else 0) else (if b = true then 1 else 0)

/-- Proposition 3(b) (Exact Alternating Regret of Independent Stage-2 Specialist Hedge on `G_{2, 2}`):
For any `T : ℕ` and `η > 0`, independent stage-2 Specialist Hedge incurs exact closed-form regrets
`Regret_T(01) = (1/2) ⌈T/2⌉ ≥ T/4` and `Regret_T(10) = (1 / (1 + e^{-η})) ⌊T/2⌋`. -/
def prop3_alternating_stage2_hedge_stmt : Prop :=
  ∀ (T : ℕ) (η : ℝ), 0 < η →
    (∑ t : Fin T, if t.val % 2 = 0 then shExpectedLoss η (altAwake T) (altLoss T) t else 0) =
      (1 / 2 : ℝ) * (((T + 1) / 2 : ℕ) : ℝ) ∧
    (T : ℝ) / 4 ≤
      (∑ t : Fin T, if t.val % 2 = 0 then shExpectedLoss η (altAwake T) (altLoss T) t else 0) ∧
    (∑ t : Fin T, if t.val % 2 = 1 then shExpectedLoss η (altAwake T) (altLoss T) t else 0) =
      (1 / (1 + Real.exp (-η))) * ((T / 2 : ℕ) : ℝ)

theorem prop3_alternating_stage2_hedge : prop3_alternating_stage2_hedge_stmt := by
  intro T η hη
  have hexp_pos : 0 < Real.exp (-η) := Real.exp_pos (-η)
  have h1e_pos : 0 < 1 + Real.exp (-η) := by linarith
  have hw_traj : ∀ (k : ℕ) (hk : k ≤ T),
      (k % 2 = 0 → shWeights η (altAwake T) (altLoss T) k hk false = 1 / 2 ∧
        shWeights η (altAwake T) (altLoss T) k hk true = 1 / 2) ∧
      (k % 2 = 1 → shWeights η (altAwake T) (altLoss T) k hk false = Real.exp (-η) / (1 + Real.exp (-η)) ∧
        shWeights η (altAwake T) (altLoss T) k hk true = 1 / (1 + Real.exp (-η))) := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨fun _ => by norm_num [shWeights], fun h => by omega⟩
    | succ k ih =>
        intro hk
        obtain ⟨heven, hodd⟩ := ih (Nat.le_of_succ_le hk)
        have hstep : ∀ b : Bool, shWeights η (altAwake T) (altLoss T) (k + 1) hk b =
            shWeights η (altAwake T) (altLoss T) k (Nat.le_of_succ_le hk) b * Real.exp (-η * altLoss T ⟨k, hk⟩ b) *
            ((shWeights η (altAwake T) (altLoss T) k (Nat.le_of_succ_le hk) true +
              shWeights η (altAwake T) (altLoss T) k (Nat.le_of_succ_le hk) false) /
             (shWeights η (altAwake T) (altLoss T) k (Nat.le_of_succ_le hk) true * Real.exp (-η * altLoss T ⟨k, hk⟩ true) +
              shWeights η (altAwake T) (altLoss T) k (Nat.le_of_succ_le hk) false * Real.exp (-η * altLoss T ⟨k, hk⟩ false))) :=
          fun b => by simp [shWeights, altAwake]
        constructor
        · intro h1; have h0 : k % 2 = 1 := by omega
          obtain ⟨hwf, hwt⟩ := hodd h0
          have hlf : altLoss T ⟨k, hk⟩ false = 0 := by simp [altLoss, h0]
          have hlt : altLoss T ⟨k, hk⟩ true = 1 := by simp [altLoss, h0]
          refine ⟨?_, ?_⟩
          · rw [hstep, hwf, hwt, hlf, hlt]; simp only [mul_zero, mul_one, Real.exp_zero]; field_simp [h1e_pos.ne', hexp_pos.ne']; ring
          · rw [hstep, hwf, hwt, hlf, hlt]; simp only [mul_zero, mul_one, Real.exp_zero]; field_simp [h1e_pos.ne', hexp_pos.ne']; ring
        · intro h1; have h0 : k % 2 = 0 := by omega
          obtain ⟨hwf, hwt⟩ := heven h0
          have hlf : altLoss T ⟨k, hk⟩ false = 1 := by simp [altLoss, h0]
          have hlt : altLoss T ⟨k, hk⟩ true = 0 := by simp [altLoss, h0]
          refine ⟨?_, ?_⟩
          · rw [hstep, hwf, hwt, hlf, hlt]; simp only [mul_zero, mul_one, Real.exp_zero]; field_simp [h1e_pos.ne']; ring
          · rw [hstep, hwf, hwt, hlf, hlt]; simp only [mul_zero, mul_one, Real.exp_zero]; field_simp [h1e_pos.ne']; ring
  have hloss_even : ∀ t : Fin T, t.val % 2 = 0 → shExpectedLoss η (altAwake T) (altLoss T) t = 1 / 2 := by
    intro t ht; obtain ⟨hwf, hwt⟩ := (hw_traj t.val (Nat.le_of_lt t.isLt)).1 ht
    simp [shExpectedLoss, shProb, shAwakeMass, altAwake, altLoss, ht, hwf, hwt]; norm_num
  have hloss_odd : ∀ t : Fin T, t.val % 2 = 1 → shExpectedLoss η (altAwake T) (altLoss T) t = 1 / (1 + Real.exp (-η)) := by
    intro t ht; obtain ⟨hwf, hwt⟩ := (hw_traj t.val (Nat.le_of_lt t.isLt)).2 ht
    simp [shExpectedLoss, shProb, shAwakeMass, altAwake, altLoss, ht, hwf, hwt]; field_simp [h1e_pos.ne']
  have hcount : ∀ r : ℕ, r < 2 →
      (Finset.univ.filter (fun t : Fin T => t.val % 2 = r)).card = (T + (1 - r)) / 2 := by
    intro r hr
    have hbij : (Finset.univ.filter (fun t : Fin T => t.val % 2 = r)).card =
        (Finset.univ : Finset (Fin ((T + (1 - r)) / 2))).card := by
      refine Finset.card_bij (fun t ht => ⟨t.val / 2, by have := t.isLt; have := (Finset.mem_filter.mp ht).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ h => by
          have := (Finset.mem_filter.mp ht₁).2; have := (Finset.mem_filter.mp ht₂).2
          have hv : t₁.val / 2 = t₂.val / 2 := congrArg Fin.val h; exact Fin.ext (by omega))
        (fun k _ => ⟨⟨2 * k.val + r, by have := k.isLt; omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
    simpa using hbij
  have hreg01 : (∑ t : Fin T, if t.val % 2 = 0 then shExpectedLoss η (altAwake T) (altLoss T) t else 0) =
      (1 / 2 : ℝ) * (((T + 1) / 2 : ℕ) : ℝ) := by
    have h1 : ∀ t : Fin T, (if t.val % 2 = 0 then shExpectedLoss η (altAwake T) (altLoss T) t else 0) =
        (if t.val % 2 = 0 then (1 / 2 : ℝ) else 0) := fun t => by split_ifs with ht; exact hloss_even t ht; rfl
    simp_rw [h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcount 0 (by omega)]; ring
  have hreg10 : (∑ t : Fin T, if t.val % 2 = 1 then shExpectedLoss η (altAwake T) (altLoss T) t else 0) =
      (1 / (1 + Real.exp (-η))) * ((T / 2 : ℕ) : ℝ) := by
    have h1 : ∀ t : Fin T, (if t.val % 2 = 1 then shExpectedLoss η (altAwake T) (altLoss T) t else 0) =
        (if t.val % 2 = 1 then 1 / (1 + Real.exp (-η)) else 0) := fun t => by split_ifs with ht; exact hloss_odd t ht; rfl
    simp_rw [h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcount 1 (by omega)]; simp [mul_comm]
  refine ⟨hreg01, ?_, hreg10⟩
  rw [hreg01]
  have hceil : (T : ℝ) ≤ 2 * (((T + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show T ≤ 2 * ((T + 1) / 2) by omega)
  linarith

/-- Decoupled stage-wise Specialist Hedge path regret on `G_{K, m}` (`D = m^K`) for realization `A`. -/
noncomputable def decoupledPathRegret {K m T : ℕ} (η : ℝ)
    (ℓ : Fin T → Fin K → Fin m → ℝ) (A : Fin T → Fin K → Finset (Fin m)) (P : Fin K → Fin m) : ℝ :=
  ∑ t : Fin T,
    if ∀ j : Fin K, P j ∈ A t j then
      ∑ j : Fin K, (shExpectedLoss η (fun s => A s j) (fun s => ℓ s j) t - ℓ t j (P j))
    else 0

/-- Proposition 4 (Neu–Valko Independent-Sabotage Positive Dichotomy):
On `G_{K, m}` (`D = m^K`, `K ≥ 1`, `m ≥ 2`, `T ≥ 1`), for arbitrary oblivious edge losses
`ℓ ∈ [0, 1]` and stage-wise independent stationary sabotage `μ = ∏_j μ_j` (each supported on
nonempty awake sets with stationary marginals `ρ j a`), decoupled per-stage Specialist Hedge
with `η = √(8 ln m / T)` runs in `O(|E|)` per round and achieves expected regret
`≤ √(K T ln D / 2)`. -/
def prop4_independent_sabotage_dichotomy_stmt : Prop :=
  ∀ {K m T : ℕ} (ℓ : Fin T → Fin K → Fin m → ℝ)
    (μ : Fin K → (Fin T → Finset (Fin m)) → ℝ) (ρ : Fin K → Fin m → ℝ),
    1 ≤ K → 2 ≤ m → 1 ≤ T →
    (∀ t j a, 0 ≤ ℓ t j a ∧ ℓ t j a ≤ 1) →
    (∀ j B, 0 ≤ μ j B) →
    (∀ j, ∑ B : Fin T → Finset (Fin m), μ j B = 1) →
    (∀ j B, 0 < μ j B → ∀ t, (B t).Nonempty) →
    (∀ j a, 0 ≤ ρ j a ∧ ρ j a ≤ 1) →
    (∀ j a t, ∑ B : Fin T → Finset (Fin m), (if a ∈ B t then μ j B else 0) = ρ j a) →
    let η := Real.sqrt (8 * Real.log (m : ℝ) / (T : ℝ))
    ∀ P : Fin K → Fin m,
      ∑ A : Fin T → Fin K → Finset (Fin m),
        (∏ j : Fin K, μ j (fun t => A t j)) * decoupledPathRegret η ℓ A P ≤
      Real.sqrt ((K : ℝ) * (T : ℝ) * Real.log ((m : ℝ) ^ K) / 2)

theorem prop4_independent_sabotage_dichotomy : prop4_independent_sabotage_dichotomy_stmt := by
  intro K m T ℓ μ ρ hK hm hT hℓ hμ_nn hμ_sum hμ_supp hρ_bd hρ_marg η P
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := (Real.log_pos (by exact_mod_cast (show 1 < m by omega))).le
  let eTrans : (Fin T → Fin K → Finset (Fin m)) ≃ (Fin K → Fin T → Finset (Fin m)) := Equiv.piComm _
  let dStage : (r : Fin K) → (Fin T → Finset (Fin m)) → Fin T → ℝ :=
    fun r B_r t => shExpectedLoss η B_r (fun s => ℓ s r) t - ℓ t r (P r)
  let fac : Fin K → Fin T → (r : Fin K) → (Fin T → Finset (Fin m)) → ℝ := fun j t r B_r =>
    if r = j then (if P r ∈ B_r t then μ r B_r * dStage r B_r t else 0)
    else (if P r ∈ B_r t then μ r B_r else 0)
  have hfactor :
      ∑ A : Fin T → Fin K → Finset (Fin m),
        (∏ j : Fin K, μ j (fun t => A t j)) * decoupledPathRegret η ℓ A P =
      ∑ j : Fin K, (∏ r ∈ Finset.univ.erase j, ρ r (P r)) *
        ∑ B_j : Fin T → Finset (Fin m), μ j B_j * shRegret η B_j (fun s => ℓ s j) (P j) := by
    unfold decoupledPathRegret
    have htrans :
        ∑ A : Fin T → Fin K → Finset (Fin m),
          (∏ j, μ j (fun t => A t j)) * ∑ t, (if ∀ j, P j ∈ A t j then ∑ j, dStage j (fun s => A s j) t else 0) =
        ∑ B : Fin K → Fin T → Finset (Fin m),
          (∏ j, μ j (B j)) * ∑ t, (if ∀ j, P j ∈ B j t then ∑ j, dStage j (B j) t else 0) :=
      Fintype.sum_equiv eTrans _ _ (fun _ => rfl)
    change ∑ A : Fin T → Fin K → Finset (Fin m),
      (∏ j, μ j (fun t => A t j)) * ∑ t, (if ∀ j, P j ∈ A t j then ∑ j, dStage j (fun s => A s j) t else 0) = _
    rw [htrans]
    have hpush : ∀ B : Fin K → Fin T → Finset (Fin m),
        (∏ r, μ r (B r)) * ∑ t, (if ∀ r, P r ∈ B r t then ∑ j, dStage j (B j) t else 0) =
        ∑ j, ∑ t, ∏ r, fac j t r (B r) := by
      intro B
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hall : ∀ r, P r ∈ B r t
      · rw [if_pos hall, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hprod_j : ∏ r, fac j t r (B r) = (∏ r ∈ Finset.univ.erase j, μ r (B r)) * (μ j (B j) * dStage j (B j) t) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
          congr 1
          · exact Finset.prod_congr rfl fun r hr => by simp [fac, (Finset.mem_erase.mp hr).1, hall r]
          · simp [fac, hall j]
        rw [hprod_j, ← Finset.mul_prod_erase Finset.univ (fun r => μ r (B r)) (Finset.mem_univ j)]; ring
      · rw [if_neg hall, mul_zero]; symm
        refine Finset.sum_eq_zero fun j _ => ?_
        push_neg at hall; obtain ⟨r₀, hr₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        by_cases hrj : r₀ = j
        · dsimp [fac]; rw [if_pos hrj, if_neg hr₀]
        · dsimp [fac]; rw [if_neg hrj, if_neg hr₀]
    simp_rw [hpush]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have hround_j : ∀ t : Fin T,
        ∑ B : Fin K → Fin T → Finset (Fin m), ∏ r, fac j t r (B r) =
        (∏ r ∈ Finset.univ.erase j, ρ r (P r)) *
          ∑ B_j, if P j ∈ B_j t then μ j B_j * dStage j B_j t else 0 := by
      intro t
      rw [← Fintype.prod_sum (fac j t), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun r hr => ?_
        simp only [fac, (Finset.mem_erase.mp hr).1, ↓reduceIte]; exact hρ_marg r (P r) t
      · simp [fac]
    simp_rw [hround_j, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B_j _ => ?_
    unfold shRegret; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by dsimp [dStage]; split_ifs <;> ring
  rw [hfactor]
  have hstage_le : ∀ j : Fin K,
      ∑ B_j, μ j B_j * shRegret η B_j (fun s => ℓ s j) (P j) ≤ Real.sqrt ((T : ℝ) * Real.log (m : ℝ) / 2) := by
    intro j
    calc _ ≤ ∑ B_j, μ j B_j * Real.sqrt ((T : ℝ) * Real.log (m : ℝ) / 2) := by
          refine Finset.sum_le_sum fun B_j _ => ?_
          rcases eq_or_lt_of_le (hμ_nn j B_j) with h0 | hpos
          · rw [← h0]; simp
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            have hopt := prop1_specialist_hedge_optimal (P := Fin m) (T := T) 1 B_j (fun s => ℓ s j)
              zero_lt_one hT (by simpa using hm) (hμ_supp j B_j hpos) (fun t a _ => hℓ t j a) (P j)
            simpa only [Fintype.card_fin, one_pow, one_mul] using hopt
      _ = _ := by rw [← Finset.sum_mul, hμ_sum, one_mul]
  have hρ_bd_prod : ∀ j : Fin K,
      0 ≤ (∏ r ∈ Finset.univ.erase j, ρ r (P r)) ∧ (∏ r ∈ Finset.univ.erase j, ρ r (P r)) ≤ 1 := fun j =>
    ⟨Finset.prod_nonneg fun r _ => (hρ_bd r (P r)).1,
     Finset.prod_le_one (fun r _ => (hρ_bd r (P r)).1) (fun r _ => (hρ_bd r (P r)).2)⟩
  have hsum_le :
      ∑ j : Fin K, (∏ r ∈ Finset.univ.erase j, ρ r (P r)) *
        ∑ B_j, μ j B_j * shRegret η B_j (fun s => ℓ s j) (P j) ≤
      (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (m : ℝ) / 2) := by
    calc _ ≤ ∑ j : Fin K, (∏ r ∈ Finset.univ.erase j, ρ r (P r)) * Real.sqrt ((T : ℝ) * Real.log (m : ℝ) / 2) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstage_le j) (hρ_bd_prod j).1
      _ ≤ ∑ _j : Fin K, Real.sqrt ((T : ℝ) * Real.log (m : ℝ) / 2) :=
          Finset.sum_le_sum fun j _ => by nlinarith [Real.sqrt_nonneg ((T : ℝ) * Real.log (m : ℝ) / 2), (hρ_bd_prod j).2]
      _ = _ := by simp
  have hident : (K : ℝ) * Real.sqrt ((T : ℝ) * Real.log (m : ℝ) / 2) =
      Real.sqrt ((K : ℝ) * (T : ℝ) * Real.log ((m : ℝ) ^ K) / 2) := by
    rw [Real.log_pow]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring)
  linarith

end StructuralBarriersAndDichotomy

end H21_02

-- Public target comparisons and axiom reports.
example : H21_02.prop1_weight_invariant_stmt := H21_02.prop1_weight_invariant
#print axioms H21_02.prop1_weight_invariant
example : H21_02.prop1_specialist_hedge_bound_stmt := H21_02.prop1_specialist_hedge_bound
#print axioms H21_02.prop1_specialist_hedge_bound
example : H21_02.prop1_specialist_hedge_optimal_stmt := H21_02.prop1_specialist_hedge_optimal
#print axioms H21_02.prop1_specialist_hedge_optimal
example : H21_02.partB_universal_constant_gt_0066_stmt := H21_02.partB_universal_constant_gt_0066
#print axioms H21_02.partB_universal_constant_gt_0066
example : H21_02.partB_parameter_bounds_stmt := H21_02.partB_parameter_bounds
#print axioms H21_02.partB_parameter_bounds
example : H21_02.partB_second_moment_bound_stmt := H21_02.partB_second_moment_bound
#print axioms H21_02.partB_second_moment_bound
example : H21_02.theorem1_partB_deterministic_stmt := H21_02.theorem1_partB_deterministic
#print axioms H21_02.theorem1_partB_deterministic
example : H21_02.theorem1_partB_randomized_stmt := H21_02.theorem1_partB_randomized
#print axioms H21_02.theorem1_partB_randomized
example : H21_02.theorem1_partB_simple_subdivision_stmt := H21_02.theorem1_partB_simple_subdivision
#print axioms H21_02.theorem1_partB_simple_subdivision
example : H21_02.partA_gadget_bijection_stmt := H21_02.partA_gadget_bijection
#print axioms H21_02.partA_gadget_bijection
example : H21_02.partA_noisy_partition_reduction_stmt := H21_02.partA_noisy_partition_reduction
#print axioms H21_02.partA_noisy_partition_reduction
example : H21_02.partA_noisy_parity_reduction_stmt := H21_02.partA_noisy_parity_reduction
#print axioms H21_02.partA_noisy_parity_reduction
example : H21_02.partA_noisy_decision_tree_reduction_stmt := H21_02.partA_noisy_decision_tree_reduction
#print axioms H21_02.partA_noisy_decision_tree_reduction
example : H21_02.partA_dnf_reduction_stmt := H21_02.partA_dnf_reduction
#print axioms H21_02.partA_dnf_reduction
example : H21_02.prop2_rank1_barrier_stmt := H21_02.prop2_rank1_barrier
#print axioms H21_02.prop2_rank1_barrier
example : H21_02.prop3_decoupled_linear_regret_stmt := H21_02.prop3_decoupled_linear_regret
#print axioms H21_02.prop3_decoupled_linear_regret
example : H21_02.prop3_alternating_stage2_hedge_stmt := H21_02.prop3_alternating_stage2_hedge
#print axioms H21_02.prop3_alternating_stage2_hedge
example : H21_02.prop4_independent_sabotage_dichotomy_stmt := H21_02.prop4_independent_sabotage_dichotomy
#print axioms H21_02.prop4_independent_sabotage_dichotomy


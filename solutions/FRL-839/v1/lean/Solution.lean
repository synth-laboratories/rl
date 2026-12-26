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

/-!
# Information and cost in adaptive state-feedback control

Arbitrary finite state and action types. The algebra uses genuine matrix
products, including rectangular cross Grams. We first prove deterministic
cost and identification identities. Distributional and asymptotic scope
is specified in the accompanying manuscript and scope audit.
-/

open Matrix Finset Filter Topology
open scoped Matrix

namespace AdaptiveControl

noncomputable section

def quad {S T : Type} [Fintype S] (P : Matrix S S ℝ) (X : Matrix S T ℝ) :=
  Xᵀ * (P * X)

def gram {S T : Type} [Fintype T] (X : Matrix S T ℝ) := X * Xᵀ

def energy {S T : Type} [Fintype S] [Fintype T] (X : Matrix S T ℝ) :=
  trace (gram X)

def symmetric {S : Type} (P : Matrix S S ℝ) : Prop := Pᵀ = P

def nonnegative {S : Type} [Fintype S] (P : Matrix S S ℝ) : Prop :=
  ∀ {T : Type} [Fintype T], ∀ X : Matrix S T ℝ, 0 ≤ trace (quad P X)

def strict {S : Type} [Fintype S] (P : Matrix S S ℝ) : Prop :=
  ∀ {T : Type} [Fintype T], ∀ X : Matrix S T ℝ, X ≠ 0 → 0 < trace (quad P X)

def quad_sum_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] (P Q : Matrix S S ℝ) (X : Matrix S T ℝ),
    quad (P + Q) X = quad P X + quad Q X

theorem quad_sum : quad_sum_stmt := by
  intro S T _ P Q X
  simp only [quad, Matrix.add_mul, Matrix.mul_add]

def quad_comp_stmt : Prop :=
  ∀ {S T I : Type} [Fintype S] [Fintype T]
    (P : Matrix S S ℝ) (A : Matrix S T ℝ) (X : Matrix T I ℝ),
    quad P (A * X) = quad (quad P A) X

theorem quad_comp : quad_comp_stmt := by
  intro S T I _ _ P A X
  simp only [quad, transpose_mul, Matrix.mul_assoc]

def quad_split_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] (P : Matrix S S ℝ) (X Y : Matrix S T ℝ),
    symmetric P →
    quad P (X + Y) = quad P X + quad P Y + Yᵀ * (P * X) + (Yᵀ * (P * X))ᵀ

theorem quad_split : quad_split_stmt := by
  intro S T _ P X Y h
  unfold symmetric at h
  simp only [quad, transpose_add, transpose_mul, transpose_transpose, h,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

def cost_balance_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U]
    (P Q : Matrix S S ℝ) (R : Matrix U U ℝ)
    (B : Matrix S U ℝ) (K : Matrix U S ℝ) (F : Matrix S S ℝ),
    symmetric P → symmetric R →
    P = Q + quad R K + quad P F → R * K + Bᵀ * (P * F) = 0 →
    ∀ (X : Matrix S T ℝ) (E : Matrix U T ℝ),
    quad Q X + quad R (K * X + E) + quad P (F * X + B * E) =
      quad P X + quad (R + quad P B) E

theorem cost_balance : cost_balance_stmt := by
  intro S U T _ _ P Q R B K F hp hr eq stat X E
  have hc : Eᵀ * (R * (K * X)) + (B * E)ᵀ * (P * (F * X)) = 0 := by
    have h := congrArg (fun Z : Matrix U S ℝ => Eᵀ * (Z * X)) stat
    simpa only [Matrix.add_mul, Matrix.mul_add, transpose_mul, Matrix.mul_assoc,
      Matrix.zero_mul, Matrix.mul_zero] using h
  have ht := congrArg Matrix.transpose hc
  rw [transpose_add, transpose_zero] at ht
  have hh := congrArg (fun Z : Matrix S S ℝ => quad Z X) eq
  dsimp only at hh
  rw [quad_sum, quad_sum] at hh
  rw [quad_split _ _ _ hr, quad_split _ _ _ hp, quad_comp R K X,
    quad_comp P F X, quad_comp P B E, quad_sum, hh]
  linear_combination (norm := abel) hc + ht

/-- Exact finite performance difference, including alternatives that
change the closed-loop law. All columns are evaluated at the same states. -/
def performance_difference_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] [DecidableEq S]
    (P Q A : Matrix S S ℝ) (R : Matrix U U ℝ)
    (B : Matrix S U ℝ) (K L : Matrix U S ℝ),
    symmetric P → symmetric R →
    P = Q + quad R K + quad P (A + B*K) →
    R*K + Bᵀ * (P * (A + B*K)) = 0 →
    Q + quad R L + quad P (A + B*L) =
      P + quad (R + quad P B) (L-K)

theorem performance_difference : performance_difference_stmt := by
  intro S U _ _ _ P Q A R B K L hp hr eq stat
  have h := cost_balance P Q R B K (A+B*K) hp hr eq stat (1 : Matrix S S ℝ) (L-K)
  have qid (Z : Matrix S S ℝ) : quad Z (1 : Matrix S S ℝ) = Z := by simp [quad]
  rw [qid, Matrix.mul_one, Matrix.mul_one, qid, show K + (L-K) = L by abel,
    show A+B*K+B*(L-K) = A+B*L by rw [Matrix.mul_sub]; abel] at h
  exact h

def invisible_dynamics_stmt : Prop :=
  ∀ {S U T : Type} [Fintype U] [Fintype S]
    (A : Matrix S S ℝ) (B D : Matrix S U ℝ) (K : Matrix U S ℝ)
    (X : Matrix S T ℝ) (V : Matrix U T ℝ),
    (A-D*K)*X + (B+D)*V - (A*X + B*V) = D * (V-K*X)

theorem invisible_dynamics : invisible_dynamics_stmt := by
  intro S U T _ _ A B D K X V
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Finite invisible shifts have a second-order Riccati defect. -/
def invisible_riccati_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] [DecidableEq S]
    (P P' Q F : Matrix S S ℝ) (R : Matrix U U ℝ)
    (B' : Matrix S U ℝ) (K K' : Matrix U S ℝ),
    symmetric P' → symmetric R →
    P = Q + quad R K + quad P F →
    P' = Q + quad R K' + quad P' (F-B'*K+B'*K') →
    R*K' + B'ᵀ * (P' * (F-B'*K+B'*K')) = 0 →
    P' - P + quad (R + quad P' B') (K-K') = quad (P'-P) F

theorem invisible_riccati : invisible_riccati_stmt := by
  intro S U _ _ _ P P' Q F R B' K K' hp hr h h' stat
  have a := performance_difference P' Q (F-B'*K) R B' K' K hp hr h' stat
  rw [sub_add_cancel] at a
  have qd : quad (P'-P) F = quad P' F - quad P F := by
    simp only [quad, Matrix.sub_mul, Matrix.mul_sub]
  rw [qd]
  linear_combination (norm := abel) -a - h

def invisible_gain_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U]
    (P P' F : Matrix S S ℝ) (R : Matrix U U ℝ)
    (B B' : Matrix S U ℝ) (K K' : Matrix U S ℝ),
    R*K + Bᵀ * (P * F) = 0 →
    R*K' + B'ᵀ * (P' * (F+B'*(K'-K))) = 0 →
    (R + quad P' B') * (K'-K) + (B'-B)ᵀ * (P * F) +
      B'ᵀ * ((P'-P) * F) = 0

theorem invisible_gain : invisible_gain_stmt := by
  intro S U _ _ P P' F R B B' K K' h h'
  simp only [quad, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_assoc] at h' ⊢
  linear_combination (norm := abel) h' - h

/-! Positive orders and exact residual energies. -/

def energy_entries_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (X : Matrix S T ℝ),
    energy X = ∑ i, ∑ j, (X i j)^2

theorem energy_entries : energy_entries_stmt := by
  intro S T _ _ X
  simp only [energy, gram, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply,
    pow_two]

def energy_nonneg_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (X : Matrix S T ℝ), 0 ≤ energy X

theorem energy_nonneg : energy_nonneg_stmt := by
  intro S T _ _ X
  rw [energy_entries]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

def zero_energy_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (X : Matrix S T ℝ),
    energy X = 0 ↔ X = 0

theorem zero_energy : zero_energy_stmt := by
  intro S T _ _ X
  constructor
  · intro h
    rw [energy_entries] at h
    ext i j
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun k _ => sum_nonneg (fun l _ => sq_nonneg (X k l)))).mp h i (mem_univ _)
    have hj := (sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (X i l))).mp hi j (mem_univ _)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp [energy, gram]

def gram_nonneg_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (X : Matrix S T ℝ), nonnegative (gram X)

theorem gram_nonneg : gram_nonneg_stmt := by
  intro S T _ _ X I _ V
  have h := energy_nonneg (Vᵀ * X)
  simpa only [energy, gram, quad, Matrix.mul_assoc, transpose_mul, transpose_transpose] using h

def strict_nonneg_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {H : Matrix S S ℝ}, strict H → nonnegative H

theorem strict_nonneg : strict_nonneg_stmt := by
  intro S _ H h T _ X
  by_cases e : X = 0
  · simp [quad, e]
  exact (h X e).le

def strict_id_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S], strict (1 : Matrix S S ℝ)

theorem strict_id : strict_id_stmt := by
  intro S _ _ T _ X h
  rw [quad, Matrix.one_mul, trace_mul_comm]
  exact lt_of_le_of_ne (energy_nonneg X) (Ne.symm (mt (zero_energy X).mp h))

def gram_under_stmt : Prop :=
  ∀ {S T U : Type} [Fintype S] [Fintype T]
    (X : Matrix S T ℝ) (L : Matrix U S ℝ),
    gram (L * X) = quad (gram X) Lᵀ

theorem gram_under : gram_under_stmt := by
  intro S T U _ _ X L
  simp only [gram, quad, transpose_mul, transpose_transpose, Matrix.mul_assoc]

def gram_sum_stmt : Prop :=
  ∀ {S T : Type} [Fintype T] (X Y : Matrix S T ℝ),
    gram (X+Y) = gram X + gram Y + X*Yᵀ + Y*Xᵀ

theorem gram_sum : gram_sum_stmt := by
  intro S T _ X Y
  simp only [gram, transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel

def gram_symmetric_stmt : Prop :=
  ∀ {S T : Type} [Fintype T] (X : Matrix S T ℝ), symmetric (gram X)

theorem gram_symmetric : gram_symmetric_stmt := by
  intro S T _ X
  simp only [symmetric, gram, transpose_mul, transpose_transpose]

/-! Normal equations and Schur complements for arbitrary response dimension. -/

def loss {S U : Type} [Fintype S] (Y : Matrix U U ℝ)
    (C : Matrix U S ℝ) (A : Matrix S S ℝ) (L : Matrix U S ℝ) :=
  Y - L * Cᵀ - C * Lᵀ + L * A * Lᵀ

def normal {S U : Type} [Fintype S] (C : Matrix U S ℝ) (A : Matrix S S ℝ)
    (L : Matrix U S ℝ) : Prop := L * A = C

def normal_inverse_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S]
    (C : Matrix U S ℝ) (A : Matrix S S ℝ), IsUnit A.det → normal C A (C*A⁻¹)

theorem normal_inverse : normal_inverse_stmt := by
  intro S U _ _ C A h
  rw [normal, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

def schur_excess_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] (Y : Matrix U U ℝ) (C : Matrix U S ℝ)
    (A : Matrix S S ℝ) (K L : Matrix U S ℝ), symmetric A → normal C A K →
    loss Y C A L = Y - K*Cᵀ + (L-K)*A*(L-K)ᵀ

theorem schur_excess : schur_excess_stmt := by
  intro S U _ Y C A K L ha h
  unfold symmetric at ha
  unfold normal at h
  subst C
  simp only [loss, transpose_sub, transpose_mul, ha, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc]
  abel

def normal_minimum_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] (Y : Matrix U U ℝ) (C : Matrix U S ℝ)
    (A : Matrix S S ℝ) (K : Matrix U S ℝ),
    symmetric A → nonnegative A → normal C A K →
    ∀ L, trace (loss Y C A K) ≤ trace (loss Y C A L)

theorem normal_minimum : normal_minimum_stmt := by
  intro S U _ _ Y C A K ha hp h L
  rw [schur_excess Y C A K K ha h, schur_excess Y C A K L ha h,
    sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero, trace_add]
  apply le_add_of_nonneg_right
  simpa only [quad, transpose_transpose, Matrix.mul_assoc] using hp (L-K)ᵀ

def ridge_identity_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype T] (V : Matrix U T ℝ) (Z : Matrix S T ℝ)
    (A : Matrix S S ℝ) (L : Matrix U S ℝ),
    loss (gram V) (V*Zᵀ) (A + gram Z) L = gram (V-L*Z) + L*A*Lᵀ

theorem ridge_identity : ridge_identity_stmt := by
  intro S U T _ _ V Z A L
  simp only [loss, gram, transpose_sub, transpose_mul, transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

def sample_decomposition_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype T] (V : Matrix U T ℝ) (Z : Matrix S T ℝ)
    (K L : Matrix U S ℝ), normal (V*Zᵀ) (gram Z) K →
    gram (V-L*Z) = gram (V-K*Z) + gram ((L-K)*Z)

theorem sample_decomposition : sample_decomposition_stmt := by
  intro S U T _ _ V Z K L h
  have hs (B : Matrix U S ℝ) :
      gram (V-B*Z) = gram V - K*(V*Zᵀ)ᵀ + (B-K)*gram Z*(B-K)ᵀ := by
    have e := ridge_identity V Z 0 B
    rw [zero_add, Matrix.mul_zero, Matrix.zero_mul, add_zero] at e
    exact e.symm.trans (schur_excess _ _ _ _ _ (gram_symmetric Z) h)
  rw [hs L, hs K, sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero,
    gram_under Z (L-K), quad, transpose_transpose, Matrix.mul_assoc (L-K)]

/-! Recursive residuals. A single newly observed column has index type Unit. -/

def leverage {S : Type} [Fintype S] (p x : Matrix S Unit ℝ) := trace (pᵀ * x)

def denominator {S : Type} [Fintype S] (p x : Matrix S Unit ℝ) := 1 + leverage p x

def revised {S U : Type} [Fintype S] (K : Matrix U S ℝ) (p x : Matrix S Unit ℝ)
    (y : Matrix U Unit ℝ) :=
  K + (denominator p x)⁻¹ • ((y - K*x) * pᵀ)

def leverage_scalar_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (p x : Matrix S Unit ℝ),
    pᵀ * x = leverage p x • (1 : Matrix Unit Unit ℝ)

theorem leverage_scalar : leverage_scalar_stmt := by
  intro S _ p x
  ext i j
  cases i
  cases j
  simp [leverage, Matrix.trace]

def leverage_positive_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (A : Matrix S S ℝ) (p x : Matrix S Unit ℝ),
    nonnegative A → A*p = x → 1 ≤ denominator p x

theorem leverage_positive : leverage_positive_stmt := by
  rintro S _ A p _ h rfl
  exact le_add_of_nonneg_right (h p)

def leverage_row_stmt : Prop :=
  ∀ {S : Type} [Fintype S] (A : Matrix S S ℝ) (p x : Matrix S Unit ℝ),
    symmetric A → A*p = x → pᵀ * (A+gram x) = denominator p x • xᵀ

theorem leverage_row : leverage_row_stmt := by
  intro S _ A p x h e
  have t := congrArg Matrix.transpose e
  rw [transpose_mul, show Aᵀ = A from h] at t
  rw [Matrix.mul_add, t, gram, ← Matrix.mul_assoc, leverage_scalar, Matrix.smul_mul,
    Matrix.one_mul, denominator, add_smul, one_smul]

def recursive_normal_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] (A : Matrix S S ℝ) (C K : Matrix U S ℝ)
    (p x : Matrix S Unit ℝ) (y : Matrix U Unit ℝ),
    symmetric A → nonnegative A → A*p = x → normal C A K →
    normal (C+y*xᵀ) (A+gram x) (revised K p x y)

theorem recursive_normal : recursive_normal_stmt := by
  intro S U _ A C K p x y ha hn hp h
  have hd : 0 < denominator p x := lt_of_lt_of_le zero_lt_one (leverage_positive A p x hn hp)
  unfold normal at h ⊢
  rw [revised, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc (y-K*x) pᵀ,
    leverage_row A p x ha hp, Matrix.mul_smul, inv_smul_smul₀ hd.ne',
    Matrix.mul_add, h, gram, ← Matrix.mul_assoc K, Matrix.sub_mul]
  abel

def response_row_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] (A : Matrix S S ℝ) (C K : Matrix U S ℝ)
    (p x : Matrix S Unit ℝ) (y : Matrix U Unit ℝ),
    A*p = x → normal C A K →
    pᵀ * (C+y*xᵀ)ᵀ = (K*x)ᵀ + leverage p x • yᵀ

theorem response_row : response_row_stmt := by
  intro S U _ A C K p x y hp h
  have e : C*p = K*x := by rw [← show K*A = C from h, Matrix.mul_assoc, hp]
  rw [transpose_add, Matrix.mul_add, ← transpose_mul, e, transpose_mul y xᵀ, transpose_transpose,
    ← Matrix.mul_assoc, leverage_scalar, Matrix.smul_mul, Matrix.one_mul]

def rescale_step_stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (c : ℝ) (X Y : E), 0 < 1+c →
    X - (1+c)⁻¹ • (Y+c • X) = (1+c)⁻¹ • (X-Y)

theorem rescale_step : rescale_step_stmt := by
  intro E _ _ c X Y h
  calc
    _ = (1+c)⁻¹ • ((1+c) • X - (Y+c • X)) := by
      rw [smul_sub, inv_smul_smul₀ h.ne']
    _ = _ := by rw [add_smul, one_smul]; congr 1; abel

/-- One sequential query adds exactly its outer product to the ridge residual.
Here d is the predictive variance in innovation units. -/
def residual_step_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] (A : Matrix S S ℝ) (C K : Matrix U S ℝ)
    (V : Matrix U U ℝ) (p x : Matrix S Unit ℝ) (y : Matrix U Unit ℝ),
    nonnegative A → A*p = x → normal C A K →
    V + gram y - revised K p x y * (C+y*xᵀ)ᵀ =
      V - K*Cᵀ + (denominator p x)⁻¹ • gram (y-K*x)

theorem residual_step : residual_step_stmt := by
  intro S U _ A C K V p x y hn hp h
  have hd : 0 < 1 + leverage p x :=
    lt_of_lt_of_le zero_lt_one (leverage_positive A p x hn hp)
  rw [revised, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc (y-K*x) pᵀ,
    response_row A C K p x y hp h, Matrix.mul_add (y-K*x), Matrix.mul_smul, denominator]
  have aux := rescale_step (leverage p x) ((y-K*x)*yᵀ) ((y-K*x)*(K*x)ᵀ) hd
  rw [show gram (y-K*x) = (y-K*x)*(y-K*x)ᵀ by rfl, transpose_sub, Matrix.mul_sub (y-K*x), ← aux,
    transpose_add, Matrix.mul_add K, transpose_mul y xᵀ, transpose_transpose,
    ← Matrix.mul_assoc K x, Matrix.sub_mul y (K*x) yᵀ, gram]
  abel

def normal_unique_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}
    {C K L : Matrix U S ℝ}, IsUnit A.det → normal C A K → normal C A L → K = L

theorem normal_unique : normal_unique_stmt := by
  intro S U _ _ A C K L hi h₁ h₂
  have he : K*A = L*A := Eq.trans h₁ (Eq.symm h₂)
  have h := congrArg (fun Z : Matrix U S ℝ => Z*A⁻¹) he
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hi, Matrix.mul_one] using h

def query_energy_stmt : Prop :=
  ∀ {U : Type} (Y : Matrix U Unit ℝ) (z d : ℝ), 0 < z → 0 < d →
    z • gram ((Real.sqrt (z*d))⁻¹ • Y) = d⁻¹ • gram Y

theorem query_energy : query_energy_stmt := by
  intro U Y z d hz hd
  rw [gram, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    _root_.mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt (mul_pos hz hd).le,
    show z * (z*d)⁻¹ = d⁻¹ by field_simp]
  rfl

def strict_det_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}, strict A → IsUnit A.det

theorem strict_det : strict_det_stmt := by
  intro S _ _ A ha
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  have hx : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, h, sub_self]
  let D : Matrix S Unit ℝ := Matrix.of fun i _ => x i - y i
  have hd : A * D = 0 := by
    ext i j
    exact congrFun hx i
  have hzero : D = 0 := by
    by_contra hne
    have bad := ha D hne
    rw [quad, hd, Matrix.mul_zero, trace_zero] at bad
    exact (lt_irrefl _) bad
  funext i
  exact sub_eq_zero.mp (show x i - y i = 0 from congrArg (fun Z : Matrix S Unit ℝ => Z i ()) hzero)

def strict_add_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {A B : Matrix S S ℝ}, strict A → nonnegative B → strict (A+B)

theorem strict_add : strict_add_stmt := by
  intro S _ A B ha hb T _ X h
  rw [quad_sum, trace_add]
  exact add_pos_of_pos_of_nonneg (ha X h) (hb X)

def strict_scale_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {A : Matrix S S ℝ} (z : ℝ), 0 < z → strict A → strict (z • A)

theorem strict_scale : strict_scale_stmt := by
  intro S _ A z hz ha T _ X h
  rw [quad, Matrix.smul_mul, Matrix.mul_smul, trace_smul]
  exact mul_pos hz (ha X h)

def inverse_strict_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ},
    symmetric A → strict A → strict A⁻¹

theorem inverse_strict : inverse_strict_stmt := by
  intro S _ _ A hs h T _ X hX
  have e : A*(A⁻¹*X) = X := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (strict_det h), Matrix.one_mul]
  have ne : A⁻¹ * X ≠ 0 := by
    intro h₀
    rw [h₀, Matrix.mul_zero] at e
    exact hX e.symm
  have hp := h (A⁻¹ * X) ne
  rw [quad, e, transpose_mul] at hp
  have he : A⁻¹ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, show Aᵀ = A from hs]
  simpa only [he, Matrix.mul_assoc, quad] using hp

def inverse_symmetric_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}, symmetric A → symmetric A⁻¹

theorem inverse_symmetric : inverse_symmetric_stmt := by
  intro S _ _ A h
  rw [symmetric, transpose_nonsing_inv, show Aᵀ = A from h]

def inverse_solution_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}, strict A →
    ∀ X : Matrix S T ℝ, A * (A⁻¹ * X) = X

theorem inverse_solution : inverse_solution_stmt := by
  intro S T _ _ A h X
  rw [← Matrix.mul_assoc, mul_nonsing_inv _ (strict_det h), Matrix.one_mul]

def cross {S U : Type} (Y : ℕ → Matrix U Unit ℝ) (X : ℕ → Matrix S Unit ℝ) (n : ℕ) :=
  ∑ t ∈ range n, Y t * (X t)ᵀ

def reg {S : Type} (A : Matrix S S ℝ) (X : ℕ → Matrix S Unit ℝ) (n : ℕ) :=
  A + cross X X n

def fit {S U : Type} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ) (n : ℕ) :=
  cross Y X n * (reg A X n)⁻¹

def dvar {S : Type} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (X : ℕ → Matrix S Unit ℝ) (n : ℕ) :=
  denominator ((reg A X n)⁻¹ * X n) (X n)

def query {S U : Type} [Fintype S] [DecidableEq S] (z : ℝ)
    (A : Matrix S S ℝ) (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ) (n : ℕ) :=
  (Real.sqrt (z*dvar A X n))⁻¹ • (Y n - fit A X Y n * X n)

def cross_next_stmt : Prop :=
  ∀ {S U : Type} (Y : ℕ → Matrix U Unit ℝ) (X : ℕ → Matrix S Unit ℝ) (n : ℕ),
    cross Y X (n+1) = cross Y X n + Y n * (X n)ᵀ

theorem cross_next : cross_next_stmt := by
  intro S U Y X n
  exact sum_range_succ _ _

def reg_next_stmt : Prop :=
  ∀ {S : Type} (A : Matrix S S ℝ) (X : ℕ → Matrix S Unit ℝ) (n : ℕ),
    reg A X (n+1) = reg A X n + gram (X n)

theorem reg_next : reg_next_stmt := by
  intro S A X n
  rw [reg, cross_next, reg, gram, add_assoc]

def reg_symmetric_stmt : Prop :=
  ∀ {S : Type} {A : Matrix S S ℝ}, symmetric A →
    ∀ (X : ℕ → Matrix S Unit ℝ) (n : ℕ), symmetric (reg A X n)

theorem reg_symmetric : reg_symmetric_stmt := by
  intro S A h X n
  induction n with
  | zero => rw [show reg A X 0 = A by simp [reg, cross]]; exact h
  | succ n ih =>
    rw [reg_next, symmetric, transpose_add, show (reg A X n)ᵀ = reg A X n from ih,
      show (gram (X n))ᵀ = gram (X n) from gram_symmetric _]

def reg_strict_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {A : Matrix S S ℝ}, strict A →
    ∀ (X : ℕ → Matrix S Unit ℝ) (n : ℕ), strict (reg A X n)

theorem reg_strict : reg_strict_stmt := by
  intro S _ A h X n
  induction n with
  | zero => rw [show reg A X 0 = A by simp [reg, cross]]; exact h
  | succ n ih =>
    rw [reg_next]
    exact strict_add ih (gram_nonneg _)

def fit_normal_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}, strict A →
    ∀ (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ) (n : ℕ),
      normal (cross Y X n) (reg A X n) (fit A X Y n)

theorem fit_normal : fit_normal_stmt := by
  intro S U _ _ A h X Y n
  exact normal_inverse _ _ (strict_det (reg_strict h X n))

def dvar_positive_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}, strict A →
    ∀ (X : ℕ → Matrix S Unit ℝ) (n : ℕ), 0 < dvar A X n

theorem dvar_positive : dvar_positive_stmt := by
  intro S _ _ A h X n
  have hs : strict (reg A X n) := reg_strict h X n
  exact zero_lt_one.trans_le (leverage_positive _ _ _ (strict_nonneg hs) (inverse_solution hs _))

def fit_step_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}, strict A → symmetric A →
    ∀ (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ) (n : ℕ),
      fit A X Y (n+1) = revised (fit A X Y n) ((reg A X n)⁻¹ * X n) (X n) (Y n)

theorem fit_step : fit_step_stmt := by
  intro S U _ _ A h ha X Y n
  refine normal_unique (strict_det (reg_strict h X (n+1))) (fit_normal h X Y (n+1)) ?_
  rw [cross_next, reg_next]
  have hs : strict (reg A X n) := reg_strict h X n
  exact recursive_normal _ _ _ _ _ _ (reg_symmetric ha X n) (strict_nonneg hs)
    (inverse_solution hs _) (fit_normal h X Y n)

/-- Every prefix, without any distributional restriction on the sequence.
The precision matrix A can be any strictly positive definite prior precision.
The right side is the Schur complement after eliminating the nuisance rows. -/
def residual_information_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}, strict A → symmetric A →
    ∀ (z : ℝ), 0 < z → ∀ (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ) (n : ℕ),
    z • (∑ t ∈ range n, gram (query z A X Y t)) =
      cross Y Y n - fit A X Y n * (cross Y X n)ᵀ

theorem residual_information : residual_information_stmt := by
  intro S U _ _ A h ha z hz X Y n
  induction n with
  | zero => simp [fit, cross]
  | succ n ih =>
    rw [sum_range_succ, smul_add, ih, fit_step h ha, cross_next Y Y, cross_next Y X,
      query, query_energy _ _ _ hz (dvar_positive h X n)]
    have hs : strict (reg A X n) := reg_strict h X n
    exact (residual_step (reg A X n) _ _ (cross Y Y n)
      ((reg A X n)⁻¹ * X n) (X n) (Y n) (strict_nonneg hs)
      (inverse_solution hs _) (fit_normal h X Y n)).symm

def query_residuals_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ}, strict A → symmetric A →
    ∀ (z : ℝ), 0 < z → ∀ (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ)
      (n : ℕ) (L : Matrix U S ℝ),
    loss (cross Y Y n) (cross Y X n) (reg A X n) L =
      z • (∑ t ∈ range n, gram (query z A X Y t)) +
      quad (reg A X n) (L - fit A X Y n)ᵀ

theorem query_residuals : query_residuals_stmt := by
  intro S U _ _ A h ha z hz X Y n L
  rw [residual_information h ha z hz X Y n,
    schur_excess _ _ _ _ _ (reg_symmetric ha X n) (fit_normal h X Y n),
    quad, transpose_transpose, Matrix.mul_assoc (L-fit A X Y n)]

def minimum_experiment_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] {A : Matrix S S ℝ},
    strict A → symmetric A → ∀ (z : ℝ), 0 < z →
    ∀ (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ) (n : ℕ),
    IsLeast (Set.range (fun L => trace (loss (cross Y Y n) (cross Y X n) (reg A X n) L)))
      (z * ∑ t ∈ range n, energy (query z A X Y t))

theorem minimum_experiment : minimum_experiment_stmt := by
  intro S U _ _ _ A h ha z hz X Y n
  have aux (L : Matrix U S ℝ) :
      trace (loss (cross Y Y n) (cross Y X n) (reg A X n) L) =
        z * (∑ t ∈ range n, energy (query z A X Y t)) +
        trace (quad (reg A X n) (L-fit A X Y n)ᵀ) := by
    rw [query_residuals h ha z hz X Y n L, trace_add, trace_smul, Matrix.trace_sum]
    rfl
  constructor
  · refine ⟨fit A X Y n, ?_⟩
    dsimp only
    rw [aux, sub_self]
    simp [quad]
  · rintro _ ⟨L, rfl⟩
    dsimp only
    rw [aux]
    exact le_add_of_nonneg_right (strict_nonneg (reg_strict h X n) _)

/-- Subtract the input-dependent mean in the nuisance regression. -/
def changed_fit_stmt : Prop :=
  ∀ {S U D : Type} [Fintype S] [DecidableEq S] [Fintype U]
    (A : Matrix S S ℝ) (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ)
    (V : ℕ → Matrix D Unit ℝ) (M : Matrix D U ℝ) (r : ℝ) (n : ℕ),
    fit A X (fun i => V i - r • (M*Y i)) n = fit A X V n - r • (M*fit A X Y n)

theorem changed_fit : changed_fit_stmt := by
  intro S U D _ _ _ A X Y V M r n
  have he : cross (fun i => V i - r • (M*Y i)) X n =
      cross V X n - r • (M*cross Y X n) := by
    simp only [cross, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, sum_sub_distrib,
      Matrix.mul_sum, Finset.smul_sum]
  simp only [fit, he, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]

def rescaled_mean_stmt : Prop :=
  ∀ {S U : Type} (r z d : ℝ), 0 < z → 0 < d → ∀ E : Matrix S U ℝ,
    Real.sqrt d • ((r*Real.sqrt z) • ((Real.sqrt (z*d))⁻¹ • E)) = r • E

theorem rescaled_mean : rescaled_mean_stmt := by
  intro S U r z d hz hd E
  rw [smul_smul, smul_smul, Real.sqrt_mul hz.le,
    show Real.sqrt d * (r * Real.sqrt z) * (Real.sqrt z * Real.sqrt d)⁻¹ = r by
      have h₁ := (Real.sqrt_pos.mpr hz).ne'
      have h₂ := (Real.sqrt_pos.mpr hd).ne'
      field_simp]

/-- The two predictive representations agree for each realized history,
each hidden map M and every innovation. The query itself is independent of M. -/
def simulate_measurement_stmt : Prop :=
  ∀ {S U D : Type} [Fintype S] [DecidableEq S] [Fintype U]
    {A : Matrix S S ℝ}, strict A → ∀ (z r : ℝ), 0 < z →
    ∀ (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ)
    (V : ℕ → Matrix D Unit ℝ) (M : Matrix D U ℝ) (n : ℕ) (ε : Matrix D Unit ℝ),
    fit A X V n * X n +
      Real.sqrt (dvar A X n) • ((r * Real.sqrt z) • (M * query z A X Y n) + ε) =
    fit A X (fun i => V i - r • (M*Y i)) n * X n +
      r • (M*Y n) + Real.sqrt (dvar A X n) • ε

theorem simulate_measurement : simulate_measurement_stmt := by
  intro S U D _ _ _ A h z r hz X Y V M n ε
  rw [changed_fit A X Y V M r n, query, smul_add, Matrix.mul_smul, rescaled_mean r z _
    hz (dvar_positive h X n), Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc M,
    Matrix.mul_sub, smul_sub]
  abel

def query_law_and_cost_stmt : Prop :=
  ∀ {S U D : Type} [Fintype S] [DecidableEq S] [Fintype U]
    {A : Matrix S S ℝ}, strict A → symmetric A → ∀ (z r : ℝ), 0 < z →
    ∀ (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ)
    (V : ℕ → Matrix D Unit ℝ), ∃ b : ℕ → Matrix U Unit ℝ,
    (∀ (M : Matrix D U ℝ) (n : ℕ) (ε : Matrix D Unit ℝ),
      fit A X V n * X n +
        Real.sqrt (dvar A X n) • ((r * Real.sqrt z) • (M * b n) + ε) =
      fit A X (fun i => V i - r • (M*Y i)) n * X n +
        r • (M*Y n) + Real.sqrt (dvar A X n) • ε) ∧
    ∀ n, z • (∑ t ∈ range n, gram (b t)) =
      cross Y Y n - cross Y X n * (reg A X n)⁻¹ * (cross Y X n)ᵀ

theorem query_law_and_cost : query_law_and_cost_stmt := by
  intro S U D _ _ _ A h ha z r hz X Y V
  refine ⟨query z A X Y, ?_, ?_⟩
  · exact simulate_measurement h z r hz X Y V
  · exact residual_information h ha z hz X Y

def past_cross_stmt : Prop :=
  ∀ {S U : Type} (X X' : ℕ → Matrix S Unit ℝ) (Y Y' : ℕ → Matrix U Unit ℝ)
    (n : ℕ), (∀ t < n, X t = X' t) → (∀ t < n, Y t = Y' t) →
    cross Y X n = cross Y' X' n

theorem past_cross : past_cross_stmt := by
  intro S U X X' Y Y' n hX hY
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [hX i hi, hY i hi]

def predictable_query_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] (z : ℝ) (A : Matrix S S ℝ)
    (X X' : ℕ → Matrix S Unit ℝ) (Y Y' : ℕ → Matrix U Unit ℝ) (n : ℕ),
    (∀ t ≤ n, X t = X' t) → (∀ t ≤ n, Y t = Y' t) →
    query z A X Y n = query z A X' Y' n

theorem predictable_query : predictable_query_stmt := by
  intro S U _ _ z A X X' Y Y' n hX hY
  have a (i : ℕ) (hi : i < n) := hX i hi.le
  have b (i : ℕ) (hi : i < n) := hY i hi.le
  simp only [query, dvar, fit, reg, past_cross X X' X X' n a a, past_cross X X' Y Y' n a b,
    hX n le_rfl, hY n le_rfl]

def full_ridge_loss_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] (A : Matrix S S ℝ) (X : ℕ → Matrix S Unit ℝ)
    (Y : ℕ → Matrix U Unit ℝ) (n : ℕ) (L : Matrix U S ℝ),
    loss (cross Y Y n) (cross Y X n) (reg A X n) L =
      (∑ t ∈ range n, gram (Y t - L * X t)) + L*A*Lᵀ

theorem full_ridge_loss : full_ridge_loss_stmt := by
  intro S U _ A X Y n L
  induction n with
  | zero => simp [loss, reg, cross]
  | succ n ih =>
    have one := ridge_identity (Y n) (X n) 0 L
    rw [zero_add, Matrix.mul_zero, Matrix.zero_mul, add_zero] at one
    rw [cross_next, cross_next, reg_next, sum_range_succ, ← one]
    unfold loss at ih ⊢
    unfold gram at ih ⊢
    simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
    linear_combination (norm := abel) ih

def projection_cost_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] [Fintype U]
    {A : Matrix S S ℝ}, strict A → symmetric A → ∀ (z : ℝ), 0 < z →
    ∀ (X : ℕ → Matrix S Unit ℝ) (Y : ℕ → Matrix U Unit ℝ) (n : ℕ) (L : Matrix U S ℝ),
    (∑ t ∈ range n, energy (Y t - L * X t)) + trace (quad A Lᵀ) =
      z * (∑ t ∈ range n, energy (query z A X Y t)) +
      trace (quad (reg A X n) (L - fit A X Y n)ᵀ)

theorem projection_cost : projection_cost_stmt := by
  intro S U _ _ _ A h ha z hz X Y n L
  have eq := query_residuals h ha z hz X Y n L
  rw [full_ridge_loss] at eq
  have e := congrArg Matrix.trace eq
  rw [trace_add, Matrix.trace_sum, trace_add, trace_smul, Matrix.trace_sum,
    Matrix.mul_assoc L] at e
  rw [quad, transpose_transpose]
  exact e

/-! Sharp cost and equality without choosing an eigenbasis. -/

def designCost {U : Type} [Fintype U] [DecidableEq U] (c : ℝ) (A : Matrix U U ℝ) :=
  trace A + c^2 * trace A⁻¹

def balance_error_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {A : Matrix U U ℝ}, symmetric A → strict A →
    ∀ c : ℝ, quad A⁻¹ (A - c • (1 : Matrix U U ℝ)) =
      A - c • (1 : Matrix U U ℝ) - c • (1 : Matrix U U ℝ) + c^2 • A⁻¹

theorem balance_error : balance_error_stmt := by
  intro U _ _ A ha hp c
  have h := strict_det hp
  rw [quad, transpose_sub, transpose_smul, transpose_one, show Aᵀ = A from ha,
    Matrix.mul_sub, Matrix.nonsing_inv_mul A h, Matrix.mul_smul, Matrix.mul_one,
    Matrix.sub_mul, Matrix.mul_sub A, Matrix.mul_one, Matrix.mul_smul,
    mul_nonsing_inv A h, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul, pow_two]
  abel

def balance_remainder_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {A : Matrix U U ℝ}, symmetric A → strict A →
    ∀ c : ℝ, designCost c A - 2 * Fintype.card U * c =
      trace (quad A⁻¹ (A - c • (1 : Matrix U U ℝ)))

theorem balance_remainder : balance_remainder_stmt := by
  intro U _ _ A ha hp c
  rw [balance_error ha hp c, trace_add, trace_sub, trace_sub, trace_smul, trace_smul,
    trace_one, designCost]
  simp only [smul_eq_mul]
  ring

def optimal_metric_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {A : Matrix U U ℝ}, symmetric A → strict A →
    ∀ c : ℝ, 2 * Fintype.card U * c ≤ designCost c A ∧
      (designCost c A = 2 * Fintype.card U * c ↔ A = c • (1 : Matrix U U ℝ))

theorem optimal_metric : optimal_metric_stmt := by
  intro U _ _ A ha hp c
  constructor
  · rw [← sub_nonneg, balance_remainder ha hp c]
    exact strict_nonneg (inverse_strict ha hp) _
  · rw [← sub_eq_zero, balance_remainder ha hp c]
    constructor
    · intro h
      by_contra e
      have hl := inverse_strict ha hp _ (sub_ne_zero.mpr e)
      exact hl.ne' h
    · intro h
      rw [sub_eq_zero.mpr h]
      simp [quad]

def metric_value_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (c : ℝ), 0 < c →
    IsLeast {y : ℝ | ∃ A : Matrix U U ℝ, strict A ∧ symmetric A ∧ y = designCost c A}
      (2 * Fintype.card U * c)

theorem metric_value : metric_value_stmt := by
  intro U _ _ c hc
  let A : Matrix U U ℝ := c • (1 : Matrix U U ℝ)
  have hp : strict A := strict_scale c hc strict_id
  have ha : symmetric A := by simp [A, symmetric]
  constructor
  · exact ⟨A, hp, ha, ((optimal_metric ha hp c).2.mpr rfl).symm⟩
  · rintro y ⟨B, h, e, rfl⟩
    exact (optimal_metric e h c).1

def sandwich_strict_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {F D : Matrix U U ℝ},
    strict F → symmetric F → strict D → strict (F * D * F)

theorem sandwich_strict : sandwich_strict_stmt := by
  intro U _ _ F D hf hs hd T _ X hx
  have nz : F*X ≠ 0 := by
    intro e
    apply hx
    rw [← Matrix.nonsing_inv_mul_cancel_left F X (strict_det hf), e, Matrix.mul_zero]
  have h := hd _ nz
  rw [quad_comp D F X, show quad D F = F*D*F by
    rw [quad, show Fᵀ = F from hs, Matrix.mul_assoc]] at h
  exact h

def sandwich_symmetric_stmt : Prop :=
  ∀ {U : Type} [Fintype U] {F D : Matrix U U ℝ},
    symmetric F → symmetric D → symmetric (F*D*F)

theorem sandwich_symmetric : sandwich_symmetric_stmt := by
  intro U _ F D h e
  rw [symmetric, transpose_mul, transpose_mul, show Fᵀ = F from h, show Dᵀ = D from e,
    Matrix.mul_assoc]

def alignment_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {F : Matrix U U ℝ}, strict F →
    ∀ (D : Matrix U U ℝ) (c : ℝ), F*D*F = c • (1 : Matrix U U ℝ) ↔ D = c • (F*F)⁻¹

theorem alignment : alignment_stmt := by
  intro U _ _ F h D c
  have hi := strict_det h
  constructor
  · intro he
    have a := congrArg (fun Q : Matrix U U ℝ => F⁻¹*Q*F⁻¹) he
    dsimp only at a
    rw [Matrix.mul_assoc F D F, nonsing_inv_mul_cancel_left _ _ hi,
      Matrix.mul_assoc, mul_nonsing_inv F hi, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul] at a
    rw [Matrix.mul_inv_rev]
    exact a
  · intro he
    rw [he, Matrix.mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc F, mul_nonsing_inv F hi, Matrix.one_mul,
      nonsing_inv_mul F hi]

def physicalCost {U : Type} [Fintype U] [DecidableEq U] (c : ℝ) (H D : Matrix U U ℝ) :=
  trace (H * D) + c^2 * trace (H⁻¹ * D⁻¹)

def physical_cost_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (F D : Matrix U U ℝ) (c : ℝ),
    physicalCost c (F*F) D = designCost c (F*D*F)

theorem physical_cost : physical_cost_stmt := by
  intro U _ _ F D c
  rw [physicalCost, designCost, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, trace_mul_cycle F D F, ← Matrix.mul_assoc F⁻¹ D⁻¹,
    trace_mul_cycle F⁻¹ D⁻¹ F⁻¹]

def efficient_design_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {F D : Matrix U U ℝ},
    strict F → symmetric F → strict D → symmetric D → ∀ c : ℝ,
    2 * Fintype.card U * c ≤ physicalCost c (F*F) D ∧
      (physicalCost c (F*F) D = 2 * Fintype.card U * c ↔ D = c • (F*F)⁻¹)

theorem efficient_design : efficient_design_stmt := by
  intro U _ _ F D hf af hd ad c
  rw [physical_cost F D c, ← alignment hf D c]
  exact optimal_metric (sandwich_symmetric af ad) (sandwich_strict hf af hd) c

def pos_trace_stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {H : Matrix S S ℝ},
    strict H → 0 < trace H

theorem pos_trace : pos_trace_stmt := by
  intro S _ _ _ H h
  have aux := h (1 : Matrix S S ℝ) one_ne_zero
  simpa [quad] using aux

def scalar_inverse_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {H : Matrix U U ℝ},
    strict H → ∀ b : ℝ, 0 < b → (b • H)⁻¹ = b⁻¹ • H⁻¹

theorem scalar_inverse : scalar_inverse_stmt := by
  intro U _ _ H h b hb
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (strict_det h), inv_smul_smul₀ hb.ne']

def spherical_cost_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Matrix U U ℝ)
    (b : ℝ), 0 < b → physicalCost 1 H (b • (1 : Matrix U U ℝ)) =
      trace H * b + trace H⁻¹ / b

theorem spherical_cost : spherical_cost_stmt := by
  intro U _ _ H b hb
  rw [physicalCost, scalar_inverse strict_id b hb, inv_one, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, trace_smul, trace_smul]
  simp only [smul_eq_mul]
  ring

def scalar_balance_stmt : Prop :=
  ∀ a b t : ℝ, 0 < a → 0 < b → 0 < t →
    a*t + b/t - 2*Real.sqrt (a*b) = (Real.sqrt a * t - Real.sqrt b)^2 / t

theorem scalar_balance : scalar_balance_stmt := by
  intro a b t ha hb ht
  rw [Real.sqrt_mul ha.le, sub_sq, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  field_simp
  ring

def spherical_value_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] {H : Matrix U U ℝ},
    strict H → symmetric H →
    IsLeast {x : ℝ | ∃ t : ℝ, 0 < t ∧ x = physicalCost 1 H (t • (1 : Matrix U U ℝ))}
      (2*Real.sqrt (trace H * trace H⁻¹))

theorem spherical_value : spherical_value_stmt := by
  intro U _ _ _ H hp ha
  have h := pos_trace hp
  have g := pos_trace (inverse_strict ha hp)
  constructor
  · let t := Real.sqrt (trace H⁻¹) / Real.sqrt (trace H)
    have ht : 0 < t := div_pos (Real.sqrt_pos.mpr g) (Real.sqrt_pos.mpr h)
    refine ⟨t, ht, ?_⟩
    rw [spherical_cost H t ht, eq_comm, ← sub_eq_zero, scalar_balance _ _ _ h g ht,
      show Real.sqrt (trace H)*t = Real.sqrt (trace H⁻¹) from
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne']
    simp
  · rintro _ ⟨t, ht, rfl⟩
    rw [spherical_cost H t ht, ← sub_nonneg, scalar_balance _ _ _ h g ht]
    exact div_nonneg (sq_nonneg _) ht.le

def scaled_ray_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {H : Matrix U U ℝ},
    strict H → ∀ b : ℝ, 0 < b →
    physicalCost 1 H (b • (1 : Matrix U U ℝ)) = designCost 1 (b • H)

theorem scaled_ray : scaled_ray_stmt := by
  intro U _ _ H hp b hb
  rw [spherical_cost H b hb, designCost, scalar_inverse hp b hb, trace_smul, trace_smul]
  simp only [smul_eq_mul]
  ring

def spherical_equality_stmt : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] {H : Matrix U U ℝ},
    strict H → symmetric H →
    (Fintype.card U : ℝ) ≤ Real.sqrt (trace H * trace H⁻¹) ∧
    (Real.sqrt (trace H * trace H⁻¹) = Fintype.card U ↔
      ∃ a : ℝ, 0 < a ∧ H = a • (1 : Matrix U U ℝ))

theorem spherical_equality : spherical_equality_stmt := by
  intro U _ _ _ H hp ha
  obtain ⟨⟨t, ht, eq⟩, least⟩ := spherical_value hp ha
  rw [scaled_ray hp t ht] at eq
  have hs (u : ℝ) : symmetric (u • H) := by
    rw [symmetric, transpose_smul, show Hᵀ = H from ha]
  obtain ⟨lb, char⟩ := optimal_metric (hs t) (strict_scale t ht hp) 1
  have lower : (Fintype.card U : ℝ) ≤ Real.sqrt (trace H * trace H⁻¹) := by linarith
  refine ⟨lower, ?_⟩
  constructor
  · intro h
    have e := char.mp (by linarith)
    rw [one_smul] at e
    exact ⟨t⁻¹, inv_pos.mpr ht, by rw [← e, inv_smul_smul₀ ht.ne']⟩
  · rintro ⟨u, hu, he⟩
    have e : u⁻¹ • H = (1 : Matrix U U ℝ) := by rw [he, inv_smul_smul₀ hu.ne']
    have up := least (show physicalCost 1 H (u⁻¹ • (1 : Matrix U U ℝ)) ∈
        {x : ℝ | ∃ b : ℝ, 0 < b ∧ x = physicalCost 1 H (b • (1 : Matrix U U ℝ))} from
      ⟨u⁻¹, inv_pos.mpr hu, rfl⟩)
    rw [scaled_ray hp _ (inv_pos.mpr hu),
      (optimal_metric (hs u⁻¹) (strict_scale u⁻¹ (inv_pos.mpr hu) hp) 1).2.mpr
        (by rw [one_smul]; exact e)] at up
    linarith

def floor_mode_stmt : Prop :=
  ∀ x f : ℝ, 0 < x → f ≤ x → max 1 f + 1/(max 1 f) ≤ x + 1/x

theorem floor_mode : floor_mode_stmt := by
  intro x f hx h
  rcases le_total f 1 with hf|hf
  · rw [max_eq_left hf, div_one]
    have hpos := div_nonneg (sq_nonneg (x-1)) hx.le
    rw [show (x-1)^2 / x = x + 1/x - 2 by field_simp; ring] at hpos
    linarith
  · have h₀ := lt_of_lt_of_le zero_lt_one hf
    rw [max_eq_right hf]
    have h₁ : 0 ≤ (x-f)*(x*f-1)/(x*f) := by
      have : 1 ≤ x*f := one_le_mul_of_one_le_of_one_le (hf.trans h) hf
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr this)) (mul_pos hx h₀).le
    rw [show (x-f)*(x*f-1)/(x*f) = x+1/x - (f+1/f) by field_simp; ring] at h₁
    exact sub_nonneg.mp h₁

def floor_design_stmt : Prop :=
  ∀ {U : Type} [Fintype U] (f : U → ℝ),
    IsLeast {c : ℝ | ∃ x : U → ℝ, (∀ i, 0 < x i ∧ f i ≤ x i) ∧
       c = ∑ i, (x i + 1/x i)}
      (∑ i, (max 1 (f i) + 1/(max 1 (f i))))

theorem floor_design : floor_design_stmt := by
  intro U _ f
  constructor
  · exact ⟨fun i => max 1 (f i), fun i => ⟨zero_lt_one.trans_le (le_max_left _ _),
      le_max_right _ _⟩, rfl⟩
  · rintro _ ⟨x, h, rfl⟩
    exact sum_le_sum (fun i _ => floor_mode _ _ (h i).1 (h i).2)

/-! Moment arguments. Finite weights may in particular be used as a
cubature for a mean and covariance. No independence above second order
is used in these identities. -/

def average {Ω E : Type} [Fintype Ω] [AddCommMonoid E] [Module ℝ E]
    (w : Ω → ℝ) (Y : Ω → E) := ∑ i, w i • Y i

def avg_quad_stmt : Prop :=
  ∀ {Ω S T : Type} [Fintype Ω] [Fintype S] (w : Ω → ℝ) (D : Ω → Matrix S S ℝ)
    (C : Matrix S T ℝ),
    average w (fun i => quad (D i) C) = quad (average w D) C

theorem avg_quad : avg_quad_stmt := by
  intro Ω S T _ _ w D C
  simp only [quad, average, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

def avg_trace_stmt : Prop :=
  ∀ {Ω S : Type} [Fintype Ω] [Fintype S] (w : Ω → ℝ) (D : Ω → Matrix S S ℝ),
    average w (fun i => trace (D i)) = trace (average w D)

theorem avg_trace : avg_trace_stmt := by
  intro Ω S _ _ w D
  simp only [average, Matrix.trace_sum, trace_smul]

def energy_gram_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (X : Matrix S T ℝ),
    energy X = trace (Xᵀ * X)

theorem energy_gram : energy_gram_stmt := by
  intro S T _ _ X
  exact trace_mul_comm X Xᵀ

def column_gram_stmt : Prop :=
  ∀ {Ω S U : Type} [Fintype Ω] [Fintype S] [Fintype U] [DecidableEq S]
    (w : Ω → ℝ) (V : Ω → Matrix S U ℝ) (P : Matrix U U ℝ),
    (∀ i j k l, (∑ a, w a * (V a i k * V a j l)) = if i=j then P k l else 0) →
    average w (fun a => gram (V a)) = trace P • (1 : Matrix S S ℝ)

theorem column_gram : column_gram_stmt := by
  intro Ω S U _ _ _ _ w V P h
  ext i j
  simp only [average, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gram,
    Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  rw [sum_comm]
  by_cases e : i = j
  · subst j
    simp [h, Matrix.trace]
  · simp [h, e]

def rotation_variance_stmt : Prop :=
  ∀ {Ω S U T : Type} [Fintype Ω] [Fintype S] [Fintype U] [Fintype T]
    [DecidableEq S] (w : Ω → ℝ) (V : Ω → Matrix S U ℝ) (C : Matrix S T ℝ) (p : ℝ),
    average w (fun a => gram (V a)) = p • (1 : Matrix S S ℝ) →
    average w (fun a => energy ((V a)ᵀ * C)) = p * energy C

theorem rotation_variance : rotation_variance_stmt := by
  intro Ω S U T _ _ _ _ _ w V C p h
  have ht (a : Ω) : energy ((V a)ᵀ * C) = trace (quad (gram (V a)) C) := by
    rw [energy_gram, transpose_mul, transpose_transpose, gram, quad,
      Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [ht]
  rw [avg_trace w (fun i => quad (gram (V i)) C), avg_quad w (fun i => gram (V i)) C, h,
    quad, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    energy_gram C]

def avg_rotate_stmt : Prop :=
  ∀ {Ω S U T : Type} [Fintype Ω] [Fintype S]
    (w : Ω → ℝ) (V : Ω → Matrix S U ℝ) (C : Matrix S T ℝ),
    average w (fun i => (V i)ᵀ * C) = (average w V)ᵀ * C

theorem avg_rotate : avg_rotate_stmt := by
  intro Ω S U T _ _ w V C
  simp only [average, Matrix.transpose_sum, Matrix.sum_mul, transpose_smul, Matrix.smul_mul]

def avg_scalar_stmt : Prop :=
  ∀ {Ω E : Type} [Fintype Ω] [AddCommMonoid E] [Module ℝ E]
    (w : Ω → ℝ) (V : Ω → E) (c : ℝ),
    average w (fun i => c • V i) = c • average w V

theorem avg_scalar : avg_scalar_stmt := by
  intro Ω E _ _ _ w V c
  unfold average
  rw [Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

def avg_translation_stmt : Prop :=
  ∀ {Ω S T : Type} [Fintype Ω] [Fintype T]
    (w : Ω → ℝ) (V : Ω → Matrix S T ℝ) (D : Matrix S T ℝ),
    (∑ i, w i) = 1 → average w V = 0 →
    average w (fun i => gram (V i + D)) = average w (fun i => gram (V i)) + gram D

theorem avg_translation : avg_translation_stmt := by
  intro Ω S T _ _ w V D hw h
  have h₁ : (∑ i, w i • (V i * Dᵀ)) = 0 := by
    simpa only [average, Matrix.sum_mul, Matrix.smul_mul, Matrix.zero_mul] using
      congrArg (fun Q : Matrix S T ℝ => Q * Dᵀ) h
  have h₂ : (∑ i, w i • (D * (V i)ᵀ)) = 0 := by
    simpa only [average, Matrix.transpose_sum, Matrix.mul_sum, transpose_smul, Matrix.mul_smul,
      transpose_zero, Matrix.mul_zero] using congrArg (fun Q : Matrix S T ℝ => D * Qᵀ) h
  have hg (i : Ω) := gram_sum (V i) D
  simp only [average, hg, smul_add, sum_add_distrib, h₁, h₂, add_zero]
  rw [← Finset.sum_smul, hw, one_smul]

def centered_risk_stmt : Prop :=
  ∀ {Ω S T : Type} [Fintype Ω] [Fintype S] [Fintype T]
    (w : Ω → ℝ) (V : Ω → Matrix S T ℝ) (D : Matrix S T ℝ),
    (∑ i, w i) = 1 → average w V = 0 →
    average w (fun i => energy (V i + D)) = average w (fun i => energy (V i)) + energy D

theorem centered_risk : centered_risk_stmt := by
  intro Ω S T _ _ _ w V D hw h
  unfold energy
  rw [avg_trace w (fun i => gram (V i + D)), avg_trace w (fun i => gram (V i)),
    avg_translation _ _ _ hw h, trace_add]

def scaled_energy_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (c : ℝ) (V : Matrix S T ℝ),
    energy (c • V) = c^2 * energy V

theorem scaled_energy : scaled_energy_stmt := by
  intro S T _ _ c V
  rw [energy, gram, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, trace_smul, smul_eq_mul, pow_two]
  rfl

def target_moment_stmt : Prop :=
  ∀ {Ω S U T : Type} [Fintype Ω] [Fintype S] [Fintype U] [Fintype T]
    [DecidableEq S] (w : Ω → ℝ) (V : Ω → Matrix S U ℝ) (C : Matrix S T ℝ)
    (P : Matrix U U ℝ) (b : ℝ) (D : Matrix U T ℝ),
    (∑ a, w a) = 1 → average w V = 0 →
    (∀ i j k l, (∑ a, w a * (V a i k * V a j l)) = if i=j then P k l else 0) →
    average w (fun a => energy (b • ((V a)ᵀ * C) + D)) =
      energy D + b^2 * energy C * trace P

theorem target_moment : target_moment_stmt := by
  intro Ω S U T _ _ _ _ _ w V C P b D hw hv hp
  have hz : average w (fun a => b • ((V a)ᵀ * C)) = 0 := by
    rw [avg_scalar w (fun i => (V i)ᵀ*C) b, avg_rotate w V C, hv, transpose_zero,
      Matrix.zero_mul, smul_zero]
  rw [centered_risk w _ D hw hz]
  have hr := rotation_variance w V C _ (column_gram w V P hp)
  have he (a : Ω) : energy (b • ((V a)ᵀ*C)) = (b^2) • energy ((V a)ᵀ*C) :=
    scaled_energy b _
  simp only [he]
  rw [avg_scalar w (fun a => energy ((V a)ᵀ*C)) (b^2), hr, smul_eq_mul]
  ring

def momentLaw {Ω S U : Type} [Fintype Ω] [DecidableEq S] (w : Ω → ℝ)
    (V : Ω → Matrix S U ℝ) (P : Matrix U U ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧ average w V = 0 ∧
  ∀ i j k l, (∑ a, w a * (V a i k * V a j l)) = if i=j then P k l else 0

/-- Finite conditional second-moment identity. The scale b of the linearized
gain satisfies b² ‖C‖² = E. The normalized precision is A. -/
def normalized_risk_stmt : Prop :=
  ∀ {Ω S U T : Type} [Fintype Ω] [Fintype S] [Fintype U] [Fintype T]
    [DecidableEq S] [DecidableEq U] (w : Ω → ℝ) (V : Ω → Matrix S U ℝ)
    (C : Matrix S T ℝ) (A : Matrix U U ℝ) (E b : ℝ) (D : Matrix U T ℝ),
    strict A → 0 < E → b^2 * energy C = E → momentLaw w V (E • A)⁻¹ →
    average w (fun a => energy (b • ((V a)ᵀ * C) + D)) = energy D + trace A⁻¹

theorem normalized_risk : normalized_risk_stmt := by
  rintro Ω S U T _ _ _ _ _ _ w V C A E b D ha hE hb ⟨_, hw, hv, hp⟩
  rw [target_moment w V C _ b D hw hv hp, scalar_inverse ha E hE,
    trace_smul, smul_eq_mul, hb, mul_inv_cancel_left₀ hE.ne']

/-- An exact identity for total normalized cost at a fixed data realization.
The last term is the gap from isotropic precision in cost coordinates. -/
def information_balance_stmt : Prop :=
  ∀ {Ω S U T : Type} [Fintype Ω] [Fintype S] [Fintype U] [Fintype T]
    [DecidableEq S] [DecidableEq U] (w : Ω → ℝ) (V : Ω → Matrix S U ℝ)
    (C : Matrix S T ℝ) (A R : Matrix U U ℝ) (E b : ℝ) (D : Matrix U T ℝ),
    symmetric A → strict A → 0 < E → b^2 * energy C = E → momentLaw w V (E • A)⁻¹ →
    trace R + average w (fun a => energy (b • ((V a)ᵀ * C) + D)) =
      2 * Fintype.card U + energy D + trace (quad A⁻¹ (A-1)) - trace (A-R)

theorem information_balance : information_balance_stmt := by
  intro Ω S U T _ _ _ _ _ _ w V C A R E b D hs ha he hb hl
  rw [normalized_risk w V C A E b D ha he hb hl, trace_sub]
  have h := balance_remainder hs ha 1
  rw [one_smul, designCost, one_pow, one_mul, mul_one] at h
  linarith

/-! Explicit centered samples realizing the covariance assumptions.
A deterministic pair of signs for each state and factor column suffices. -/

def atoms {S U I : Type} [DecidableEq S] (R : Matrix U I ℝ) (q : ℝ)
    (a : S × I × Bool) : Matrix S U ℝ :=
  Matrix.of fun i k => if i = a.1 then (if a.2.2 then q else -q) * R k a.2.1 else 0

def atoms_centered_stmt : Prop :=
  ∀ {S U I : Type} [Fintype S] [Fintype I] [DecidableEq S]
    (R : Matrix U I ℝ) (q w : ℝ),
    average (fun _ : S × I × Bool => w) (atoms R q) = 0

theorem atoms_centered : atoms_centered_stmt := by
  intro S U I _ _ _ R q w
  ext i k
  simp only [average, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fintype.sum_bool, atoms, Matrix.of_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro l _
  by_cases h : i = j <;> simp [h]

def atoms_covariance_stmt : Prop :=
  ∀ {S U I : Type} [Fintype S] [Fintype I] [DecidableEq S]
    (R : Matrix U I ℝ) (q w : ℝ), 2*w*q^2 = 1 →
    ∀ (i j : S) (k l : U),
    (∑ a : S × I × Bool, w * (atoms R q a i k * atoms R q a j l)) =
      if i=j then gram R k l else 0

theorem atoms_covariance : atoms_covariance_stmt := by
  intro S U I _ _ _ R q w hw i j k l
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · by_cases h : i = j
    · subst j
      rw [if_pos rfl, gram, Matrix.mul_apply, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro b _
      simp only [Fintype.sum_bool, atoms, Matrix.of_apply, if_true, Bool.false_eq_true,
        if_false, transpose_apply]
      linear_combination (R k b * R l b) * hw
    · simp [atoms, h, Ne.symm h]
  · intro a _ h
    simp [atoms, Ne.symm h]
  · exact fun h => False.elim (h (mem_univ _))

def covariance_witness_stmt : Prop :=
  ∀ {S U I : Type} [Fintype S] [Fintype I] [DecidableEq S] [Nonempty S] [Nonempty I]
    (R : Matrix U I ℝ), ∃ (w : S × I × Bool → ℝ) (V : S × I × Bool → Matrix S U ℝ),
      momentLaw w V (gram R)

theorem covariance_witness : covariance_witness_stmt := by
  intro S U I _ _ _ _ _ R
  let n : ℝ := (Fintype.card S : ℝ) * Fintype.card I
  have hn : 0 < n := by unfold n; positivity
  let q := Real.sqrt n
  let w := (2*n)⁻¹
  refine ⟨fun _ => w, atoms R q, fun _ => ?_, ?_, atoms_centered R q w,
    atoms_covariance R q w ?_⟩
  · unfold w
    positivity
  · rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    rw [← _root_.mul_assoc (Fintype.card S : ℝ)]
    change n * 2 * (2*n)⁻¹ = 1
    field_simp
  · rw [show q^2 = n from Real.sq_sqrt hn.le]
    unfold w
    field_simp

def sharp_moment_cost_stmt : Prop :=
  ∀ {Ω S U T : Type} [Fintype Ω] [Fintype S] [Fintype U] [Fintype T]
    [DecidableEq S] [DecidableEq U] (w : Ω → ℝ) (V : Ω → Matrix S U ℝ)
    (C : Matrix S T ℝ) (A : Matrix U U ℝ) (E b : ℝ) (D : Matrix U T ℝ),
    symmetric A → strict A → 0 < E → b^2 * energy C = E → momentLaw w V (E • A)⁻¹ →
    let cost := trace A + average w (fun a => energy (b • ((V a)ᵀ * C) + D))
    2 * Fintype.card U ≤ cost ∧
      (cost = 2 * Fintype.card U ↔ A = 1 ∧ D = 0)

theorem sharp_moment_cost : sharp_moment_cost_stmt := by
  intro Ω S U T _ _ _ _ _ _ w V C A E b D hs ha he hb hl
  dsimp only
  rw [normalized_risk w V C A E b D ha he hb hl]
  have h := optimal_metric hs ha 1
  simp only [designCost, one_pow, one_mul, mul_one, one_smul] at h
  have hp := energy_nonneg D
  obtain ⟨low, eq⟩ := h
  refine ⟨by linarith, ?_⟩
  constructor
  · intro e
    exact ⟨eq.mp (by linarith), (zero_energy D).mp (by linarith)⟩
  · rintro ⟨hA, hD⟩
    rw [(zero_energy D).mpr hD, zero_add]
    exact eq.mpr hA

def moment_attainment_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [Fintype T] [DecidableEq S] [DecidableEq U]
    [Nonempty S] [Nonempty U] (C : Matrix S T ℝ), C ≠ 0 →
    ∃ (w : S × U × Bool → ℝ) (V : S × U × Bool → Matrix S U ℝ) (b : ℝ),
      momentLaw w V 1 ∧ b^2 * energy C = 1 ∧
      trace (1 : Matrix U U ℝ) + average w (fun a => energy (b • ((V a)ᵀ*C))) =
      2 * Fintype.card U

theorem moment_attainment : moment_attainment_stmt := by
  intro S U T _ _ _ _ _ _ _ C hC
  obtain ⟨w, V, h⟩ := covariance_witness (S := S) (1 : Matrix U U ℝ)
  have hm : momentLaw w V 1 := by simpa [gram] using h
  have hc := lt_of_le_of_ne (energy_nonneg C) (Ne.symm (mt (zero_energy C).mp hC))
  let b := (Real.sqrt (energy C))⁻¹
  have hb : b^2 * energy C = 1 := by
    unfold b
    rw [inv_pow,
      Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  have hi : symmetric (1 : Matrix U U ℝ) := by simp [symmetric]
  have hl : momentLaw w V ((1 : ℝ) • (1 : Matrix U U ℝ))⁻¹ := by
    rw [one_smul, inv_one]
    exact hm
  refine ⟨w, V, b, hm, hb, ?_⟩
  have he := (sharp_moment_cost w V C 1 1 b 0 hi strict_id zero_lt_one hb hl).2.mpr
    ⟨rfl, rfl⟩
  simpa only [add_zero] using he

/-! Comparing a prefix fit and a joint fit. These two estimates also
cover a singular tail block, since they do not invert the tail Gram. -/

def sample_energy_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [Fintype T]
    (V : Matrix U T ℝ) (Z : Matrix S T ℝ)
    (K L : Matrix U S ℝ), normal (V*Zᵀ) (gram Z) K →
    energy (V-L*Z) = energy (V-K*Z) + energy ((L-K)*Z)

theorem sample_energy : sample_energy_stmt := by
  intro S U T _ _ _ V Z K L h
  unfold energy
  rw [sample_decomposition V Z K L h, trace_add]

def tail_cross_stmt : Prop :=
  ∀ {S U I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (X : Matrix S I ℝ) (V : Matrix U I ℝ) (Z : Matrix S J ℝ)
    (Y : Matrix U J ℝ) (K L : Matrix U S ℝ),
    normal (V*Xᵀ) (gram X) K →
    normal (V*Xᵀ+Y*Zᵀ) (gram X + gram Z) L →
    (Y-L*Z)*Zᵀ = (L-K)*gram X

theorem tail_cross : tail_cross_stmt := by
  intro S U I J _ _ _ X V Z Y K L h g
  unfold normal at h g
  rw [Matrix.mul_add] at g
  rw [Matrix.sub_mul, Matrix.mul_assoc L Z, ← show gram Z = Z*Zᵀ from rfl,
    Matrix.sub_mul, h]
  linear_combination (norm := abel) -g

def tail_product_stmt : Prop :=
  ∀ {S U I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (X : Matrix S I ℝ) (Z : Matrix S J ℝ)
    (R : Matrix U J ℝ) (D : Matrix U S ℝ),
    R*Zᵀ = D*gram X → R*(D*Z)ᵀ = gram (D*X)

theorem tail_product : tail_product_stmt := by
  intro S U I J _ _ _ X Z R D h
  rw [transpose_mul, ← Matrix.mul_assoc, h, gram, gram, transpose_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

def energy_sub_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U]
    (R B : Matrix U S ℝ) (t : ℝ),
    energy (R-t • B) = energy R + t^2*energy B - 2*t*trace (R*Bᵀ)

theorem energy_sub : energy_sub_stmt := by
  intro S U _ _ R B t
  have h : trace (B*Rᵀ) = trace (R*Bᵀ) := by
    rw [← trace_transpose (B*Rᵀ), transpose_mul, transpose_transpose]
  rw [energy, gram, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub R,
    Matrix.smul_mul, Matrix.mul_sub B, Matrix.mul_smul, Matrix.mul_smul, smul_sub,
    trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, trace_smul, h]
  simp only [smul_eq_mul, energy, gram]
  ring

def tail_bound_stmt : Prop :=
  ∀ {S U I J : Type} [Fintype S] [Fintype U] [Fintype I] [Fintype J]
    (X : Matrix S I ℝ) (Z : Matrix S J ℝ)
    (R : Matrix U J ℝ) (D : Matrix U S ℝ),
    R*Zᵀ = D*gram X → ∀ t : ℝ,
    2*t*energy (D*X) - t^2*energy (D*Z) ≤ energy R

theorem tail_bound : tail_bound_stmt := by
  intro S U I J _ _ _ _ X Z R D h t
  have pos := energy_nonneg (R-t • (D*Z))
  rw [energy_sub R (D*Z) t, tail_product X Z R D h] at pos
  change 0 ≤ energy R + t^2*energy (D*Z) - 2*t*energy (D*X) at pos
  linarith

def split_factor_stmt : Prop :=
  ∀ a u : ℝ, 0 < a → 0 < u →
    a*(a+u)/u = (1+2*(a/u))*a - (a/u)^2*u

theorem split_factor : split_factor_stmt := by
  intro a u _ hu
  field_simp
  ring

/-- Prefix energy bound using only a lower bound on the first Gram and
an upper bound on the second. The factor is sharp for scalar multiples
of the identity and noiseless blockwise linear laws. -/
def prefix_penalty_stmt : Prop :=
  ∀ {S U I J : Type} [Fintype S] [Fintype U] [Fintype I] [Fintype J]
    (X : Matrix S I ℝ) (V : Matrix U I ℝ) (Z : Matrix S J ℝ)
    (Y : Matrix U J ℝ) (K L : Matrix U S ℝ) (a u : ℝ),
    0 < a → 0 < u →
    (∀ D : Matrix U S ℝ, a * energy D ≤ energy (D * X)) →
    (∀ D : Matrix U S ℝ, energy (D * Z) ≤ u * energy D) →
    normal (V*Xᵀ) (gram X) K →
    normal (V*Xᵀ+Y*Zᵀ) (gram X + gram Z) L →
    energy (V-K*X) + a*(a+u)/u * energy (L-K) ≤
      energy (V-L*X) + energy (Y-L*Z)

theorem prefix_penalty : prefix_penalty_stmt := by
  intro S U I J _ _ _ _ X V Z Y K L a u ha hu first second h g
  have ht := tail_bound X Z (Y-L*Z) (L-K) (tail_cross X V Z Y K L h g) (a/u)
  have h₁ := mul_le_mul_of_nonneg_left (first (L-K)) (show 0 ≤ 1 + 2*(a/u) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (second (L-K)) (sq_nonneg (a/u))
  rw [sample_energy V X K L h, split_factor a u ha hu]
  linarith only [ht, h₁, h₂]

def prefix_residual_stmt : Prop :=
  ∀ {S U I J : Type} [Fintype S] [Fintype U] [Fintype I] [Fintype J]
    (X : Matrix S I ℝ) (V : Matrix U I ℝ) (Z : Matrix S J ℝ)
    (Y : Matrix U J ℝ) (K L : Matrix U S ℝ),
    normal (V*Xᵀ+Y*Zᵀ) (gram X + gram Z) L →
    energy (V-K*X) + energy (Y-K*Z) =
      energy (V-L*X) + energy (Y-L*Z) + energy ((K-L)*X) + energy ((K-L)*Z)

theorem prefix_residual : prefix_residual_stmt := by
  intro S U I J _ _ _ _ X V Z Y K L g
  have q (A : Matrix U S ℝ) :
      gram (V-A*X) + gram (Y-A*Z) =
      gram V + gram Y - L * (V*Xᵀ + Y*Zᵀ)ᵀ +
        gram ((A-L)*X) + gram ((A-L)*Z) := by
    have hs : symmetric (gram X + gram Z) := by
      rw [symmetric, transpose_add, show (gram X)ᵀ = gram X from gram_symmetric _,
        show (gram Z)ᵀ = gram Z from gram_symmetric _]
    have e := schur_excess (gram V + gram Y) _ _ L A hs g
    have b := ridge_identity V X 0 A
    have c := ridge_identity Y Z 0 A
    rw [zero_add, Matrix.mul_zero, Matrix.zero_mul, add_zero] at b c
    rw [← b, ← c, gram_under X (A-L), gram_under Z (A-L)]
    simp only [loss, quad, transpose_add, transpose_transpose, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc] at e ⊢
    linear_combination (norm := abel) e
  have he := q L
  simp only [sub_self, Matrix.zero_mul, show gram (0 : Matrix U I ℝ) = 0 by simp [gram],
    show gram (0 : Matrix U J ℝ) = 0 by simp [gram], add_zero] at he
  have final := q K
  rw [← he] at final
  simpa only [energy, trace_add] using congrArg Matrix.trace final

def reciprocal_chain_stmt : Prop :=
  ∀ (P : ℝ → Prop), P 1 →
    (∀ s b : ℝ, 0 < s → s < b → b ≤ 1 → 1 < s*b/(b-s) → P b → P s) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → P t

theorem reciprocal_chain : reciprocal_chain_stmt := by
  intro P init step t ht hu
  rcases hu.eq_or_lt with h|h
  · rw [h]; exact init
  have hd : 0 < 1/t - 1 := sub_pos.mpr ((one_lt_div ht).mpr h)
  obtain ⟨n, hn⟩ := exists_nat_gt (1/t - 1)
  have hn0 : (0:ℝ) < n := hd.trans hn
  let δ := (1/t - 1)/n
  have hd0 : 0 < δ := div_pos hd hn0
  have hd1 : δ < 1 := (div_lt_one hn0).mpr hn
  have go (i : ℕ) : P (1/(1+i*δ)) := by
    induction i with
    | zero => simpa using init
    | succ j ih =>
      push_cast
      have h₀ : 0 < 1 + (j:ℝ)*δ := by positivity
      have h₁ : 1+(j:ℝ)*δ < 1+((j:ℝ)+1)*δ := by linarith
      have h₂ := one_div_lt_one_div_of_lt h₀ h₁
      apply step _ _ (one_div_pos.mpr (h₀.trans h₁)) h₂ _ _ ih
      · rw [div_le_iff₀ h₀]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hd0.le]
      · rw [one_lt_div (sub_pos.mpr h₂)]
        have h₃ := h₀.trans h₁
        field_simp
        linarith
  have he : 1/(1+(n:ℝ)*δ) = t := by
    rw [show (n:ℝ)*δ = 1/t - 1 from mul_div_cancel₀ _ hn0.ne', add_sub_cancel,
      one_div, one_div, inv_inv]
  rw [← he]
  exact go n

def squeeze_deficit_stmt : Prop :=
  ∀ (d e : ℕ → ℝ) (c : ℝ), 1 < c → Tendsto e atTop (𝓝 0) →
    (∀ᶠ n in atTop, -e n ≤ d n ∧ c*d n ≤ d n + e n) →
    Tendsto d atTop (𝓝 0)

theorem squeeze_deficit : squeeze_deficit_stmt := by
  intro d e c hc he h
  have h₁ : Tendsto (fun n => -e n) atTop (𝓝 0) := by simpa using he.neg
  have h₂ : Tendsto (fun n => e n/(c-1)) atTop (𝓝 0) := by
    simpa using he.div_const (c-1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · exact h.mono (fun _ h' => h'.1)
  · filter_upwards [h] with n hn
    change d n ≤ e n/(c-1)
    rw [le_div_iff₀ (sub_pos.mpr hc)]
    linarith [hn.2]

/-- Once the two-block risk comparison holds with a vanishing error,
asymptotic efficiency at the endpoint propagates to every fixed prefix. -/
def prefix_efficiency_stmt : Prop :=
  ∀ (d : ℝ → ℕ → ℝ), Tendsto (d 1) atTop (𝓝 0) →
    (∀ s b : ℝ, 0 < s → s < b → b ≤ 1 → Tendsto (d b) atTop (𝓝 0) →
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, -e n ≤ d s n ∧ s*b/(b-s) * d s n ≤ d s n + e n) →
    ∀ s : ℝ, 0 < s → s ≤ 1 → Tendsto (d s) atTop (𝓝 0)

theorem prefix_efficiency : prefix_efficiency_stmt := by
  intro d h endpt
  apply reciprocal_chain (fun s => Tendsto (d s) atTop (𝓝 0)) h
  intro s b hs hl hb hc ht
  obtain ⟨e, he, hbound⟩ := endpt s b hs hl hb ht
  exact squeeze_deficit (d s) e _ hc he hbound

/-! Matrix decision problems. The formulas use no inverse of the prior
covariance, so rank-deficient allocations are included. -/

def imageCov {S U : Type} [Fintype S] (P : Matrix S S ℝ) (G : Matrix U S ℝ) :=
  G*P*Gᵀ

def observationCov {S U : Type} [Fintype S] [DecidableEq U]
    (P : Matrix S S ℝ) (M : Matrix U S ℝ) :=
  (1 : Matrix U U ℝ) + imageCov P M

def post {S U : Type} [Fintype S] [Fintype U] [DecidableEq U]
    (P : Matrix S S ℝ) (M : Matrix U S ℝ) :=
  P - P*Mᵀ*(observationCov P M)⁻¹*M*P

def bayesFit {S U T : Type} [Fintype S] [Fintype U] [DecidableEq U]
    (P : Matrix S S ℝ) (M : Matrix U S ℝ) (G : Matrix T S ℝ) :=
  G*P*Mᵀ*(observationCov P M)⁻¹

def image_quad_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] (P : Matrix S S ℝ) (G : Matrix U S ℝ),
    imageCov P G = quad P Gᵀ

theorem image_quad : image_quad_stmt := by
  intro S U _ P G
  rw [imageCov, quad, transpose_transpose, Matrix.mul_assoc]

def image_nonnegative_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] {P : Matrix S S ℝ}, nonnegative P →
    ∀ G : Matrix U S ℝ, nonnegative (imageCov P G)

theorem image_nonnegative : image_nonnegative_stmt := by
  intro S U _ _ P h G T _ X
  rw [image_quad P G, ← quad_comp P Gᵀ X]
  exact h _

def observation_strict_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] [DecidableEq U]
    {P : Matrix S S ℝ}, nonnegative P →
    ∀ M : Matrix U S ℝ, strict (observationCov P M)

theorem observation_strict : observation_strict_stmt := by
  intro S U _ _ _ P h M
  exact strict_add strict_id (image_nonnegative h M)

def image_symmetric_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] {P : Matrix S S ℝ}, symmetric P →
    ∀ G : Matrix U S ℝ, symmetric (imageCov P G)

theorem image_symmetric : image_symmetric_stmt := by
  intro S U _ P h G
  rw [symmetric, imageCov, transpose_mul, transpose_mul, transpose_transpose,
    show Pᵀ = P from h, Matrix.mul_assoc]

def observation_symmetric_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq U] {P : Matrix S S ℝ}, symmetric P →
    ∀ M : Matrix U S ℝ, symmetric (observationCov P M)

theorem observation_symmetric : observation_symmetric_stmt := by
  intro S U _ _ P h M
  rw [symmetric, observationCov, transpose_add, transpose_one,
    show (imageCov P M)ᵀ = _ from image_symmetric h M]

def bias_noise_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [DecidableEq U] {P : Matrix S S ℝ},
    symmetric P → ∀ (M : Matrix U S ℝ) (G : Matrix T S ℝ) (L : Matrix T U ℝ),
    imageCov P (G-L*M) + gram L =
      loss (imageCov P G) (G*P*Mᵀ) (observationCov P M) L

theorem bias_noise : bias_noise_stmt := by
  intro S U T _ _ _ P h M G L
  unfold symmetric at h
  simp only [observationCov, imageCov, gram, loss, transpose_sub, transpose_mul, h,
    transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  abel

def bayes_decomposition_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [DecidableEq U] {P : Matrix S S ℝ},
    symmetric P → nonnegative P →
    ∀ (M : Matrix U S ℝ) (G : Matrix T S ℝ) (L : Matrix T U ℝ),
    imageCov P (G-L*M) + gram L = imageCov (post P M) G +
      imageCov (observationCov P M) (L-bayesFit P M G)

theorem bayes_decomposition : bayes_decomposition_stmt := by
  intro S U T _ _ _ P h hp M G L
  have e : normal (G*P*Mᵀ) (observationCov P M) (bayesFit P M G) :=
    normal_inverse _ _ (strict_det (observation_strict hp M))
  rw [bias_noise h M G L, schur_excess _ _ _ _ _ (observation_symmetric h M) e]
  unfold symmetric at h
  simp only [post, imageCov, bayesFit, transpose_mul, transpose_transpose, h,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

def linear_fit_value_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [Fintype T] [DecidableEq U]
    {P : Matrix S S ℝ}, symmetric P → nonnegative P →
    ∀ (M : Matrix U S ℝ) (G : Matrix T S ℝ),
    IsLeast (Set.range (fun L : Matrix T U ℝ =>
      trace (imageCov P (G-L*M)) + energy L)) (trace (imageCov (post P M) G))

theorem linear_fit_value : linear_fit_value_stmt := by
  intro S U T _ _ _ _ P h hp M G
  constructor
  · refine ⟨bayesFit P M G, ?_⟩
    dsimp only
    rw [energy, ← trace_add, bayes_decomposition h hp M G _, sub_self]
    simp [imageCov]
  · rintro _ ⟨L, rfl⟩
    dsimp only
    rw [energy, ← trace_add, bayes_decomposition h hp M G _, trace_add,
      image_quad (observationCov P M) (L-bayesFit P M G)]
    exact le_add_of_nonneg_right (strict_nonneg (observation_strict hp M) _)

def linear_fit_unique_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [Fintype T] [DecidableEq U]
    {P : Matrix S S ℝ}, symmetric P → nonnegative P →
    ∀ (M : Matrix U S ℝ) (G : Matrix T S ℝ) (L : Matrix T U ℝ),
    trace (imageCov P (G-L*M)) + energy L = trace (imageCov (post P M) G) ↔
      L = bayesFit P M G

theorem linear_fit_unique : linear_fit_unique_stmt := by
  intro S U T _ _ _ _ P h hp M G L
  rw [energy, ← trace_add, bayes_decomposition h hp M G L, trace_add,
    image_quad (observationCov P M) (L-bayesFit P M G)]
  constructor
  · intro e
    by_contra hn
    have hne : (L - bayesFit P M G)ᵀ ≠ 0 := by
      intro bad
      have he := congrArg Matrix.transpose bad
      rw [transpose_transpose, transpose_zero] at he
      exact hn (sub_eq_zero.mp he)
    have hpos := observation_strict hp M _ hne
    exact (ne_of_gt (lt_add_of_pos_right _ hpos)) e
  · rintro rfl
    simp [quad]

def posterior_nonneg_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] [DecidableEq U]
    {P : Matrix S S ℝ}, symmetric P → nonnegative P →
    ∀ M : Matrix U S ℝ, nonnegative (post P M)

theorem posterior_nonneg : posterior_nonneg_stmt := by
  intro S U _ _ _ P h hp M T _ L
  let B := bayesFit P M Lᵀ
  have he := (linear_fit_unique h hp M Lᵀ B).mpr rfl
  rw [image_quad (post P M) Lᵀ, transpose_transpose] at he
  rw [← he, image_quad P _]
  exact add_nonneg (hp _) (energy_nonneg B)

/-! The information inequality. Columns can absorb the square roots of
the outcome weights. X holds score columns and Y contains error columns.
The cross moment F is supplied by integration by parts in the paper. -/

def score_remainder_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (X : Matrix S T ℝ) (Y : Matrix U T ℝ) (F : Matrix U S ℝ),
    strict (gram X) → Y * Xᵀ = F →
    gram Y = imageCov (gram X)⁻¹ F + gram (Y - F*(gram X)⁻¹*X)

theorem score_remainder : score_remainder_stmt := by
  intro S U T _ _ _ X Y F hp he
  have hr := ridge_identity Y X 0 (F*(gram X)⁻¹)
  rw [he, zero_add, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    schur_excess _ _ _ _ _ (gram_symmetric X)
      (normal_inverse F (gram X) (strict_det hp)), sub_self, Matrix.zero_mul,
    Matrix.zero_mul, add_zero] at hr
  rw [imageCov, ← hr]
  abel

def score_risk_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [Fintype T] [DecidableEq S]
    (X : Matrix S T ℝ) (Y : Matrix U T ℝ) (F : Matrix U S ℝ),
    strict (gram X) → Y * Xᵀ = F →
    trace (imageCov (gram X)⁻¹ F) ≤ energy Y ∧
      (trace (imageCov (gram X)⁻¹ F) = energy Y ↔ Y = F*(gram X)⁻¹*X)

theorem score_risk : score_risk_stmt := by
  intro S U T _ _ _ _ X Y F hp he
  rw [energy, score_remainder X Y F hp he, trace_add]
  constructor
  · exact le_add_of_nonneg_right (energy_nonneg _)
  · rw [eq_comm, add_eq_left, ← sub_eq_zero (a := Y)]
    exact zero_energy _

def inv_variation_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ},
    symmetric A → strict A → ∀ F K : Matrix U S ℝ,
    imageCov A⁻¹ F - (K*Fᵀ + F*Kᵀ - imageCov A K) =
      imageCov A (K-F*A⁻¹)

theorem inv_variation : inv_variation_stmt := by
  intro S U _ _ A hs hp F K
  have e := schur_excess (0 : Matrix U U ℝ) F A _ K hs (normal_inverse F A (strict_det hp))
  unfold loss at e
  unfold imageCov
  linear_combination (norm := abel) e

def inv_order_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] [DecidableEq S] {A B : Matrix S S ℝ},
    symmetric A → strict A → symmetric B → strict B → nonnegative (B-A) →
    ∀ F : Matrix U S ℝ, trace (imageCov B⁻¹ F) ≤ trace (imageCov A⁻¹ F)

theorem inv_order : inv_order_stmt := by
  intro S U _ _ _ A B ha pa hb pb hp F
  let K := F * B⁻¹
  have h₁ := inv_variation ha pa F K
  have h₂ := inv_variation hb pb F K
  rw [show K - F*B⁻¹ = 0 by exact sub_self _, show imageCov B (0 : Matrix U S ℝ) = 0 by
    simp [imageCov]] at h₂
  have e : imageCov A⁻¹ F - imageCov B⁻¹ F =
      imageCov A (K - F*A⁻¹) + imageCov (B-A) K := by
    rw [show imageCov (B-A) K = imageCov B K - imageCov A K by
      simp only [imageCov, Matrix.mul_sub, Matrix.sub_mul]]
    linear_combination (norm := abel) h₁ - h₂
  rw [← sub_nonneg, ← trace_sub, e, trace_add, image_quad A (K-F*A⁻¹), image_quad (B-A) K]
  exact add_nonneg (strict_nonneg pa _) (hp _)

def weak_scale_stmt : Prop :=
  ∀ {S : Type} [Fintype S] {A : Matrix S S ℝ} (z : ℝ), 0 ≤ z →
    nonnegative A → nonnegative (z • A)

theorem weak_scale : weak_scale_stmt := by
  intro S _ A z hz ha T _ X
  rw [quad, Matrix.smul_mul, Matrix.mul_smul, trace_smul]
  exact mul_nonneg hz (ha X)

def scaled_information_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] [DecidableEq S] {P J : Matrix S S ℝ},
    symmetric P → strict P → symmetric J → nonnegative J →
    ∀ (a : ℝ), 1 ≤ a → ∀ G : Matrix U S ℝ,
    trace (imageCov (P+J)⁻¹ G) / a ≤ trace (imageCov (a • P+J)⁻¹ G)

theorem scaled_information : scaled_information_stmt := by
  intro S U _ _ _ P J ps pp js jp a ha G
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h₁ : symmetric (a • P + J) := by
    rw [symmetric, transpose_add, transpose_smul, show Pᵀ = P from ps, show Jᵀ = J from js]
  have h₂ : symmetric (a • (P+J)) := by
    rw [symmetric, transpose_smul, transpose_add, show Pᵀ = P from ps, show Jᵀ = J from js]
  have h₃ : nonnegative (a • (P+J) - (a • P + J)) := by
    rw [show a • (P+J) - (a • P + J) = (a-1) • J by
      rw [smul_add, sub_smul, one_smul]; abel]
    exact weak_scale _ (sub_nonneg.mpr ha) jp
  have h := inv_order h₁ (strict_add (strict_scale a ha₀ pp) jp) h₂
    (strict_scale a ha₀ (strict_add pp jp)) h₃ G
  rw [scalar_inverse (strict_add pp jp) a ha₀] at h
  unfold imageCov at h ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    _root_.mul_comm a⁻¹, ← div_eq_mul_inv] at h
  exact h

def target_scale_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] (P : Matrix S S ℝ)
    (G : Matrix U S ℝ) (c : ℝ),
    trace (imageCov P (c • G)) = c^2 * trace (imageCov P G)

theorem target_scale : target_scale_stmt := by
  intro S U _ _ P G c
  rw [imageCov, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, pow_two]
  rfl

/-- Prior and score coordinates may be restricted to the support of a
singular allocation. The lower comparison G uses the unshrunk target. -/
def design_lower_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [Fintype T] [DecidableEq S]
    {P J : Matrix S S ℝ}, symmetric P → strict P → symmetric J → nonnegative J →
    ∀ (X : Matrix S T ℝ) (Y : Matrix U T ℝ) (G : Matrix U S ℝ)
      (a c price : ℝ), 1 ≤ a → c^2 ≤ a → 0 ≤ price →
    gram X = a • P + J → Y*Xᵀ = c • G →
    c^2/a * (price + trace (imageCov (P+J)⁻¹ G)) ≤ price + energy Y

theorem design_lower : design_lower_stmt := by
  intro S U T _ _ _ _ P J ps pp js jp X Y G a c price ha hc hp hx hy
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hs : strict (gram X) := by
    rw [hx]
    exact strict_add (strict_scale a ha₀ pp) jp
  have he := (score_risk X Y (c • G) hs hy).1
  rw [hx, target_scale] at he
  have h := mul_le_mul_of_nonneg_left (scaled_information ps pp js jp a ha G) (sq_nonneg c)
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_one ha₀).mpr hc) hp
  rw [mul_add, div_mul_eq_mul_div, div_mul_eq_mul_div]
  rw [div_mul_eq_mul_div, one_mul] at h₁
  rw [← mul_div_assoc] at h
  exact add_le_add h₁ (h.trans he)

/-! Static cost at the zero-transition center. -/

def sign_means_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B D : Matrix S U ℝ) (K : Matrix U S ℝ)
    (X : Matrix S T ℝ) (V : Matrix U T ℝ),
    (A-D*K)*X + (B+D)*V - ((A+D*K)*X + (B-D)*V) = (2:ℝ) • (D*(V-K*X))

theorem sign_means : sign_means_stmt := by
  intro S U T _ _ A B D K X V
  rw [two_smul]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

def sign_pair_stmt : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (J Y : Matrix S T ℝ),
    energy (J-Y) + energy (J+Y) = 2*energy J + 2*energy Y

theorem sign_pair : sign_pair_stmt := by
  intro S T _ _ J Y
  have hp := energy_sub J Y 1
  have hm := energy_sub J Y (-1)
  rw [one_smul] at hp
  rw [neg_one_smul, sub_neg_eq_add] at hm
  linarith

/-- The loss remains large for two different laws. No uniform bound on
the estimator is needed for this finite overlap version of the sign test. -/
def sign_overlap_stmt : Prop :=
  ∀ {Ω S T : Type} [Fintype Ω] [Fintype S] [Fintype T]
    (p q : Ω → ℝ) (J : Ω → Matrix S T ℝ) (Y : Matrix S T ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 →
    (1 - (∑ i, |p i - q i|)/2) * energy Y ≤
      ((∑ i, p i * energy (J i-Y)) + (∑ i, q i * energy (J i+Y)))/2

theorem sign_overlap : sign_overlap_stmt := by
  intro Ω S T _ _ _ p q J Y hp hq h₁ h₂
  have term (i : Ω) : (p i+q i-|p i-q i|) * energy Y ≤
      p i * energy (J i-Y) + q i * energy (J i+Y) := by
    rcases le_total (p i) (q i) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have e := congrArg (fun t : ℝ => p i*t) (sign_pair (J i) Y)
      dsimp only at e
      nlinarith only [e, mul_nonneg (hp i) (energy_nonneg (J i)),
        mul_nonneg (sub_nonneg.mpr h) (energy_nonneg (J i+Y))]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have e := congrArg (fun t : ℝ => q i*t) (sign_pair (J i) Y)
      dsimp only at e
      nlinarith only [e, mul_nonneg (hq i) (energy_nonneg (J i)),
        mul_nonneg (sub_nonneg.mpr h) (energy_nonneg (J i-Y))]
  have e := sum_le_sum (s := univ) (fun i _ => term i)
  rw [← Finset.sum_mul, sum_sub_distrib, sum_add_distrib, sum_add_distrib, h₁, h₂] at e
  linarith

def shared_radius_stmt : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 →
    a*b ≤ 1/4 ∧ (a*b = 1/4 ↔ a = 1/2 ∧ b = 1/2)

theorem shared_radius : shared_radius_stmt := by
  intro a b ha hb hs
  have h : (a+b)^2 ≤ 1 := by nlinarith
  have he := sq_nonneg (a-b)
  refine ⟨by nlinarith, ?_⟩
  constructor
  · intro eq
    have heq : a-b = 0 := by nlinarith [sq_nonneg (a-b)]
    have hh : a = 1/2 := by nlinarith [sq_nonneg (a-1/2)]
    exact ⟨hh, by linarith⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

def bilinear_fraction_stmt : Prop :=
  ∀ {S U I J : Type} [Fintype S] [Fintype U] [Fintype I] [Fintype J]
    (G : Matrix S I ℝ → Matrix U J ℝ → ℝ) (b : ℝ),
    0 ≤ b → (∀ A B, G A B ≤ b * energy A * energy B) →
    (∃ A B, energy A = 1/2 ∧ energy B = 1/2 ∧ G A B = b * energy A * energy B) →
    IsGreatest {y | ∃ A B, energy A + energy B ≤ 1 ∧ y = G A B} (b/4)

theorem bilinear_fraction : bilinear_fraction_stmt := by
  rintro S U I J _ _ _ _ G b hb h ⟨A,B,ha,hb',eq⟩
  constructor
  · exact ⟨A,B, by rw [ha,hb']; norm_num, by rw [eq,ha,hb'];ring⟩
  · rintro y ⟨X,Y,e,rfl⟩
    have l := (shared_radius _ _ (energy_nonneg X) (energy_nonneg Y) e).1
    refine (h X Y).trans ?_
    linarith only [mul_le_mul_of_nonneg_left l hb]

/-- Obtain the factor from an arbitrary separately quadratic objective on
two matrix spaces. Only the optimum on separate unit spheres is supplied. -/
def unit_to_ball_stmt : Prop :=
  ∀ {S U I J : Type} [Fintype S] [Fintype U] [Fintype I] [Fintype J]
    (G : Matrix S I ℝ → Matrix U J ℝ → ℝ) (b : ℝ),
    0 ≤ b →
    (∀ (x y : ℝ) A B, G (x • A) (y • B) = x^2 * y^2 * G A B) →
    IsGreatest {z | ∃ A B, energy A = 1 ∧ energy B = 1 ∧ z = G A B} b →
    IsGreatest {z | ∃ A B, energy A + energy B ≤ 1 ∧ z = G A B} (b/4)

theorem unit_to_ball : unit_to_ball_stmt := by
  intro S U I J _ _ _ _ G b hb law unit
  apply bilinear_fraction G b hb
  · intro A B
    rcases (energy_nonneg A).eq_or_lt with h|h
    · have he := law 0 1 A B
      have ha := (zero_energy A).mp h.symm
      subst A
      rw [← h, show G 0 B = 0 by simpa using he]
      simp
    rcases (energy_nonneg B).eq_or_lt with e|e
    · have he := law 1 0 A B
      have hB := (zero_energy B).mp e.symm
      subst B
      rw [← e, show G A 0 = 0 by simpa using he]
      simp
    let x := (Real.sqrt (energy A))⁻¹
    let y := (Real.sqrt (energy B))⁻¹
    have h₁ : x^2 = (energy A)⁻¹ := by
      unfold x
      rw [inv_pow, Real.sq_sqrt h.le]
    have h₂ : y^2 = (energy B)⁻¹ := by
      unfold y
      rw [inv_pow, Real.sq_sqrt e.le]
    have ha : energy (x • A) = 1 := by
      rw [scaled_energy x A, h₁, inv_mul_cancel₀ h.ne']
    have he : energy (y • B) = 1 := by
      rw [scaled_energy y B, h₂, inv_mul_cancel₀ e.ne']
    have val : G (x • A) (y • B) ≤ b := unit.2 ⟨_, _, ha, he, rfl⟩
    rw [law, h₁, h₂] at val
    field_simp at val
    nlinarith only [val]
  · obtain ⟨A,B,h,e,hi⟩ := unit.1
    let t := Real.sqrt (1/2)
    have ht : t^2 = 1/2 := Real.sq_sqrt (by norm_num)
    have ha : energy (t • A) = 1/2 := by rw [scaled_energy t A, h, ht, mul_one]
    have he : energy (t • B) = 1/2 := by rw [scaled_energy t B, e, ht, mul_one]
    exact ⟨_, _, ha, he, by rw [law, ht, ← hi, ha, he]; ring⟩

def hidden_scale_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] (L : Matrix U U ℝ)
    (M N : Matrix S S ℝ) (x y : ℝ) (A : Matrix S S ℝ) (B : Matrix S U ℝ),
    energy (L * (y • B)ᵀ * M * (x • A) * N) =
      x^2 * y^2 * energy (L * Bᵀ * M * A * N)

theorem hidden_scale : hidden_scale_stmt := by
  intro S U _ _ L M N x y A B
  simp only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [scaled_energy _ _, scaled_energy _ _]
  ring

def hidden_quarter_stmt : Prop :=
  ∀ {S U : Type} [Fintype S] [Fintype U] (L : Matrix U U ℝ)
    (M N : Matrix S S ℝ) (b : ℝ),
    IsGreatest {z | ∃ (A : Matrix S S ℝ) (B : Matrix S U ℝ),
      energy A = 1 ∧ energy B = 1 ∧ z = energy (L*Bᵀ*M*A*N)} b →
    IsGreatest {z | ∃ (A : Matrix S S ℝ) (B : Matrix S U ℝ),
      energy A + energy B ≤ 1 ∧ z = energy (L*Bᵀ*M*A*N)} (b/4)

theorem hidden_quarter : hidden_quarter_stmt := by
  intro S U _ _ L M N b h
  have hb : 0 ≤ b := by
    obtain ⟨A,B,_,_,e⟩ := h.1
    rw [e]
    exact energy_nonneg _
  exact unit_to_ball (fun A B => energy (L*Bᵀ*M*A*N)) b hb (hidden_scale L M N) h

/-! The actual state-feedback energy identity including noise and terminal
cost. It holds path by path with a single signed cross term. -/

def next_state_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (K : Matrix U S ℝ)
    (X : Matrix S T ℝ) (V : Matrix U T ℝ),
    (A+B*K)*X + B*(V-K*X) = A*X + B*V

theorem next_state : next_state_stmt := by
  intro S U T _ _ A B K X V
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_sub]
  abel

def noisy_account_stmt : Prop :=
  ∀ {S U T : Type} [Fintype S] [Fintype U] [Fintype T]
    (P Q A : Matrix S S ℝ) (R : Matrix U U ℝ)
    (B : Matrix S U ℝ) (K : Matrix U S ℝ),
    symmetric P → symmetric R →
    P = Q + quad R K + quad P (A + B*K) →
    R*K + Bᵀ * (P * (A + B*K)) = 0 →
    ∀ (X : Matrix S T ℝ) (V : Matrix U T ℝ) (W : Matrix S T ℝ),
    trace (quad Q X) + trace (quad R V) +
    trace (quad P (A*X+B*V+W)) - trace (quad P X) - trace (quad P W) =
      trace (quad (R + quad P B) (V-K*X)) + 2*trace (Wᵀ * (P * (A*X+B*V)))

theorem noisy_account : noisy_account_stmt := by
  intro S U T _ _ _ P Q A R B K hp hr e stat X V W
  have h := cost_balance P Q R B K (A+B*K) hp hr e stat X (V-K*X)
  rw [next_state A B K X V, show K*X+(V-K*X) = V by abel] at h
  have tr := congrArg Matrix.trace h
  rw [trace_add, trace_add, trace_add] at tr
  rw [quad_split _ _ W hp, trace_add, trace_add, trace_add, trace_transpose]
  linarith

def costAt {S U T : Type} [Fintype S] [Fintype U] [Fintype T]
    (P Q : Matrix S S ℝ) (R : Matrix U U ℝ)
    (X : Matrix S T ℝ) (V : Matrix U T ℝ) (Y : Matrix S T ℝ) :=
  trace (quad Q X) + trace (quad R V) + trace (quad P Y) - trace (quad P X)

def state_regret_stmt : Prop :=
  ∀ {S U T Ω : Type} [Fintype S] [Fintype U] [Fintype T] [Fintype Ω]
    (P Q A : Matrix S S ℝ) (R : Matrix U U ℝ)
    (B : Matrix S U ℝ) (K : Matrix U S ℝ),
    symmetric P → symmetric R →
    P = Q + quad R K + quad P (A + B*K) →
    R*K + Bᵀ * (P * (A + B*K)) = 0 →
    ∀ (w : Ω → ℝ) (X W : Ω → Matrix S T ℝ) (V : Ω → Matrix U T ℝ),
    (∑ i, w i * trace ((W i)ᵀ * (P * (A*X i+B*V i)))) = 0 →
    (∑ i, w i * costAt P Q R (X i) (V i) (A*X i+B*V i+W i)) -
      (∑ i, w i * trace (quad P (W i))) =
    ∑ i, w i * trace (quad (R + quad P B) (V i-K*X i))

theorem state_regret : state_regret_stmt := by
  intro S U T Ω _ _ _ _ P Q A R B K hp hr e stat w X W V hw
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, (w i * trace (quad (R + quad P B) (V i-K*X i)) +
        2 * (w i * trace ((W i)ᵀ * (P * (A*X i+B*V i))))) := by
      apply sum_congr rfl
      intro i _
      rw [← _root_.mul_sub, costAt, noisy_account P Q A R B K hp hr e stat]
      ring
    _ = _ := by rw [sum_add_distrib, ← Finset.mul_sum, hw, mul_zero, add_zero]

end

end AdaptiveControl

-- Public statement comparisons and dependency reports.
example : AdaptiveControl.quad_sum_stmt := AdaptiveControl.quad_sum
#print axioms AdaptiveControl.quad_sum
example : AdaptiveControl.quad_comp_stmt := AdaptiveControl.quad_comp
#print axioms AdaptiveControl.quad_comp
example : AdaptiveControl.quad_split_stmt := AdaptiveControl.quad_split
#print axioms AdaptiveControl.quad_split
example : AdaptiveControl.cost_balance_stmt := AdaptiveControl.cost_balance
#print axioms AdaptiveControl.cost_balance
example : AdaptiveControl.performance_difference_stmt := AdaptiveControl.performance_difference
#print axioms AdaptiveControl.performance_difference
example : AdaptiveControl.invisible_dynamics_stmt := AdaptiveControl.invisible_dynamics
#print axioms AdaptiveControl.invisible_dynamics
example : AdaptiveControl.invisible_riccati_stmt := AdaptiveControl.invisible_riccati
#print axioms AdaptiveControl.invisible_riccati
example : AdaptiveControl.invisible_gain_stmt := AdaptiveControl.invisible_gain
#print axioms AdaptiveControl.invisible_gain
example : AdaptiveControl.energy_entries_stmt := AdaptiveControl.energy_entries
#print axioms AdaptiveControl.energy_entries
example : AdaptiveControl.energy_nonneg_stmt := AdaptiveControl.energy_nonneg
#print axioms AdaptiveControl.energy_nonneg
example : AdaptiveControl.zero_energy_stmt := AdaptiveControl.zero_energy
#print axioms AdaptiveControl.zero_energy
example : AdaptiveControl.gram_nonneg_stmt := AdaptiveControl.gram_nonneg
#print axioms AdaptiveControl.gram_nonneg
example : AdaptiveControl.strict_nonneg_stmt := AdaptiveControl.strict_nonneg
#print axioms AdaptiveControl.strict_nonneg
example : AdaptiveControl.strict_id_stmt := AdaptiveControl.strict_id
#print axioms AdaptiveControl.strict_id
example : AdaptiveControl.gram_under_stmt := AdaptiveControl.gram_under
#print axioms AdaptiveControl.gram_under
example : AdaptiveControl.gram_sum_stmt := AdaptiveControl.gram_sum
#print axioms AdaptiveControl.gram_sum
example : AdaptiveControl.gram_symmetric_stmt := AdaptiveControl.gram_symmetric
#print axioms AdaptiveControl.gram_symmetric
example : AdaptiveControl.normal_inverse_stmt := AdaptiveControl.normal_inverse
#print axioms AdaptiveControl.normal_inverse
example : AdaptiveControl.schur_excess_stmt := AdaptiveControl.schur_excess
#print axioms AdaptiveControl.schur_excess
example : AdaptiveControl.normal_minimum_stmt := AdaptiveControl.normal_minimum
#print axioms AdaptiveControl.normal_minimum
example : AdaptiveControl.ridge_identity_stmt := AdaptiveControl.ridge_identity
#print axioms AdaptiveControl.ridge_identity
example : AdaptiveControl.sample_decomposition_stmt := AdaptiveControl.sample_decomposition
#print axioms AdaptiveControl.sample_decomposition
example : AdaptiveControl.leverage_scalar_stmt := AdaptiveControl.leverage_scalar
#print axioms AdaptiveControl.leverage_scalar
example : AdaptiveControl.leverage_positive_stmt := AdaptiveControl.leverage_positive
#print axioms AdaptiveControl.leverage_positive
example : AdaptiveControl.leverage_row_stmt := AdaptiveControl.leverage_row
#print axioms AdaptiveControl.leverage_row
example : AdaptiveControl.recursive_normal_stmt := AdaptiveControl.recursive_normal
#print axioms AdaptiveControl.recursive_normal
example : AdaptiveControl.response_row_stmt := AdaptiveControl.response_row
#print axioms AdaptiveControl.response_row
example : AdaptiveControl.rescale_step_stmt := AdaptiveControl.rescale_step
#print axioms AdaptiveControl.rescale_step
example : AdaptiveControl.residual_step_stmt := AdaptiveControl.residual_step
#print axioms AdaptiveControl.residual_step
example : AdaptiveControl.normal_unique_stmt := AdaptiveControl.normal_unique
#print axioms AdaptiveControl.normal_unique
example : AdaptiveControl.query_energy_stmt := AdaptiveControl.query_energy
#print axioms AdaptiveControl.query_energy
example : AdaptiveControl.strict_det_stmt := AdaptiveControl.strict_det
#print axioms AdaptiveControl.strict_det
example : AdaptiveControl.strict_add_stmt := AdaptiveControl.strict_add
#print axioms AdaptiveControl.strict_add
example : AdaptiveControl.strict_scale_stmt := AdaptiveControl.strict_scale
#print axioms AdaptiveControl.strict_scale
example : AdaptiveControl.inverse_strict_stmt := AdaptiveControl.inverse_strict
#print axioms AdaptiveControl.inverse_strict
example : AdaptiveControl.inverse_symmetric_stmt := AdaptiveControl.inverse_symmetric
#print axioms AdaptiveControl.inverse_symmetric
example : AdaptiveControl.inverse_solution_stmt := AdaptiveControl.inverse_solution
#print axioms AdaptiveControl.inverse_solution
example : AdaptiveControl.cross_next_stmt := AdaptiveControl.cross_next
#print axioms AdaptiveControl.cross_next
example : AdaptiveControl.reg_next_stmt := AdaptiveControl.reg_next
#print axioms AdaptiveControl.reg_next
example : AdaptiveControl.reg_symmetric_stmt := AdaptiveControl.reg_symmetric
#print axioms AdaptiveControl.reg_symmetric
example : AdaptiveControl.reg_strict_stmt := AdaptiveControl.reg_strict
#print axioms AdaptiveControl.reg_strict
example : AdaptiveControl.fit_normal_stmt := AdaptiveControl.fit_normal
#print axioms AdaptiveControl.fit_normal
example : AdaptiveControl.dvar_positive_stmt := AdaptiveControl.dvar_positive
#print axioms AdaptiveControl.dvar_positive
example : AdaptiveControl.fit_step_stmt := AdaptiveControl.fit_step
#print axioms AdaptiveControl.fit_step
example : AdaptiveControl.residual_information_stmt := AdaptiveControl.residual_information
#print axioms AdaptiveControl.residual_information
example : AdaptiveControl.query_residuals_stmt := AdaptiveControl.query_residuals
#print axioms AdaptiveControl.query_residuals
example : AdaptiveControl.minimum_experiment_stmt := AdaptiveControl.minimum_experiment
#print axioms AdaptiveControl.minimum_experiment
example : AdaptiveControl.changed_fit_stmt := AdaptiveControl.changed_fit
#print axioms AdaptiveControl.changed_fit
example : AdaptiveControl.rescaled_mean_stmt := AdaptiveControl.rescaled_mean
#print axioms AdaptiveControl.rescaled_mean
example : AdaptiveControl.simulate_measurement_stmt := AdaptiveControl.simulate_measurement
#print axioms AdaptiveControl.simulate_measurement
example : AdaptiveControl.query_law_and_cost_stmt := AdaptiveControl.query_law_and_cost
#print axioms AdaptiveControl.query_law_and_cost
example : AdaptiveControl.past_cross_stmt := AdaptiveControl.past_cross
#print axioms AdaptiveControl.past_cross
example : AdaptiveControl.predictable_query_stmt := AdaptiveControl.predictable_query
#print axioms AdaptiveControl.predictable_query
example : AdaptiveControl.full_ridge_loss_stmt := AdaptiveControl.full_ridge_loss
#print axioms AdaptiveControl.full_ridge_loss
example : AdaptiveControl.projection_cost_stmt := AdaptiveControl.projection_cost
#print axioms AdaptiveControl.projection_cost
example : AdaptiveControl.balance_error_stmt := AdaptiveControl.balance_error
#print axioms AdaptiveControl.balance_error
example : AdaptiveControl.balance_remainder_stmt := AdaptiveControl.balance_remainder
#print axioms AdaptiveControl.balance_remainder
example : AdaptiveControl.optimal_metric_stmt := AdaptiveControl.optimal_metric
#print axioms AdaptiveControl.optimal_metric
example : AdaptiveControl.metric_value_stmt := AdaptiveControl.metric_value
#print axioms AdaptiveControl.metric_value
example : AdaptiveControl.sandwich_strict_stmt := AdaptiveControl.sandwich_strict
#print axioms AdaptiveControl.sandwich_strict
example : AdaptiveControl.sandwich_symmetric_stmt := AdaptiveControl.sandwich_symmetric
#print axioms AdaptiveControl.sandwich_symmetric
example : AdaptiveControl.alignment_stmt := AdaptiveControl.alignment
#print axioms AdaptiveControl.alignment
example : AdaptiveControl.physical_cost_stmt := AdaptiveControl.physical_cost
#print axioms AdaptiveControl.physical_cost
example : AdaptiveControl.efficient_design_stmt := AdaptiveControl.efficient_design
#print axioms AdaptiveControl.efficient_design
example : AdaptiveControl.pos_trace_stmt := AdaptiveControl.pos_trace
#print axioms AdaptiveControl.pos_trace
example : AdaptiveControl.scalar_inverse_stmt := AdaptiveControl.scalar_inverse
#print axioms AdaptiveControl.scalar_inverse
example : AdaptiveControl.spherical_cost_stmt := AdaptiveControl.spherical_cost
#print axioms AdaptiveControl.spherical_cost
example : AdaptiveControl.scalar_balance_stmt := AdaptiveControl.scalar_balance
#print axioms AdaptiveControl.scalar_balance
example : AdaptiveControl.spherical_value_stmt := AdaptiveControl.spherical_value
#print axioms AdaptiveControl.spherical_value
example : AdaptiveControl.scaled_ray_stmt := AdaptiveControl.scaled_ray
#print axioms AdaptiveControl.scaled_ray
example : AdaptiveControl.spherical_equality_stmt := AdaptiveControl.spherical_equality
#print axioms AdaptiveControl.spherical_equality
example : AdaptiveControl.floor_mode_stmt := AdaptiveControl.floor_mode
#print axioms AdaptiveControl.floor_mode
example : AdaptiveControl.floor_design_stmt := AdaptiveControl.floor_design
#print axioms AdaptiveControl.floor_design
example : AdaptiveControl.avg_quad_stmt := AdaptiveControl.avg_quad
#print axioms AdaptiveControl.avg_quad
example : AdaptiveControl.avg_trace_stmt := AdaptiveControl.avg_trace
#print axioms AdaptiveControl.avg_trace
example : AdaptiveControl.energy_gram_stmt := AdaptiveControl.energy_gram
#print axioms AdaptiveControl.energy_gram
example : AdaptiveControl.column_gram_stmt := AdaptiveControl.column_gram
#print axioms AdaptiveControl.column_gram
example : AdaptiveControl.rotation_variance_stmt := AdaptiveControl.rotation_variance
#print axioms AdaptiveControl.rotation_variance
example : AdaptiveControl.avg_rotate_stmt := AdaptiveControl.avg_rotate
#print axioms AdaptiveControl.avg_rotate
example : AdaptiveControl.avg_scalar_stmt := AdaptiveControl.avg_scalar
#print axioms AdaptiveControl.avg_scalar
example : AdaptiveControl.avg_translation_stmt := AdaptiveControl.avg_translation
#print axioms AdaptiveControl.avg_translation
example : AdaptiveControl.centered_risk_stmt := AdaptiveControl.centered_risk
#print axioms AdaptiveControl.centered_risk
example : AdaptiveControl.scaled_energy_stmt := AdaptiveControl.scaled_energy
#print axioms AdaptiveControl.scaled_energy
example : AdaptiveControl.target_moment_stmt := AdaptiveControl.target_moment
#print axioms AdaptiveControl.target_moment
example : AdaptiveControl.normalized_risk_stmt := AdaptiveControl.normalized_risk
#print axioms AdaptiveControl.normalized_risk
example : AdaptiveControl.information_balance_stmt := AdaptiveControl.information_balance
#print axioms AdaptiveControl.information_balance
example : AdaptiveControl.atoms_centered_stmt := AdaptiveControl.atoms_centered
#print axioms AdaptiveControl.atoms_centered
example : AdaptiveControl.atoms_covariance_stmt := AdaptiveControl.atoms_covariance
#print axioms AdaptiveControl.atoms_covariance
example : AdaptiveControl.covariance_witness_stmt := AdaptiveControl.covariance_witness
#print axioms AdaptiveControl.covariance_witness
example : AdaptiveControl.sharp_moment_cost_stmt := AdaptiveControl.sharp_moment_cost
#print axioms AdaptiveControl.sharp_moment_cost
example : AdaptiveControl.moment_attainment_stmt := AdaptiveControl.moment_attainment
#print axioms AdaptiveControl.moment_attainment
example : AdaptiveControl.sample_energy_stmt := AdaptiveControl.sample_energy
#print axioms AdaptiveControl.sample_energy
example : AdaptiveControl.tail_cross_stmt := AdaptiveControl.tail_cross
#print axioms AdaptiveControl.tail_cross
example : AdaptiveControl.tail_product_stmt := AdaptiveControl.tail_product
#print axioms AdaptiveControl.tail_product
example : AdaptiveControl.energy_sub_stmt := AdaptiveControl.energy_sub
#print axioms AdaptiveControl.energy_sub
example : AdaptiveControl.tail_bound_stmt := AdaptiveControl.tail_bound
#print axioms AdaptiveControl.tail_bound
example : AdaptiveControl.split_factor_stmt := AdaptiveControl.split_factor
#print axioms AdaptiveControl.split_factor
example : AdaptiveControl.prefix_penalty_stmt := AdaptiveControl.prefix_penalty
#print axioms AdaptiveControl.prefix_penalty
example : AdaptiveControl.prefix_residual_stmt := AdaptiveControl.prefix_residual
#print axioms AdaptiveControl.prefix_residual
example : AdaptiveControl.reciprocal_chain_stmt := AdaptiveControl.reciprocal_chain
#print axioms AdaptiveControl.reciprocal_chain
example : AdaptiveControl.squeeze_deficit_stmt := AdaptiveControl.squeeze_deficit
#print axioms AdaptiveControl.squeeze_deficit
example : AdaptiveControl.prefix_efficiency_stmt := AdaptiveControl.prefix_efficiency
#print axioms AdaptiveControl.prefix_efficiency
example : AdaptiveControl.image_quad_stmt := AdaptiveControl.image_quad
#print axioms AdaptiveControl.image_quad
example : AdaptiveControl.image_nonnegative_stmt := AdaptiveControl.image_nonnegative
#print axioms AdaptiveControl.image_nonnegative
example : AdaptiveControl.observation_strict_stmt := AdaptiveControl.observation_strict
#print axioms AdaptiveControl.observation_strict
example : AdaptiveControl.image_symmetric_stmt := AdaptiveControl.image_symmetric
#print axioms AdaptiveControl.image_symmetric
example : AdaptiveControl.observation_symmetric_stmt := AdaptiveControl.observation_symmetric
#print axioms AdaptiveControl.observation_symmetric
example : AdaptiveControl.bias_noise_stmt := AdaptiveControl.bias_noise
#print axioms AdaptiveControl.bias_noise
example : AdaptiveControl.bayes_decomposition_stmt := AdaptiveControl.bayes_decomposition
#print axioms AdaptiveControl.bayes_decomposition
example : AdaptiveControl.linear_fit_value_stmt := AdaptiveControl.linear_fit_value
#print axioms AdaptiveControl.linear_fit_value
example : AdaptiveControl.linear_fit_unique_stmt := AdaptiveControl.linear_fit_unique
#print axioms AdaptiveControl.linear_fit_unique
example : AdaptiveControl.posterior_nonneg_stmt := AdaptiveControl.posterior_nonneg
#print axioms AdaptiveControl.posterior_nonneg
example : AdaptiveControl.score_remainder_stmt := AdaptiveControl.score_remainder
#print axioms AdaptiveControl.score_remainder
example : AdaptiveControl.score_risk_stmt := AdaptiveControl.score_risk
#print axioms AdaptiveControl.score_risk
example : AdaptiveControl.inv_variation_stmt := AdaptiveControl.inv_variation
#print axioms AdaptiveControl.inv_variation
example : AdaptiveControl.inv_order_stmt := AdaptiveControl.inv_order
#print axioms AdaptiveControl.inv_order
example : AdaptiveControl.weak_scale_stmt := AdaptiveControl.weak_scale
#print axioms AdaptiveControl.weak_scale
example : AdaptiveControl.scaled_information_stmt := AdaptiveControl.scaled_information
#print axioms AdaptiveControl.scaled_information
example : AdaptiveControl.target_scale_stmt := AdaptiveControl.target_scale
#print axioms AdaptiveControl.target_scale
example : AdaptiveControl.design_lower_stmt := AdaptiveControl.design_lower
#print axioms AdaptiveControl.design_lower
example : AdaptiveControl.sign_means_stmt := AdaptiveControl.sign_means
#print axioms AdaptiveControl.sign_means
example : AdaptiveControl.sign_pair_stmt := AdaptiveControl.sign_pair
#print axioms AdaptiveControl.sign_pair
example : AdaptiveControl.sign_overlap_stmt := AdaptiveControl.sign_overlap
#print axioms AdaptiveControl.sign_overlap
example : AdaptiveControl.shared_radius_stmt := AdaptiveControl.shared_radius
#print axioms AdaptiveControl.shared_radius
example : AdaptiveControl.bilinear_fraction_stmt := AdaptiveControl.bilinear_fraction
#print axioms AdaptiveControl.bilinear_fraction
example : AdaptiveControl.unit_to_ball_stmt := AdaptiveControl.unit_to_ball
#print axioms AdaptiveControl.unit_to_ball
example : AdaptiveControl.hidden_scale_stmt := AdaptiveControl.hidden_scale
#print axioms AdaptiveControl.hidden_scale
example : AdaptiveControl.hidden_quarter_stmt := AdaptiveControl.hidden_quarter
#print axioms AdaptiveControl.hidden_quarter
example : AdaptiveControl.next_state_stmt := AdaptiveControl.next_state
#print axioms AdaptiveControl.next_state
example : AdaptiveControl.noisy_account_stmt := AdaptiveControl.noisy_account
#print axioms AdaptiveControl.noisy_account
example : AdaptiveControl.state_regret_stmt := AdaptiveControl.state_regret
#print axioms AdaptiveControl.state_regret
